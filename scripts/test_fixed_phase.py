"""Run with python scripts/test_fixed_phase.py from repository root."""
from pathlib import Path
import unittest
import numpy as np
from analyze_fixed_phase import load, power, report


class PhaseControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = sorted(map(str, Path('docs/fixed-phase').glob('*.gz')))
        cls.z, cls.s, cls.independent = load(cls.files)

    def test_scalar_cancellation_and_superposition(self):
        s = self.s
        np.testing.assert_allclose(s[0], s[8]+s[9], atol=1e-13)
        np.testing.assert_allclose(s[4], s[8]-s[9], atol=1e-13)
        self.assertLess(abs(s[4,0,5]), 1e-12)
        self.assertGreater(abs(s[0,0,5]), 1e-4)

    def test_missing_pairs(self):
        with self.assertRaises(ValueError):
            load(self.files[:-1])

    def test_off_diagonal(self):
        a = self.z[0,:,5]
        expected = sum((x*y.conjugate()).real for i,x in enumerate(a)
                       for j,y in enumerate(a) if i!=j)/(64*63)
        self.assertAlmostEqual(power(self.z)[0,5], expected)

    def test_random_schedules(self):
        self.assertFalse(np.array_equal(self.z[-2:],self.independent))
        self.assertGreater(np.std(self.s[-2,:,5]), 1e-5)
        self.assertGreater(np.std(self.s[-1,:,5]), 1e-5)

    def test_synthetic_cancellation(self):
        z = np.ones_like(self.z)
        z[:8] += np.exp(-1j*np.arange(8)[:,None,None]*np.pi/4)
        z[-2:,:32] = -1
        r = report(z,z,z[-2:])
        self.assertAlmostEqual(r['boolean']['aligned_minus_opposed'],4.)
        self.assertAlmostEqual(r['schedule_conditional']['uniform']['center'],1.)
        self.assertLess(r['boolean']['center'][-2],0.)


if __name__=='__main__':
    unittest.main()
