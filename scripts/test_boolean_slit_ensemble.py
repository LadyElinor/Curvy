"""Unit controls for the detector analysis. Run from the repository root."""
import unittest
import numpy as np
from analyze_boolean_slit_ensemble import summarize, wavelength, read
import sys


class Controls(unittest.TestCase):
    def test_phase_wrap(self):
        z = np.exp(1j*(2.9 + np.arange(5)*np.pi/4))
        self.assertAlmostEqual(wavelength(z), 8.)
        self.assertTrue(np.isnan(wavelength(z.conj())))

    def test_leak(self):
        r = read(self.path)
        r['cases']['closed']['pairs'][0]['delta'][0][0] = 1.e-15
        with self.assertRaisesRegex(ValueError, 'leakage'):
            summarize(r)

    def test_balanced_signs(self):
        r = read(self.path)
        pairs = r['cases']['open']['pairs']
        for a,b in zip(pairs[::2], pairs[1::2]):
            b['delta'] = (-np.asarray(a['delta'])).tolist()
        row = summarize(r)['cases']['open']
        self.assertFalse(row['passed'])
        self.assertEqual(row['phase_null_p'], 1.)


if __name__ == '__main__':
    Controls.path = sys.argv.pop(1)
    unittest.main()
