import importlib.util
import pathlib
import unittest
from itertools import product
from fractions import Fraction

path=pathlib.Path(__file__).resolve().parents[1]/"research/bsd/controls.py"
spec=importlib.util.spec_from_file_location("controls",path)
c=importlib.util.module_from_spec(spec); spec.loader.exec_module(c)

class Controls(unittest.TestCase):
    def test_frobenius_direct(self):
        n=0
        for p in (5,7,11,13,17,19):
            for a,b in product(range(-3,4), repeat=2):
                if (4*a**3+27*b*b)%p==0: continue
                n1,n2=c.point_counts(a,b,p)
                t=p+1-n1
                self.assertEqual(c.trace_power(t,p,2),p*p+1-n2,(a,b,p))
                self.assertLessEqual(t*t,4*p)
                n+=1
        self.assertEqual(n,250)

    def test_bad_reduction_and_trace_baselines(self):
        for p in (2,3,5,9):
            with self.assertRaises(ValueError): c.point_counts(0,0,p)
        self.assertEqual(c.point_counts(-34**2,0,5),(8,32))
        self.assertEqual(c.trace_power(-2,5,2),-6)
        self.assertEqual([c.trace_power(0,5,j) for j in range(5)], [2,0,-10,0,50])
        # log derivative trace at p^2 differs from Dirichlet coefficient a_p^2-p.
        self.assertNotEqual(c.trace_power(-2,5,2), (-2)**2-5)

    def test_overlap(self):
        for L in range(31):
            for u in range(-40,41):
                self.assertEqual(c.overlap_count(L,u),len(set(range(L)) & {x-u for x in range(L)}))

    def test_smith_and_adelic(self):
        self.assertEqual(c.smith_factors([[0,6],[4,0]]),[2,12])
        self.assertEqual(c.smith_factors([[1,2,3],[2,4,6]]),[1])
        self.assertEqual(c.adelic_certificate([[1,0],[0,25]],1)["loss_product"], Fraction(25,13))
        for entries in product(range(-2,3),repeat=4):
            if not any(entries): continue
            a=[list(entries[:2]),list(entries[2:])]
            for lam in (1,2,4):
                result=c.adelic_certificate(a,lam)
                self.assertTrue(all(result[k] for k in ("local_global","height","total")),(a,lam))
        for a in ([[1,0,2],[0,3,4]], [[2,4,6],[3,6,9],[5,10,15]], [[3,1,2],[0,6,1],[1,1,3]]):
            self.assertTrue(c.adelic_certificate(a,2)["total"])

    def test_cut_max_failure(self):
        for d in range(2,100):
            lhs,rhs=c.cut_sum_counterexample(d)
            self.assertGreater(lhs,rhs)

    def test_finite_ring_not_fresh_limit(self):
        for p in (2,3,5,7,11,13,17,19):
            self.assertTrue(all((pow(x,p,p)-x)%p==0 for x in range(p)))
            # Yet coefficients +/-1 have valuation zero.
            self.assertEqual(c.valuation(1,p),0)

if __name__=="__main__":
    unittest.main()
