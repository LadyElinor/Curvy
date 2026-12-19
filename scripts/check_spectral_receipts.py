"""Integrity/consistency audit of the frozen numerical G5 receipts.

This is not an independent quadrature, spectral enclosure, or proof.
"""
from decimal import Decimal, localcontext
import gzip
import hashlib
from itertools import product
import json
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")

DOCS = Path(__file__).resolve().parents[1] / "docs"
RECEIPTS = (
    ("", (30, 60), ("full", "no_primes", "primes_only"), 2,
     "098b93f2e9bedbfd4cae627482259272b8c613c80abe9af5b2b0ce36a2198535",
     "4e0db616009af15f9c8fc7820f29c34fb6d1b7d7d954016b704b3530c8b9b9f2"),
    ("-high", (120, 180), ("full",), 9,
     "5ee49e4d7ac1a854e7412accd39ec6fb8347d6b742f735779547df80e16393cd",
     "b464ca620961243df7990903e31e5bf1f880270d2eb9f7a262203b3c9b5c398e"),
)


def keyed(rows, keys):
    out = {tuple(r[k] for k in keys): r for r in rows}
    assert len(out) == len(rows)
    return out


def checks():
    total = matched = unmatched = 0
    for suffix, precisions, variants, expected, frozen_hash, evaluation_hash in RECEIPTS:
        frozen = gzip.decompress((DOCS / f"spectral-triple-spectra{suffix}.json.gz").read_bytes())
        evaluated = (DOCS / f"spectral-triple-evaluation{suffix}.json").read_bytes()
        assert hashlib.sha256(frozen).hexdigest() == frozen_hash
        assert hashlib.sha256(evaluated).hexdigest() == evaluation_hash
        f, e = json.loads(frozen), json.loads(evaluated)
        assert e["frozen_sha256"] == frozen_hash
        assert f["precisions"] == list(precisions) and f["variants"] == list(variants)
        assert f["mpmath"] == "1.3.0"
        rows = keyed(f["rows"], ("X", "N", "variant", "dps"))
        comparisons = keyed(e["comparisons"], ("X", "N", "variant"))
        grid = set(product((10, 30, 100), (8, 16, 24), variants))
        assert set(rows) == {(*k, d) for k in grid for d in precisions}
        assert set(comparisons) == grid
        targets = list(map(Decimal, e["targets"]))
        assert len(targets) == 6 and targets == sorted(targets)
        good = 0
        with localcontext() as ctx:
            ctx.prec = 210
            for k, c in comparisons.items():
                lo, hi = (rows[(*k, d)] for d in precisions)
                status = c["status"]
                if hi["status"] != "resolved_two_precisions":
                    assert status == hi["status"] and c["missing"] == 6
                    assert "errors" not in c and "positive" not in c
                    unmatched += 1
                    continue
                assert status == "resolved_two_precisions" and c["precision_consistency"]
                assert lo["status"] == "resolved_at_precision"
                assert Decimal(c["precision_spectrum_difference"]) <= Decimal(c["low_precision_scaled_budget"])
                assert len(hi["spectrum"]) == 2*k[1] and hi["metric_rank"] == 2*k[1]
                assert sum(hi["cluster_sizes"]) == 2*k[1]
                expected_positive = list(map(Decimal, hi["positive"]))[:6]
                positive = list(map(Decimal, c["positive"]))
                errors = list(map(Decimal, c["errors"]))
                assert len(positive) == len(errors) == len(expected_positive) == 6
                assert c["missing"] == 0
                # Evaluation rounded all values to 60 decimal digits.
                for x, y, t, err in zip(positive, expected_positive, targets, errors):
                    assert abs(x-y) <= Decimal("1e-56")
                    assert abs(abs(x-t)-err) <= Decimal("1e-56")
                good += 1
        assert good == expected
        total += len(rows)
        matched += good
    print(f"PASS spectral receipts integrity: {total} frozen rows,"
          f" {matched} resolved and {unmatched} unresolved comparisons")


if __name__ == "__main__":
    checks()
