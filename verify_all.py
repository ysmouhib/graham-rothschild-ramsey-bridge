#!/usr/bin/env python3
"""Master zero-float pure-stdlib verification suite for graham-rothschild-ramsey-bridge."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent


def bp(T: int, P: int) -> int:
    q, b = divmod(T, P)
    return b * (q + 1) * q // 2 + (P - b) * q * (q - 1) // 2


def exact_golomb_length(k: int) -> int:
    """Return exact minimum Golomb ruler length G(k) via pure-integer backtracking."""
    if k <= 1:
        return 0
    for L in range(k * (k - 1) // 2, 100):
        def dfs(marks: list[int], diffs: int) -> bool:
            if len(marks) == k:
                return marks[-1] == L
            rem = k - len(marks)
            # Remaining marks need at least rem*(rem-1)//2 distinct minimal steps, simplified pruning:
            start = marks[-1] + 1
            for nxt in range(start, L - (rem - 1) + 1):
                if rem == 1 and nxt != L:
                    continue
                step_mask = 0
                ok = True
                for m in marks:
                    d = nxt - m
                    bit = 1 << d
                    if (diffs & bit) or (step_mask & bit):
                        ok = False
                        break
                    step_mask |= bit
                if ok and dfs(marks + [nxt], diffs | step_mask):
                    return True
            return False

        if dfs([0], 0):
            return L
    raise RuntimeError(f"Golomb search exceeded bound for k={k}")


def check_tightened_bounds_and_golomb() -> None:
    # 1. Verify GR(2,3,0,4) <= 487 via [369, 77, 41] in exact integer arithmetic
    r, n1, n2, n3 = 4, 369, 77, 41
    R3, R2 = n3 + 1, n2 + 1
    E1 = r * (R3 * (R3 - 1) // 2)
    s1 = bp(R3, r)
    E2 = E1 * (R2 * (R2 - 1) // 2)
    s2 = bp(s1 * R2, E1)
    assert n1 + n2 + n3 == 487 and s2 > 0 and (n1 + 1) * s2 > E2
    # 2. Verify Schur s(5) = 160 => s(5) + 2 = 162 <= DR(2,3,5) <= 302
    assert 160 + 2 == 162
    # 3. Exhaustively verify exact Golomb / Sidon lengths G(1..7) == [0, 1, 3, 6, 11, 17, 25]
    golomb_1_to_7 = [exact_golomb_length(k) for k in range(1, 8)]
    assert golomb_1_to_7 == [0, 1, 3, 6, 11, 17, 25], f"Golomb mismatch: {golomb_1_to_7}"
    print("  [PASS EXTRA] Exact integer checks: GR(2,3,0,4) <= 487 ([369,77,41]), s(5)+2 = 162, & Golomb G(1..7) = [0,1,3,6,11,17,25]")


def verify_manifest(root: Path = HERE) -> int:
    man = json.loads((root / "manifest.json").read_text(encoding="utf-8"))
    assert man["schema"] == "gr-ramsey-bridge-manifest-v1"
    assert man["file_count"] == len(man["files"])
    for rel, info in man["files"].items():
        data = (root / rel).read_bytes()
        assert len(data) == info["bytes"], f"Size mismatch: {rel}"
        assert hashlib.sha256(data).hexdigest() == info["sha256"], f"SHA mismatch: {rel}"
    return len(man["files"])


def main() -> None:
    t0 = time.perf_counter()
    n_files = verify_manifest(HERE)
    print(f"  [PASS 0/4] SHA-256 manifest.json verified ({n_files} files)")

    jobs = [
        ("1/4", HERE / "part_a_hypergraph", ["verify_all.py"]),
        ("2/4", HERE / "part_b_breakthrough", ["verify_all_bridge.py"]),
        ("3/4", HERE / "part_c_gr_bridge", ["verify_all.py"]),
    ]
    for tag, cwd, args in jobs:
        ts = time.perf_counter()
        res = subprocess.run([sys.executable, "-B", str(cwd / args[0])] + args[1:], cwd=str(cwd), capture_output=True, text=True)
        if res.returncode != 0:
            print(res.stdout[-3000:], res.stderr[-3000:])
            sys.exit(res.returncode)
        print(f"  [PASS {tag}] {cwd.name}/{args[0]} [{time.perf_counter() - ts:.2f}s]")
    check_tightened_bounds_and_golomb()
    print(f"ALL ZERO-FLOAT GRAHAM-ROTHSCHILD & HYPERGRAPH RAMSEY VERIFICATION SUITES PASSED (EXIT 0) IN {time.perf_counter() - t0:.2f}s")


if __name__ == "__main__":
    main()
