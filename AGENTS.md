# Repository Guidelines (`graham-rothschild-ramsey-bridge`)

1. **Zero-Float Pure-Stdlib Verification:** `verify_all.py` and the three sub-verifiers (`part_a_hypergraph/verify_all.py`, `part_b_breakthrough/verify_all_bridge.py`, `part_c_gr_bridge/verify_all.py`) must use only integer/rational Python stdlib arithmetic (zero `float`, zero external packages).
2. **Pure-Kernel Lean 4.35.0 (`Init`-only):** All 12 modules across `GRRamseyBridge`, `GRBreakthrough`, and `GRBridgeParts` must build with zero Mathlib, zero `sorry`, zero `native_decide`, and zero custom `axiom` declarations (`python lean/audit_lean_axioms.py`).
3. **LF & Manifest Integrity:** Keep pure LF line endings (`.gitattributes`) across all files indexed in `manifest.json`.
