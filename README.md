# Graham–Rothschild Parameter-Word & 3-Uniform Hypergraph Ramsey Bridge

[![CI](https://github.com/ysmouhib/graham-rothschild-ramsey-bridge/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/ysmouhib/graham-rothschild-ramsey-bridge/actions/workflows/ci.yml)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20%28Zero%20sorry%29-blue.svg)](lean/lean-toolchain)
[![Verifier](https://img.shields.io/badge/verifier-Python%203.11%2B%20stdlib%20zero--float-brightgreen.svg)](verify_all.py)
[![Certificates](https://img.shields.io/badge/certificates-51%20SHA--256%20verified-007ec6.svg)](manifest.json)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25449358-007ec6.svg)](https://doi.org/10.5281/zenodo.25449358)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

**Author:** Younes Mouhib (Independent Researcher · `ysmouhib@gmail.com`)

Zero-float verification archive and **12-module `Init`-only pure-kernel Lean 4.35.0 formalization** (`396` source theorems: `356` public + `40` helper, zero Mathlib, zero `sorry`, zero `native_decide`) unifying **Graham–Rothschild parameter words**, **Boolean lattice & Sidon/Golomb collapse**, **Folkman walls**, and **3-uniform hypergraph Ramsey numbers**.

---

## Quickstart (Zero External Dependencies)

```bash
git clone https://github.com/ysmouhib/graham-rothschild-ramsey-bridge.git
cd graham-rothschild-ramsey-bridge

# 1. Master zero-float stdlib verification (51 SHA-256 files + Parts A, B, C + 19 2WL-DRUP proofs, ~14s)
python verify_all.py

# 2. AST zero-float / stdlib-only & tamper-rejection unit tests
python -m unittest discover -s tests -v

# 3. Pure-kernel Lean 4.35.0 build & dynamic Lean.collectAxioms audit
python lean/audit_lean_axioms.py
```

---

## Certified Results & Formalization Overview

### 1. Part A — Hypergraph Stepping-Up, Online Multicolor Ceilings & Exact Categorical Equivalence (`part_a_hypergraph/`, `lean/GRRamseyBridge/`)

- **Exact Categorical Equivalence (`GRRamseyBridge/Basic.lean`):** Pure-kernel isomorphism between $t=1$ Graham–Rothschild parameter words over a $(k-1)$-letter alphabet and $k$-clique Ramsey numbers (`dr_iff_gr1`, `ramsey_iff_grDom_one`, `ramsey_implies_grDom_linear`).
- **Chiral Stepping-Up & Cartesian Tree Metric (`ChiralSteppingUp.lean`, `InternalPathLength.lean`, `CERT_01`):** Exact binary-tree internal path length $\Phi(n) = n\lfloor\log_2 n\rfloor - 2^{\lfloor\log_2 n\rfloor+1} + n + 2$ (`phi_closed_form`, `ipl_ge_phi`), chiral edge-colorings (`c1_forces_monotone_clique`, `c2_forces_antitone_clique`, `c3_forces_cartesian_tree`), and simplex stepping-down (`simplex_stepping_down`).
- **Multicolor Online & Off-Diagonal Hypergraph Bridges (`MulticolorOnline.lean`, `CERT_02`, `CERT_03`):** Exact zero-float online degree-tree thresholds and off-diagonal 3-uniform palette constructions.

### 2. Part B — Sidon/Golomb Collapse, Frame Upper Bounds & Cherry Obstructions (`part_b_breakthrough/`, `lean/GRBreakthrough/`)

- **Sidon / Golomb Ruler Collapse (`SidonAndSimplex.lean`, `CERT_01`, `CERT_02`):** Exact equivalence between 2D Boolean subspace avoidance under symmetric weightings and Sidon/Golomb rulers (`has2DBooleanSubspaceImage_iff_sidonViolation`, `cert_GR_sym_2_2_0_4_golomb_24`, $G(1..7) = [0,1,3,6,11,17,25]$).
- **Balanced-Pair Frame Upper Bounds (`FrameUpperBounds.lean`, `CERT_03`):** Pure-integer balanced-pair convexity (`balanced_pair_convexity`) certifying $\mathrm{GR}(2, 3; 0, 4) \le 487$ (`[369, 77, 41]`, `cert_GR_2_3_0_4_le_487`) and $\mathrm{GR}(2, 4; 0, 2) \le 641$ (`cert_GR_2_4_0_2_le_641`).
- **5-Quad Cherry Cap & 2WL DRUPs (`HypergraphParityBridge.lean`, `CERT_04`, `6` `.drup` proofs):** `five_quad_cherry_cap_14`, `R3_4_4_le_19_cherry_obstruction`, and standalone 2WL DRUP proofs for unrestricted $\mathrm{GR}(1,2;1,2)=5$, $\mathrm{GR}(2,2;0,2)=7$, Folkman order-type $n=41$, and Sidon/Hilbert thresholds.

### 3. Part C — Folkman Walls, Zero-Census $R_3(4,4) \le 19$, $r_3(K_4^-) \ge 13$ & Split-Cube LYM (`part_c_gr_bridge/`, `lean/GRBridgeParts/`)

- **Parameter-Word Composition & Folkman Walls (`Part1`, `Part2`):** Associative functorial composition (`composePW_assoc`, `gr_t1_iff_dr_t0`), Folkman wall obstruction (`folkman_wall_obstruction`), and bracket singleton infinity (`bracket_gr_singleton_infinite`).
- **Zero-Census Hypergraph Parity & Clebsch $`K_4^-`$ Exactness (`Part3`, `CERT_GR_EXACT_AND_K4MINUS.json`, `CERT_STEP3_ZERO_CENSUS_AND_LYM.json`, `13` `.drup` proofs):** Pure-kernel `R_4_4_3_le_19`, `odd_parity_ridge_tightness_17`, `r3_K4minus_ge_13` ($`12`$-vertex $`K_4^-`$-free 3-graph + Clebsch $`K_{17}`$ class-1/class-2 & Kalbfleisch–Stanton $`K_{16}`$ zero-census 2WL DRUPs).
- **Boolean Split-Cube LYM Collapse (`Part4`):** Pure-kernel Cauchy–Schwarz / LYM step (`split_cube_lym_cs_step`).

---

## Repository Layout

```text
graham-rothschild-ramsey-bridge/
├── verify_all.py                          # Master zero-float stdlib verifier (manifest + Parts A/B/C + Golomb)
├── manifest.json                          # SHA-256 integrity manifest (51 files: 9 JSON certs, 3 sub-manifests, 19 DRUPs, 3 sub-verifiers, 17 Lean files)
├── lean/                                  # 12 Init-only Lean 4.35.0 modules (396 theorems: 356 public, 40 private)
│   ├── lean-toolchain, lakefile.toml
│   ├── CheckAxioms.lean                   # 31 headline #print axioms checks
│   ├── audit_lean_axioms.py               # Static cheat-token lint + dynamic Lean.collectAxioms auditor
│   ├── GRRamseyBridge/                    # Basic, ChiralSteppingUp, InternalPathLength, MulticolorOnline
│   ├── GRBreakthrough/                    # CategoryBridge, SidonAndSimplex, FrameUpperBounds, HypergraphParityBridge
│   └── GRBridgeParts/                     # Part1_Category, Part2_FolkmanWall, Part3_HypergraphParity, Part4_BooleanLYM
├── part_a_hypergraph/                     # CERT_01..03.json, manifest.json, verify_all.py
├── part_b_breakthrough/                   # CERT_01..04.json, 6 .drup proofs, manifest.json, verify_all_bridge.py
├── part_c_gr_bridge/                      # 2 CERT_*.json bundles, 13 .drup proofs, verify_all.py
├── tests/test_verifier.py                 # AST zero-float/stdlib audit + positive & tamper-rejection unit tests
└── CITATION.cff, .zenodo.json, LICENSE    # Citation metadata & MIT license
```

---

## Companion Repositories & License

Part of the formal Ramsey & Hales–Jewett verification ecosystem alongside [`hj-vdw-reproducibility`](https://github.com/ysmouhib/hj-vdw-reproducibility), [`hales-jewett-explorer`](https://github.com/ysmouhib/hales-jewett-explorer), [`ramsey-vdw-upper-bounds`](https://github.com/ysmouhib/ramsey-vdw-upper-bounds), [`vdw-exact-research`](https://github.com/ysmouhib/vdw-exact-research), [`ramsey-bounds-repo`](https://github.com/ysmouhib/ramsey-bounds-repo), and [`poly-vdw-upper-bounds`](https://github.com/ysmouhib/poly-vdw-upper-bounds).

Released under the [MIT License](LICENSE). Zenodo Concept DOI: [`10.5281/zenodo.25449358`](https://doi.org/10.5281/zenodo.25449358). Machine-readable citation metadata is provided in [`CITATION.cff`](CITATION.cff) and [`.zenodo.json`](.zenodo.json).
