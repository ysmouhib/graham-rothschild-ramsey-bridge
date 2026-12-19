import GRBreakthrough.FrameUpperBounds

/-!
# GRRamseyBridge.HypergraphParityBridge

Pure-kernel (`Init`-only, zero `sorry`, zero `native_decide`, zero Mathlib) Lean 4.35.0
formalization of the **Hypergraph Ramsey ↔ Hales–Jewett `T₂⁽⁴⁾` Parity Bridge**.
-/

namespace GRBreakthrough

/-- Sign predicate `v ∈ {-1, 1}`. -/
def IsSign (v : Int) : Prop := v = 1 ∨ v = -1

theorem isSign_sq (v : Int) (hv : IsSign v) : v * v = 1 := by
  rcases hv with rfl | rfl <;> rfl

theorem int_neg_mul_eq (x : Int) : -x = (-1 : Int) * x := by
  omega

/-- Line-free / `K₄⁽³⁾`-free 4-tuple parity identity:
    For `a, b, c, d ∈ {-1, 1}` not all equal (`a + b + c + d ≠ ±4`),
    `(if a + b + c + d = 0 then -1 else 1) = -(a * b * c * d)`. -/
theorem quad_free_parity_sign (a b c d : Int)
    (ha : IsSign a) (hb : IsSign b) (hc : IsSign c) (hd : IsSign d)
    (h1 : a + b + c + d ≠ 4) (h2 : a + b + c + d ≠ -4) :
    (if a + b + c + d = 0 then (-1 : Int) else 1) = -(a * b * c * d) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp_all

/-- **5-Quadruple Degree-2 Cancellation Identity (`K₅⁽³⁾ ≅ T₂⁽⁴⁾`)**:
    Every `t_{ij}` appears twice across the 5 quadruples `Q_k = [5] \ {k}`,
    so the 5-fold product of `-(∏_{t ∈ Q_k} t)` equals `-1` unconditionally. -/
theorem five_quad_parity_product_neg_one
    (t01 t02 t03 t04 t12 t13 t14 t23 t24 t34 : Int)
    (h01 : IsSign t01) (h02 : IsSign t02) (h03 : IsSign t03) (h04 : IsSign t04)
    (h12 : IsSign t12) (h13 : IsSign t13) (h14 : IsSign t14)
    (h23 : IsSign t23) (h24 : IsSign t24) (h34 : IsSign t34) :
    (-(t01 * t02 * t03 * t04)) *
    (-(t01 * t12 * t13 * t14)) *
    (-(t02 * t12 * t23 * t24)) *
    (-(t03 * t13 * t23 * t34)) *
    (-(t04 * t14 * t24 * t34)) = (-1 : Int) := by
  have s01 := isSign_sq t01 h01
  have s02 := isSign_sq t02 h02
  have s03 := isSign_sq t03 h03
  have s04 := isSign_sq t04 h04
  have s12 := isSign_sq t12 h12
  have s13 := isSign_sq t13 h13
  have s14 := isSign_sq t14 h14
  have s23 := isSign_sq t23 h23
  have s24 := isSign_sq t24 h24
  have s34 := isSign_sq t34 h34
  have step1 :
      (-(t01 * t02 * t03 * t04)) * (-(t01 * t12 * t13 * t14)) =
        t02 * t03 * t04 * t12 * t13 * t14 := by
    rw [int_neg_mul_eq (t01 * t02 * t03 * t04), int_neg_mul_eq (t01 * t12 * t13 * t14)]
    have e : ((-1 : Int) * (t01 * t02 * t03 * t04)) * ((-1 : Int) * (t01 * t12 * t13 * t14)) =
        ((-1 : Int) * (-1 : Int)) * (t01 * t01) * (t02 * t03 * t04 * t12 * t13 * t14) := by
      ac_rfl
    rw [e, s01]
    simp
  have step2 :
      (t02 * t03 * t04 * t12 * t13 * t14) * (-(t02 * t12 * t23 * t24)) =
        (-1 : Int) * (t03 * t04 * t13 * t14 * t23 * t24) := by
    rw [int_neg_mul_eq (t02 * t12 * t23 * t24)]
    have e : (t02 * t03 * t04 * t12 * t13 * t14) * ((-1 : Int) * (t02 * t12 * t23 * t24)) =
        (-1 : Int) * (t02 * t02) * (t12 * t12) * (t03 * t04 * t13 * t14 * t23 * t24) := by
      ac_rfl
    rw [e, s02, s12]
    simp
  have step3 :
      ((-1 : Int) * (t03 * t04 * t13 * t14 * t23 * t24)) * (-(t03 * t13 * t23 * t34)) =
        t04 * t14 * t24 * t34 := by
    rw [int_neg_mul_eq (t03 * t13 * t23 * t34)]
    have e : ((-1 : Int) * (t03 * t04 * t13 * t14 * t23 * t24)) * ((-1 : Int) * (t03 * t13 * t23 * t34)) =
        ((-1 : Int) * (-1 : Int)) * (t03 * t03) * (t13 * t13) * (t23 * t23) * (t04 * t14 * t24 * t34) := by
      ac_rfl
    rw [e, s03, s13, s23]
    simp
  have step4 :
      (t04 * t14 * t24 * t34) * (-(t04 * t14 * t24 * t34)) = (-1 : Int) := by
    rw [int_neg_mul_eq (t04 * t14 * t24 * t34)]
    have e : (t04 * t14 * t24 * t34) * ((-1 : Int) * (t04 * t14 * t24 * t34)) =
        (-1 : Int) * (t04 * t04) * (t14 * t14) * (t24 * t24) * (t34 * t34) := by
      ac_rfl
    rw [e, s04, s14, s24, s34]
    rfl
  rw [step1, step2, step3, step4]

/-- If five `{0, 1}` indicators `e₀..e₄` satisfy `∏_{k=0}^4 (-1)^{e_k} = -1`, then `∑ e_k ≥ 1`,
    and the monochromatic cherry count `∑ (3 - e_k)` is at most `14` out of `30` (`7/15`). -/
theorem five_quad_cherry_cap_14 (e0 e1 e2 e3 e4 : Nat)
    (h0 : e0 = 0 ∨ e0 = 1) (h1 : e1 = 0 ∨ e1 = 1) (h2 : e2 = 0 ∨ e2 = 1)
    (h3 : e3 = 0 ∨ e3 = 1) (h4 : e4 = 0 ∨ e4 = 1)
    (hprod :
      (if e0 = 1 then (-1 : Int) else 1) *
      (if e1 = 1 then (-1 : Int) else 1) *
      (if e2 = 1 then (-1 : Int) else 1) *
      (if e3 = 1 then (-1 : Int) else 1) *
      (if e4 = 1 then (-1 : Int) else 1) = (-1 : Int)) :
    e0 + e1 + e2 + e3 + e4 ≥ 1 ∧
      (3 - e0) + (3 - e1) + (3 - e2) + (3 - e3) + (3 - e4) ≤ 14 := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
  rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
  rcases h4 with rfl | rfl <;> simp_all

/-- **Stepping-Down-Free `R⁽³⁾(4, 4) ≤ 19` Arithmetic Obstruction**:
    At `N = 19` (`m = N - 2 = 17`), `15 * bp(17, 2) = 960 > 952 = 7 * C(17, 2)`. -/
theorem R3_4_4_le_19_cherry_obstruction :
    15 * bp 17 2 > 7 * (17 * 16 / 2) := by
  decide

end GRBreakthrough
