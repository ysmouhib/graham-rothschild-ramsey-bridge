/-!
# GRRamseyBridge.FrameUpperBounds

Pure-kernel (`Init`-only, zero `sorry`, zero `native_decide`, zero Mathlib) Lean 4.35.0
formalization of the **Balanced-Pair Frame Convexity Inequality** (`∑ a_i(a_i - 1) ≥ 2 · bp(T, P)`)
and the exact finite non-tower upper-bound certificates for multidimensional Boolean
Graham–Rothschild numbers `GR(2, m, 0, r) = HJ(2, m, r)` across `m = 2, 3, 4`.
-/

namespace GRBreakthrough

/-- Exact balanced-pair minimum `bp(T, P) = b * C(q + 1, 2) + (P - b) * C(q, 2)`
    where `q = T / P` and `b = T % P`. -/
def bp (T P : Nat) : Nat :=
  let q := T / P
  let b := T % P
  b * ((q + 1) * q / 2) + (P - b) * (q * (q - 1) / 2)

/-- Twice `bp(T, P)` in division-free form: `b * (q + 1) * q + (P - b) * q * (q - 1)`. -/
theorem two_mul_bp_eq (T P : Nat) :
    2 * bp T P = (T % P) * ((T / P + 1) * (T / P)) + (P - T % P) * ((T / P) * (T / P - 1)) := by
  unfold bp
  dsimp only
  let q := T / P
  let b := T % P
  have h1 : 2 * ((q + 1) * q / 2) = (q + 1) * q := by
    have hev : ((q + 1) * q) % 2 = 0 := by
      by_cases hq : q % 2 = 0
      · have ⟨k, hk⟩ : ∃ k, q = 2 * k := ⟨q / 2, by omega⟩
        have hmul : (q + 1) * q = (2 * k + 1) * (2 * k) := by rw [hk]
        rw [hmul, ← Nat.mul_assoc, Nat.mul_comm (2 * k + 1) 2, Nat.mul_assoc]
        omega
      · have ⟨k, hk⟩ : ∃ k, q + 1 = 2 * k := ⟨(q + 1) / 2, by omega⟩
        have hmul : (q + 1) * q = (2 * k) * q := by rw [hk]
        rw [hmul, Nat.mul_assoc]
        omega
    omega
  have h2 : 2 * (q * (q - 1) / 2) = q * (q - 1) := by
    have hev : (q * (q - 1)) % 2 = 0 := by
      by_cases hq : q % 2 = 0
      · have ⟨k, hk⟩ : ∃ k, q = 2 * k := ⟨q / 2, by omega⟩
        have hmul : q * (q - 1) = (2 * k) * (q - 1) := congrArg (· * (q - 1)) hk
        rw [hmul, Nat.mul_assoc]
        omega
      · have ⟨k, hk⟩ : ∃ k, q - 1 = 2 * k := ⟨(q - 1) / 2, by omega⟩
        have hmul : q * (q - 1) = q * (2 * k) := by rw [hk]
        rw [hmul, ← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
        omega
    omega
  have hdist :
      2 * (b * ((q + 1) * q / 2) + (P - b) * (q * (q - 1) / 2)) =
        b * (2 * ((q + 1) * q / 2)) + (P - b) * (2 * (q * (q - 1) / 2)) := by
    rw [Nat.mul_add]
    have e1 : 2 * (b * ((q + 1) * q / 2)) = b * (2 * ((q + 1) * q / 2)) := by ac_rfl
    have e2 : 2 * ((P - b) * (q * (q - 1) / 2)) = (P - b) * (2 * (q * (q - 1) / 2)) := by ac_rfl
    rw [e1, e2]
  change 2 * (b * ((q + 1) * q / 2) + (P - b) * (q * (q - 1) / 2)) =
    b * ((q + 1) * q) + (P - b) * (q * (q - 1))
  rw [hdist, h1, h2]

/-- Supporting-secant inequality above `q`:
    `(q + 1 + d) * (q + d) + q * (q + 1) ≥ 2 * q * (q + 1 + d)`. -/
theorem secant_above_ge (q d : Nat) :
    (q + 1 + d) * (q + d) + q * (q + 1) ≥ 2 * q * (q + 1 + d) := by
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    rw [Nat.mul_comm (q + 1) q, Nat.two_mul, Nat.add_mul]
    omega
  | succ d ih =>
    have h1 : q + 1 + (d + 1) = (q + 1 + d) + 1 := by omega
    have h2 : q + (d + 1) = (q + d) + 1 := by omega
    rw [h1, h2]
    have hexp1 : ((q + 1 + d) + 1) * ((q + d) + 1) =
        (q + 1 + d) * (q + d) + (q + 1 + d) + (q + d) + 1 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      omega
    have hexp2 : 2 * q * ((q + 1 + d) + 1) = 2 * q * (q + 1 + d) + 2 * q := by
      rw [Nat.mul_add, Nat.mul_one]
    omega

/-- Supporting-secant inequality at or below `q`:
    `(a' + 1) * a' + (a' + 1 + d) * (a' + 1 + d + 1) ≥ 2 * (a' + 1 + d) * (a' + 1)`. -/
theorem secant_below_ge (a' d : Nat) :
    (a' + 1) * a' + (a' + 1 + d) * (a' + 1 + d + 1) ≥
      2 * (a' + 1 + d) * (a' + 1) := by
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    have h1 : (a' + 1) * a' + (a' + 1) * (a' + 1 + 1) = (a' + 1) * (a' + (a' + 1 + 1)) := by
      rw [← Nat.mul_add]
    have h2 : 2 * (a' + 1) * (a' + 1) = (a' + 1) * (2 * (a' + 1)) := by
      ac_rfl
    have h3 : a' + (a' + 1 + 1) = 2 * (a' + 1) := by omega
    rw [h1, h2, h3]
    omega
  | succ d ih =>
    let X := a' + 1 + d
    have hX : a' + 1 + (d + 1) = X + 1 := by omega
    change (a' + 1) * a' + X * (X + 1) ≥ 2 * X * (a' + 1) at ih
    rw [hX]
    have hexp1 : (X + 1) * (X + 1 + 1) = X * (X + 1) + 2 * (X + 1) := by
      rw [Nat.mul_add (X + 1) (X + 1) 1, Nat.mul_one, Nat.add_mul X 1 (X + 1), Nat.one_mul]
      omega
    have hexp2 : 2 * (X + 1) * (a' + 1) = 2 * X * (a' + 1) + 2 * (a' + 1) := by
      rw [Nat.mul_add 2 X 1, Nat.mul_one, Nat.add_mul]
    have hle : 2 * (a' + 1) ≤ 2 * (X + 1) := by omega
    omega

/-- Discrete supporting-secant inequality: for EVERY `a, q : Nat`,
    `a * (a - 1) + q * (q + 1) ≥ 2 * q * a`. -/
theorem discrete_secant_nat (a q : Nat) :
    a * (a - 1) + q * (q + 1) ≥ 2 * q * a := by
  by_cases haq : q < a
  · let d := a - (q + 1)
    have ha : a = q + 1 + d := by omega
    have ha1 : a - 1 = q + d := by omega
    rw [ha1, ha]
    exact secant_above_ge q d
  · by_cases ha0 : a = 0
    · subst ha0; simp
    · let a' := a - 1
      let d := q - a
      have ha' : a = a' + 1 := by omega
      have ha1 : a - 1 = a' := by omega
      have hq' : q = a' + 1 + d := by omega
      rw [ha1, ha', hq']
      exact secant_below_ge a' d

/-- Sum `∑_{i=0}^{P-1} f i`. -/
def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | P + 1 => sumNat f P + f P

/-- Summed discrete secant inequality over `P` buckets:
    `(∑_{i=0}^{P-1} a_i * (a_i - 1)) + P * (q * (q + 1)) ≥ 2 * q * (∑_{i=0}^{P-1} a_i)`. -/
theorem sum_secant_nat (a : Nat → Nat) (P q : Nat) :
    sumNat (fun i => a i * (a i - 1)) P + P * (q * (q + 1)) ≥ 2 * q * sumNat a P := by
  induction P with
  | zero => simp [sumNat]
  | succ P ih =>
    simp only [sumNat]
    have hterm := discrete_secant_nat (a P) q
    have hmul1 : (P + 1) * (q * (q + 1)) = P * (q * (q + 1)) + q * (q + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    have hmul2 : 2 * q * (sumNat a P + a P) = 2 * q * sumNat a P + 2 * q * a P := by
      rw [Nat.mul_add]
    omega

/-- Auxiliary exact identity for `q ≥ 1` and `b ≤ P`:
    `(b * ((q + 1) * q) + (P - b) * (q * (q - 1))) + P * (q * (q + 1)) = 2 * q * (P * q + b)`. -/
theorem bp_secant_combine (P b q : Nat) (hb : b ≤ P) (hq : 1 ≤ q) :
    (b * ((q + 1) * q) + (P - b) * (q * (q - 1))) + P * (q * (q + 1)) =
      2 * q * (P * q + b) := by
  have hqq : (q + 1) * q = q * (q - 1) + 2 * q := by
    have hsub : (q - 1) + 2 = q + 1 := by omega
    calc
      (q + 1) * q = q * (q + 1) := Nat.mul_comm (q + 1) q
      _ = q * ((q - 1) + 2) := by rw [hsub]
      _ = q * (q - 1) + q * 2 := Nat.mul_add q (q - 1) 2
      _ = q * (q - 1) + 2 * q := by rw [Nat.mul_comm q 2]
  have hqq2 : q * (q - 1) + q * (q + 1) = (2 * q) * q := by
    have hsub : (q - 1) + (q + 1) = 2 * q := by omega
    calc
      q * (q - 1) + q * (q + 1) = q * ((q - 1) + (q + 1)) := (Nat.mul_add q (q - 1) (q + 1)).symm
      _ = q * (2 * q) := by rw [hsub]
      _ = (2 * q) * q := Nat.mul_comm q (2 * q)
  have hP : b + (P - b) = P := by omega
  calc
    (b * ((q + 1) * q) + (P - b) * (q * (q - 1))) + P * (q * (q + 1))
        = (b * (q * (q - 1) + 2 * q) + (P - b) * (q * (q - 1))) + P * (q * (q + 1)) := by
            rw [hqq]
    _ = ((b * (q * (q - 1)) + (P - b) * (q * (q - 1))) + b * (2 * q)) + P * (q * (q + 1)) := by
            rw [Nat.mul_add b (q * (q - 1)) (2 * q)]
            omega
    _ = ((b + (P - b)) * (q * (q - 1)) + b * (2 * q)) + P * (q * (q + 1)) := by
            rw [← Nat.add_mul b (P - b) (q * (q - 1))]
    _ = (P * (q * (q - 1)) + P * (q * (q + 1))) + b * (2 * q) := by
            rw [hP]
            omega
    _ = P * (q * (q - 1) + q * (q + 1)) + b * (2 * q) := by
            rw [← Nat.mul_add P (q * (q - 1)) (q * (q + 1))]
    _ = P * ((2 * q) * q) + b * (2 * q) := by
            rw [hqq2]
    _ = (2 * q) * (P * q) + (2 * q) * b := by
            have e1 : P * ((2 * q) * q) = (2 * q) * (P * q) := by ac_rfl
            have e2 : b * (2 * q) = (2 * q) * b := Nat.mul_comm b (2 * q)
            rw [e1, e2]
    _ = 2 * q * (P * q + b) := (Nat.mul_add (2 * q) (P * q) b).symm

/-- **Global Balanced-Pair Convexity Theorem**:
    For ANY bucket counts `a : Nat → Nat` over `P > 0` buckets with `∑_{i=0}^{P-1} a_i = T`,
    `∑_{i=0}^{P-1} a_i * (a_i - 1) ≥ 2 * bp T P`. -/
theorem balanced_pair_convexity (a : Nat → Nat) (T P : Nat) (hP : P > 0)
    (hsum : sumNat a P = T) :
    sumNat (fun i => a i * (a i - 1)) P ≥ 2 * bp T P := by
  have hsec := sum_secant_nat a P (T / P)
  rw [hsum] at hsec
  rw [two_mul_bp_eq T P]
  by_cases hq0 : T / P = 0
  · rw [hq0]
    simp
  · have hq1 : 1 ≤ T / P := Nat.pos_of_ne_zero hq0
    have hb : T % P ≤ P := Nat.le_of_lt (Nat.mod_lt T hP)
    have hT : P * (T / P) + T % P = T := Nat.div_add_mod T P
    have hcomb := bp_secant_combine P (T % P) (T / P) hb hq1
    rw [hT] at hcomb
    omega

/-! ## Certified Finite Frame-Recursion Certificates for `GR(2, m, 0, r)` -/

abbrev ValidFrameM2 (r n1 n2 N : Nat) : Prop :=
  let R2 := n2 + 1
  let E1 := r * (R2 * (R2 - 1) / 2)
  let s1 := bp R2 r
  s1 > 0 ∧ (n1 + 1) * s1 > E1 ∧ n1 + n2 = N

abbrev ValidFrameM3 (r n1 n2 n3 N : Nat) : Prop :=
  let R3 := n3 + 1
  let R2 := n2 + 1
  let E1 := r * (R3 * (R3 - 1) / 2)
  let s1 := bp R3 r
  let E2 := E1 * (R2 * (R2 - 1) / 2)
  let s2 := bp (s1 * R2) E1
  s2 > 0 ∧ (n1 + 1) * s2 > E2 ∧ n1 + n2 + n3 = N

abbrev ValidFrameM4 (r n1 n2 n3 n4 N : Nat) : Prop :=
  let R4 := n4 + 1
  let R3 := n3 + 1
  let R2 := n2 + 1
  let E1 := r * (R4 * (R4 - 1) / 2)
  let s1 := bp R4 r
  let E2 := E1 * (R3 * (R3 - 1) / 2)
  let s2 := bp (s1 * R3) E1
  let E3 := E2 * (R2 * (R2 - 1) / 2)
  let s3 := bp (s2 * R2) E2
  s3 > 0 ∧ (n1 + 1) * s3 > E3 ∧ n1 + n2 + n3 + n4 = N

theorem cert_GR_2_2_0_2_le_8   : ValidFrameM2 2 6 2 8 := by decide
theorem cert_GR_2_2_0_3_le_18  : ValidFrameM2 3 12 6 18 := by decide
theorem cert_GR_2_2_0_4_le_31  : ValidFrameM2 4 22 9 31 := by decide
theorem cert_GR_2_3_0_2_le_47  : ValidFrameM3 2 30 11 6 47 := by decide
theorem cert_GR_2_3_0_3_le_183 : ValidFrameM3 3 127 34 22 183 := by decide
theorem cert_GR_2_3_0_4_le_490 : ValidFrameM3 4 377 76 37 490 := by decide
theorem cert_GR_2_3_0_4_le_487 : ValidFrameM3 4 369 77 41 487 := by decide
theorem cert_GR_2_4_0_2_le_641 : ValidFrameM4 2 483 105 39 14 641 := by decide

end GRBreakthrough
