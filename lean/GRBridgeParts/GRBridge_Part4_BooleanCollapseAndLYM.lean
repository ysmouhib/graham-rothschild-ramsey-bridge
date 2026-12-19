/-!
# Graham–Rothschild ↔ Ramsey Bridge (Part 4):
# Elementary LYM/Sperner, Central Binomial Bound, and Binary HJ/GR Collapse

Pure-kernel Lean 4.35.0 formalization (`Init` only — ZERO Mathlib, ZERO `sorry`,
ZERO `native_decide`, ZERO custom axioms).

## Main Exported Theorems
1. `central_binom_sq_bound` (Theorem 4.1):
   Elementary inductive integer bound `(3 * k + 1) * C(2k, k)^2 ≤ 4^(2k)` for all `k : Nat`,
   plus unimodality `C(n, k) ≤ C(n, n / 2)` and rational bound `A * C(2k, k) ≤ B * 2^(2k)`.
2. `lym_inequality` & `sperner_theorem` (Theorem 4.2):
   Pure-kernel proof of the LYM inequality
     `∑_{Y ∈ F} |Y|! (n - |Y|)! ≤ n!`
   and Sperner's theorem `|F| ≤ C(n, n / 2)` for every antichain `F ⊆ {0, 1}^n`,
   proved via recursive maximal chains `sumChains` without permutations or real analysis.
3. `paramWord2_one_iff_antichain` & `paramWord2_split_lift` (Theorem 4.3):
   Exact Bridge III correspondence between strictly first-occurrence-ordered binary
   Graham–Rothschild `m`-parameter words `ParamWord2 N m` (`[{0, 1}](N choose m)`) and
   embedded Boolean sublattices `B_m ⊆ P(Fin N)`, showing that a `ParamWord2 N 1`-free family
   is an antichain and that splitting `Fin (N1 + N2)` lifts `ParamWord2 N1 m` across any
   strict inclusion `Y1 ⊊ Y2` on `Fin N2` into a strictly ordered `ParamWord2 (N1 + N2) (m + 1)`.
4. `split_cube_lym_cs_step` & `density_collapse_step` (Theorem 4.4):
   Exact division-free Split-Cube LYM–Cauchy–Schwarz theorem:
     `|F| * (|F| - 2^N1 * M2) ≤ 2^N1 * E1 * M2^2 * N2 * (N2 + 1)`.
5. Explicit Pure-Kernel Polynomial Collapse Certificates (Theorem 4.5):
   - `GR_2_2_0_2_le_489` (`HJ_2(2, 2) ≤ 489`)
   - `GR_2_2_0_3_le_23331` (`HJ_2(2, 3) ≤ 23,331`)
   - `GR_2_2_0_4_le_272205` (`HJ_2(2, 4) ≤ 272,205`)
   - `GR_2_2_0_5_le_1734845` (`HJ_2(2, 5) ≤ 1,734,845`)
   - `GR_2_2_0_6_le_7737829` (`HJ_2(2, 6) ≤ 7,737,829`)
   - `GR_2_3_0_2_le_29403603081053` (3D collapse: `HJ_3(2, 2) ≤ 29,403,603,081,053`,
     collapsing Shelah's `E_5` Wowzer bound `3 * HJ(8, 2)` to an explicit 14-digit integer!).
-/

namespace GRBridgeParts.BooleanCollapse

private theorem ite_pos {p : Prop} [Decidable p] {α : Type} {a b : α} (h : p) :
    (if p then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_neg {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  split
  · contradiction
  · rfl

/-! ## Section 1: Factorials, Binomials, Unimodality, and `central_binom_sq_bound` -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [binom, ih]
    have h0 : binom k (k + 1) = 0 := by
      clear ih
      induction k with
      | zero => rfl
      | succ m ihm =>
        have hlt : ∀ a b, a < b → binom a b = 0 := by
          intro a
          induction a with
          | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
          | succ x ihx =>
            intro b hb
            cases b with
            | zero => omega
            | succ y =>
              simp only [binom]
              rw [ihx y (by omega), ihx (y + 1) (by omega)]
        exact hlt (m + 1) (m + 2) (by omega)
    rw [h0]

theorem binom_eq_zero_of_lt {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ _ => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      simp only [binom]
      rw [ih (by omega), ih (by omega)]

theorem fact_mul_binom (n k : Nat) (hk : k ≤ n) :
    fact k * fact (n - k) * binom n k = fact n := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    cases k with
    | zero =>
      simp only [fact, binom, Nat.sub_zero, Nat.one_mul, Nat.mul_one]
    | succ j =>
      by_cases hjm : j = m
      · subst hjm
        simp only [Nat.sub_self, fact, binom_self, Nat.mul_one]
      · have hjlt : j < m := by omega
        have hj1le : j + 1 ≤ m := by omega
        have hsub : m + 1 - (j + 1) = m - j := by omega
        have hsub2 : m - j = (m - (j + 1)) + 1 := by omega
        simp only [binom, hsub]
        rw [Nat.mul_add]
        have term1 : fact (j + 1) * fact (m - j) * binom m j = (j + 1) * fact m := by
          have ih1 := ih j (by omega)
          calc fact (j + 1) * fact (m - j) * binom m j
              = (j + 1) * fact j * fact (m - j) * binom m j := rfl
            _ = (j + 1) * (fact j * fact (m - j) * binom m j) := by ac_rfl
            _ = (j + 1) * fact m := by rw [ih1]
        have term2 : fact (j + 1) * fact (m - j) * binom m (j + 1) = (m - j) * fact m := by
          have ih2 := ih (j + 1) hj1le
          have hf : fact (m - j) = (m - j) * fact (m - (j + 1)) := by
            rw [hsub2]; rfl
          calc fact (j + 1) * fact (m - j) * binom m (j + 1)
              = fact (j + 1) * ((m - j) * fact (m - (j + 1))) * binom m (j + 1) := by rw [hf]
            _ = (m - j) * (fact (j + 1) * fact (m - (j + 1)) * binom m (j + 1)) := by ac_rfl
            _ = (m - j) * fact m := by rw [ih2]
        rw [term1, term2, ← Nat.add_mul]
        have hsum : (j + 1) + (m - j) = m + 1 := by omega
        rw [hsum]; rfl

theorem succ_mul_binom (n k : Nat) :
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  by_cases hk : k ≤ n
  · have hpos : 0 < fact k * fact (n - k) := Nat.mul_pos (fact_pos k) (fact_pos (n - k))
    apply Nat.eq_of_mul_eq_mul_left hpos
    have h1 := fact_mul_binom (n + 1) (k + 1) (by omega)
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub] at h1
    have h2 := fact_mul_binom n k hk
    have hlhs : fact k * fact (n - k) * ((k + 1) * binom (n + 1) (k + 1)) = fact (n + 1) := by
      calc fact k * fact (n - k) * ((k + 1) * binom (n + 1) (k + 1))
          = (k + 1) * fact k * fact (n - k) * binom (n + 1) (k + 1) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (fact k * fact (n - k)) (k + 1),
                  Nat.mul_assoc (k + 1) (fact k) (fact (n - k))]
        _ = fact (k + 1) * fact (n - k) * binom (n + 1) (k + 1) := rfl
        _ = fact (n + 1) := h1
    have hrhs : fact k * fact (n - k) * ((n + 1) * binom n k) = fact (n + 1) := by
      calc fact k * fact (n - k) * ((n + 1) * binom n k)
          = (n + 1) * (fact k * fact (n - k) * binom n k) := by
              rw [Nat.mul_left_comm, Nat.mul_assoc]
        _ = (n + 1) * fact n := by rw [h2]
        _ = fact (n + 1) := rfl
    rw [hlhs, hrhs]
  · rw [binom_eq_zero_of_lt (by omega), binom_eq_zero_of_lt (by omega)]
    simp

theorem binom_symm (n k : Nat) (hk : k ≤ n) : binom n (n - k) = binom n k := by
  have hpos : 0 < fact k * fact (n - k) := Nat.mul_pos (fact_pos k) (fact_pos (n - k))
  apply Nat.eq_of_mul_eq_mul_left hpos
  have h1 := fact_mul_binom n k hk
  have h2 := fact_mul_binom n (n - k) (by omega)
  have hsub : n - (n - k) = k := by omega
  rw [hsub, Nat.mul_comm (fact (n - k)) (fact k)] at h2
  rw [h1, h2]

theorem binom_step_mul (n k : Nat) (hk : k < n) :
    (k + 1) * binom n (k + 1) = (n - k) * binom n k := by
  have hpos : 0 < fact k * fact (n - k - 1) := Nat.mul_pos (fact_pos k) (fact_pos (n - k - 1))
  apply Nat.eq_of_mul_eq_mul_left hpos
  have h1 := fact_mul_binom n (k + 1) (by omega)
  have h2 := fact_mul_binom n k (by omega)
  have hsub1 : n - (k + 1) = n - k - 1 := by omega
  rw [hsub1] at h1
  have hf : fact (n - k) = (n - k) * fact (n - k - 1) := by
    have heq : n - k = (n - k - 1) + 1 := by omega
    rw [heq]; rfl
  have hlhs : fact k * fact (n - k - 1) * ((k + 1) * binom n (k + 1)) = fact n := by
    calc fact k * fact (n - k - 1) * ((k + 1) * binom n (k + 1))
        = (k + 1) * fact k * fact (n - k - 1) * binom n (k + 1) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (fact k * fact (n - k - 1)) (k + 1),
                Nat.mul_assoc (k + 1) (fact k) (fact (n - k - 1))]
      _ = fact (k + 1) * fact (n - k - 1) * binom n (k + 1) := rfl
      _ = fact n := h1
  have hrhs : fact k * fact (n - k - 1) * ((n - k) * binom n k) = fact n := by
    calc fact k * fact (n - k - 1) * ((n - k) * binom n k)
        = fact k * ((n - k) * fact (n - k - 1)) * binom n k := by
            rw [← Nat.mul_assoc, Nat.mul_assoc (fact k), Nat.mul_comm (fact (n - k - 1)) (n - k)]
      _ = fact k * fact (n - k) * binom n k := by rw [← hf]
      _ = fact n := h2
  rw [hlhs, hrhs]

/-- Unimodality of binomial coefficients: `C(n, k) ≤ C(n, ⌊n / 2⌋)`. -/
theorem binom_le_central (n k : Nat) : binom n k ≤ binom n (n / 2) := by
  by_cases hkn : n < k
  · rw [binom_eq_zero_of_lt hkn]; exact Nat.zero_le _
  · by_cases hle : k ≤ n / 2
    · -- Induct upward from k to n / 2 via d = n / 2 - k
      have hup : ∀ d j, j + d ≤ n / 2 → binom n j ≤ binom n (j + d) := by
        intro d
        induction d with
        | zero => intro j _; exact Nat.le_refl _
        | succ d ih =>
          intro j hjd
          have hstep : binom n (j + d) ≤ binom n (j + d + 1) := by
            have hmul := binom_step_mul n (j + d) (by omega)
            have hcmp : j + d + 1 ≤ n - (j + d) := by omega
            have h1 : (j + d + 1) * binom n (j + d) ≤ (n - (j + d)) * binom n (j + d) :=
              Nat.mul_le_mul_right _ hcmp
            rw [← hmul] at h1
            exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos (j + d))
          exact Nat.le_trans (ih j (by omega)) hstep
      have h := hup (n / 2 - k) k (by omega)
      have heq : k + (n / 2 - k) = n / 2 := by omega
      rw [heq] at h; exact h
    · -- Use symmetry binom n k = binom n (n - k) and n - k ≤ n / 2
      rw [← binom_symm n k (by omega)]
      have hle' : n - k ≤ n / 2 := by omega
      have hup : ∀ d j, j + d ≤ n / 2 → binom n j ≤ binom n (j + d) := by
        intro d
        induction d with
        | zero => intro j _; exact Nat.le_refl _
        | succ d ih =>
          intro j hjd
          have hstep : binom n (j + d) ≤ binom n (j + d + 1) := by
            have hmul := binom_step_mul n (j + d) (by omega)
            have hcmp : j + d + 1 ≤ n - (j + d) := by omega
            have h1 : (j + d + 1) * binom n (j + d) ≤ (n - (j + d)) * binom n (j + d) :=
              Nat.mul_le_mul_right _ hcmp
            rw [← hmul] at h1
            exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos (j + d))
          exact Nat.le_trans (ih j (by omega)) hstep
      have h := hup (n / 2 - (n - k)) (n - k) (by omega)
      have heq : (n - k) + (n / 2 - (n - k)) = n / 2 := by omega
      rw [heq] at h; exact h

theorem central_binom_step (k : Nat) :
    (k + 1) * binom (2 * k + 2) (k + 1) = 2 * (2 * k + 1) * binom (2 * k) k := by
  have h1 := succ_mul_binom (2 * k + 1) k
  have h2 := succ_mul_binom (2 * k) k
  have hsym : binom (2 * k + 1) k = binom (2 * k + 1) (k + 1) := by
    have hs := binom_symm (2 * k + 1) k (by omega)
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rw [hsub] at hs; exact hs.symm
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k)
  calc (k + 1) * ((k + 1) * binom (2 * k + 2) (k + 1))
      = (k + 1) * ((2 * k + 2) * binom (2 * k + 1) k) := by rw [h1]
    _ = (2 * k + 2) * ((k + 1) * binom (2 * k + 1) (k + 1)) := by
          rw [hsym, Nat.mul_left_comm]
    _ = (2 * k + 2) * ((2 * k + 1) * binom (2 * k) k) := by rw [h2]
    _ = (k + 1) * (2 * (2 * k + 1) * binom (2 * k) k) := by
          have h2k : 2 * k + 2 = (k + 1) * 2 := by omega
          rw [h2k, Nat.mul_assoc, Nat.mul_assoc]

/-- **Theorem 4.1 (Elementary Central Binomial Bound):**
    For all `k : Nat`, `(3 * k + 1) * C(2k, k)^2 ≤ 4^(2k)`.
    Proved by pure `Nat` induction via `(3k + 4)(2k + 1)^2 ≤ (3k + 1)(2k + 2)^2`
    (difference `= k ≥ 0`!). Zero floats, zero Stirling approximation. -/
theorem central_binom_sq_bound (k : Nat) :
    (3 * k + 1) * (binom (2 * k) k * binom (2 * k) k) ≤ 4 ^ (2 * k) := by
  induction k with
  | zero => decide
  | succ m ih =>
    have hpos : 0 < (m + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m)
    apply Nat.le_of_mul_le_mul_left _ hpos
    have hstep := central_binom_step m
    have h2m : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2m]
    have hlhs :
        (m + 1) * (m + 1) * ((3 * (m + 1) + 1) * (binom (2 * m + 2) (m + 1) * binom (2 * m + 2) (m + 1))) =
        (3 * m + 4) * (4 * ((2 * m + 1) * (2 * m + 1)) * (binom (2 * m) m * binom (2 * m) m)) := by
      have hsq :
          ((m + 1) * binom (2 * m + 2) (m + 1)) * ((m + 1) * binom (2 * m + 2) (m + 1)) =
          4 * ((2 * m + 1) * (2 * m + 1)) * (binom (2 * m) m * binom (2 * m) m) := by
        rw [hstep]
        have h4 : (2 * (2 * m + 1)) * (2 * (2 * m + 1)) = 4 * ((2 * m + 1) * (2 * m + 1)) := by
          have h22 : 4 = 2 * 2 := rfl
          rw [h22]; ac_rfl
        calc (2 * (2 * m + 1) * binom (2 * m) m) * (2 * (2 * m + 1) * binom (2 * m) m)
            = ((2 * (2 * m + 1)) * (2 * (2 * m + 1))) * (binom (2 * m) m * binom (2 * m) m) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm (binom (2 * m) m), ← Nat.mul_assoc,
                    ← Nat.mul_assoc]
          _ = 4 * ((2 * m + 1) * (2 * m + 1)) * (binom (2 * m) m * binom (2 * m) m) := by rw [h4]
      have h34 : 3 * (m + 1) + 1 = 3 * m + 4 := by omega
      rw [h34, Nat.mul_left_comm ((m + 1) * (m + 1)) (3 * m + 4)]
      congr 1
      calc (m + 1) * (m + 1) * (binom (2 * m + 2) (m + 1) * binom (2 * m + 2) (m + 1))
          = ((m + 1) * binom (2 * m + 2) (m + 1)) * ((m + 1) * binom (2 * m + 2) (m + 1)) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (m + 1) (binom (2 * m + 2) (m + 1)),
                  ← Nat.mul_assoc, ← Nat.mul_assoc]
        _ = 4 * ((2 * m + 1) * (2 * m + 1)) * (binom (2 * m) m * binom (2 * m) m) := hsq
    rw [hlhs]
    -- Elementary cubic inequality: (3m + 4)(2m + 1)^2 ≤ (3m + 1)(2m + 2)^2 (diff = m)
    have hpoly : (3 * m + 4) * ((2 * m + 1) * (2 * m + 1)) ≤
                 (3 * m + 1) * ((2 * m + 2) * (2 * m + 2)) := by
      have hL : (3 * m + 4) * ((2 * m + 1) * (2 * m + 1)) =
          12 * (m * m * m) + 28 * (m * m) + 19 * m + 4 := by
        have hsq : (2 * m + 1) * (2 * m + 1) = 4 * (m * m) + 4 * m + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          have : 2 * m * (2 * m) = 4 * (m * m) := by
            rw [Nat.mul_assoc 2, Nat.mul_left_comm m 2, ← Nat.mul_assoc 2 2]
          omega
        rw [hsq, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have t1 : 3 * m * (4 * (m * m)) = 12 * (m * m * m) := by
          rw [Nat.mul_assoc 3, Nat.mul_left_comm m 4, ← Nat.mul_assoc 3 4, Nat.mul_assoc m m m]
        have t2 : 3 * m * (4 * m) = 12 * (m * m) := by
          rw [Nat.mul_assoc 3, Nat.mul_left_comm m 4, ← Nat.mul_assoc 3 4]
        have t3 : 4 * (4 * (m * m)) = 16 * (m * m) := by rw [← Nat.mul_assoc]
        omega
      have hR : (3 * m + 1) * ((2 * m + 2) * (2 * m + 2)) =
          12 * (m * m * m) + 28 * (m * m) + 20 * m + 4 := by
        have hsq : (2 * m + 2) * (2 * m + 2) = 4 * (m * m) + 8 * m + 4 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have : 2 * m * (2 * m) = 4 * (m * m) := by
            rw [Nat.mul_assoc 2, Nat.mul_left_comm m 2, ← Nat.mul_assoc 2 2]
          omega
        rw [hsq, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]
        have t1 : 3 * m * (4 * (m * m)) = 12 * (m * m * m) := by
          rw [Nat.mul_assoc 3, Nat.mul_left_comm m 4, ← Nat.mul_assoc 3 4, Nat.mul_assoc m m m]
        have t2 : 3 * m * (8 * m) = 24 * (m * m) := by
          rw [Nat.mul_assoc 3, Nat.mul_left_comm m 8, ← Nat.mul_assoc 3 8]
        omega
      omega
    have h4pow : 4 ^ (2 * m + 2) = 16 * 4 ^ (2 * m) := by
      have : 4 ^ (2 * m + 2) = 4 ^ (2 * m) * 4 ^ 2 := Nat.pow_add 4 (2 * m) 2
      rw [this, Nat.mul_comm]
    have hstep1 :
        (3 * m + 4) * (4 * ((2 * m + 1) * (2 * m + 1)) * (binom (2 * m) m * binom (2 * m) m)) ≤
        (3 * m + 1) * (4 * ((2 * m + 2) * (2 * m + 2)) * (binom (2 * m) m * binom (2 * m) m)) := by
      have ha : (3 * m + 4) * (4 * ((2 * m + 1) * (2 * m + 1)) * (binom (2 * m) m * binom (2 * m) m)) =
          ((3 * m + 4) * ((2 * m + 1) * (2 * m + 1))) * (4 * (binom (2 * m) m * binom (2 * m) m)) := by ac_rfl
      have hb : (3 * m + 1) * (4 * ((2 * m + 2) * (2 * m + 2)) * (binom (2 * m) m * binom (2 * m) m)) =
          ((3 * m + 1) * ((2 * m + 2) * (2 * m + 2))) * (4 * (binom (2 * m) m * binom (2 * m) m)) := by ac_rfl
      rw [ha, hb]
      exact Nat.mul_le_mul_right _ hpoly
    have hstep2 :
        (3 * m + 1) * (4 * ((2 * m + 2) * (2 * m + 2)) * (binom (2 * m) m * binom (2 * m) m)) =
        ((m + 1) * (m + 1) * 16) * ((3 * m + 1) * (binom (2 * m) m * binom (2 * m) m)) := by
      have h16 : 4 * ((2 * m + 2) * (2 * m + 2)) = (m + 1) * (m + 1) * 16 := by
        have h2 : 2 * m + 2 = (m + 1) * 2 := by omega
        have h44 : 16 = 4 * (2 * 2) := rfl
        rw [h2, h44]; ac_rfl
      rw [h16]; ac_rfl
    rw [h4pow]
    calc (3 * m + 4) * (4 * ((2 * m + 1) * (2 * m + 1)) * (binom (2 * m) m * binom (2 * m) m))
        ≤ (3 * m + 1) * (4 * ((2 * m + 2) * (2 * m + 2)) * (binom (2 * m) m * binom (2 * m) m)) := hstep1
      _ = ((m + 1) * (m + 1) * 16) * ((3 * m + 1) * (binom (2 * m) m * binom (2 * m) m)) := hstep2
      _ ≤ ((m + 1) * (m + 1) * 16) * 4 ^ (2 * m) := Nat.mul_le_mul_left _ ih
      _ = (m + 1) * (m + 1) * (16 * 4 ^ (2 * m)) := Nat.mul_assoc _ _ _

theorem nat_le_of_sq_le_sq {x y : Nat} (h : x * x ≤ y * y) : x ≤ y := by
  by_cases hle : x ≤ y
  · exact hle
  · exfalso
    have hlt : y < x := by omega
    have hsq : y * y < x * x := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
    omega

theorem two_pow_sq (n : Nat) : 2 ^ n * 2 ^ n = 4 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    calc 2 ^ k * 2 * (2 ^ k * 2)
        = (2 ^ k * 2 ^ k) * 4 := by
            rw [Nat.mul_assoc (2 ^ k) 2, Nat.mul_left_comm 2 (2 ^ k), ← Nat.mul_assoc]
      _ = 4 ^ k * 4 := by rw [ih]

/-- Rational-free corollary of Theorem 4.1:
    Whenever `A^2 ≤ B^2 * (3 * k + 1)`, we have `A * C(2k, k) ≤ B * 2^(2k)`. -/
theorem central_binom_rational_ub {k A B : Nat} (h : A * A ≤ B * B * (3 * k + 1)) :
    A * binom (2 * k) k ≤ B * 2 ^ (2 * k) := by
  apply nat_le_of_sq_le_sq
  have h1 := central_binom_sq_bound k
  have h2 := two_pow_sq (2 * k)
  calc (A * binom (2 * k) k) * (A * binom (2 * k) k)
      = (A * A) * (binom (2 * k) k * binom (2 * k) k) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (binom (2 * k) k), ← Nat.mul_assoc, ← Nat.mul_assoc]
    _ ≤ (B * B * (3 * k + 1)) * (binom (2 * k) k * binom (2 * k) k) :=
          Nat.mul_le_mul_right _ h
    _ = (B * B) * ((3 * k + 1) * (binom (2 * k) k * binom (2 * k) k)) := Nat.mul_assoc _ _ _
    _ ≤ (B * B) * 4 ^ (2 * k) := Nat.mul_le_mul_left _ h1
    _ = (B * B) * (2 ^ (2 * k) * 2 ^ (2 * k)) := by rw [h2]
    _ = (B * 2 ^ (2 * k)) * (B * 2 ^ (2 * k)) := by ac_rfl

theorem central_binom_rational_ub_even {k A B : Nat} (h : A * A ≤ B * B * (3 * k + 1)) :
    A * binom (2 * k) ((2 * k) / 2) ≤ B * 2 ^ (2 * k) := by
  have hdiv : (2 * k) / 2 = k := by omega
  rw [hdiv]
  exact central_binom_rational_ub h

/-! ## Section 2: `Nat` Sums over `Fin n`, `SubSet n`, and Recursive Maximal Chains `sumChains` -/

def sumFinNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFinNat n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFinNat_succ (n : Nat) (f : Fin (n + 1) → Nat) :
    sumFinNat (n + 1) f =
    sumFinNat n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩ := rfl

theorem sumFinNat_zero (n : Nat) : sumFinNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumFinNat, ih]

theorem sumFinNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFinNat n f = sumFinNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinNat]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]

theorem sumFinNat_add (n : Nat) (f g : Fin n → Nat) :
    sumFinNat n (fun i => f i + g i) = sumFinNat n f + sumFinNat n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumFinNat, ih]; omega

theorem sumFinNat_mul_left (n : Nat) (c : Nat) (f : Fin n → Nat) :
    sumFinNat n (fun i => c * f i) = c * sumFinNat n f := by
  induction n with
  | zero => simp [sumFinNat]
  | succ k ih => simp only [sumFinNat, ih, Nat.mul_add]

theorem sumFinNat_mul_right (n : Nat) (c : Nat) (f : Fin n → Nat) :
    sumFinNat n (fun i => f i * c) = sumFinNat n f * c := by
  induction n with
  | zero => simp [sumFinNat]
  | succ k ih => simp only [sumFinNat, ih, Nat.add_mul]

theorem sumFinNat_const (n : Nat) (c : Nat) : sumFinNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFinNat]
  | succ k ih => simp only [sumFinNat, ih, Nat.succ_mul]

theorem sumFinNat_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFinNat n f ≤ sumFinNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumFinNat]
    exact Nat.add_le_add (ih fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (h ⟨k, Nat.lt_succ_self k⟩)

theorem sumFinNat_swap (m n : Nat) (f : Fin m → Fin n → Nat) :
    sumFinNat m (fun i => sumFinNat n (fun j => f i j)) =
    sumFinNat n (fun j => sumFinNat m (fun i => f i j)) := by
  induction m with
  | zero => simp only [sumFinNat, sumFinNat_zero]
  | succ k ih => simp only [sumFinNat, ih, ← sumFinNat_add]

theorem sumFinNat_single (n : Nat) (a : Fin n) (c : Nat) :
    sumFinNat n (fun i => if i = a then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    simp only [sumFinNat]
    by_cases ha : a.val < k
    · have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ a := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      rw [ite_neg hne, Nat.add_zero]
      have hcongr :
          sumFinNat k (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = a then c else 0) =
          sumFinNat k (fun i => if i = ⟨a.val, ha⟩ then c else 0) := by
        apply sumFinNat_congr; intro i
        by_cases hi : i.val = a.val
        · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = a := Fin.ext (by dsimp only; exact hi)
          have h2 : i = ⟨a.val, ha⟩ := Fin.ext (by dsimp only; exact hi)
          rw [ite_pos h1, ite_pos h2]
        · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ a := by
            intro h; have := congrArg Fin.val h; dsimp only at this; exact hi this
          have h2 : i ≠ ⟨a.val, ha⟩ := by
            intro h; have := congrArg Fin.val h; dsimp only at this; exact hi this
          rw [ite_neg h1, ite_neg h2]
      rw [hcongr, ih ⟨a.val, ha⟩]
    · have haeq : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = a := Fin.ext (by dsimp only; omega)
      rw [ite_pos haeq]
      have hzero :
          sumFinNat k (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = a then c else 0) = 0 := by
        refine (sumFinNat_congr fun i => ?_).trans (sumFinNat_zero k)
        have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ a := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        rw [ite_neg hne]
      rw [hzero, Nat.zero_add]

abbrev SubSet (n : Nat) := Fin n → Bool

def eqSubBool {n : Nat} (a b : SubSet n) : Bool :=
  (List.range n).all fun i => if h : i < n then a ⟨i, h⟩ == b ⟨i, h⟩ else true

theorem eqSubBool_eq_true_iff {n : Nat} (a b : SubSet n) : eqSubBool a b = true ↔ a = b := by
  unfold eqSubBool
  rw [List.all_eq_true]
  constructor
  · intro h
    funext i
    have hi := h i.val (List.mem_range.mpr i.isLt)
    simp only [i.isLt, ↓reduceDIte, beq_iff_eq] at hi
    exact hi
  · intro heq i hi
    have hlt := List.mem_range.mp hi
    simp only [hlt, ↓reduceDIte, beq_iff_eq, heq]

instance {n : Nat} : DecidableEq (SubSet n) := fun a b =>
  if h : eqSubBool a b = true then isTrue ((eqSubBool_eq_true_iff a b).mp h)
  else isFalse (fun heq => h ((eqSubBool_eq_true_iff a b).mpr heq))

def snocSub {n : Nat} (s : SubSet n) (b : Bool) : SubSet (n + 1) :=
  fun i => if h : i.val < n then s ⟨i.val, h⟩ else b

def initSub {n : Nat} (s : SubSet (n + 1)) : SubSet n :=
  fun i => s ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

theorem snocSub_init {n : Nat} (s : SubSet (n + 1)) :
    snocSub (initSub s) (s ⟨n, Nat.lt_succ_self n⟩) = s := by
  funext i
  unfold snocSub initSub
  by_cases h : i.val < n
  · simp [h]
  · simp only [h, ↓reduceDIte]
    have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
    rw [hi]

theorem snocSub_inj {n : Nat} {s1 s2 : SubSet n} {b1 b2 : Bool}
    (h : snocSub s1 b1 = snocSub s2 b2) : s1 = s2 ∧ b1 = b2 := by
  constructor
  · funext i
    have hi := congrFun h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    simp only [snocSub, i.isLt, ↓reduceDIte] at hi
    exact hi
  · have hn := congrFun h ⟨n, Nat.lt_succ_self n⟩
    simp only [snocSub, Nat.lt_irrefl, ↓reduceDIte] at hn
    exact hn

def sumSubsets : (n : Nat) → (SubSet n → Nat) → Nat
  | 0, f => f Fin.elim0
  | n + 1, f => sumSubsets n (fun s => f (snocSub s false)) + sumSubsets n (fun s => f (snocSub s true))

theorem sumSubsets_zero (n : Nat) : sumSubsets n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumSubsets, ih]

theorem sumSubsets_congr {n : Nat} {f g : SubSet n → Nat} (h : ∀ s, f s = g s) :
    sumSubsets n f = sumSubsets n g := by
  induction n with
  | zero => exact h Fin.elim0
  | succ k ih =>
    simp only [sumSubsets]
    rw [ih (fun s => h (snocSub s false)), ih (fun s => h (snocSub s true))]

theorem sumSubsets_add (n : Nat) (f g : SubSet n → Nat) :
    sumSubsets n (fun s => f s + g s) = sumSubsets n f + sumSubsets n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumSubsets, ih]; omega

theorem sumSubsets_mul_left (n : Nat) (c : Nat) (f : SubSet n → Nat) :
    sumSubsets n (fun s => c * f s) = c * sumSubsets n f := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumSubsets, ih, Nat.mul_add]

theorem sumSubsets_mul_right (n : Nat) (c : Nat) (f : SubSet n → Nat) :
    sumSubsets n (fun s => f s * c) = sumSubsets n f * c := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumSubsets, ih, Nat.add_mul]

theorem sumSubsets_le {n : Nat} {f g : SubSet n → Nat} (h : ∀ s, f s ≤ g s) :
    sumSubsets n f ≤ sumSubsets n g := by
  induction n with
  | zero => exact h Fin.elim0
  | succ k ih =>
    simp only [sumSubsets]
    exact Nat.add_le_add (ih fun s => h (snocSub s false)) (ih fun s => h (snocSub s true))

theorem sumSubsets_const_one (n : Nat) : sumSubsets n (fun _ => 1) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumSubsets, ih, Nat.pow_succ]; omega

theorem sumSubsets_const (n : Nat) (c : Nat) : sumSubsets n (fun _ => c) = 2 ^ n * c := by
  have h : (fun _ : SubSet n => c) = (fun _ => 1 * c) := by funext _; simp
  rw [h, sumSubsets_mul_right, sumSubsets_const_one]

theorem sumSubsets_sumFinNat_swap (m n : Nat) (f : SubSet m → Fin n → Nat) :
    sumSubsets m (fun s => sumFinNat n (fun j => f s j)) =
    sumFinNat n (fun j => sumSubsets m (fun s => f s j)) := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [sumSubsets, ih, ← sumFinNat_add]

theorem sumSubsets_single (n : Nat) (a : SubSet n) (c : Nat) :
    sumSubsets n (fun s => if s = a then c else 0) = c := by
  induction n with
  | zero =>
    simp only [sumSubsets]
    have heq : (Fin.elim0 : SubSet 0) = a := by funext i; exact Fin.elim0 i
    rw [ite_pos heq]
  | succ k ih =>
    simp only [sumSubsets]
    have ha := snocSub_init a
    cases hb : a ⟨k, Nat.lt_succ_self k⟩
    · rw [hb] at ha
      have hfalse : sumSubsets k (fun s => if snocSub s false = a then c else 0) = c := by
        refine (sumSubsets_congr fun s => ?_).trans (ih (initSub a))
        by_cases hs : s = initSub a
        · subst hs; rw [ite_pos ha, ite_pos rfl]
        · have hne : snocSub s false ≠ a := by
            intro h; rw [← ha] at h; exact hs (snocSub_inj h).1
          rw [ite_neg hne, ite_neg hs]
      have htrue : sumSubsets k (fun s => if snocSub s true = a then c else 0) = 0 := by
        refine (sumSubsets_congr fun s => ?_).trans (sumSubsets_zero k)
        have hne : snocSub s true ≠ a := by
          intro h; rw [← ha] at h
          have htf := (snocSub_inj h).2
          contradiction
        rw [ite_neg hne]
      rw [hfalse, htrue, Nat.add_zero]
    · rw [hb] at ha
      have hfalse : sumSubsets k (fun s => if snocSub s false = a then c else 0) = 0 := by
        refine (sumSubsets_congr fun s => ?_).trans (sumSubsets_zero k)
        have hne : snocSub s false ≠ a := by
          intro h; rw [← ha] at h
          have hft := (snocSub_inj h).2
          contradiction
        rw [ite_neg hne]
      have htrue : sumSubsets k (fun s => if snocSub s true = a then c else 0) = c := by
        refine (sumSubsets_congr fun s => ?_).trans (ih (initSub a))
        by_cases hs : s = initSub a
        · subst hs; rw [ite_pos ha, ite_pos rfl]
        · have hne : snocSub s true ≠ a := by
            intro h; rw [← ha] at h; exact hs (snocSub_inj h).1
          rw [ite_neg hne, ite_neg hs]
      rw [hfalse, htrue, Nat.zero_add]

def appendSub {n1 n2 : Nat} (x : SubSet n1) (y : SubSet n2) : SubSet (n1 + n2) :=
  fun i => if h : i.val < n1 then x ⟨i.val, h⟩ else y ⟨i.val - n1, by omega⟩

theorem appendSub_snoc {n1 n2 : Nat} (x : SubSet n1) (y : SubSet n2) (b : Bool) :
    appendSub x (snocSub y b) = snocSub (appendSub x y) b := by
  funext i
  unfold appendSub snocSub
  by_cases h1 : i.val < n1
  · have h2 : i.val < n1 + n2 := by omega
    simp [h1, h2]
  · by_cases h2 : i.val < n1 + n2
    · have h3 : i.val - n1 < n2 := by omega
      simp [h1, h2, h3]
    · have h3 : ¬ (i.val - n1 < n2) := by omega
      simp [h1, h2, h3]

theorem sumSubsets_split (n1 n2 : Nat) (f : SubSet (n1 + n2) → Nat) :
    sumSubsets (n1 + n2) f = sumSubsets n1 (fun x => sumSubsets n2 (fun y => f (appendSub x y))) := by
  induction n2 with
  | zero =>
    apply sumSubsets_congr; intro x
    simp only [sumSubsets]
    congr 1; funext i
    simp [appendSub]
  | succ k ih =>
    change sumSubsets (n1 + k + 1) f = _
    simp only [sumSubsets]
    rw [ih (fun s => f (snocSub s false)), ih (fun s => f (snocSub s true))]
    rw [← sumSubsets_add]
    apply sumSubsets_congr; intro x
    simp only [appendSub_snoc]

def cardSub {n : Nat} (s : SubSet n) : Nat :=
  sumFinNat n (fun i => if s i then 1 else 0)

def cardFamily {n : Nat} (F : SubSet n → Bool) : Nat :=
  sumSubsets n (fun s => if F s then 1 else 0)

def subLe {n : Nat} (a b : SubSet n) : Prop := ∀ i, a i = true → b i = true

def subLt {n : Nat} (a b : SubSet n) : Prop := subLe a b ∧ a ≠ b

def Antichain {n : Nat} (F : SubSet n → Bool) : Prop :=
  ∀ a b, F a = true → F b = true → subLe a b → a = b

def allTrue (n : Nat) : SubSet n := fun _ => true

theorem cardSub_le_n {n : Nat} (s : SubSet n) : cardSub s ≤ n := by
  unfold cardSub
  have h := sumFinNat_le (n := n) (f := fun i => if s i then 1 else 0) (g := fun _ => 1) (fun i => by
    cases s i <;> decide)
  rw [sumFinNat_const, Nat.mul_one] at h; exact h

theorem cardSub_allTrue (n : Nat) : cardSub (allTrue n) = n := by
  unfold cardSub allTrue
  simp only [↓reduceIte, sumFinNat_const, Nat.mul_one]

theorem countFalse_add_cardSub {n : Nat} (s : SubSet n) :
    sumFinNat n (fun i => if s i = false then 1 else 0) + cardSub s = n := by
  unfold cardSub
  rw [← sumFinNat_add]
  have h : (fun i : Fin n => (if s i = false then 1 else 0) + (if s i = true then 1 else 0)) =
      (fun _ => 1) := by
    funext i; cases s i <;> rfl
  rw [h, sumFinNat_const, Nat.mul_one]

theorem exists_false_of_ne_allTrue {n : Nat} {s : SubSet n} (h : s ≠ allTrue n) :
    ∃ i : Fin n, s i = false := by
  by_cases hex : ∃ i : Fin n, s i = false
  · exact hex
  · exfalso; apply h; funext i
    cases hsi : s i
    · exfalso; exact hex ⟨i, hsi⟩
    · rfl

theorem cardSub_lt_n_of_ne_allTrue {n : Nat} {s : SubSet n} (h : s ≠ allTrue n) :
    cardSub s < n := by
  obtain ⟨i0, hi0⟩ := exists_false_of_ne_allTrue h
  have hsum := countFalse_add_cardSub s
  have hpos : 1 ≤ sumFinNat n (fun i => if s i = false then 1 else 0) := by
    calc 1 = sumFinNat n (fun i => if i = i0 then 1 else 0) := (sumFinNat_single n i0 1).symm
      _ ≤ sumFinNat n (fun i => if s i = false then 1 else 0) := by
            apply sumFinNat_le; intro i
            by_cases hi : i = i0
            · subst hi; rw [ite_pos rfl, ite_pos hi0]; exact Nat.le_refl 1
            · rw [ite_neg hi]; exact Nat.zero_le _
  omega

/-! ### Recursive Maximal Chains `sumChains` and Proof of LYM & Sperner (Theorem 4.2) -/

abbrev Chain (n : Nat) := Fin (n + 1) → SubSet n

def insertBit {n : Nat} (i : Fin (n + 1)) (b : Bool) (s : SubSet n) : SubSet (n + 1) :=
  fun j =>
    if h1 : j.val < i.val then s ⟨j.val, by omega⟩
    else if h2 : j.val = i.val then b
    else s ⟨j.val - 1, by omega⟩

def deleteBit {n : Nat} (i : Fin (n + 1)) (s : SubSet (n + 1)) : SubSet n :=
  fun j =>
    if h : j.val < i.val then s ⟨j.val, by omega⟩
    else s ⟨j.val + 1, by omega⟩

theorem insertBit_at {n : Nat} (i : Fin (n + 1)) (b : Bool) (s : SubSet n) :
    insertBit i b s i = b := by
  unfold insertBit
  simp [Nat.lt_irrefl]

theorem deleteBit_insertBit {n : Nat} (i : Fin (n + 1)) (b : Bool) (s : SubSet n) :
    deleteBit i (insertBit i b s) = s := by
  funext j
  unfold deleteBit insertBit
  by_cases hj : j.val < i.val
  · simp [hj]
  · have h1 : ¬ (j.val + 1 < i.val) := by omega
    have h2 : ¬ (j.val + 1 = i.val) := by omega
    simp [hj, h1, h2]

theorem insertBit_deleteBit {n : Nat} (i : Fin (n + 1)) (b : Bool) (s : SubSet (n + 1))
    (hs : s i = b) : insertBit i b (deleteBit i s) = s := by
  funext j
  unfold insertBit deleteBit
  by_cases h1 : j.val < i.val
  · simp [h1]
  · by_cases h2 : j.val = i.val
    · have hji : j = i := Fin.ext h2
      subst hji; simp [Nat.lt_irrefl, hs]
    · have h3 : ¬ (j.val - 1 < i.val) := by omega
      have h4 : j.val - 1 + 1 = j.val := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
      congr 1; exact Fin.ext h4

theorem insertBit_false_eq_iff {n : Nat} (i : Fin (n + 1)) (s : SubSet n) (Y : SubSet (n + 1)) :
    insertBit i false s = Y ↔ Y i = false ∧ s = deleteBit i Y := by
  constructor
  · intro h
    subst h
    exact ⟨insertBit_at i false s, (deleteBit_insertBit i false s).symm⟩
  · rintro ⟨hy, hs⟩
    subst hs
    exact insertBit_deleteBit i false Y hy

/-- Deleting a coordinate `i` where `Y i = false` preserves cardinality `cardSub`. -/
theorem cardSub_deleteBit_of_false {n : Nat} (i : Fin (n + 1)) (Y : SubSet (n + 1))
    (hy : Y i = false) : cardSub (deleteBit i Y) = cardSub Y := by
  -- Prove general sum-splitting lemma for `sumFinNat (n + 1)` omitting index `i`
  have hgen : ∀ (m : Nat) (f : Fin (m + 1) → Nat) (k : Fin (m + 1)),
      sumFinNat (m + 1) f =
      f k + sumFinNat m (fun j => f (if h : j.val < k.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩)) := by
    intro m
    induction m with
    | zero =>
      intro f k
      have hk0 : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      subst hk0; simp [sumFinNat]
    | succ r ih =>
      intro f k
      by_cases hkr : k.val < r + 1
      · conv => lhs; rw [sumFinNat_succ (r + 1)]
        conv => rhs; rw [sumFinNat_succ r]
        let hk' : Fin (r + 1) := ⟨k.val, hkr⟩
        have hrec := ih (fun x => f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) hk'
        rw [hrec]
        have hlast : ¬ (r < k.val) := by omega
        have hlast_eq : (if h : r < k.val then (⟨r, by omega⟩ : Fin (r + 2)) else ⟨r + 1, by omega⟩) =
            ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ := by simp [hlast]
        rw [hlast_eq]
        have hinner :
            sumFinNat r (fun j => f (if h : j.val < k.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩)) =
            sumFinNat r (fun j => f ⟨(if h : j.val < hk'.val then (⟨j.val, by omega⟩ : Fin (r + 1))
              else ⟨j.val + 1, by omega⟩).val,
              Nat.lt_succ_of_lt (if h : j.val < hk'.val then (⟨j.val, by omega⟩ : Fin (r + 1))
                else ⟨j.val + 1, by omega⟩).isLt⟩) := by
          apply sumFinNat_congr; intro j
          by_cases hj : j.val < k.val <;> simp [hk', hj]
        have hfk : f ⟨hk'.val, Nat.lt_succ_of_lt hk'.isLt⟩ = f k := rfl
        rw [hinner, hfk]; omega
      · have hk_eq : k = ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ := Fin.ext (by dsimp only; omega)
        subst hk_eq
        rw [sumFinNat_succ (r + 1)]
        have hinner :
            sumFinNat (r + 1) (fun j => f (if h : j.val < (⟨r + 1, Nat.lt_succ_self (r + 1)⟩ : Fin (r + 2)).val
              then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩)) =
            sumFinNat (r + 1) (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) := by
          apply sumFinNat_congr; intro j
          have hj : j.val < r + 1 := j.isLt
          simp [hj]
        rw [hinner]; omega
  unfold cardSub
  rw [hgen n (fun x => if Y x then 1 else 0) i]
  rw [hy]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  apply sumFinNat_congr; intro j
  unfold deleteBit
  by_cases hj : j.val < i.val <;> simp [hj]

def liftChain {n : Nat} (i : Fin (n + 1)) (C : Chain n) : Chain (n + 1) :=
  fun k => if h : k.val < n + 1 then insertBit i false (C ⟨k.val, h⟩) else allTrue (n + 1)

def sumChains : (n : Nat) → (Chain n → Nat) → Nat
  | 0, f => f (fun _ => Fin.elim0)
  | n + 1, f => sumFinNat (n + 1) fun i => sumChains n fun C => f (liftChain i C)

theorem sumChains_congr {n : Nat} {f g : Chain n → Nat} (h : ∀ C, f C = g C) :
    sumChains n f = sumChains n g := by
  induction n with
  | zero => exact h _
  | succ k ih =>
    simp only [sumChains]
    apply sumFinNat_congr; intro i
    exact ih (fun C => h (liftChain i C))

theorem sumChains_add (n : Nat) (f g : Chain n → Nat) :
    sumChains n (fun C => f C + g C) = sumChains n f + sumChains n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumChains]
    rw [← sumFinNat_add]
    apply sumFinNat_congr; intro i
    exact ih _ _

theorem sumChains_mul_left (n : Nat) (c : Nat) (f : Chain n → Nat) :
    sumChains n (fun C => c * f C) = c * sumChains n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumChains, ← sumFinNat_mul_left]
    apply sumFinNat_congr; intro i
    exact ih _

theorem sumChains_const_one (n : Nat) : sumChains n (fun _ => 1) = fact n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumChains, ih, sumFinNat_const, fact]

theorem sumChains_sumFinNat_swap (m n : Nat) (f : Chain m → Fin n → Nat) :
    sumChains m (fun C => sumFinNat n (fun j => f C j)) =
    sumFinNat n (fun j => sumChains m (fun C => f C j)) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumChains]
    have h1 : ∀ i : Fin (k + 1),
        sumChains k (fun C => sumFinNat n (fun j => f (liftChain i C) j)) =
        sumFinNat n (fun j => sumChains k (fun C => f (liftChain i C) j)) :=
      fun i => ih (fun C j => f (liftChain i C) j)
    simp only [h1]
    exact sumFinNat_swap (k + 1) n _

theorem sumChains_sumSubsets_swap (m n : Nat) (f : Chain m → SubSet n → Nat) :
    sumChains m (fun C => sumSubsets n (fun s => f C s)) =
    sumSubsets n (fun s => sumChains m (fun C => f C s)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumSubsets]
    rw [sumChains_add, ih, ih]

def ValidChain {n : Nat} (C : Chain n) : Prop :=
  ∀ a b : Fin (n + 1), a.val < b.val → subLt (C a) (C b)

theorem liftChain_valid {n : Nat} (i : Fin (n + 1)) {C : Chain n} (hC : ValidChain C) :
    ValidChain (liftChain i C) := by
  intro a b hab
  unfold liftChain
  by_cases hb : b.val < n + 1
  · have ha : a.val < n + 1 := by omega
    simp only [ha, hb, ↓reduceDIte]
    have hlt := hC ⟨a.val, ha⟩ ⟨b.val, hb⟩ (by dsimp only; exact hab)
    constructor
    · intro j hj
      unfold insertBit at hj ⊢
      by_cases h1 : j.val < i.val
      · simp only [h1, ↓reduceDIte] at hj ⊢; exact hlt.1 _ hj
      · by_cases h2 : j.val = i.val
        · simp only [h2, Nat.lt_irrefl, ↓reduceDIte] at hj; contradiction
        · simp only [h1, h2, ↓reduceDIte] at hj ⊢; exact hlt.1 _ hj
    · intro heq
      apply hlt.2
      have := congrArg (deleteBit i) heq
      rw [deleteBit_insertBit, deleteBit_insertBit] at this
      exact this
  · have ha : a.val < n + 1 := by omega
    simp only [ha, hb, ↓reduceDIte]
    constructor
    · intro j _; rfl
    · intro heq
      have hi := congrFun heq i
      rw [insertBit_at] at hi
      contradiction

theorem sumChains_valid_le {n : Nat} {f g : Chain n → Nat}
    (h : ∀ C, ValidChain C → f C ≤ g C) : sumChains n f ≤ sumChains n g := by
  induction n with
  | zero =>
    apply h
    intro a b hab; omega
  | succ k ih =>
    simp only [sumChains]
    apply sumFinNat_le; intro i
    exact ih (fun C hC => h (liftChain i C) (liftChain_valid i hC))

/-- **Exact Chain Incidence Identity:** Every `Y ⊆ Fin n` lies on `|Y|! * (n - |Y|)!` maximal chains. -/
theorem sumChains_contains (n : Nat) (Y : SubSet n) :
    sumChains n (fun C => sumFinNat (n + 1) (fun k => if C k = Y then 1 else 0)) =
    fact (cardSub Y) * fact (n - cardSub Y) := by
  induction n with
  | zero =>
    simp only [sumChains, sumFinNat]
    have heq : (Fin.elim0 : SubSet 0) = Y := by funext i; exact Fin.elim0 i
    rw [ite_pos heq]
    have hc0 : cardSub Y = 0 := by
      have := cardSub_le_n Y; omega
    rw [hc0]; rfl
  | succ m ih =>
    simp only [sumChains]
    by_cases hall : Y = allTrue (m + 1)
    · subst hall
      rw [cardSub_allTrue, Nat.sub_self]
      have hterm : ∀ i : Fin (m + 1),
          sumChains m (fun C => sumFinNat (m + 2) (fun k => if liftChain i C k = allTrue (m + 1) then 1 else 0)) =
          fact m := by
        intro i
        rw [← sumChains_const_one m]
        apply sumChains_congr; intro C
        rw [sumFinNat_succ (m + 1)]
        have htop : liftChain i C ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = allTrue (m + 1) := by
          unfold liftChain; simp [Nat.lt_irrefl]
        rw [ite_pos htop]
        have hlow :
            sumFinNat (m + 1) (fun k => if liftChain i C ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ = allTrue (m + 1) then 1 else 0) = 0 := by
          refine (sumFinNat_congr fun k => ?_).trans (sumFinNat_zero (m + 1))
          have hne : liftChain i C ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ ≠ allTrue (m + 1) := by
            intro h
            have hi := congrFun h i
            unfold liftChain at hi
            simp only [k.isLt, ↓reduceDIte, insertBit_at] at hi
            contradiction
          rw [ite_neg hne]
        rw [hlow, Nat.zero_add]
      simp only [hterm, sumFinNat_const, fact, Nat.mul_one]
    · have hlt : cardSub Y < m + 1 := cardSub_lt_n_of_ne_allTrue hall
      have hterm : ∀ i : Fin (m + 1),
          sumChains m (fun C => sumFinNat (m + 2) (fun k => if liftChain i C k = Y then 1 else 0)) =
          (if Y i = false then 1 else 0) * (fact (cardSub Y) * fact (m - cardSub Y)) := by
        intro i
        by_cases hyi : Y i = false
        · rw [ite_pos hyi, Nat.one_mul]
          rw [← cardSub_deleteBit_of_false i Y hyi, ← ih (deleteBit i Y)]
          apply sumChains_congr; intro C
          rw [sumFinNat_succ (m + 1)]
          have htop : liftChain i C ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ ≠ Y := by
            intro h
            apply hall
            unfold liftChain at h; simp only [Nat.lt_irrefl, ↓reduceDIte] at h
            exact h.symm
          rw [ite_neg htop, Nat.add_zero]
          apply sumFinNat_congr; intro k
          unfold liftChain
          simp only [k.isLt, ↓reduceDIte]
          by_cases hck : C k = deleteBit i Y
          · have h1 := (insertBit_false_eq_iff i (C k) Y).mpr ⟨hyi, hck⟩
            rw [ite_pos h1, ite_pos hck]
          · have h1 : insertBit i false (C k) ≠ Y := by
              intro h; exact hck ((insertBit_false_eq_iff i (C k) Y).mp h).2
            rw [ite_neg h1, ite_neg hck]
        · rw [ite_neg hyi, Nat.zero_mul]
          have hzero : sumChains m (fun _ => 0) = 0 := by
            have := sumChains_mul_left m 0 (fun _ => 1)
            simpa using this
          refine (sumChains_congr fun C => ?_).trans hzero
          refine (sumFinNat_congr fun k => ?_).trans (sumFinNat_zero (m + 2))
          have hne : liftChain i C k ≠ Y := by
            intro h
            unfold liftChain at h
            by_cases hk : k.val < m + 1
            · simp only [hk, ↓reduceDIte] at h
              exact hyi ((insertBit_false_eq_iff i _ Y).mp h).1
            · simp only [hk, ↓reduceDIte] at h
              exact hall h.symm
          rw [ite_neg hne]
      simp only [hterm, sumFinNat_mul_right]
      have hcf := countFalse_add_cardSub Y
      have hcnt : sumFinNat (m + 1) (fun i => if Y i = false then 1 else 0) = m + 1 - cardSub Y := by omega
      rw [hcnt]
      have hf : (m + 1 - cardSub Y) * fact (m - cardSub Y) = fact (m + 1 - cardSub Y) := by
        have heq : m + 1 - cardSub Y = (m - cardSub Y) + 1 := by omega
        rw [heq]; rfl
      rw [Nat.mul_left_comm, hf]

def countInChain {n : Nat} (F : SubSet n → Bool) (C : Chain n) : Nat :=
  sumFinNat (n + 1) (fun k => if F (C k) then 1 else 0)

theorem sumChains_countInChain (n : Nat) (F : SubSet n → Bool) :
    sumChains n (fun C => countInChain F C) =
    sumSubsets n (fun Y => if F Y then fact (cardSub Y) * fact (n - cardSub Y) else 0) := by
  have h1 : ∀ C : Chain n,
      countInChain F C =
      sumSubsets n (fun Y => if F Y then sumFinNat (n + 1) (fun k => if C k = Y then 1 else 0) else 0) := by
    intro C
    unfold countInChain
    have hpt : ∀ k : Fin (n + 1),
        (if F (C k) then 1 else 0) =
        sumSubsets n (fun Y => if Y = C k then (if F Y then 1 else 0) else 0) := by
      intro k
      have hrew : (fun Y : SubSet n => if Y = C k then (if F Y then 1 else 0) else 0) =
          (fun Y => if Y = C k then (if F (C k) then 1 else 0) else 0) := by
        funext Y
        by_cases h : Y = C k
        · subst h; rfl
        · rw [ite_neg h, ite_neg h]
      rw [hrew, sumSubsets_single]
    have hswap :
        sumFinNat (n + 1) (fun k => if F (C k) then 1 else 0) =
        sumSubsets n (fun Y => sumFinNat (n + 1) (fun k => if Y = C k then (if F Y then 1 else 0) else 0)) := by
      rw [sumSubsets_sumFinNat_swap]
      exact sumFinNat_congr hpt
    rw [hswap]
    apply sumSubsets_congr; intro Y
    by_cases hFY : F Y = true
    · simp only [ite_pos hFY]
      apply sumFinNat_congr; intro k
      by_cases h : C k = Y
      · rw [ite_pos h, ite_pos h.symm]
      · rw [ite_neg h, ite_neg (Ne.symm h)]
    · simp only [ite_neg hFY]
      refine (sumFinNat_congr fun k => ?_).trans (sumFinNat_zero (n + 1))
      by_cases h : Y = C k
      · rw [ite_pos h]
      · rw [ite_neg h]
  rw [sumChains_congr h1, sumChains_sumSubsets_swap]
  apply sumSubsets_congr; intro Y
  by_cases hFY : F Y = true
  · rw [ite_pos hFY]
    have heq : sumChains n (fun C => if F Y = true then sumFinNat (n + 1) (fun k => if C k = Y then 1 else 0) else 0) =
        sumChains n (fun C => sumFinNat (n + 1) (fun k => if C k = Y then 1 else 0)) :=
      sumChains_congr (fun C => ite_pos hFY)
    rw [heq, sumChains_contains]
  · rw [ite_neg hFY]
    have hzero : sumChains n (fun _ => 0) = 0 := by
      have := sumChains_mul_left n 0 (fun _ => 1); simpa using this
    exact (sumChains_congr fun _ => ite_neg hFY).trans hzero

theorem countInChain_le_one_of_antichain {n : Nat} {F : SubSet n → Bool}
    (hA : Antichain F) {C : Chain n} (hC : ValidChain C) :
    countInChain F C ≤ 1 := by
  unfold countInChain
  have huniq : ∀ a b : Fin (n + 1), F (C a) = true → F (C b) = true → a = b := by
    intro a b ha hb
    by_cases hab : a.val < b.val
    · exfalso; exact (hC a b hab).2 (hA _ _ ha hb (hC a b hab).1)
    · by_cases hba : b.val < a.val
      · exfalso; exact (hC b a hba).2 (hA _ _ hb ha (hC b a hba).1)
      · exact Fin.ext (by omega)
  by_cases hex : ∃ a : Fin (n + 1), F (C a) = true
  · obtain ⟨a, ha⟩ := hex
    calc sumFinNat (n + 1) (fun k => if F (C k) = true then 1 else 0)
        ≤ sumFinNat (n + 1) (fun k => if k = a then 1 else 0) := by
            apply sumFinNat_le; intro k
            by_cases hk : F (C k) = true
            · rw [ite_pos hk, ite_pos (huniq k a hk ha)]; exact Nat.le_refl 1
            · rw [ite_neg hk]; exact Nat.zero_le _
      _ = 1 := sumFinNat_single (n + 1) a 1
  · have hz : sumFinNat (n + 1) (fun k => if F (C k) = true then 1 else 0) = 0 := by
      refine (sumFinNat_congr fun k => ?_).trans (sumFinNat_zero (n + 1))
      have hnk : ¬ (F (C k) = true) := fun h => hex ⟨k, h⟩
      rw [ite_neg hnk]
    rw [hz]; exact Nat.zero_le 1

/-- **Theorem 4.2a (Pure-Kernel LYM Inequality):**
    For every antichain `F ⊆ {0, 1}^n`:
      `∑_{Y ∈ F} |Y|! * (n - |Y|)! ≤ n!`. -/
theorem lym_inequality {n : Nat} {F : SubSet n → Bool} (hA : Antichain F) :
    sumSubsets n (fun Y => if F Y then fact (cardSub Y) * fact (n - cardSub Y) else 0) ≤ fact n := by
  rw [← sumChains_countInChain n F, ← sumChains_const_one n]
  exact sumChains_valid_le (fun C hC => countInChain_le_one_of_antichain hA hC)

/-- **Theorem 4.2b (Pure-Kernel Sperner's Theorem):**
    Every antichain `F ⊆ {0, 1}^n` has cardinality `|F| ≤ C(n, ⌊n / 2⌋)`. -/
theorem sperner_theorem {n : Nat} {F : SubSet n → Bool} (hA : Antichain F) :
    cardFamily F ≤ binom n (n / 2) := by
  apply Nat.le_of_mul_le_mul_left _ (fact_pos n)
  unfold cardFamily
  rw [← sumSubsets_mul_left]
  have hle :
      sumSubsets n (fun Y => fact n * (if F Y = true then 1 else 0)) ≤
      sumSubsets n (fun Y => binom n (n / 2) * (if F Y = true then fact (cardSub Y) * fact (n - cardSub Y) else 0)) := by
    apply sumSubsets_le; intro Y
    by_cases hFY : F Y = true
    · rw [ite_pos hFY, ite_pos hFY, Nat.mul_one]
      have hfb := fact_mul_binom n (cardSub Y) (cardSub_le_n Y)
      rw [← hfb, Nat.mul_comm (binom n (n / 2))]
      exact Nat.mul_le_mul_left _ (binom_le_central n (cardSub Y))
    · rw [ite_neg hFY, ite_neg hFY]; simp
  calc sumSubsets n (fun Y => fact n * if F Y = true then 1 else 0)
      ≤ sumSubsets n (fun Y => binom n (n / 2) * if F Y = true then fact (cardSub Y) * fact (n - cardSub Y) else 0) := hle
    _ = binom n (n / 2) * sumSubsets n (fun Y => if F Y = true then fact (cardSub Y) * fact (n - cardSub Y) else 0) :=
          sumSubsets_mul_left _ _ _
    _ ≤ binom n (n / 2) * fact n := Nat.mul_le_mul_left _ (lym_inequality hA)
    _ = fact n * binom n (n / 2) := Nat.mul_comm _ _

/-! ## Section 3: Bridge III — Binary Graham–Rothschild `m`-Parameter Words & Boolean Sublattices -/

/-- A strictly first-occurrence-ordered binary `m`-parameter word `W ∈ [{0, 1}](N choose m)`.
    Entry `0` = fixed `false`, `1` = fixed `true`, `2 + j` = wildcard `j : Fin m`. -/
structure ParamWord2 (N m : Nat) where
  word : Fin N → Fin (m + 2)
  minPos : Fin m → Fin N
  minPos_eq : ∀ j : Fin m, word (minPos j) = ⟨j.val + 2, by omega⟩
  minPos_least : ∀ (j : Fin m) (i : Fin N), word i = ⟨j.val + 2, by omega⟩ → (minPos j).val ≤ i.val
  minPos_lt : ∀ j1 j2 : Fin m, j1.val < j2.val → (minPos j1).val < (minPos j2).val

/-- Pointwise evaluation of a binary parameter-word symbol `v : Fin (m + 2)`. -/
def evalPW2Val {m : Nat} (v : Fin (m + 2)) (a : Fin m → Bool) : Bool :=
  if h0 : v.val = 0 then false
  else if h1 : v.val = 1 then true
  else a ⟨v.val - 2, by have := v.isLt; omega⟩

theorem evalPW2Val_zero {m : Nat} (a : Fin m → Bool) :
    evalPW2Val (⟨0, by omega⟩ : Fin (m + 2)) a = false := rfl

theorem evalPW2Val_one {m : Nat} (a : Fin m → Bool) :
    evalPW2Val (⟨1, by omega⟩ : Fin (m + 2)) a = true := rfl

theorem evalPW2Val_wild {m : Nat} (j : Fin m) (a : Fin m → Bool) :
    evalPW2Val (⟨j.val + 2, by omega⟩ : Fin (m + 2)) a = a j := by
  unfold evalPW2Val
  have h0 : ¬ (j.val + 2 = 0) := by omega
  have h1 : ¬ (j.val + 2 = 1) := by omega
  simp only [h0, h1, ↓reduceDIte]
  have hidx : (⟨j.val + 2 - 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
  rw [hidx]

/-- Substitution of binary assignment `a : Fin m → Bool` into `W : ParamWord2 N m`. -/
def substPW2 {N m : Nat} (W : ParamWord2 N m) (a : Fin m → Bool) : SubSet N :=
  fun i => evalPW2Val (W.word i) a

/-- A family `F : SubSet N → Bool` avoids `ParamWord2 N m` (i.e., `B_m`-free). -/
def AvoidsPW2 {N : Nat} (m : Nat) (F : SubSet N → Bool) : Prop :=
  ∀ W : ParamWord2 N m, ∃ a : Fin m → Bool, F (substPW2 W a) = false

/-- **Theorem 4.3a (`ParamWord2 N 1` = Strict Inclusions `A ⊊ B`):**
    A family `F ⊆ {0, 1}^N` avoids binary 1-parameter words iff `F` is an antichain. -/
theorem paramWord2_one_iff_antichain {N : Nat} (F : SubSet N → Bool) :
    AvoidsPW2 1 F ↔ Antichain F := by
  constructor
  · intro hav a b ha hb hle
    by_cases hab : a = b
    · exact hab
    · exfalso
      -- Find minimal index where a i = false and b i = true
      have hex : ∃ i : Fin N, a i = false ∧ b i = true := by
        by_cases h : ∃ i : Fin N, a i = false ∧ b i = true
        · exact h
        · exfalso; apply hab; funext i
          cases hai : a i
          · cases hbi : b i
            · rfl
            · exfalso; exact h ⟨i, hai, hbi⟩
          · exact (hle i hai).symm
      -- Find the minimum such index constructively over Fin N
      have hmin : ∃ i0 : Fin N, (a i0 = false ∧ b i0 = true) ∧
          ∀ i : Fin N, a i = false ∧ b i = true → i0.val ≤ i.val := by
        have hnat : ∀ k, (∃ i : Fin N, i.val ≤ k ∧ a i = false ∧ b i = true) →
            ∃ i0 : Fin N, (a i0 = false ∧ b i0 = true) ∧
              ∀ i : Fin N, a i = false ∧ b i = true → i0.val ≤ i.val := by
          intro k
          induction k with
          | zero =>
            rintro ⟨i, hi0, h1, h2⟩
            exact ⟨i, ⟨h1, h2⟩, fun j _ => by omega⟩
          | succ m ih =>
            rintro ⟨i, him, h1, h2⟩
            by_cases hexm : ∃ j : Fin N, j.val ≤ m ∧ a j = false ∧ b j = true
            · exact ih hexm
            · refine ⟨i, ⟨h1, h2⟩, fun j ⟨hj1, hj2⟩ => ?_⟩
              by_cases hjm : j.val ≤ m
              · exfalso; exact hexm ⟨j, hjm, hj1, hj2⟩
              · omega
        obtain ⟨i, h1, h2⟩ := hex
        exact hnat i.val ⟨i, Nat.le_refl _, h1, h2⟩
      obtain ⟨i0, ⟨hi0a, hi0b⟩, hi0_min⟩ := hmin
      let W : ParamWord2 N 1 :=
        { word := fun i =>
            if a i = false ∧ b i = true then ⟨2, by decide⟩
            else if a i = false then ⟨0, by decide⟩
            else ⟨1, by decide⟩
          minPos := fun _ => i0
          minPos_eq := fun j => by
            have hj : j.val = 0 := by omega
            simp only [hi0a, hi0b, and_self, ↓reduceIte]
            exact Fin.ext (by dsimp only; omega)
          minPos_least := fun j i hi => by
            have hj : j.val = 0 := by omega
            by_cases hc : a i = false ∧ b i = true
            · exact hi0_min i hc
            · exfalso
              rw [ite_neg hc] at hi
              by_cases ha' : a i = false
              · rw [ite_pos ha'] at hi
                have := congrArg Fin.val hi; dsimp only at this; omega
              · rw [ite_neg ha'] at hi
                have := congrArg Fin.val hi; dsimp only at this; omega
          minPos_lt := fun j1 j2 h => by omega }
      obtain ⟨x, hx⟩ := hav W
      cases hx0 : x ⟨0, Nat.zero_lt_one⟩
      · have hsub : substPW2 W x = a := by
          funext i
          unfold substPW2
          dsimp only [W]
          by_cases hc : a i = false ∧ b i = true
          · rw [ite_pos hc]
            have h2 := evalPW2Val_wild (⟨0, Nat.zero_lt_one⟩ : Fin 1) x
            rw [h2, hc.1, hx0]
          · rw [ite_neg hc]
            cases hai : a i
            · rw [ite_pos rfl]; rfl
            · rw [ite_neg (by decide)]; rfl
        rw [hsub, ha] at hx; contradiction
      · have hsub : substPW2 W x = b := by
          funext i
          unfold substPW2
          dsimp only [W]
          by_cases hc : a i = false ∧ b i = true
          · rw [ite_pos hc]
            have h2 := evalPW2Val_wild (⟨0, Nat.zero_lt_one⟩ : Fin 1) x
            rw [h2, hc.2, hx0]
          · rw [ite_neg hc]
            cases hai : a i
            · rw [ite_pos rfl]
              cases hbi : b i
              · rfl
              · exfalso; exact hc ⟨hai, hbi⟩
            · rw [ite_neg (by decide)]
              exact (hle i hai).symm
        rw [hsub, hb] at hx; contradiction
  · intro hA W
    let a0 : Fin 1 → Bool := fun _ => false
    let a1 : Fin 1 → Bool := fun _ => true
    have hle : subLe (substPW2 W a0) (substPW2 W a1) := by
      intro i hi
      unfold substPW2 evalPW2Val at hi ⊢
      by_cases h0 : (W.word i).val = 0
      · simp [h0] at hi
      · by_cases h1 : (W.word i).val = 1
        · simp [h1]
        · simp [h0, h1, a0] at hi
    have hne : substPW2 W a0 ≠ substPW2 W a1 := by
      intro heq
      have hm := congrFun heq (W.minPos ⟨0, Nat.zero_lt_one⟩)
      unfold substPW2 at hm
      rw [W.minPos_eq ⟨0, Nat.zero_lt_one⟩] at hm
      have h0 := evalPW2Val_wild (⟨0, Nat.zero_lt_one⟩ : Fin 1) a0
      have h1 := evalPW2Val_wild (⟨0, Nat.zero_lt_one⟩ : Fin 1) a1
      rw [h0, h1] at hm
      simp [a0, a1] at hm
    by_cases h0 : F (substPW2 W a0) = false
    · exact ⟨a0, h0⟩
    · by_cases h1 : F (substPW2 W a1) = false
      · exact ⟨a1, h1⟩
      · exfalso
        have ht0 : F (substPW2 W a0) = true := by cases h : F (substPW2 W a0) <;> simp_all
        have ht1 : F (substPW2 W a1) = true := by cases h : F (substPW2 W a1) <;> simp_all
        exact hne (hA _ _ ht0 ht1 hle)

/-- **Theorem 4.3b (Split-Cube Lift of Strictly-Ordered Parameter Words):**
    If `F` on `Fin (N1 + N2)` avoids `ParamWord2 (N1 + N2) (m + 1)`, then for EVERY strict
    inclusion `Y1 ⊊ Y2` on `Fin N2`, the fiber intersection `F_{Y1} ∩ F_{Y2}` on `Fin N1`
    avoids `ParamWord2 N1 m`! -/
theorem paramWord2_split_lift {N1 N2 m : Nat} {F : SubSet (N1 + N2) → Bool}
    (hF : AvoidsPW2 (m + 1) F) {Y1 Y2 : SubSet N2} (hY : subLt Y1 Y2) :
    AvoidsPW2 m (fun X => F (appendSub X Y1) && F (appendSub X Y2)) := by
  intro W1
  -- Find minimal index j0 : Fin N2 where Y1 j0 = false and Y2 j0 = true
  have hex : ∃ j : Fin N2, Y1 j = false ∧ Y2 j = true := by
    by_cases h : ∃ j : Fin N2, Y1 j = false ∧ Y2 j = true
    · exact h
    · exfalso; apply hY.2; funext j
      cases h1 : Y1 j
      · cases h2 : Y2 j
        · rfl
        · exfalso; exact h ⟨j, h1, h2⟩
      · exact (hY.1 j h1).symm
  have hmin : ∃ j0 : Fin N2, (Y1 j0 = false ∧ Y2 j0 = true) ∧
      ∀ j : Fin N2, Y1 j = false ∧ Y2 j = true → j0.val ≤ j.val := by
    have hnat : ∀ k, (∃ j : Fin N2, j.val ≤ k ∧ Y1 j = false ∧ Y2 j = true) →
        ∃ j0 : Fin N2, (Y1 j0 = false ∧ Y2 j0 = true) ∧
          ∀ j : Fin N2, Y1 j = false ∧ Y2 j = true → j0.val ≤ j.val := by
      intro k
      induction k with
      | zero => rintro ⟨j, hj0, h1, h2⟩; exact ⟨j, ⟨h1, h2⟩, fun j' _ => by omega⟩
      | succ r ih =>
        rintro ⟨j, hjr, h1, h2⟩
        by_cases hexr : ∃ j' : Fin N2, j'.val ≤ r ∧ Y1 j' = false ∧ Y2 j' = true
        · exact ih hexr
        · refine ⟨j, ⟨h1, h2⟩, fun j' ⟨hj1, hj2⟩ => ?_⟩
          by_cases hjr' : j'.val ≤ r
          · exfalso; exact hexr ⟨j', hjr', hj1, hj2⟩
          · omega
    obtain ⟨j, h1, h2⟩ := hex
    exact hnat j.val ⟨j, Nat.le_refl _, h1, h2⟩
  obtain ⟨j0, ⟨hj01, hj02⟩, hj0_min⟩ := hmin
  -- Construct strictly ordered W : ParamWord2 (N1 + N2) (m + 1)
  let W : ParamWord2 (N1 + N2) (m + 1) :=
    { word := fun i =>
        if h : i.val < N1 then
          ⟨(W1.word ⟨i.val, h⟩).val, by have := (W1.word ⟨i.val, h⟩).isLt; omega⟩
        else
          let j : Fin N2 := ⟨i.val - N1, by omega⟩
          if Y1 j = false ∧ Y2 j = true then ⟨m + 2, by omega⟩
          else if Y1 j = false then ⟨0, by omega⟩
          else ⟨1, by omega⟩
      minPos := fun t =>
        if h : t.val < m then
          ⟨(W1.minPos ⟨t.val, h⟩).val, by have := (W1.minPos ⟨t.val, h⟩).isLt; omega⟩
        else
          ⟨N1 + j0.val, by omega⟩
      minPos_eq := fun t => by
        by_cases ht : t.val < m
        · simp only [ht, ↓reduceDIte]
          have hlt : (W1.minPos ⟨t.val, ht⟩).val < N1 := (W1.minPos ⟨t.val, ht⟩).isLt
          simp only [hlt, ↓reduceDIte]
          exact Fin.ext (by
            have hEq := congrArg Fin.val (W1.minPos_eq ⟨t.val, ht⟩)
            dsimp only at hEq ⊢; exact hEq)
        · simp only [ht, ↓reduceDIte]
          have hge : ¬ (N1 + j0.val < N1) := by omega
          simp only [hge, ↓reduceDIte]
          have hj_eq : (⟨N1 + j0.val - N1, by omega⟩ : Fin N2) = j0 := Fin.ext (by dsimp only; omega)
          rw [hj_eq, ite_pos ⟨hj01, hj02⟩]
          exact Fin.ext (by dsimp only; omega)
      minPos_least := fun t i hi => by
        by_cases ht : t.val < m
        · simp only [ht, ↓reduceDIte]
          by_cases hi1 : i.val < N1
          · simp only [hi1, ↓reduceDIte] at hi
            have hw : W1.word ⟨i.val, hi1⟩ = ⟨t.val + 2, by omega⟩ :=
              Fin.ext (by have := congrArg Fin.val hi; dsimp only at this ⊢; exact this)
            exact W1.minPos_least ⟨t.val, ht⟩ ⟨i.val, hi1⟩ hw
          · have hlt : (W1.minPos ⟨t.val, ht⟩).val < N1 := (W1.minPos ⟨t.val, ht⟩).isLt
            omega
        · simp only [ht, ↓reduceDIte]
          have htm : t.val = m := by omega
          by_cases hi1 : i.val < N1
          · exfalso
            simp only [hi1, ↓reduceDIte] at hi
            have hval := congrArg Fin.val hi; dsimp only at hval
            have hlt := (W1.word ⟨i.val, hi1⟩).isLt
            omega
          · simp only [hi1, ↓reduceDIte] at hi
            let j : Fin N2 := ⟨i.val - N1, by omega⟩
            by_cases hc : Y1 j = false ∧ Y2 j = true
            · have hle := hj0_min j hc
              dsimp only [j] at hle; omega
            · exfalso
              rw [ite_neg hc] at hi
              by_cases h1 : Y1 j = false
              · rw [ite_pos h1] at hi
                have hval := congrArg Fin.val hi; dsimp only at hval; omega
              · rw [ite_neg h1] at hi
                have hval := congrArg Fin.val hi; dsimp only at hval; omega
      minPos_lt := fun t1 t2 h12 => by
        by_cases h2 : t2.val < m
        · have h1 : t1.val < m := by omega
          simp only [h1, h2, ↓reduceDIte]
          exact W1.minPos_lt ⟨t1.val, h1⟩ ⟨t2.val, h2⟩ h12
        · have h1 : t1.val < m := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hlt := (W1.minPos ⟨t1.val, h1⟩).isLt
          omega }
  obtain ⟨a, ha⟩ := hF W
  let a1 : Fin m → Bool := fun t => a ⟨t.val, by omega⟩
  refine ⟨a1, ?_⟩
  cases hlast : a ⟨m, Nat.lt_succ_self m⟩
  · have hsub : substPW2 W a = appendSub (substPW2 W1 a1) Y1 := by
      funext i
      unfold substPW2 appendSub
      dsimp only [W]
      by_cases hi1 : i.val < N1
      · simp only [hi1, ↓reduceDIte]
        unfold evalPW2Val
        by_cases hv0 : (W1.word ⟨i.val, hi1⟩).val = 0
        · simp [hv0]
        · by_cases hv1 : (W1.word ⟨i.val, hi1⟩).val = 1
          · simp [hv1]
          · simp [hv0, hv1, a1]
      · simp only [hi1, ↓reduceDIte]
        let j : Fin N2 := ⟨i.val - N1, by omega⟩
        by_cases hc : Y1 j = false ∧ Y2 j = true
        · rw [ite_pos hc]
          have h2 := evalPW2Val_wild (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) a
          rw [h2, hlast, hc.1]
        · rw [ite_neg hc]
          cases hy1 : Y1 j
          · rw [ite_pos rfl]; rfl
          · rw [ite_neg (by decide)]; rfl
    rw [hsub] at ha
    simp [ha]
  · have hsub : substPW2 W a = appendSub (substPW2 W1 a1) Y2 := by
      funext i
      unfold substPW2 appendSub
      dsimp only [W]
      by_cases hi1 : i.val < N1
      · simp only [hi1, ↓reduceDIte]
        unfold evalPW2Val
        by_cases hv0 : (W1.word ⟨i.val, hi1⟩).val = 0
        · simp [hv0]
        · by_cases hv1 : (W1.word ⟨i.val, hi1⟩).val = 1
          · simp [hv1]
          · simp [hv0, hv1, a1]
      · simp only [hi1, ↓reduceDIte]
        let j : Fin N2 := ⟨i.val - N1, by omega⟩
        by_cases hc : Y1 j = false ∧ Y2 j = true
        · rw [ite_pos hc]
          have h2 := evalPW2Val_wild (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) a
          rw [h2, hlast, hc.2]
        · rw [ite_neg hc]
          cases hy1 : Y1 j
          · rw [ite_pos rfl]
            cases hy2 : Y2 j
            · rfl
            · exfalso; exact hc ⟨hy1, hy2⟩
          · rw [ite_neg (by decide)]
            exact (hY.1 j hy1).symm
    rw [hsub] at ha
    simp [ha]

/-! ## Section 4: Discrete Cauchy–Schwarz & Split-Cube LYM–CS Step (Theorem 4.4) -/

theorem four_mul_le_add_sq (x y : Nat) : 4 * (x * y) ≤ (x + y) * (x + y) := by
  have hle : ∀ a b, a ≤ b → 4 * (a * b) ≤ (a + b) * (a + b) := by
    intro a b hab
    have hd : ∃ d, b = a + d := ⟨b - a, by omega⟩
    obtain ⟨d, rfl⟩ := hd
    have heq : (a + (a + d)) * (a + (a + d)) = 4 * (a * (a + d)) + d * d := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
          Nat.mul_add, Nat.mul_comm d a]; omega
    omega
  by_cases hxy : x ≤ y
  · exact hle x y hxy
  · rw [Nat.mul_comm x y, Nat.add_comm x y]
    exact hle y x (by omega)

theorem cs_combine {a b m1 m2 s1 s2 : Nat}
    (h1 : a * a ≤ m1 * s1) (h2 : b * b ≤ m2 * s2) :
    (a + b) * (a + b) ≤ (m1 + m2) * (s1 + s2) := by
  have hcross : 2 * (a * b) ≤ m1 * s2 + m2 * s1 := by
    apply nat_le_of_sq_le_sq
    calc (2 * (a * b)) * (2 * (a * b))
        = 4 * ((a * a) * (b * b)) := by
            have h4 : 4 = 2 * 2 := rfl; rw [h4]; ac_rfl
      _ ≤ 4 * ((m1 * s1) * (m2 * s2)) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul h1 h2)
      _ = 4 * ((m1 * s2) * (m2 * s1)) := by ac_rfl
      _ ≤ (m1 * s2 + m2 * s1) * (m1 * s2 + m2 * s1) := four_mul_le_add_sq _ _
  have hlhs : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a]; omega
  have hrhs : (m1 + m2) * (s1 + s2) = m1 * s1 + (m1 * s2 + m2 * s1) + m2 * s2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  omega

theorem cs_sumFinNat (n : Nat) (f : Fin n → Nat) :
    sumFinNat n f * sumFinNat n f ≤ n * sumFinNat n (fun i => f i * f i) := by
  induction n with
  | zero => simp [sumFinNat]
  | succ k ih =>
    simp only [sumFinNat]
    have h1 : f ⟨k, Nat.lt_succ_self k⟩ * f ⟨k, Nat.lt_succ_self k⟩ ≤
        1 * (f ⟨k, Nat.lt_succ_self k⟩ * f ⟨k, Nat.lt_succ_self k⟩) := by simp
    exact cs_combine (ih fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) h1

theorem cs_sumSubsets (n : Nat) (f : SubSet n → Nat) :
    sumSubsets n f * sumSubsets n f ≤ 2 ^ n * sumSubsets n (fun s => f s * f s) := by
  induction n with
  | zero => simp [sumSubsets]
  | succ k ih =>
    simp only [sumSubsets, Nat.pow_succ]
    have h2 : 2 ^ k * 2 = 2 ^ k + 2 ^ k := by omega
    rw [h2]
    exact cs_combine (ih fun s => f (snocSub s false)) (ih fun s => f (snocSub s true))

theorem cs_sumChains (n : Nat) (f : Chain n → Nat) :
    sumChains n f * sumChains n f ≤ fact n * sumChains n (fun C => f C * f C) := by
  induction n with
  | zero => simp [sumChains, fact]
  | succ k ih =>
    simp only [sumChains, fact]
    have h1 := cs_sumFinNat (k + 1) (fun i => sumChains k (fun C => f (liftChain i C)))
    have h2 :
        sumFinNat (k + 1) (fun i => sumChains k (fun C => f (liftChain i C)) * sumChains k (fun C => f (liftChain i C))) ≤
        sumFinNat (k + 1) (fun i => fact k * sumChains k (fun C => f (liftChain i C) * f (liftChain i C))) :=
      sumFinNat_le (fun i => ih fun C => f (liftChain i C))
    rw [sumFinNat_mul_left] at h2
    calc (sumFinNat (k + 1) fun i => sumChains k fun C => f (liftChain i C)) *
         (sumFinNat (k + 1) fun i => sumChains k fun C => f (liftChain i C))
        ≤ (k + 1) * sumFinNat (k + 1) (fun i => sumChains k (fun C => f (liftChain i C)) *
            sumChains k (fun C => f (liftChain i C))) := h1
      _ ≤ (k + 1) * (fact k * sumFinNat (k + 1) (fun i => sumChains k (fun C => f (liftChain i C) * f (liftChain i C)))) :=
            Nat.mul_le_mul_left _ h2
      _ = (k + 1) * fact k * sumFinNat (k + 1) (fun i => sumChains k (fun C => f (liftChain i C) * f (liftChain i C))) :=
            (Nat.mul_assoc _ _ _).symm

/-- `c * (c - 1) = ∑_{a ≠ b} I_a * I_b` for any `0/1` indicator sum `c = ∑_a I_a`. -/
theorem indicator_sum_sq_sub (k : Nat) (p : Fin k → Bool) :
    let s := sumFinNat k (fun a => if p a then 1 else 0)
    s * s = s + sumFinNat k (fun a => sumFinNat k (fun b => if a ≠ b ∧ p a = true ∧ p b = true then 1 else 0)) := by
  intro s
  have hexp : s * s =
      sumFinNat k (fun a => sumFinNat k (fun b => (if p a then 1 else 0) * (if p b then 1 else 0))) := by
    dsimp only [s]
    rw [← sumFinNat_mul_right]
    apply sumFinNat_congr; intro a
    rw [← sumFinNat_mul_left]
  rw [hexp]
  have hsplit : ∀ a b : Fin k,
      (if p a then 1 else 0) * (if p b then 1 else 0) =
      (if b = a then (if p a then 1 else 0) else 0) +
      (if a ≠ b ∧ p a = true ∧ p b = true then 1 else 0) := by
    intro a b
    by_cases hab : b = a
    · subst hab
      have hne : ¬ (b ≠ b ∧ p b = true ∧ p b = true) := fun ⟨h, _⟩ => h rfl
      rw [ite_pos rfl, ite_neg hne, Nat.add_zero]
      cases p b <;> rfl
    · rw [ite_neg hab, Nat.zero_add]
      have hba : a ≠ b := Ne.symm hab
      cases hpa : p a <;> cases hpb : p b <;> simp [hba]
  have hsum :
      sumFinNat k (fun a => sumFinNat k (fun b => (if p a then 1 else 0) * (if p b then 1 else 0))) =
      sumFinNat k (fun a => sumFinNat k (fun b => if b = a then (if p a then 1 else 0) else 0)) +
      sumFinNat k (fun a => sumFinNat k (fun b => if a ≠ b ∧ p a = true ∧ p b = true then 1 else 0)) := by
    simp only [hsplit, sumFinNat_add]
  rw [hsum]
  congr 1
  dsimp only [s]
  apply sumFinNat_congr; intro a
  exact sumFinNat_single k a (if p a then 1 else 0)

/-- **Theorem 4.4 (Split-Cube LYM–Cauchy–Schwarz Step):**
    Let `F` on `Fin (N1 + N2)` avoid `ParamWord2 (N1 + N2) (m + 1)`.
    Suppose every `ParamWord2 N1 m`-free family on `Fin N1` has size `≤ E1`.
    Let `M2 := binom N2 (N2 / 2)`.
    If `2^N1 * M2 ≤ cardFamily F`, then:
      `cardFamily F * (cardFamily F - 2^N1 * M2) ≤ 2^N1 * E1 * (M2 * M2) * (N2 * (N2 + 1))`. -/
theorem split_cube_lym_cs_step {N1 N2 m E1 : Nat} {F : SubSet (N1 + N2) → Bool}
    (hF : AvoidsPW2 (m + 1) F)
    (hE1 : ∀ G : SubSet N1 → Bool, AvoidsPW2 m G → cardFamily G ≤ E1)
    (hlarge : 2 ^ N1 * binom N2 (N2 / 2) ≤ cardFamily F) :
    let M2 := binom N2 (N2 / 2)
    cardFamily F * (cardFamily F - 2 ^ N1 * M2) ≤
      2 ^ N1 * E1 * (M2 * M2) * (N2 * (N2 + 1)) := by
  intro M2
  let fiberX : SubSet N1 → SubSet N2 → Bool := fun X Y => F (appendSub X Y)
  let S := sumSubsets N1 (fun X => sumChains N2 (fun C => countInChain (fiberX X) C))
  let Q := sumSubsets N1 (fun X => sumChains N2 (fun C => countInChain (fiberX X) C * countInChain (fiberX X) C))
  let M := 2 ^ N1 * fact N2
  -- Step 1: Lower bound on S via M2 * S ≥ fact N2 * cardFamily F
  have hS_lb : fact N2 * cardFamily F ≤ M2 * S := by
    unfold cardFamily
    rw [sumSubsets_split N1 N2, ← sumSubsets_mul_left]
    dsimp only [S]
    rw [← sumSubsets_mul_left]
    apply sumSubsets_le; intro X
    rw [sumChains_countInChain N2 (fiberX X)]
    rw [← sumSubsets_mul_left, ← sumSubsets_mul_left]
    apply sumSubsets_le; intro Y
    dsimp only [fiberX]
    by_cases hXY : F (appendSub X Y) = true
    · rw [ite_pos hXY, ite_pos hXY, Nat.mul_one]
      have hfb := fact_mul_binom N2 (cardSub Y) (cardSub_le_n Y)
      rw [← hfb, Nat.mul_comm M2]
      exact Nat.mul_le_mul_left _ (binom_le_central N2 (cardSub Y))
    · rw [ite_neg hXY, ite_neg hXY]; simp
  -- Step 2: Cauchy-Schwarz on (X, C): S^2 ≤ M * Q
  have hCS : S * S ≤ M * Q := by
    have h1 := cs_sumSubsets N1 (fun X => sumChains N2 (fun C => countInChain (fiberX X) C))
    have h2 :
        sumSubsets N1 (fun X => sumChains N2 (fun C => countInChain (fiberX X) C) *
          sumChains N2 (fun C => countInChain (fiberX X) C)) ≤
        sumSubsets N1 (fun X => fact N2 * sumChains N2 (fun C => countInChain (fiberX X) C * countInChain (fiberX X) C)) :=
      sumSubsets_le (fun X => cs_sumChains N2 (fun C => countInChain (fiberX X) C))
    rw [sumSubsets_mul_left] at h2
    calc S * S
        ≤ 2 ^ N1 * sumSubsets N1 (fun X => sumChains N2 (fun C => countInChain (fiberX X) C) *
            sumChains N2 (fun C => countInChain (fiberX X) C)) := h1
      _ ≤ 2 ^ N1 * (fact N2 * Q) := Nat.mul_le_mul_left _ h2
      _ = M * Q := (Nat.mul_assoc _ _ _).symm
  -- Step 3: Upper bound on Q - S = ∑_{C, X} c(c-1) ≤ fact N2 * N2 * (N2 + 1) * E1
  have hQ_ub : Q ≤ S + fact N2 * (N2 * (N2 + 1) * E1) := by
    let pairSum : SubSet N1 → Chain N2 → Nat := fun X C =>
      sumFinNat (N2 + 1) (fun a => sumFinNat (N2 + 1) (fun b =>
        if a ≠ b ∧ fiberX X (C a) = true ∧ fiberX X (C b) = true then 1 else 0))
    have hQ_eq : Q = S + sumSubsets N1 (fun X => sumChains N2 (fun C => pairSum X C)) := by
      dsimp only [Q, S]
      rw [← sumSubsets_add]
      apply sumSubsets_congr; intro X
      rw [← sumChains_add]
      apply sumChains_congr; intro C
      exact indicator_sum_sq_sub (N2 + 1) (fun a => fiberX X (C a))
    rw [hQ_eq]
    apply Nat.add_le_add_left
    -- Swap sumSubsets N1 and sumChains N2
    rw [← sumChains_sumSubsets_swap]
    have hchain_ub : ∀ C : Chain N2, ValidChain C →
        sumSubsets N1 (fun X => pairSum X C) ≤ N2 * (N2 + 1) * E1 := by
      intro C hC
      dsimp only [pairSum]
      rw [sumSubsets_sumFinNat_swap]
      have hinner : ∀ a : Fin (N2 + 1),
          sumSubsets N1 (fun X => sumFinNat (N2 + 1) (fun b =>
            if a ≠ b ∧ fiberX X (C a) = true ∧ fiberX X (C b) = true then 1 else 0)) ≤
          N2 * E1 := by
        intro a
        rw [sumSubsets_sumFinNat_swap]
        have hpt : ∀ b : Fin (N2 + 1),
            sumSubsets N1 (fun X => if a ≠ b ∧ fiberX X (C a) = true ∧ fiberX X (C b) = true then 1 else 0) ≤
            (if b ≠ a then 1 else 0) * E1 := by
          intro b
          by_cases hab : a ≠ b
          · rw [ite_pos (Ne.symm hab), Nat.one_mul]
            have heq :
                sumSubsets N1 (fun X => if a ≠ b ∧ fiberX X (C a) = true ∧ fiberX X (C b) = true then 1 else 0) =
                cardFamily (fun X => F (appendSub X (C a)) && F (appendSub X (C b))) := by
              unfold cardFamily; apply sumSubsets_congr; intro X
              dsimp only [fiberX]
              by_cases h1 : F (appendSub X (C a)) = true <;> by_cases h2 : F (appendSub X (C b)) = true <;>
                simp [hab, h1, h2]
            rw [heq]
            by_cases hlt : a.val < b.val
            · exact hE1 _ (paramWord2_split_lift hF (hC a b hlt))
            · have hgt : b.val < a.val := by
                have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
                omega
              have hcomm :
                  cardFamily (fun X => F (appendSub X (C a)) && F (appendSub X (C b))) =
                  cardFamily (fun X => F (appendSub X (C b)) && F (appendSub X (C a))) := by
                unfold cardFamily; apply sumSubsets_congr; intro X
                simp only [Bool.and_comm]
              rw [hcomm]
              exact hE1 _ (paramWord2_split_lift hF (hC b a hgt))
          · have hba : b = a := by
              by_cases h : b = a
              · exact h
              · exfalso; exact hab (Ne.symm h)
            rw [ite_neg (by simp [hba]), Nat.zero_mul]
            have hz : sumSubsets N1 (fun X => if a ≠ b ∧ fiberX X (C a) = true ∧ fiberX X (C b) = true then 1 else 0) = 0 := by
              refine (sumSubsets_congr fun X => ?_).trans (sumSubsets_zero N1)
              have hnot : ¬ (a ≠ b ∧ fiberX X (C a) = true ∧ fiberX X (C b) = true) := fun ⟨h, _⟩ => hab h
              rw [ite_neg hnot]
            rw [hz]; exact Nat.le_refl 0
        have hsum_le := sumFinNat_le hpt
        rw [sumFinNat_mul_right] at hsum_le
        have hcnt : sumFinNat (N2 + 1) (fun b => if b ≠ a then 1 else 0) = N2 := by
          have hadd : sumFinNat (N2 + 1) (fun b => if b ≠ a then 1 else 0) +
              sumFinNat (N2 + 1) (fun b => if b = a then 1 else 0) = N2 + 1 := by
            rw [← sumFinNat_add]
            have h1 : (fun b : Fin (N2 + 1) => (if b ≠ a then 1 else 0) + (if b = a then 1 else 0)) =
                (fun _ => 1) := by
              funext b; by_cases hb : b = a <;> simp [hb]
            rw [h1, sumFinNat_const, Nat.mul_one]
          rw [sumFinNat_single] at hadd; omega
        rw [hcnt] at hsum_le; exact hsum_le
      have htot := sumFinNat_le hinner
      rw [sumFinNat_const] at htot
      have hrew : (N2 + 1) * (N2 * E1) = N2 * (N2 + 1) * E1 := by
        rw [← Nat.mul_assoc, Nat.mul_comm (N2 + 1) N2]
      rw [hrew] at htot; exact htot
    calc sumChains N2 (fun C => sumSubsets N1 (fun X => pairSum X C))
        ≤ sumChains N2 (fun _ => N2 * (N2 + 1) * E1) := sumChains_valid_le hchain_ub
      _ = sumChains N2 (fun _ => (N2 * (N2 + 1) * E1) * 1) :=
            sumChains_congr (fun _ => (Nat.mul_one _).symm)
      _ = (N2 * (N2 + 1) * E1) * fact N2 := by rw [sumChains_mul_left, sumChains_const_one]
      _ = fact N2 * (N2 * (N2 + 1) * E1) := Nat.mul_comm _ _
  -- Step 4: Combine S^2 ≤ M * (S + fact N2 * N2*(N2+1)*E1) with M2 * S ≥ fact N2 * |F|
  -- Since M * S ≤ S^2 (Wait: we want (fact N2)^2 * |F| * (|F| - 2^N1 * M2) ≤ ...)
  have hS_ge_M : M ≤ S := by
    have hM2pos : 0 < M2 := by
      have hle := binom_le_central N2 0
      rw [binom_zero] at hle; exact Nat.lt_of_lt_of_le Nat.zero_lt_one hle
    apply Nat.le_of_mul_le_mul_left _ hM2pos
    have h1 : M2 * M = fact N2 * (2 ^ N1 * M2) := by dsimp only [M]; ac_rfl
    rw [h1]
    exact Nat.le_trans (Nat.mul_le_mul_left (fact N2) hlarge) hS_lb
  -- From hCS and hQ_ub: S * (S - M) ≤ M * fact N2 * (N2 * (N2 + 1) * E1)
  have hSS : S * (S - M) ≤ M * (fact N2 * (N2 * (N2 + 1) * E1)) := by
    have hmul := Nat.mul_le_mul_left M hQ_ub
    rw [Nat.mul_add] at hmul
    have hcomb := Nat.le_trans hCS hmul
    have hsub : S * (S - M) + S * M = S * S := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hS_ge_M]
    have hcomm : S * M = M * S := Nat.mul_comm S M
    omega
  -- Now multiply by M2^2 and cancel (fact N2)^2 > 0
  have hfn2pos : 0 < fact N2 * fact N2 := Nat.mul_pos (fact_pos N2) (fact_pos N2)
  apply Nat.le_of_mul_le_mul_left _ hfn2pos
  have hdiff_le : fact N2 * (cardFamily F - 2 ^ N1 * M2) ≤ M2 * (S - M) := by
    have h1 : fact N2 * (cardFamily F - 2 ^ N1 * M2) + fact N2 * (2 ^ N1 * M2) = fact N2 * cardFamily F := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hlarge]
    have h2 : M2 * (S - M) + M2 * M = M2 * S := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hS_ge_M]
    have h3 : fact N2 * (2 ^ N1 * M2) = M2 * M := by
      dsimp only [M]
      rw [Nat.mul_comm (fact N2), Nat.mul_assoc (2 ^ N1) M2, Nat.mul_comm M2 (fact N2),
          ← Nat.mul_assoc, Nat.mul_comm M2]
    omega
  calc fact N2 * fact N2 * (cardFamily F * (cardFamily F - 2 ^ N1 * M2))
      = (fact N2 * cardFamily F) * (fact N2 * (cardFamily F - 2 ^ N1 * M2)) := by
          rw [Nat.mul_assoc (fact N2), Nat.mul_left_comm (fact N2) (cardFamily F),
              ← Nat.mul_assoc, ← Nat.mul_assoc]
    _ ≤ (M2 * S) * (M2 * (S - M)) := Nat.mul_le_mul hS_lb hdiff_le
    _ = (M2 * M2) * (S * (S - M)) := by
          rw [Nat.mul_assoc M2, Nat.mul_left_comm S M2, ← Nat.mul_assoc, ← Nat.mul_assoc]
    _ ≤ (M2 * M2) * (M * (fact N2 * (N2 * (N2 + 1) * E1))) := Nat.mul_le_mul_left _ hSS
    _ = fact N2 * fact N2 * (2 ^ N1 * E1 * (M2 * M2) * (N2 * (N2 + 1))) := by
          dsimp only [M]
          have hA : (M2 * M2) * (2 ^ N1 * fact N2 * (fact N2 * (N2 * (N2 + 1) * E1))) =
              (fact N2 * fact N2) * (2 ^ N1 * (M2 * M2) * (N2 * (N2 + 1) * E1)) := by
            calc (M2 * M2) * (2 ^ N1 * fact N2 * (fact N2 * (N2 * (N2 + 1) * E1)))
                = (M2 * M2) * (2 ^ N1 * ((fact N2 * fact N2) * (N2 * (N2 + 1) * E1))) := by
                    rw [Nat.mul_assoc (2 ^ N1), Nat.mul_assoc (fact N2)]
              _ = (M2 * M2) * ((fact N2 * fact N2) * (2 ^ N1 * (N2 * (N2 + 1) * E1))) := by
                    rw [Nat.mul_left_comm (2 ^ N1)]
              _ = (fact N2 * fact N2) * ((M2 * M2) * (2 ^ N1 * (N2 * (N2 + 1) * E1))) := by
                    rw [Nat.mul_left_comm (M2 * M2)]
              _ = (fact N2 * fact N2) * (2 ^ N1 * (M2 * M2) * (N2 * (N2 + 1) * E1)) := by
                    rw [Nat.mul_left_comm (M2 * M2) (2 ^ N1), Nat.mul_assoc (2 ^ N1)]
          rw [hA]
          congr 1
          calc 2 ^ N1 * (M2 * M2) * (N2 * (N2 + 1) * E1)
              = 2 ^ N1 * (M2 * M2) * (E1 * (N2 * (N2 + 1))) := by rw [Nat.mul_comm (N2 * (N2 + 1)) E1]
            _ = 2 ^ N1 * ((M2 * M2) * E1) * (N2 * (N2 + 1)) := by
                  rw [Nat.mul_assoc (2 ^ N1), ← Nat.mul_assoc (M2 * M2) E1, ← Nat.mul_assoc]
            _ = 2 ^ N1 * E1 * (M2 * M2) * (N2 * (N2 + 1)) := by
                  rw [Nat.mul_comm (M2 * M2) E1, ← Nat.mul_assoc (2 ^ N1) E1]

/-! ## Section 5: Unified Density Collapse & Explicit Kernel Certificates (Theorem 4.5) -/

/-- **Unified Rational-Free Density Collapse Step (Non-Strict `E1` Bound):**
    If every `ParamWord2 N1 m`-free family on `N1` satisfies `A1 * |G| ≤ B1 * 2^N1`,
    and `A2 * C(N2, N2/2) ≤ B2 * 2^N2` (with `0 < A1, 0 < B2, 0 < Q`),
    and `Q * B2 < P * A2`,
    and `B1 * Q * Q * (B2 * B2) * (N2 * (N2 + 1)) < A1 * P * A2 * (P * A2 - Q * B2)`,
    then EVERY `ParamWord2 (N1 + N2) (m + 1)`-free family `F` on `N1 + N2` satisfies
      `Q * cardFamily F < P * 2^(N1 + N2)`. -/
theorem density_collapse_step {N1 N2 m P Q A1 B1 A2 B2 : Nat}
    (hA1pos : 0 < A1) (hA2pos : 0 < A2) (hQpos : 0 < Q)
    (hE1 : ∀ G : SubSet N1 → Bool, AvoidsPW2 m G → A1 * cardFamily G ≤ B1 * 2 ^ N1)
    (hM2 : A2 * binom N2 (N2 / 2) ≤ B2 * 2 ^ N2)
    (hgt : Q * B2 < P * A2)
    (hcert : B1 * (Q * Q) * (B2 * B2) * (N2 * (N2 + 1)) < A1 * P * A2 * (P * A2 - Q * B2))
    {F : SubSet (N1 + N2) → Bool} (hF : AvoidsPW2 (m + 1) F) :
    Q * cardFamily F < P * 2 ^ (N1 + N2) := by
  by_cases hlt : Q * cardFamily F < P * 2 ^ (N1 + N2)
  · exact hlt
  · exfalso
    have hge : P * 2 ^ (N1 + N2) ≤ Q * cardFamily F := by omega
    let M2 := binom N2 (N2 / 2)
    have h2pow : 2 ^ (N1 + N2) = 2 ^ N1 * 2 ^ N2 := Nat.pow_add 2 N1 N2
    rw [h2pow] at hge
    -- Show 2^N1 * M2 ≤ cardFamily F
    have hlarge : 2 ^ N1 * M2 ≤ cardFamily F := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hQpos hA2pos)
      calc Q * A2 * (2 ^ N1 * M2)
          = Q * 2 ^ N1 * (A2 * M2) := by ac_rfl
        _ ≤ Q * 2 ^ N1 * (B2 * 2 ^ N2) := Nat.mul_le_mul_left _ hM2
        _ = (Q * B2) * (2 ^ N1 * 2 ^ N2) := by ac_rfl
        _ ≤ (P * A2) * (2 ^ N1 * 2 ^ N2) := Nat.mul_le_mul_right _ (Nat.le_of_lt hgt)
        _ = A2 * (P * (2 ^ N1 * 2 ^ N2)) := by ac_rfl
        _ ≤ A2 * (Q * cardFamily F) := Nat.mul_le_mul_left _ hge
        _ = Q * A2 * cardFamily F := by ac_rfl
    let E1 := (B1 * 2 ^ N1) / A1
    have hE1_ub : ∀ G : SubSet N1 → Bool, AvoidsPW2 m G → cardFamily G ≤ E1 := by
      intro G hG
      have hle := hE1 G hG
      have hdiv := Nat.div_le_div_right (c := A1) hle
      rw [Nat.mul_comm A1, Nat.mul_div_cancel _ hA1pos] at hdiv
      exact hdiv
    have hA1E1 : A1 * E1 ≤ B1 * 2 ^ N1 := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self (B1 * 2 ^ N1) A1
    have hstep := split_cube_lym_cs_step hF hE1_ub hlarge
    have hdiff : (P * A2 - Q * B2) * (2 ^ N1 * 2 ^ N2) ≤ Q * A2 * (cardFamily F - 2 ^ N1 * M2) := by
      have h1 : Q * A2 * (cardFamily F - 2 ^ N1 * M2) + Q * A2 * (2 ^ N1 * M2) = Q * A2 * cardFamily F := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hlarge]
      have h2 : (P * A2 - Q * B2) * (2 ^ N1 * 2 ^ N2) + (Q * B2) * (2 ^ N1 * 2 ^ N2) =
          (P * A2) * (2 ^ N1 * 2 ^ N2) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hgt)]
      have h3 : (P * A2) * (2 ^ N1 * 2 ^ N2) ≤ Q * A2 * cardFamily F := by
        calc (P * A2) * (2 ^ N1 * 2 ^ N2)
            = A2 * (P * (2 ^ N1 * 2 ^ N2)) := by ac_rfl
          _ ≤ A2 * (Q * cardFamily F) := Nat.mul_le_mul_left _ hge
          _ = Q * A2 * cardFamily F := by ac_rfl
      have h4 : Q * A2 * (2 ^ N1 * M2) ≤ (Q * B2) * (2 ^ N1 * 2 ^ N2) := by
        calc Q * A2 * (2 ^ N1 * M2)
            = Q * 2 ^ N1 * (A2 * M2) := by ac_rfl
          _ ≤ Q * 2 ^ N1 * (B2 * 2 ^ N2) := Nat.mul_le_mul_left _ hM2
          _ = (Q * B2) * (2 ^ N1 * 2 ^ N2) := by ac_rfl
      omega
    have hmul_step := Nat.mul_le_mul_left (A1 * (Q * Q) * (A2 * A2)) hstep
    have hlhs_lb :
        (A1 * P * A2 * (P * A2 - Q * B2)) * ((2 ^ N1 * 2 ^ N2) * (2 ^ N1 * 2 ^ N2)) ≤
        A1 * (Q * Q) * (A2 * A2) * (cardFamily F * (cardFamily F - 2 ^ N1 * M2)) := by
      have hprod := Nat.mul_le_mul hge hdiff
      have hmulA := Nat.mul_le_mul_left (A1 * A2) hprod
      have hL : A1 * A2 * (P * (2 ^ N1 * 2 ^ N2) * ((P * A2 - Q * B2) * (2 ^ N1 * 2 ^ N2))) =
          (A1 * P * A2 * (P * A2 - Q * B2)) * ((2 ^ N1 * 2 ^ N2) * (2 ^ N1 * 2 ^ N2)) := by ac_rfl
      have hR : A1 * A2 * (Q * cardFamily F * (Q * A2 * (cardFamily F - 2 ^ N1 * M2))) =
          A1 * (Q * Q) * (A2 * A2) * (cardFamily F * (cardFamily F - 2 ^ N1 * M2)) := by ac_rfl
      rw [← hL, ← hR]; exact hmulA
    have hrhs_ub :
        A1 * (Q * Q) * (A2 * A2) * (2 ^ N1 * E1 * (M2 * M2) * (N2 * (N2 + 1))) ≤
        (B1 * (Q * Q) * (B2 * B2) * (N2 * (N2 + 1))) * ((2 ^ N1 * 2 ^ N2) * (2 ^ N1 * 2 ^ N2)) := by
      have hM2sq : (A2 * A2) * (M2 * M2) ≤ (B2 * B2) * (2 ^ N2 * 2 ^ N2) := by
        have h := Nat.mul_le_mul hM2 hM2
        have hL : (A2 * M2) * (A2 * M2) = (A2 * A2) * (M2 * M2) := by ac_rfl
        have hR : (B2 * 2 ^ N2) * (B2 * 2 ^ N2) = (B2 * B2) * (2 ^ N2 * 2 ^ N2) := by ac_rfl
        rw [← hL, ← hR]; exact h
      have hprod := Nat.mul_le_mul hA1E1 hM2sq
      have hmul := Nat.mul_le_mul_left ((Q * Q) * 2 ^ N1 * (N2 * (N2 + 1))) hprod
      have hL :
          (Q * Q) * 2 ^ N1 * (N2 * (N2 + 1)) * (A1 * E1 * (A2 * A2 * (M2 * M2))) =
          A1 * (Q * Q) * (A2 * A2) * (2 ^ N1 * E1 * (M2 * M2) * (N2 * (N2 + 1))) := by ac_rfl
      have hR :
          (Q * Q) * 2 ^ N1 * (N2 * (N2 + 1)) * (B1 * 2 ^ N1 * (B2 * B2 * (2 ^ N2 * 2 ^ N2))) =
          (B1 * (Q * Q) * (B2 * B2) * (N2 * (N2 + 1))) * ((2 ^ N1 * 2 ^ N2) * (2 ^ N1 * 2 ^ N2)) := by ac_rfl
      rw [← hL, ← hR]; exact hmul
    have hcomb := Nat.le_trans hlhs_lb (Nat.le_trans hmul_step hrhs_ub)
    have hZpos : 0 < (2 ^ N1 * 2 ^ N2) * (2 ^ N1 * 2 ^ N2) :=
      Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos N1) (Nat.two_pow_pos N2))
                  (Nat.mul_pos (Nat.two_pow_pos N1) (Nat.two_pow_pos N2))
    have hle_final := Nat.le_of_mul_le_mul_right hcomb hZpos
    omega

/-- **Strict-E1 Variant of Density Collapse** (allows `≤` in the numeric check when `A1 * |G| < B1 * 2^N1`
    is strict — hits the exact zero-slack 3D threshold `29,403,603,081,053`!). -/
theorem density_collapse_step_strict {N1 N2 m P Q A1 B1 A2 B2 : Nat}
    (hA1pos : 0 < A1) (hA2pos : 0 < A2) (hQpos : 0 < Q) (hN2pos : 0 < N2)
    (hE1 : ∀ G : SubSet N1 → Bool, AvoidsPW2 m G → A1 * cardFamily G < B1 * 2 ^ N1)
    (hM2 : A2 * binom N2 (N2 / 2) ≤ B2 * 2 ^ N2)
    (hgt : Q * B2 < P * A2)
    (hcert : B1 * (Q * Q) * (B2 * B2) * (N2 * (N2 + 1)) ≤ A1 * P * A2 * (P * A2 - Q * B2))
    {F : SubSet (N1 + N2) → Bool} (hF : AvoidsPW2 (m + 1) F) :
    Q * cardFamily F < P * 2 ^ (N1 + N2) := by
  by_cases hlt : Q * cardFamily F < P * 2 ^ (N1 + N2)
  · exact hlt
  · exfalso
    have hge : P * 2 ^ (N1 + N2) ≤ Q * cardFamily F := by omega
    let M2 := binom N2 (N2 / 2)
    have h2pow : 2 ^ (N1 + N2) = 2 ^ N1 * 2 ^ N2 := Nat.pow_add 2 N1 N2
    rw [h2pow] at hge
    have hlarge : 2 ^ N1 * M2 ≤ cardFamily F := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hQpos hA2pos)
      calc Q * A2 * (2 ^ N1 * M2)
          = Q * 2 ^ N1 * (A2 * M2) := by ac_rfl
        _ ≤ Q * 2 ^ N1 * (B2 * 2 ^ N2) := Nat.mul_le_mul_left _ hM2
        _ = (Q * B2) * (2 ^ N1 * 2 ^ N2) := by ac_rfl
        _ ≤ (P * A2) * (2 ^ N1 * 2 ^ N2) := Nat.mul_le_mul_right _ (Nat.le_of_lt hgt)
        _ = A2 * (P * (2 ^ N1 * 2 ^ N2)) := by ac_rfl
        _ ≤ A2 * (Q * cardFamily F) := Nat.mul_le_mul_left _ hge
        _ = Q * A2 * cardFamily F := by ac_rfl
    have hB1pos : 0 < B1 * 2 ^ N1 := by
      have h0 := hE1 (fun _ => false) (fun W => ⟨fun _ => false, rfl⟩)
      omega
    let E1 := (B1 * 2 ^ N1 - 1) / A1
    have hE1_ub : ∀ G : SubSet N1 → Bool, AvoidsPW2 m G → cardFamily G ≤ E1 := by
      intro G hG
      have hle : A1 * cardFamily G ≤ B1 * 2 ^ N1 - 1 := by
        have := hE1 G hG; omega
      have hdiv := Nat.div_le_div_right (c := A1) hle
      rw [Nat.mul_comm A1, Nat.mul_div_cancel _ hA1pos] at hdiv
      exact hdiv
    have hA1E1_lt : A1 * E1 < B1 * 2 ^ N1 := by
      have hle : A1 * E1 ≤ B1 * 2 ^ N1 - 1 := by
        rw [Nat.mul_comm]; exact Nat.div_mul_le_self (B1 * 2 ^ N1 - 1) A1
      omega
    have hstep := split_cube_lym_cs_step hF hE1_ub hlarge
    have hdiff : (P * A2 - Q * B2) * (2 ^ N1 * 2 ^ N2) ≤ Q * A2 * (cardFamily F - 2 ^ N1 * M2) := by
      have h1 : Q * A2 * (cardFamily F - 2 ^ N1 * M2) + Q * A2 * (2 ^ N1 * M2) = Q * A2 * cardFamily F := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hlarge]
      have h2 : (P * A2 - Q * B2) * (2 ^ N1 * 2 ^ N2) + (Q * B2) * (2 ^ N1 * 2 ^ N2) =
          (P * A2) * (2 ^ N1 * 2 ^ N2) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hgt)]
      have h3 : (P * A2) * (2 ^ N1 * 2 ^ N2) ≤ Q * A2 * cardFamily F := by
        calc (P * A2) * (2 ^ N1 * 2 ^ N2)
            = A2 * (P * (2 ^ N1 * 2 ^ N2)) := by ac_rfl
          _ ≤ A2 * (Q * cardFamily F) := Nat.mul_le_mul_left _ hge
          _ = Q * A2 * cardFamily F := by ac_rfl
      have h4 : Q * A2 * (2 ^ N1 * M2) ≤ (Q * B2) * (2 ^ N1 * 2 ^ N2) := by
        calc Q * A2 * (2 ^ N1 * M2)
            = Q * 2 ^ N1 * (A2 * M2) := by ac_rfl
          _ ≤ Q * 2 ^ N1 * (B2 * 2 ^ N2) := Nat.mul_le_mul_left _ hM2
          _ = (Q * B2) * (2 ^ N1 * 2 ^ N2) := by ac_rfl
      omega
    have hmul_step := Nat.mul_le_mul_left (A1 * (Q * Q) * (A2 * A2)) hstep
    have hlhs_lb :
        (A1 * P * A2 * (P * A2 - Q * B2)) * ((2 ^ N1 * 2 ^ N2) * (2 ^ N1 * 2 ^ N2)) ≤
        A1 * (Q * Q) * (A2 * A2) * (cardFamily F * (cardFamily F - 2 ^ N1 * M2)) := by
      have hprod := Nat.mul_le_mul hge hdiff
      have hmulA := Nat.mul_le_mul_left (A1 * A2) hprod
      have hL : A1 * A2 * (P * (2 ^ N1 * 2 ^ N2) * ((P * A2 - Q * B2) * (2 ^ N1 * 2 ^ N2))) =
          (A1 * P * A2 * (P * A2 - Q * B2)) * ((2 ^ N1 * 2 ^ N2) * (2 ^ N1 * 2 ^ N2)) := by ac_rfl
      have hR : A1 * A2 * (Q * cardFamily F * (Q * A2 * (cardFamily F - 2 ^ N1 * M2))) =
          A1 * (Q * Q) * (A2 * A2) * (cardFamily F * (cardFamily F - 2 ^ N1 * M2)) := by ac_rfl
      rw [← hL, ← hR]; exact hmulA
    have hrhs_lt :
        A1 * (Q * Q) * (A2 * A2) * (2 ^ N1 * E1 * (M2 * M2) * (N2 * (N2 + 1))) <
        (B1 * (Q * Q) * (B2 * B2) * (N2 * (N2 + 1))) * ((2 ^ N1 * 2 ^ N2) * (2 ^ N1 * 2 ^ N2)) := by
      have hM2sq : (A2 * A2) * (M2 * M2) ≤ (B2 * B2) * (2 ^ N2 * 2 ^ N2) := by
        have h := Nat.mul_le_mul hM2 hM2
        have hL : (A2 * M2) * (A2 * M2) = (A2 * A2) * (M2 * M2) := by ac_rfl
        have hR : (B2 * 2 ^ N2) * (B2 * 2 ^ N2) = (B2 * B2) * (2 ^ N2 * 2 ^ N2) := by ac_rfl
        rw [← hL, ← hR]; exact h
      have hM2pos : 0 < M2 := by
        have hle := binom_le_central N2 0
        rw [binom_zero] at hle; exact Nat.lt_of_lt_of_le Nat.zero_lt_one hle
      have hB2pos : 0 < (B2 * B2) * (2 ^ N2 * 2 ^ N2) :=
        Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos hA2pos hA2pos) (Nat.mul_pos hM2pos hM2pos)) hM2sq
      have hprod : A1 * E1 * ((A2 * A2) * (M2 * M2)) < B1 * 2 ^ N1 * ((B2 * B2) * (2 ^ N2 * 2 ^ N2)) :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hM2sq) (Nat.mul_lt_mul_of_pos_right hA1E1_lt hB2pos)
      have hfac_pos : 0 < (Q * Q) * 2 ^ N1 * (N2 * (N2 + 1)) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hQpos hQpos) (Nat.two_pow_pos N1))
                    (Nat.mul_pos hN2pos (Nat.succ_pos N2))
      have hmul := Nat.mul_lt_mul_of_pos_left hprod hfac_pos
      have hL :
          (Q * Q) * 2 ^ N1 * (N2 * (N2 + 1)) * (A1 * E1 * (A2 * A2 * (M2 * M2))) =
          A1 * (Q * Q) * (A2 * A2) * (2 ^ N1 * E1 * (M2 * M2) * (N2 * (N2 + 1))) := by ac_rfl
      have hR :
          (Q * Q) * 2 ^ N1 * (N2 * (N2 + 1)) * (B1 * 2 ^ N1 * (B2 * B2 * (2 ^ N2 * 2 ^ N2))) =
          (B1 * (Q * Q) * (B2 * B2) * (N2 * (N2 + 1))) * ((2 ^ N1 * 2 ^ N2) * (2 ^ N1 * 2 ^ N2)) := by ac_rfl
      rw [← hL, ← hR]; exact hmul
    have hstrict := Nat.lt_of_le_of_lt (Nat.le_trans hlhs_lb hmul_step) hrhs_lt
    have hZpos : 0 < (2 ^ N1 * 2 ^ N2) * (2 ^ N1 * 2 ^ N2) :=
      Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos N1) (Nat.two_pow_pos N2))
                  (Nat.mul_pos (Nat.two_pow_pos N1) (Nat.two_pow_pos N2))
    have hle_rhs := Nat.mul_le_mul_right ((2 ^ N1 * 2 ^ N2) * (2 ^ N1 * 2 ^ N2)) hcert
    omega

/-- Pigeonhole principle for `r`-colorings of `{0, 1}^N`: some color class has `r * |F_c| ≥ 2^N`. -/
theorem pigeonhole_coloring {N r : Nat} (c : SubSet N → Fin r)
    (hall : ∀ col : Fin r, r * cardFamily (fun s => c s == col) < 2 ^ N) : False := by
  have hsum : sumFinNat r (fun col => cardFamily (fun s => c s == col)) = 2 ^ N := by
    unfold cardFamily
    rw [← sumSubsets_sumFinNat_swap, ← sumSubsets_const_one N]
    apply sumSubsets_congr; intro s
    have hrew : (fun col : Fin r => if (c s == col) = true then 1 else 0) =
        (fun col => if col = c s then 1 else 0) := by
      funext col
      by_cases h : col = c s
      · subst h; simp
      · have hne : (c s == col) = false := beq_false_of_ne (Ne.symm h)
        simp [h, hne]
    rw [hrew, sumFinNat_single]
  have hlt : sumFinNat r (fun col => r * cardFamily (fun s => c s == col)) <
      sumFinNat r (fun _ => 2 ^ N) := by
    cases r with
    | zero =>
      have h := hsum
      simp only [sumFinNat] at h
      have hpos := Nat.two_pow_pos N
      omega
    | succ r' =>
      have haux : ∀ k (f g : Fin (k + 1) → Nat), (∀ i, f i < g i) →
          sumFinNat (k + 1) f < sumFinNat (k + 1) g := by
        intro k
        induction k with
        | zero => intro f g hf; simp only [sumFinNat, Nat.zero_add]; exact hf ⟨0, Nat.zero_lt_one⟩
        | succ m ih =>
          intro f g hf
          simp only [sumFinNat]
          exact Nat.add_lt_add (ih _ _ fun i => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
            (hf ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
      exact haux r' _ _ hall
  rw [sumFinNat_mul_left, hsum, sumFinNat_const] at hlt
  omega

/-- Every `r`-coloring of `{0, 1}^N` has a monochromatic `ParamWord2 N m`. -/
def HasMonoPW2 (N m r : Nat) : Prop :=
  ∀ c : SubSet N → Fin r, ∃ (W : ParamWord2 N m) (col : Fin r),
    ∀ a : Fin m → Bool, c (substPW2 W a) = col

theorem hasMonoPW2_of_density_lt {N m r : Nat}
    (hbound : ∀ F : SubSet N → Bool, AvoidsPW2 m F → r * cardFamily F < 2 ^ N) :
    HasMonoPW2 N m r := by
  intro c
  by_cases hex : ∃ (W : ParamWord2 N m) (col : Fin r), ∀ a : Fin m → Bool, c (substPW2 W a) = col
  · exact hex
  · exfalso
    apply pigeonhole_coloring c
    intro col
    apply hbound (fun s => c s == col)
    intro W
    by_cases hnot : ∃ a : Fin m → Bool, (c (substPW2 W a) == col) = false
    · exact hnot
    · exfalso; apply hex; refine ⟨W, col, fun a => ?_⟩
      cases hb : (c (substPW2 W a) == col)
      · exfalso; exact hnot ⟨a, hb⟩
      · exact beq_iff_eq.mp hb

/-- **Theorem 4.5a (Pure-Kernel 2D Collapse Criterion for `GR(2, 2, 0, r) = HJ_2(2, r)`):**
    Given `r, k1, N2` and rational lower bound `A1^2 ≤ B1^2 * (3*k1 + 1)` with `M2 := C(N2, N2/2)`:
    if `r * M2 < 2^N2` and `B1 * r^2 * M2^2 * N2 * (N2 + 1) < A1 * 2^N2 * (2^N2 - r * M2)`,
    then `GR(2, 2, 0, r) ≤ 2 * k1 + N2`! -/
theorem gr_2_2_0_upper_bound_criterion {r k1 N2 A1 B1 : Nat}
    (hr : 0 < r) (hA1 : 0 < A1)
    (hsqrt : A1 * A1 ≤ B1 * B1 * (3 * k1 + 1))
    (hgt : r * binom N2 (N2 / 2) < 2 ^ N2)
    (hcert : B1 * (r * r) * (binom N2 (N2 / 2) * binom N2 (N2 / 2)) * (N2 * (N2 + 1)) <
             A1 * 1 * (2 ^ N2) * (1 * (2 ^ N2) - r * binom N2 (N2 / 2))) :
    HasMonoPW2 (2 * k1 + N2) 2 r := by
  apply hasMonoPW2_of_density_lt
  intro F hF
  have hE1 : ∀ G : SubSet (2 * k1) → Bool, AvoidsPW2 1 G → A1 * cardFamily G ≤ B1 * 2 ^ (2 * k1) := by
    intro G hG
    have hsp := sperner_theorem ((paramWord2_one_iff_antichain G).mp hG)
    have hdiv : (2 * k1) / 2 = k1 := by omega
    rw [hdiv] at hsp
    exact Nat.le_trans (Nat.mul_le_mul_left A1 hsp) (central_binom_rational_ub hsqrt)
  have hres := density_collapse_step (P := 1) (Q := r) (A1 := A1) (B1 := B1)
    (A2 := 2 ^ N2) (B2 := binom N2 (N2 / 2))
    hA1 (Nat.two_pow_pos N2) hr hE1 (Nat.le_of_eq (Nat.mul_comm _ _)) (by omega) hcert hF
  simpa only [Nat.one_mul] using hres

/-- **`GR(2, 2, 0, 2) = HJ_2(2, 2) ≤ 489`** (pure-kernel certificate, `N1 = 486, N2 = 3`). -/
theorem GR_2_2_0_2_le_489 : HasMonoPW2 489 2 2 :=
  gr_2_2_0_upper_bound_criterion (r := 2) (k1 := 243) (N2 := 3) (A1 := 2701) (B1 := 100)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **`GR(2, 2, 0, 3) = HJ_2(2, 3) ≤ 23,331`** (pure-kernel certificate, `N1 = 23320, N2 = 11`). -/
theorem GR_2_2_0_3_le_23331 : HasMonoPW2 23331 2 3 :=
  gr_2_2_0_upper_bound_criterion (r := 3) (k1 := 11660) (N2 := 11) (A1 := 187032) (B1 := 1000)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **`GR(2, 2, 0, 4) = HJ_2(2, 4) ≤ 272,205`** (pure-kernel certificate, `N1 = 272184, N2 = 21`). -/
theorem GR_2_2_0_4_le_272205 : HasMonoPW2 272205 2 4 :=
  gr_2_2_0_upper_bound_criterion (r := 4) (k1 := 136092) (N2 := 21) (A1 := 6389655) (B1 := 10000)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **`GR(2, 2, 0, 5) = HJ_2(2, 5) ≤ 1,734,845`** (pure-kernel certificate, `N1 = 1734812, N2 = 33`). -/
theorem GR_2_2_0_5_le_1734845 : HasMonoPW2 1734845 2 5 :=
  gr_2_2_0_upper_bound_criterion (r := 5) (k1 := 867406) (N2 := 33) (A1 := 161313948) (B1 := 100000)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **`GR(2, 2, 0, 6) = HJ_2(2, 6) ≤ 7,737,829`** (pure-kernel certificate, `N1 = 7737780, N2 = 49`). -/
theorem GR_2_2_0_6_le_7737829 : HasMonoPW2 7737829 2 6 :=
  gr_2_2_0_upper_bound_criterion (r := 6) (k1 := 3868890) (N2 := 49) (A1 := 3406856468) (B1 := 1000000)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Theorem 4.5b (General Pure-Kernel 3D Collapse Criterion for `GR(2, 3, 0, r) = HJ_3(2, r)`):**
    Two nested Split-Cube LYM–Cauchy–Schwarz applications across `N = (2*k1 + 2*k2) + N3`. -/
theorem gr_2_3_0_upper_bound_criterion {r k1 k2 N3 P2 Q2 A1 B1 A2 B2 : Nat}
    (hr : 0 < r) (hN3 : 0 < N3) (hP2 : 0 < P2) (hQ2 : 0 < Q2) (hA1 : 0 < A1) (hA2 : 0 < A2)
    (hsqrt1 : A1 * A1 ≤ B1 * B1 * (3 * k1 + 1))
    (hsqrt2 : A2 * A2 ≤ B2 * B2 * (3 * k2 + 1))
    (hgt2 : Q2 * B2 < P2 * A2)
    (hcert2 : B1 * (Q2 * Q2) * (B2 * B2) * ((2 * k2) * (2 * k2 + 1)) < A1 * P2 * A2 * (P2 * A2 - Q2 * B2))
    (hgt3 : r * binom N3 (N3 / 2) < 2 ^ N3)
    (hcert3 : P2 * (r * r) * (binom N3 (N3 / 2) * binom N3 (N3 / 2)) * (N3 * (N3 + 1)) ≤
              Q2 * 1 * (2 ^ N3) * (1 * (2 ^ N3) - r * binom N3 (N3 / 2))) :
    HasMonoPW2 ((2 * k1 + 2 * k2) + N3) 3 r := by
  have _ := hP2
  apply hasMonoPW2_of_density_lt
  intro F hF
  have hE1 : ∀ H : SubSet (2 * k1) → Bool,
      AvoidsPW2 1 H → A1 * cardFamily H ≤ B1 * 2 ^ (2 * k1) := by
    intro H hH
    have hsp := sperner_theorem ((paramWord2_one_iff_antichain H).mp hH)
    have hdiv : (2 * k1) / 2 = k1 := by omega
    rw [hdiv] at hsp
    exact Nat.le_trans (Nat.mul_le_mul_left A1 hsp) (central_binom_rational_ub hsqrt1)
  have hE2 : ∀ G : SubSet (2 * k1 + 2 * k2) → Bool,
      AvoidsPW2 2 G → Q2 * cardFamily G < P2 * 2 ^ (2 * k1 + 2 * k2) := by
    intro G hG
    exact density_collapse_step (N1 := 2 * k1) (N2 := 2 * k2) (m := 1)
      (P := P2) (Q := Q2) (A1 := A1) (B1 := B1) (A2 := A2) (B2 := B2)
      hA1 hA2 hQ2 hE1 (central_binom_rational_ub_even hsqrt2) hgt2 hcert2 hG
  have hres := density_collapse_step_strict (N1 := 2 * k1 + 2 * k2) (N2 := N3) (m := 2)
    (P := 1) (Q := r) (A1 := Q2) (B1 := P2) (A2 := 2 ^ N3) (B2 := binom N3 (N3 / 2))
    hQ2 (Nat.two_pow_pos N3) hr hN3 hE2 (Nat.le_of_eq (Nat.mul_comm _ _)) (by omega) hcert3 hF
  simpa only [Nat.one_mul] using hres

/-- **3D Binary Graham–Rothschild Collapse: `GR(2, 3, 0, 2) ≤ 29,403,603,081,053`:**
    Collapses Shelah's `E_5` Wowzer bound `3 * HJ(8, 2)` to an explicit 14-digit upper bound
    via `N1 = 29,403,603,077,402`, `N2 = 3,644`, `N3 = 7`! Verified purely in Lean 4's kernel. -/
theorem GR_2_3_0_2_le_29403603081053 : HasMonoPW2 29403603081053 3 2 := by
  have hsum : 29403603081053 = (2 * 14701801538701 + 2 * 1822) + 7 := by decide
  rw [hsum]
  exact gr_2_3_0_upper_bound_criterion
    (r := 2) (k1 := 14701801538701) (k2 := 1822) (N3 := 7)
    (P2 := 232) (Q2 := 8575)
    (A1 := 6641190000000) (B1 := 1000000) (A2 := 7393916418) (B2 := 100000000)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end GRBridgeParts.BooleanCollapse

#print axioms GRBridgeParts.BooleanCollapse.central_binom_sq_bound
#print axioms GRBridgeParts.BooleanCollapse.lym_inequality
#print axioms GRBridgeParts.BooleanCollapse.sperner_theorem
#print axioms GRBridgeParts.BooleanCollapse.paramWord2_one_iff_antichain
#print axioms GRBridgeParts.BooleanCollapse.paramWord2_split_lift
#print axioms GRBridgeParts.BooleanCollapse.split_cube_lym_cs_step
#print axioms GRBridgeParts.BooleanCollapse.density_collapse_step
#print axioms GRBridgeParts.BooleanCollapse.GR_2_2_0_2_le_489
#print axioms GRBridgeParts.BooleanCollapse.GR_2_2_0_3_le_23331
#print axioms GRBridgeParts.BooleanCollapse.GR_2_2_0_4_le_272205
#print axioms GRBridgeParts.BooleanCollapse.GR_2_2_0_5_le_1734845
#print axioms GRBridgeParts.BooleanCollapse.GR_2_2_0_6_le_7737829
#print axioms GRBridgeParts.BooleanCollapse.GR_2_3_0_2_le_29403603081053
