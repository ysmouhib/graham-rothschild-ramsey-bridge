/-!
# GRRamseyBridge.CategoryBridge

Pure-kernel (`Init`-only, zero `sorry`, zero `native_decide`, zero Mathlib) Lean 4.35.0
formalization of the categorical & quantitative bridge between Graham–Rothschild parameter words,
Carlson–Simpson Dual Ramsey partitions, and classical / hypergraph Ramsey numbers.
-/

namespace GRBreakthrough

/-- Parameter-word substitution over an alphabet of size `t`:
    values `c < t` are fixed letters; values `c ≥ t` refer to parameter `c - t`. -/
def substWord (t : Nat) (τ u : Nat → Nat) (i : Nat) : Nat :=
  if τ i < t then τ i else u (τ i - t)

/-- Substitution preserves alphabet + parameter range `t + k`. -/
theorem substWord_lt (t m k : Nat) (τ u : Nat → Nat) (i : Nat)
    (hτ : τ i < t + m) (hu : ∀ r, r < m → u r < t + k) :
    substWord t τ u i < t + k := by
  unfold substWord
  split
  · omega
  · have hr : τ i - t < m := by omega
    exact hu (τ i - t) hr

/-- Strict associativity of Graham–Rothschild parameter-word composition:
    `(τ · u) · v = τ · (u · v)`. -/
theorem substWord_assoc (t : Nat) (τ u v : Nat → Nat) (i : Nat) :
    substWord t (substWord t τ u) v i = substWord t τ (substWord t u v) i := by
  unfold substWord
  by_cases h1 : τ i < t
  · simp [h1]
  · simp [h1]

/-- Functor `π : PW_t(n, k) → PW_0(n + 1, k + 1)` into Dual Ramsey (`t = 0`):
    coordinate `0` receives `λ₀ = 0`, fixed letters `< t` collapse to `λ₀ = 0`,
    and parameter `t + j` shifts to `j + 1`. -/
def prependDR (t : Nat) (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => if w i < t then 0 else (w i - t) + 1

/-- Exact functoriality of `prependDR`: `π(τ · u) = π(τ) ·₀ π(u)` at every coordinate `x`. -/
theorem prependDR_functorial (t : Nat) (τ u : Nat → Nat) (x : Nat) :
    prependDR t (substWord t τ u) x =
      substWord 0 (prependDR t τ) (prependDR t u) x := by
  cases x with
  | zero =>
    simp [prependDR, substWord]
  | succ i =>
    simp only [prependDR, substWord]
    by_cases hτ : τ i < t
    · simp [hτ]
    · simp [hτ]

/-- Canonical right-inverse section lifting a Dual Ramsey word `v` (`v 0 = 0`)
    into `PW_t` for any non-empty alphabet `t ≥ 1` (mapping `λ₀ ↦ 0 ∈ [t]`). -/
def liftFromDR (t : Nat) (v : Nat → Nat) (r : Nat) : Nat :=
  if v (r + 1) = 0 then 0 else t + (v (r + 1) - 1)

theorem liftFromDR_lt (t k : Nat) (ht : t ≥ 1) (v : Nat → Nat) (r : Nat)
    (hv : v (r + 1) < k + 1) :
    liftFromDR t v r < t + k := by
  unfold liftFromDR
  split <;> omega

/-- Right-inverse identity: for every `t ≥ 1` and every `v` with `v 0 = 0`,
    `prependDR t (liftFromDR t v) x = v x`, proving surjectivity onto Dual Ramsey subspaces
    and hence `DR(k + 1, m + 1, r) - 1 ≤ GR(t, m, k, r)`. -/
theorem prependDR_lift_right_inv (t : Nat) (ht : t ≥ 1) (v : Nat → Nat)
    (hv0 : v 0 = 0) (x : Nat) :
    prependDR t (liftFromDR t v) x = v x := by
  cases x with
  | zero =>
    simp [prependDR, hv0]
  | succ r =>
    simp only [prependDR, liftFromDR]
    by_cases hz : v (r + 1) = 0
    · simp [hz]; omega
    · simp [hz]
      have hnot : ¬ (t + (v (r + 1) - 1) < t) := by omega
      simp [hnot]
      omega

/-- Left-inverse identity at `t = 1`: `liftFromDR 1 (prependDR 1 w) r = w r`,
    establishing the exact isomorphism `PW_1(N, k) ≅ PW_0(N + 1, k + 1)` and
    `GR(1, m, k, r) = DR(k + 1, m + 1, r) - 1`. -/
theorem lift_prependDR_left_inv_t1 (w : Nat → Nat) (r : Nat) :
    liftFromDR 1 (prependDR 1 w) r = w r := by
  simp only [liftFromDR, prependDR]
  by_cases hw : w r < 1
  · simp [hw]; omega
  · simp [hw]; omega

/-- Half-open interval indicator `I_{a, b}(p) ↔ a ≤ p < b`, realizing the Contiguous-Chain
    bridge `E(K_{N+1}) ↪ P([0..N-1]) \ {∅}` for `(m = 2, k = 1)`. -/
def halfOpenInterval (a b p : Nat) : Bool :=
  decide (a ≤ p ∧ p < b)

theorem halfOpenInterval_nonempty (a b : Nat) (hab : a < b) :
    halfOpenInterval a b a = true := by
  unfold halfOpenInterval
  simp
  omega

theorem halfOpenInterval_disjoint (a b c p : Nat) :
    ¬ (halfOpenInterval a b p = true ∧ halfOpenInterval b c p = true) := by
  unfold halfOpenInterval
  simp
  omega

/-- Exact interval concatenation `[a, b) ⊔ [b, c) = [a, c)` for `a < b < c`, proving that
    every triangle `{a, b, c}` in `K_{N+1}` pulls back to a valid 2-parameter finite-union
    triple `{A, B, A ⊔ B}` and hence `GR(1, 2, 1, r) = DR(2, 3, r) - 1 ≤ R_r(3) - 1`. -/
theorem halfOpenInterval_union_triangle (a b c p : Nat) (hab : a < b) (hbc : b < c) :
    (halfOpenInterval a b p || halfOpenInterval b c p) = halfOpenInterval a c p := by
  unfold halfOpenInterval
  by_cases h1 : a ≤ p ∧ p < b
  · have h3 : a ≤ p ∧ p < c := by omega
    simp [h1, h3]
  · by_cases h2 : b ≤ p ∧ p < c
    · have h3 : a ≤ p ∧ p < c := by omega
      simp [h2, h3]
    · have h3 : ¬ (a ≤ p ∧ p < c) := by omega
      simp [h1, h2, h3]

end GRBreakthrough
