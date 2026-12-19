/-!
# GRBridge_Part1_CategoryAndQuotients.lean

Pure-kernel Lean 4.35.0 (`Init`-only, ZERO `sorry`, ZERO `native_decide`, ZERO Mathlib, ZERO custom axioms).

Establishes the exact categorical and quotient foundations of the HJ <-> GR <-> Ramsey bridge:
  1. `ParamWord t n m` — m-parameter words of length n over an alphabet of size t (including t = 0!)
     with constructive first-occurrence map `minPos : Fin m → Fin n` and uniqueness `ParamWord.ext`.
  2. `composePW` — Associative parameter-word composition `W ∘ v : ParamWord t n k`.
  3. `liftT1ToT0` / `unliftT0ToT1` — Exact composition-preserving category isomorphism
       `[{0}]^n_k ≅ [∅]^{n+1}_{k+1}`, proving `GR(1, m, k, r) = DR(k+1, m+1, r) - 1`.
  4. `minima_quotient_transfer` — Formal proof of the Minima Trick (`GR(1, m, k, r) ≥ R_r^(k)(m)`).
  5. `one_interval_gr_to_toeplitz_hypergraph` — Formal proof of Bridge II
       (`R_r^(k)(m) ≥ GR_sym^(1)(1, m-1, k-1, r) + 1`).
-/

namespace GRBridgeParts

/-! ## Section 1: Parameter Words and Associative Composition -/

/-- An `m`-parameter word of length `n` over an alphabet of size `t` (`t = 0` allowed for Dual Ramsey).
    Values `< t` represent constant alphabet letters; value `t + j` (`j : Fin m`) represents parameter `λ_j`.
    Each parameter `λ_j` occurs at least once with strictly increasing first occurrences `minPos`. -/
structure ParamWord (t n m : Nat) where
  word : Fin n → Fin (t + m)
  minPos : Fin m → Fin n
  minPos_eq : ∀ j : Fin m, (word (minPos j)).val = t + j.val
  minPos_least : ∀ (j : Fin m) (i : Fin n), (word i).val = t + j.val → (minPos j).val ≤ i.val
  minPos_strict : ∀ j1 j2 : Fin m, j1.val < j2.val → (minPos j1).val < (minPos j2).val

/-- Extensionality for `ParamWord`: `minPos` is uniquely determined by `word`. -/
theorem ParamWord.ext {t n m : Nat} {w1 w2 : ParamWord t n m}
    (hw : w1.word = w2.word) : w1 = w2 := by
  cases w1 with | mk word1 minPos1 eq1 least1 strict1 =>
  cases w2 with | mk word2 minPos2 eq2 least2 strict2 =>
  simp only at hw
  subst hw
  have hmp : minPos1 = minPos2 := by
    funext j
    have h1 : (minPos1 j).val ≤ (minPos2 j).val := least1 j (minPos2 j) (eq2 j)
    have h2 : (minPos2 j).val ≤ (minPos1 j).val := least2 j (minPos1 j) (eq1 j)
    exact Fin.ext (Nat.le_antisymm h1 h2)
  subst hmp
  rfl

/-- Parameter-word composition `W ∘ v : ParamWord t n k` substituting `v` into parameters of `W`. -/
def composePW {t n m k : Nat} (W : ParamWord t n m) (v : ParamWord t m k) : ParamWord t n k where
  word i :=
    if h : (W.word i).val < t then
      ⟨(W.word i).val, by omega⟩
    else
      v.word ⟨(W.word i).val - t, by have := (W.word i).isLt; omega⟩
  minPos j := W.minPos (v.minPos j)
  minPos_eq j := by
    have hW := W.minPos_eq (v.minPos j)
    have hv := v.minPos_eq j
    have hnot : ¬ (W.word (W.minPos (v.minPos j))).val < t := by omega
    simp only [hnot, ↓reduceDIte]
    have hidx : (⟨(W.word (W.minPos (v.minPos j))).val - t, by have := (W.word (W.minPos (v.minPos j))).isLt; omega⟩ : Fin m)
        = v.minPos j := by
      apply Fin.ext; dsimp only; omega
    rw [hidx, hv]
  minPos_least j i hi := by
    by_cases h : (W.word i).val < t
    · simp only [h, ↓reduceDIte] at hi
      omega
    · simp only [h, ↓reduceDIte] at hi
      let p : Fin m := ⟨(W.word i).val - t, by have := (W.word i).isLt; omega⟩
      have hp_eq : (W.word i).val = t + p.val := by dsimp only [p]; omega
      have hvp : (v.minPos j).val ≤ p.val := v.minPos_least j p hi
      have hWp : (W.minPos p).val ≤ i.val := W.minPos_least p i hp_eq
      rcases Nat.lt_or_eq_of_le hvp with hlt | heq
      · have hst := W.minPos_strict (v.minPos j) p hlt
        omega
      · have hpeq : v.minPos j = p := Fin.ext heq
        rw [hpeq]
        exact hWp
  minPos_strict j1 j2 hlt :=
    W.minPos_strict (v.minPos j1) (v.minPos j2) (v.minPos_strict j1 j2 hlt)

/-- Associativity of parameter-word composition: `(W ∘ u) ∘ v = W ∘ (u ∘ v)`. -/
theorem composePW_assoc {t n m l k : Nat}
    (W : ParamWord t n m) (u : ParamWord t m l) (v : ParamWord t l k) :
    composePW (composePW W u) v = composePW W (composePW u v) := by
  apply ParamWord.ext
  funext i
  simp only [composePW]
  by_cases h1 : (W.word i).val < t
  · simp only [h1, ↓reduceDIte]
  · simp only [h1, ↓reduceDIte]

/-- A coloring of `k`-parameter words avoids monochromatic `m`-parameter subspaces. -/
def GRFree {t n m k r : Nat} (col : ParamWord t n k → Fin r) : Prop :=
  ∀ W : ParamWord t n m, ∃ v1 v2 : ParamWord t m k, col (composePW W v1) ≠ col (composePW W v2)

/-! ## Section 2: Exact Category Isomorphism `GR(1, m, k, r) = DR(k+1, m+1, r) - 1` -/

/-- Prepending constant `0` as new parameter `λ_0` lifts `ParamWord 1 N k` to `ParamWord 0 (N + 1) (k + 1)`. -/
def liftT1ToT0 {N k : Nat} (w : ParamWord 1 N k) : ParamWord 0 (N + 1) (k + 1) where
  word i :=
    if h : i.val = 0 then ⟨0, by omega⟩
    else ⟨(w.word ⟨i.val - 1, by omega⟩).val, by have := (w.word ⟨i.val - 1, by omega⟩).isLt; omega⟩
  minPos j :=
    if h : j.val = 0 then ⟨0, by omega⟩
    else ⟨(w.minPos ⟨j.val - 1, by omega⟩).val + 1, by have := (w.minPos ⟨j.val - 1, by omega⟩).isLt; omega⟩
  minPos_eq j := by
    by_cases h : j.val = 0
    · simp only [h, ↓reduceDIte, Nat.zero_add]
    · simp only [h, ↓reduceDIte, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, Nat.zero_add]
      have hsub : (w.minPos ⟨j.val - 1, by omega⟩).val + 1 - 1 = (w.minPos ⟨j.val - 1, by omega⟩).val :=
        Nat.add_sub_cancel _ 1
      have hfin : (⟨(w.minPos ⟨j.val - 1, by omega⟩).val + 1 - 1, by have := (w.minPos ⟨j.val - 1, by omega⟩).isLt; omega⟩ : Fin N)
          = w.minPos ⟨j.val - 1, by omega⟩ := Fin.ext hsub
      rw [hfin]
      have heq := w.minPos_eq ⟨j.val - 1, by omega⟩
      dsimp only at heq
      omega
  minPos_least j i hi := by
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceDIte]; exact Nat.zero_le _
    · by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceDIte, Nat.zero_add] at hi
        omega
      · simp only [hj, hi0, ↓reduceDIte, Nat.zero_add] at hi ⊢
        have hle := w.minPos_least ⟨j.val - 1, by omega⟩ ⟨i.val - 1, by omega⟩ (by dsimp only; omega)
        dsimp only at hle
        omega
  minPos_strict j1 j2 hlt := by
    by_cases h1 : j1.val = 0
    · have h2 : j2.val ≠ 0 := by omega
      simp only [h1, h2, ↓reduceDIte]
      omega
    · have h2 : j2.val ≠ 0 := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hst := w.minPos_strict ⟨j1.val - 1, by omega⟩ ⟨j2.val - 1, by omega⟩ (by dsimp only; omega)
      omega

/-- In any `0`-alphabet parameter word `u : ParamWord 0 (N + 1) (k + 1)`, coordinate `0` must be `0`. -/
theorem zero_alphabet_head_zero {N k : Nat} (u : ParamWord 0 (N + 1) (k + 1)) :
    (u.word ⟨0, Nat.zero_lt_succ N⟩).val = 0 ∧ (u.minPos ⟨0, Nat.zero_lt_succ k⟩).val = 0 := by
  let j : Fin (k + 1) := ⟨(u.word ⟨0, Nat.zero_lt_succ N⟩).val, by have := (u.word ⟨0, Nat.zero_lt_succ N⟩).isLt; omega⟩
  have hle : (u.minPos j).val ≤ 0 := u.minPos_least j ⟨0, Nat.zero_lt_succ N⟩ (by simp [j])
  have hj0 : j.val = 0 := by
    by_cases hpos : 0 < j.val
    · have hst := u.minPos_strict ⟨0, Nat.zero_lt_succ k⟩ j (by dsimp only; omega)
      omega
    · omega
  have hmin0 : (u.minPos ⟨0, Nat.zero_lt_succ k⟩).val = 0 := by
    have heq : j = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hj0
    rw [← heq]; omega
  exact ⟨hj0, hmin0⟩

/-- Inverse functor unlifting `ParamWord 0 (N + 1) (k + 1)` back to `ParamWord 1 N k`. -/
def unliftT0ToT1 {N k : Nat} (u : ParamWord 0 (N + 1) (k + 1)) : ParamWord 1 N k where
  word i := ⟨(u.word ⟨i.val + 1, by omega⟩).val, by have := (u.word ⟨i.val + 1, by omega⟩).isLt; omega⟩
  minPos j :=
    ⟨(u.minPos ⟨j.val + 1, by omega⟩).val - 1, by
      have hlt := (u.minPos ⟨j.val + 1, by omega⟩).isLt
      have h0 := (zero_alphabet_head_zero u).2
      have hst := u.minPos_strict ⟨0, Nat.zero_lt_succ k⟩ ⟨j.val + 1, by omega⟩ (by dsimp only; omega)
      omega⟩
  minPos_eq j := by
    have h0 := (zero_alphabet_head_zero u).2
    have hst := u.minPos_strict ⟨0, Nat.zero_lt_succ k⟩ ⟨j.val + 1, by omega⟩ (by dsimp only; omega)
    have hpos : (u.minPos ⟨j.val + 1, by omega⟩).val - 1 + 1 = (u.minPos ⟨j.val + 1, by omega⟩).val := by omega
    have hfin : (⟨(u.minPos ⟨j.val + 1, by omega⟩).val - 1 + 1, by have := (u.minPos ⟨j.val + 1, by omega⟩).isLt; omega⟩ : Fin (N + 1))
        = u.minPos ⟨j.val + 1, by omega⟩ := Fin.ext hpos
    dsimp only
    rw [hfin]
    have heq := u.minPos_eq ⟨j.val + 1, by omega⟩
    dsimp only at heq
    omega
  minPos_least j i hi := by
    dsimp only at hi ⊢
    have hle := u.minPos_least ⟨j.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩ (by dsimp only; omega)
    dsimp only at hle
    omega
  minPos_strict j1 j2 hlt := by
    dsimp only
    have h0 := (zero_alphabet_head_zero u).2
    have hst0 := u.minPos_strict ⟨0, Nat.zero_lt_succ k⟩ ⟨j1.val + 1, by omega⟩ (by dsimp only; omega)
    have hst := u.minPos_strict ⟨j1.val + 1, by omega⟩ ⟨j2.val + 1, by omega⟩ (by dsimp only; omega)
    omega

theorem unlift_lift_id {N k : Nat} (w : ParamWord 1 N k) : unliftT0ToT1 (liftT1ToT0 w) = w := by
  apply ParamWord.ext
  funext i
  apply Fin.ext
  simp only [unliftT0ToT1, liftT1ToT0, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte]
  have hfin : (⟨i.val + 1 - 1, by omega⟩ : Fin N) = i := Fin.ext (Nat.add_sub_cancel _ 1)
  rw [hfin]

theorem lift_unlift_id {N k : Nat} (u : ParamWord 0 (N + 1) (k + 1)) : liftT1ToT0 (unliftT0ToT1 u) = u := by
  apply ParamWord.ext
  funext i
  apply Fin.ext
  simp only [liftT1ToT0, unliftT0ToT1]
  by_cases h : i.val = 0
  · simp only [h, ↓reduceDIte]
    have hi0 : i = ⟨0, Nat.zero_lt_succ N⟩ := Fin.ext h
    rw [hi0]
    exact (zero_alphabet_head_zero u).1.symm
  · simp only [h, ↓reduceDIte]
    have hfin : (⟨i.val - 1 + 1, by omega⟩ : Fin (N + 1)) = i := Fin.ext (by dsimp only; omega)
    rw [hfin]

/-- `liftT1ToT0` is a strict functor preserving composition! -/
theorem liftT1ToT0_compose {N m k : Nat} (W : ParamWord 1 N m) (v : ParamWord 1 m k) :
    liftT1ToT0 (composePW W v) = composePW (liftT1ToT0 W) (liftT1ToT0 v) := by
  apply ParamWord.ext
  funext i
  apply Fin.ext
  simp only [liftT1ToT0, composePW, Nat.not_lt_zero, ↓reduceDIte]
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceDIte]
  · simp only [hi, ↓reduceDIte]
    by_cases hW : (W.word ⟨i.val - 1, by omega⟩).val < 1
    · have hz : (W.word ⟨i.val - 1, by omega⟩).val = 0 := by omega
      simp only [hW, ↓reduceDIte]
      have hz0 : (W.word ⟨i.val - 1, by omega⟩).val - 0 = 0 := by omega
      simp only [hz0, ↓reduceDIte]
      exact hz
    · have hne : (W.word ⟨i.val - 1, by omega⟩).val - 0 ≠ 0 := by omega
      simp only [hW, hne, ↓reduceDIte]
      have hfin : (⟨(W.word ⟨i.val - 1, by omega⟩).val - 0 - 1, by have := (W.word ⟨i.val - 1, by omega⟩).isLt; omega⟩ : Fin m)
          = ⟨(W.word ⟨i.val - 1, by omega⟩).val - 1, by have := (W.word ⟨i.val - 1, by omega⟩).isLt; omega⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [hfin]

/-- **Theorem 1.1 (Exact GR(t=1) ↔ Dual Ramsey(t=0) Equivalence):**
    `GRFree` on `ParamWord 1 N k` is logically equivalent to `GRFree` on `ParamWord 0 (N + 1) (k + 1)`.
    Hence `GR(1, m, k, r) = DR(k + 1, m + 1, r) - 1` for all `m, k, r`. -/
theorem gr_t1_iff_dr_t0 {N m k r : Nat} :
    (∃ c : ParamWord 1 N k → Fin r, GRFree (m := m) c) ↔
    (∃ d : ParamWord 0 (N + 1) (k + 1) → Fin r, GRFree (m := m + 1) d) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun u => c (unliftT0ToT1 u), fun U => ?_⟩
    obtain ⟨v1, v2, hne⟩ := hc (unliftT0ToT1 U)
    refine ⟨liftT1ToT0 v1, liftT1ToT0 v2, ?_⟩
    dsimp only
    intro heq
    apply hne
    have h1 : composePW U (liftT1ToT0 v1) = liftT1ToT0 (composePW (unliftT0ToT1 U) v1) := by
      rw [liftT1ToT0_compose, lift_unlift_id]
    have h2 : composePW U (liftT1ToT0 v2) = liftT1ToT0 (composePW (unliftT0ToT1 U) v2) := by
      rw [liftT1ToT0_compose, lift_unlift_id]
    rw [h1, h2, unlift_lift_id, unlift_lift_id] at heq
    exact heq
  · rintro ⟨d, hd⟩
    refine ⟨fun w => d (liftT1ToT0 w), fun W => ?_⟩
    obtain ⟨u1, u2, hne⟩ := hd (liftT1ToT0 W)
    refine ⟨unliftT0ToT1 u1, unliftT0ToT1 u2, ?_⟩
    dsimp only
    intro heq
    apply hne
    rw [liftT1ToT0_compose, liftT1ToT0_compose, lift_unlift_id, lift_unlift_id] at heq
    exact heq

/-! ## Section 3: The Minima Quotient `π` — Graham–Rothschild Implies Hypergraph Ramsey -/

/-- A strictly increasing `k`-subset of `Fin N`. -/
structure IncTuple (k N : Nat) where
  val : Fin k → Fin N
  strict : ∀ i j : Fin k, i.val < j.val → (val i).val < (val j).val

/-- Composition of strictly increasing tuples `f ∘ g`. -/
def compInc {k m N : Nat} (f : IncTuple m N) (g : IncTuple k m) : IncTuple k N where
  val i := f.val (g.val i)
  strict i j hlt := f.strict (g.val i) (g.val j) (g.strict i j hlt)

/-- Hypergraph Ramsey freedom: no `m`-subset has all its `k`-subsets monochromatic. -/
def HyperRamseyFree {N m k r : Nat} (χ : IncTuple k N → Fin r) : Prop :=
  ∀ S : IncTuple m N, ∃ g1 g2 : IncTuple k m, χ (compInc S g1) ≠ χ (compInc S g2)

/-- Helper: given strictly increasing `g : IncTuple k m` and index `p : Nat`,
    returns `0` if `p < (g.val 0).val`, else `1 + largest j < k with (g.val j).val ≤ p`. -/
def selStep {k m : Nat} (g : IncTuple k m) (p : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 =>
    if h : j < k then
      if (g.val ⟨j, h⟩).val ≤ p then j + 1 else selStep g p j
    else selStep g p j

private theorem selStep_le {k m : Nat} (g : IncTuple k m) (p fuel : Nat) :
    selStep g p fuel ≤ fuel ∧ selStep g p fuel ≤ k := by
  induction fuel with
  | zero => exact ⟨Nat.le_refl 0, Nat.zero_le k⟩
  | succ j ih =>
    simp only [selStep]
    split
    · rename_i hj
      split
      · exact ⟨Nat.le_refl _, by omega⟩
      · exact ⟨Nat.le_trans ih.1 (Nat.le_succ _), ih.2⟩
    · exact ⟨Nat.le_trans ih.1 (Nat.le_succ _), ih.2⟩

private theorem selStep_eq_succ_of_eq {k m : Nat} (g : IncTuple k m) (j : Fin k) :
    ∀ fuel, j.val + 1 ≤ fuel → fuel ≤ k → selStep g (g.val j).val fuel = j.val + 1 := by
  intro fuel hle hfk
  induction fuel with
  | zero => omega
  | succ f ih =>
    simp only [selStep]
    have hf : f < k := by omega
    simp only [hf, ↓reduceDIte]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hle) with hlt | heq
    · have hgt : (g.val j).val < (g.val ⟨f, hf⟩).val := g.strict j ⟨f, hf⟩ (by dsimp only; omega)
      have hnot : ¬ (g.val ⟨f, hf⟩).val ≤ (g.val j).val := by omega
      simp only [hnot, ↓reduceIte]
      exact ih (by omega) (by omega)
    · have hfeq : (⟨f, hf⟩ : Fin k) = j := Fin.ext heq.symm
      rw [hfeq]
      simp only [Nat.le_refl, ↓reduceIte, heq]

private theorem selStep_pos_implies_le {k m : Nat} (g : IncTuple k m) (p : Nat) (j : Fin k) :
    ∀ fuel, fuel ≤ k → selStep g p fuel = j.val + 1 → (g.val j).val ≤ p := by
  intro fuel hfk heq
  induction fuel with
  | zero => simp only [selStep] at heq; omega
  | succ f ih =>
    simp only [selStep] at heq
    have hf : f < k := by omega
    simp only [hf, ↓reduceDIte] at heq
    split at heq
    · rename_i hle
      have hfj : f = j.val := by omega
      have hfeq : (⟨f, hf⟩ : Fin k) = j := Fin.ext hfj
      rw [← hfeq]; exact hle
    · exact ih (by omega) heq

/-- Canonical selector word `selWord g : ParamWord 1 m k` whose `minPos` is EXACTLY `g.val`. -/
def selWord {k m : Nat} (g : IncTuple k m) : ParamWord 1 m k where
  word p := ⟨selStep g p.val k, by have := (selStep_le g p.val k).2; omega⟩
  minPos j := g.val j
  minPos_eq j := by
    dsimp only
    have := selStep_eq_succ_of_eq g j k (by omega) (Nat.le_refl k)
    omega
  minPos_least j p hp := by
    dsimp only at hp
    exact selStep_pos_implies_le g p.val j k (Nat.le_refl k) (by omega)
  minPos_strict j1 j2 hlt := g.strict j1 j2 hlt

/-- Minima projection `π : ParamWord 1 N k → IncTuple k N`. -/
def minimaProj {N k : Nat} (w : ParamWord 1 N k) : IncTuple k N where
  val := w.minPos
  strict := w.minPos_strict

/-- **Theorem 1.2 (Minima Quotient Transfer: GR(1, m, k, r) ≥ R_r^(k)(m)):**
    Every `K_m^(k)`-free `r`-coloring of `IncTuple k N` pulls back along `minimaProj`
    to a `GRFree` coloring of `ParamWord 1 N k` (and hence via `gr_t1_iff_dr_t0` to Dual Ramsey `DR`). -/
theorem minima_quotient_transfer {N m k r : Nat} (χ : IncTuple k N → Fin r)
    (hχ : HyperRamseyFree (m := m) χ) :
    GRFree (m := m) (fun w : ParamWord 1 N k => χ (minimaProj w)) := by
  intro W
  obtain ⟨g1, g2, hne⟩ := hχ (minimaProj W)
  refine ⟨selWord g1, selWord g2, ?_⟩
  dsimp only
  have h1 : minimaProj (composePW W (selWord g1)) = compInc (minimaProj W) g1 := rfl
  have h2 : minimaProj (composePW W (selWord g2)) = compInc (minimaProj W) g2 := rfl
  rw [h1, h2]
  exact hne

/-! ## Section 4: Bridge II — 1-Interval Symmetric GR → Toeplitz Hypergraph Ramsey Lower Bounds -/

/-- Sum of `f : Fin d → Nat`. -/
def finSum {d : Nat} (f : Fin d → Nat) : Nat :=
  match d with
  | 0 => 0
  | d' + 1 => finSum (fun i : Fin d' => f ⟨i.val, by omega⟩) + f ⟨d', Nat.lt_succ_self d'⟩

/-- A point in the positive `d`-dimensional gap simplex `T_N^(d+1)`: `d` positive gaps summing to `≤ N`. -/
structure GapTuple (d N : Nat) where
  gap : Fin d → Nat
  pos : ∀ i : Fin d, 1 ≤ gap i
  sum_le : finSum gap ≤ N

/-- Extract consecutive gaps `(x_1 - x_0, ..., x_d - x_{d-1})` from a strictly increasing `(d+1)`-tuple in `Fin (N+1)`. -/
private theorem finSum_telescoping {d N : Nat} (x : IncTuple (d + 1) (N + 1)) :
    finSum (fun i : Fin d => (x.val ⟨i.val + 1, by omega⟩).val - (x.val ⟨i.val, by omega⟩).val)
      + (x.val ⟨0, Nat.zero_lt_succ d⟩).val
    = (x.val ⟨d, Nat.lt_succ_self d⟩).val := by
  induction d with
  | zero => simp [finSum]
  | succ d' ih =>
    let x' : IncTuple (d' + 1) (N + 1) :=
      { val := fun i => x.val ⟨i.val, by omega⟩
        strict := fun i j h => x.strict ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by dsimp only; omega) }
    have hih := ih x'
    have hlt := x.strict ⟨d', by omega⟩ ⟨d' + 1, by omega⟩ (by dsimp only; omega)
    simp only [finSum]
    dsimp only [x'] at hih
    omega

def tupleGaps {d N : Nat} (x : IncTuple (d + 1) (N + 1)) : GapTuple d N where
  gap i := (x.val ⟨i.val + 1, by omega⟩).val - (x.val ⟨i.val, by omega⟩).val
  pos i := by
    have hlt := x.strict ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ (by dsimp only; omega)
    omega
  sum_le := by
    have htel := finSum_telescoping x
    have hlt := (x.val ⟨d, Nat.lt_succ_self d⟩).isLt
    omega

/-- Prefix sum of `b : GapTuple m N` up to index `p ≤ m`. -/
def gapPrefix {m N : Nat} (b : GapTuple m N) : Nat → Nat
  | 0 => 0
  | p + 1 =>
    if h : p < m then gapPrefix b p + b.gap ⟨p, h⟩
    else gapPrefix b p

private theorem gapPrefix_strict {m N : Nat} (b : GapTuple m N) :
    ∀ p q, p < q → q ≤ m → gapPrefix b p < gapPrefix b q := by
  intro p q hpq hqm
  induction q with
  | zero => omega
  | succ q' ih =>
    have hq'm : q' < m := by omega
    simp only [gapPrefix, hq'm, ↓reduceDIte]
    have hpos := b.pos ⟨q', hq'm⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hpq) with hlt | heq
    · have := ih hlt (by omega); omega
    · subst heq; omega

private theorem gapPrefix_eq_finSum :
    ∀ (m N : Nat) (b : GapTuple m N), gapPrefix b m = finSum b.gap := by
  intro m
  induction m with
  | zero => intro N b; rfl
  | succ m' ih =>
    intro N b
    simp only [gapPrefix, Nat.lt_succ_self, ↓reduceDIte, finSum]
    let b' : GapTuple m' N :=
      { gap := fun i => b.gap ⟨i.val, by omega⟩
        pos := fun i => b.pos ⟨i.val, by omega⟩
        sum_le := by
          have h := b.sum_le
          simp only [finSum] at h
          omega }
    have hih := ih N b'
    have hpref : ∀ p, p ≤ m' → gapPrefix b p = gapPrefix b' p := by
      intro p hp
      induction p with
      | zero => rfl
      | succ p' ihp =>
        have hp1 : p' < m' + 1 := by omega
        have hp2 : p' < m' := by omega
        simp only [gapPrefix, hp1, hp2, ↓reduceDIte, b']
        rw [ihp (by omega)]
    rw [hpref m' (Nat.le_refl m'), hih]

private theorem gapPrefix_le_N {m N : Nat} (b : GapTuple m N) (p : Nat) (hp : p ≤ m) :
    gapPrefix b p ≤ N := by
  rcases Nat.lt_or_eq_of_le hp with hlt | heq
  · have := gapPrefix_strict b p m hlt (Nat.le_refl m)
    rw [gapPrefix_eq_finSum] at this
    have := b.sum_le
    omega
  · subst heq; rw [gapPrefix_eq_finSum]; exact b.sum_le

/-- 1-Interval contiguous block merge: given `b : GapTuple m N` and selector `g : IncTuple (d + 1) (m + 1)`,
    merges consecutive blocks of `b` between indices `g.val i` and `g.val (i + 1)`. -/
def merge1Int {d m N : Nat} (b : GapTuple m N) (g : IncTuple (d + 1) (m + 1)) : GapTuple d N :=
  let pts : IncTuple (d + 1) (N + 1) :=
    { val := fun i => ⟨gapPrefix b (g.val i).val, by
        have := gapPrefix_le_N b (g.val i).val (Nat.le_of_lt_succ (g.val i).isLt)
        omega⟩
      strict := fun i j h => gapPrefix_strict b _ _ (g.strict i j h) (Nat.le_of_lt_succ (g.val j).isLt) }
  tupleGaps pts

/-- A coloring of `GapTuple d N` avoids monochromatic `1`-interval `m`-merges (`GR_sym^(1)`). -/
def OneIntGRFree {d m N r : Nat} (c : GapTuple d N → Fin r) : Prop :=
  ∀ b : GapTuple m N, ∃ g1 g2 : IncTuple (d + 1) (m + 1), c (merge1Int b g1) ≠ c (merge1Int b g2)

/-- Helper: `gapPrefix (tupleGaps S) p + (S.val 0).val = (S.val p).val`. -/
private theorem gapPrefix_tupleGaps {m N : Nat} (S : IncTuple (m + 1) (N + 1)) :
    ∀ p (hp : p ≤ m), gapPrefix (tupleGaps S) p + (S.val ⟨0, Nat.zero_lt_succ m⟩).val = (S.val ⟨p, by omega⟩).val := by
  intro p hp
  induction p with
  | zero => simp [gapPrefix]
  | succ p' ih =>
    have hpm : p' < m := by omega
    simp only [gapPrefix, hpm, ↓reduceDIte]
    have hgap : (tupleGaps S).gap ⟨p', hpm⟩ = (S.val ⟨p' + 1, by omega⟩).val - (S.val ⟨p', by omega⟩).val := rfl
    rw [hgap]
    have hih := ih (by omega)
    have hlt := S.strict ⟨p', by omega⟩ ⟨p' + 1, by omega⟩ (by dsimp only; omega)
    omega

/-- **Theorem 1.3 (Bridge II — 1-Interval Symmetric GR → Toeplitz Hypergraph Ramsey):**
    Every `OneIntGRFree` `r`-coloring of the gap simplex `GapTuple d N` induces a
    `HyperRamseyFree` Toeplitz `r`-coloring of `(d + 1)`-subsets of `Fin (N + 1)`
    avoiding monochromatic `K_{m + 1}^{(d + 1)}`.
    In particular, `R_r^(k)(m) ≥ GR_sym^(1)(1, m - 1, k - 1, r) + 1`. -/
theorem one_interval_gr_to_toeplitz_hypergraph {d m N r : Nat}
    (c : GapTuple d N → Fin r) (hc : OneIntGRFree (m := m) c) :
    HyperRamseyFree (m := m + 1) (fun x : IncTuple (d + 1) (N + 1) => c (tupleGaps x)) := by
  intro S
  obtain ⟨g1, g2, hne⟩ := hc (tupleGaps S)
  refine ⟨g1, g2, ?_⟩
  dsimp only
  have hmerge : ∀ g : IncTuple (d + 1) (m + 1), tupleGaps (compInc S g) = merge1Int (tupleGaps S) g := by
    intro g
    cases h : merge1Int (tupleGaps S) g with | mk mg mpos msum =>
    have hgap : (tupleGaps (compInc S g)).gap = mg := by
      have hmdef : mg = (merge1Int (tupleGaps S) g).gap := by rw [h]
      rw [hmdef]
      funext i
      change (S.val (g.val ⟨i.val + 1, by omega⟩)).val - (S.val (g.val ⟨i.val, by omega⟩)).val
        = gapPrefix (tupleGaps S) (g.val ⟨i.val + 1, by omega⟩).val - gapPrefix (tupleGaps S) (g.val ⟨i.val, by omega⟩).val
      have h1 := gapPrefix_tupleGaps S (g.val ⟨i.val, by omega⟩).val (Nat.le_of_lt_succ (g.val ⟨i.val, by omega⟩).isLt)
      have h2 := gapPrefix_tupleGaps S (g.val ⟨i.val + 1, by omega⟩).val (Nat.le_of_lt_succ (g.val ⟨i.val + 1, by omega⟩).isLt)
      have hf1 : (⟨(g.val ⟨i.val, by omega⟩).val, by omega⟩ : Fin (m + 1)) = g.val ⟨i.val, by omega⟩ := Fin.ext rfl
      have hf2 : (⟨(g.val ⟨i.val + 1, by omega⟩).val, by omega⟩ : Fin (m + 1)) = g.val ⟨i.val + 1, by omega⟩ := Fin.ext rfl
      rw [hf1] at h1
      rw [hf2] at h2
      omega
    cases htg : tupleGaps (compInc S g) with | mk tg tpos tsum =>
    rw [htg] at hgap
    subst hgap
    rfl
  rw [hmerge g1, hmerge g2]
  exact hne

/-! ## Axiom Audit -/
#print axioms ParamWord.ext
#print axioms composePW_assoc
#print axioms gr_t1_iff_dr_t0
#print axioms minima_quotient_transfer
#print axioms one_interval_gr_to_toeplitz_hypergraph

end GRBridgeParts
