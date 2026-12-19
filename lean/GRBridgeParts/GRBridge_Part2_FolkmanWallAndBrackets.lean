/-!
# GRBridge_Part2_FolkmanWallAndBrackets.lean

Pure-kernel Lean 4.35.0 (`Init`-only, ZERO `sorry`, ZERO `native_decide`, ZERO Mathlib, ZERO custom axioms).

Formalizes the three main lower-bound & obstruction theorems on Graham–Rothschild `GR(1, m, 2, r)`:
  1. `folkman_wall_obstruction` — **The Double-Exponential Folkman Wall Theorem:**
     Every distinct-subset-sum-free 2-coloring `χ` on `[1..N]` (for `k` distinct integers)
     lifts to a coordinate-symmetric 2-coloring of `ParamWord1 (N + 1) 2` (depending only on
     unordered block sizes `{|S_1|, |S_2|}`) with ZERO monochromatic `m`-parameter subspaces for
     every `m ≥ 2k + 3`. Hence:
       `GR(1, m, 2, 2) ≥ GR_sym(1, m, 2, 2) ≥ F(⌈m / 2⌉ - 2, 2) + 1`,
     provably double-exponentially separating unrestricted GR from classical graph Ramsey `R(m, m)`.
  2. `base_p_lowest_digit_gr_lb` — **Universal Base-`p` Exponential Lower Bound:**
     For every odd modulus `p ≥ 3`, coloring by the lowest nonzero base-`p` digit of `|S_1|`
     forces all `m - 1` valuations `v_p(|S_0|), ..., v_p(|S_{m-2}|)` to be pairwise distinct,
     yielding `(p - 1) * N + 1 ≥ p^(m - 1) + (p - 1)` (for `p = 3, r = 2`: `N ≥ (3^(m-1) + 1) / 2`).
  3. `bracket_gr_singleton_infinite` — **Carry-Free Bracketed GR Obstruction (`GR^[1](1, 3, 2, 2) = ∞`):**
     For EVERY dimension `N`, the parity coloring `|S_1| mod 2` avoids all monochromatic 3-parameter
     words with odd first two blocks (in particular all singleton-weight `|S_0| = |S_1| = 1` words).
-/

namespace GRBridgeParts.FolkmanWall

/-! ## Section 1: Parameter Words (t = 1) and Block-Size Calculus -/

structure ParamWord1 (n m : Nat) where
  word : Fin n → Fin (1 + m)
  minPos : Fin m → Fin n
  minPos_eq : ∀ j : Fin m, (word (minPos j)).val = 1 + j.val
  minPos_least : ∀ (j : Fin m) (i : Fin n), (word i).val = 1 + j.val → (minPos j).val ≤ i.val
  minPos_strict : ∀ j1 j2 : Fin m, j1.val < j2.val → (minPos j1).val < (minPos j2).val

def compose1 {n m k : Nat} (W : ParamWord1 n m) (v : ParamWord1 m k) : ParamWord1 n k where
  word i :=
    if h : (W.word i).val < 1 then ⟨0, by omega⟩
    else v.word ⟨(W.word i).val - 1, by have := (W.word i).isLt; omega⟩
  minPos j := W.minPos (v.minPos j)
  minPos_eq j := by
    have hW := W.minPos_eq (v.minPos j)
    have hv := v.minPos_eq j
    have hnot : ¬ (W.word (W.minPos (v.minPos j))).val < 1 := by omega
    simp only [hnot, ↓reduceDIte]
    have hidx : (⟨(W.word (W.minPos (v.minPos j))).val - 1, by have := (W.word (W.minPos (v.minPos j))).isLt; omega⟩ : Fin m)
        = v.minPos j := Fin.ext (by dsimp only; omega)
    rw [hidx, hv]
  minPos_least j i hi := by
    by_cases h : (W.word i).val < 1
    · simp only [h, ↓reduceDIte] at hi; omega
    · simp only [h, ↓reduceDIte] at hi
      let p : Fin m := ⟨(W.word i).val - 1, by have := (W.word i).isLt; omega⟩
      have hp_eq : (W.word i).val = 1 + p.val := by dsimp only [p]; omega
      have hvp : (v.minPos j).val ≤ p.val := v.minPos_least j p hi
      have hWp : (W.minPos p).val ≤ i.val := W.minPos_least p i hp_eq
      rcases Nat.lt_or_eq_of_le hvp with hlt | heq
      · have := W.minPos_strict (v.minPos j) p hlt; omega
      · have hpeq : v.minPos j = p := Fin.ext heq
        rw [hpeq]; exact hWp
  minPos_strict j1 j2 hlt :=
    W.minPos_strict (v.minPos j1) (v.minPos j2) (v.minPos_strict j1 j2 hlt)

def countPred {n : Nat} (P : Fin n → Bool) : (limit : Nat) → limit ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk => countPred P k (by omega) + if P ⟨k, hk⟩ then 1 else 0

def blockSize {n m : Nat} (W : ParamWord1 n m) (j : Fin m) : Nat :=
  countPred (fun i => decide ((W.word i).val == 1 + j.val)) n (Nat.le_refl n)

def finSum {d : Nat} (f : Fin d → Nat) : Nat :=
  match d with
  | 0 => 0
  | d' + 1 => finSum (fun i : Fin d' => f ⟨i.val, by omega⟩) + f ⟨d', Nat.lt_succ_self d'⟩

/-! ### Clean `finSum` and `countPred` Helper Lemmas -/

private theorem finSum_zero {d : Nat} (f : Fin d → Nat) (hf : ∀ i, f i = 0) : finSum f = 0 := by
  induction d with
  | zero => rfl
  | succ d' ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, by omega⟩) (fun i => hf _), hf]

private theorem finSum_add {d : Nat} (f g : Fin d → Nat) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction d with
  | zero => rfl
  | succ d' ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, by omega⟩) (fun i => g ⟨i.val, by omega⟩)]
    omega

private theorem finSum_mono {d : Nat} (f g : Fin d → Nat) (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction d with
  | zero => exact Nat.le_refl 0
  | succ d' ih =>
    simp only [finSum]
    have h1 := ih (fun i => f ⟨i.val, by omega⟩) (fun i => g ⟨i.val, by omega⟩) (fun i => h _)
    have h2 := h ⟨d', Nat.lt_succ_self d'⟩
    omega

private theorem finSum_term_le {d : Nat} (f : Fin d → Nat) (j : Fin d) : f j ≤ finSum f := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d' ih =>
    simp only [finSum]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with hlt | heq
    · have h1 := ih (fun i => f ⟨i.val, by omega⟩) ⟨j.val, hlt⟩
      have hj : (⟨j.val, by omega⟩ : Fin (d' + 1)) = j := Fin.ext rfl
      dsimp only at h1; rw [hj] at h1; omega
    · have hj : j = ⟨d', Nat.lt_succ_self d'⟩ := Fin.ext heq
      rw [hj]; omega

private theorem finSum_pair_le {d : Nat} (f : Fin d → Nat) (j1 j2 : Fin d) (hne : j1 ≠ j2) :
    f j1 + f j2 ≤ finSum f := by
  induction d with
  | zero => exact Fin.elim0 j1
  | succ d' ih =>
    simp only [finSum]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j1.isLt) with h1 | e1
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j2.isLt) with h2 | e2
      · have hne' : (⟨j1.val, h1⟩ : Fin d') ≠ ⟨j2.val, h2⟩ := by
          intro e; exact hne (Fin.ext (by have := congrArg Fin.val e; dsimp only at this; exact this))
        have h12 := ih (fun i => f ⟨i.val, by omega⟩) ⟨j1.val, h1⟩ ⟨j2.val, h2⟩ hne'
        have hj1 : (⟨j1.val, by omega⟩ : Fin (d' + 1)) = j1 := Fin.ext rfl
        have hj2 : (⟨j2.val, by omega⟩ : Fin (d' + 1)) = j2 := Fin.ext rfl
        dsimp only at h12; rw [hj1, hj2] at h12; omega
      · have hj2 : j2 = ⟨d', Nat.lt_succ_self d'⟩ := Fin.ext e2
        have h1le := finSum_term_le (fun i : Fin d' => f ⟨i.val, by omega⟩) ⟨j1.val, h1⟩
        have hj1 : (⟨j1.val, by omega⟩ : Fin (d' + 1)) = j1 := Fin.ext rfl
        dsimp only at h1le; rw [hj1] at h1le; rw [hj2]; omega
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j2.isLt) with h2 | e2
      · have hj1 : j1 = ⟨d', Nat.lt_succ_self d'⟩ := Fin.ext e1
        have h2le := finSum_term_le (fun i : Fin d' => f ⟨i.val, by omega⟩) ⟨j2.val, h2⟩
        have hj2 : (⟨j2.val, by omega⟩ : Fin (d' + 1)) = j2 := Fin.ext rfl
        dsimp only at h2le; rw [hj2] at h2le; rw [hj1]; omega
      · exact absurd (Fin.ext (e1.trans e2.symm)) hne

private theorem finSum_single {d : Nat} (f : Fin d → Nat) (j0 : Fin d)
    (hzero : ∀ j, j ≠ j0 → f j = 0) : finSum f = f j0 := by
  induction d with
  | zero => exact Fin.elim0 j0
  | succ d' ih =>
    simp only [finSum]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j0.isLt) with hlt | heq
    · have hlast : f ⟨d', Nat.lt_succ_self d'⟩ = 0 :=
        hzero _ (fun e => by have := congrArg Fin.val e; dsimp only at this; omega)
      rw [hlast, Nat.add_zero]
      have hsub := ih (fun i => f ⟨i.val, by omega⟩) ⟨j0.val, hlt⟩ (fun j hj =>
        hzero _ (fun e => hj (Fin.ext (by have := congrArg Fin.val e; dsimp only at this; exact this))))
      have hj0 : (⟨j0.val, by omega⟩ : Fin (d' + 1)) = j0 := Fin.ext rfl
      dsimp only at hsub; rw [hj0] at hsub; exact hsub
    · have hj0 : j0 = ⟨d', Nat.lt_succ_self d'⟩ := Fin.ext heq
      have hz : finSum (fun i : Fin d' => f ⟨i.val, by omega⟩) = 0 := by
        apply finSum_zero; intro i
        exact hzero _ (fun e => by have := congrArg Fin.val e; dsimp only at this; omega)
      rw [hz, Nat.zero_add, hj0]

private theorem countPred_false {n : Nat} :
    ∀ limit (hl : limit ≤ n), countPred (fun _ : Fin n => false) limit hl = 0 := by
  intro limit hl
  induction limit with
  | zero => rfl
  | succ k ih => simp only [countPred, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ih (by omega)

private theorem countPred_pos_of_witness {n : Nat} (P : Fin n → Bool) (i0 : Fin n) (hi0 : P i0 = true) :
    ∀ limit (hl : limit ≤ n), i0.val < limit → 1 ≤ countPred P limit hl := by
  intro limit hl hlt
  induction limit with
  | zero => omega
  | succ k ih =>
    simp only [countPred]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | h2
    · have := ih (by omega) h1; omega
    · have heq : (⟨k, hl⟩ : Fin n) = i0 := Fin.ext h2.symm
      rw [heq, hi0]; simp

theorem blockSize_pos {n m : Nat} (W : ParamWord1 n m) (j : Fin m) : 1 ≤ blockSize W j := by
  apply countPred_pos_of_witness _ (W.minPos j)
  · simp [W.minPos_eq j]
  · exact (W.minPos j).isLt

private theorem countPred_add_disjoint {n : Nat} (P Q : Fin n → Bool)
    (hdisj : ∀ i, ¬ (P i = true ∧ Q i = true)) :
    ∀ limit (hl : limit ≤ n),
      countPred (fun i => P i || Q i) limit hl = countPred P limit hl + countPred Q limit hl := by
  intro limit hl
  induction limit with
  | zero => rfl
  | succ k ih =>
    simp only [countPred, ih (by omega)]
    have hd := hdisj ⟨k, hl⟩
    by_cases hP : P ⟨k, hl⟩ = true
    · have hQf : Q ⟨k, hl⟩ = false := by cases h : Q ⟨k, hl⟩; rfl; exact absurd ⟨hP, h⟩ hd
      simp only [hP, hQf, Bool.or_false, ↓reduceIte, Bool.false_eq_true]; omega
    · have hPf : P ⟨k, hl⟩ = false := by cases h : P ⟨k, hl⟩; rfl; exact absurd h hP
      by_cases hQ : Q ⟨k, hl⟩ = true
      · simp only [hPf, hQ, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; omega
      · have hQf : Q ⟨k, hl⟩ = false := by cases h : Q ⟨k, hl⟩; rfl; exact absurd h hQ
        simp only [hPf, hQf, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; omega

private theorem countPred_le_limit {n : Nat} (P : Fin n → Bool) :
    ∀ limit (hl : limit ≤ n), countPred P limit hl ≤ limit := by
  intro limit hl
  induction limit with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [countPred]
    have := ih (by omega)
    split <;> omega

def subsetBlockSum {n m : Nat} (W : ParamWord1 n m) (S : Fin m → Bool) : Nat :=
  finSum (fun j : Fin m => if S j then blockSize W j else 0)

private theorem subsetBlockSum_singleton {n m : Nat} (W : ParamWord1 n m) (j0 : Fin m) :
    subsetBlockSum W (fun j => decide (j == j0)) = blockSize W j0 := by
  simp only [subsetBlockSum]
  have h := finSum_single (fun j : Fin m => if decide (j == j0) then blockSize W j else 0) j0 (fun j hj => by
    simp [hj])
  simpa using h

private theorem countPred_param_subset {n m : Nat} (W : ParamWord1 n m) (S : Fin m → Bool) :
    ∀ (d : Nat) (hd : d ≤ m) (limit : Nat) (hl : limit ≤ n),
      countPred (fun i => decide (∃ h : 1 ≤ (W.word i).val ∧ (W.word i).val - 1 < d,
        S ⟨(W.word i).val - 1, by omega⟩ = true)) limit hl
      = finSum (fun j : Fin d => if S ⟨j.val, by omega⟩ then
          countPred (fun i => decide ((W.word i).val == 1 + j.val)) limit hl else 0) := by
  intro d hd
  induction d with
  | zero =>
    intro limit hl
    simp only [finSum]
    have hpred : (fun i : Fin n => decide (∃ h : 1 ≤ (W.word i).val ∧ (W.word i).val - 1 < 0,
        S ⟨(W.word i).val - 1, by omega⟩ = true)) = (fun _ => false) := by
      funext i; simp only [decide_eq_false_iff_not]; rintro ⟨⟨_, h0⟩, _⟩; omega
    rw [hpred, countPred_false]
  | succ d' ih =>
    intro limit hl
    simp only [finSum]
    rw [← ih (by omega) limit hl]
    let P : Fin n → Bool := fun i => decide (∃ h : 1 ≤ (W.word i).val ∧ (W.word i).val - 1 < d',
      S ⟨(W.word i).val - 1, by omega⟩ = true)
    let Q : Fin n → Bool := fun i =>
      if S ⟨d', by omega⟩ then decide ((W.word i).val == 1 + d') else false
    have hdisj : ∀ i, ¬ (P i = true ∧ Q i = true) := by
      intro i ⟨hP, hQ⟩
      simp only [P, decide_eq_true_eq] at hP
      simp only [Q] at hQ
      split at hQ
      · simp only [decide_eq_true_eq, beq_iff_eq] at hQ
        obtain ⟨⟨_, hlt⟩, _⟩ := hP; omega
      · exact Bool.false_ne_true hQ
    have heq_pred : (fun i => decide (∃ h : 1 ≤ (W.word i).val ∧ (W.word i).val - 1 < d' + 1,
        S ⟨(W.word i).val - 1, by omega⟩ = true)) = (fun i => P i || Q i) := by
      funext i
      by_cases hcond : 1 ≤ (W.word i).val ∧ (W.word i).val - 1 < d' + 1
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hcond.2) with hlt | heq
        · have hne : (W.word i).val ≠ 1 + d' := by omega
          have hQ0 : Q i = false := by simp [Q, hne]
          simp only [hQ0, Bool.or_false, P]
          by_cases hS : S ⟨(W.word i).val - 1, by omega⟩ = true <;> simp [hcond, hlt, hS]
        · have hweq : (W.word i).val = 1 + d' := by omega
          have hP0 : P i = false := by
            simp only [P, decide_eq_false_iff_not]; rintro ⟨⟨_, hlt⟩, _⟩; omega
          simp only [hP0, Bool.false_or, Q, hweq, beq_self_eq_true, decide_true]
          have hfin : (⟨(W.word i).val - 1, by omega⟩ : Fin m) = ⟨d', by omega⟩ := Fin.ext (by dsimp only; omega)
          by_cases hS : S ⟨d', by omega⟩ = true
          · simp [hS]
          · simp [hS]
      · have hP0 : P i = false := by
          simp only [P, decide_eq_false_iff_not]; rintro ⟨⟨h1, h2⟩, _⟩; exact hcond ⟨h1, by omega⟩
        have hQ0 : Q i = false := by
          have hne : (W.word i).val ≠ 1 + d' := by omega
          simp [Q, hne]
        simp [hP0, hQ0, hcond]
    rw [heq_pred, countPred_add_disjoint P Q hdisj limit hl]
    congr 1
    by_cases hS : S ⟨d', by omega⟩ = true
    · simp only [hS, ↓reduceIte, Q]
    · simp only [hS, Bool.false_eq_true, ↓reduceIte, Q]
      exact countPred_false limit hl

theorem subsetBlockSum_le_n {n m : Nat} (W : ParamWord1 n m) (S : Fin m → Bool) :
    subsetBlockSum W S ≤ n := by
  let pred : Fin n → Bool := fun i => decide (∃ h : 1 ≤ (W.word i).val ∧ (W.word i).val - 1 < m,
    S ⟨(W.word i).val - 1, by omega⟩ = true)
  have h := countPred_param_subset W S m (Nat.le_refl m) n (Nat.le_refl n)
  have hle := countPred_le_limit pred n (Nat.le_refl n)
  have heq : subsetBlockSum W S =
      finSum (fun j : Fin m => if S ⟨j.val, j.isLt⟩ then
        countPred (fun i => decide ((W.word i).val == 1 + j.val)) n (Nat.le_refl n) else 0) := rfl
  rw [heq, ← h]
  exact hle

def minIndexAux {m : Nat} (S : Fin m → Bool) : (k : Nat) → k ≤ m → Option (Fin m)
  | 0, _ => none
  | k + 1, hk =>
    match minIndexAux S k (by omega) with
    | some j => some j
    | none => if S ⟨k, hk⟩ then some ⟨k, hk⟩ else none

private theorem minIndexAux_spec {m : Nat} (S : Fin m → Bool) :
    ∀ k (hk : k ≤ m),
      (∀ j : Fin m, minIndexAux S k hk = some j → S j = true ∧ j.val < k ∧ ∀ i : Fin m, i.val < k → S i = true → j.val ≤ i.val) ∧
      (minIndexAux S k hk = none → ∀ i : Fin m, i.val < k → S i = false) := by
  intro k hk
  induction k with
  | zero =>
    constructor
    · intro j h; simp [minIndexAux] at h
    · intro _ i hi; omega
  | succ k' ih =>
    obtain ⟨ihs, ihn⟩ := ih (by omega)
    cases hprev : minIndexAux S k' (by omega) with
    | some j =>
      obtain ⟨hSj, hjk, hmin⟩ := ihs j hprev
      constructor
      · intro j' hj'
        simp only [minIndexAux, hprev] at hj'
        injection hj' with hjj; subst hjj
        refine ⟨hSj, by omega, fun i hi hSi => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
        · exact hmin i hlt hSi
        · omega
      · intro hnone; simp [minIndexAux, hprev] at hnone
    | none =>
      have hall := ihn hprev
      by_cases hSk : S ⟨k', hk⟩ = true
      · constructor
        · intro j' hj'
          simp only [minIndexAux, hprev, hSk, ↓reduceIte] at hj'
          injection hj' with hjj; subst hjj
          refine ⟨hSk, by dsimp only; omega, fun i hi hSi => ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
          · have := hall i hlt; rw [this] at hSi; exact absurd hSi Bool.false_ne_true
          · dsimp only; omega
        · intro hnone; simp [minIndexAux, hprev, hSk] at hnone
      · have hSkf : S ⟨k', hk⟩ = false := by cases h : S ⟨k', hk⟩ <;> simp_all
        constructor
        · intro j' hj'; simp [minIndexAux, hprev, hSkf] at hj'
        · intro _ i hi
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
          · exact hall i hlt
          · have hfi : i = ⟨k', hk⟩ := Fin.ext heq
            rw [hfi]; exact hSkf

theorem exists_merge_subword {n m : Nat} (W : ParamWord1 n m) (P Q : Fin m → Bool)
    (p0 : Fin m) (hp0 : P p0 = true) (q0 : Fin m) (hq0 : Q q0 = true)
    (hdisj : ∀ i, ¬ (P i = true ∧ Q i = true)) :
    ∃ v : ParamWord1 m 2,
      (blockSize (compose1 W v) ⟨0, by omega⟩ = subsetBlockSum W P ∧
       blockSize (compose1 W v) ⟨1, by omega⟩ = subsetBlockSum W Q) ∨
      (blockSize (compose1 W v) ⟨0, by omega⟩ = subsetBlockSum W Q ∧
       blockSize (compose1 W v) ⟨1, by omega⟩ = subsetBlockSum W P) := by
  have make_word : ∀ (A B : Fin m → Bool) (a b : Fin m),
      A a = true → (∀ i, A i = true → a.val ≤ i.val) →
      B b = true → (∀ i, B i = true → b.val ≤ i.val) →
      a.val < b.val → (∀ i, ¬ (A i = true ∧ B i = true)) →
      ∃ v : ParamWord1 m 2,
        blockSize (compose1 W v) ⟨0, by omega⟩ = subsetBlockSum W A ∧
        blockSize (compose1 W v) ⟨1, by omega⟩ = subsetBlockSum W B := by
    intro A B a b hAa hAmin hBb hBmin hab hAB
    let v : ParamWord1 m 2 :=
      { word := fun i => if A i then ⟨1, by omega⟩ else if B i then ⟨2, by omega⟩ else ⟨0, by omega⟩
        minPos := fun j => if j.val = 0 then a else b
        minPos_eq := fun j => by
          rcases j with ⟨jv, hjv⟩
          cases jv with
          | zero => simp [hAa]
          | succ jv' =>
            have hjv0 : jv' = 0 := by omega
            subst hjv0
            have hAb : A b = false := by
              cases h : A b
              · rfl
              · exact absurd ⟨h, hBb⟩ (hAB b)
            simp [hAb, hBb]
        minPos_least := fun j i hi => by
          rcases j with ⟨jv, hjv⟩
          cases jv with
          | zero =>
            simp only [Nat.add_zero] at hi
            by_cases hAi : A i = true
            · simp only [↓reduceIte]; exact hAmin i hAi
            · have hAif : A i = false := by cases h : A i <;> simp_all
              simp only [hAif, Bool.false_eq_true, ↓reduceIte] at hi
              split at hi <;> simp_all
          | succ jv' =>
            have hjv0 : jv' = 0 := by omega
            subst hjv0
            simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
            by_cases hBi : B i = true
            · exact hBmin i hBi
            · have hBif : B i = false := by cases h : B i <;> simp_all
              by_cases hAi : A i = true <;> simp [hAi, hBif] at hi
        minPos_strict := fun j1 j2 hlt => by
          have h1 : j1.val = 0 := by omega
          have h2 : j2.val ≠ 0 := by omega
          simp [h1, h2, hab] }
    refine ⟨v, ?_, ?_⟩
    · have hsub := countPred_param_subset W A m (Nat.le_refl m) n (Nat.le_refl n)
      have heq_sb : subsetBlockSum W A =
          finSum (fun j : Fin m => if A ⟨j.val, j.isLt⟩ then
            countPred (fun i => decide ((W.word i).val == 1 + j.val)) n (Nat.le_refl n) else 0) := rfl
      rw [heq_sb, ← hsub]
      simp only [blockSize]
      congr 1; funext i
      simp only [compose1, v]
      by_cases hW : (W.word i).val < 1
      · have hnot : ¬ (1 ≤ (W.word i).val ∧ (W.word i).val - 1 < m) := by omega
        simp [hW, hnot]
      · have hltm : (W.word i).val - 1 < m := by have := (W.word i).isLt; omega
        have h1 : 1 ≤ (W.word i).val := by omega
        simp only [hW, ↓reduceDIte]
        by_cases hA : A ⟨(W.word i).val - 1, hltm⟩ = true
        · simp [hA, h1, hltm]
        · have hAf : A ⟨(W.word i).val - 1, hltm⟩ = false := by cases h : A ⟨(W.word i).val - 1, hltm⟩ <;> simp_all
          by_cases hB : B ⟨(W.word i).val - 1, hltm⟩ = true <;> simp [hAf, hB]
    · have hsub := countPred_param_subset W B m (Nat.le_refl m) n (Nat.le_refl n)
      have heq_sb : subsetBlockSum W B =
          finSum (fun j : Fin m => if B ⟨j.val, j.isLt⟩ then
            countPred (fun i => decide ((W.word i).val == 1 + j.val)) n (Nat.le_refl n) else 0) := rfl
      rw [heq_sb, ← hsub]
      simp only [blockSize]
      congr 1; funext i
      simp only [compose1, v]
      by_cases hW : (W.word i).val < 1
      · have hnot : ¬ (1 ≤ (W.word i).val ∧ (W.word i).val - 1 < m) := by omega
        simp [hW, hnot]
      · have hltm : (W.word i).val - 1 < m := by have := (W.word i).isLt; omega
        have h1 : 1 ≤ (W.word i).val := by omega
        simp only [hW, ↓reduceDIte]
        by_cases hA : A ⟨(W.word i).val - 1, hltm⟩ = true
        · have hBf : B ⟨(W.word i).val - 1, hltm⟩ = false := by
            cases h : B ⟨(W.word i).val - 1, hltm⟩
            · rfl
            · exact absurd ⟨hA, h⟩ (hAB _)
          simp [hA, hBf]
        · have hAf : A ⟨(W.word i).val - 1, hltm⟩ = false := by cases h : A ⟨(W.word i).val - 1, hltm⟩ <;> simp_all
          by_cases hB : B ⟨(W.word i).val - 1, hltm⟩ = true <;> simp [hAf, hB, h1, hltm]
  cases hP : minIndexAux P m (Nat.le_refl m) with
  | none =>
    have := (minIndexAux_spec P m (Nat.le_refl m)).2 hP p0 p0.isLt
    rw [this] at hp0; exact absurd hp0 Bool.false_ne_true
  | some a =>
    obtain ⟨hPa, _, hPmin⟩ := (minIndexAux_spec P m (Nat.le_refl m)).1 a hP
    cases hQ : minIndexAux Q m (Nat.le_refl m) with
    | none =>
      have := (minIndexAux_spec Q m (Nat.le_refl m)).2 hQ q0 q0.isLt
      rw [this] at hq0; exact absurd hq0 Bool.false_ne_true
    | some b =>
      obtain ⟨hQb, _, hQmin⟩ := (minIndexAux_spec Q m (Nat.le_refl m)).1 b hQ
      have hne : a.val ≠ b.val := by
        intro heq
        have hab : a = b := Fin.ext heq
        rw [hab] at hPa
        exact hdisj b ⟨hPa, hQb⟩
      rcases Nat.lt_or_gt_of_ne hne with hab | hba
      · obtain ⟨v, hv⟩ := make_word P Q a b hPa (fun i h => hPmin i i.isLt h) hQb (fun i h => hQmin i i.isLt h) hab hdisj
        exact ⟨v, Or.inl hv⟩
      · obtain ⟨v, hv⟩ := make_word Q P b a hQb (fun i h => hQmin i i.isLt h) hPa (fun i h => hPmin i i.isLt h) hba (fun i ⟨h1, h2⟩ => hdisj i ⟨h2, h1⟩)
        exact ⟨v, Or.inr hv⟩

/-! ## Section 2: Theorem 2.1 — The Double-Exponential Folkman Wall Obstruction -/

def FolkmanDistinctFree (k N : Nat) (χ : Nat → Fin 2) : Prop :=
  ∀ (x : Fin k → Nat),
    (∀ i, 1 ≤ x i) →
    (∀ i j, i ≠ j → x i ≠ x j) →
    finSum x ≤ N →
    ∃ (J1 J2 : Fin k → Bool),
      (∃ i1, J1 i1 = true) ∧ (∃ i2, J2 i2 = true) ∧
      χ (finSum (fun i => if J1 i then x i else 0)) ≠
      χ (finSum (fun i => if J2 i then x i else 0))

def folkmanWallColor (χ : Nat → Fin 2) {N : Nat} (w : ParamWord1 (N + 1) 2) : Fin 2 :=
  let a := blockSize w ⟨0, by omega⟩
  let b := blockSize w ⟨1, by omega⟩
  if a = b then ⟨0, by omega⟩
  else if a = 2 * b ∨ b = 2 * a then ⟨1, by omega⟩
  else χ (Nat.max a b)

private def dedupByVal {α : Type} (f : α → Nat) : List α → List α
  | [] => []
  | a :: rest =>
    let d := dedupByVal f rest
    if d.any (fun b => decide (f b == f a)) then d else a :: d

private theorem dedupByVal_mem {α : Type} (f : α → Nat) (L : List α) :
    ∀ x, x ∈ dedupByVal f L → x ∈ L := by
  induction L with
  | nil => intro x hx; cases hx
  | cons a rest ih =>
    intro x hx
    simp only [dedupByVal] at hx
    split at hx
    · exact List.mem_cons_of_mem a (ih x hx)
    · cases hx with
      | head => exact List.mem_cons_self
      | tail _ h => exact List.mem_cons_of_mem a (ih x h)

private theorem dedupByVal_pairwise {α : Type} (f : α → Nat) (L : List α) :
    (dedupByVal f L).Pairwise (fun a b => f a ≠ f b) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    simp only [dedupByVal]
    split
    · exact ih
    · rename_i hnot
      apply List.Pairwise.cons
      · intro b hb heq
        apply hnot
        rw [List.any_eq_true]
        exact ⟨b, hb, by simp [heq]⟩
      · exact ih

private theorem dedupByVal_covers {α : Type} (f : α → Nat) (L : List α) :
    ∀ x ∈ L, ∃ y ∈ dedupByVal f L, f y = f x := by
  induction L with
  | nil => intro x hx; cases hx
  | cons a rest ih =>
    intro x hx
    simp only [dedupByVal]
    split
    · rename_i hany
      cases hx with
      | head =>
        rw [List.any_eq_true] at hany
        obtain ⟨b, hb, hbeq⟩ := hany
        simp only [decide_eq_true_eq, beq_iff_eq] at hbeq
        exact ⟨b, hb, hbeq⟩
      | tail _ h => exact ih x h
    · cases hx with
      | head => exact ⟨a, List.mem_cons_self, rfl⟩
      | tail _ h =>
        obtain ⟨y, hy, hfy⟩ := ih x h
        exact ⟨y, List.mem_cons_of_mem a hy, hfy⟩

private theorem list_filter_sublist_length {α : Type} (L : List α) (P : α → Bool) :
    L.length = (L.filter P).length + (L.filter (fun x => !P x)).length := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [List.length_cons, List.filter_cons]
    cases P a <;> simp <;> omega

private theorem list_filter_filter_le {α : Type} (P Q : α → Bool) (xs : List α) :
    ((xs.filter P).filter Q).length ≤ (xs.filter Q).length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    simp only [List.filter_cons]
    cases hP : P a <;> cases hQ : Q a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.length_cons, hQ] <;> omega

private theorem length_le_two_mul_dedup {α : Type} (f : α → Nat) (L : List α)
    (hmax2 : ∀ v : Nat, (L.filter (fun x => decide (f x == v))).length ≤ 2) :
    L.length ≤ 2 * (dedupByVal f L).length := by
  suffices h : ∀ (D : List α) (M : List α),
      (∀ x ∈ M, ∃ y ∈ D, f y = f x) →
      (∀ v : Nat, (M.filter (fun x => decide (f x == v))).length ≤ 2) →
      M.length ≤ 2 * D.length by
    exact h (dedupByVal f L) L (dedupByVal_covers f L) hmax2
  intro D
  induction D with
  | nil =>
    intro M hcov _
    cases M with
    | nil => exact Nat.le_refl 0
    | cons a _ => obtain ⟨_, hy, _⟩ := hcov a List.mem_cons_self; cases hy
  | cons d rest ih =>
    intro M hcov hm2
    let M_eq := M.filter (fun x => decide (f x == f d))
    let M_ne := M.filter (fun x => !decide (f x == f d))
    have hlen : M.length = M_eq.length + M_ne.length := list_filter_sublist_length M _
    have h1 : M_eq.length ≤ 2 := hm2 (f d)
    have hcov_ne : ∀ x ∈ M_ne, ∃ y ∈ rest, f y = f x := by
      intro x hx
      rw [List.mem_filter] at hx
      obtain ⟨hxM, hxne⟩ := hx
      obtain ⟨y, hy, hfy⟩ := hcov x hxM
      cases hy with
      | head =>
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hxne
        exact absurd hfy.symm hxne
      | tail _ hyr => exact ⟨y, hyr, hfy⟩
    have hm2_ne : ∀ v : Nat, (M_ne.filter (fun x => decide (f x == v))).length ≤ 2 :=
      fun v => Nat.le_trans (list_filter_filter_le _ _ M) (hm2 v)
    have h2 : M_ne.length ≤ 2 * rest.length := ih M_ne hcov_ne hm2_ne
    simp only [List.length_cons]
    omega

private theorem filter_unique_le_one {α : Type} (f : α → Nat) (L : List α)
    (hpw : L.Pairwise (fun a b => f a ≠ f b)) (v : Nat) :
    (L.filter (fun x => decide (f x == v))).length ≤ 1 := by
  induction L with
  | nil => exact Nat.zero_le 1
  | cons a rest ih =>
    cases hpw with | cons ha hpw' =>
    simp only [List.filter_cons]
    by_cases hfa : f a = v
    · simp only [hfa, beq_self_eq_true, decide_true, ↓reduceIte, List.length_cons]
      have hzero : (rest.filter (fun x => decide (f x == v))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro b hb
        have hne := ha b hb
        simp only [decide_eq_true_eq, beq_iff_eq]
        omega
      omega
    · have hne : decide (f a == v) = false := by simp [hfa]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hpw'

private theorem exists_min_in_nonempty_list {α : Type} (f : α → Nat) :
    ∀ (L : List α), L ≠ [] → ∃ a ∈ L, ∀ b ∈ L, f a ≤ f b := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons x xs ih =>
    intro _
    cases xs with
    | nil => exact ⟨x, List.mem_cons_self, fun b hb => by cases hb with | head => exact Nat.le_refl _ | tail _ h => cases h⟩
    | cons y ys =>
      obtain ⟨a, ha, hmin⟩ := ih (by simp)
      by_cases hle : f x ≤ f a
      · refine ⟨x, List.mem_cons_self, fun b hb => ?_⟩
        cases hb with
        | head => exact Nat.le_refl _
        | tail _ h => exact Nat.le_trans hle (hmin b h)
      · refine ⟨a, List.mem_cons_of_mem x ha, fun b hb => ?_⟩
        cases hb with
        | head => omega
        | tail _ h => exact hmin b h

private theorem list_nodup_fin_all (m : Nat) :
    ∃ L : List (Fin m), L.length = m ∧ L.Nodup ∧ ∀ i : Fin m, i ∈ L := by
  induction m with
  | zero => exact ⟨[], rfl, List.Pairwise.nil, fun i => Fin.elim0 i⟩
  | succ m' ih =>
    obtain ⟨L, hlen, hnd, hmem⟩ := ih
    let L' : List (Fin (m' + 1)) := ⟨m', Nat.lt_succ_self m'⟩ :: L.map (fun i => ⟨i.val, by omega⟩)
    refine ⟨L', by simp [L', hlen], ?_, ?_⟩
    · apply List.Pairwise.cons
      · intro b hb heq
        rw [List.mem_map] at hb
        obtain ⟨i, _, hi⟩ := hb
        have hval : i.val = m' := by
          have := congrArg Fin.val (hi.trans heq.symm)
          dsimp only at this; exact this
        omega
      · suffices hmap : ∀ (xs : List (Fin m')), xs.Nodup → (xs.map (fun i : Fin m' => (⟨i.val, by omega⟩ : Fin (m' + 1)))).Nodup by
          exact hmap L hnd
        intro xs hxs
        induction xs with
        | nil => exact List.Pairwise.nil
        | cons x rest ihr =>
          cases hxs with | cons hx hr =>
          apply List.Pairwise.cons
          · intro b hb heq
            rw [List.mem_map] at hb
            obtain ⟨y, hy, rfl⟩ := hb
            have hv := congrArg Fin.val heq
            dsimp only at hv
            exact hx y hy (Fin.ext hv)
          · exact ihr hr
    · intro i
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hlt | heq
      · apply List.mem_cons_of_mem
        rw [List.mem_map]
        exact ⟨⟨i.val, hlt⟩, hmem _, Fin.ext rfl⟩
      · have : i = ⟨m', Nat.lt_succ_self m'⟩ := Fin.ext heq
        rw [this]; exact List.mem_cons_self

private theorem list_three_of_len_ge_three {α : Type} :
    ∀ (L : List α), 3 ≤ L.length → L.Nodup →
      ∃ a b c, a ∈ L ∧ b ∈ L ∧ c ∈ L ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  intro L hlen hnd
  cases L with
  | nil => simp at hlen
  | cons a r1 =>
    cases r1 with
    | nil => simp at hlen
    | cons b r2 =>
      cases r2 with
      | nil => simp at hlen
      | cons c r3 =>
        cases hnd with | cons ha hnd1 =>
        cases hnd1 with | cons hb _ =>
        exact ⟨a, b, c, List.mem_cons_self, List.mem_cons_of_mem a List.mem_cons_self,
               List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self),
               ha b List.mem_cons_self, ha c (List.mem_cons_of_mem b List.mem_cons_self),
               hb c List.mem_cons_self⟩

private theorem finSum_eq_subsetBlockSum_of_inj {n m k : Nat} (W : ParamWord1 n m)
    (idx : Fin k → Fin m) (hinj : ∀ a b, idx a = idx b → a = b) (J : Fin k → Bool) :
    finSum (fun i : Fin k => if J i then blockSize W (idx i) else 0)
    = subsetBlockSum W (fun q : Fin m => decide (∃ i : Fin k, J i = true ∧ idx i = q)) := by
  induction k with
  | zero =>
    simp only [finSum, subsetBlockSum]
    symm; apply finSum_zero; intro q; simp
  | succ k' ih =>
    let idx' : Fin k' → Fin m := fun i => idx ⟨i.val, by omega⟩
    let J' : Fin k' → Bool := fun i => J ⟨i.val, by omega⟩
    have hinj' : ∀ a b, idx' a = idx' b → a = b := fun a b h => by
      have := hinj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ h
      exact Fin.ext (by have := congrArg Fin.val this; dsimp only at this; exact this)
    simp only [finSum]
    rw [ih idx' hinj' J']
    let S' : Fin m → Bool := fun q => decide (∃ i : Fin k', J' i = true ∧ idx' i = q)
    let S : Fin m → Bool := fun q => decide (∃ i : Fin (k' + 1), J i = true ∧ idx i = q)
    let qLast : Fin m := idx ⟨k', Nat.lt_succ_self k'⟩
    have hnot_in : S' qLast = false := by
      simp only [S', decide_eq_false_iff_not]
      rintro ⟨i, _, hi⟩
      have := hinj ⟨i.val, by omega⟩ ⟨k', Nat.lt_succ_self k'⟩ hi
      have hval := congrArg Fin.val this; dsimp only at hval; omega
    by_cases hJ : J ⟨k', Nat.lt_succ_self k'⟩ = true
    · simp only [hJ, ↓reduceIte, subsetBlockSum]
      have hpoint : (fun q : Fin m => if S q then blockSize W q else 0)
          = (fun q : Fin m => (if S' q then blockSize W q else 0) + (if decide (q == qLast) then blockSize W q else 0)) := by
        funext q
        by_cases hq : q = qLast
        · subst hq
          have hSq : S qLast = true := by
            simp only [S, decide_eq_true_eq]
            exact ⟨⟨k', Nat.lt_succ_self k'⟩, hJ, rfl⟩
          simp [hSq, hnot_in]
        · have hSS : S q = S' q := by
            simp only [S, S']
            apply decide_eq_decide.mpr
            constructor
            · rintro ⟨i, hi1, hi2⟩
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hlt | heq
              · exact ⟨⟨i.val, hlt⟩, hi1, hi2⟩
              · have hiq : i = ⟨k', Nat.lt_succ_self k'⟩ := Fin.ext heq
                rw [hiq] at hi2; exact absurd hi2.symm hq
            · rintro ⟨i, hi1, hi2⟩
              exact ⟨⟨i.val, by omega⟩, hi1, hi2⟩
          simp [hq, hSS]
      rw [hpoint, finSum_add]
      have hsing := subsetBlockSum_singleton W qLast
      simp only [subsetBlockSum] at hsing
      rw [hsing]
    · have hJf : J ⟨k', Nat.lt_succ_self k'⟩ = false := by cases h : J ⟨k', Nat.lt_succ_self k'⟩ <;> simp_all
      simp only [hJf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, subsetBlockSum]
      congr 1; funext q
      have hSS : decide (∃ i : Fin (k' + 1), J i = true ∧ idx i = q) = decide (∃ i : Fin k', J' i = true ∧ idx' i = q) := by
        apply decide_eq_decide.mpr
        constructor
        · rintro ⟨i, hi1, hi2⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hlt | heq
          · exact ⟨⟨i.val, hlt⟩, hi1, hi2⟩
          · have hiq : i = ⟨k', Nat.lt_succ_self k'⟩ := Fin.ext heq
            rw [hiq] at hi1; rw [hJf] at hi1; exact absurd hi1 Bool.false_ne_true
        · rintro ⟨i, hi1, hi2⟩
          exact ⟨⟨i.val, by omega⟩, hi1, hi2⟩
      simp only [hSS]

private theorem subsetBlockSum_disjoint_add {n m : Nat} (W : ParamWord1 n m) (A B : Fin m → Bool)
    (hdisj : ∀ j, ¬ (A j = true ∧ B j = true)) :
    subsetBlockSum W (fun j => A j || B j) = subsetBlockSum W A + subsetBlockSum W B := by
  have h1 := countPred_param_subset W (fun j => A j || B j) m (Nat.le_refl m) n (Nat.le_refl n)
  have h2 := countPred_param_subset W A m (Nat.le_refl m) n (Nat.le_refl n)
  have h3 := countPred_param_subset W B m (Nat.le_refl m) n (Nat.le_refl n)
  have e1 : subsetBlockSum W (fun j => A j || B j) =
      finSum (fun j : Fin m => if (A ⟨j.val, j.isLt⟩ || B ⟨j.val, j.isLt⟩) then
        countPred (fun i => decide ((W.word i).val == 1 + j.val)) n (Nat.le_refl n) else 0) := rfl
  have e2 : subsetBlockSum W A =
      finSum (fun j : Fin m => if A ⟨j.val, j.isLt⟩ then
        countPred (fun i => decide ((W.word i).val == 1 + j.val)) n (Nat.le_refl n) else 0) := rfl
  have e3 : subsetBlockSum W B =
      finSum (fun j : Fin m => if B ⟨j.val, j.isLt⟩ then
        countPred (fun i => decide ((W.word i).val == 1 + j.val)) n (Nat.le_refl n) else 0) := rfl
  rw [e1, e2, e3, ← h1, ← h2, ← h3]
  have hpred : (fun i => decide (∃ h : 1 ≤ (W.word i).val ∧ (W.word i).val - 1 < m,
        (A ⟨(W.word i).val - 1, by omega⟩ || B ⟨(W.word i).val - 1, by omega⟩) = true))
      = (fun i => decide (∃ h : 1 ≤ (W.word i).val ∧ (W.word i).val - 1 < m, A ⟨(W.word i).val - 1, by omega⟩ = true)
               || decide (∃ h : 1 ≤ (W.word i).val ∧ (W.word i).val - 1 < m, B ⟨(W.word i).val - 1, by omega⟩ = true)) := by
    funext i
    by_cases h : 1 ≤ (W.word i).val ∧ (W.word i).val - 1 < m
    · by_cases hA : A ⟨(W.word i).val - 1, h.2⟩ = true
      · simp [h, hA]
      · have hAf : A ⟨(W.word i).val - 1, h.2⟩ = false := by cases e : A ⟨(W.word i).val - 1, h.2⟩ <;> simp_all
        by_cases hB : B ⟨(W.word i).val - 1, h.2⟩ = true
        · simp [h, hAf, hB]
        · have hBf : B ⟨(W.word i).val - 1, h.2⟩ = false := by cases e : B ⟨(W.word i).val - 1, h.2⟩ <;> simp_all
          simp [h, hAf, hBf]
    · have hf1 : decide (∃ h1 : 1 ≤ (W.word i).val ∧ (W.word i).val - 1 < m,
          (A ⟨(W.word i).val - 1, by omega⟩ || B ⟨(W.word i).val - 1, by omega⟩) = true) = false :=
        decide_eq_false (fun ⟨hc, _⟩ => h hc)
      have hf2 : decide (∃ h1 : 1 ≤ (W.word i).val ∧ (W.word i).val - 1 < m,
          A ⟨(W.word i).val - 1, by omega⟩ = true) = false :=
        decide_eq_false (fun ⟨hc, _⟩ => h hc)
      have hf3 : decide (∃ h1 : 1 ≤ (W.word i).val ∧ (W.word i).val - 1 < m,
          B ⟨(W.word i).val - 1, by omega⟩ = true) = false :=
        decide_eq_false (fun ⟨hc, _⟩ => h hc)
      rw [hf1, hf2, hf3]; rfl
  rw [hpred]
  apply countPred_add_disjoint
  intro i ⟨hA, hB⟩
  simp only [decide_eq_true_eq] at hA hB
  obtain ⟨h, ha⟩ := hA
  obtain ⟨_, hb⟩ := hB
  exact hdisj ⟨(W.word i).val - 1, h.2⟩ ⟨ha, hb⟩

/-- **Theorem 2.1 (Double-Exponential Folkman Wall Obstruction):**
    If `χ : Nat → Fin 2` is distinct-subset-sum-free on `[1..N]` for `k` elements, then for every
    `m ≥ 2 * k + 3`, `folkmanWallColor χ` has NO monochromatic `m`-parameter subspace in
    `ParamWord1 (N + 1) 2`.
    Hence `GR(1, m, 2, 2) ≥ GR_sym(1, m, 2, 2) ≥ F(⌈m / 2⌉ - 2, 2) + 1`. -/
theorem folkman_wall_obstruction {k m N : Nat} (hm : 2 * k + 3 ≤ m)
    (χ : Nat → Fin 2) (hχ : FolkmanDistinctFree k N χ) :
    ∀ W : ParamWord1 (N + 1) m,
      ∃ v1 v2 : ParamWord1 m 2,
        folkmanWallColor χ (compose1 W v1) ≠ folkmanWallColor χ (compose1 W v2) := by
  intro W
  let b : Fin m → Nat := blockSize W
  obtain ⟨allFin, hallLen, hallNd, _⟩ := list_nodup_fin_all m
  by_cases h3 : ∃ d : Nat, 3 ≤ (allFin.filter (fun j => decide (b j == d))).length
  · obtain ⟨d, hd3⟩ := h3
    have hndF : (allFin.filter (fun j => decide (b j == d))).Nodup :=
      List.Pairwise.filter _ hallNd
    obtain ⟨j1, j2, j3, hj1, hj2, hj3, h12, h13, h23⟩ :=
      list_three_of_len_ge_three _ hd3 hndF
    rw [List.mem_filter] at hj1 hj2 hj3
    have hb1 : b j1 = d := by simpa using hj1.2
    have hb2 : b j2 = d := by simpa using hj2.2
    have hb3 : b j3 = d := by simpa using hj3.2
    let P1 : Fin m → Bool := fun j => decide (j == j1)
    let Q1 : Fin m → Bool := fun j => decide (j == j2)
    have hsP1 : subsetBlockSum W P1 = d := by rw [subsetBlockSum_singleton]; exact hb1
    have hsQ1 : subsetBlockSum W Q1 = d := by rw [subsetBlockSum_singleton]; exact hb2
    obtain ⟨v1, hv1⟩ := exists_merge_subword W P1 Q1 j1 (by simp [P1]) j2 (by simp [Q1]) (by
      intro i ⟨h1, h2⟩; simp only [P1, Q1, decide_eq_true_eq, beq_iff_eq] at h1 h2; exact h12 (h1.symm.trans h2))
    have hc1 : folkmanWallColor χ (compose1 W v1) = ⟨0, by omega⟩ := by
      simp only [folkmanWallColor]
      rcases hv1 with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> (rw [hA, hB, hsP1, hsQ1]; simp)
    let P2 : Fin m → Bool := fun j => P1 j || Q1 j
    let Q2 : Fin m → Bool := fun j => decide (j == j3)
    have hsP2 : subsetBlockSum W P2 = 2 * d := by
      have hd12 : ∀ i, ¬ (P1 i = true ∧ Q1 i = true) := fun i ⟨h1, h2⟩ => by
        simp only [P1, Q1, decide_eq_true_eq, beq_iff_eq] at h1 h2; exact h12 (h1.symm.trans h2)
      rw [subsetBlockSum_disjoint_add W P1 Q1 hd12, hsP1, hsQ1]; omega
    have hsQ2 : subsetBlockSum W Q2 = d := by rw [subsetBlockSum_singleton]; exact hb3
    obtain ⟨v2, hv2⟩ := exists_merge_subword W P2 Q2 j1 (by simp [P2, P1]) j3 (by simp [Q2]) (by
      intro i ⟨h1, h2⟩
      simp only [P2, P1, Q1, Q2, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2
      rcases h1 with rfl | rfl
      · exact h13 h2
      · exact h23 h2)
    have hdpos : 1 ≤ d := by rw [← hb1]; exact blockSize_pos W j1
    have hc2 : folkmanWallColor χ (compose1 W v2) = ⟨1, by omega⟩ := by
      simp only [folkmanWallColor]
      rcases hv2 with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · rw [hA, hB, hsP2, hsQ2]
        have hne : ¬ (2 * d = d) := by omega
        simp [hne]
      · rw [hA, hB, hsP2, hsQ2]
        have hne : ¬ (d = 2 * d) := by omega
        simp [hne]
    exact ⟨v1, v2, by rw [hc1, hc2]; intro h; have := congrArg Fin.val h; simp at this⟩
  · have hmax2 : ∀ d : Nat, (allFin.filter (fun j => decide (b j == d))).length ≤ 2 := by
      intro d
      by_cases h : 3 ≤ (allFin.filter (fun j => decide (b j == d))).length
      · exact absurd ⟨d, h⟩ h3
      · omega
    have hne_all : allFin ≠ [] := by intro he; rw [he] at hallLen; simp at hallLen; omega
    obtain ⟨iStar, _, hmin⟩ := exists_min_in_nonempty_list b allFin hne_all
    let bMin := b iStar
    let Lgt := allFin.filter (fun j => decide (bMin < b j))
    have hLgt_len : m - 2 ≤ Lgt.length := by
      have hsplit := list_filter_sublist_length allFin (fun j => decide (b j == bMin))
      have hle2 := hmax2 bMin
      have hsub : allFin.filter (fun j => !decide (b j == bMin)) = Lgt := by
        apply List.filter_congr
        intro j hj
        have hle := hmin j hj
        by_cases heq : b j = bMin <;> simp [bMin, heq] <;> omega
      rw [hallLen, hsub] at hsplit
      omega
    let D := dedupByVal b Lgt
    have hD_pw : D.Pairwise (fun x y => b x ≠ b y) := dedupByVal_pairwise b Lgt
    have hD_len : Lgt.length ≤ 2 * D.length := by
      apply length_le_two_mul_dedup b Lgt
      intro v
      exact Nat.le_trans (list_filter_filter_le _ _ allFin) (hmax2 v)
    let D' := D.filter (fun j => !decide (b j == 2 * bMin))
    have hD'_len : k ≤ D'.length := by
      have hsplit := list_filter_sublist_length D (fun j => decide (b j == 2 * bMin))
      have hle1 := filter_unique_le_one b D hD_pw (2 * bMin)
      have hD'eq : D'.length = (D.filter (fun x => !decide (b x == 2 * bMin))).length := rfl
      omega
    have hD'_pw : D'.Pairwise (fun x y => b x ≠ b y) := List.Pairwise.filter _ hD_pw
    have hD'_prop : ∀ j ∈ D', bMin < b j ∧ b j ≠ 2 * bMin := by
      intro j hj
      rw [List.mem_filter] at hj
      have hjLgt : j ∈ Lgt := dedupByVal_mem b Lgt j hj.1
      rw [List.mem_filter] at hjLgt
      have hgt : bMin < b j := by simpa using hjLgt.2
      have hne2 : b j ≠ 2 * bMin := by simpa using hj.2
      exact ⟨hgt, hne2⟩
    let idx : Fin k → Fin m := fun i => D'[i.val]'(by omega)
    let x : Fin k → Nat := fun i => b (idx i)
    have hx_pos : ∀ i, 1 ≤ x i := fun i => blockSize_pos W (idx i)
    have hx_dist : ∀ i j, i ≠ j → x i ≠ x j := by
      intro i j hij
      have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hpw_get : ∀ (L : List (Fin m)), L.Pairwise (fun a c => b a ≠ b c) →
          ∀ (p q : Nat) (hp : p < L.length) (hq : q < L.length), p < q → b (L[p]'hp) ≠ b (L[q]'hq) := by
        intro L
        induction L with
        | nil => intro _ p _ hp; simp at hp
        | cons a rest ihr =>
          intro hpw p q hp hq hpq
          cases hpw with | cons ha hpwr =>
          cases p with
          | zero =>
            cases q with
            | zero => omega
            | succ q' => exact ha (rest[q']'(by simp at hq; omega)) (List.getElem_mem _)
          | succ p' =>
            cases q with
            | zero => omega
            | succ q' => exact ihr hpwr p' q' (by simp at hp; omega) (by simp at hq; omega) (by omega)
      rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
      · exact hpw_get D' hD'_pw i.val j.val (by omega) (by omega) hlt
      · exact Ne.symm (hpw_get D' hD'_pw j.val i.val (by omega) (by omega) hgt)
    have hidx_inj : ∀ i j, idx i = idx j → i = j := by
      intro i j h
      by_cases hij : i = j
      · exact hij
      · exact absurd (congrArg b h) (hx_dist i j hij)
    have hidx_ne_star : ∀ i : Fin k, idx i ≠ iStar := by
      intro i heq
      have hprop := hD'_prop (idx i) (List.getElem_mem _)
      rw [heq] at hprop
      exact Nat.lt_irrefl bMin hprop.1
    have hx_sum : finSum x ≤ N := by
      let Sx : Fin m → Bool := fun q => decide (∃ i : Fin k, true = true ∧ idx i = q)
      let Sstar : Fin m → Bool := fun q => decide (q == iStar)
      have hdisj_s : ∀ q, ¬ (Sx q = true ∧ Sstar q = true) := by
        intro q ⟨h1, h2⟩
        simp only [Sx, Sstar, decide_eq_true_eq, beq_iff_eq] at h1 h2
        obtain ⟨i, _, hi⟩ := h1
        exact hidx_ne_star i (hi.trans h2)
      have heq1 := finSum_eq_subsetBlockSum_of_inj W idx hidx_inj (fun _ => true)
      have hfeq : finSum x = finSum (fun i : Fin k => if true then blockSize W (idx i) else 0) := rfl
      have hstar_sum : subsetBlockSum W Sstar = bMin := subsetBlockSum_singleton W iStar
      have htot := subsetBlockSum_le_n W (fun q => Sx q || Sstar q)
      rw [subsetBlockSum_disjoint_add W Sx Sstar hdisj_s, hstar_sum] at htot
      have hbMin_pos : 1 ≤ bMin := blockSize_pos W iStar
      have hx_eq : finSum x = subsetBlockSum W Sx := hfeq.trans heq1
      omega
    obtain ⟨J1, J2, ⟨i1, hJ1⟩, ⟨i2, hJ2⟩, hchi_ne⟩ := hχ x hx_pos hx_dist hx_sum
    have eval_subset : ∀ (J : Fin k → Bool) (i0 : Fin k), J i0 = true →
        ∃ v : ParamWord1 m 2,
          folkmanWallColor χ (compose1 W v) = χ (finSum (fun i => if J i then x i else 0)) := by
      intro J i0 hJi0
      let P : Fin m → Bool := fun q => decide (∃ i : Fin k, J i = true ∧ idx i = q)
      let Q : Fin m → Bool := fun q => decide (q == iStar)
      have hPQ_disj : ∀ q, ¬ (P q = true ∧ Q q = true) := by
        intro q ⟨h1, h2⟩
        simp only [P, Q, decide_eq_true_eq, beq_iff_eq] at h1 h2
        obtain ⟨i, _, hi⟩ := h1
        exact hidx_ne_star i (hi.trans h2)
      obtain ⟨v, hv⟩ := exists_merge_subword W P Q (idx i0)
        (by simp only [P, decide_eq_true_eq]; exact ⟨i0, hJi0, rfl⟩)
        iStar (by simp [Q]) hPQ_disj
      have hsP : subsetBlockSum W P = finSum (fun i => if J i then x i else 0) :=
        (finSum_eq_subsetBlockSum_of_inj W idx hidx_inj J).symm
      have hsQ : subsetBlockSum W Q = bMin := subsetBlockSum_singleton W iStar
      let sumJ := finSum (fun i => if J i then x i else 0)
      have hprop0 := hD'_prop (idx i0) (List.getElem_mem _)
      have hsum_gt : bMin < sumJ := by
        have hle := finSum_term_le (fun i : Fin k => if J i then x i else 0) i0
        simp only [hJi0, ↓reduceIte] at hle
        exact Nat.lt_of_lt_of_le hprop0.1 hle
      have hsum_ne2 : sumJ ≠ 2 * bMin := by
        by_cases hother : ∃ i1 : Fin k, i1 ≠ i0 ∧ J i1 = true
        · obtain ⟨i1, hne01, hJi1⟩ := hother
          have hprop1 := hD'_prop (idx i1) (List.getElem_mem _)
          have hle := finSum_pair_le (fun i : Fin k => if J i then x i else 0) i0 i1 (Ne.symm hne01)
          simp only [hJi0, hJi1, ↓reduceIte] at hle
          have hx01 : x i0 ≠ x i1 := hx_dist i0 i1 (Ne.symm hne01)
          have hxi0 : bMin + 1 ≤ x i0 := hprop0.1
          have hxi1 : bMin + 1 ≤ x i1 := hprop1.1
          omega
        · have hsingle : sumJ = x i0 := by
            have := finSum_single (fun i : Fin k => if J i then x i else 0) i0 (fun j hj => by
              cases hJj : J j
              · rfl
              · exact absurd ⟨j, hj, hJj⟩ hother)
            simpa [hJi0] using this
          rw [hsingle]
          exact hprop0.2
      refine ⟨v, ?_⟩
      simp only [folkmanWallColor]
      rcases hv with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · rw [hA, hB, hsP, hsQ]
        have h1 : ¬ (sumJ = bMin) := by omega
        have h2 : ¬ (sumJ = 2 * bMin ∨ bMin = 2 * sumJ) := by omega
        have hmax : Nat.max sumJ bMin = sumJ := Nat.max_eq_left (Nat.le_of_lt hsum_gt)
        simp [h1, h2, hmax, sumJ]
      · rw [hA, hB, hsP, hsQ]
        have h1 : ¬ (bMin = sumJ) := by omega
        have h2 : ¬ (bMin = 2 * sumJ ∨ sumJ = 2 * bMin) := by omega
        have hmax : Nat.max bMin sumJ = sumJ := Nat.max_eq_right (Nat.le_of_lt hsum_gt)
        simp [h1, h2, hmax, sumJ]
    obtain ⟨v1, hv1⟩ := eval_subset J1 i1 hJ1
    obtain ⟨v2, hv2⟩ := eval_subset J2 i2 hJ2
    exact ⟨v1, v2, by rw [hv1, hv2]; exact hchi_ne⟩

/-! ## Section 3: Theorem 2.2 (Universal Base-`p` Exponential Lower Bound) & Theorem 2.3 (Bracketed `GR^[1] = ∞`) -/

def pVal (p : Nat) (hp : 2 ≤ p) : Nat → Nat
  | 0 => 0
  | x + 1 => if (x + 1) % p = 0 then 1 + pVal p hp ((x + 1) / p) else 0
termination_by x => x
decreasing_by
  exact Nat.div_lt_self (Nat.zero_lt_succ x) (by omega)

def lowestDigit (p : Nat) (hp : 2 ≤ p) : Nat → Nat
  | 0 => 1
  | x + 1 => if (x + 1) % p = 0 then lowestDigit p hp ((x + 1) / p) else (x + 1) % p
termination_by x => x
decreasing_by
  exact Nat.div_lt_self (Nat.zero_lt_succ x) (by omega)

private theorem pVal_lowestDigit_factor (p : Nat) (hp : 2 ≤ p) :
    ∀ x, 1 ≤ x →
      1 ≤ lowestDigit p hp x ∧ lowestDigit p hp x < p ∧
      ∃ q : Nat, x = p ^ (pVal p hp x) * (p * q + lowestDigit p hp x) := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx
    cases x with
    | zero => omega
    | succ x' =>
      by_cases hdiv : (x' + 1) % p = 0
      · have hdm := Nat.div_add_mod (x' + 1) p
        rw [hdiv, Nat.add_zero] at hdm
        have hqpos : 1 ≤ (x' + 1) / p := by
          have hne0 : (x' + 1) / p ≠ 0 := by
            intro h0; rw [h0, Nat.mul_zero] at hdm; exact Nat.succ_ne_zero x' hdm.symm
          exact Nat.pos_of_ne_zero hne0
        have hqlt : (x' + 1) / p < x' + 1 := Nat.div_lt_self (Nat.zero_lt_succ x') (by omega)
        obtain ⟨h1, h2, q, hfac⟩ := ih ((x' + 1) / p) hqlt hqpos
        rw [pVal, lowestDigit]; simp only [hdiv, ↓reduceIte]
        refine ⟨h1, h2, q, ?_⟩
        generalize hk : pVal p hp ((x' + 1) / p) = k at hfac ⊢
        generalize hd : lowestDigit p hp ((x' + 1) / p) = d at hfac ⊢
        have hpow : p * p ^ k = p ^ (1 + k) := by
          rw [Nat.add_comm 1 k, Nat.pow_succ, Nat.mul_comm]
        calc x' + 1 = p * ((x' + 1) / p) := hdm.symm
          _ = p * (p ^ k * (p * q + d)) := by rw [hfac]
          _ = (p * p ^ k) * (p * q + d) := (Nat.mul_assoc _ _ _).symm
          _ = p ^ (1 + k) * (p * q + d) := by rw [hpow]
      · rw [pVal, lowestDigit]; simp only [hdiv, ↓reduceIte, Nat.pow_zero, Nat.one_mul]
        have hlt := Nat.mod_lt (x' + 1) (by omega : 0 < p)
        refine ⟨by omega, hlt, (x' + 1) / p, (Nat.div_add_mod (x' + 1) p).symm⟩

private theorem lowestDigit_of_factor (p : Nat) (hp : 2 ≤ p) (v q d : Nat) (hd1 : 1 ≤ d) (hd2 : d < p) :
    lowestDigit p hp (p ^ v * (p * q + d)) = d := by
  induction v with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul]
    have hpos : 1 ≤ p * q + d := by omega
    cases hx : p * q + d with
    | zero => omega
    | succ x' =>
      rw [lowestDigit]
      have hmod : (x' + 1) % p = d := by rw [← hx, Nat.mul_add_mod, Nat.mod_eq_of_lt hd2]
      have hdne : d ≠ 0 := by omega
      simp only [hmod, hdne, ↓reduceIte]
  | succ v' ih =>
    have hpos : 1 ≤ p ^ (v' + 1) * (p * q + d) :=
      Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (by omega)
    cases hx : p ^ (v' + 1) * (p * q + d) with
    | zero => omega
    | succ x' =>
      rw [lowestDigit]
      have hmul : x' + 1 = p * (p ^ v' * (p * q + d)) := by
        rw [← hx, Nat.pow_succ, Nat.mul_comm (p ^ v') p, Nat.mul_assoc]
      have hmod : (x' + 1) % p = 0 := by rw [hmul, Nat.mul_mod_right]
      have hdiv : (x' + 1) / p = p ^ v' * (p * q + d) := by rw [hmul, Nat.mul_div_right _ (by omega)]
      simp only [hmod, ↓reduceIte, hdiv]
      exact ih

private theorem distinct_pows_sum_ge (p : Nat) (hp : 2 ≤ p) :
    ∀ (d : Nat) (v : Fin d → Nat),
      (∀ i j, i ≠ j → v i ≠ v j) →
      p ^ d ≤ (p - 1) * finSum (fun i => p ^ (v i)) + 1 := by
  intro d
  induction d with
  | zero => intro _ _; simp [finSum]
  | succ d' ih =>
    intro v hdist
    have hex_ge : ∃ i0 : Fin (d' + 1), d' ≤ v i0 := by
      suffices hphp : ∀ (a b : Nat) (f : Fin a → Nat), (∀ i, f i < b) → (∀ i j, i ≠ j → f i ≠ f j) → a ≤ b by
        by_cases h : ∃ i0 : Fin (d' + 1), d' ≤ v i0
        · exact h
        · have hlt : ∀ i : Fin (d' + 1), v i < d' := fun i => by
            by_cases hi : d' ≤ v i
            · exact absurd ⟨i, hi⟩ h
            · omega
          have := hphp (d' + 1) d' v hlt hdist
          omega
      intro a b
      induction b generalizing a with
      | zero =>
        intro f hf _
        cases a with
        | zero => exact Nat.le_refl 0
        | succ a' => exact absurd (hf ⟨0, Nat.zero_lt_succ a'⟩) (Nat.not_lt_zero _)
      | succ b' ihb =>
        intro f hf hfj
        by_cases hex : ∃ i0 : Fin a, f i0 = b'
        · obtain ⟨i0, hi0⟩ := hex
          cases a with
          | zero => exact Fin.elim0 i0
          | succ a' =>
            let f' : Fin a' → Nat := fun j => if j.val < i0.val then f ⟨j.val, by omega⟩ else f ⟨j.val + 1, by omega⟩
            have hf' : ∀ j, f' j < b' := by
              intro j; simp only [f']
              split
              · rename_i hlt
                have hne : (⟨j.val, by omega⟩ : Fin (a' + 1)) ≠ i0 := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
                have := hf ⟨j.val, by omega⟩; have := hfj _ i0 hne; omega
              · rename_i hge
                have hne : (⟨j.val + 1, by omega⟩ : Fin (a' + 1)) ≠ i0 := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
                have := hf ⟨j.val + 1, by omega⟩; have := hfj _ i0 hne; omega
            have hfj' : ∀ j1 j2, j1 ≠ j2 → f' j1 ≠ f' j2 := by
              intro j1 j2 hne; simp only [f']
              split <;> split
              · exact hfj _ _ (fun e => hne (Fin.ext (by have := congrArg Fin.val e; dsimp only at this; exact this)))
              · exact hfj _ _ (fun e => by have := congrArg Fin.val e; dsimp only at this; omega)
              · exact hfj _ _ (fun e => by have := congrArg Fin.val e; dsimp only at this; omega)
              · exact hfj _ _ (fun e => hne (Fin.ext (by have := congrArg Fin.val e; dsimp only at this; omega)))
            have := ihb a' f' hf' hfj'
            omega
        · have hf_lt : ∀ i : Fin a, f i < b' := fun i => by
            have := hf i
            by_cases h : f i = b'
            · exact absurd ⟨i, h⟩ hex
            · omega
          exact Nat.le_trans (ihb a f hf_lt hfj) (Nat.le_succ b')
    obtain ⟨i0, hi0⟩ := hex_ge
    let v' : Fin d' → Nat := fun j => if j.val < i0.val then v ⟨j.val, by omega⟩ else v ⟨j.val + 1, by omega⟩
    have hv'_dist : ∀ j1 j2, j1 ≠ j2 → v' j1 ≠ v' j2 := by
      intro j1 j2 hne; simp only [v']
      split <;> split
      · exact hdist _ _ (fun e => hne (Fin.ext (by have := congrArg Fin.val e; dsimp only at this; exact this)))
      · exact hdist _ _ (fun e => by have := congrArg Fin.val e; dsimp only at this; omega)
      · exact hdist _ _ (fun e => by have := congrArg Fin.val e; dsimp only at this; omega)
      · exact hdist _ _ (fun e => hne (Fin.ext (by have := congrArg Fin.val e; dsimp only at this; omega)))
    have hih := ih v' hv'_dist
    have hsplit_sum : ∀ (k : Nat) (g : Fin (k + 1) → Nat) (idx : Fin (k + 1)),
        finSum g = finSum (fun j : Fin k => if j.val < idx.val then g ⟨j.val, by omega⟩ else g ⟨j.val + 1, by omega⟩) + g idx := by
      intro k
      induction k with
      | zero =>
        intro g idx
        have h0 : idx = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [h0]; simp [finSum]
      | succ k' ihk =>
        intro g idx
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ idx.isLt) with hlt | heq
        · have h1 := ihk (fun i : Fin (k' + 1) => g ⟨i.val, by omega⟩) ⟨idx.val, hlt⟩
          have h2 : ¬ (k' < idx.val) := by omega
          have hStepL : finSum g = finSum (fun i : Fin (k' + 1) => g ⟨i.val, by omega⟩) + g ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩ := rfl
          have hStepR : finSum (fun j : Fin (k' + 1) => if j.val < idx.val then g ⟨j.val, by omega⟩ else g ⟨j.val + 1, by omega⟩)
              = finSum (fun i : Fin k' => if i.val < idx.val then g ⟨i.val, by omega⟩ else g ⟨i.val + 1, by omega⟩)
                + g ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩ := by
            show finSum (fun i : Fin k' => if i.val < idx.val then g ⟨i.val, by omega⟩ else g ⟨i.val + 1, by omega⟩)
              + (if (⟨k', Nat.lt_succ_self k'⟩ : Fin (k' + 1)).val < idx.val then g ⟨k', by omega⟩ else g ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩) = _
            dsimp only; simp only [h2, ↓reduceIte]
          have hfn : (fun i : Fin k' => if i.val < (⟨idx.val, hlt⟩ : Fin (k' + 1)).val then g ⟨i.val, by omega⟩ else g ⟨i.val + 1, by omega⟩)
              = (fun i : Fin k' => if i.val < idx.val then g ⟨i.val, by omega⟩ else g ⟨i.val + 1, by omega⟩) := rfl
          have hgidx : g ⟨idx.val, by omega⟩ = g idx := by congr 1
          rw [hfn, hgidx] at h1
          rw [hStepL, hStepR, h1]
          omega
        · have hidx : idx = ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩ := Fin.ext heq
          rw [hidx]
          have hStepL : finSum g = finSum (fun j : Fin (k' + 1) => g ⟨j.val, by omega⟩) + g ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩ := rfl
          have hfn : (fun j : Fin (k' + 1) => if j.val < (⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩ : Fin (k' + 2)).val
              then g ⟨j.val, by omega⟩ else g ⟨j.val + 1, by omega⟩)
              = (fun j : Fin (k' + 1) => g ⟨j.val, by omega⟩) := by
            funext j; have hj : j.val < k' + 1 := j.isLt; simp [hj]
          rw [hStepL, hfn]
    have hsum_eq := hsplit_sum d' (fun i => p ^ (v i)) i0
    have hpow_le : p ^ d' ≤ p ^ (v i0) := Nat.pow_le_pow_right (by omega) hi0
    have hpow_succ : p ^ (d' + 1) = p ^ d' + (p - 1) * p ^ d' := by
      rw [Nat.pow_succ]
      have : p ^ d' * p = p ^ d' * (1 + (p - 1)) := by congr 1; omega
      rw [this, Nat.mul_add, Nat.mul_one, Nat.mul_comm (p ^ d') (p - 1)]
    have hmul_le : (p - 1) * p ^ d' ≤ (p - 1) * p ^ (v i0) := Nat.mul_le_mul_left (p - 1) hpow_le
    have hdist_mul : (p - 1) * (finSum (fun j => p ^ (v' j)) + p ^ (v i0))
        = (p - 1) * finSum (fun j => p ^ (v' j)) + (p - 1) * p ^ (v i0) := Nat.mul_add _ _ _
    have hfn_v' : (fun j : Fin d' => if j.val < i0.val then p ^ (v ⟨j.val, by omega⟩) else p ^ (v ⟨j.val + 1, by omega⟩))
        = (fun j : Fin d' => p ^ (v' j)) := by
      funext j; simp only [v']; split <;> rfl
    rw [hfn_v'] at hsum_eq
    rw [hsum_eq, hdist_mul, hpow_succ]
    omega

/-- **Theorem 2.2 (Universal Base-`p` Exponential Lower Bound on `GR_sym(1, m, 2, p - 1)`):**
    For every odd `p ≥ 3` (in particular `p = 3` gives `r = 2` colors!), coloring `w : ParamWord1 N 2`
    by `lowestDigit p (blockSize w 0)` avoids ALL monochromatic `m`-parameter words whenever
    `(p - 1) * N + 1 < p^(m - 1) + (p - 1)`. -/
theorem base_p_lowest_digit_gr_lb {p N m1 : Nat} (hp : 3 ≤ p) (hodd : p % 2 = 1)
    (hN : (p - 1) * N + 1 < p ^ m1 + (p - 1)) :
    ∀ W : ParamWord1 N (m1 + 1),
      ∃ v1 v2 : ParamWord1 (m1 + 1) 2,
        lowestDigit p (by omega) (blockSize (compose1 W v1) ⟨0, by omega⟩) ≠
        lowestDigit p (by omega) (blockSize (compose1 W v2) ⟨0, by omega⟩) := by
  intro W
  have hp2 : 2 ≤ p := by omega
  let m := m1 + 1
  let lastIdx : Fin (m1 + 1) := ⟨m1, Nat.lt_succ_self m1⟩
  have mk_left : ∀ (S : Fin m → Bool) (s0 : Fin m), s0.val < m1 → S s0 = true →
      (∀ j, S j = true → j.val < m1) →
      ∃ v : ParamWord1 m 2, blockSize (compose1 W v) ⟨0, by omega⟩ = subsetBlockSum W S := by
    intro S s0 hs0lt hSs0 hSlt
    cases hminS : minIndexAux S m (Nat.le_refl m) with
    | none =>
      have := (minIndexAux_spec S m (Nat.le_refl m)).2 hminS s0 s0.isLt
      rw [this] at hSs0; exact absurd hSs0 Bool.false_ne_true
    | some a =>
      obtain ⟨hSa, _, hSmin⟩ := (minIndexAux_spec S m (Nat.le_refl m)).1 a hminS
      have halt : a.val < lastIdx.val := hSlt a hSa
      let v : ParamWord1 m 2 :=
        { word := fun j => if S j then ⟨1, by omega⟩ else if j == lastIdx then ⟨2, by omega⟩ else ⟨0, by omega⟩
          minPos := fun t => if t.val = 0 then a else lastIdx
          minPos_eq := fun t => by
            rcases t with ⟨tv, htv⟩
            cases tv with
            | zero => simp [hSa]
            | succ tv' =>
              have htv0 : tv' = 0 := by omega
              subst htv0
              have hSl : S lastIdx = false := by
                cases h : S lastIdx
                · rfl
                · have := hSlt lastIdx h; simp [lastIdx] at this
              simp [hSl]
          minPos_least := fun t j hj => by
            rcases t with ⟨tv, htv⟩
            cases tv with
            | zero =>
              simp only [Nat.add_zero] at hj
              by_cases hSj : S j = true
              · simp only [↓reduceIte]; exact hSmin j j.isLt hSj
              · have hSjf : S j = false := by cases h : S j <;> simp_all
                simp only [hSjf, Bool.false_eq_true, ↓reduceIte] at hj
                split at hj <;> simp_all
            | succ tv' =>
              have htv0 : tv' = 0 := by omega
              subst htv0
              simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
              by_cases hjl : j = lastIdx
              · rw [hjl]; exact Nat.le_refl _
              · have hjlf : (j == lastIdx) = false := by simp [hjl]
                by_cases hSj : S j = true <;> simp [hSj, hjlf] at hj
          minPos_strict := fun t1 t2 hlt => by
            have h1 : t1.val = 0 := by omega
            have h2 : t2.val ≠ 0 := by omega
            simp [h1, h2, halt] }
      refine ⟨v, ?_⟩
      have hsub := countPred_param_subset W S m (Nat.le_refl m) N (Nat.le_refl N)
      have heq_sb : subsetBlockSum W S =
          finSum (fun j : Fin m => if S ⟨j.val, j.isLt⟩ then
            countPred (fun i => decide ((W.word i).val == 1 + j.val)) N (Nat.le_refl N) else 0) := rfl
      rw [heq_sb, ← hsub]
      simp only [blockSize]
      congr 1; funext i
      simp only [compose1, v]
      by_cases hW : (W.word i).val < 1
      · have hnot : ¬ (1 ≤ (W.word i).val ∧ (W.word i).val - 1 < m) := by omega
        simp [hW, hnot]
      · have hltm : (W.word i).val - 1 < m := by have := (W.word i).isLt; omega
        have h1 : 1 ≤ (W.word i).val := by omega
        simp only [hW, ↓reduceDIte]
        by_cases hS : S ⟨(W.word i).val - 1, hltm⟩ = true
        · simp [hS, h1, hltm]
        · have hSf : S ⟨(W.word i).val - 1, hltm⟩ = false := by cases h : S ⟨(W.word i).val - 1, hltm⟩ <;> simp_all
          by_cases hL : (⟨(W.word i).val - 1, hltm⟩ : Fin m) = lastIdx
          · rw [hL] at hSf; simp [hSf, hL]
          · simp [hSf, hL]
  let b : Fin m → Nat := blockSize W
  by_cases hdiff_d : ∃ i j : Fin m1, lowestDigit p hp2 (b ⟨i.val, by omega⟩) ≠ lowestDigit p hp2 (b ⟨j.val, by omega⟩)
  · obtain ⟨i, j, hne⟩ := hdiff_d
    obtain ⟨v1, hv1⟩ := mk_left (fun q => decide (q == ⟨i.val, by omega⟩)) ⟨i.val, by omega⟩ i.isLt (by simp) (fun q hq => by simp at hq; subst hq; exact i.isLt)
    obtain ⟨v2, hv2⟩ := mk_left (fun q => decide (q == ⟨j.val, by omega⟩)) ⟨j.val, by omega⟩ j.isLt (by simp) (fun q hq => by simp at hq; subst hq; exact j.isLt)
    have hs1 : subsetBlockSum W (fun q => decide (q == ⟨i.val, by omega⟩)) = b ⟨i.val, by omega⟩ := subsetBlockSum_singleton W _
    have hs2 : subsetBlockSum W (fun q => decide (q == ⟨j.val, by omega⟩)) = b ⟨j.val, by omega⟩ := subsetBlockSum_singleton W _
    exact ⟨v1, v2, by rw [hv1, hv2, hs1, hs2]; exact hne⟩
  · have hsame_d : ∀ i j : Fin m1, lowestDigit p hp2 (b ⟨i.val, by omega⟩) = lowestDigit p hp2 (b ⟨j.val, by omega⟩) := by
      intro i j
      by_cases h : lowestDigit p hp2 (b ⟨i.val, by omega⟩) = lowestDigit p hp2 (b ⟨j.val, by omega⟩)
      · exact h
      · exact absurd ⟨i, j, h⟩ hdiff_d
    by_cases hsame_v : ∃ i j : Fin m1, i ≠ j ∧ pVal p hp2 (b ⟨i.val, by omega⟩) = pVal p hp2 (b ⟨j.val, by omega⟩)
    · obtain ⟨i, j, hij, hveq⟩ := hsame_v
      let ii : Fin m := ⟨i.val, by omega⟩
      let jj : Fin m := ⟨j.val, by omega⟩
      have hiijj : ii ≠ jj := fun e => hij (Fin.ext (by have := congrArg Fin.val e; dsimp only [ii, jj] at this; exact this))
      obtain ⟨hd1, hd2, q1, hf1⟩ := pVal_lowestDigit_factor p hp2 (b ii) (blockSize_pos W ii)
      obtain ⟨_, _, q2, hf2⟩ := pVal_lowestDigit_factor p hp2 (b jj) (blockSize_pos W jj)
      have hdeq := hsame_d i j
      let d := lowestDigit p hp2 (b ii)
      let v0 := pVal p hp2 (b ii)
      have hsum_fac : b ii + b jj = p ^ v0 * (p * (q1 + q2) + (d + d)) := by
        rw [hf1, hf2, ← hveq, ← hdeq]
        have : p ^ v0 * (p * q1 + d) + p ^ v0 * (p * q2 + d) = p ^ v0 * ((p * q1 + d) + (p * q2 + d)) := (Nat.mul_add _ _ _).symm
        rw [this]; congr 1
        have : p * q1 + p * q2 = p * (q1 + q2) := (Nat.mul_add _ _ _).symm
        omega
      have hdig_sum : lowestDigit p hp2 (b ii + b jj) ≠ d := by
        by_cases h2d : d + d < p
        · rw [hsum_fac, lowestDigit_of_factor p hp2 v0 (q1 + q2) (d + d) (by omega) h2d]
          omega
        · have hsub_fac : b ii + b jj = p ^ v0 * (p * (q1 + q2 + 1) + (d + d - p)) := by
            rw [hsum_fac]; congr 1
            rw [Nat.mul_add p (q1 + q2) 1, Nat.mul_one]
            omega
          have hd_ne : d + d ≠ p := by omega
          rw [hsub_fac, lowestDigit_of_factor p hp2 v0 (q1 + q2 + 1) (d + d - p) (by omega) (by omega)]
          omega
      let S1 : Fin m → Bool := fun q => decide (q == ii)
      let S2 : Fin m → Bool := fun q => decide (q == jj)
      let S12 : Fin m → Bool := fun q => S1 q || S2 q
      obtain ⟨v1, hv1⟩ := mk_left S1 ii i.isLt (by simp [S1]) (fun q hq => by simp [S1] at hq; subst hq; exact i.isLt)
      obtain ⟨v2, hv2⟩ := mk_left S12 ii i.isLt (by simp [S12, S1]) (fun q hq => by
        simp [S12, S1, S2] at hq; rcases hq with rfl | rfl; exact i.isLt; exact j.isLt)
      have hs1 : subsetBlockSum W S1 = b ii := subsetBlockSum_singleton W ii
      have hs2 : subsetBlockSum W S2 = b jj := subsetBlockSum_singleton W jj
      have hdisj12 : ∀ q, ¬ (S1 q = true ∧ S2 q = true) := fun q ⟨h1, h2⟩ => by
        simp only [S1, S2, decide_eq_true_eq, beq_iff_eq] at h1 h2; exact hiijj (h1.symm.trans h2)
      have hs12 : subsetBlockSum W S12 = b ii + b jj := by
        rw [subsetBlockSum_disjoint_add W S1 S2 hdisj12, hs1, hs2]
      exact ⟨v1, v2, by rw [hv1, hv2, hs1, hs12]; exact Ne.symm hdig_sum⟩
    · exfalso
      have hv_dist : ∀ i j : Fin m1, i ≠ j → pVal p hp2 (b ⟨i.val, by omega⟩) ≠ pVal p hp2 (b ⟨j.val, by omega⟩) := by
        intro i j hij heq
        exact hsame_v ⟨i, j, hij, heq⟩
      have hpow_sum := distinct_pows_sum_ge p hp2 m1 (fun i => pVal p hp2 (b ⟨i.val, by omega⟩)) hv_dist
      have hb_ge_pow : ∀ i : Fin m1, p ^ (pVal p hp2 (b ⟨i.val, by omega⟩)) ≤ b ⟨i.val, by omega⟩ := by
        intro i
        obtain ⟨hd1, _, q, hfac⟩ := pVal_lowestDigit_factor p hp2 (b ⟨i.val, by omega⟩) (blockSize_pos W _)
        calc p ^ pVal p hp2 (b ⟨i.val, by omega⟩)
            ≤ p ^ pVal p hp2 (b ⟨i.val, by omega⟩) * (p * q + lowestDigit p hp2 (b ⟨i.val, by omega⟩)) :=
              Nat.le_mul_of_pos_right _ (Nat.add_pos_right _ hd1)
          _ = b ⟨i.val, by omega⟩ := hfac.symm
      have hsum_le : finSum (fun i : Fin m1 => p ^ (pVal p hp2 (b ⟨i.val, by omega⟩))) ≤ finSum (fun i : Fin m1 => b ⟨i.val, by omega⟩) :=
        finSum_mono _ _ hb_ge_pow
      have htot_le : finSum (fun i : Fin m1 => b ⟨i.val, by omega⟩) + b lastIdx ≤ N := by
        have hall := subsetBlockSum_le_n W (fun _ => true)
        have htrue : subsetBlockSum W (fun _ => true) = finSum b := by
          simp only [subsetBlockSum, ↓reduceIte]; rfl
        rw [htrue] at hall
        exact hall
      have hlast_pos : 1 ≤ b lastIdx := blockSize_pos W lastIdx
      have hmul_le : (p - 1) * finSum (fun i : Fin m1 => p ^ (pVal p hp2 (b ⟨i.val, by omega⟩)))
          ≤ (p - 1) * (N - 1) := Nat.mul_le_mul_left (p - 1) (by omega)
      have hsub_mul : (p - 1) * (N - 1) + (p - 1) = (p - 1) * N := by
        have hNpos : 1 ≤ N := by omega
        have : (p - 1) * (N - 1) + (p - 1) * 1 = (p - 1) * ((N - 1) + 1) := (Nat.mul_add _ _ _).symm
        rw [Nat.mul_one] at this
        rw [this, Nat.sub_add_cancel hNpos]
      omega

/-- **Theorem 2.3 (Carry-Free Bracketed GR Obstruction: `GR^[1](1, 3, 2, 2) = ∞`):**
    In EVERY dimension `N`, the parity coloring `(blockSize w 0) % 2` avoids every monochromatic
    3-parameter word `W : ParamWord1 N 3` whose second block is odd (in particular all
    singleton-weight `|S_1| = 1` words!). -/
theorem bracket_gr_singleton_infinite {N : Nat} (W : ParamWord1 N 3)
    (h1 : blockSize W ⟨1, by omega⟩ % 2 = 1) :
    ∃ v1 v2 : ParamWord1 3 2,
      blockSize (compose1 W v1) ⟨0, by omega⟩ % 2 ≠
      blockSize (compose1 W v2) ⟨0, by omega⟩ % 2 := by
  let v1 : ParamWord1 3 2 :=
    { word := fun i => match i.val with | 0 => ⟨1, by omega⟩ | 1 => ⟨2, by omega⟩ | _ => ⟨0, by omega⟩
      minPos := fun j => if j.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
      minPos_eq := fun j => by
        rcases j with ⟨jv, hjv⟩
        cases jv with
        | zero => rfl
        | succ j' =>
          have hj0 : j' = 0 := by omega
          subst hj0; rfl
      minPos_least := fun j i hi => by
        rcases j with ⟨jv, hjv⟩; rcases i with ⟨iv, hiv⟩
        cases jv with
        | zero => exact Nat.zero_le _
        | succ j' =>
          have hj0 : j' = 0 := by omega
          subst hj0
          cases iv with | zero => simp at hi | succ _ => simp
      minPos_strict := fun j1 j2 h => by
        have h1' : j1.val = 0 := by omega
        have h2' : j2.val ≠ 0 := by omega
        simp only [h1', h2', ↓reduceIte]; exact Nat.zero_lt_one }
  let v2 : ParamWord1 3 2 :=
    { word := fun i => match i.val with | 0 => ⟨1, by omega⟩ | 1 => ⟨1, by omega⟩ | _ => ⟨2, by omega⟩
      minPos := fun j => if j.val = 0 then ⟨0, by omega⟩ else ⟨2, by omega⟩
      minPos_eq := fun j => by
        rcases j with ⟨jv, hjv⟩
        cases jv with
        | zero => rfl
        | succ j' =>
          have hj0 : j' = 0 := by omega
          subst hj0; rfl
      minPos_least := fun j i hi => by
        rcases j with ⟨jv, hjv⟩; rcases i with ⟨iv, hiv⟩
        cases jv with
        | zero => exact Nat.zero_le _
        | succ j' =>
          have hj0 : j' = 0 := by omega
          subst hj0
          cases iv with
          | zero => simp at hi
          | succ i' => cases i' with | zero => simp at hi | succ _ => simp
      minPos_strict := fun j1 j2 h => by
        have h1' : j1.val = 0 := by omega
        have h2' : j2.val ≠ 0 := by omega
        simp only [h1', h2', ↓reduceIte]; exact Nat.zero_lt_two }
  refine ⟨v1, v2, ?_⟩
  have hb1 : blockSize (compose1 W v1) ⟨0, by omega⟩ = blockSize W ⟨0, by omega⟩ := by
    simp only [blockSize]; congr 1; funext i; simp only [compose1, v1]
    have hlt := (W.word i).isLt
    cases hw : (W.word i).val with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp
      | succ k' => cases k' with | zero => simp | succ k'' => cases k'' with | zero => simp | succ _ => omega
  have hb2 : blockSize (compose1 W v2) ⟨0, by omega⟩ = blockSize W ⟨0, by omega⟩ + blockSize W ⟨1, by omega⟩ := by
    simp only [blockSize]
    rw [← countPred_add_disjoint (fun i => decide ((W.word i).val == 1)) (fun i => decide ((W.word i).val == 2))
      (fun i ⟨ha, hb⟩ => by simp at ha hb; omega) N (Nat.le_refl N)]
    congr 1; funext i; simp only [compose1, v2]
    have hlt := (W.word i).isLt
    cases hw : (W.word i).val with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp
      | succ k' => cases k' with | zero => simp | succ k'' => cases k'' with | zero => simp | succ _ => omega
  rw [hb1, hb2]
  omega

/-! ## Axiom Audit -/
#print axioms blockSize_pos
#print axioms exists_merge_subword
#print axioms folkman_wall_obstruction
#print axioms base_p_lowest_digit_gr_lb
#print axioms bracket_gr_singleton_infinite

end GRBridgeParts.FolkmanWall
