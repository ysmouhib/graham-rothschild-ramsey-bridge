/-
  GRRamseyBridge.Basic
  Pure-kernel Lean 4.35.0 formalization of Graham-Rothschild parameter words,
  the t = 0 <-> t = 1 alphabet-shift bijection (DR(k+1,m+1,r) = GR(1,m,k,r)+1),
  the minima shadow map, exact K = 1 collapse to hypergraph Ramsey R_r^(k)(m),
  and the linear-K restricted-domain sandwich:
    R_r^(k)(m) <= GR_dom^[K](1,m,k,r) <= K * R_r^(k)(m).
-/

namespace GRRamseyBridge

/-- Parameter words `[t] (N choose k)`:
    values `< t` are fixed alphabet letters, values `t + j` (`j < k`) are
    wildcards `λ_0, ..., λ_{k-1}`, each occurring at least once with strictly
    increasing first positions. -/
structure ParamWord (t N k : Nat) where
  word : Fin N → Nat
  bound : ∀ i : Fin N, word i < t + k
  surj : ∀ j : Nat, j < k → ∃ i : Fin N, word i = t + j
  ordered : ∀ (j₁ j₂ : Nat) (i₂ : Fin N),
    j₁ < j₂ → j₂ < k → word i₂ = t + j₂ →
    ∃ i₁ : Fin N, i₁.val < i₂.val ∧ word i₁ = t + j₁

@[ext]
theorem ParamWord.ext {t N k : Nat} {a b : ParamWord t N k}
    (h : a.word = b.word) : a = b := by
  cases a; cases b; cases h; rfl

/-- Composition `τ · u` of `τ ∈ [t](N choose m)` and `u ∈ [t](m choose k)`. -/
def ParamWord.comp {t N m k : Nat} (τ : ParamWord t N m) (u : ParamWord t m k) :
    ParamWord t N k where
  word i :=
    if _ : τ.word i < t then τ.word i
    else u.word ⟨τ.word i - t, by have hb := τ.bound i; omega⟩
  bound i := by
    by_cases h : τ.word i < t
    · simp only [h, ↓reduceDIte]; omega
    · simp only [h, ↓reduceDIte]; exact u.bound _
  surj j hj := by
    obtain ⟨p, hp⟩ := u.surj j hj
    obtain ⟨i, hi⟩ := τ.surj p.val p.isLt
    refine ⟨i, ?_⟩
    have hge : ¬ (τ.word i < t) := by omega
    simp only [hge, ↓reduceDIte]
    have hsub : (⟨τ.word i - t, by have hb := τ.bound i; omega⟩ : Fin m) = p :=
      Fin.ext (by dsimp; omega)
    rw [hsub, hp]
  ordered j₁ j₂ i₂ hj₁₂ hj₂ hi₂ := by
    by_cases h2 : τ.word i₂ < t
    · simp only [h2, ↓reduceDIte] at hi₂; omega
    · simp only [h2, ↓reduceDIte] at hi₂
      let p₂ : Fin m := ⟨τ.word i₂ - t, by have hb := τ.bound i₂; omega⟩
      have hp₂ : u.word p₂ = t + j₂ := hi₂
      obtain ⟨p₁, hp₁lt, hp₁⟩ := u.ordered j₁ j₂ p₂ hj₁₂ hj₂ hp₂
      have hp₂_eq : τ.word i₂ = t + p₂.val := by dsimp [p₂]; omega
      obtain ⟨i₁, hi₁lt, hi₁⟩ := τ.ordered p₁.val p₂.val i₂ hp₁lt p₂.isLt hp₂_eq
      refine ⟨i₁, hi₁lt, ?_⟩
      have h1 : ¬ (τ.word i₁ < t) := by omega
      simp only [h1, ↓reduceDIte]
      have hsub : (⟨τ.word i₁ - t, by have hb := τ.bound i₁; omega⟩ : Fin m) = p₁ :=
        Fin.ext (by dsimp; omega)
      rw [hsub, hp₁]

theorem ParamWord.comp_word {t N m k : Nat} (τ : ParamWord t N m) (u : ParamWord t m k)
    (i : Fin N) :
    (τ.comp u).word i =
      if _ : τ.word i < t then τ.word i
      else u.word ⟨τ.word i - t, by have hb := τ.bound i; omega⟩ := rfl

/-! ### Alphabet-shift bijection `[0](N+1 choose k+1) <-> [1](N choose k)` -/

/-- In `τ ∈ [0](N+1 choose k+1)`, position `0` must be parameter `0`. -/
theorem ParamWord.zero_at_zero {N k : Nat} (τ : ParamWord 0 (N + 1) (k + 1)) :
    τ.word ⟨0, Nat.zero_lt_succ N⟩ = 0 := by
  have hb := τ.bound ⟨0, Nat.zero_lt_succ N⟩
  by_cases h0 : τ.word ⟨0, Nat.zero_lt_succ N⟩ = 0
  · exact h0
  · have hpos : 0 < τ.word ⟨0, Nat.zero_lt_succ N⟩ := Nat.pos_of_ne_zero h0
    have hk : τ.word ⟨0, Nat.zero_lt_succ N⟩ < k + 1 := by simpa using hb
    have hself : τ.word ⟨0, Nat.zero_lt_succ N⟩ = 0 + τ.word ⟨0, Nat.zero_lt_succ N⟩ := by omega
    obtain ⟨i₁, hi₁, _⟩ :=
      τ.ordered 0 (τ.word ⟨0, Nat.zero_lt_succ N⟩) ⟨0, Nat.zero_lt_succ N⟩ hpos hk hself
    exact absurd hi₁ (Nat.not_lt_zero _)

/-- Shift map `[0](N+1 choose k+1) → [1](N choose k)` dropping index `0`. -/
def shift0to1 {N k : Nat} (τ : ParamWord 0 (N + 1) (k + 1)) : ParamWord 1 N k where
  word i := τ.word ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  bound i := by
    have hb := τ.bound ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    omega
  surj j hj := by
    obtain ⟨i, hi⟩ := τ.surj (1 + j) (by omega)
    have hne0 : i.val ≠ 0 := by
      intro h0
      have hz := τ.zero_at_zero
      have hi0 : i = ⟨0, Nat.zero_lt_succ N⟩ := Fin.ext h0
      rw [hi0] at hi
      omega
    refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
    have hidx : (⟨(i.val - 1) + 1, Nat.succ_lt_succ (by omega)⟩ : Fin (N + 1)) = i :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hi]
    omega
  ordered j₁ j₂ i₂ hj₁₂ hj₂ hi₂ := by
    have hi₂' : τ.word ⟨i₂.val + 1, Nat.succ_lt_succ i₂.isLt⟩ = 0 + (1 + j₂) := by omega
    obtain ⟨i₁, hi₁lt, hi₁⟩ :=
      τ.ordered (1 + j₁) (1 + j₂) ⟨i₂.val + 1, Nat.succ_lt_succ i₂.isLt⟩
        (by omega) (by omega) hi₂'
    have hne0 : i₁.val ≠ 0 := by
      intro h0
      have hz := τ.zero_at_zero
      have hi0 : i₁ = ⟨0, Nat.zero_lt_succ N⟩ := Fin.ext h0
      rw [hi0] at hi₁
      omega
    refine ⟨⟨i₁.val - 1, by omega⟩, ?_, ?_⟩
    · dsimp at hi₁lt ⊢; omega
    · have hidx : (⟨(i₁.val - 1) + 1, Nat.succ_lt_succ (by omega)⟩ : Fin (N + 1)) = i₁ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hi₁]; omega

/-- Inverse shift map `[1](N choose k) → [0](N+1 choose k+1)` prepending `0`. -/
def shift1to0 {N k : Nat} (w : ParamWord 1 N k) : ParamWord 0 (N + 1) (k + 1) where
  word i := if _ : i.val = 0 then 0 else w.word ⟨i.val - 1, by omega⟩
  bound i := by
    by_cases h : i.val = 0
    · simp only [h, ↓reduceDIte]; omega
    · simp only [h, ↓reduceDIte]; have hb := w.bound ⟨i.val - 1, by omega⟩; omega
  surj j hj := by
    by_cases hj0 : j = 0
    · subst hj0; exact ⟨⟨0, Nat.zero_lt_succ N⟩, by simp⟩
    · obtain ⟨i, hi⟩ := w.surj (j - 1) (by omega)
      refine ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, ?_⟩
      simp only [Nat.succ_ne_zero, ↓reduceDIte]
      have hidx : (⟨i.val + 1 - 1, by omega⟩ : Fin N) = i := Fin.ext rfl
      rw [hidx, hi]; omega
  ordered j₁ j₂ i₂ hj₁₂ hj₂ hi₂ := by
    by_cases h2 : i₂.val = 0
    · simp only [h2, ↓reduceDIte] at hi₂; omega
    · by_cases hj₁ : j₁ = 0
      · subst hj₁
        exact ⟨⟨0, Nat.zero_lt_succ N⟩, Nat.pos_of_ne_zero h2, by simp⟩
      · simp only [h2, ↓reduceDIte] at hi₂
        have hi₂' : w.word ⟨i₂.val - 1, by omega⟩ = 1 + (j₂ - 1) := by omega
        obtain ⟨i₁, hi₁lt, hi₁⟩ :=
          w.ordered (j₁ - 1) (j₂ - 1) ⟨i₂.val - 1, by omega⟩
            (by omega) (by omega) hi₂'
        refine ⟨⟨i₁.val + 1, Nat.succ_lt_succ i₁.isLt⟩, ?_, ?_⟩
        · dsimp at hi₁lt ⊢; omega
        · simp only [Nat.succ_ne_zero, ↓reduceDIte]
          have hidx : (⟨i₁.val + 1 - 1, by omega⟩ : Fin N) = i₁ := Fin.ext rfl
          rw [hidx, hi₁]; omega

theorem shift0to1_shift1to0 {N k : Nat} (w : ParamWord 1 N k) :
    shift0to1 (shift1to0 w) = w := by
  ext i
  simp [shift0to1, shift1to0]

theorem shift1to0_shift0to1 {N k : Nat} (τ : ParamWord 0 (N + 1) (k + 1)) :
    shift1to0 (shift0to1 τ) = τ := by
  ext i
  by_cases h : i.val = 0
  · have hi : i = ⟨0, Nat.zero_lt_succ N⟩ := Fin.ext h
    subst hi
    simp only [shift1to0, ↓reduceDIte]
    exact (τ.zero_at_zero).symm
  · simp only [shift1to0, shift0to1, h, ↓reduceDIte]
    have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin (N + 1)) = i :=
      Fin.ext (by dsimp; omega)
    rw [hidx]

theorem shift0to1_comp {N m k : Nat}
    (τ : ParamWord 0 (N + 1) (m + 1)) (u : ParamWord 0 (m + 1) (k + 1)) :
    shift0to1 (τ.comp u) = (shift0to1 τ).comp (shift0to1 u) := by
  ext i
  simp only [shift0to1, ParamWord.comp, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
  by_cases h : τ.word ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ = 0
  · have hlt : τ.word ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ < 1 := by omega
    simp only [hlt, ↓reduceDIte]
    have hz : (⟨τ.word ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩,
        by have hb := τ.bound ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩; omega⟩ : Fin (m + 1)) =
        ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext (by dsimp; omega)
    rw [hz, u.zero_at_zero, h]
  · have hnlt : ¬ (τ.word ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ < 1) := by omega
    simp only [hnlt, ↓reduceDIte]
    have hidx :
        (⟨τ.word ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ - 1 + 1,
          by have hb := τ.bound ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩; omega⟩ : Fin (m + 1)) =
        ⟨τ.word ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩,
          by have hb := τ.bound ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩; omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx]

/-- Graham-Rothschild Ramsey property `GR(t, m, k, r)` at dimension `N`. -/
def GRArrow (t N m k r : Nat) : Prop :=
  ∀ c : ParamWord t N k → Fin r,
    ∃ (τ : ParamWord t N m) (col : Fin r),
      ∀ u : ParamWord t m k, c (τ.comp u) = col

/-- Dual Ramsey property `DR(k, m, r) = GR(0, m, k, r)`. -/
def DRArrow (N k m r : Nat) : Prop := GRArrow 0 N m k r

/-- Exact alphabet-shift equivalence: `DR(k+1, m+1, r)` at `N+1` iff `GR(1, m, k, r)` at `N`. -/
theorem dr_iff_gr1 (N m k r : Nat) :
    DRArrow (N + 1) (k + 1) (m + 1) r ↔ GRArrow 1 N m k r := by
  constructor
  · intro h c
    let c0 : ParamWord 0 (N + 1) (k + 1) → Fin r := fun w => c (shift0to1 w)
    obtain ⟨τ, col, hτ⟩ := h c0
    refine ⟨shift0to1 τ, col, fun u => ?_⟩
    have := hτ (shift1to0 u)
    dsimp [c0] at this
    rw [shift0to1_comp, shift0to1_shift1to0] at this
    exact this
  · intro h c
    let c1 : ParamWord 1 N k → Fin r := fun w => c (shift1to0 w)
    obtain ⟨τ, col, hτ⟩ := h c1
    refine ⟨shift1to0 τ, col, fun u => ?_⟩
    have := hτ (shift0to1 u)
    dsimp [c1] at this
    have hc : shift1to0 ((shift0to1 (shift1to0 τ)).comp (shift0to1 u)) =
        (shift1to0 τ).comp u := by
      rw [← shift0to1_comp (shift1to0 τ) u, shift1to0_shift0to1]
    rw [shift0to1_shift1to0] at hc
    rw [hc] at this
    exact this

/-! ### Strictly increasing `k`-tuples, Minima Shadow, `K = 1` Collapse & Linear-`K` Sandwich -/

/-- Strictly increasing `k`-tuples in `Fin N` (`k`-element subsets). -/
structure IncTuple (N k : Nat) where
  val : Fin k → Fin N
  mono : ∀ a b : Fin k, a < b → val a < val b

@[ext]
theorem IncTuple.ext {N k : Nat} {a b : IncTuple N k} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

theorem IncTuple.inj {N k : Nat} (s : IncTuple N k) {a b : Fin k}
    (h : s.val a = s.val b) : a = b := by
  by_cases hab : a = b
  · exact hab
  · have hval : a.val ≠ b.val := Fin.val_ne_of_ne hab
    by_cases hlt : a.val < b.val
    · have := s.mono a b (Fin.mk_lt_mk.mpr hlt)
      rw [h] at this; exact absurd this (Fin.lt_irrefl _)
    · have hgt : b.val < a.val := by omega
      have := s.mono b a (Fin.mk_lt_mk.mpr hgt)
      rw [h] at this; exact absurd this (Fin.lt_irrefl _)

/-- Composition of strictly increasing tuples. -/
def IncTuple.comp {N m k : Nat} (s : IncTuple N m) (u : IncTuple m k) : IncTuple N k where
  val j := s.val (u.val j)
  mono a b hab := s.mono _ _ (u.mono a b hab)

/-- Hypergraph Ramsey property `N -> (m)_r^(k)`. -/
def RamseyArrow (N m k r : Nat) : Prop :=
  ∀ c : IncTuple N k → Fin r,
    ∃ (s : IncTuple N m) (col : Fin r),
      ∀ u : IncTuple m k, c (s.comp u) = col

/-- Constructive first-occurrence search in `0 .. bound - 1` inside `Fin N`. -/
def firstOccAux {N : Nat} (f : Fin N → Nat) (target : Nat) : (b : Nat) → b ≤ N → Nat
  | 0, _ => N
  | b + 1, hb =>
    let prev := firstOccAux f target b (Nat.le_of_succ_le hb)
    if prev < N then prev
    else if f ⟨b, hb⟩ = target then b
    else N

theorem firstOccAux_le {N : Nat} (f : Fin N → Nat) (target : Nat) :
    ∀ (b : Nat) (hb : b ≤ N), firstOccAux f target b hb ≤ N
  | 0, _ => Nat.le_refl N
  | b + 1, hb => by
    simp only [firstOccAux]
    split
    · omega
    · split <;> omega

theorem firstOccAux_lt_of_exists {N : Nat} (f : Fin N → Nat) (target : Nat) :
    ∀ (b : Nat) (hb : b ≤ N),
      (∃ i : Fin N, i.val < b ∧ f i = target) →
      firstOccAux f target b hb < N
  | 0, _, ⟨_, hlt, _⟩ => absurd hlt (Nat.not_lt_zero _)
  | b + 1, hb, ⟨i, hlt, hi⟩ => by
    simp only [firstOccAux]
    by_cases hp : firstOccAux f target b (Nat.le_of_succ_le hb) < N
    · simp only [hp, ↓reduceIte]
    · simp only [hp, ↓reduceIte]
      have hne : ¬ (i.val < b) := by
        intro hltb
        exact hp (firstOccAux_lt_of_exists f target b (Nat.le_of_succ_le hb) ⟨i, hltb, hi⟩)
      have heq : i.val = b := by omega
      have hfi : (⟨b, hb⟩ : Fin N) = i := Fin.ext heq.symm
      rw [hfi, hi]
      simp only [↓reduceIte]
      exact hb

theorem firstOccAux_spec {N : Nat} (f : Fin N → Nat) (target : Nat) :
    ∀ (b : Nat) (hb : b ≤ N), firstOccAux f target b hb < N →
      ∃ i : Fin N, i.val = firstOccAux f target b hb ∧ f i = target ∧
        ∀ i' : Fin N, i'.val < i.val → f i' ≠ target
  | 0, _, hlt => by simp [firstOccAux] at hlt
  | b + 1, hb, hlt => by
    simp only [firstOccAux] at hlt ⊢
    by_cases hp : firstOccAux f target b (Nat.le_of_succ_le hb) < N
    · simp only [hp, ↓reduceIte]
      exact firstOccAux_spec f target b (Nat.le_of_succ_le hb) hp
    · simp only [hp, ↓reduceIte] at hlt ⊢
      split at hlt
      next hfb =>
        simp only [hfb, ↓reduceIte]
        refine ⟨⟨b, hb⟩, rfl, hfb, ?_⟩
        intro i' hi' hfi'
        exact hp (firstOccAux_lt_of_exists f target b (Nat.le_of_succ_le hb) ⟨i', hi', hfi'⟩)
      next hfb =>
        exact absurd hlt (Nat.lt_irrefl N)

/-- Constructive first-occurrence index `minPos w j : Fin N` for wildcard `t + j`. -/
def minPos {t N k : Nat} (w : ParamWord t N k) (j : Fin k) : Fin N :=
  let pos := firstOccAux w.word (t + j.val) N (Nat.le_refl N)
  have hlt : pos < N := by
    obtain ⟨i, hi⟩ := w.surj j.val j.isLt
    exact firstOccAux_lt_of_exists w.word (t + j.val) N (Nat.le_refl N) ⟨i, i.isLt, hi⟩
  ⟨pos, hlt⟩

theorem minPos_eq {t N k : Nat} (w : ParamWord t N k) (j : Fin k) :
    w.word (minPos w j) = t + j.val := by
  have hlt : firstOccAux w.word (t + j.val) N (Nat.le_refl N) < N := (minPos w j).isLt
  obtain ⟨i, hi_eq, hi_val, _⟩ := firstOccAux_spec w.word (t + j.val) N (Nat.le_refl N) hlt
  have hfi : minPos w j = i := Fin.ext hi_eq.symm
  rw [hfi, hi_val]

theorem minPos_le_of_eq {t N k : Nat} (w : ParamWord t N k) (j : Fin k) (i : Fin N)
    (hi : w.word i = t + j.val) : (minPos w j).val ≤ i.val := by
  have hlt : firstOccAux w.word (t + j.val) N (Nat.le_refl N) < N := (minPos w j).isLt
  obtain ⟨i₀, hi₀_eq, _, hmin⟩ := firstOccAux_spec w.word (t + j.val) N (Nat.le_refl N) hlt
  have hmi : (minPos w j).val = i₀.val := by dsimp [minPos]; exact hi₀_eq.symm
  by_cases hle : i₀.val ≤ i.val
  · omega
  · have hlti : i.val < i₀.val := by omega
    exact absurd hi (hmin i hlti)

theorem minPos_mono {t N k : Nat} (w : ParamWord t N k) :
    ∀ a b : Fin k, a < b → minPos w a < minPos w b := by
  intro a b hab
  have hwb : w.word (minPos w b) = t + b.val := minPos_eq w b
  obtain ⟨i₁, hi₁lt, hi₁⟩ := w.ordered a.val b.val (minPos w b) hab b.isLt hwb
  have hle := minPos_le_of_eq w a i₁ hi₁
  change (minPos w a).val < (minPos w b).val
  omega

/-- Minima shadow map sending `ParamWord t N k` to `IncTuple N k`. -/
def minTuple {t N k : Nat} (w : ParamWord t N k) : IncTuple N k where
  val := minPos w
  mono := minPos_mono w

/-- Functoriality of `minTuple` under parameter-word composition. -/
theorem minTuple_comp {t N m k : Nat} (τ : ParamWord t N m) (u : ParamWord t m k) :
    minTuple (τ.comp u) = (minTuple τ).comp (minTuple u) := by
  ext j
  change (minPos (τ.comp u) j).val = (minPos τ (minPos u j)).val
  let p := minPos u j
  let i₀ := minPos τ p
  have hi₀_eq : (τ.comp u).word i₀ = t + j.val := by
    have hτ : τ.word i₀ = t + p.val := minPos_eq τ p
    have hnlt : ¬ (τ.word i₀ < t) := by omega
    simp only [ParamWord.comp, hnlt, ↓reduceDIte]
    have hsub : (⟨τ.word i₀ - t, by have hb := τ.bound i₀; omega⟩ : Fin m) = p :=
      Fin.ext (by dsimp; omega)
    rw [hsub]
    exact minPos_eq u j
  have hle1 : (minPos (τ.comp u) j).val ≤ i₀.val := minPos_le_of_eq (τ.comp u) j i₀ hi₀_eq
  have hle2 : i₀.val ≤ (minPos (τ.comp u) j).val := by
    have hi₁_eq : (τ.comp u).word (minPos (τ.comp u) j) = t + j.val := minPos_eq (τ.comp u) j
    by_cases h1 : τ.word (minPos (τ.comp u) j) < t
    · have hc : (τ.comp u).word (minPos (τ.comp u) j) = τ.word (minPos (τ.comp u) j) := by
        rw [ParamWord.comp_word]; simp only [h1, ↓reduceDIte]
      rw [hc] at hi₁_eq
      omega
    · have hbd₁ : τ.word (minPos (τ.comp u) j) - t < m := by
        have hb := τ.bound (minPos (τ.comp u) j); omega
      have hc : (τ.comp u).word (minPos (τ.comp u) j) =
          u.word ⟨τ.word (minPos (τ.comp u) j) - t, hbd₁⟩ := by
        rw [ParamWord.comp_word]; simp only [h1, ↓reduceDIte]
      have hq_eq : u.word ⟨τ.word (minPos (τ.comp u) j) - t, hbd₁⟩ = t + j.val :=
        hc.symm.trans hi₁_eq
      have hp_le_q : p.val ≤ τ.word (minPos (τ.comp u) j) - t :=
        minPos_le_of_eq u j ⟨τ.word (minPos (τ.comp u) j) - t, hbd₁⟩ hq_eq
      by_cases hpq : p.val = τ.word (minPos (τ.comp u) j) - t
      · have hτq : τ.word (minPos (τ.comp u) j) = t + p.val := by omega
        exact minPos_le_of_eq τ p (minPos (τ.comp u) j) hτq
      · have hpltq : p.val < τ.word (minPos (τ.comp u) j) - t := by omega
        have hτq : τ.word (minPos (τ.comp u) j) =
            t + (τ.word (minPos (τ.comp u) j) - t) := by omega
        obtain ⟨i₂, hi₂lt, hi₂⟩ :=
          τ.ordered p.val (τ.word (minPos (τ.comp u) j) - t) (minPos (τ.comp u) j)
            hpltq hbd₁ hτq
        have hi₀_le_i₂ : i₀.val ≤ i₂.val := minPos_le_of_eq τ p i₂ hi₂
        exact Nat.le_trans hi₀_le_i₂ (Nat.le_of_lt hi₂lt)
  exact Nat.le_antisymm hle1 hle2

/-- Count occurrences of integer value `target` in `f : Fin N → Nat`. -/
def countValAux {N : Nat} (f : Fin N → Nat) (target : Nat) : (b : Nat) → b ≤ N → Nat
  | 0, _ => 0
  | b + 1, hb =>
    countValAux f target b (Nat.le_of_succ_le hb) + if f ⟨b, hb⟩ = target then 1 else 0

def countVal {N : Nat} (f : Fin N → Nat) (target : Nat) : Nat :=
  countValAux f target N (Nat.le_refl N)

theorem countValAux_zero_of_all_ne {N : Nat} (f : Fin N → Nat) (target : Nat) :
    ∀ (b : Nat) (hb : b ≤ N),
      (∀ i : Fin N, i.val < b → f i ≠ target) →
      countValAux f target b hb = 0
  | 0, _, _ => rfl
  | b + 1, hb, hall => by
    simp only [countValAux]
    have hprev := countValAux_zero_of_all_ne f target b (Nat.le_of_succ_le hb)
      (fun i hi => hall i (by omega))
    have hcur : f ⟨b, hb⟩ ≠ target := hall ⟨b, hb⟩ (Nat.lt_succ_self b)
    simp [hprev, hcur]

theorem countValAux_eq_one_of_unique {N : Nat} (f : Fin N → Nat) (target : Nat) (i₀ : Fin N)
    (hi₀ : f i₀ = target) (huniq : ∀ i : Fin N, f i = target → i = i₀) :
    ∀ (b : Nat) (hb : b ≤ N),
      countValAux f target b hb = if i₀.val < b then 1 else 0
  | 0, _ => by simp [countValAux]
  | b + 1, hb => by
    simp only [countValAux]
    rw [countValAux_eq_one_of_unique f target i₀ hi₀ huniq b (Nat.le_of_succ_le hb)]
    by_cases hltb : i₀.val < b
    · have hne : f ⟨b, hb⟩ ≠ target := by
        intro hfb
        have heq := huniq ⟨b, hb⟩ hfb
        have : b = i₀.val := congrArg Fin.val heq
        omega
      have hltb1 : i₀.val < b + 1 := by omega
      simp [hltb, hltb1, hne]
    · by_cases heqb : i₀.val = b
      · have hidx : (⟨b, hb⟩ : Fin N) = i₀ := Fin.ext heqb.symm
        have hfb : f ⟨b, hb⟩ = target := by rw [hidx, hi₀]
        have hltb1 : i₀.val < b + 1 := by omega
        simp [hltb, hltb1, hfb]
      · have hne : f ⟨b, hb⟩ ≠ target := by
          intro hfb
          have heq := huniq ⟨b, hb⟩ hfb
          have : b = i₀.val := congrArg Fin.val heq
          omega
        have hnltb1 : ¬ (i₀.val < b + 1) := by omega
        simp [hltb, hnltb1, hne]

/-- Lookup wildcard index `1 + j` (or `0` if absent) matching `blk : Fin M` in `s : IncTuple M k`. -/
def lookupTuple {M k : Nat} (s : IncTuple M k) (blk : Fin M) : Nat :=
  let pos := firstOccAux (fun j => if s.val j = blk then 0 else 1) 0 k (Nat.le_refl k)
  if pos < k then 1 + pos else 0

theorem lookupTuple_bound {M k : Nat} (s : IncTuple M k) (blk : Fin M) :
    lookupTuple s blk < 1 + k := by
  dsimp [lookupTuple]; split <;> omega

theorem lookupTuple_at {M k : Nat} (s : IncTuple M k) (j : Fin k) :
    lookupTuple s (s.val j) = 1 + j.val := by
  dsimp [lookupTuple]
  let f : Fin k → Nat := fun a => if s.val a = s.val j then 0 else 1
  have hlt := firstOccAux_lt_of_exists f 0 k (Nat.le_refl k) ⟨j, j.isLt, by simp [f]⟩
  obtain ⟨a₀, ha₀_eq, ha₀_val, _⟩ := firstOccAux_spec f 0 k (Nat.le_refl k) hlt
  have ha₀_j : a₀ = j := by
    simp only [f] at ha₀_val
    by_cases heq : s.val a₀ = s.val j
    · exact s.inj heq
    · simp [heq] at ha₀_val
  have hpos : firstOccAux f 0 k (Nat.le_refl k) = j.val := by rw [← ha₀_eq, ha₀_j]
  change (if firstOccAux f 0 k (Nat.le_refl k) < k
    then 1 + firstOccAux f 0 k (Nat.le_refl k) else 0) = 1 + j.val
  simp [hpos, j.isLt]

theorem lookupTuple_eq_succ_iff {M k : Nat} (s : IncTuple M k) (blk : Fin M) (j : Fin k) :
    lookupTuple s blk = 1 + j.val ↔ blk = s.val j := by
  constructor
  · intro h
    dsimp [lookupTuple] at h
    let f : Fin k → Nat := fun a => if s.val a = blk then 0 else 1
    by_cases hlt : firstOccAux f 0 k (Nat.le_refl k) < k
    · obtain ⟨a₀, ha₀_eq, ha₀_val, _⟩ := firstOccAux_spec f 0 k (Nat.le_refl k) hlt
      have ha₀_j : a₀ = j := Fin.ext (by
        change (if firstOccAux f 0 k (Nat.le_refl k) < k
          then 1 + firstOccAux f 0 k (Nat.le_refl k) else 0) = 1 + j.val at h
        simp only [hlt, ↓reduceIte] at h
        omega)
      rw [ha₀_j] at ha₀_val
      simp only [f] at ha₀_val
      by_cases heq : s.val j = blk
      · exact heq.symm
      · simp [heq] at ha₀_val
    · change (if firstOccAux f 0 k (Nat.le_refl k) < k
        then 1 + firstOccAux f 0 k (Nat.le_refl k) else 0) = 1 + j.val at h
      simp [hlt] at h
      omega
  · intro h
    subst h
    exact lookupTuple_at s j

/-- Canonical `K = 1` parameter word in `[1](N choose k)` from a strictly increasing `k`-tuple. -/
def unitWord {N k : Nat} (s : IncTuple N k) : ParamWord 1 N k where
  word i := lookupTuple s i
  bound i := lookupTuple_bound s i
  surj j hj := ⟨s.val ⟨j, hj⟩, lookupTuple_at s ⟨j, hj⟩⟩
  ordered j₁ j₂ i₂ hj₁₂ hj₂ hi₂ := by
    have hi₂_eq := (lookupTuple_eq_succ_iff s i₂ ⟨j₂, hj₂⟩).mp hi₂
    have hs_lt_val : (s.val ⟨j₁, by omega⟩).val < (s.val ⟨j₂, hj₂⟩).val :=
      s.mono _ _ (Fin.mk_lt_mk.mpr hj₁₂)
    have hi₂_val : i₂.val = (s.val ⟨j₂, hj₂⟩).val := congrArg Fin.val hi₂_eq
    refine ⟨s.val ⟨j₁, by omega⟩, by omega, lookupTuple_at s ⟨j₁, by omega⟩⟩

theorem unitWord_at {N k : Nat} (s : IncTuple N k) (j : Fin k) :
    (unitWord s).word (s.val j) = 1 + j.val :=
  lookupTuple_at s j

theorem unitWord_eq_succ_iff {N k : Nat} (s : IncTuple N k) (i : Fin N) (j : Fin k) :
    (unitWord s).word i = 1 + j.val ↔ i = s.val j :=
  lookupTuple_eq_succ_iff s i j

theorem minTuple_unitWord {N k : Nat} (s : IncTuple N k) :
    minTuple (unitWord s) = s := by
  ext j
  have h2 : (unitWord s).word (minPos (unitWord s) j) = 1 + j.val := minPos_eq (unitWord s) j
  have h3 := (unitWord_eq_succ_iff s (minPos (unitWord s) j) j).mp h2
  change (minPos (unitWord s) j).val = (s.val j).val
  rw [h3]

/-- Predicate that a parameter word `w ∈ [1](N choose k)` has all active block sizes `≤ K`. -/
def IsKBounded {N k : Nat} (K : Nat) (w : ParamWord 1 N k) : Prop :=
  ∀ j : Fin k, countVal w.word (1 + j.val) ≤ K

theorem unitWord_isOneBounded {N k : Nat} (s : IncTuple N k) :
    IsKBounded 1 (unitWord s) := by
  intro j
  change countValAux (unitWord s).word (1 + j.val) N (Nat.le_refl N) ≤ 1
  rw [countValAux_eq_one_of_unique (unitWord s).word (1 + j.val) (s.val j)
      (unitWord_at s j)
      (fun i hi => (unitWord_eq_succ_iff s i j).mp hi)
      N (Nat.le_refl N)]
  split <;> omega

theorem isKBounded_mono {N k : Nat} {K₁ K₂ : Nat} (h : K₁ ≤ K₂) {w : ParamWord 1 N k}
    (hw : IsKBounded K₁ w) : IsKBounded K₂ w :=
  fun j => Nat.le_trans (hw j) h

/-- Every `1`-bounded word equals `unitWord (minTuple w)`. -/
theorem eq_unitWord_of_oneBounded {N k : Nat} (w : ParamWord 1 N k) (hw : IsKBounded 1 w) :
    w = unitWord (minTuple w) := by
  ext i
  by_cases h0 : w.word i = 0
  · rw [h0]
    symm
    by_cases hres : (unitWord (minTuple w)).word i = 0
    · exact hres
    · have hbd := (unitWord (minTuple w)).bound i
      let j : Fin k := ⟨(unitWord (minTuple w)).word i - 1, by omega⟩
      have hj : (unitWord (minTuple w)).word i = 1 + j.val := by dsimp [j]; omega
      have hi := (unitWord_eq_succ_iff (minTuple w) i j).mp hj
      have hweq : w.word (minPos w j) = 1 + j.val := minPos_eq w j
      change i = minPos w j at hi
      rw [hi, hweq] at h0
      omega
  · have hbd := w.bound i
    let j : Fin k := ⟨w.word i - 1, by omega⟩
    have hj : w.word i = 1 + j.val := by dsimp [j]; omega
    have hmin_eq : w.word (minPos w j) = 1 + j.val := minPos_eq w j
    have heq_pos : i = minPos w j := by
      by_cases heq : i = minPos w j
      · exact heq
      · have hcount : ∀ (b : Nat) (hb : b ≤ N),
            (if i.val < b then 1 else 0) + (if (minPos w j).val < b then 1 else 0) ≤
            countValAux w.word (1 + j.val) b hb := by
          intro b hb
          induction b with
          | zero => simp [countValAux]
          | succ b ih =>
            simp only [countValAux]
            have ih' := ih (Nat.le_of_succ_le hb)
            by_cases hib : i.val = b
            · have hidx : (⟨b, hb⟩ : Fin N) = i := Fin.ext hib.symm
              have hfb : w.word ⟨b, hb⟩ = 1 + j.val := by rw [hidx, hj]
              have hmb : (minPos w j).val ≠ b := fun hm => heq (Fin.ext (by omega))
              have hi_not : ¬ (i.val < b) := by omega
              have hi_lt : i.val < b + 1 := by omega
              have hm_iff : (minPos w j).val < b + 1 ↔ (minPos w j).val < b := by omega
              simp only [hfb, ↓reduceIte, hi_not, hi_lt, hm_iff] at ih' ⊢
              by_cases hm_lt : (minPos w j).val < b
              · simp only [hm_lt, ↓reduceIte] at ih' ⊢; omega
              · simp only [hm_lt, ↓reduceIte] at ih' ⊢; omega
            · by_cases hmb : (minPos w j).val = b
              · have hidx : (⟨b, hb⟩ : Fin N) = minPos w j := Fin.ext hmb.symm
                have hfb : w.word ⟨b, hb⟩ = 1 + j.val := by rw [hidx, hmin_eq]
                have hm_not : ¬ ((minPos w j).val < b) := by omega
                have hm_lt : (minPos w j).val < b + 1 := by omega
                have hi_iff : i.val < b + 1 ↔ i.val < b := by omega
                simp only [hfb, ↓reduceIte, hm_not, hm_lt, hi_iff] at ih' ⊢
                by_cases hi_lt : i.val < b
                · simp only [hi_lt, ↓reduceIte] at ih' ⊢; omega
                · simp only [hi_lt, ↓reduceIte] at ih' ⊢; omega
              · have hi_iff : i.val < b + 1 ↔ i.val < b := by omega
                have hm_iff : (minPos w j).val < b + 1 ↔ (minPos w j).val < b := by omega
                simp only [hi_iff, hm_iff]
                have hnonneg : 0 ≤ (if w.word ⟨b, hb⟩ = 1 + j.val then 1 else 0) := Nat.zero_le _
                omega
        have hc := hcount N (Nat.le_refl N)
        simp only [i.isLt, (minPos w j).isLt, ↓reduceIte] at hc
        have hwj := hw j
        change countValAux w.word (1 + j.val) N (Nat.le_refl N) ≤ 1 at hwj
        omega
    rw [hj, heq_pos]
    exact (unitWord_at (minTuple w) j).symm

/-- `K`-bounded parameter-word Ramsey property `GR_dom^[K](1, m, k, r)`. -/
def GRDomArrow (K N m k r : Nat) : Prop :=
  ∀ c : {w : ParamWord 1 N k // IsKBounded K w} → Fin r,
    ∃ (σ : ParamWord 1 N m) (_hσ : IsKBounded K σ) (col : Fin r),
      ∀ (u : ParamWord 1 m k) (hcomp : IsKBounded K (σ.comp u)),
        c ⟨σ.comp u, hcomp⟩ = col

theorem isKBounded_comp_unit {N m k K : Nat} (σ : ParamWord 1 N m) (hσ : IsKBounded K σ)
    (s : IncTuple m k) : IsKBounded K (σ.comp (unitWord s)) := by
  intro j
  have hle : ∀ (b : Nat) (hb : b ≤ N),
      countValAux (σ.comp (unitWord s)).word (1 + j.val) b hb ≤
      countValAux σ.word (1 + (s.val j).val) b hb := by
    intro b hb
    induction b with
    | zero => simp [countValAux]
    | succ b ih =>
      simp only [countValAux]
      have ih' := ih (Nat.le_of_succ_le hb)
      by_cases hcomp : (σ.comp (unitWord s)).word ⟨b, hb⟩ = 1 + j.val
      · have hσeq : σ.word ⟨b, hb⟩ = 1 + (s.val j).val := by
          have hcomp' := hcomp
          change (if _ : σ.word ⟨b, hb⟩ < 1 then σ.word ⟨b, hb⟩
            else (unitWord s).word ⟨σ.word ⟨b, hb⟩ - 1,
              by have hb' := σ.bound ⟨b, hb⟩; omega⟩) = 1 + j.val at hcomp'
          by_cases h0 : σ.word ⟨b, hb⟩ < 1
          · simp only [h0, ↓reduceDIte] at hcomp'; omega
          · simp only [h0, ↓reduceDIte] at hcomp'
            let p : Fin m := ⟨σ.word ⟨b, hb⟩ - 1, by have hb' := σ.bound ⟨b, hb⟩; omega⟩
            have hp : p = s.val j := (unitWord_eq_succ_iff s p j).mp hcomp'
            have hpv : p.val = (s.val j).val := congrArg Fin.val hp
            dsimp [p] at hpv; omega
        simp only [hcomp, hσeq, ↓reduceIte]
        omega
      · simp only [hcomp, ↓reduceIte]
        split <;> omega
  exact Nat.le_trans (hle N (Nat.le_refl N)) (hσ (s.val j))

/-- Downstream lower bound: `GRDomArrow K N m k r → RamseyArrow N m k r` for every `K ≥ 1`. -/
theorem grDom_implies_ramsey {K N m k r : Nat} (_hK : 1 ≤ K) (hGR : GRDomArrow K N m k r) :
    RamseyArrow N m k r := by
  intro cR
  let c : {w : ParamWord 1 N k // IsKBounded K w} → Fin r := fun w => cR (minTuple w.val)
  obtain ⟨σ, hσ, col, hcol⟩ := hGR c
  refine ⟨minTuple σ, col, fun u => ?_⟩
  have hcomp := isKBounded_comp_unit σ hσ u
  have h1 := hcol (unitWord u) hcomp
  dsimp [c] at h1
  rw [minTuple_comp, minTuple_unitWord] at h1
  exact h1

theorem exists_two_of_count_ge_two {N : Nat} (f : Fin N → Nat) (target : Nat) :
    ∀ (b : Nat) (hb : b ≤ N),
      2 ≤ countValAux f target b hb →
      ∃ i₁ i₂ : Fin N, i₁.val < i₂.val ∧ i₂.val < b ∧ f i₁ = target ∧ f i₂ = target
  | 0, _, hc => by simp [countValAux] at hc
  | b + 1, hb, hc => by
    simp only [countValAux] at hc
    by_cases hfb : f ⟨b, hb⟩ = target
    · have hprev : 1 ≤ countValAux f target b (Nat.le_of_succ_le hb) := by
        simp only [hfb, ↓reduceIte] at hc; omega
      by_cases hex : ∃ i₁ : Fin N, i₁.val < b ∧ f i₁ = target
      · obtain ⟨i₁, hi₁lt, hi₁⟩ := hex
        exact ⟨i₁, ⟨b, hb⟩, hi₁lt, Nat.lt_succ_self b, hi₁, hfb⟩
      · have hzero : countValAux f target b (Nat.le_of_succ_le hb) = 0 :=
          countValAux_zero_of_all_ne f target b (Nat.le_of_succ_le hb)
            (fun i hi hfi => hex ⟨i, hi, hfi⟩)
        omega
    · simp only [hfb, ↓reduceIte, Nat.add_zero] at hc
      obtain ⟨i₁, i₂, h12, h2b, hi₁, hi₂⟩ :=
        exists_two_of_count_ge_two f target b (Nat.le_of_succ_le hb) hc
      exact ⟨i₁, i₂, h12, by omega, hi₁, hi₂⟩

/-- Safe division index `i / K : Fin M` for `i : Fin (K * M)`. -/
def finDivK (K M : Nat) (i : Fin (K * M)) : Fin M :=
  ⟨i.val / K, Nat.div_lt_of_lt_mul i.isLt⟩

theorem finDivK_mul_add {K M : Nat} (hK : 1 ≤ K) (v : Nat) (_hv : v < M)
    (t : Nat) (ht : t < K) (hlt : K * v + t < K * M) :
    (finDivK K M ⟨K * v + t, hlt⟩).val = v := by
  dsimp [finDivK]
  rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hK,
      Nat.div_eq_of_lt ht, Nat.zero_add]

/-- `K`-block parameter word in `[1](K*M choose k)` from a strictly increasing `k`-tuple in `Fin M` (`K ≥ 1`). -/
def blockWord (K : Nat) (hK : 1 ≤ K) {M k : Nat} (s : IncTuple M k) :
    ParamWord 1 (K * M) k where
  word i := lookupTuple s (finDivK K M i)
  bound i := lookupTuple_bound s (finDivK K M i)
  surj j hj := by
    have hi_lt : K * (s.val ⟨j, hj⟩).val < K * M :=
      Nat.mul_lt_mul_of_pos_left (s.val ⟨j, hj⟩).isLt hK
    refine ⟨⟨K * (s.val ⟨j, hj⟩).val, hi_lt⟩, ?_⟩
    have hdiv : finDivK K M ⟨K * (s.val ⟨j, hj⟩).val, hi_lt⟩ = s.val ⟨j, hj⟩ :=
      Fin.ext (by
        have hz : K * (s.val ⟨j, hj⟩).val + 0 < K * M := by omega
        have h := finDivK_mul_add hK (s.val ⟨j, hj⟩).val (s.val ⟨j, hj⟩).isLt 0 hK hz
        simpa using h)
    rw [hdiv]
    exact lookupTuple_at s ⟨j, hj⟩
  ordered j₁ j₂ i₂ hj₁₂ hj₂ hi₂ := by
    have hblk₂ := (lookupTuple_eq_succ_iff s (finDivK K M i₂) ⟨j₂, hj₂⟩).mp hi₂
    have hs_lt : (s.val ⟨j₁, by omega⟩).val < (s.val ⟨j₂, hj₂⟩).val :=
      s.mono _ _ (Fin.mk_lt_mk.mpr hj₁₂)
    have hlt_blk : (s.val ⟨j₁, by omega⟩).val < i₂.val / K := by
      have hv : (finDivK K M i₂).val = (s.val ⟨j₂, hj₂⟩).val := congrArg Fin.val hblk₂
      dsimp [finDivK] at hv; omega
    have hi₁_lt_mul : K * (s.val ⟨j₁, by omega⟩).val < K * M :=
      Nat.mul_lt_mul_of_pos_left (s.val ⟨j₁, by omega⟩).isLt hK
    have hi₁_lt_i₂ : K * (s.val ⟨j₁, by omega⟩).val < i₂.val := by
      have hdiv_le : K * (i₂.val / K) ≤ i₂.val := Nat.mul_div_le i₂.val K
      have hmul_le : K * (s.val ⟨j₁, by omega⟩).val + K ≤ K * (i₂.val / K) := by
        calc K * (s.val ⟨j₁, by omega⟩).val + K
            = K * ((s.val ⟨j₁, by omega⟩).val + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ K * (i₂.val / K) := Nat.mul_le_mul_left K hlt_blk
      omega
    refine ⟨⟨K * (s.val ⟨j₁, by omega⟩).val, hi₁_lt_mul⟩, hi₁_lt_i₂, ?_⟩
    have hdiv1 : finDivK K M ⟨K * (s.val ⟨j₁, by omega⟩).val, hi₁_lt_mul⟩ =
        s.val ⟨j₁, by omega⟩ :=
      Fin.ext (by
        have hz : K * (s.val ⟨j₁, by omega⟩).val + 0 < K * M := by omega
        have h := finDivK_mul_add hK (s.val ⟨j₁, by omega⟩).val
          (s.val ⟨j₁, by omega⟩).isLt 0 hK hz
        simpa using h)
    rw [hdiv1]
    exact lookupTuple_at s ⟨j₁, by omega⟩

theorem blockWord_at_block {K : Nat} (hK : 1 ≤ K) {M k : Nat} (s : IncTuple M k)
    (i : Fin (K * M)) (j : Fin k) (hi : i.val / K = (s.val j).val) :
    (blockWord K hK s).word i = 1 + j.val := by
  dsimp [blockWord]
  have hblk : finDivK K M i = s.val j := Fin.ext hi
  rw [hblk]
  exact lookupTuple_at s j

theorem blockWord_eq_succ_iff {K : Nat} (hK : 1 ≤ K) {M k : Nat} (s : IncTuple M k)
    (i : Fin (K * M)) (j : Fin k) :
    (blockWord K hK s).word i = 1 + j.val ↔ i.val / K = (s.val j).val := by
  have h := lookupTuple_eq_succ_iff s (finDivK K M i) j
  constructor
  · intro hw
    have hb := h.mp hw
    exact congrArg Fin.val hb
  · intro hd
    exact h.mpr (Fin.ext hd)

/-- Indicator count over block `v`: at least `K` when `b ≥ K * v + K`. -/
theorem countBlockDivAux {K M : Nat} (hK : 1 ≤ K) (v : Nat) (hv : v < M) :
    ∀ (b : Nat) (hb : b ≤ K * M),
      K * (if K * v + K ≤ b then 1 else 0) ≤
      countValAux (fun i : Fin (K * M) => i.val / K) v b hb := by
  intro b hb
  by_cases hle : K * v + K ≤ b
  · simp only [hle, ↓reduceIte, Nat.mul_one]
    have hsub : ∀ (t : Nat) (ht : t ≤ K),
        t ≤ countValAux (fun i : Fin (K * M) => i.val / K) v (K * v + t) (by
          have : K * v + K ≤ K * M := by
            calc K * v + K = K * (v + 1) := by rw [Nat.mul_add, Nat.mul_one]
              _ ≤ K * M := Nat.mul_le_mul_left K hv
          omega) := by
      intro t ht
      induction t with
      | zero => exact Nat.zero_le _
      | succ t ih =>
        have hlt_KM : K * v + t < K * M := by
          have : K * v + K ≤ K * M := by
            calc K * v + K = K * (v + 1) := by rw [Nat.mul_add, Nat.mul_one]
              _ ≤ K * M := Nat.mul_le_mul_left K hv
          omega
        have hkvt : K * v + (t + 1) = (K * v + t) + 1 := by omega
        have hih := ih (Nat.le_of_succ_le ht)
        have hdiv : (K * v + t) / K = v := by
          rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hK,
              Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have hstep : countValAux (fun i : Fin (K * M) => i.val / K) v (K * v + (t + 1)) (by omega) =
            countValAux (fun i : Fin (K * M) => i.val / K) v (K * v + t) (by omega) +
            if (⟨K * v + t, hlt_KM⟩ : Fin (K * M)).val / K = v then 1 else 0 := by
          have : ∀ x y (hx : x ≤ K * M) (hy : y ≤ K * M), x = y →
              countValAux (fun i : Fin (K * M) => i.val / K) v x hx =
              countValAux (fun i : Fin (K * M) => i.val / K) v y hy := by
            intro x y hx hy hxy; subst hxy; rfl
          rw [this _ ((K * v + t) + 1) _ (by omega) hkvt]
          rfl
        rw [hstep]
        dsimp
        simp only [hdiv, ↓reduceIte]
        omega
    have hK_le := hsub K (Nat.le_refl K)
    have hmono : ∀ (c d : Nat) (hc : c ≤ K * M) (hd : d ≤ K * M), c ≤ d →
        countValAux (fun i : Fin (K * M) => i.val / K) v c hc ≤
        countValAux (fun i : Fin (K * M) => i.val / K) v d hd := by
      intro c d hc hd hcd
      induction d with
      | zero =>
        have hc0 : c = 0 := by omega
        subst hc0; exact Nat.le_refl _
      | succ d ihd =>
        by_cases hcd' : c = d + 1
        · subst hcd'; exact Nat.le_refl _
        · have hle' : c ≤ d := by omega
          have := ihd (Nat.le_of_succ_le hd) hle'
          simp only [countValAux]
          omega
    exact Nat.le_trans hK_le (hmono (K * v + K) b _ hb hle)
  · simp [hle]

theorem countValAux_blockWord_le {K M k : Nat} (hK : 1 ≤ K) (s : IncTuple M k)
    (j : Fin k) :
    ∀ (b : Nat) (hb : b ≤ K * M),
      countValAux (blockWord K hK s).word (1 + j.val) b hb ≤
      countValAux (fun i : Fin (K * M) => i.val / K) (s.val j).val b hb
  | 0, _ => Nat.le_refl 0
  | b + 1, hb => by
    simp only [countValAux]
    have ih := countValAux_blockWord_le hK s j b (Nat.le_of_succ_le hb)
    by_cases h1 : (blockWord K hK s).word ⟨b, hb⟩ = 1 + j.val
    · have h2 : (⟨b, hb⟩ : Fin (K * M)).val / K = (s.val j).val :=
        (blockWord_eq_succ_iff hK s ⟨b, hb⟩ j).mp h1
      dsimp at h2
      simp only [h1, h2, ↓reduceIte]
      omega
    · simp only [h1, ↓reduceIte]
      split <;> omega

theorem countValAux_div_le_K {K M : Nat} (hK : 1 ≤ K) (v : Nat) (hv : v < M) :
    ∀ (b : Nat) (hb : b ≤ K * M),
      countValAux (fun i : Fin (K * M) => i.val / K) v b hb ≤
      if b ≤ K * v then 0 else min K (b - K * v)
  | 0, _ => by simp [countValAux]
  | b + 1, hb => by
    simp only [countValAux]
    have ih := countValAux_div_le_K hK v hv b (Nat.le_of_succ_le hb)
    by_cases hdiv : b / K = v
    · have hbd1 : K * v ≤ b := by
        calc K * v = K * (b / K) := by rw [hdiv]
          _ ≤ b := Nat.mul_div_le b K
      have hbd2 : b < K * v + K := by
        have hlt := Nat.lt_mul_div_succ b hK
        rw [hdiv] at hlt
        rw [Nat.mul_add, Nat.mul_one] at hlt
        exact hlt
      simp only [hdiv, ↓reduceIte]
      split at ih <;> split <;> omega
    · simp only [hdiv, ↓reduceIte]
      split at ih <;> split <;> omega

theorem blockWord_isKBounded {K M k : Nat} (hK : 1 ≤ K) (s : IncTuple M k) :
    IsKBounded K (blockWord K hK s) := by
  intro j
  have h1 := countValAux_blockWord_le hK s j (K * M) (Nat.le_refl _)
  have h2 := countValAux_div_le_K hK (s.val j).val (s.val j).isLt (K * M) (Nat.le_refl _)
  have h3 : (if K * M ≤ K * (s.val j).val then 0 else min K (K * M - K * (s.val j).val)) ≤ K := by
    split <;> omega
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

theorem blockWord_comp_unitWord {K M m k : Nat} (hK : 1 ≤ K)
    (T : IncTuple M m) (u : IncTuple m k) :
    (blockWord K hK T).comp (unitWord u) = blockWord K hK (T.comp u) := by
  ext i
  by_cases h0 : (blockWord K hK T).word i = 0
  · have hnot : ∀ j : Fin k, i.val / K ≠ ((T.comp u).val j).val := by
      intro j hj
      have h1 := blockWord_at_block hK T i (u.val j) hj
      omega
    have h0' : (blockWord K hK (T.comp u)).word i = 0 := by
      by_cases hres : (blockWord K hK (T.comp u)).word i = 0
      · exact hres
      · have hbd := (blockWord K hK (T.comp u)).bound i
        let j : Fin k := ⟨(blockWord K hK (T.comp u)).word i - 1, by omega⟩
        have hj : (blockWord K hK (T.comp u)).word i = 1 + j.val := by dsimp [j]; omega
        exact absurd ((blockWord_eq_succ_iff hK (T.comp u) i j).mp hj) (hnot j)
    have hlt : (blockWord K hK T).word i < 1 := by omega
    simp only [ParamWord.comp, hlt, ↓reduceDIte]
    rw [h0, h0']
  · have hbd := (blockWord K hK T).bound i
    let p : Fin m := ⟨(blockWord K hK T).word i - 1, by omega⟩
    have hp : (blockWord K hK T).word i = 1 + p.val := by dsimp [p]; omega
    have hdiv : i.val / K = (T.val p).val := (blockWord_eq_succ_iff hK T i p).mp hp
    have hnlt : ¬ ((blockWord K hK T).word i < 1) := by omega
    simp only [ParamWord.comp, hnlt, ↓reduceDIte]
    have hp_fin : (⟨(blockWord K hK T).word i - 1, by omega⟩ : Fin m) = p := Fin.ext rfl
    rw [hp_fin]
    by_cases hu0 : (unitWord u).word p = 0
    · rw [hu0]
      symm
      by_cases hres : (blockWord K hK (T.comp u)).word i = 0
      · exact hres
      · have hbd2 := (blockWord K hK (T.comp u)).bound i
        let j : Fin k := ⟨(blockWord K hK (T.comp u)).word i - 1, by omega⟩
        have hj : (blockWord K hK (T.comp u)).word i = 1 + j.val := by dsimp [j]; omega
        have hdiv2 := (blockWord_eq_succ_iff hK (T.comp u) i j).mp hj
        have hTp : T.val p = T.val (u.val j) := Fin.ext (by rw [← hdiv, hdiv2]; rfl)
        have hp_eq : p = u.val j := T.inj hTp
        rw [hp_eq, unitWord_at u j] at hu0
        omega
    · have hubd := (unitWord u).bound p
      let j : Fin k := ⟨(unitWord u).word p - 1, by omega⟩
      have hj : (unitWord u).word p = 1 + j.val := by dsimp [j]; omega
      have hp_eq : p = u.val j := (unitWord_eq_succ_iff u p j).mp hj
      have hdiv2 : i.val / K = ((T.comp u).val j).val := by rw [hdiv, hp_eq]; rfl
      rw [hj, blockWord_at_block hK (T.comp u) i j hdiv2]

/-- Two distinct occurrences `a₁ < a₂` in `u` force `count ≥ 2K` in `(blockWord K hK T).comp u`. -/
theorem count_blockWord_comp_ge_twoK {K M m k : Nat} (hK : 1 ≤ K)
    (T : IncTuple M m) (u : ParamWord 1 m k) (j : Fin k)
    (a₁ a₂ : Fin m) (ha : a₁.val < a₂.val)
    (hu₁ : u.word a₁ = 1 + j.val) (hu₂ : u.word a₂ = 1 + j.val) :
    2 * K ≤ countVal ((blockWord K hK T).comp u).word (1 + j.val) := by
  have hTa : (T.val a₁).val < (T.val a₂).val := T.mono a₁ a₂ (Fin.mk_lt_mk.mpr ha)
  have hle : ∀ (b : Nat) (hb : b ≤ K * M),
      countValAux (fun i : Fin (K * M) => i.val / K) (T.val a₁).val b hb +
      countValAux (fun i : Fin (K * M) => i.val / K) (T.val a₂).val b hb ≤
      countValAux ((blockWord K hK T).comp u).word (1 + j.val) b hb := by
    intro b hb
    induction b with
    | zero => simp [countValAux]
    | succ b ih =>
      simp only [countValAux]
      have ih' := ih (Nat.le_of_succ_le hb)
      by_cases hd1 : b / K = (T.val a₁).val
      · have hd2 : b / K ≠ (T.val a₂).val := by omega
        have hT1 := blockWord_at_block hK T ⟨b, hb⟩ a₁ hd1
        have hcomp : ((blockWord K hK T).comp u).word ⟨b, hb⟩ = 1 + j.val := by
          have hnlt : ¬ ((blockWord K hK T).word ⟨b, hb⟩ < 1) := by omega
          simp only [ParamWord.comp, hnlt, ↓reduceDIte]
          have hsub : (⟨(blockWord K hK T).word ⟨b, hb⟩ - 1,
              by have hb' := (blockWord K hK T).bound ⟨b, hb⟩; omega⟩ : Fin m) = a₁ :=
            Fin.ext (by dsimp; omega)
          rw [hsub, hu₁]
        have h1 : (if (⟨b, hb⟩ : Fin (K * M)).val / K = (T.val a₁).val then 1 else 0) = 1 :=
          by simp only [hd1, ↓reduceIte]
        have h2 : (if (⟨b, hb⟩ : Fin (K * M)).val / K = (T.val a₂).val then 1 else 0) = 0 :=
          by simp only [hd2, ↓reduceIte]
        have h3 : (if ((blockWord K hK T).comp u).word ⟨b, hb⟩ = 1 + j.val then 1 else 0) = 1 :=
          by simp only [hcomp, ↓reduceIte]
        rw [h1, h2, h3]
        omega
      · by_cases hd2 : b / K = (T.val a₂).val
        · have hT2 := blockWord_at_block hK T ⟨b, hb⟩ a₂ hd2
          have hcomp : ((blockWord K hK T).comp u).word ⟨b, hb⟩ = 1 + j.val := by
            have hnlt : ¬ ((blockWord K hK T).word ⟨b, hb⟩ < 1) := by omega
            simp only [ParamWord.comp, hnlt, ↓reduceDIte]
            have hsub : (⟨(blockWord K hK T).word ⟨b, hb⟩ - 1,
                by have hb' := (blockWord K hK T).bound ⟨b, hb⟩; omega⟩ : Fin m) = a₂ :=
              Fin.ext (by dsimp; omega)
            rw [hsub, hu₂]
          have h1 : (if (⟨b, hb⟩ : Fin (K * M)).val / K = (T.val a₁).val then 1 else 0) = 0 :=
            by simp only [hd1, ↓reduceIte]
          have h2 : (if (⟨b, hb⟩ : Fin (K * M)).val / K = (T.val a₂).val then 1 else 0) = 1 :=
            by simp only [hd2, ↓reduceIte]
          have h3 : (if ((blockWord K hK T).comp u).word ⟨b, hb⟩ = 1 + j.val then 1 else 0) = 1 :=
            by simp only [hcomp, ↓reduceIte]
          rw [h1, h2, h3]
          omega
        · have h1 : (if (⟨b, hb⟩ : Fin (K * M)).val / K = (T.val a₁).val then 1 else 0) = 0 :=
            by simp only [hd1, ↓reduceIte]
          have h2 : (if (⟨b, hb⟩ : Fin (K * M)).val / K = (T.val a₂).val then 1 else 0) = 0 :=
            by simp only [hd2, ↓reduceIte]
          have h3 : 0 ≤ (if ((blockWord K hK T).comp u).word ⟨b, hb⟩ = 1 + j.val then 1 else 0) :=
            Nat.zero_le _
          rw [h1, h2]
          omega
  have hc1 := countBlockDivAux hK (T.val a₁).val (T.val a₁).isLt (K * M) (Nat.le_refl _)
  have hc2 := countBlockDivAux hK (T.val a₂).val (T.val a₂).isLt (K * M) (Nat.le_refl _)
  have hm1 : K * (T.val a₁).val + K ≤ K * M := by
    calc K * (T.val a₁).val + K = K * ((T.val a₁).val + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ K * M := Nat.mul_le_mul_left K (T.val a₁).isLt
  have hm2 : K * (T.val a₂).val + K ≤ K * M := by
    calc K * (T.val a₂).val + K = K * ((T.val a₂).val + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ K * M := Nat.mul_le_mul_left K (T.val a₂).isLt
  simp only [hm1, hm2, ↓reduceIte, Nat.mul_one] at hc1 hc2
  have hsum := hle (K * M) (Nat.le_refl _)
  change countValAux (fun i : Fin (K * M) => i.val / K) (T.val a₁).val (K * M) (Nat.le_refl _) +
    countValAux (fun i : Fin (K * M) => i.val / K) (T.val a₂).val (K * M) (Nat.le_refl _) ≤
    countVal ((blockWord K hK T).comp u).word (1 + j.val) at hsum
  omega

/-- Linear-`K` upstream upper bound: `R_r^(k)(m) ≤ M` implies `GR_dom^[K](1, m, k, r) ≤ K * M`. -/
theorem ramsey_implies_grDom_linear {K M m k r : Nat} (hK : 1 ≤ K)
    (hR : RamseyArrow M m k r) : GRDomArrow K (K * M) m k r := by
  intro c
  let cR : IncTuple M k → Fin r := fun s => c ⟨blockWord K hK s, blockWord_isKBounded hK s⟩
  obtain ⟨T, col, hT⟩ := hR cR
  refine ⟨blockWord K hK T, blockWord_isKBounded hK T, col, fun u hcomp => ?_⟩
  have hu1 : IsKBounded 1 u := by
    intro j
    by_cases hle1 : countVal u.word (1 + j.val) ≤ 1
    · exact hle1
    · have hge2 : 2 ≤ countValAux u.word (1 + j.val) m (Nat.le_refl m) := by
        change ¬ (countValAux u.word (1 + j.val) m (Nat.le_refl m) ≤ 1) at hle1
        omega
      obtain ⟨a₁, a₂, ha, _, hu₁, hu₂⟩ :=
        exists_two_of_count_ge_two u.word (1 + j.val) m (Nat.le_refl m) hge2
      have h2K := count_blockWord_comp_ge_twoK hK T u j a₁ a₂ ha hu₁ hu₂
      have hbd := hcomp j
      change countVal ((blockWord K hK T).comp u).word (1 + j.val) ≤ K at hbd
      omega
  have hu_eq : u = unitWord (minTuple u) := eq_unitWord_of_oneBounded u hu1
  have hcomp_eq : (blockWord K hK T).comp u = blockWord K hK (T.comp (minTuple u)) :=
    (congrArg (fun x => (blockWord K hK T).comp x) hu_eq).trans
      (blockWord_comp_unitWord hK T (minTuple u))
  have hsub : (⟨(blockWord K hK T).comp u, hcomp⟩ : {w : ParamWord 1 (K * M) k // IsKBounded K w}) =
      ⟨blockWord K hK (T.comp (minTuple u)), blockWord_isKBounded hK (T.comp (minTuple u))⟩ :=
    Subtype.ext hcomp_eq
  rw [hsub]
  exact hT (minTuple u)

/-- Exact `K = 1` collapse: `RamseyArrow N m k r ↔ GRDomArrow 1 N m k r`. -/
theorem ramsey_iff_grDom_one (N m k r : Nat) :
    RamseyArrow N m k r ↔ GRDomArrow 1 N m k r := by
  constructor
  · intro hR
    have h := ramsey_implies_grDom_linear (K := 1) (Nat.le_refl 1) hR
    simpa [Nat.one_mul] using h
  · exact grDom_implies_ramsey (Nat.le_refl 1)

end GRRamseyBridge
