/-
  GRRamseyBridge.ChiralSteppingUp
  Pure-kernel Lean 4.35.0 formalization of:
    1. Concrete binary-word MSB stepping metric `natDelta` on `Fin (2^m)` (`SteppingMetric`),
    2. Asymmetric chiral 3-coloring `chiralColor` from a symmetric partition `E_1 ⊔ F_+ ⊔ F_-`,
    3. `C_1`-monotone clique reduction into `E_1 ∪ F_-` and `C_2`-antitone clique reduction into `E_1 ∪ F_+`,
    4. Unique interval argmax for jumps, `C_3` pairwise distinctness of jumps,
    5. Recursive Max-Cartesian binary tree construction linking `C_3` cliques to `phi (s - 1)`
       distinct ordered `(F_+, F_-)` edges via `BinTree.ipl_ge_phi`.
-/

import GRRamseyBridge.Basic
import GRRamseyBridge.InternalPathLength

namespace GRRamseyBridge

/-! ## Concrete Binary-Word Stepping Metric on `Fin (2 ^ m)` -/

/-- Most significant differing bit index `< m` between integers `x, y < 2 ^ m`. -/
def natDelta : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | m + 1, x, y =>
    if x / 2 ^ m = y / 2 ^ m then natDelta m (x % 2 ^ m) (y % 2 ^ m) else m

theorem mod_lt_pow2 (x m : Nat) : x % 2 ^ m < 2 ^ m :=
  Nat.mod_lt x (Nat.one_le_pow m 2 (by omega))

theorem mod_lt_mod_of_lt_of_div_eq {x y d : Nat}
    (hxy : x < y) (hdiv : x / d = y / d) : x % d < y % d := by
  have hx := Nat.div_add_mod x d
  have hy := Nat.div_add_mod y d
  rw [hdiv] at hx
  omega

theorem natDelta_bound :
    ∀ (m x y : Nat), x < y → y < 2 ^ m → natDelta m x y < m
  | 0, x, y, hxy, hy => by
    simp only [Nat.pow_zero] at hy
    omega
  | m + 1, x, y, hxy, hy => by
    simp only [natDelta]
    by_cases hdiv : x / 2 ^ m = y / 2 ^ m
    · simp only [hdiv, ↓reduceIte]
      have hmod := mod_lt_mod_of_lt_of_div_eq hxy hdiv
      have hym : y % 2 ^ m < 2 ^ m := mod_lt_pow2 y m
      exact Nat.lt_succ_of_lt (natDelta_bound m (x % 2 ^ m) (y % 2 ^ m) hmod hym)
    · simp only [hdiv, ↓reduceIte]
      omega

theorem div_pow2_le_one {x m : Nat} (hx : x < 2 ^ (m + 1)) : x / 2 ^ m ≤ 1 := by
  have hx' : x < 2 ^ m * 2 := by simpa [Nat.pow_succ] using hx
  have hlt : x / 2 ^ m < 2 := Nat.div_lt_of_lt_mul hx'
  omega

theorem natDelta_ne_adj :
    ∀ (m x y z : Nat), x < y → y < z → z < 2 ^ m →
      natDelta m x y ≠ natDelta m y z
  | 0, x, y, z, hxy, hyz, hz => by
    simp only [Nat.pow_zero] at hz
    omega
  | m + 1, x, y, z, hxy, hyz, hz => by
    have hz1 : z / 2 ^ m ≤ 1 := div_pow2_le_one hz
    have hxy_d : x / 2 ^ m ≤ y / 2 ^ m := Nat.div_le_div_right (Nat.le_of_lt hxy)
    have hyz_d : y / 2 ^ m ≤ z / 2 ^ m := Nat.div_le_div_right (Nat.le_of_lt hyz)
    have h0x : 0 ≤ x / 2 ^ m := Nat.zero_le _
    simp only [natDelta]
    by_cases h1 : x / 2 ^ m = y / 2 ^ m
    · by_cases h2 : y / 2 ^ m = z / 2 ^ m
      · simp only [h1, h2, ↓reduceIte]
        exact natDelta_ne_adj m (x % 2 ^ m) (y % 2 ^ m) (z % 2 ^ m)
          (mod_lt_mod_of_lt_of_div_eq hxy h1)
          (mod_lt_mod_of_lt_of_div_eq hyz h2)
          (mod_lt_pow2 z m)
      · simp only [h1, h2, ↓reduceIte]
        have hb : natDelta m (x % 2 ^ m) (y % 2 ^ m) < m :=
          natDelta_bound m (x % 2 ^ m) (y % 2 ^ m)
            (mod_lt_mod_of_lt_of_div_eq hxy h1)
            (mod_lt_pow2 y m)
        omega
    · have hyz_eq : y / 2 ^ m = z / 2 ^ m := by omega
      simp only [hyz_eq, ↓reduceIte]
      have h1_if : (if x / 2 ^ m = z / 2 ^ m then natDelta m (x % 2 ^ m) (y % 2 ^ m) else m) = m := by
        have hxz_ne : x / 2 ^ m ≠ z / 2 ^ m := by omega
        simp only [hxz_ne, ↓reduceIte]
      rw [h1_if]
      have hb : natDelta m (y % 2 ^ m) (z % 2 ^ m) < m :=
        natDelta_bound m (y % 2 ^ m) (z % 2 ^ m)
          (mod_lt_mod_of_lt_of_div_eq hyz hyz_eq)
          (mod_lt_pow2 z m)
      omega

theorem natDelta_max_triple :
    ∀ (m x y z : Nat), x < y → y < z → z < 2 ^ m →
      natDelta m x z = Nat.max (natDelta m x y) (natDelta m y z)
  | 0, x, y, z, hxy, hyz, hz => by
    simp only [Nat.pow_zero] at hz
    omega
  | m + 1, x, y, z, hxy, hyz, hz => by
    have hz1 : z / 2 ^ m ≤ 1 := div_pow2_le_one hz
    have hxy_d : x / 2 ^ m ≤ y / 2 ^ m := Nat.div_le_div_right (Nat.le_of_lt hxy)
    have hyz_d : y / 2 ^ m ≤ z / 2 ^ m := Nat.div_le_div_right (Nat.le_of_lt hyz)
    have h0x : 0 ≤ x / 2 ^ m := Nat.zero_le _
    simp only [natDelta]
    by_cases hxz : x / 2 ^ m = z / 2 ^ m
    · have hxy_eq : x / 2 ^ m = y / 2 ^ m := by omega
      have hyz_eq : y / 2 ^ m = z / 2 ^ m := by omega
      simp only [hxz, hyz_eq, ↓reduceIte]
      exact natDelta_max_triple m (x % 2 ^ m) (y % 2 ^ m) (z % 2 ^ m)
        (mod_lt_mod_of_lt_of_div_eq hxy hxy_eq)
        (mod_lt_mod_of_lt_of_div_eq hyz hyz_eq)
        (mod_lt_pow2 z m)
    · by_cases hy0 : y / 2 ^ m = 0
      · have hxy_eq : x / 2 ^ m = y / 2 ^ m := by omega
        have hyz_ne : y / 2 ^ m ≠ z / 2 ^ m := by omega
        simp only [hxy_eq, hyz_ne, ↓reduceIte]
        have hb : natDelta m (x % 2 ^ m) (y % 2 ^ m) < m :=
          natDelta_bound m (x % 2 ^ m) (y % 2 ^ m)
            (mod_lt_mod_of_lt_of_div_eq hxy hxy_eq)
            (mod_lt_pow2 y m)
        exact (Nat.max_eq_right (Nat.le_of_lt hb)).symm
      · have hxy_ne : x / 2 ^ m ≠ y / 2 ^ m := by omega
        have hyz_eq : y / 2 ^ m = z / 2 ^ m := by omega
        simp only [hxz, hyz_eq, ↓reduceIte]
        have hb : natDelta m (y % 2 ^ m) (z % 2 ^ m) < m :=
          natDelta_bound m (y % 2 ^ m) (z % 2 ^ m)
            (mod_lt_mod_of_lt_of_div_eq hyz hyz_eq)
            (mod_lt_pow2 z m)
        exact (Nat.max_eq_left (Nat.le_of_lt hb)).symm

/-- Abstract stepping-up ultrametric interface on `V` with coordinates `< m`. -/
structure SteppingMetric (m : Nat) where
  V : Type
  lt : V → V → Prop
  delta : V → V → Nat
  lt_trans : ∀ {x y z}, lt x y → lt y z → lt x z
  delta_bound : ∀ {x y}, lt x y → delta x y < m
  delta_ne : ∀ {x y z}, lt x y → lt y z → delta x y ≠ delta y z
  delta_max : ∀ {x y z}, lt x y → lt y z → delta x z = Nat.max (delta x y) (delta y z)

/-- Concrete instance of `SteppingMetric m` on `Fin (2 ^ m)` via MSB bit index `natDelta`. -/
def natSteppingMetric (m : Nat) : SteppingMetric m where
  V := Fin (2 ^ m)
  lt x y := x.val < y.val
  delta x y := natDelta m x.val y.val
  lt_trans h1 h2 := Nat.lt_trans h1 h2
  delta_bound h := natDelta_bound m _ _ h (by omega)
  delta_ne h1 h2 := natDelta_ne_adj m _ _ _ h1 h2 (by omega)
  delta_max h1 h2 := natDelta_max_triple m _ _ _ h1 h2 (by omega)

/-! ## Chiral-Split Polychromatic 3-Coloring -/

/-- Asymmetric chiral 3-coloring on pairs of jump indices:
    `baseColor` codes `0 = E_1`, `1 = F_+`, `2 = F_-`.
    Output codes `0 = C_1`, `1 = C_2`, `2 = C_3`. -/
def chiralColor (baseColor : Nat → Nat → Fin 3) (a b : Nat) : Fin 3 :=
  let c := baseColor a b
  if a < b then
    if c = 1 then 2 else 0
  else if b < a then
    if c = 2 then 2 else 1
  else 0

/-- 3-uniform hypergraph color induced by `SteppingMetric` and symmetric `baseColor`
    on any strictly ordered triple `x < y < z`. -/
def stepColor {m : Nat} (SM : SteppingMetric m) (baseColor : Nat → Nat → Fin 3)
    (x y z : SM.V) : Fin 3 :=
  chiralColor baseColor (SM.delta x y) (SM.delta y z)

theorem chiralColor_zero_eq {baseColor : Nat → Nat → Fin 3} {a b : Nat}
    (hne : a ≠ b) (hc : chiralColor baseColor a b = 0) :
    a < b ∧ (baseColor a b = 0 ∨ baseColor a b = 2) := by
  simp only [chiralColor] at hc
  by_cases hab : a < b
  · simp only [hab, ↓reduceIte] at hc
    by_cases h1 : baseColor a b = 1
    · simp only [h1, ↓reduceIte] at hc
      cases hc
    · have h02 : baseColor a b = 0 ∨ baseColor a b = 2 := by
        match hbc : baseColor a b with
        | ⟨0, _⟩ => left; rfl
        | ⟨1, _⟩ => exfalso; exact h1 hbc
        | ⟨2, _⟩ => right; rfl
      exact ⟨hab, h02⟩
  · have hba : b < a := by omega
    simp only [hab, hba, ↓reduceIte] at hc
    by_cases h2 : baseColor a b = 2 <;> simp only [h2, ↓reduceIte] at hc <;> cases hc

theorem chiralColor_one_eq {baseColor : Nat → Nat → Fin 3} {a b : Nat}
    (hne : a ≠ b) (hc : chiralColor baseColor a b = 1) :
    b < a ∧ (baseColor a b = 0 ∨ baseColor a b = 1) := by
  simp only [chiralColor] at hc
  by_cases hab : a < b
  · simp only [hab, ↓reduceIte] at hc
    by_cases h1 : baseColor a b = 1 <;> simp only [h1, ↓reduceIte] at hc <;> cases hc
  · have hba : b < a := by omega
    simp only [hab, hba, ↓reduceIte] at hc
    by_cases h2 : baseColor a b = 2
    · simp only [h2, ↓reduceIte] at hc
      cases hc
    · have h01 : baseColor a b = 0 ∨ baseColor a b = 1 := by
        match hbc : baseColor a b with
        | ⟨0, _⟩ => left; rfl
        | ⟨1, _⟩ => right; rfl
        | ⟨2, _⟩ => exfalso; exact h2 hbc
      exact ⟨hba, h01⟩

theorem chiralColor_two_eq {baseColor : Nat → Nat → Fin 3} {a b : Nat}
    (hc : chiralColor baseColor a b = 2) :
    (a < b ∧ baseColor a b = 1) ∨ (b < a ∧ baseColor a b = 2) := by
  simp only [chiralColor] at hc
  by_cases hab : a < b
  · simp only [hab, ↓reduceIte] at hc
    by_cases h1 : baseColor a b = 1
    · exact Or.inl ⟨hab, h1⟩
    · simp only [h1, ↓reduceIte] at hc
      cases hc
  · by_cases hba : b < a
    · simp only [hab, hba, ↓reduceIte] at hc
      by_cases h2 : baseColor a b = 2
      · exact Or.inr ⟨hba, h2⟩
      · simp only [h2, ↓reduceIte] at hc
        cases hc
    · simp only [hab, hba, ↓reduceIte] at hc
      cases hc

/-! ## Interval Jumps, Maximum, and Unique Argmax -/

/-- Jump coordinate between consecutive vertices `f u` and `f (u + 1)`. -/
def jump {m : Nat} (SM : SteppingMetric m) (f : Nat → SM.V) (u : Nat) : Nat :=
  SM.delta (f u) (f (u + 1))

/-- Maximum of `g` on `[L, L + d]` (`d + 1` points). -/
def intervalMax (g : Nat → Nat) : Nat → Nat → Nat
  | L, 0 => g L
  | L, d + 1 => Nat.max (g L) (intervalMax g (L + 1) d)

/-- Leftmost maximizing index of `g` on `[L, L + d]`. -/
def argmaxInterval (g : Nat → Nat) : Nat → Nat → Nat
  | L, 0 => L
  | L, d + 1 =>
    if g L ≥ intervalMax g (L + 1) d then L else argmaxInterval g (L + 1) d

theorem le_intervalMax (g : Nat → Nat) :
    ∀ (d L u : Nat), L ≤ u → u ≤ L + d → g u ≤ intervalMax g L d
  | 0, L, u, h1, h2 => by
    have heq : u = L := by omega
    subst heq
    simp [intervalMax]
  | d + 1, L, u, h1, h2 => by
    simp only [intervalMax]
    by_cases hu : u = L
    · subst hu
      exact Nat.le_max_left _ _
    · have hih := le_intervalMax g d (L + 1) u (by omega) (by omega)
      exact Nat.le_trans hih (Nat.le_max_right _ _)

theorem intervalMax_mono_subinterval (g : Nat → Nat) (L1 d1 L2 d2 : Nat)
    (hL : L2 ≤ L1) (hR : L1 + d1 ≤ L2 + d2) :
    intervalMax g L1 d1 ≤ intervalMax g L2 d2 := by
  induction d1 generalizing L1 with
  | zero =>
    simp only [intervalMax]
    exact le_intervalMax g d2 L2 L1 hL (by omega)
  | succ d1 ih =>
    simp only [intervalMax]
    have h1 := le_intervalMax g d2 L2 L1 hL (by omega)
    have h2 := ih (L1 + 1) (by omega) (by omega)
    exact Nat.max_le.mpr ⟨h1, h2⟩

theorem argmaxInterval_mem (g : Nat → Nat) :
    ∀ (d L : Nat), L ≤ argmaxInterval g L d ∧ argmaxInterval g L d ≤ L + d
  | 0, L => by simp [argmaxInterval]
  | d + 1, L => by
    simp only [argmaxInterval]
    by_cases hc : g L ≥ intervalMax g (L + 1) d
    · simp only [hc, ↓reduceIte]
      omega
    · simp only [hc, ↓reduceIte]
      have ih := argmaxInterval_mem g d (L + 1)
      omega

theorem argmaxInterval_eq_max (g : Nat → Nat) :
    ∀ (d L : Nat), g (argmaxInterval g L d) = intervalMax g L d
  | 0, L => by simp [argmaxInterval, intervalMax]
  | d + 1, L => by
    simp only [argmaxInterval, intervalMax]
    by_cases hc : g L ≥ intervalMax g (L + 1) d
    · simp only [hc, ↓reduceIte]
      exact (Nat.max_eq_left hc).symm
    · simp only [hc, ↓reduceIte]
      have ih := argmaxInterval_eq_max g d (L + 1)
      rw [ih]
      exact (Nat.max_eq_right (by omega)).symm

theorem delta_eq_intervalMax {m : Nat} (SM : SteppingMetric m)
    {k : Nat} (f : Nat → SM.V) (hf : ∀ i j, i < j → j ≤ k → SM.lt (f i) (f j)) :
    ∀ (d L : Nat), L + d + 1 ≤ k →
      SM.delta (f L) (f (L + d + 1)) = intervalMax (jump SM f) L d
  | 0, L, hbound => by
    simp [intervalMax, jump]
  | d + 1, L, hbound => by
    have h1 : SM.lt (f L) (f (L + 1)) := hf L (L + 1) (by omega) (by omega)
    have h2 : SM.lt (f (L + 1)) (f (L + (d + 1) + 1)) :=
      hf (L + 1) (L + (d + 1) + 1) (by omega) (by omega)
    have hmax := SM.delta_max h1 h2
    have hih := delta_eq_intervalMax SM f hf d (L + 1) (by omega)
    have h_eq : L + (d + 1) + 1 = (L + 1) + d + 1 := by omega
    rw [hmax]
    have hih' : SM.delta (f (L + 1)) (f (L + (d + 1) + 1)) =
        intervalMax (jump SM f) (L + 1) d := by
      rw [h_eq]
      exact hih
    rw [hih']
    rfl

/-- Strict uniqueness of the maximizing jump index on `[L, L + d]` for any strictly increasing
    tuple `f : [0..k] → SM.V`. -/
theorem argmaxJump_unique {m : Nat} (SM : SteppingMetric m)
    {k : Nat} (f : Nat → SM.V) (hf : ∀ i j, i < j → j ≤ k → SM.lt (f i) (f j))
    (L d : Nat) (hbound : L + d + 1 ≤ k) :
    let p := argmaxInterval (jump SM f) L d
    L ≤ p ∧ p ≤ L + d ∧ jump SM f p = intervalMax (jump SM f) L d ∧
      ∀ u, L ≤ u → u ≤ L + d → u ≠ p → jump SM f u < jump SM f p := by
  intro p
  have hp_mem := argmaxInterval_mem (jump SM f) d L
  have hp_eq : jump SM f p = intervalMax (jump SM f) L d :=
    argmaxInterval_eq_max (jump SM f) d L
  refine ⟨hp_mem.1, hp_mem.2, hp_eq, ?_⟩
  intro u hu1 hu2 hne
  have hle : jump SM f u ≤ jump SM f p := by
    rw [hp_eq]
    exact le_intervalMax (jump SM f) d L u hu1 hu2
  by_cases hlt : jump SM f u < jump SM f p
  · exact hlt
  · exfalso
    have heq : jump SM f u = jump SM f p := by omega
    by_cases hup : u < p
    · obtain ⟨e, hp_sub⟩ := (⟨p - u - 1, by omega⟩ : ∃ e, p = u + e + 1)
      have h_pe_bound : u + e + 1 ≤ L + d := by rw [← hp_sub]; exact hp_mem.2
      have h_eq_u : jump SM f u = jump SM f (u + e + 1) := by rw [← hp_sub]; exact heq
      have hd : SM.delta (f u) (f (u + e + 1)) = intervalMax (jump SM f) u e :=
        delta_eq_intervalMax SM f hf e u (by omega)
      have hle1 : jump SM f u ≤ intervalMax (jump SM f) u e :=
        le_intervalMax (jump SM f) e u u (by omega) (by omega)
      have hle2 : intervalMax (jump SM f) u e ≤ intervalMax (jump SM f) L d :=
        intervalMax_mono_subinterval (jump SM f) u e L d hu1 (by omega)
      have hdeq : SM.delta (f u) (f (u + e + 1)) = jump SM f (u + e + 1) := by
        rw [hd]
        omega
      have h1 : SM.lt (f u) (f (u + e + 1)) := hf u (u + e + 1) (by omega) (by omega)
      have h2 : SM.lt (f (u + e + 1)) (f (u + e + 1 + 1)) :=
        hf (u + e + 1) (u + e + 1 + 1) (by omega) (by omega)
      exact SM.delta_ne h1 h2 hdeq
    · have hpu : p < u := by omega
      obtain ⟨e, hu_sub⟩ := (⟨u - p - 1, by omega⟩ : ∃ e, u = p + e + 1)
      have h_pe_bound : p + e + 1 ≤ L + d := by rw [← hu_sub]; exact hu2
      have h_eq_p : jump SM f p = jump SM f (p + e + 1) := by rw [← hu_sub]; exact heq.symm
      have hd : SM.delta (f p) (f (p + e + 1)) = intervalMax (jump SM f) p e :=
        delta_eq_intervalMax SM f hf e p (by omega)
      have hle1 : jump SM f p ≤ intervalMax (jump SM f) p e :=
        le_intervalMax (jump SM f) e p p (by omega) (by omega)
      have hle2 : intervalMax (jump SM f) p e ≤ intervalMax (jump SM f) L d :=
        intervalMax_mono_subinterval (jump SM f) p e L d hp_mem.1 (by omega)
      have hdeq : SM.delta (f p) (f (p + e + 1)) = jump SM f (p + e + 1) := by
        rw [hd]
        omega
      have h1 : SM.lt (f p) (f (p + e + 1)) := hf p (p + e + 1) (by omega) (by omega)
      have h2 : SM.lt (f (p + e + 1)) (f (p + e + 1 + 1)) :=
        hf (p + e + 1) (p + e + 1 + 1) (by omega) (by omega)
      exact SM.delta_ne h1 h2 hdeq

theorem delta_eq_jump_max_at {m : Nat} (SM : SteppingMetric m)
    {k : Nat} (f : Nat → SM.V) (hf : ∀ i j, i < j → j ≤ k → SM.lt (f i) (f j))
    (L R p : Nat) (hLp : L ≤ p) (hpR : p ≤ R) (hRk : R + 1 ≤ k)
    (hmax : ∀ u, L ≤ u → u ≤ R → jump SM f u ≤ jump SM f p) :
    SM.delta (f L) (f (R + 1)) = jump SM f p := by
  have hR_eq : R + 1 = L + (R - L) + 1 := by omega
  rw [hR_eq]
  rw [delta_eq_intervalMax SM f hf (R - L) L (by omega)]
  have h1 : jump SM f p ≤ intervalMax (jump SM f) L (R - L) :=
    le_intervalMax (jump SM f) (R - L) L p hLp (by omega)
  have h_all : ∀ d' L', L ≤ L' → L' + d' ≤ R →
      intervalMax (jump SM f) L' d' ≤ jump SM f p := by
    intro d'
    induction d' with
    | zero =>
      intro L' h1' h2'
      simp only [intervalMax]
      exact hmax L' h1' (by omega)
    | succ d' ih =>
      intro L' h1' h2'
      simp only [intervalMax]
      have ha := hmax L' h1' (by omega)
      have hb := ih (L' + 1) (by omega) (by omega)
      exact Nat.max_le.mpr ⟨ha, hb⟩
  have h2 : intervalMax (jump SM f) L (R - L) ≤ jump SM f p :=
    h_all (R - L) L (by omega) (by omega)
  omega

/-! ## `C_1` Monotone Clique and `C_2` Antitone Clique Theorems -/

theorem c1_step_lt {m : Nat} (SM : SteppingMetric m) (baseColor : Nat → Nat → Fin 3)
    {k : Nat} (f : Nat → SM.V) (hf : ∀ i j, i < j → j ≤ k → SM.lt (f i) (f j))
    (hc1 : ∀ i j t, i < j → j < t → t ≤ k → stepColor SM baseColor (f i) (f j) (f t) = 0) :
    ∀ u, u + 2 ≤ k → jump SM f u < jump SM f (u + 1) := by
  intro u hu
  have h1 := hf u (u + 1) (by omega) (by omega)
  have h2 := hf (u + 1) (u + 2) (by omega) (by omega)
  have hne : SM.delta (f u) (f (u + 1)) ≠ SM.delta (f (u + 1)) (f (u + 2)) := SM.delta_ne h1 h2
  have hstep := hc1 u (u + 1) (u + 2) (by omega) (by omega) hu
  simp only [stepColor] at hstep
  exact (chiralColor_zero_eq hne hstep).1

theorem strict_mono_of_step {g : Nat → Nat} {k : Nat}
    (hstep : ∀ u, u + 1 ≤ k → g u < g (u + 1)) :
    ∀ i j, i < j → j ≤ k → g i < g j := by
  intro i j hij hj
  have hd : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
  obtain ⟨d, rfl⟩ := hd
  induction d with
  | zero => exact hstep i (by omega)
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := hstep (i + d + 1) (by omega)
    rw [show i + (d + 1) + 1 = i + d + 1 + 1 by omega]
    omega

theorem c2_step_gt {m : Nat} (SM : SteppingMetric m) (baseColor : Nat → Nat → Fin 3)
    {k : Nat} (f : Nat → SM.V) (hf : ∀ i j, i < j → j ≤ k → SM.lt (f i) (f j))
    (hc2 : ∀ i j t, i < j → j < t → t ≤ k → stepColor SM baseColor (f i) (f j) (f t) = 1) :
    ∀ u, u + 2 ≤ k → jump SM f (u + 1) < jump SM f u := by
  intro u hu
  have h1 := hf u (u + 1) (by omega) (by omega)
  have h2 := hf (u + 1) (u + 2) (by omega) (by omega)
  have hne : SM.delta (f u) (f (u + 1)) ≠ SM.delta (f (u + 1)) (f (u + 2)) := SM.delta_ne h1 h2
  have hstep := hc2 u (u + 1) (u + 2) (by omega) (by omega) hu
  simp only [stepColor] at hstep
  exact (chiralColor_one_eq hne hstep).1

theorem strict_anti_of_step {g : Nat → Nat} {k : Nat}
    (hstep : ∀ u, u + 1 ≤ k → g (u + 1) < g u) :
    ∀ i j, i < j → j ≤ k → g j < g i := by
  intro i j hij hj
  have hd : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
  obtain ⟨d, rfl⟩ := hd
  induction d with
  | zero => exact hstep i (by omega)
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := hstep (i + d + 1) (by omega)
    rw [show i + (d + 1) + 1 = i + d + 1 + 1 by omega]
    omega

/-- `C_1`-monochromatic `n`-tuple `f_0 < ... < f_{n-1}` yields a strictly increasing
    `(n-1)`-clique in `E_1 ∪ F_-` (`baseColor ∈ {0, 2}`). -/
theorem c1_forces_monotone_clique {m : Nat} (SM : SteppingMetric m)
    (baseColor : Nat → Nat → Fin 3) {k : Nat} (f : Nat → SM.V)
    (hf : ∀ i j, i < j → j ≤ k → SM.lt (f i) (f j))
    (hc1 : ∀ i j t, i < j → j < t → t ≤ k → stepColor SM baseColor (f i) (f j) (f t) = 0) :
    (∀ i, i + 1 ≤ k → jump SM f i < m) ∧
    (∀ i j, i < j → j + 1 ≤ k →
      jump SM f i < jump SM f j ∧
      (baseColor (jump SM f i) (jump SM f j) = 0 ∨
       baseColor (jump SM f i) (jump SM f j) = 2)) := by
  have hk_step : ∀ u, u + 1 ≤ k - 1 → jump SM f u < jump SM f (u + 1) := by
    intro u hu
    exact c1_step_lt SM baseColor f hf hc1 u (by omega)
  have hmono : ∀ i j, i < j → j + 1 ≤ k → jump SM f i < jump SM f j := by
    intro i j hij hj
    exact strict_mono_of_step hk_step i j hij (by omega)
  constructor
  · intro i hi
    exact SM.delta_bound (hf i (i + 1) (by omega) hi)
  · intro i j hij hj
    have hlt := hmono i j hij hj
    refine ⟨hlt, ?_⟩
    have htriple := hc1 i (i + 1) (j + 1) (by omega) (by omega) hj
    simp only [stepColor] at htriple
    have hd_right : SM.delta (f (i + 1)) (f (j + 1)) = jump SM f j := by
      apply delta_eq_jump_max_at SM f hf (i + 1) j j (by omega) (by omega) hj
      intro u hu1 hu2
      by_cases huj : u = j
      · subst huj; exact Nat.le_refl _
      · exact Nat.le_of_lt (hmono u j (by omega) hj)
    change chiralColor baseColor (jump SM f i) (SM.delta (f (i + 1)) (f (j + 1))) = 0 at htriple
    rw [hd_right] at htriple
    exact (chiralColor_zero_eq (by omega) htriple).2

/-- `C_2`-monochromatic `n`-tuple `f_0 < ... < f_{n-1}` yields a strictly decreasing
    `(n-1)`-clique in `E_1 ∪ F_+` (`baseColor ∈ {0, 1}`). -/
theorem c2_forces_antitone_clique {m : Nat} (SM : SteppingMetric m)
    (baseColor : Nat → Nat → Fin 3) {k : Nat} (f : Nat → SM.V)
    (hf : ∀ i j, i < j → j ≤ k → SM.lt (f i) (f j))
    (hc2 : ∀ i j t, i < j → j < t → t ≤ k → stepColor SM baseColor (f i) (f j) (f t) = 1) :
    (∀ i, i + 1 ≤ k → jump SM f i < m) ∧
    (∀ i j, i < j → j + 1 ≤ k →
      jump SM f j < jump SM f i ∧
      (baseColor (jump SM f i) (jump SM f j) = 0 ∨
       baseColor (jump SM f i) (jump SM f j) = 1)) := by
  have hk_step : ∀ u, u + 1 ≤ k - 1 → jump SM f (u + 1) < jump SM f u := by
    intro u hu
    exact c2_step_gt SM baseColor f hf hc2 u (by omega)
  have hanti : ∀ i j, i < j → j + 1 ≤ k → jump SM f j < jump SM f i := by
    intro i j hij hj
    exact strict_anti_of_step hk_step i j hij (by omega)
  constructor
  · intro i hi
    exact SM.delta_bound (hf i (i + 1) (by omega) hi)
  · intro i j hij hj
    have hgt := hanti i j hij hj
    refine ⟨hgt, ?_⟩
    have htriple := hc2 i j (j + 1) hij (by omega) hj
    simp only [stepColor] at htriple
    have hd_left : SM.delta (f i) (f j) = jump SM f i := by
      have hj_eq : j = (j - 1) + 1 := by omega
      rw [hj_eq]
      apply delta_eq_jump_max_at SM f hf i (j - 1) i (by omega) (by omega) (by omega)
      intro u hu1 hu2
      by_cases hui : u = i
      · subst hui; exact Nat.le_refl _
      · exact Nat.le_of_lt (hanti i u (by omega) (by omega))
    change chiralColor baseColor (SM.delta (f i) (f j)) (jump SM f j) = 1 at htriple
    rw [hd_left] at htriple
    exact (chiralColor_one_eq (by omega) htriple).2

/-! ## `C_3` Distinct Jumps and Max-Cartesian Tree Theorem -/

/-- Any `C_3`-monochromatic `s`-tuple (`s = k + 1`) has pairwise distinct jumps
    `δ_0, ..., δ_{k-1}`. -/
theorem c3_forces_distinct_jumps {m : Nat} (SM : SteppingMetric m)
    (baseColor : Nat → Nat → Fin 3)
    (base_symm : ∀ u v, baseColor u v = baseColor v u)
    {k : Nat} (f : Nat → SM.V)
    (hf : ∀ i j, i < j → j ≤ k → SM.lt (f i) (f j))
    (hc3 : ∀ i j t, i < j → j < t → t ≤ k → stepColor SM baseColor (f i) (f j) (f t) = 2) :
    ∀ a b, a < b → b + 1 ≤ k → jump SM f a ≠ jump SM f b := by
  intro a b hab hb heq
  obtain ⟨hpa, hpb, _, hstrict⟩ := argmaxJump_unique SM f hf a (b - a) (by omega)
  have hp_not_a : argmaxInterval (jump SM f) a (b - a) ≠ a := by
    intro hpa_eq
    have hb_lt := hstrict b (by omega) (by omega) (by omega)
    rw [hpa_eq] at hb_lt
    omega
  have hp_not_b : argmaxInterval (jump SM f) a (b - a) ≠ b := by
    intro hpb_eq
    have ha_lt := hstrict a (by omega) (by omega) (by omega)
    rw [hpb_eq] at ha_lt
    omega
  let p := argmaxInterval (jump SM f) a (b - a)
  change a ≤ p at hpa
  change p ≤ a + (b - a) at hpb
  have hap : a < p := by change a < argmaxInterval (jump SM f) a (b - a); omega
  have hpb_lt : p < b := by change argmaxInterval (jump SM f) a (b - a) < b; omega
  have hlt_a_p : jump SM f a < jump SM f p := hstrict a (by omega) (by omega) (fun h => hp_not_a h.symm)
  have hlt_b_p : jump SM f b < jump SM f p := hstrict b (by omega) (by omega) (fun h => hp_not_b h.symm)
  have ht1 := hc3 a (a + 1) (p + 1) (by omega) (by omega) (by omega)
  simp only [stepColor] at ht1
  have hd1 : SM.delta (f (a + 1)) (f (p + 1)) = jump SM f p := by
    apply delta_eq_jump_max_at SM f hf (a + 1) p p (by omega) (by omega) (by omega)
    intro u hu1 hu2
    by_cases hup : u = p
    · subst hup; exact Nat.le_refl _
    · exact Nat.le_of_lt (hstrict u (by omega) (by omega) hup)
  change chiralColor baseColor (jump SM f a) (SM.delta (f (a + 1)) (f (p + 1))) = 2 at ht1
  rw [hd1] at ht1
  have hbc1 : baseColor (jump SM f a) (jump SM f p) = 1 := by
    rcases chiralColor_two_eq ht1 with ⟨_, hres⟩ | ⟨hgt, _⟩
    · exact hres
    · exfalso; exact Nat.lt_asymm hlt_a_p hgt
  have ht2 := hc3 p b (b + 1) hpb_lt (by omega) hb
  simp only [stepColor] at ht2
  have hd2 : SM.delta (f p) (f b) = jump SM f p := by
    have hb_eq : b = (b - 1) + 1 := by omega
    rw [hb_eq]
    apply delta_eq_jump_max_at SM f hf p (b - 1) p (by omega) (by omega) (by omega)
    intro u hu1 hu2
    by_cases hup : u = p
    · subst hup; exact Nat.le_refl _
    · exact Nat.le_of_lt (hstrict u (by omega) (by omega) hup)
  change chiralColor baseColor (SM.delta (f p) (f b)) (jump SM f b) = 2 at ht2
  rw [hd2] at ht2
  have hbc2 : baseColor (jump SM f p) (jump SM f b) = 2 := by
    rcases chiralColor_two_eq ht2 with ⟨hlt, _⟩ | ⟨_, hres⟩
    · exfalso; exact Nat.lt_asymm hlt_b_p hlt
    · exact hres
  rw [heq, base_symm (jump SM f b) (jump SM f p)] at hbc1
  omega

/-- Recursive range `L, L + 1, ..., L + count - 1`. -/
def natRange : Nat → Nat → List Nat
  | _, 0 => []
  | L, count + 1 => L :: natRange (L + 1) count

theorem mem_natRange {x L count : Nat} :
    x ∈ natRange L count ↔ L ≤ x ∧ x < L + count := by
  induction count generalizing L with
  | zero =>
    simp only [natRange, List.not_mem_nil]
    constructor
    · intro h; exact False.elim h
    · intro h; omega
  | succ count ih =>
    simp only [natRange, List.mem_cons, ih]
    omega

theorem natRange_length (L count : Nat) : (natRange L count).length = count := by
  induction count generalizing L with
  | zero => rfl
  | succ count ih => simp [natRange, ih]

/-- Pairwise distinct elements in a list (Pure-`Init` without Mathlib `Nodup` simp lemmas). -/
def AllDistinct {α : Type} : List α → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x ≠ y) ∧ AllDistinct xs

theorem allDistinct_append {α : Type} {xs ys : List α}
    (hx : AllDistinct xs) (hy : AllDistinct ys)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ ys, x ≠ y) :
    AllDistinct (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    simp only [List.cons_append, AllDistinct]
    refine ⟨?_, ih hx.2 (fun z hz w hw => hdisj z (List.mem_cons_of_mem x hz) w hw)⟩
    intro w hw
    simp only [List.mem_append] at hw
    rcases hw with hw1 | hw2
    · exact hx.1 w hw1
    · exact hdisj x (List.mem_cons.mpr (Or.inl rfl)) w hw2

theorem allDistinct_natRange (L count : Nat) : AllDistinct (natRange L count) := by
  induction count generalizing L with
  | zero => exact trivial
  | succ count ih =>
    simp only [natRange, AllDistinct]
    refine ⟨?_, ih (L + 1)⟩
    intro y hy
    rw [mem_natRange] at hy
    omega

theorem allDistinct_map {α β : Type} {xs : List α} (g : α → β)
    (hx : AllDistinct xs)
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, g x = g y → x = y) :
    AllDistinct (xs.map g) := by
  induction xs with
  | nil => exact trivial
  | cons x xs ih =>
    simp only [List.map_cons, AllDistinct]
    refine ⟨?_, ?_⟩
    · intro b hb heq
      simp only [List.mem_map] at hb
      obtain ⟨y, hy, rfl⟩ := hb
      have hxy := hinj x (List.mem_cons.mpr (Or.inl rfl)) y (List.mem_cons_of_mem x hy) heq
      exact hx.1 y hy hxy
    · exact ih hx.2 (fun a ha b hb => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))

/-- Fuel-indexed Max-Cartesian binary tree and ancestor-descendant pair list `(child, anc)`
    on the non-empty interval `[L, L + d]` (`d + 1 ≤ fuel`). -/
def buildCartesianAux {m : Nat} (SM : SteppingMetric m) (f : Nat → SM.V) :
    Nat → Nat → Nat → (BinTree × List (Nat × Nat))
  | 0, _, _ => (BinTree.leaf, [])
  | fuel + 1, L, d =>
    let p := argmaxInterval (jump SM f) L d
    let leftRes :=
      if L < p then buildCartesianAux SM f fuel L (p - L - 1) else (BinTree.leaf, [])
    let rightRes :=
      if p < L + d then buildCartesianAux SM f fuel (p + 1) (L + d - p - 1) else (BinTree.leaf, [])
    let directLeft := (natRange L (p - L)).map (fun j => (j, p))
    let directRight := (natRange (p + 1) (L + d - p)).map (fun j => (j, p))
    (BinTree.node leftRes.1 rightRes.1,
      directLeft ++ directRight ++ leftRes.2 ++ rightRes.2)

theorem buildCartesianAux_size_ipl {m : Nat} (SM : SteppingMetric m) (f : Nat → SM.V) :
    ∀ (fuel L d : Nat), d + 1 ≤ fuel →
      let res := buildCartesianAux SM f fuel L d
      res.1.size = d + 1 ∧ res.2.length = res.1.ipl
  | 0, _, d, hbound => by omega
  | fuel + 1, L, d, hbound => by
    simp only [buildCartesianAux]
    have hp := argmaxInterval_mem (jump SM f) d L
    by_cases hL : L < argmaxInterval (jump SM f) L d
    · by_cases hR : argmaxInterval (jump SM f) L d < L + d
      · have ihL := buildCartesianAux_size_ipl SM f fuel L
          (argmaxInterval (jump SM f) L d - L - 1) (by omega)
        have ihR := buildCartesianAux_size_ipl SM f fuel
          (argmaxInterval (jump SM f) L d + 1) (L + d - argmaxInterval (jump SM f) L d - 1)
          (by omega)
        simp only [hL, hR, ↓reduceIte, BinTree.size, BinTree.ipl, List.length_append,
          List.length_map, natRange_length] at ihL ihR ⊢
        omega
      · have ihL := buildCartesianAux_size_ipl SM f fuel L
          (argmaxInterval (jump SM f) L d - L - 1) (by omega)
        simp only [hL, hR, ↓reduceIte, BinTree.size, BinTree.ipl, List.length_append,
          List.length_map, natRange_length, List.length_nil] at ihL ⊢
        omega
    · by_cases hR : argmaxInterval (jump SM f) L d < L + d
      · have ihR := buildCartesianAux_size_ipl SM f fuel
          (argmaxInterval (jump SM f) L d + 1) (L + d - argmaxInterval (jump SM f) L d - 1)
          (by omega)
        simp only [hL, hR, ↓reduceIte, BinTree.size, BinTree.ipl, List.length_append,
          List.length_map, natRange_length, List.length_nil] at ihR ⊢
        omega
      · simp only [hL, hR, ↓reduceIte, BinTree.size, BinTree.ipl, List.length_append,
          List.length_map, natRange_length, List.length_nil]
        omega

theorem buildCartesianAux_mem_props {m : Nat} (SM : SteppingMetric m)
    (baseColor : Nat → Nat → Fin 3) (base_symm : ∀ u v, baseColor u v = baseColor v u)
    {k : Nat} (f : Nat → SM.V) (hf : ∀ i j, i < j → j ≤ k → SM.lt (f i) (f j))
    (hc3 : ∀ i j t, i < j → j < t → t ≤ k → stepColor SM baseColor (f i) (f j) (f t) = 2) :
    ∀ (fuel L d : Nat), d + 1 ≤ fuel → L + d + 1 ≤ k →
      let res := buildCartesianAux SM f fuel L d
      AllDistinct res.2 ∧
      ∀ e ∈ res.2,
        L ≤ e.1 ∧ e.1 ≤ L + d ∧ L ≤ e.2 ∧ e.2 ≤ L + d ∧ e.1 ≠ e.2 ∧
        jump SM f e.1 < jump SM f e.2 ∧
        ((e.1 < e.2 ∧ baseColor (jump SM f e.1) (jump SM f e.2) = 1) ∨
         (e.2 < e.1 ∧ baseColor (jump SM f e.2) (jump SM f e.1) = 2))
  | 0, _, _, hfuel, _ => by omega
  | fuel + 1, L, d, hfuel, hbound => by
    simp only [buildCartesianAux]
    let p := argmaxInterval (jump SM f) L d
    obtain ⟨hpL, hpR, _, hpStrict⟩ := argmaxJump_unique SM f hf L d hbound
    change L ≤ p at hpL
    change p ≤ L + d at hpR
    have hdirectLeft :
        AllDistinct ((natRange L (p - L)).map (fun j => (j, p))) ∧
        ∀ e ∈ (natRange L (p - L)).map (fun j => (j, p)),
          L ≤ e.1 ∧ e.1 < p ∧ e.2 = p ∧
          jump SM f e.1 < jump SM f e.2 ∧
          ((e.1 < e.2 ∧ baseColor (jump SM f e.1) (jump SM f e.2) = 1) ∨
           (e.2 < e.1 ∧ baseColor (jump SM f e.2) (jump SM f e.1) = 2)) := by
      constructor
      · apply allDistinct_map _ (allDistinct_natRange L (p - L))
        intro x _ y _ hxy
        cases hxy
        rfl
      · intro e he
        simp only [List.mem_map, mem_natRange] at he
        obtain ⟨j, ⟨hj1, hj2⟩, rfl⟩ := he
        have hjp : j < p := by omega
        have hlt : jump SM f j < jump SM f p := hpStrict j hj1 (by omega) (by omega)
        have ht := hc3 j (j + 1) (p + 1) (by omega) (by omega) (by omega)
        simp only [stepColor] at ht
        have hd_right : SM.delta (f (j + 1)) (f (p + 1)) = jump SM f p := by
          apply delta_eq_jump_max_at SM f hf (j + 1) p p (by omega) (by omega) (by omega)
          intro u hu1 hu2
          by_cases hup : u = p
          · subst hup; exact Nat.le_refl _
          · exact Nat.le_of_lt (hpStrict u (by omega) (by omega) hup)
        change chiralColor baseColor (jump SM f j) (SM.delta (f (j + 1)) (f (p + 1))) = 2 at ht
        rw [hd_right] at ht
        have hbc1 : baseColor (jump SM f j) (jump SM f p) = 1 := by
          rcases chiralColor_two_eq ht with ⟨_, hres⟩ | ⟨hgt, _⟩
          · exact hres
          · omega
        exact ⟨hj1, hjp, rfl, hlt, Or.inl ⟨hjp, hbc1⟩⟩
    have hdirectRight :
        AllDistinct ((natRange (p + 1) (L + d - p)).map (fun j => (j, p))) ∧
        ∀ e ∈ (natRange (p + 1) (L + d - p)).map (fun j => (j, p)),
          p < e.1 ∧ e.1 ≤ L + d ∧ e.2 = p ∧
          jump SM f e.1 < jump SM f e.2 ∧
          ((e.1 < e.2 ∧ baseColor (jump SM f e.1) (jump SM f e.2) = 1) ∨
           (e.2 < e.1 ∧ baseColor (jump SM f e.2) (jump SM f e.1) = 2)) := by
      constructor
      · apply allDistinct_map _ (allDistinct_natRange (p + 1) (L + d - p))
        intro x _ y _ hxy
        cases hxy
        rfl
      · intro e he
        simp only [List.mem_map, mem_natRange] at he
        obtain ⟨j, ⟨hj1, hj2⟩, rfl⟩ := he
        have hpj : p < j := by omega
        have hjR : j ≤ L + d := by omega
        have hlt : jump SM f j < jump SM f p := hpStrict j (by omega) hjR (by omega)
        have ht := hc3 p j (j + 1) hpj (by omega) (by omega)
        simp only [stepColor] at ht
        have hd_left : SM.delta (f p) (f j) = jump SM f p := by
          have hj_eq : j = (j - 1) + 1 := by omega
          rw [hj_eq]
          apply delta_eq_jump_max_at SM f hf p (j - 1) p (by omega) (by omega) (by omega)
          intro u hu1 hu2
          by_cases hup : u = p
          · subst hup; exact Nat.le_refl _
          · exact Nat.le_of_lt (hpStrict u (by omega) (by omega) hup)
        change chiralColor baseColor (SM.delta (f p) (f j)) (jump SM f j) = 2 at ht
        rw [hd_left] at ht
        have hbc2 : baseColor (jump SM f p) (jump SM f j) = 2 := by
          rcases chiralColor_two_eq ht with ⟨hlt', _⟩ | ⟨_, hres⟩
          · omega
          · exact hres
        exact ⟨hpj, hjR, rfl, hlt, Or.inr ⟨hpj, hbc2⟩⟩
    have hLres :
        AllDistinct (if L < p then buildCartesianAux SM f fuel L (p - L - 1) else (BinTree.leaf, [])).2 ∧
        ∀ e ∈ (if L < p then buildCartesianAux SM f fuel L (p - L - 1) else (BinTree.leaf, [])).2,
          L ≤ e.1 ∧ e.1 < p ∧ L ≤ e.2 ∧ e.2 < p ∧ e.1 ≠ e.2 ∧
          jump SM f e.1 < jump SM f e.2 ∧
          ((e.1 < e.2 ∧ baseColor (jump SM f e.1) (jump SM f e.2) = 1) ∨
           (e.2 < e.1 ∧ baseColor (jump SM f e.2) (jump SM f e.1) = 2)) := by
      by_cases hL : L < p
      · simp only [hL, ↓reduceIte]
        have ihL := buildCartesianAux_mem_props SM baseColor base_symm f hf hc3
          fuel L (p - L - 1) (by omega) (by omega)
        refine ⟨ihL.1, ?_⟩
        intro e he
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ihL.2 e he
        exact ⟨a1, by omega, a3, by omega, a5, a6, a7⟩
      · simp only [hL, ↓reduceIte]
        exact ⟨trivial, fun _ h => by cases h⟩
    have hRres :
        AllDistinct (if p < L + d then buildCartesianAux SM f fuel (p + 1) (L + d - p - 1) else (BinTree.leaf, [])).2 ∧
        ∀ e ∈ (if p < L + d then buildCartesianAux SM f fuel (p + 1) (L + d - p - 1) else (BinTree.leaf, [])).2,
          p < e.1 ∧ e.1 ≤ L + d ∧ p < e.2 ∧ e.2 ≤ L + d ∧ e.1 ≠ e.2 ∧
          jump SM f e.1 < jump SM f e.2 ∧
          ((e.1 < e.2 ∧ baseColor (jump SM f e.1) (jump SM f e.2) = 1) ∨
           (e.2 < e.1 ∧ baseColor (jump SM f e.2) (jump SM f e.1) = 2)) := by
      by_cases hR : p < L + d
      · simp only [hR, ↓reduceIte]
        have ihR := buildCartesianAux_mem_props SM baseColor base_symm f hf hc3
          fuel (p + 1) (L + d - p - 1) (by omega) (by omega)
        refine ⟨ihR.1, ?_⟩
        intro e he
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ihR.2 e he
        exact ⟨by omega, by omega, by omega, by omega, a5, a6, a7⟩
      · simp only [hR, ↓reduceIte]
        exact ⟨trivial, fun _ h => by cases h⟩
    have hSub : AllDistinct ((if L < p then buildCartesianAux SM f fuel L (p - L - 1) else (BinTree.leaf, [])).2 ++
        (if p < L + d then buildCartesianAux SM f fuel (p + 1) (L + d - p - 1) else (BinTree.leaf, [])).2) := by
      apply allDistinct_append hLres.1 hRres.1
      intro x hx y hy heq
      have hx' := hLres.2 x hx
      have hy' := hRres.2 y hy
      rw [heq] at hx'
      omega
    constructor
    · simp only [List.append_assoc]
      apply allDistinct_append hdirectLeft.1
      · apply allDistinct_append hdirectRight.1 hSub
        intro x hx y hy heq
        have hx' := hdirectRight.2 x hx
        simp only [List.mem_append] at hy
        rcases hy with hy1 | hy2
        · have hy' := hLres.2 y hy1; rw [heq] at hx'; omega
        · have hy' := hRres.2 y hy2; rw [heq] at hx'; omega
      · intro x hx y hy heq
        have hx' := hdirectLeft.2 x hx
        simp only [List.mem_append] at hy
        rcases hy with hy1 | hy2 | hy3
        · have hy' := hdirectRight.2 y hy1; rw [heq] at hx'; omega
        · have hy' := hLres.2 y hy2; rw [heq] at hx'; omega
        · have hy' := hRres.2 y hy3; rw [heq] at hx'; omega
    · intro e he
      simp only [List.mem_append] at he
      rcases he with ((he1 | he2) | he3) | he4
      · obtain ⟨a1, a2, a3, a4, a5⟩ := hdirectLeft.2 e he1
        exact ⟨a1, by omega, by omega, by omega, by omega, a4, a5⟩
      · obtain ⟨a1, a2, a3, a4, a5⟩ := hdirectRight.2 e he2
        exact ⟨by omega, a2, by omega, by omega, by omega, a4, a5⟩
      · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hLres.2 e he3
        exact ⟨a1, by omega, a3, by omega, a5, a6, a7⟩
      · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hRres.2 e he4
        exact ⟨by omega, a2, by omega, a4, a5, a6, a7⟩

/-- Main Chiral `C_3` Max-Cartesian Tree Theorem:
    Any `C_3`-monochromatic `s`-tuple (`s = k + 1`, `k ≥ 1`) produces a list of at least `phi k`
    distinct ordered pairs `(a, b)` of distinct coordinates `< m` (`a = jump j`, `b = jump q`)
    with `a < b` (so unordered pairs `{a, b}` are ALSO pairwise distinct!) such that every pair
    lies in `F_+ ⊔ F_-` (`baseColor a b = 1` when `j < q` and `baseColor a b = 2` when `q < j`). -/
theorem c3_forces_cartesian_tree {m : Nat} (SM : SteppingMetric m)
    (baseColor : Nat → Nat → Fin 3)
    (base_symm : ∀ u v, baseColor u v = baseColor v u)
    {k : Nat} (hk : 1 ≤ k) (f : Nat → SM.V)
    (hf : ∀ i j, i < j → j ≤ k → SM.lt (f i) (f j))
    (hc3 : ∀ i j t, i < j → j < t → t ≤ k → stepColor SM baseColor (f i) (f j) (f t) = 2) :
    ∃ edges : List (Nat × Nat),
      AllDistinct edges ∧
      phi k ≤ edges.length ∧
      ∀ p ∈ edges, p.1 < p.2 ∧ p.1 < m ∧ p.2 < m ∧
        (baseColor p.1 p.2 = 1 ∨ baseColor p.1 p.2 = 2) := by
  let res := buildCartesianAux SM f k 0 (k - 1)
  have hsi := buildCartesianAux_size_ipl SM f k 0 (k - 1) (by omega)
  have hmem := buildCartesianAux_mem_props SM baseColor base_symm f hf hc3
    k 0 (k - 1) (by omega) (by omega)
  have hphi_tree : phi k ≤ res.2.length := by
    have hphi_ipl := BinTree.ipl_ge_phi res.1
    change res.1.size = (k - 1) + 1 ∧ res.2.length = res.1.ipl at hsi
    have hsize : res.1.size = k := by omega
    rw [hsize] at hphi_ipl
    omega
  have hinj_jump := c3_forces_distinct_jumps SM baseColor base_symm f hf hc3
  let jumpPairs := res.2.map (fun e => (jump SM f e.1, jump SM f e.2))
  refine ⟨jumpPairs, ?_, ?_, ?_⟩
  · apply allDistinct_map _ hmem.1
    intro e1 he1 e2 he2 hpair
    obtain ⟨e1_0, e1_L, e1_2, e1_R, _⟩ := hmem.2 e1 he1
    obtain ⟨e2_0, e2_L, e2_2, e2_R, _⟩ := hmem.2 e2 he2
    have hf1 : jump SM f e1.1 = jump SM f e2.1 := congrArg Prod.fst hpair
    have hf2 : jump SM f e1.2 = jump SM f e2.2 := congrArg Prod.snd hpair
    have h1 : e1.1 = e2.1 := by
      by_cases hlt1 : e1.1 < e2.1
      · exact absurd hf1 (hinj_jump e1.1 e2.1 hlt1 (by omega))
      · by_cases hlt2 : e2.1 < e1.1
        · exact absurd hf1.symm (hinj_jump e2.1 e1.1 hlt2 (by omega))
        · omega
    have h2 : e1.2 = e2.2 := by
      by_cases hlt1 : e1.2 < e2.2
      · exact absurd hf2 (hinj_jump e1.2 e2.2 hlt1 (by omega))
      · by_cases hlt2 : e2.2 < e1.2
        · exact absurd hf2.symm (hinj_jump e2.2 e1.2 hlt2 (by omega))
        · omega
    exact Prod.ext h1 h2
  · simp only [jumpPairs, List.length_map]
    exact hphi_tree
  · intro p hp
    simp only [jumpPairs, List.mem_map] at hp
    obtain ⟨e, he, rfl⟩ := hp
    obtain ⟨_, he1, _, he2, _, hlt, hchiral⟩ := hmem.2 e he
    have hb1 : jump SM f e.1 < m := SM.delta_bound (hf e.1 (e.1 + 1) (by omega) (by omega))
    have hb2 : jump SM f e.2 < m := SM.delta_bound (hf e.2 (e.2 + 1) (by omega) (by omega))
    refine ⟨hlt, hb1, hb2, ?_⟩
    rcases hchiral with ⟨_, h1⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · rw [base_symm (jump SM f e.1) (jump SM f e.2)]
      exact Or.inr h2

end GRRamseyBridge
