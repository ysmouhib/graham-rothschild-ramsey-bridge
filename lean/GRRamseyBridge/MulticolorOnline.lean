/-
  GRRamseyBridge.MulticolorOnline
  Pure-kernel Lean 4.35.0 formalization of:
    1. Prefix-tree lattice-path counters `latticeH` and `latticeE` for budget vector
       `a_c = s_c - 3`, with exact recurrences and edge-sum upper bounds,
    2. Canonical valid-word enumeration `validWords` proving `AllDistinct`, exact length
       `latticeH a`, exact count sum `latticeE a c`, and pigeonhole vertex bound,
    3. Weighted integer pigeonhole on `Fin r` and cleared-denominator `r`-simplex
       3-to-2 stepping-down invariance theorem `simplex_stepping_down` with 1-query bonus.
-/

import GRRamseyBridge.Basic
import GRRamseyBridge.ChiralSteppingUp

namespace GRRamseyBridge

/-! ## Vector Budgets, Indexed Sums, and Products -/

/-- Sum of coordinates in a `List Nat`. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Lookup at index `i`, defaulting to `0` out of bounds. -/
def getAt : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => getAt xs i

/-- Decrement coordinate `i` by `1` (truncated). -/
def decAt : List Nat → Nat → List Nat
  | [], _ => []
  | x :: xs, 0 => (x - 1) :: xs
  | x :: xs, i + 1 => x :: decAt xs i

theorem decAt_length (a : List Nat) (i : Nat) : (decAt a i).length = a.length := by
  induction a generalizing i with
  | nil => rfl
  | cons _ xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp [decAt, ih]

theorem getAt_decAt_self (a : List Nat) (i : Nat) :
    getAt (decAt a i) i = getAt a i - 1 := by
  induction a generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem getAt_decAt_ne (a : List Nat) (i j : Nat) (hne : i ≠ j) :
    getAt (decAt a i) j = getAt a j := by
  induction a generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j => rfl
    | succ i =>
      cases j with
      | zero => rfl
      | succ j => exact ih i j (by omega)

theorem listSum_decAt_lt (a : List Nat) (i : Nat) (hi : 1 ≤ getAt a i) :
    listSum (decAt a i) + 1 = listSum a := by
  induction a generalizing i with
  | nil => simp [getAt] at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [getAt] at hi
      simp only [decAt, listSum]
      omega
    | succ i =>
      simp only [getAt] at hi
      simp only [decAt, listSum]
      have hsub := ih i hi
      omega

theorem getAt_eq_zero_of_listSum_zero (a : List Nat) (h : listSum a = 0) (i : Nat) :
    getAt a i = 0 := by
  induction a generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSum] at h
    cases i with
    | zero => simp only [getAt]; omega
    | succ i => exact ih (by omega) i

/-- Finite sum `∑_{i=0}^{n-1} g i`. -/
def sumOverIndices : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, g => sumOverIndices n g + g n

/-- Finite product `∏_{i=0}^{n-1} g i`. -/
def prodOverIndices : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | n + 1, g => prodOverIndices n g * g n

theorem sumOverIndices_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ i < n, f i = g i) : sumOverIndices n f = sumOverIndices n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumOverIndices]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumOverIndices_add (n : Nat) (f g : Nat → Nat) :
    sumOverIndices n (fun i => f i + g i) = sumOverIndices n f + sumOverIndices n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumOverIndices]
    rw [ih]
    omega

theorem sumOverIndices_mul_left (n c : Nat) (f : Nat → Nat) :
    sumOverIndices n (fun i => c * f i) = c * sumOverIndices n f := by
  induction n with
  | zero => simp [sumOverIndices]
  | succ n ih =>
    simp only [sumOverIndices]
    rw [ih, Nat.mul_add]

theorem sumOverIndices_mul_right (n c : Nat) (f : Nat → Nat) :
    sumOverIndices n (fun i => f i * c) = sumOverIndices n f * c := by
  induction n with
  | zero => simp [sumOverIndices]
  | succ n ih =>
    simp only [sumOverIndices]
    rw [ih, Nat.add_mul]

theorem sumOverIndices_le {n : Nat} {f g : Nat → Nat}
    (h : ∀ i < n, f i ≤ g i) : sumOverIndices n f ≤ sumOverIndices n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumOverIndices]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem sumOverIndices_lt_of_forall_lt {n : Nat} (hn : 1 ≤ n) {f g : Nat → Nat}
    (h : ∀ i < n, f i < g i) : sumOverIndices n f < sumOverIndices n g := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumOverIndices]
    by_cases hn0 : n = 0
    · subst hn0
      have h0 := h 0 (by omega)
      simp only [sumOverIndices]
      omega
    · have h1 := ih (by omega) (fun i hi => h i (by omega))
      have h2 := h n (by omega)
      omega

theorem sumOverIndices_point_dec (r : Nat) (f : Nat → Nat) (c : Nat)
    (hc : c < r) (hpos : 1 ≤ f c) :
    sumOverIndices r (fun i => if i = c then f c - 1 else f i) + 1 = sumOverIndices r f := by
  induction r with
  | zero => omega
  | succ r ih =>
    simp only [sumOverIndices]
    by_cases hcr : r = c
    · subst hcr
      simp only [↓reduceIte]
      have hcong : sumOverIndices r (fun i => if i = r then f r - 1 else f i) =
          sumOverIndices r f := by
        apply sumOverIndices_congr
        intro i hi
        simp only [show i ≠ r by omega, ↓reduceIte]
      rw [hcong]
      omega
    · have hne : r ≠ c := hcr
      simp only [hne, ↓reduceIte]
      have hsub := ih (by omega)
      omega

/-- Integer-cleared weighted pigeonhole: if `∑ w_i = D` (`1 ≤ D`) and `∑ cnt_i = S`,
    some color `c < r` satisfies `w c * S ≤ D * cnt c`. -/
theorem weighted_pigeonhole {r D S : Nat} {w cnt : Nat → Nat}
    (hr : 1 ≤ r) (hw : sumOverIndices r w = D) (hcnt : sumOverIndices r cnt = S) :
    ∃ c < r, w c * S ≤ D * cnt c := by
  by_cases hex : ∃ c < r, w c * S ≤ D * cnt c
  · exact hex
  · exfalso
    have hall : ∀ c < r, D * cnt c < w c * S := by
      intro c hc
      by_cases hle : w c * S ≤ D * cnt c
      · exact absurd ⟨c, hc, hle⟩ hex
      · omega
    have hlt := sumOverIndices_lt_of_forall_lt hr hall
    rw [sumOverIndices_mul_left, sumOverIndices_mul_right, hcnt, hw] at hlt
    exact Nat.lt_irrefl (D * S) hlt

theorem prodOverIndices_pos {n : Nat} {g : Nat → Nat}
    (h : ∀ i < n, 1 ≤ g i) : 1 ≤ prodOverIndices n g := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    simp only [prodOverIndices]
    exact Nat.le_trans (by omega : 1 ≤ 1 * 1)
      (Nat.mul_le_mul (ih (fun i hi => h i (by omega))) (h n (by omega)))

theorem prodOverIndices_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ i < n, f i = g i) : prodOverIndices n f = prodOverIndices n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prodOverIndices]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem prodOverIndices_le_pow {n D : Nat} {w rem : Nat → Nat}
    (hle : ∀ i < n, w i ≤ D) :
    prodOverIndices n (fun i => w i ^ rem i) ≤ D ^ sumOverIndices n rem := by
  induction n with
  | zero => simp [prodOverIndices, sumOverIndices]
  | succ n ih =>
    simp only [prodOverIndices, sumOverIndices]
    have ih1 := ih (fun i hi => hle i (by omega))
    have hpow : w n ^ rem n ≤ D ^ rem n := Nat.pow_le_pow_left (hle n (by omega)) (rem n)
    rw [Nat.pow_add]
    exact Nat.mul_le_mul ih1 hpow

theorem prodOverIndices_step_at (r : Nat) (w rem : Nat → Nat) (c : Nat)
    (hc : c < r) (hpos : 1 ≤ rem c) :
    prodOverIndices r (fun i => w i ^ rem i) =
      prodOverIndices r (fun i => w i ^ (if i = c then rem c - 1 else rem i)) * w c := by
  induction r with
  | zero => omega
  | succ r ih =>
    simp only [prodOverIndices]
    by_cases hcr : r = c
    · subst hcr
      simp only [↓reduceIte]
      have hcong : prodOverIndices r (fun i => w i ^ rem i) =
          prodOverIndices r (fun i => w i ^ (if i = r then rem r - 1 else rem i)) := by
        apply prodOverIndices_congr
        intro i hi
        simp only [show i ≠ r by omega, ↓reduceIte]
      have hr_eq : rem r = (rem r - 1) + 1 := by omega
      have hpow : w r ^ rem r = w r ^ (rem r - 1) * w r := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem r ≠ 0)
        simp only [hm, Nat.succ_sub_one, Nat.pow_succ]
      rw [hcong, hpow, Nat.mul_assoc]
    · simp only [hcr, ↓reduceIte]
      rw [ih (by omega), Nat.mul_right_comm]

theorem sumOverIndices_eq_zero {n : Nat} {f : Nat → Nat} (h : ∀ i < n, f i = 0) :
    sumOverIndices n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumOverIndices]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

/-! ## Prefix-Tree Lattice-Path Counters `latticeH` and `latticeE` -/

/-- Fuel-indexed count of valid internal words `w` with `count_c w ≤ a_c` (`∀ c`). -/
def latticeHAux : Nat → List Nat → Nat
  | 0, _ => 1
  | fuel + 1, a =>
    1 + sumOverIndices a.length (fun c =>
      if 1 ≤ getAt a c then latticeHAux fuel (decAt a c) else 0)

theorem latticeHAux_indep_aux (s : Nat) :
    ∀ (fuel : Nat) (a : List Nat), listSum a ≤ s → s ≤ fuel →
      latticeHAux fuel a = latticeHAux s a := by
  induction s with
  | zero =>
    intro fuel a ha _
    have ha0 : listSum a = 0 := by omega
    cases fuel with
    | zero => rfl
    | succ fuel =>
      simp only [latticeHAux]
      have hsum : sumOverIndices a.length (fun c =>
          if 1 ≤ getAt a c then latticeHAux fuel (decAt a c) else 0) = 0 := by
        apply sumOverIndices_eq_zero
        intro c _
        have hc0 := getAt_eq_zero_of_listSum_zero a ha0 c
        simp [hc0]
      rw [hsum]
  | succ s ih =>
    intro fuel a ha hs
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [latticeHAux]
      congr 1
      apply sumOverIndices_congr
      intro c _
      by_cases hc : 1 ≤ getAt a c
      · simp only [hc, ↓reduceIte]
        have hsub : listSum (decAt a c) + 1 = listSum a := listSum_decAt_lt a c hc
        exact ih fuel (decAt a c) (by omega) (by omega)
      · simp only [hc, ↓reduceIte]

theorem latticeHAux_ge_eq (fuel : Nat) (a : List Nat) (h : listSum a ≤ fuel) :
    latticeHAux fuel a = latticeHAux (listSum a) a :=
  latticeHAux_indep_aux (listSum a) fuel a (Nat.le_refl _) h

/-- Number of valid internal prefix words `H(a)` for budget vector `a` (`a_c = s_c - 3`). -/
def latticeH (a : List Nat) : Nat :=
  latticeHAux (listSum a) a

theorem latticeH_eq (a : List Nat) :
    latticeH a = 1 + sumOverIndices a.length (fun c =>
      if 1 ≤ getAt a c then latticeH (decAt a c) else 0) := by
  have h1 : latticeH a = latticeHAux (listSum a + 1) a :=
    (latticeHAux_ge_eq (listSum a + 1) a (by omega)).symm
  rw [h1]
  simp only [latticeHAux]
  congr 1
  apply sumOverIndices_congr
  intro c _
  by_cases hc : 1 ≤ getAt a c
  · simp only [hc, ↓reduceIte]
    have hsub := listSum_decAt_lt a c hc
    exact latticeHAux_ge_eq (listSum a) (decAt a c) (by omega)
  · simp only [hc, ↓reduceIte]

theorem latticeH_zero {a : List Nat} (h : listSum a = 0) : latticeH a = 1 := by
  simp [latticeH, h, latticeHAux]

theorem latticeH_pos (a : List Nat) : 1 ≤ latticeH a := by
  rw [latticeH_eq]
  omega

/-- Fuel-indexed sum of `count_c w` over all valid internal words `w` for budget vector `a`. -/
def latticeEAux : Nat → List Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, a, c =>
    sumOverIndices a.length (fun d =>
      if 1 ≤ getAt a d then
        (if d = c then latticeH (decAt a d) else 0) + latticeEAux fuel (decAt a d) c
      else 0)

theorem latticeEAux_indep_aux (s : Nat) :
    ∀ (fuel : Nat) (a : List Nat) (c : Nat), listSum a ≤ s → s ≤ fuel →
      latticeEAux fuel a c = latticeEAux s a c := by
  induction s with
  | zero =>
    intro fuel a c ha _
    have ha0 : listSum a = 0 := by omega
    cases fuel with
    | zero => rfl
    | succ fuel =>
      simp only [latticeEAux]
      apply sumOverIndices_eq_zero
      intro d _
      have hd0 := getAt_eq_zero_of_listSum_zero a ha0 d
      simp [hd0]
  | succ s ih =>
    intro fuel a c ha hs
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [latticeEAux]
      apply sumOverIndices_congr
      intro d _
      by_cases hd : 1 ≤ getAt a d
      · simp only [hd, ↓reduceIte]
        have hsub := listSum_decAt_lt a d hd
        rw [ih fuel (decAt a d) c (by omega) (by omega)]
      · simp only [hd, ↓reduceIte]

theorem latticeEAux_ge_eq (fuel : Nat) (a : List Nat) (c : Nat) (h : listSum a ≤ fuel) :
    latticeEAux fuel a c = latticeEAux (listSum a) a c :=
  latticeEAux_indep_aux (listSum a) fuel a c (Nat.le_refl _) h

/-- Exact total occurrences of color `c` across all valid internal words for `a`. -/
def latticeE (a : List Nat) (c : Nat) : Nat :=
  latticeEAux (listSum a) a c

theorem latticeE_eq (a : List Nat) (c : Nat) :
    latticeE a c = sumOverIndices a.length (fun d =>
      if 1 ≤ getAt a d then
        (if d = c then latticeH (decAt a d) else 0) + latticeE (decAt a d) c
      else 0) := by
  have h1 : latticeE a c = latticeEAux (listSum a + 1) a c :=
    (latticeEAux_ge_eq (listSum a + 1) a c (by omega)).symm
  rw [h1]
  simp only [latticeEAux]
  apply sumOverIndices_congr
  intro d _
  by_cases hd : 1 ≤ getAt a d
  · simp only [hd, ↓reduceIte]
    have hsub := listSum_decAt_lt a d hd
    rw [latticeEAux_ge_eq (listSum a) (decAt a d) c (by omega)]
    rfl
  · simp only [hd, ↓reduceIte]

/-- Every valid word has at most `a_c` occurrences of color `c`, so `latticeE a c ≤ a_c * (latticeH a - 1)`. -/
theorem latticeE_le_aux (s : Nat) :
    ∀ (a : List Nat) (c : Nat), listSum a ≤ s →
      latticeE a c + getAt a c ≤ getAt a c * latticeH a := by
  induction s with
  | zero =>
    intro a c ha
    have ha0 : listSum a = 0 := by omega
    have hc0 := getAt_eq_zero_of_listSum_zero a ha0 c
    have hE0 : latticeE a c = 0 := by simp [latticeE, ha0, latticeEAux]
    rw [hE0, hc0, latticeH_zero ha0]
    omega
  | succ s ih =>
    intro a c ha
    rw [latticeE_eq, latticeH_eq]
    rw [Nat.mul_add, Nat.mul_one]
    have hsum : sumOverIndices a.length (fun d =>
        if 1 ≤ getAt a d then
          (if d = c then latticeH (decAt a d) else 0) + latticeE (decAt a d) c
        else 0) ≤
        sumOverIndices a.length (fun d =>
          getAt a c * (if 1 ≤ getAt a d then latticeH (decAt a d) else 0)) := by
      apply sumOverIndices_le
      intro d _
      by_cases hd : 1 ≤ getAt a d
      · simp only [hd, ↓reduceIte]
        have hsub := listSum_decAt_lt a d hd
        have ih' := ih (decAt a d) c (by omega)
        by_cases hdc : d = c
        · subst hdc
          simp only [↓reduceIte]
          rw [getAt_decAt_self] at ih'
          have hmul : (getAt a d - 1) * latticeH (decAt a d) + latticeH (decAt a d) =
              getAt a d * latticeH (decAt a d) := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : getAt a d ≠ 0)
            simp only [hm, Nat.succ_sub_one]
            rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul]
          omega
        · simp only [hdc, ↓reduceIte, Nat.zero_add]
          rw [getAt_decAt_ne a d c hdc] at ih'
          omega
      · simp only [hd, ↓reduceIte, Nat.mul_zero]
        omega
    rw [sumOverIndices_mul_left] at hsum
    omega

theorem latticeE_le (a : List Nat) (c : Nat) :
    latticeE a c + getAt a c ≤ getAt a c * latticeH a :=
  latticeE_le_aux (listSum a) a c (Nat.le_refl _)

/-! ## Canonical Valid Prefix Word Enumeration & Vertex Bound -/

/-- Count occurrences of `c` in word `w`. -/
def listCount (c : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = c then 1 else 0) + listCount c xs

/-- Predicate characterizing valid internal words of the `r`-ary prefix tree with caps `a`. -/
def ValidWord (a : List Nat) (w : List Nat) : Prop :=
  (∀ x ∈ w, x < a.length) ∧ (∀ c, listCount c w ≤ getAt a c)

/-- Collect `(f i)` for `i = 0, ..., n - 1` into one flat list. -/
def flatMapRange {α : Type} : Nat → (Nat → List α) → List α
  | 0, _ => []
  | n + 1, f => flatMapRange n f ++ f n

theorem mem_flatMapRange {α : Type} (n : Nat) (f : Nat → List α) (x : α) :
    x ∈ flatMapRange n f ↔ ∃ i < n, x ∈ f i := by
  induction n with
  | zero =>
    simp only [flatMapRange, List.not_mem_nil]
    constructor
    · intro h; exact False.elim h
    · rintro ⟨i, hi, _⟩; omega
  | succ n ih =>
    simp only [flatMapRange, List.mem_append, ih]
    constructor
    · rintro (⟨i, hi, hx⟩ | hx)
      · exact ⟨i, by omega, hx⟩
      · exact ⟨n, by omega, hx⟩
    · rintro ⟨i, hi, hx⟩
      by_cases hin : i = n
      · subst hin; exact Or.inr hx
      · exact Or.inl ⟨i, by omega, hx⟩

theorem length_flatMapRange {α : Type} (n : Nat) (f : Nat → List α) :
    (flatMapRange n f).length = sumOverIndices n (fun i => (f i).length) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [flatMapRange, List.length_append, sumOverIndices, ih]

theorem allDistinct_flatMapRange {α : Type} (n : Nat) (f : Nat → List α)
    (heach : ∀ i < n, AllDistinct (f i))
    (hdisj : ∀ i j, i < n → j < n → i ≠ j → ∀ x ∈ f i, ∀ y ∈ f j, x ≠ y) :
    AllDistinct (flatMapRange n f) := by
  induction n with
  | zero => exact trivial
  | succ n ih =>
    simp only [flatMapRange]
    apply allDistinct_append
    · exact ih (fun i hi => heach i (by omega))
        (fun i j hi hj hne => hdisj i j (by omega) (by omega) hne)
    · exact heach n (by omega)
    · intro x hx y hy
      rw [mem_flatMapRange] at hx
      obtain ⟨i, hi, hxi⟩ := hx
      exact hdisj i n (by omega) (by omega) (by omega) x hxi y hy

/-- Enumerate all valid internal prefix words for `a` (structural on `fuel ≥ listSum a`). -/
def validWordsAux : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | fuel + 1, a =>
    [] :: flatMapRange a.length (fun d =>
      if 1 ≤ getAt a d then (validWordsAux fuel (decAt a d)).map (d :: ·) else [])

theorem validWordsAux_indep_aux (s : Nat) :
    ∀ (fuel : Nat) (a : List Nat), listSum a ≤ s → s ≤ fuel →
      validWordsAux fuel a = validWordsAux s a := by
  induction s with
  | zero =>
    intro fuel a ha _
    have ha0 : listSum a = 0 := by omega
    cases fuel with
    | zero => rfl
    | succ fuel =>
      simp only [validWordsAux]
      have hflat : ∀ m, (∀ d < m, getAt a d = 0) →
          flatMapRange m (fun d =>
            if 1 ≤ getAt a d then (validWordsAux fuel (decAt a d)).map (d :: ·) else []) = [] := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [flatMapRange]
          have hm1 := ihm (fun d hd => hm d (by omega))
          have hm2 := hm m (by omega)
          simp [hm1, hm2]
      rw [hflat a.length (fun d _ => getAt_eq_zero_of_listSum_zero a ha0 d)]
  | succ s ih =>
    intro fuel a ha hs
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [validWordsAux]
      congr 1
      have hcong : ∀ m, (∀ d < m,
          (if 1 ≤ getAt a d then (validWordsAux fuel (decAt a d)).map (d :: ·) else []) =
          (if 1 ≤ getAt a d then (validWordsAux s (decAt a d)).map (d :: ·) else [])) →
          flatMapRange m (fun d =>
            if 1 ≤ getAt a d then (validWordsAux fuel (decAt a d)).map (d :: ·) else []) =
          flatMapRange m (fun d =>
            if 1 ≤ getAt a d then (validWordsAux s (decAt a d)).map (d :: ·) else []) := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [flatMapRange]
          rw [ihm (fun d hd => hm d (by omega)), hm m (by omega)]
      apply hcong
      intro d _
      by_cases hd : 1 ≤ getAt a d
      · simp only [hd, ↓reduceIte]
        have hsub := listSum_decAt_lt a d hd
        rw [ih fuel (decAt a d) (by omega) (by omega)]
      · simp only [hd, ↓reduceIte]

theorem validWordsAux_ge_eq (fuel : Nat) (a : List Nat) (h : listSum a ≤ fuel) :
    validWordsAux fuel a = validWordsAux (listSum a) a :=
  validWordsAux_indep_aux (listSum a) fuel a (Nat.le_refl _) h

def validWords (a : List Nat) : List (List Nat) :=
  validWordsAux (listSum a) a

theorem validWords_eq (a : List Nat) :
    validWords a = [] :: flatMapRange a.length (fun d =>
      if 1 ≤ getAt a d then (validWords (decAt a d)).map (d :: ·) else []) := by
  have h1 : validWords a = validWordsAux (listSum a + 1) a :=
    (validWordsAux_ge_eq (listSum a + 1) a (by omega)).symm
  rw [h1]
  simp only [validWordsAux]
  congr 1
  have hcong : ∀ m, (∀ d < m,
      (if 1 ≤ getAt a d then (validWordsAux (listSum a) (decAt a d)).map (d :: ·) else []) =
      (if 1 ≤ getAt a d then (validWords (decAt a d)).map (d :: ·) else [])) →
      flatMapRange m (fun d =>
        if 1 ≤ getAt a d then (validWordsAux (listSum a) (decAt a d)).map (d :: ·) else []) =
      flatMapRange m (fun d =>
        if 1 ≤ getAt a d then (validWords (decAt a d)).map (d :: ·) else []) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ihm =>
      simp only [flatMapRange]
      rw [ihm (fun d hd => hm d (by omega)), hm m (by omega)]
  apply hcong
  intro d _
  by_cases hd : 1 ≤ getAt a d
  · simp only [hd, ↓reduceIte]
    have hsub := listSum_decAt_lt a d hd
    rw [validWordsAux_ge_eq (listSum a) (decAt a d) (by omega)]
    rfl
  · simp only [hd, ↓reduceIte]

theorem validWords_length_aux (s : Nat) :
    ∀ (a : List Nat), listSum a ≤ s → (validWords a).length = latticeH a := by
  induction s with
  | zero =>
    intro a ha
    have ha0 : listSum a = 0 := by omega
    simp [validWords, validWordsAux, latticeH_zero ha0, ha0]
  | succ s ih =>
    intro a ha
    rw [validWords_eq, latticeH_eq]
    simp only [List.length_cons, length_flatMapRange]
    rw [Nat.add_comm 1 _]
    congr 1
    apply sumOverIndices_congr
    intro d _
    by_cases hd : 1 ≤ getAt a d
    · simp only [hd, ↓reduceIte, List.length_map]
      have hsub := listSum_decAt_lt a d hd
      exact ih (decAt a d) (by omega)
    · simp only [hd, ↓reduceIte, List.length_nil]

theorem validWords_length (a : List Nat) : (validWords a).length = latticeH a :=
  validWords_length_aux (listSum a) a (Nat.le_refl _)

theorem allDistinct_validWords_aux (s : Nat) :
    ∀ (a : List Nat), listSum a ≤ s → AllDistinct (validWords a) := by
  induction s with
  | zero =>
    intro a ha
    have ha0 : listSum a = 0 := by omega
    simp [validWords, ha0, validWordsAux, AllDistinct]
  | succ s ih =>
    intro a ha
    rw [validWords_eq]
    simp only [AllDistinct]
    constructor
    · intro y hy
      rw [mem_flatMapRange] at hy
      obtain ⟨d, _, hd⟩ := hy
      by_cases hget : 1 ≤ getAt a d
      · simp only [hget, ↓reduceIte, List.mem_map] at hd
        obtain ⟨w', _, hw'⟩ := hd
        intro heq
        rw [← hw'] at heq
        cases heq
      · simp only [hget, ↓reduceIte, List.not_mem_nil] at hd
    · apply allDistinct_flatMapRange
      · intro d _
        by_cases hget : 1 ≤ getAt a d
        · simp only [hget, ↓reduceIte]
          have hsub := listSum_decAt_lt a d hget
          apply allDistinct_map (d :: ·) (ih (decAt a d) (by omega))
          intro x _ y _ heq
          cases heq
          rfl
        · simp only [hget, ↓reduceIte]; exact trivial
      · intro i j _ _ hij x hx y hy
        by_cases hi : 1 ≤ getAt a i <;> by_cases hj : 1 ≤ getAt a j
        · simp only [hi, hj, ↓reduceIte, List.mem_map] at hx hy
          obtain ⟨wx, _, rfl⟩ := hx
          obtain ⟨wy, _, rfl⟩ := hy
          intro heq
          cases heq
          exact absurd rfl hij
        · simp only [hj, ↓reduceIte, List.not_mem_nil] at hy
        · simp only [hi, ↓reduceIte, List.not_mem_nil] at hx
        · simp only [hi, ↓reduceIte, List.not_mem_nil] at hx

theorem allDistinct_validWords (a : List Nat) : AllDistinct (validWords a) :=
  allDistinct_validWords_aux (listSum a) a (Nat.le_refl _)

theorem mem_validWords_iff_aux (s : Nat) :
    ∀ (a w : List Nat), listSum a ≤ s → (w ∈ validWords a ↔ ValidWord a w) := by
  induction s with
  | zero =>
    intro a w ha
    have ha0 : listSum a = 0 := by omega
    simp only [validWords, ha0, validWordsAux, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro rfl
      exact ⟨by simp, fun c => by simp [listCount]⟩
    · intro ⟨_, hcnt⟩
      cases w with
      | nil => rfl
      | cons d ds =>
        have hc := hcnt d
        have hd0 := getAt_eq_zero_of_listSum_zero a ha0 d
        simp only [listCount, ↓reduceIte] at hc
        omega
  | succ s ih =>
    intro a w ha
    rw [validWords_eq]
    cases w with
    | nil =>
      simp only [List.mem_cons, true_or, true_iff]
      exact ⟨by simp, fun c => by simp [listCount]⟩
    | cons d ws =>
      simp only [List.mem_cons, reduceCtorEq, false_or, mem_flatMapRange]
      constructor
      · rintro ⟨i, hi, hmem⟩
        by_cases hget : 1 ≤ getAt a i
        · simp only [hget, ↓reduceIte, List.mem_map] at hmem
          obtain ⟨w', hw', heq⟩ := hmem
          cases heq
          have hsub := listSum_decAt_lt a d hget
          have hvw := (ih (decAt a d) ws (by omega)).mp hw'
          dsimp only [ValidWord] at hvw ⊢
          rw [decAt_length] at hvw
          constructor
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hxs
            · exact hi
            · exact hvw.1 x hxs
          · intro c
            have hcs := hvw.2 c
            simp only [listCount]
            by_cases hdc : d = c
            · subst hdc
              rw [getAt_decAt_self] at hcs
              simp only [↓reduceIte]
              omega
            · simp only [hdc, ↓reduceIte]
              rw [getAt_decAt_ne a d c hdc] at hcs
              omega
        · simp only [hget, ↓reduceIte, List.not_mem_nil] at hmem
      · intro ⟨hbounds, hcnt⟩
        have hd_lt : d < a.length := hbounds d (List.mem_cons.mpr (Or.inl rfl))
        have hget : 1 ≤ getAt a d := by
          have := hcnt d
          simp only [listCount, ↓reduceIte] at this
          omega
        refine ⟨d, hd_lt, ?_⟩
        simp only [hget, ↓reduceIte, List.mem_map]
        have hsub := listSum_decAt_lt a d hget
        refine ⟨ws, (ih (decAt a d) ws (by omega)).mpr ?_, rfl⟩
        constructor
        · rw [decAt_length]
          intro x hx
          exact hbounds x (List.mem_cons_of_mem d hx)
        · intro c
          have hc := hcnt c
          simp only [listCount] at hc
          by_cases hdc : d = c
          · subst hdc
            rw [getAt_decAt_self]
            simp only [↓reduceIte] at hc
            omega
          · simp only [hdc, ↓reduceIte] at hc
            rw [getAt_decAt_ne a d c hdc]
            omega

theorem mem_validWords_iff (a w : List Nat) : w ∈ validWords a ↔ ValidWord a w :=
  mem_validWords_iff_aux (listSum a) a w (Nat.le_refl _)

/-- Elementary list erase helper for pure-`Init` pigeonhole. -/
def eraseFirst [DecidableEq α] : α → List α → List α
  | _, [] => []
  | x, y :: ys => if x = y then ys else y :: eraseFirst x ys

theorem mem_eraseFirst [DecidableEq α] {x a : α} {ys : List α}
    (hne : a ≠ x) (ha : a ∈ ys) : a ∈ eraseFirst x ys := by
  induction ys with
  | nil => cases ha
  | cons y ys ih =>
    simp only [List.mem_cons] at ha
    simp only [eraseFirst]
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte]
      rcases ha with rfl | hmem
      · exact absurd hxy.symm hne
      · exact hmem
    · simp only [hxy, ↓reduceIte, List.mem_cons]
      rcases ha with rfl | hmem
      · left; rfl
      · right; exact ih hmem

theorem length_eraseFirst_lt [DecidableEq α] {x : α} {ys : List α} (hx : x ∈ ys) :
    (eraseFirst x ys).length + 1 = ys.length := by
  induction ys with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [eraseFirst]
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte, List.length_cons]
    · simp only [hxy, ↓reduceIte, List.length_cons]
      rcases hx with rfl | hmem
      · exact absurd rfl hxy
      · rw [ih hmem]

theorem allDistinct_sub_length [DecidableEq α] :
    ∀ (xs ys : List α), AllDistinct xs → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hdist, hmem => by
    have hx_ys : x ∈ ys := hmem x (List.mem_cons.mpr (Or.inl rfl))
    have hsub : ∀ z ∈ xs, z ∈ eraseFirst x ys := by
      intro z hz
      exact mem_eraseFirst (fun hzx => hdist.1 z hz hzx.symm) (hmem z (List.mem_cons_of_mem x hz))
    have ih := allDistinct_sub_length xs (eraseFirst x ys) hdist.2 hsub
    have hlen := length_eraseFirst_lt hx_ys
    simp only [List.length_cons]
    omega

/-- Vertex pigeonhole bound: any distinct set of occupied valid internal prefix words
    for `a_c = s_c - 3` has size at most `latticeH a`. -/
theorem occupied_words_le_latticeH (a : List Nat) (occupied : List (List Nat))
    (hdist : AllDistinct occupied) (hvalid : ∀ w ∈ occupied, ValidWord a w) :
    occupied.length ≤ latticeH a := by
  rw [← validWords_length a]
  exact allDistinct_sub_length occupied (validWords a) hdist
    (fun w hw => (mem_validWords_iff a w).mpr (hvalid w hw))

/-- Sum of `listCount c w` over a list of words. -/
def sumWordCount (c : Nat) : List (List Nat) → Nat
  | [] => 0
  | w :: ws => listCount c w + sumWordCount c ws

theorem sumWordCount_append (c : Nat) (xs ys : List (List Nat)) :
    sumWordCount c (xs ++ ys) = sumWordCount c xs + sumWordCount c ys := by
  induction xs with
  | nil => simp [sumWordCount]
  | cons x xs ih =>
    simp only [List.cons_append, sumWordCount, ih]
    omega

theorem sumWordCount_map_cons (c d : Nat) (ws : List (List Nat)) :
    sumWordCount c (ws.map (d :: ·)) =
      (if d = c then ws.length else 0) + sumWordCount c ws := by
  induction ws with
  | nil => simp [sumWordCount]
  | cons w ws ih =>
    simp only [List.map_cons, sumWordCount, listCount, ih, List.length_cons]
    by_cases hdc : d = c
    · simp only [hdc, ↓reduceIte]; omega
    · simp only [hdc, ↓reduceIte]; omega

theorem sumWordCount_flatMapRange (c n : Nat) (f : Nat → List (List Nat)) :
    sumWordCount c (flatMapRange n f) = sumOverIndices n (fun i => sumWordCount c (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [flatMapRange, sumWordCount_append, sumOverIndices, ih]

theorem sumWordCount_validWords_aux (s : Nat) :
    ∀ (a : List Nat) (c : Nat), listSum a ≤ s →
      sumWordCount c (validWords a) = latticeE a c := by
  induction s with
  | zero =>
    intro a c ha
    have ha0 : listSum a = 0 := by omega
    simp [validWords, validWordsAux, sumWordCount, listCount, latticeE, latticeEAux, ha0]
  | succ s ih =>
    intro a c ha
    rw [validWords_eq, latticeE_eq]
    simp only [sumWordCount, listCount, Nat.zero_add, sumWordCount_flatMapRange]
    apply sumOverIndices_congr
    intro d _
    by_cases hd : 1 ≤ getAt a d
    · simp only [hd, ↓reduceIte, sumWordCount_map_cons, validWords_length]
      have hsub := listSum_decAt_lt a d hd
      rw [ih (decAt a d) c (by omega)]
    · simp only [hd, ↓reduceIte, sumWordCount]

theorem sumWordCount_validWords (a : List Nat) (c : Nat) :
    sumWordCount c (validWords a) = latticeE a c :=
  sumWordCount_validWords_aux (listSum a) a c (Nat.le_refl _)

/-! ## Cleared-Denominator `r`-Simplex Stepping-Down Theorem -/

/-- Filter surviving pool `S` by color `c` on pair `(u, v)`. -/
def partitionByColor (c3 : Nat → Nat → Nat → Nat) (u v : Nat)
    (S : List Nat) (c : Nat) : List Nat :=
  S.filter (fun z => c3 u v z == c)

theorem mem_partitionByColor {c3 : Nat → Nat → Nat → Nat} {u v c z : Nat} {S : List Nat} :
    z ∈ partitionByColor c3 u v S c ↔ z ∈ S ∧ c3 u v z = c := by
  simp only [partitionByColor, List.mem_filter, beq_iff_eq]

theorem sum_partitionByColor_length (c3 : Nat → Nat → Nat → Nat) (r u v : Nat) (S : List Nat)
    (hcol : ∀ z ∈ S, c3 u v z < r) :
    sumOverIndices r (fun c => (partitionByColor c3 u v S c).length) = S.length := by
  induction S with
  | nil =>
    simp only [partitionByColor, List.filter_nil, List.length_nil]
    induction r with
    | zero => rfl
    | succ r ih => simp [sumOverIndices, ih]
  | cons z zs ih =>
    have hzs := ih (fun x hx => hcol x (List.mem_cons_of_mem z hx))
    have hz_lt : c3 u v z < r := hcol z (List.mem_cons.mpr (Or.inl rfl))
    have hstep : sumOverIndices r (fun c => (partitionByColor c3 u v (z :: zs) c).length) =
        sumOverIndices r (fun c =>
          (partitionByColor c3 u v zs c).length + (if c3 u v z = c then 1 else 0)) := by
      apply sumOverIndices_congr
      intro c _
      simp only [partitionByColor, List.filter_cons]
      by_cases hb : (c3 u v z == c) = true
      · have heq : c3 u v z = c := beq_iff_eq.mp hb
        simp only [heq, beq_self_eq_true, ↓reduceIte, List.length_cons]
      · have heq : c3 u v z ≠ c := fun h => hb (beq_iff_eq.mpr h)
        have hbf : (c3 u v z == c) = false := Bool.eq_false_iff.mpr hb
        simp only [hbf, heq, Bool.false_eq_true, ↓reduceIte]
        omega
    rw [hstep, sumOverIndices_add, hzs]
    have hind : ∀ n k, k < n → sumOverIndices n (fun c => if k = c then 1 else 0) = 1 := by
      intro n k hk
      induction n with
      | zero => omega
      | succ n ihn =>
        simp only [sumOverIndices]
        by_cases hkn : k = n
        · subst hkn
          have h0 : sumOverIndices k (fun c => if k = c then 1 else 0) = 0 := by
            clear ih hzs hz_lt hstep
            have : ∀ m, (∀ c < m, k ≠ c) → sumOverIndices m (fun c => if k = c then 1 else 0) = 0 := by
              intro m hm
              induction m with
              | zero => rfl
              | succ m ihm =>
                simp only [sumOverIndices]
                rw [ihm (fun c hc => hm c (by omega))]
                simp [hm m (by omega)]
            exact this k (fun c hc => by omega)
          rw [h0]
          simp
        · simp only [hkn, ↓reduceIte]
          rw [ihn (by omega)]
    rw [hind r (c3 u v z) hz_lt]
    rfl

/-- Adaptive vertex/query protocol tree for the 3-to-2 stepping-down game. -/
inductive SimplexProtocol (r : Nat) where
  | stop : SimplexProtocol r
  | intro : SimplexProtocol r → SimplexProtocol r
  | query : Nat → Nat → (Nat → SimplexProtocol r) → SimplexProtocol r

def decFn (rem : Nat → Nat) (c : Nat) : Nat → Nat :=
  fun i => if i = c then rem c - 1 else rem i

/-- Protocol admissibility with remaining vertex budget `k`, regular query caps `rem`,
    and wildcard bonus `bonus` (`≤ 1` extra winning query of unknown color). -/
def protocolOK (r : Nat) : SimplexProtocol r → Nat → (Nat → Nat) → Nat → Prop
  | .stop, _, _, _ => True
  | .intro next, k, rem, bonus => 1 ≤ k ∧ protocolOK r next (k - 1) rem bonus
  | .query _ _ branch, k, rem, bonus =>
    ∀ c < r,
      (1 ≤ rem c ∧ protocolOK r (branch c) k (decFn rem c) bonus) ∨
      (rem c = 0 ∧ 1 ≤ bonus ∧ protocolOK r (branch c) k rem (bonus - 1))

theorem prod_bonus_le_pow {r D w_min bonus : Nat} {w rem : Nat → Nat}
    (hw_min_le : w_min ≤ D) (hle : ∀ i < r, w i ≤ D) :
    w_min ^ bonus * prodOverIndices r (fun i => w i ^ rem i) ≤
      D ^ (sumOverIndices r rem + bonus) := by
  have hp1 : w_min ^ bonus ≤ D ^ bonus := Nat.pow_le_pow_left hw_min_le bonus
  have hp2 : prodOverIndices r (fun i => w i ^ rem i) ≤ D ^ sumOverIndices r rem :=
    prodOverIndices_le_pow hle
  rw [Nat.pow_add, Nat.mul_comm (D ^ sumOverIndices r rem) (D ^ bonus)]
  exact Nat.mul_le_mul hp1 hp2

theorem mul_rearr_regular (s a b w : Nat) :
    s * (a * (b * w)) = (w * s) * (a * b) := by
  rw [← Nat.mul_assoc a b w, Nat.mul_comm (a * b) w, ← Nat.mul_assoc s w (a * b), Nat.mul_comm s w]

theorem mul_rearr_bonus (s a w b : Nat) :
    s * ((a * w) * b) = (w * s) * (a * b) := by
  rw [Nat.mul_assoc a w b, Nat.mul_comm w b, ← Nat.mul_assoc a b w,
    Nat.mul_comm (a * b) w, ← Nat.mul_assoc s w (a * b), Nat.mul_comm s w]

/-- Cleared-Denominator `r`-Simplex Stepping-Down Theorem:
    Starting from pool `S` with `S.length * w_min^bonus * ∏ w_c^{rem_c} ≥ (k + 1) * D^(∑ rem_c + bonus)`,
    for any admissible `r`-color protocol `P`, there is a monochromatic trace down to a non-empty
    surviving pool `S_leaf ⊆ S` (`1 ≤ S_leaf.length`) realizing all queried 3-edge reductions. -/
theorem simplex_stepping_down {r D w_min : Nat} (c3 : Nat → Nat → Nat → Nat)
    {w : Nat → Nat}
    (hr : 1 ≤ r) (hwmin : 1 ≤ w_min) (hw_sum : sumOverIndices r w = D)
    (hw_lb : ∀ c < r, w_min ≤ w c) (hw_ub : ∀ c < r, w c ≤ D)
    (hcol : ∀ u v z, c3 u v z < r) :
    ∀ (P : SimplexProtocol r) (S : List Nat) (k : Nat) (rem : Nat → Nat) (bonus : Nat),
      protocolOK r P k rem bonus →
      (k + 1) * D ^ (sumOverIndices r rem + bonus) ≤
        S.length * (w_min ^ bonus * prodOverIndices r (fun c => w c ^ rem c)) →
      ∃ (S_leaf : List Nat) (edges : List (Nat × Nat × Nat)),
        1 ≤ S_leaf.length ∧
        (∀ z ∈ S_leaf, z ∈ S) ∧
        (∀ e ∈ edges, ∀ z ∈ S_leaf, c3 e.1 e.2.1 z = e.2.2 ∧ e.2.2 < r)
  | .stop, S, k, rem, bonus, _, hinv => by
    have hD1 : 1 ≤ D := by
      have hc0 := hw_ub 0 hr
      have hw0 := hw_lb 0 hr
      omega
    have hPpos : 1 ≤ w_min ^ bonus * prodOverIndices r (fun c => w c ^ rem c) := by
      have hp1 : 1 ≤ w_min ^ bonus := Nat.one_le_pow bonus w_min hwmin
      have hp2 : 1 ≤ prodOverIndices r (fun c => w c ^ rem c) := by
        apply prodOverIndices_pos
        intro i hi
        exact Nat.one_le_pow (rem i) (w i) (Nat.le_trans hwmin (hw_lb i hi))
      exact Nat.le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul hp1 hp2)
    have hPQ : w_min ^ bonus * prodOverIndices r (fun c => w c ^ rem c) ≤
        D ^ (sumOverIndices r rem + bonus) :=
      prod_bonus_le_pow (Nat.le_trans (hw_lb 0 hr) (hw_ub 0 hr)) hw_ub
    have h1Q : 1 * (w_min ^ bonus * prodOverIndices r (fun c => w c ^ rem c)) ≤
        (k + 1) * D ^ (sumOverIndices r rem + bonus) :=
      Nat.mul_le_mul (by omega : 1 ≤ k + 1) hPQ
    have hle_mul : 1 * (w_min ^ bonus * prodOverIndices r (fun c => w c ^ rem c)) ≤
        S.length * (w_min ^ bonus * prodOverIndices r (fun c => w c ^ rem c)) :=
      Nat.le_trans h1Q hinv
    have hSpos : 1 ≤ S.length := Nat.le_of_mul_le_mul_right hle_mul hPpos
    exact ⟨S, [], hSpos, fun _ hz => hz, fun _ he => by cases he⟩
  | .intro next, S, k, rem, bonus, hok, hinv => by
    obtain ⟨hk, hnext⟩ := hok
    have hPQ : w_min ^ bonus * prodOverIndices r (fun c => w c ^ rem c) ≤
        D ^ (sumOverIndices r rem + bonus) :=
      prod_bonus_le_pow (Nat.le_trans (hw_lb 0 hr) (hw_ub 0 hr)) hw_ub
    have hk_eq : k + 1 = ((k - 1) + 1) + 1 := by omega
    rw [hk_eq, Nat.add_mul, Nat.one_mul] at hinv
    have hPpos : 1 ≤ w_min ^ bonus * prodOverIndices r (fun c => w c ^ rem c) := by
      have hp1 : 1 ≤ w_min ^ bonus := Nat.one_le_pow bonus w_min hwmin
      have hp2 : 1 ≤ prodOverIndices r (fun c => w c ^ rem c) := by
        apply prodOverIndices_pos
        intro i hi
        exact Nat.one_le_pow (rem i) (w i) (Nat.le_trans hwmin (hw_lb i hi))
      exact Nat.le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul hp1 hp2)
    have hSpos : 1 ≤ S.length := by
      by_cases hs0 : S.length = 0
      · rw [hs0, Nat.zero_mul] at hinv
        have hD1 : 1 ≤ D := Nat.le_trans hwmin (Nat.le_trans (hw_lb 0 hr) (hw_ub 0 hr))
        have hQpos : 1 ≤ D ^ (sumOverIndices r rem + bonus) := Nat.one_le_pow _ D hD1
        omega
      · omega
    cases S with
    | nil => simp at hSpos
    | cons x xs =>
      simp only [List.length_cons] at hinv
      rw [Nat.add_mul (k - 1) 1 _, Nat.one_mul, Nat.add_mul xs.length 1 _, Nat.one_mul] at hinv
      have hdrop : ((k - 1) + 1) * D ^ (sumOverIndices r rem + bonus) ≤
          xs.length * (w_min ^ bonus * prodOverIndices r (fun c => w c ^ rem c)) := by
        rw [Nat.add_mul (k - 1) 1 _, Nat.one_mul]
        omega
      obtain ⟨S_leaf, edges, hLpos, hLsub, hLedges⟩ :=
        simplex_stepping_down c3 hr hwmin hw_sum hw_lb hw_ub hcol next xs (k - 1) rem bonus hnext hdrop
      exact ⟨S_leaf, edges, hLpos, fun z hz => List.mem_cons_of_mem x (hLsub z hz), hLedges⟩
  | .query u v branch, S, k, rem, bonus, hok, hinv => by
    have hD1 : 1 ≤ D := Nat.le_trans hwmin (Nat.le_trans (hw_lb 0 hr) (hw_ub 0 hr))
    have hpart := sum_partitionByColor_length c3 r u v S (fun z _ => hcol u v z)
    obtain ⟨c, hc_lt, hpig⟩ := weighted_pigeonhole hr hw_sum hpart
    let S' := partitionByColor c3 u v S c
    change w c * S.length ≤ D * S'.length at hpig
    rcases hok c hc_lt with ⟨hrem_c, hbranch⟩ | ⟨_, hbon, hbranch⟩
    · have hsum_dec : sumOverIndices r (decFn rem c) + 1 = sumOverIndices r rem :=
        sumOverIndices_point_dec r rem c hc_lt hrem_c
      have hprod_dec : prodOverIndices r (fun i => w i ^ rem i) =
          prodOverIndices r (fun i => w i ^ decFn rem c i) * w c :=
        prodOverIndices_step_at r w rem c hc_lt hrem_c
      have hQ_eq : sumOverIndices r rem + bonus = (sumOverIndices r (decFn rem c) + bonus) + 1 := by
        omega
      have hstep : D * ((k + 1) * D ^ (sumOverIndices r (decFn rem c) + bonus)) ≤
          D * (S'.length * (w_min ^ bonus * prodOverIndices r (fun i => w i ^ decFn rem c i))) := by
        have hLHS : D * ((k + 1) * D ^ (sumOverIndices r (decFn rem c) + bonus)) =
            (k + 1) * D ^ (sumOverIndices r rem + bonus) := by
          rw [hQ_eq, Nat.pow_succ, Nat.mul_comm (D ^ _) D, Nat.mul_left_comm]
        have hRHS1 : (k + 1) * D ^ (sumOverIndices r rem + bonus) ≤
            (w c * S.length) * (w_min ^ bonus * prodOverIndices r (fun i => w i ^ decFn rem c i)) := by
          rw [hprod_dec, mul_rearr_regular] at hinv
          exact hinv
        have hRHS2 : (w c * S.length) * (w_min ^ bonus * prodOverIndices r (fun i => w i ^ decFn rem c i)) ≤
            D * (S'.length * (w_min ^ bonus * prodOverIndices r (fun i => w i ^ decFn rem c i))) := by
          rw [← Nat.mul_assoc D S'.length _]
          exact Nat.mul_le_mul_right _ hpig
        rw [hLHS]
        exact Nat.le_trans hRHS1 hRHS2
      have hdrop := Nat.le_of_mul_le_mul_left hstep hD1
      obtain ⟨S_leaf, edges, hLpos, hLsub, hLedges⟩ :=
        simplex_stepping_down c3 hr hwmin hw_sum hw_lb hw_ub hcol
          (branch c) S' k (decFn rem c) bonus hbranch hdrop
      refine ⟨S_leaf, (u, v, c) :: edges, hLpos, ?_, ?_⟩
      · intro z hz
        exact (mem_partitionByColor.mp (hLsub z hz)).1
      · intro e he z hz
        simp only [List.mem_cons] at he
        rcases he with rfl | he'
        · exact ⟨(mem_partitionByColor.mp (hLsub z hz)).2, hc_lt⟩
        · exact hLedges e he' z hz
    · have hbon_eq : bonus = (bonus - 1) + 1 := by omega
      have hQ_eq : sumOverIndices r rem + bonus = (sumOverIndices r rem + (bonus - 1)) + 1 := by
        omega
      have hstep : D * ((k + 1) * D ^ (sumOverIndices r rem + (bonus - 1))) ≤
          D * (S'.length * (w_min ^ (bonus - 1) * prodOverIndices r (fun i => w i ^ rem i))) := by
        have hLHS : D * ((k + 1) * D ^ (sumOverIndices r rem + (bonus - 1))) =
            (k + 1) * D ^ (sumOverIndices r rem + bonus) := by
          rw [hQ_eq, Nat.pow_succ, Nat.mul_comm (D ^ _) D, Nat.mul_left_comm]
        have hw_comp : w_min ^ bonus ≤ w_min ^ (bonus - 1) * w c := by
          have hb_pow : w_min ^ bonus = w_min ^ (bonus - 1) * w_min := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : bonus ≠ 0)
            simp only [hm, Nat.succ_sub_one, Nat.pow_succ]
          rw [hb_pow]
          exact Nat.mul_le_mul_left _ (hw_lb c hc_lt)
        have hRHS1 : (k + 1) * D ^ (sumOverIndices r rem + bonus) ≤
            (w c * S.length) * (w_min ^ (bonus - 1) * prodOverIndices r (fun i => w i ^ rem i)) := by
          have h1 : S.length * (w_min ^ bonus * prodOverIndices r (fun i => w i ^ rem i)) ≤
              S.length * ((w_min ^ (bonus - 1) * w c) * prodOverIndices r (fun i => w i ^ rem i)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hw_comp)
          rw [mul_rearr_bonus] at h1
          exact Nat.le_trans hinv h1
        have hRHS2 : (w c * S.length) * (w_min ^ (bonus - 1) * prodOverIndices r (fun i => w i ^ rem i)) ≤
            D * (S'.length * (w_min ^ (bonus - 1) * prodOverIndices r (fun i => w i ^ rem i))) := by
          rw [← Nat.mul_assoc D S'.length _]
          exact Nat.mul_le_mul_right _ hpig
        rw [hLHS]
        exact Nat.le_trans hRHS1 hRHS2
      have hdrop := Nat.le_of_mul_le_mul_left hstep hD1
      obtain ⟨S_leaf, edges, hLpos, hLsub, hLedges⟩ :=
        simplex_stepping_down c3 hr hwmin hw_sum hw_lb hw_ub hcol
          (branch c) S' k rem (bonus - 1) hbranch hdrop
      refine ⟨S_leaf, (u, v, c) :: edges, hLpos, ?_, ?_⟩
      · intro z hz
        exact (mem_partitionByColor.mp (hLsub z hz)).1
      · intro e he z hz
        simp only [List.mem_cons] at he
        rcases he with rfl | he'
        · exact ⟨(mem_partitionByColor.mp (hLsub z hz)).2, hc_lt⟩
        · exact hLedges e he' z hz

end GRRamseyBridge
