/-!
# Graham–Rothschild ↔ Ramsey Bridge (Part 3):
# Hypergraph Parity, Link–4-Set Conservation, Potts Norms, R(4,4;3) ≤ 19, and r_3(K_4^(3)-) ≥ 13

Pure-kernel Lean 4.35.0 formalization (`Init` only — ZERO Mathlib, ZERO `sorry`,
ZERO `native_decide`, ZERO custom axioms).

## Main Exported Theorems
1. `hypergraph_k5_parity_balanced` (Theorem 3.1):
   Every symmetric `K_4^(3)`-free 2-coloring of 5 distinct vertices contains at least one
   balanced `(2R, 2B)` 4-subset (via `∑_{i=1}^5 S(Q_i) = 2 ∑_{e} x(e) ≡ 0 (mod 4)`).
2. `ridge_square_identity` & `R_4_4_3_le_19` & `odd_parity_ridge_tightness_17` (Theorem 3.2):
   Exact integer ridge-square identity
     `3 * ∑_{u ≠ v} (s(u,v)^2 - (n - 2)) = - B_diff4`,
   combined with `K_5^(3)` parity averaging `5 * B_diff4 ≥ n(n-1)(n-2)(n-3)`, proves:
   - **`R(4, 4; 3) ≤ 19`** (every `K_4^(3)`-free 2-coloring has `n ≤ 18`), and
   - **Odd-Parity Ridge Tightness at `n = 17`**: every `u ≠ v` satisfies `s(u,v)^2 ≥ 1`,
     forcing exact equality `5 * B_diff4 = 17 * 16 * 15 * 14` (`B_sorted = 476`) and
     `s(u,v)^2 = 1` for every ridge!
3. `link_triangle_4set_conservation` (Theorem 3.3):
   All four exact integer conservation laws coupling vertex-link triangles to 4-set types
   for every symmetric 2-coloring of `K_n^(3)`.
4. `k4minus_potts_conservation` & `pottsNormSq_ge_two_of_mod3` (Theorem 3.4):
   For every symmetric `K_4^(3)-`-free 3-coloring of `K_n^(3)`:
   - Rainbow link-triangle conservation: `2 * T_rainbow_diff4 = Q_211_diff4`.
   - Exact integer Potts ridge-norm conservation:
     `2 * ∑_{u ≠ v} (P(u,v) - 2(n - 2)) = - Q_211_diff4`.
   - Mod-3 discrete Potts parity: `(n - 2) % 3 ≠ 0 → P(u,v) ≥ 2` for every ridge `u ≠ v`.
5. `r3_K4minus_ge_13` (Theorem 3.5):
   Pure-kernel constructive lower bound `r_3(K_4^(3)-) ≥ 13` via an explicit 220-triple
   `Z_3 (4×3)`-equivariant coloring of `K_12^(3)`, verified by pure kernel reduction (`rfl`),
   ZERO `native_decide`.
-/

namespace GRBridgeParts.HypergraphBridge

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

/-! ## Section 1: Pure-Kernel Integer Sums over `Fin n` -/

def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    omega

theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]

theorem sumFin_add (n : Nat) (f g : Fin n → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    omega

theorem sumFin_sub (n : Nat) (f g : Fin n → Int) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    omega

theorem sumFin_neg (n : Nat) (f : Fin n → Int) :
    sumFin n (fun i => - f i) = - sumFin n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    omega

theorem sumFin_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    rw [ih, Int.mul_add]

theorem sumFin_mul_right (n : Nat) (c : Int) (f : Fin n → Int) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    rw [ih, Int.add_mul]

theorem sumFin_const (n : Nat) (c : Int) :
    sumFin n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hk, Int.add_mul, Int.one_mul]

theorem sumFin_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    omega

theorem sumFin_le {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    omega

theorem sumFin_eq_zero_of_nonneg {n : Nat} {f : Fin n → Int}
    (hge : ∀ i, 0 ≤ f i) (hsum : sumFin n f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    simp only [sumFin] at hsum
    have h1 : 0 ≤ sumFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
      sumFin_nonneg (fun i => hge ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h2 : 0 ≤ f ⟨k, Nat.lt_succ_self k⟩ := hge ⟨k, Nat.lt_succ_self k⟩
    have hz1 : sumFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := by omega
    have hz2 : f ⟨k, Nat.lt_succ_self k⟩ = 0 := by omega
    intro i
    by_cases hi : i.val < k
    · have hih := ih (fun j => hge ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) hz1 ⟨i.val, hi⟩
      exact hih
    · have hik : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; omega)
      rw [hik]; exact hz2

theorem sumFin_swap (m n : Nat) (f : Fin m → Fin n → Int) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    rw [sumFin_zero]
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    rw [← sumFin_add]

theorem sumFin_even {n : Nat} {f : Fin n → Int} (h : ∀ i, f i % 2 = 0) :
    (sumFin n f) % 2 = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    omega

theorem sumFin_single (n : Nat) (a : Fin n) (c : Int) :
    sumFin n (fun i => if i = a then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    simp only [sumFin]
    by_cases ha : a.val < k
    · have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ a := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      simp only [hne, ↓reduceIte]
      have hcongr :
          sumFin k (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = a then c else 0) =
          sumFin k (fun i => if i = ⟨a.val, ha⟩ then c else 0) := by
        apply sumFin_congr
        intro i
        by_cases hi : i.val = a.val
        · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = a := Fin.ext (by dsimp only; exact hi)
          have h2 : i = ⟨a.val, ha⟩ := Fin.ext (by dsimp only; exact hi)
          rw [ite_pos h1, ite_pos h2]
        · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ a := by
            intro h; have := congrArg Fin.val h; dsimp only at this; exact hi this
          have h2 : i ≠ ⟨a.val, ha⟩ := by
            intro h; have := congrArg Fin.val h; dsimp only at this; exact hi this
          rw [ite_neg h1, ite_neg h2]
      rw [hcongr, ih ⟨a.val, ha⟩]; omega
    · have haeq : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = a := Fin.ext (by dsimp only; omega)
      simp only [haeq, ↓reduceIte]
      have hzero :
          sumFin k (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = a then c else 0) = 0 := by
        refine (sumFin_congr fun i => ?_).trans (sumFin_zero k)
        have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ a := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        rw [ite_neg hne]
      rw [hzero]; omega

theorem sumFin_const_ne1 {n : Nat} (a : Fin n) :
    sumFin n (fun i => if i ≠ a then (1 : Int) else 0) = (n : Int) - 1 := by
  have h : (fun i : Fin n => if i ≠ a then (1 : Int) else 0) =
      (fun i => 1 - (if i = a then (1 : Int) else 0)) := by
    funext i; by_cases hi : i = a <;> simp [hi]
  rw [h, sumFin_sub, sumFin_const, sumFin_single]
  omega

theorem sumFin_const_ne2 {n : Nat} {a b : Fin n} (hab : a ≠ b) :
    sumFin n (fun i => if i ≠ a ∧ i ≠ b then (1 : Int) else 0) = (n : Int) - 2 := by
  have h : (fun i : Fin n => if i ≠ a ∧ i ≠ b then (1 : Int) else 0) =
      (fun i => (1 - (if i = a then (1 : Int) else 0)) - (if i = b then (1 : Int) else 0)) := by
    funext i
    by_cases ha : i = a
    · subst ha; simp [hab]
    · by_cases hb : i = b
      · subst hb; simp [hab.symm]
      · simp [ha, hb]
  rw [h, sumFin_sub, sumFin_sub, sumFin_const, sumFin_single, sumFin_single]
  omega

theorem sumFin_const_ne3 {n : Nat} {a b d : Fin n} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    sumFin n (fun i => if i ≠ a ∧ i ≠ b ∧ i ≠ d then (1 : Int) else 0) = (n : Int) - 3 := by
  have h : (fun i : Fin n => if i ≠ a ∧ i ≠ b ∧ i ≠ d then (1 : Int) else 0) =
      (fun i => ((1 - (if i = a then (1 : Int) else 0)) - (if i = b then (1 : Int) else 0))
        - (if i = d then (1 : Int) else 0)) := by
    funext i
    by_cases ha : i = a
    · subst ha; simp [hab, had]
    · by_cases hb : i = b
      · subst hb; simp [hab.symm, hbd]
      · by_cases hd : i = d
        · subst hd; simp [had.symm, hbd.symm]
        · simp [ha, hb, hd]
  rw [h, sumFin_sub, sumFin_sub, sumFin_sub, sumFin_const, sumFin_single, sumFin_single, sumFin_single]
  omega

theorem sumFin_const_ne4 {n : Nat} {a b d e : Fin n}
    (hab : a ≠ b) (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e) :
    sumFin n (fun i => if i ≠ a ∧ i ≠ b ∧ i ≠ d ∧ i ≠ e then (1 : Int) else 0) = (n : Int) - 4 := by
  have h : (fun i : Fin n => if i ≠ a ∧ i ≠ b ∧ i ≠ d ∧ i ≠ e then (1 : Int) else 0) =
      (fun i => (((1 - (if i = a then (1 : Int) else 0)) - (if i = b then (1 : Int) else 0))
        - (if i = d then (1 : Int) else 0)) - (if i = e then (1 : Int) else 0)) := by
    funext i
    by_cases ha : i = a
    · subst ha; simp [hab, had, hae]
    · by_cases hb : i = b
      · subst hb; simp [hab.symm, hbd, hbe]
      · by_cases hd : i = d
        · subst hd; simp [had.symm, hbd.symm, hde]
        · by_cases he : i = e
          · subst he; simp [hae.symm, hbe.symm, hde.symm]
          · simp [ha, hb, hd, he]
  rw [h, sumFin_sub, sumFin_sub, sumFin_sub, sumFin_sub, sumFin_const,
      sumFin_single, sumFin_single, sumFin_single, sumFin_single]
  omega

/-! ## Section 2: Ordered-Distinct Tuple Sums (`sumDiff2`, `sumDiff4`, `sumDiff5`) -/

def Diff4 {n : Nat} (a b d e : Fin n) : Prop :=
  a ≠ b ∧ a ≠ d ∧ a ≠ e ∧ b ≠ d ∧ b ≠ e ∧ d ≠ e

instance {n : Nat} (a b d e : Fin n) : Decidable (Diff4 a b d e) :=
  inferInstanceAs (Decidable (a ≠ b ∧ a ≠ d ∧ a ≠ e ∧ b ≠ d ∧ b ≠ e ∧ d ≠ e))

def Diff5 {n : Nat} (a b d e f : Fin n) : Prop :=
  Diff4 a b d e ∧ a ≠ f ∧ b ≠ f ∧ d ≠ f ∧ e ≠ f

instance {n : Nat} (a b d e f : Fin n) : Decidable (Diff5 a b d e f) :=
  inferInstanceAs (Decidable (Diff4 a b d e ∧ a ≠ f ∧ b ≠ f ∧ d ≠ f ∧ e ≠ f))

def sumDiff2 (n : Nat) (f : Fin n → Fin n → Int) : Int :=
  sumFin n fun u => sumFin n fun v => if u ≠ v then f u v else 0

def sumDiff4 (n : Nat) (f : Fin n → Fin n → Fin n → Fin n → Int) : Int :=
  sumFin n fun a => sumFin n fun b => sumFin n fun d => sumFin n fun e =>
    if Diff4 a b d e then f a b d e else 0

def sumDiff5 (n : Nat) (f : Fin n → Fin n → Fin n → Fin n → Fin n → Int) : Int :=
  sumFin n fun a => sumFin n fun b => sumFin n fun d => sumFin n fun e => sumFin n fun x =>
    if Diff5 a b d e x then f a b d e x else 0

theorem sumDiff4_congr {n : Nat} {f g : Fin n → Fin n → Fin n → Fin n → Int}
    (h : ∀ a b d e, Diff4 a b d e → f a b d e = g a b d e) :
    sumDiff4 n f = sumDiff4 n g := by
  unfold sumDiff4
  apply sumFin_congr; intro a; apply sumFin_congr; intro b
  apply sumFin_congr; intro d; apply sumFin_congr; intro e
  by_cases hd : Diff4 a b d e <;> simp [hd, h]

theorem sumDiff4_add (n : Nat) (f g : Fin n → Fin n → Fin n → Fin n → Int) :
    sumDiff4 n (fun a b d e => f a b d e + g a b d e) = sumDiff4 n f + sumDiff4 n g := by
  unfold sumDiff4
  have hstep : ∀ a b d e, (if Diff4 a b d e then f a b d e + g a b d e else 0) =
      (if Diff4 a b d e then f a b d e else 0) + (if Diff4 a b d e then g a b d e else 0) := by
    intro a b d e; by_cases h : Diff4 a b d e <;> simp [h]
  simp only [hstep, sumFin_add]

theorem sumDiff4_mul_left (n : Nat) (c : Int) (f : Fin n → Fin n → Fin n → Fin n → Int) :
    sumDiff4 n (fun a b d e => c * f a b d e) = c * sumDiff4 n f := by
  unfold sumDiff4
  have hstep : ∀ a b d e, (if Diff4 a b d e then c * f a b d e else 0) =
      c * (if Diff4 a b d e then f a b d e else 0) := by
    intro a b d e; by_cases h : Diff4 a b d e <;> simp [h]
  simp only [hstep, sumFin_mul_left]

theorem sumDiff4_swap12 (n : Nat) (f : Fin n → Fin n → Fin n → Fin n → Int) :
    sumDiff4 n (fun a b d e => f b a d e) = sumDiff4 n f := by
  unfold sumDiff4
  rw [sumFin_swap]
  apply sumFin_congr; intro a; apply sumFin_congr; intro b
  apply sumFin_congr; intro d; apply sumFin_congr; intro e
  have hd : Diff4 b a d e ↔ Diff4 a b d e := by
    unfold Diff4; exact ⟨fun ⟨h1,h2,h3,h4,h5,h6⟩ => ⟨h1.symm,h4,h5,h2,h3,h6⟩,
                         fun ⟨h1,h2,h3,h4,h5,h6⟩ => ⟨h1.symm,h4,h5,h2,h3,h6⟩⟩
  by_cases h : Diff4 a b d e
  · simp [h, hd.mpr h]
  · have h' : ¬ Diff4 b a d e := fun hh => h (hd.mp hh)
    simp [h, h']

theorem sumDiff4_swap23 (n : Nat) (f : Fin n → Fin n → Fin n → Fin n → Int) :
    sumDiff4 n (fun a b d e => f a d b e) = sumDiff4 n f := by
  unfold sumDiff4
  apply sumFin_congr; intro a
  rw [sumFin_swap]
  apply sumFin_congr; intro b; apply sumFin_congr; intro d; apply sumFin_congr; intro e
  have hd : Diff4 a d b e ↔ Diff4 a b d e := by
    unfold Diff4; exact ⟨fun ⟨h1,h2,h3,h4,h5,h6⟩ => ⟨h2,h1,h3,h4.symm,h6,h5⟩,
                         fun ⟨h1,h2,h3,h4,h5,h6⟩ => ⟨h2,h1,h3,h4.symm,h6,h5⟩⟩
  by_cases h : Diff4 a b d e
  · simp [h, hd.mpr h]
  · have h' : ¬ Diff4 a d b e := fun hh => h (hd.mp hh)
    simp [h, h']

theorem sumDiff4_swap34 (n : Nat) (f : Fin n → Fin n → Fin n → Fin n → Int) :
    sumDiff4 n (fun a b d e => f a b e d) = sumDiff4 n f := by
  unfold sumDiff4
  apply sumFin_congr; intro a; apply sumFin_congr; intro b
  rw [sumFin_swap]
  apply sumFin_congr; intro d; apply sumFin_congr; intro e
  have hd : Diff4 a b e d ↔ Diff4 a b d e := by
    unfold Diff4; exact ⟨fun ⟨h1,h2,h3,h4,h5,h6⟩ => ⟨h1,h3,h2,h5,h4,h6.symm⟩,
                         fun ⟨h1,h2,h3,h4,h5,h6⟩ => ⟨h1,h3,h2,h5,h4,h6.symm⟩⟩
  by_cases h : Diff4 a b d e
  · simp [h, hd.mpr h]
  · have h' : ¬ Diff4 a b e d := fun hh => h (hd.mp hh)
    simp [h, h']

theorem sumDiff5_add (n : Nat) (f g : Fin n → Fin n → Fin n → Fin n → Fin n → Int) :
    sumDiff5 n (fun a b d e x => f a b d e x + g a b d e x) = sumDiff5 n f + sumDiff5 n g := by
  unfold sumDiff5
  have hstep : ∀ a b d e x, (if Diff5 a b d e x then f a b d e x + g a b d e x else 0) =
      (if Diff5 a b d e x then f a b d e x else 0) + (if Diff5 a b d e x then g a b d e x else 0) := by
    intro a b d e x; by_cases h : Diff5 a b d e x <;> simp [h]
  simp only [hstep, sumFin_add]

theorem sumDiff5_le {n : Nat} {f g : Fin n → Fin n → Fin n → Fin n → Fin n → Int}
    (h : ∀ a b d e x, Diff5 a b d e x → f a b d e x ≤ g a b d e x) :
    sumDiff5 n f ≤ sumDiff5 n g := by
  unfold sumDiff5
  apply sumFin_le; intro a; apply sumFin_le; intro b
  apply sumFin_le; intro d; apply sumFin_le; intro e; apply sumFin_le; intro x
  by_cases hd : Diff5 a b d e x
  · simp only [hd, ↓reduceIte]; exact h a b d e x hd
  · simp only [hd, ↓reduceIte]; exact Int.le_refl 0

theorem sumDiff5_swap12 (n : Nat) (f : Fin n → Fin n → Fin n → Fin n → Fin n → Int) :
    sumDiff5 n (fun a b d e x => f b a d e x) = sumDiff5 n f := by
  unfold sumDiff5
  rw [sumFin_swap]
  apply sumFin_congr; intro a; apply sumFin_congr; intro b
  apply sumFin_congr; intro d; apply sumFin_congr; intro e; apply sumFin_congr; intro x
  have hd : Diff5 b a d e x ↔ Diff5 a b d e x := by
    unfold Diff5 Diff4
    constructor
    · rintro ⟨⟨h1,h2,h3,h4,h5,h6⟩,h7,h8,h9,h10⟩; exact ⟨⟨h1.symm,h4,h5,h2,h3,h6⟩,h8,h7,h9,h10⟩
    · rintro ⟨⟨h1,h2,h3,h4,h5,h6⟩,h7,h8,h9,h10⟩; exact ⟨⟨h1.symm,h4,h5,h2,h3,h6⟩,h8,h7,h9,h10⟩
  by_cases h : Diff5 a b d e x
  · simp [h, hd.mpr h]
  · have h' : ¬ Diff5 b a d e x := fun hh => h (hd.mp hh)
    simp [h, h']

theorem sumDiff5_swap23 (n : Nat) (f : Fin n → Fin n → Fin n → Fin n → Fin n → Int) :
    sumDiff5 n (fun a b d e x => f a d b e x) = sumDiff5 n f := by
  unfold sumDiff5
  apply sumFin_congr; intro a
  rw [sumFin_swap]
  apply sumFin_congr; intro b; apply sumFin_congr; intro d
  apply sumFin_congr; intro e; apply sumFin_congr; intro x
  have hd : Diff5 a d b e x ↔ Diff5 a b d e x := by
    unfold Diff5 Diff4
    constructor
    · rintro ⟨⟨h1,h2,h3,h4,h5,h6⟩,h7,h8,h9,h10⟩; exact ⟨⟨h2,h1,h3,h4.symm,h6,h5⟩,h7,h9,h8,h10⟩
    · rintro ⟨⟨h1,h2,h3,h4,h5,h6⟩,h7,h8,h9,h10⟩; exact ⟨⟨h2,h1,h3,h4.symm,h6,h5⟩,h7,h9,h8,h10⟩
  by_cases h : Diff5 a b d e x
  · simp [h, hd.mpr h]
  · have h' : ¬ Diff5 a d b e x := fun hh => h (hd.mp hh)
    simp [h, h']

theorem sumDiff5_swap34 (n : Nat) (f : Fin n → Fin n → Fin n → Fin n → Fin n → Int) :
    sumDiff5 n (fun a b d e x => f a b e d x) = sumDiff5 n f := by
  unfold sumDiff5
  apply sumFin_congr; intro a; apply sumFin_congr; intro b
  rw [sumFin_swap]
  apply sumFin_congr; intro d; apply sumFin_congr; intro e; apply sumFin_congr; intro x
  have hd : Diff5 a b e d x ↔ Diff5 a b d e x := by
    unfold Diff5 Diff4
    constructor
    · rintro ⟨⟨h1,h2,h3,h4,h5,h6⟩,h7,h8,h9,h10⟩; exact ⟨⟨h1,h3,h2,h5,h4,h6.symm⟩,h7,h8,h10,h9⟩
    · rintro ⟨⟨h1,h2,h3,h4,h5,h6⟩,h7,h8,h9,h10⟩; exact ⟨⟨h1,h3,h2,h5,h4,h6.symm⟩,h7,h8,h10,h9⟩
  by_cases h : Diff5 a b d e x
  · simp [h, hd.mpr h]
  · have h' : ¬ Diff5 a b e d x := fun hh => h (hd.mp hh)
    simp [h, h']

theorem sumDiff5_swap45 (n : Nat) (f : Fin n → Fin n → Fin n → Fin n → Fin n → Int) :
    sumDiff5 n (fun a b d e x => f a b d x e) = sumDiff5 n f := by
  unfold sumDiff5
  apply sumFin_congr; intro a; apply sumFin_congr; intro b; apply sumFin_congr; intro d
  rw [sumFin_swap]
  apply sumFin_congr; intro e; apply sumFin_congr; intro x
  have hd : Diff5 a b d x e ↔ Diff5 a b d e x := by
    unfold Diff5 Diff4
    constructor
    · rintro ⟨⟨h1,h2,h3,h4,h5,h6⟩,h7,h8,h9,h10⟩; exact ⟨⟨h1,h2,h7,h4,h8,h9⟩,h3,h5,h6,h10.symm⟩
    · rintro ⟨⟨h1,h2,h3,h4,h5,h6⟩,h7,h8,h9,h10⟩; exact ⟨⟨h1,h2,h7,h4,h8,h9⟩,h3,h5,h6,h10.symm⟩
  by_cases h : Diff5 a b d e x
  · simp [h, hd.mpr h]
  · have h' : ¬ Diff5 a b d x e := fun hh => h (hd.mp hh)
    simp [h, h']

theorem sumDiff5_drop5 (n : Nat) (g : Fin n → Fin n → Fin n → Fin n → Int) :
    sumDiff5 n (fun a b d e _ => g a b d e) = ((n : Int) - 4) * sumDiff4 n g := by
  rw [← sumDiff4_mul_left]
  unfold sumDiff5 sumDiff4
  apply sumFin_congr; intro a; apply sumFin_congr; intro b
  apply sumFin_congr; intro d; apply sumFin_congr; intro e
  by_cases hd : Diff4 a b d e
  · rw [ite_pos hd]
    rcases hd with ⟨hab, had, hae, hbd, hbe, hde⟩
    have hinner :
        sumFin n (fun x => if Diff5 a b d e x then g a b d e else 0) =
        sumFin n (fun x => (if x ≠ a ∧ x ≠ b ∧ x ≠ d ∧ x ≠ e then (1 : Int) else 0) * g a b d e) := by
      apply sumFin_congr; intro x
      by_cases hx : x ≠ a ∧ x ≠ b ∧ x ≠ d ∧ x ≠ e
      · have hd5 : Diff5 a b d e x :=
          ⟨⟨hab, had, hae, hbd, hbe, hde⟩, hx.1.symm, hx.2.1.symm, hx.2.2.1.symm, hx.2.2.2.symm⟩
        rw [ite_pos hd5, ite_pos hx, Int.one_mul]
      · have hnot : ¬ Diff5 a b d e x := by
          rintro ⟨_, h1, h2, h3, h4⟩; exact hx ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩
        rw [ite_neg hnot, ite_neg hx, Int.zero_mul]
    rw [hinner, sumFin_mul_right, sumFin_const_ne4 hab had hae hbd hbe hde]
  · rw [ite_neg hd]
    refine (sumFin_congr fun x => ?_).trans (sumFin_zero n)
    have hnot : ¬ Diff5 a b d e x := fun h => hd h.1
    rw [ite_neg hnot]

theorem sumDiff2_const_one (n : Nat) :
    sumDiff2 n (fun _ _ => 1) = (n : Int) * ((n : Int) - 1) := by
  unfold sumDiff2
  have hinner : ∀ u : Fin n,
      sumFin n (fun v => if u ≠ v then (1 : Int) else 0) = (n : Int) - 1 := by
    intro u
    rw [← sumFin_const_ne1 u]
    apply sumFin_congr; intro v
    by_cases hv : v = u
    · subst hv; simp
    · have hu : u ≠ v := Ne.symm hv; simp [hv, hu]
  simp only [hinner, sumFin_const]

theorem sumDiff4_const_one (n : Nat) :
    sumDiff4 n (fun _ _ _ _ => 1) =
    (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) := by
  unfold sumDiff4
  have h1 : ∀ a b d : Fin n,
      sumFin n (fun e => if Diff4 a b d e then (1 : Int) else 0) =
      if a ≠ b ∧ a ≠ d ∧ b ≠ d then (n : Int) - 3 else 0 := by
    intro a b d
    by_cases h3 : a ≠ b ∧ a ≠ d ∧ b ≠ d
    · rw [ite_pos h3]
      rcases h3 with ⟨hab, had, hbd⟩
      rw [← sumFin_const_ne3 hab had hbd]
      apply sumFin_congr; intro e
      by_cases he : e ≠ a ∧ e ≠ b ∧ e ≠ d
      · have hd4 : Diff4 a b d e := ⟨hab, had, he.1.symm, hbd, he.2.1.symm, he.2.2.symm⟩
        rw [ite_pos hd4, ite_pos he]
      · have hnot : ¬ Diff4 a b d e := by
          rintro ⟨_, _, h1, _, h2, h3⟩; exact he ⟨h1.symm, h2.symm, h3.symm⟩
        rw [ite_neg hnot, ite_neg he]
    · rw [ite_neg h3]
      refine (sumFin_congr fun e => ?_).trans (sumFin_zero n)
      have hnot : ¬ Diff4 a b d e := by
        rintro ⟨h1, h2, _, h4, _, _⟩; exact h3 ⟨h1, h2, h4⟩
      rw [ite_neg hnot]
  simp only [h1]
  have h2 : ∀ a b : Fin n,
      sumFin n (fun d => if a ≠ b ∧ a ≠ d ∧ b ≠ d then (n : Int) - 3 else 0) =
      if a ≠ b then ((n : Int) - 2) * ((n : Int) - 3) else 0 := by
    intro a b
    by_cases hab : a ≠ b
    · rw [ite_pos hab]
      have hrew :
          sumFin n (fun d => if a ≠ b ∧ a ≠ d ∧ b ≠ d then (n : Int) - 3 else 0) =
          sumFin n (fun d => (if d ≠ a ∧ d ≠ b then (1 : Int) else 0) * ((n : Int) - 3)) := by
        apply sumFin_congr; intro d
        by_cases hd : d ≠ a ∧ d ≠ b
        · have hcond : a ≠ b ∧ a ≠ d ∧ b ≠ d := ⟨hab, hd.1.symm, hd.2.symm⟩
          rw [ite_pos hcond, ite_pos hd, Int.one_mul]
        · have hnot : ¬ (a ≠ b ∧ a ≠ d ∧ b ≠ d) := by
            rintro ⟨_, h1, h2⟩; exact hd ⟨h1.symm, h2.symm⟩
          rw [ite_neg hnot, ite_neg hd, Int.zero_mul]
      rw [hrew, sumFin_mul_right, sumFin_const_ne2 hab]
    · rw [ite_neg hab]
      refine (sumFin_congr fun d => ?_).trans (sumFin_zero n)
      have hnot : ¬ (a ≠ b ∧ a ≠ d ∧ b ≠ d) := fun ⟨h, _⟩ => hab h
      rw [ite_neg hnot]
  simp only [h2]
  have h3 : ∀ a : Fin n,
      sumFin n (fun b => if a ≠ b then ((n : Int) - 2) * ((n : Int) - 3) else 0) =
      ((n : Int) - 1) * (((n : Int) - 2) * ((n : Int) - 3)) := by
    intro a
    have hrew :
        sumFin n (fun b => if a ≠ b then ((n : Int) - 2) * ((n : Int) - 3) else 0) =
        sumFin n (fun b => (if b ≠ a then (1 : Int) else 0) * (((n : Int) - 2) * ((n : Int) - 3))) := by
      apply sumFin_congr; intro b
      by_cases hb : b = a
      · subst hb; simp
      · have hne : a ≠ b := Ne.symm hb; simp [hb, hne]
    rw [hrew, sumFin_mul_right, sumFin_const_ne1 a]
  simp only [h3, sumFin_const]
  rw [Int.mul_assoc, Int.mul_assoc]

theorem sumDiff5_const_one (n : Nat) :
    sumDiff5 n (fun _ _ _ _ _ => 1) =
    (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * ((n : Int) - 4) := by
  rw [sumDiff5_drop5 n (fun _ _ _ _ => 1), sumDiff4_const_one]
  rw [Int.mul_comm]

/-! ## Section 3: Symmetric 3-Uniform Hypergraphs & Theorem 3.1 (`K_5^(3)` Parity) -/

/-- A 3-argument function `c` is fully symmetric under all permutations of its 3 vertices. -/
def Sym3 {n : Nat} {α : Type} (c : Fin n → Fin n → Fin n → α) : Prop :=
  ∀ a b d, c a b d = c b a d ∧ c a b d = c a d b

theorem sym3_bac {n : Nat} {α : Type} {c : Fin n → Fin n → Fin n → α} (hc : Sym3 c) (a b d : Fin n) :
    c b a d = c a b d := (hc a b d).1.symm

theorem sym3_acb {n : Nat} {α : Type} {c : Fin n → Fin n → Fin n → α} (hc : Sym3 c) (a b d : Fin n) :
    c a d b = c a b d := (hc a b d).2.symm

theorem sym3_bca {n : Nat} {α : Type} {c : Fin n → Fin n → Fin n → α} (hc : Sym3 c) (a b d : Fin n) :
    c b d a = c a b d := by rw [(hc b d a).2, (hc b a d).1]

theorem sym3_cab {n : Nat} {α : Type} {c : Fin n → Fin n → Fin n → α} (hc : Sym3 c) (a b d : Fin n) :
    c d a b = c a b d := by rw [(hc d a b).1, (hc a d b).2]

theorem sym3_cba {n : Nat} {α : Type} {c : Fin n → Fin n → Fin n → α} (hc : Sym3 c) (a b d : Fin n) :
    c d b a = c a b d := by rw [(hc d b a).2, sym3_cab hc]

/-- Sign encoding of a 2-coloring (`true` = Red = `+1`, `false` = Blue = `-1`). -/
def signOf (b : Bool) : Int := if b then 1 else -1

/-- Sum of the 4 triple signs on a 4-tuple `(a, b, d, e)`. -/
def quadSignSum {n : Nat} (c : Fin n → Fin n → Fin n → Bool) (a b d e : Fin n) : Int :=
  signOf (c a b d) + signOf (c a b e) + signOf (c a d e) + signOf (c b d e)

/-- A 2-coloring is `K_4^(3)`-free iff no distinct 4-tuple has all 4 triples the same color. -/
def K4Free {n : Nat} (c : Fin n → Fin n → Fin n → Bool) : Prop :=
  ∀ a b d e, Diff4 a b d e →
    ¬ (c a b d = c a b e ∧ c a b d = c a d e ∧ c a b d = c b d e)

/-- Indicator (`1` or `0`) that a 4-tuple `(a, b, d, e)` is balanced `(2R, 2B)`. -/
def balancedInd {n : Nat} (c : Fin n → Fin n → Fin n → Bool) (a b d e : Fin n) : Int :=
  if quadSignSum c a b d e = 0 then 1 else 0

theorem quadSignSum_ne_four_of_k4Free {n : Nat} {c : Fin n → Fin n → Fin n → Bool}
    (hk4 : K4Free c) {a b d e : Fin n} (hd : Diff4 a b d e) :
    quadSignSum c a b d e = -2 ∨ quadSignSum c a b d e = 0 ∨ quadSignSum c a b d e = 2 := by
  have hnot := hk4 a b d e hd
  unfold quadSignSum signOf
  cases h1 : c a b d <;> cases h2 : c a b e <;> cases h3 : c a d e <;> cases h4 : c b d e
  · exfalso; exact hnot ⟨by rw [h1, h2], by rw [h1, h3], by rw [h1, h4]⟩
  · left; rfl
  · left; rfl
  · right; left; rfl
  · left; rfl
  · right; left; rfl
  · right; left; rfl
  · right; right; rfl
  · left; rfl
  · right; left; rfl
  · right; left; rfl
  · right; right; rfl
  · right; left; rfl
  · right; right; rfl
  · right; right; rfl
  · exfalso; exact hnot ⟨by rw [h1, h2], by rw [h1, h3], by rw [h1, h4]⟩

/-- **Theorem 3.1 (`K_5^(3)` Parity Lemma):**
    In any symmetric `K_4^(3)`-free 2-coloring, every 5 distinct vertices contain at least
    one balanced `(2R, 2B)` 4-subset.
    Proof: `∑_{i=1}^5 S(Q_i) = 2 ∑_{e ∈ C(5,3)} x(e) ≡ 0 (mod 4)`, whereas five unbalanced
    `±2` sums would sum to `2 (mod 4)`. -/
theorem hypergraph_k5_parity_balanced {n : Nat} {c : Fin n → Fin n → Fin n → Bool}
    (hk4 : K4Free c) {a b d e f : Fin n} (h5 : Diff5 a b d e f) :
    1 ≤ balancedInd c b d e f + balancedInd c a d e f + balancedInd c a b e f +
        balancedInd c a b d f + balancedInd c a b d e := by
  rcases h5 with ⟨⟨hab, had, hae, hbd, hbe, hde⟩, haf, hbf, hdf, hef⟩
  have hd1 : Diff4 b d e f := ⟨hbd, hbe, hbf, hde, hdf, hef⟩
  have hd2 : Diff4 a d e f := ⟨had, hae, haf, hde, hdf, hef⟩
  have hd3 : Diff4 a b e f := ⟨hab, hae, haf, hbe, hbf, hef⟩
  have hd4 : Diff4 a b d f := ⟨hab, had, haf, hbd, hbf, hdf⟩
  have hd5 : Diff4 a b d e := ⟨hab, had, hae, hbd, hbe, hde⟩
  have hs1 := quadSignSum_ne_four_of_k4Free hk4 hd1
  have hs2 := quadSignSum_ne_four_of_k4Free hk4 hd2
  have hs3 := quadSignSum_ne_four_of_k4Free hk4 hd3
  have hs4 := quadSignSum_ne_four_of_k4Free hk4 hd4
  have hs5 := quadSignSum_ne_four_of_k4Free hk4 hd5
  have hsum_eq :
      quadSignSum c b d e f + quadSignSum c a d e f + quadSignSum c a b e f +
      quadSignSum c a b d f + quadSignSum c a b d e =
      2 * (signOf (c a b d) + signOf (c a b e) + signOf (c a b f) + signOf (c a d e) +
           signOf (c a d f) + signOf (c a e f) + signOf (c b d e) + signOf (c b d f) +
           signOf (c b e f) + signOf (c d e f)) := by
    unfold quadSignSum; omega
  have hodd : ∀ b : Bool, (signOf b - 1) % 2 = 0 := by
    intro x; cases x <;> decide
  have hT_even :
      (signOf (c a b d) + signOf (c a b e) + signOf (c a b f) + signOf (c a d e) +
       signOf (c a d f) + signOf (c a e f) + signOf (c b d e) + signOf (c b d f) +
       signOf (c b e f) + signOf (c d e f)) % 2 = 0 := by
    have h0 := hodd (c a b d); have h1 := hodd (c a b e); have h2 := hodd (c a b f)
    have h3 := hodd (c a d e); have h4 := hodd (c a d f); have h5 := hodd (c a e f)
    have h6 := hodd (c b d e); have h7 := hodd (c b d f); have h8 := hodd (c b e f)
    have h9 := hodd (c d e f)
    omega
  unfold balancedInd
  by_cases z1 : quadSignSum c b d e f = 0 <;>
  by_cases z2 : quadSignSum c a d e f = 0 <;>
  by_cases z3 : quadSignSum c a b e f = 0 <;>
  by_cases z4 : quadSignSum c a b d f = 0 <;>
  by_cases z5 : quadSignSum c a b d e = 0 <;>
  simp only [z1, z2, z3, z4, z5, ↓reduceIte] <;> omega

/-! ## Section 4: Ridge-Square Identity, `R(4,4;3) ≤ 19`, and Odd-Parity Tightness at `n = 17` -/

/-- Ridge sign sum `s(u, v) = ∑_{w ∉ {u,v}} x(u, v, w)`. -/
def ridgeSum {n : Nat} (c : Fin n → Fin n → Fin n → Bool) (u v : Fin n) : Int :=
  sumFin n fun w => if w ≠ u ∧ w ≠ v then signOf (c u v w) else 0

/-- Total count of balanced `(2R, 2B)` ordered distinct 4-tuples (`= 24 * B_sorted`). -/
def balancedDiff4 {n : Nat} (c : Fin n → Fin n → Fin n → Bool) : Int :=
  sumDiff4 n (fun a b d e => balancedInd c a b d e)

theorem balancedInd_sym_all {n : Nat} {c : Fin n → Fin n → Fin n → Bool} (hc : Sym3 c) :
    (∀ a b d e, balancedInd c b a d e = balancedInd c a b d e) ∧
    (∀ a b d e, balancedInd c a d b e = balancedInd c a b d e) ∧
    (∀ a b d e, balancedInd c a b e d = balancedInd c a b d e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b d e; unfold balancedInd quadSignSum
    rw [sym3_bac hc a b d, sym3_bac hc a b e]
    have h : signOf (c a b d) + signOf (c a b e) + signOf (c b d e) + signOf (c a d e) =
             signOf (c a b d) + signOf (c a b e) + signOf (c a d e) + signOf (c b d e) := by omega
    rw [h]
  · intro a b d e; unfold balancedInd quadSignSum
    rw [sym3_acb hc a b d, sym3_bac hc b d e]
    have h : signOf (c a b d) + signOf (c a d e) + signOf (c a b e) + signOf (c b d e) =
             signOf (c a b d) + signOf (c a b e) + signOf (c a d e) + signOf (c b d e) := by omega
    rw [h]
  · intro a b d e; unfold balancedInd quadSignSum
    rw [sym3_acb hc a d e, sym3_acb hc b d e]
    have h : signOf (c a b e) + signOf (c a b d) + signOf (c a d e) + signOf (c b d e) =
             signOf (c a b d) + signOf (c a b e) + signOf (c a d e) + signOf (c b d e) := by omega
    rw [h]

/-- `K_5^(3)` parity averaging over all distinct 5-tuples:
    `5 * (n - 4) * balancedDiff4 c ≥ n(n-1)(n-2)(n-3)(n-4)`. -/
theorem k5_averaging_balanced_bound {n : Nat} {c : Fin n → Fin n → Fin n → Bool}
    (hc : Sym3 c) (hk4 : K4Free c) :
    (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * ((n : Int) - 4) ≤
    5 * ((n : Int) - 4) * balancedDiff4 c := by
  have h1 : sumDiff5 n (fun _ _ _ _ _ => (1 : Int)) ≤
      sumDiff5 n (fun a b d e f =>
        balancedInd c b d e f + balancedInd c a d e f + balancedInd c a b e f +
        balancedInd c a b d f + balancedInd c a b d e) :=
    sumDiff5_le (fun a b d e f h5 => hypergraph_k5_parity_balanced hk4 h5)
  rw [sumDiff5_const_one] at h1
  rw [sumDiff5_add, sumDiff5_add, sumDiff5_add, sumDiff5_add] at h1
  have ht5 : sumDiff5 n (fun a b d e _ => balancedInd c a b d e) =
      ((n : Int) - 4) * balancedDiff4 c := sumDiff5_drop5 n (balancedInd c)
  have ht4 : sumDiff5 n (fun a b d _ f => balancedInd c a b d f) =
      ((n : Int) - 4) * balancedDiff4 c := by
    have h := sumDiff5_swap45 n (fun a b d e _ => balancedInd c a b d e)
    rw [h, ht5]
  have ht3 : sumDiff5 n (fun a b _ e f => balancedInd c a b e f) =
      ((n : Int) - 4) * balancedDiff4 c := by
    have h := sumDiff5_swap34 n (fun a b d _ f => balancedInd c a b d f)
    rw [h, ht4]
  have ht2 : sumDiff5 n (fun a _ d e f => balancedInd c a d e f) =
      ((n : Int) - 4) * balancedDiff4 c := by
    have h := sumDiff5_swap23 n (fun a b _ e f => balancedInd c a b e f)
    rw [h, ht3]
  have ht1 : sumDiff5 n (fun _ b d e f => balancedInd c b d e f) =
      ((n : Int) - 4) * balancedDiff4 c := by
    have h := sumDiff5_swap12 n (fun a _ d e f => balancedInd c a d e f)
    rw [h, ht2]
  have _ := hc
  have hsum :
      sumDiff5 n (fun _ b d e f => balancedInd c b d e f) +
      sumDiff5 n (fun a _ d e f => balancedInd c a d e f) +
      sumDiff5 n (fun a b _ e f => balancedInd c a b e f) +
      sumDiff5 n (fun a b d _ f => balancedInd c a b d f) +
      sumDiff5 n (fun a b d e _ => balancedInd c a b d e) =
      5 * ((n : Int) - 4) * balancedDiff4 c := by
    rw [ht1, ht2, ht3, ht4, ht5, Int.mul_assoc]
    omega
  exact Int.le_trans h1 (Int.le_of_eq hsum)

/-- Expanding `ridgeSum c u v ^ 2 - (n - 2)` into off-diagonal pairwise triple sign products. -/
theorem ridgeSum_sq_sub {n : Nat} (c : Fin n → Fin n → Fin n → Bool) {u v : Fin n} (huv : u ≠ v) :
    ridgeSum c u v * ridgeSum c u v - ((n : Int) - 2) =
    sumFin n fun w1 => sumFin n fun w2 =>
      if Diff4 u v w1 w2 then signOf (c u v w1) * signOf (c u v w2) else 0 := by
  unfold ridgeSum
  rw [← sumFin_mul_right]
  have hexp :
      sumFin n (fun w1 =>
        (if w1 ≠ u ∧ w1 ≠ v then signOf (c u v w1) else 0) *
        sumFin n (fun w2 => if w2 ≠ u ∧ w2 ≠ v then signOf (c u v w2) else 0)) =
      sumFin n (fun w1 => sumFin n (fun w2 =>
        (if w1 ≠ u ∧ w1 ≠ v then signOf (c u v w1) else 0) *
        (if w2 ≠ u ∧ w2 ≠ v then signOf (c u v w2) else 0))) := by
    apply sumFin_congr; intro w1
    rw [← sumFin_mul_left]
  rw [hexp]
  have hsplit : ∀ w1 w2 : Fin n,
      (if w1 ≠ u ∧ w1 ≠ v then signOf (c u v w1) else 0) *
      (if w2 ≠ u ∧ w2 ≠ v then signOf (c u v w2) else 0) =
      (if w1 ≠ u ∧ w1 ≠ v ∧ w2 = w1 then (1 : Int) else 0) +
      (if Diff4 u v w1 w2 then signOf (c u v w1) * signOf (c u v w2) else 0) := by
    intro w1 w2
    by_cases h1 : w1 ≠ u ∧ w1 ≠ v
    · by_cases h2 : w2 ≠ u ∧ w2 ≠ v
      · by_cases heq : w2 = w1
        · subst heq
          have hnot : ¬ Diff4 u v w2 w2 := by rintro ⟨_,_,_,_,_,h⟩; exact h rfl
          have hsq : signOf (c u v w2) * signOf (c u v w2) = 1 := by
            unfold signOf; cases c u v w2 <;> rfl
          simp [h1.1, h1.2, hnot, hsq]
        · have hd4 : Diff4 u v w1 w2 :=
            ⟨huv, h1.1.symm, h2.1.symm, h1.2.symm, h2.2.symm, Ne.symm heq⟩
          simp [h1.1, h1.2, h2.1, h2.2, heq, hd4]
      · have hnot : ¬ Diff4 u v w1 w2 := by
          rintro ⟨_,_,h3,_,h5,_⟩; exact h2 ⟨h3.symm, h5.symm⟩
        have hneq : w2 ≠ w1 := by intro h; subst h; exact h2 h1
        simp [h1.1, h1.2, h2, hnot, hneq]
    · have hnot : ¬ Diff4 u v w1 w2 := by
        rintro ⟨_,h2,_,h4,_,_⟩; exact h1 ⟨h2.symm, h4.symm⟩
      have hnot3 : ¬ (w1 ≠ u ∧ w1 ≠ v ∧ w2 = w1) := fun ⟨a, b, _⟩ => h1 ⟨a, b⟩
      rw [ite_neg h1, ite_neg hnot3, ite_neg hnot, Int.zero_mul]; rfl
  have hsum_split :
      sumFin n (fun w1 => sumFin n (fun w2 =>
        (if w1 ≠ u ∧ w1 ≠ v then signOf (c u v w1) else 0) *
        (if w2 ≠ u ∧ w2 ≠ v then signOf (c u v w2) else 0))) =
      sumFin n (fun w1 => sumFin n (fun w2 => if w1 ≠ u ∧ w1 ≠ v ∧ w2 = w1 then (1 : Int) else 0)) +
      sumFin n (fun w1 => sumFin n (fun w2 => if Diff4 u v w1 w2 then signOf (c u v w1) * signOf (c u v w2) else 0)) := by
    simp only [hsplit, sumFin_add]
  rw [hsum_split]
  have hdiag :
      sumFin n (fun w1 => sumFin n (fun w2 => if w1 ≠ u ∧ w1 ≠ v ∧ w2 = w1 then (1 : Int) else 0)) =
      (n : Int) - 2 := by
    have hi : ∀ w1 : Fin n,
        sumFin n (fun w2 => if w1 ≠ u ∧ w1 ≠ v ∧ w2 = w1 then (1 : Int) else 0) =
        if w1 ≠ u ∧ w1 ≠ v then (1 : Int) else 0 := by
      intro w1
      by_cases h1 : w1 ≠ u ∧ w1 ≠ v
      · rw [ite_pos h1]
        have heq : (fun w2 : Fin n => if w1 ≠ u ∧ w1 ≠ v ∧ w2 = w1 then (1 : Int) else 0) =
            (fun w2 => if w2 = w1 then (1 : Int) else 0) := by
          funext w2; by_cases hw : w2 = w1
          · rw [ite_pos ⟨h1.1, h1.2, hw⟩, ite_pos hw]
          · rw [ite_neg (fun ⟨_,_,h⟩ => hw h), ite_neg hw]
        rw [heq]
        exact sumFin_single n w1 1
      · rw [ite_neg h1]
        refine (sumFin_congr fun w2 => ?_).trans (sumFin_zero n)
        have hnot : ¬ (w1 ≠ u ∧ w1 ≠ v ∧ w2 = w1) := fun ⟨a, b, _⟩ => h1 ⟨a, b⟩
        rw [ite_neg hnot]
    simp only [hi]
    exact sumFin_const_ne2 huv
  rw [hdiag]; omega

/-- Pointwise 6-pair product identity on any `K_4^(3)`-free 4-tuple:
    `t1*t2 + t1*t3 + t2*t3 + t1*t4 + t2*t4 + t3*t4 = -2 * balancedInd`. -/
theorem quad_six_products_eq {n : Nat} {c : Fin n → Fin n → Fin n → Bool}
    (hk4 : K4Free c) {a b d e : Fin n} (hd : Diff4 a b d e) :
    signOf (c a b d) * signOf (c a b e) +
    signOf (c a b d) * signOf (c a d e) +
    signOf (c a b e) * signOf (c a d e) +
    signOf (c a b d) * signOf (c b d e) +
    signOf (c a b e) * signOf (c b d e) +
    signOf (c a d e) * signOf (c b d e) =
    -2 * balancedInd c a b d e := by
  have hnot := hk4 a b d e hd
  unfold balancedInd quadSignSum signOf
  cases h1 : c a b d <;> cases h2 : c a b e <;> cases h3 : c a d e <;> cases h4 : c b d e
  · exfalso; exact hnot ⟨by rw [h1, h2], by rw [h1, h3], by rw [h1, h4]⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exfalso; exact hnot ⟨by rw [h1, h2], by rw [h1, h3], by rw [h1, h4]⟩

/-- **Theorem 3.2a (Exact Integer Ridge-Square Identity):**
    For every symmetric `K_4^(3)`-free 2-coloring `c` of `K_n^(3)`:
      `3 * ∑_{u ≠ v} (s(u,v)^2 - (n - 2)) = - balancedDiff4 c`. -/
theorem ridge_square_identity {n : Nat} {c : Fin n → Fin n → Fin n → Bool}
    (hc : Sym3 c) (hk4 : K4Free c) :
    3 * sumDiff2 n (fun u v => ridgeSum c u v * ridgeSum c u v - ((n : Int) - 2)) =
    - balancedDiff4 c := by
  have h1 : sumDiff2 n (fun u v => ridgeSum c u v * ridgeSum c u v - ((n : Int) - 2)) =
      sumDiff4 n (fun a b d e => signOf (c a b d) * signOf (c a b e)) := by
    unfold sumDiff2 sumDiff4
    apply sumFin_congr; intro u; apply sumFin_congr; intro v
    by_cases huv : u ≠ v
    · rw [ite_pos huv]
      exact ridgeSum_sq_sub c huv
    · rw [ite_neg huv]
      symm
      refine (sumFin_congr fun w1 => ?_).trans (sumFin_zero n)
      refine (sumFin_congr fun w2 => ?_).trans (sumFin_zero n)
      have hnot : ¬ Diff4 u v w1 w2 := fun h => huv h.1
      rw [ite_neg hnot]
  let S := sumDiff4 n (fun a b d e => signOf (c a b d) * signOf (c a b e))
  -- Show all 6 pair-product sums equal S via adjacent transpositions of sumDiff4
  have hp2 : sumDiff4 n (fun a b d e => signOf (c a b d) * signOf (c a d e)) = S := by
    have h := sumDiff4_swap23 n (fun a b d e => signOf (c a b d) * signOf (c a b e))
    dsimp only [S]
    rw [← h]
    apply sumDiff4_congr; intro a b d e _
    rw [sym3_acb hc a b d]
  have hp3 : sumDiff4 n (fun a b d e => signOf (c a b e) * signOf (c a d e)) = S := by
    have h := sumDiff4_swap34 n (fun a b d e => signOf (c a b d) * signOf (c a d e))
    rw [← hp2, ← h]
    apply sumDiff4_congr; intro a b d e _
    rw [sym3_acb hc a d e]
  have hp4 : sumDiff4 n (fun a b d e => signOf (c a b d) * signOf (c b d e)) = S := by
    have h := sumDiff4_swap12 n (fun a b d e => signOf (c a b d) * signOf (c a d e))
    rw [← hp2, ← h]
    apply sumDiff4_congr; intro a b d e _
    rw [sym3_bac hc a b d]
  have hp5 : sumDiff4 n (fun a b d e => signOf (c a b e) * signOf (c b d e)) = S := by
    have h := sumDiff4_swap12 n (fun a b d e => signOf (c a b e) * signOf (c a d e))
    rw [← hp3, ← h]
    apply sumDiff4_congr; intro a b d e _
    rw [sym3_bac hc a b e]
  have hp6 : sumDiff4 n (fun a b d e => signOf (c a d e) * signOf (c b d e)) = S := by
    have h := sumDiff4_swap23 n (fun a b d e => signOf (c a b e) * signOf (c b d e))
    rw [← hp5, ← h]
    apply sumDiff4_congr; intro a b d e _
    rw [sym3_bac hc b d e]
  have h6 : 6 * S = -2 * balancedDiff4 c := by
    have hadd : 6 * S =
        sumDiff4 n (fun a b d e =>
          signOf (c a b d) * signOf (c a b e) +
          signOf (c a b d) * signOf (c a d e) +
          signOf (c a b e) * signOf (c a d e) +
          signOf (c a b d) * signOf (c b d e) +
          signOf (c a b e) * signOf (c b d e) +
          signOf (c a d e) * signOf (c b d e)) := by
      rw [sumDiff4_add, sumDiff4_add, sumDiff4_add, sumDiff4_add, sumDiff4_add]
      rw [hp2, hp3, hp4, hp5, hp6]
      omega
    rw [hadd]
    unfold balancedDiff4
    rw [← sumDiff4_mul_left]
    exact sumDiff4_congr (fun a b d e hd => quad_six_products_eq hk4 hd)
  rw [h1]
  change 3 * S = - balancedDiff4 c
  omega

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat k => exact Int.natCast_nonneg (k * k)
  | negSucc k =>
    change 0 ≤ Int.ofNat ((k + 1) * (k + 1))
    exact Int.natCast_nonneg _

theorem int_sq_ge_one_of_ne_zero {x : Int} (hx : x ≠ 0) : 1 ≤ x * x := by
  cases x with
  | ofNat k =>
    cases k with
    | zero => exact absurd rfl hx
    | succ m =>
      have : 1 ≤ (m + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m)
      exact Int.ofNat_le.mpr this
  | negSucc k =>
    change 1 ≤ Int.ofNat ((k + 1) * (k + 1))
    have : 1 ≤ (k + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
    exact Int.ofNat_le.mpr this

/-- **Theorem 3.2b (Pure-Kernel Bound `R(4, 4; 3) ≤ 19`):**
    Every symmetric `K_4^(3)`-free 2-coloring of `K_n^(3)` has `n ≤ 18`.
    Hence `R(4, 4; 3) ≤ 19` (over 8.5× below Erdős–Rado `R(6,6)+1 = 161`). -/
theorem R_4_4_3_le_19 {n : Nat} {c : Fin n → Fin n → Fin n → Bool}
    (hc : Sym3 c) (hk4 : K4Free c) : n ≤ 18 := by
  by_cases hle : n ≤ 18
  · exact hle
  · exfalso
    have hn19 : 19 ≤ n := by omega
    have hridge := ridge_square_identity hc hk4
    have hlb_sum : - ((n : Int) * ((n : Int) - 1) * ((n : Int) - 2)) ≤
        sumDiff2 n (fun u v => ridgeSum c u v * ridgeSum c u v - ((n : Int) - 2)) := by
      have hle2 : sumDiff2 n (fun _ _ => -((n : Int) - 2)) ≤
          sumDiff2 n (fun u v => ridgeSum c u v * ridgeSum c u v - ((n : Int) - 2)) := by
        unfold sumDiff2
        apply sumFin_le; intro u; apply sumFin_le; intro v
        by_cases huv : u ≠ v
        · rw [ite_pos huv, ite_pos huv]
          dsimp only
          have hsq := int_sq_nonneg (ridgeSum c u v)
          omega
        · rw [ite_neg huv, ite_neg huv]; exact Int.le_refl 0
      have hconst : sumDiff2 n (fun _ _ => -((n : Int) - 2)) =
          - ((n : Int) * ((n : Int) - 1) * ((n : Int) - 2)) := by
        have hrew : sumDiff2 n (fun _ _ => -((n : Int) - 2)) =
            (-((n : Int) - 2)) * sumDiff2 n (fun _ _ => 1) := by
          unfold sumDiff2
          have hp : ∀ u v : Fin n, (if u ≠ v then -((n : Int) - 2) else 0) =
              (-((n : Int) - 2)) * (if u ≠ v then (1 : Int) else 0) := by
            intro u v; by_cases huv : u ≠ v <;> simp [huv]
          simp only [hp, sumFin_mul_left]
        rw [hrew, sumDiff2_const_one]
        rw [Int.neg_mul, Int.mul_comm]
      rw [hconst] at hle2
      exact hle2
    have hB_ub : balancedDiff4 c ≤ 3 * ((n : Int) * ((n : Int) - 1) * ((n : Int) - 2)) := by
      omega
    have havg := k5_averaging_balanced_bound hc hk4
    have hmul : 5 * ((n : Int) - 4) * balancedDiff4 c ≤
        5 * ((n : Int) - 4) * (3 * ((n : Int) * ((n : Int) - 1) * ((n : Int) - 2))) := by
      have hpos : 0 ≤ 5 * ((n : Int) - 4) := by omega
      exact Int.mul_le_mul_of_nonneg_left hB_ub hpos
    have hcomb :
        (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * ((n : Int) - 4) ≤
        15 * ((n : Int) * ((n : Int) - 1) * ((n : Int) - 2)) * ((n : Int) - 4) := by
      have hrhs :
          5 * ((n : Int) - 4) * (3 * ((n : Int) * ((n : Int) - 1) * ((n : Int) - 2))) =
          15 * ((n : Int) * ((n : Int) - 1) * ((n : Int) - 2)) * ((n : Int) - 4) := by
        let A := (n : Int) * ((n : Int) - 1) * ((n : Int) - 2)
        change 5 * ((n : Int) - 4) * (3 * A) = 15 * A * ((n : Int) - 4)
        calc 5 * ((n : Int) - 4) * (3 * A)
            = 5 * (((n : Int) - 4) * (3 * A)) := Int.mul_assoc _ _ _
          _ = 5 * (3 * (A * ((n : Int) - 4))) := by
              rw [Int.mul_comm ((n : Int) - 4) (3 * A), Int.mul_assoc 3 A ((n : Int) - 4)]
          _ = (5 * 3) * (A * ((n : Int) - 4)) := (Int.mul_assoc _ _ _).symm
          _ = 15 * A * ((n : Int) - 4) := by rw [← Int.mul_assoc]; rfl
      omega
    have hposA : 0 < (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) := by
      have h1 : 0 < (n : Int) := by omega
      have h2 : 0 < (n : Int) - 1 := by omega
      have h3 : 0 < (n : Int) - 2 := by omega
      exact Int.mul_pos (Int.mul_pos h1 h2) h3
    have hpos4 : 0 < (n : Int) - 4 := by omega
    have hdiff :
        0 < ((n : Int) * ((n : Int) - 1) * ((n : Int) - 2)) * (((n : Int) - 3) - 15) * ((n : Int) - 4) := by
      have h16 : 0 < ((n : Int) - 3) - 15 := by omega
      exact Int.mul_pos (Int.mul_pos hposA h16) hpos4
    have hexpand :
        ((n : Int) * ((n : Int) - 1) * ((n : Int) - 2)) * (((n : Int) - 3) - 15) * ((n : Int) - 4) =
        (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * ((n : Int) - 4) -
        15 * ((n : Int) * ((n : Int) - 1) * ((n : Int) - 2)) * ((n : Int) - 4) := by
      let A := (n : Int) * ((n : Int) - 1) * ((n : Int) - 2)
      change A * (((n : Int) - 3) - 15) * ((n : Int) - 4) =
          A * ((n : Int) - 3) * ((n : Int) - 4) - 15 * A * ((n : Int) - 4)
      rw [Int.mul_sub A ((n : Int) - 3) 15, Int.sub_mul (A * ((n : Int) - 3)) (A * 15) ((n : Int) - 4),
          Int.mul_comm A 15]
    omega

/-- Odd-parity integrality: when `n` is odd, every ridge sum `s(u, v)` is odd, hence `s(u,v)^2 ≥ 1`. -/
theorem odd_ridge_sq_ge_one {n : Nat} (hodd : n % 2 = 1) (c : Fin n → Fin n → Fin n → Bool)
    {u v : Fin n} (huv : u ≠ v) :
    1 ≤ ridgeSum c u v * ridgeSum c u v := by
  have heven : (sumFin n fun w => if w ≠ u ∧ w ≠ v then signOf (c u v w) - 1 else 0) % 2 = 0 := by
    apply sumFin_even
    intro w
    by_cases hw : w ≠ u ∧ w ≠ v
    · rw [ite_pos hw]
      unfold signOf
      cases c u v w <;> decide
    · rw [ite_neg hw]; decide
  have hsub : (sumFin n fun w => if w ≠ u ∧ w ≠ v then signOf (c u v w) - 1 else 0) =
      ridgeSum c u v - ((n : Int) - 2) := by
    have hrew : (fun w : Fin n => if w ≠ u ∧ w ≠ v then signOf (c u v w) - 1 else 0) =
        (fun w => (if w ≠ u ∧ w ≠ v then signOf (c u v w) else 0) -
                  (if w ≠ u ∧ w ≠ v then (1 : Int) else 0)) := by
      funext w; by_cases hw : w ≠ u ∧ w ≠ v <;> simp [hw]
    rw [hrew, sumFin_sub, sumFin_const_ne2 huv]; rfl
  rw [hsub] at heven
  have hne : ridgeSum c u v ≠ 0 := by omega
  exact int_sq_ge_one_of_ne_zero hne

/-- **Theorem 3.2c (Odd-Parity Ridge Tightness at `n = 17`, Paley-17 Extremality):**
    In any symmetric `K_4^(3)`-free 2-coloring on `n = 17` vertices:
    1. Every ridge `u ≠ v` has `s(u, v)^2 = 1` (i.e., exact `8R, 7B` or `7R, 8B` split!).
    2. The count of balanced ordered 4-tuples is pinned to EXACTLY `11,424` (`476` unordered 4-sets). -/
theorem odd_parity_ridge_tightness_17 {c : Fin 17 → Fin 17 → Fin 17 → Bool}
    (hc : Sym3 c) (hk4 : K4Free c) :
    balancedDiff4 c = 11424 ∧ ∀ u v : Fin 17, u ≠ v → ridgeSum c u v * ridgeSum c u v = 1 := by
  have hridge := ridge_square_identity hc hk4
  have havg := k5_averaging_balanced_bound hc hk4
  -- Lower bound on balancedDiff4 from K_5 averaging: 5 * 13 * B ≥ 17 * 16 * 15 * 14 * 13
  have hB_ge : 11424 ≤ balancedDiff4 c := by
    have hnum : ((17 : Nat) : Int) * (((17 : Nat) : Int) - 1) * (((17 : Nat) : Int) - 2) *
        (((17 : Nat) : Int) - 3) * (((17 : Nat) : Int) - 4) = 742560 := by decide
    have h13 : 5 * (((17 : Nat) : Int) - 4) = 65 := by decide
    rw [hnum, h13] at havg
    omega
  -- Express ridge-square excess above 1 as a nonnegative sum
  let excess : Fin 17 → Fin 17 → Int := fun u v =>
    if u ≠ v then ridgeSum c u v * ridgeSum c u v - 1 else 0
  have hex_ge : ∀ u v : Fin 17, 0 ≤ excess u v := by
    intro u v
    dsimp only [excess]
    by_cases huv : u ≠ v
    · rw [ite_pos huv]
      have h1 := odd_ridge_sq_ge_one (by decide : 17 % 2 = 1) c huv
      omega
    · rw [ite_neg huv]; exact Int.le_refl 0
  have hsum_rel :
      sumDiff2 17 (fun u v => ridgeSum c u v * ridgeSum c u v - (((17 : Nat) : Int) - 2)) =
      (sumFin 17 fun u => sumFin 17 fun v => excess u v) - 3808 := by
    have hsplit :
        sumDiff2 17 (fun u v => ridgeSum c u v * ridgeSum c u v - (((17 : Nat) : Int) - 2)) =
        (sumFin 17 fun u => sumFin 17 fun v => excess u v) -
        sumDiff2 17 (fun _ _ => (14 : Int)) := by
      unfold sumDiff2
      rw [← sumFin_sub]
      apply sumFin_congr; intro u
      rw [← sumFin_sub]
      apply sumFin_congr; intro v
      dsimp only [excess]
      by_cases huv : u ≠ v <;> simp [huv] <;> omega
    have h14 : sumDiff2 17 (fun _ _ => (14 : Int)) = 3808 := by
      have hrew : sumDiff2 17 (fun _ _ => (14 : Int)) = 14 * sumDiff2 17 (fun _ _ => 1) := by
        unfold sumDiff2
        have hp : ∀ u v : Fin 17, (if u ≠ v then (14 : Int) else 0) =
            14 * (if u ≠ v then (1 : Int) else 0) := by
          intro u v; by_cases huv : u ≠ v <;> simp [huv]
        simp only [hp, sumFin_mul_left]
      rw [hrew, sumDiff2_const_one]
      decide
    rw [hsplit, h14]
  rw [hsum_rel] at hridge
  have hex_sum_ge : 0 ≤ sumFin 17 fun u => sumFin 17 fun v => excess u v :=
    sumFin_nonneg (fun u => sumFin_nonneg (fun v => hex_ge u v))
  have hB_eq : balancedDiff4 c = 11424 := by omega
  have hex_sum_zero : (sumFin 17 fun u => sumFin 17 fun v => excess u v) = 0 := by omega
  refine ⟨hB_eq, ?_⟩
  intro u v huv
  have hu_zero := sumFin_eq_zero_of_nonneg (fun u' => sumFin_nonneg (fun v' => hex_ge u' v')) hex_sum_zero u
  have hv_zero := sumFin_eq_zero_of_nonneg (fun v' => hex_ge u v') hu_zero v
  dsimp only [excess] at hv_zero
  rw [ite_pos huv] at hv_zero
  omega

/-! ## Section 5: Theorem 3.3 — Exact Link-Triangle ↔ 4-Set Conservation Laws -/

def boolToNat (b : Bool) : Nat := if b then 1 else 0

/-- Number of Red (`true`) triples in the 4-tuple `(a, b, d, e)`. -/
def quadRedNum {n : Nat} (c : Fin n → Fin n → Fin n → Bool) (a b d e : Fin n) : Nat :=
  boolToNat (c a b d) + boolToNat (c a b e) + boolToNat (c a d e) + boolToNat (c b d e)

/-- Number of Red (`true`) edges in the link triangle `{a, b, d}` of vertex `v`. -/
def linkTriRedNum {n : Nat} (c : Fin n → Fin n → Fin n → Bool) (v a b d : Fin n) : Nat :=
  boolToNat (c v a b) + boolToNat (c v a d) + boolToNat (c v b d)

def quadRedCount {n : Nat} (c : Fin n → Fin n → Fin n → Bool) (k : Nat) : Int :=
  sumDiff4 n (fun a b d e => if quadRedNum c a b d e = k then 1 else 0)

def linkTriCount {n : Nat} (c : Fin n → Fin n → Fin n → Bool) (j : Nat) : Int :=
  sumDiff4 n (fun v a b d => if linkTriRedNum c v a b d = j then 1 else 0)

theorem link_quad_pointwise_3 {n : Nat} {c : Fin n → Fin n → Fin n → Bool}
    (hc : Sym3 c) (a b d e : Fin n) :
    (if linkTriRedNum c a b d e = 3 then (1 : Int) else 0) +
    (if linkTriRedNum c b a d e = 3 then (1 : Int) else 0) +
    (if linkTriRedNum c d a b e = 3 then (1 : Int) else 0) +
    (if linkTriRedNum c e a b d = 3 then (1 : Int) else 0) =
    4 * (if quadRedNum c a b d e = 4 then (1 : Int) else 0) +
        (if quadRedNum c a b d e = 3 then (1 : Int) else 0) := by
  unfold linkTriRedNum quadRedNum
  rw [sym3_bac hc a b d, sym3_bac hc a b e, sym3_cab hc a b d, sym3_bac hc a d e,
      sym3_bac hc b d e, sym3_cab hc a b e, sym3_cab hc a d e, sym3_cab hc b d e]
  cases c a b d <;> cases c a b e <;> cases c a d e <;> cases c b d e <;> rfl

theorem link_quad_pointwise_2 {n : Nat} {c : Fin n → Fin n → Fin n → Bool}
    (hc : Sym3 c) (a b d e : Fin n) :
    (if linkTriRedNum c a b d e = 2 then (1 : Int) else 0) +
    (if linkTriRedNum c b a d e = 2 then (1 : Int) else 0) +
    (if linkTriRedNum c d a b e = 2 then (1 : Int) else 0) +
    (if linkTriRedNum c e a b d = 2 then (1 : Int) else 0) =
    3 * (if quadRedNum c a b d e = 3 then (1 : Int) else 0) +
    2 * (if quadRedNum c a b d e = 2 then (1 : Int) else 0) := by
  unfold linkTriRedNum quadRedNum
  rw [sym3_bac hc a b d, sym3_bac hc a b e, sym3_cab hc a b d, sym3_bac hc a d e,
      sym3_bac hc b d e, sym3_cab hc a b e, sym3_cab hc a d e, sym3_cab hc b d e]
  cases c a b d <;> cases c a b e <;> cases c a d e <;> cases c b d e <;> rfl

theorem link_quad_pointwise_1 {n : Nat} {c : Fin n → Fin n → Fin n → Bool}
    (hc : Sym3 c) (a b d e : Fin n) :
    (if linkTriRedNum c a b d e = 1 then (1 : Int) else 0) +
    (if linkTriRedNum c b a d e = 1 then (1 : Int) else 0) +
    (if linkTriRedNum c d a b e = 1 then (1 : Int) else 0) +
    (if linkTriRedNum c e a b d = 1 then (1 : Int) else 0) =
    2 * (if quadRedNum c a b d e = 2 then (1 : Int) else 0) +
    3 * (if quadRedNum c a b d e = 1 then (1 : Int) else 0) := by
  unfold linkTriRedNum quadRedNum
  rw [sym3_bac hc a b d, sym3_bac hc a b e, sym3_cab hc a b d, sym3_bac hc a d e,
      sym3_bac hc b d e, sym3_cab hc a b e, sym3_cab hc a d e, sym3_cab hc b d e]
  cases c a b d <;> cases c a b e <;> cases c a d e <;> cases c b d e <;> rfl

theorem link_quad_pointwise_0 {n : Nat} {c : Fin n → Fin n → Fin n → Bool}
    (hc : Sym3 c) (a b d e : Fin n) :
    (if linkTriRedNum c a b d e = 0 then (1 : Int) else 0) +
    (if linkTriRedNum c b a d e = 0 then (1 : Int) else 0) +
    (if linkTriRedNum c d a b e = 0 then (1 : Int) else 0) +
    (if linkTriRedNum c e a b d = 0 then (1 : Int) else 0) =
        (if quadRedNum c a b d e = 1 then (1 : Int) else 0) +
    4 * (if quadRedNum c a b d e = 0 then (1 : Int) else 0) := by
  unfold linkTriRedNum quadRedNum
  rw [sym3_bac hc a b d, sym3_bac hc a b e, sym3_cab hc a b d, sym3_bac hc a d e,
      sym3_bac hc b d e, sym3_cab hc a b e, sym3_cab hc a d e, sym3_cab hc b d e]
  cases c a b d <;> cases c a b e <;> cases c a d e <;> cases c b d e <;> rfl

/-- Helper: averaging the 4 vertex-link slots inside `sumDiff4` equals `4 * sumDiff4 f`. -/
theorem sumDiff4_four_slots {n : Nat} (f : Fin n → Fin n → Fin n → Fin n → Int) :
    sumDiff4 n (fun a b d e => f a b d e + f b a d e + f d a b e + f e a b d) =
    4 * sumDiff4 n f := by
  rw [sumDiff4_add, sumDiff4_add, sumDiff4_add]
  have h2 : sumDiff4 n (fun a b d e => f b a d e) = sumDiff4 n f := sumDiff4_swap12 n f
  have h3 : sumDiff4 n (fun a b d e => f d a b e) = sumDiff4 n f := by
    have ha := sumDiff4_swap23 n (fun a b d e => f b a d e)
    rw [ha, h2]
  have h4 : sumDiff4 n (fun a b d e => f e a b d) = sumDiff4 n f := by
    have ha := sumDiff4_swap34 n (fun a b d e => f d a b e)
    rw [ha, h3]
  rw [h2, h3, h4]
  omega

/-- **Theorem 3.3 (Exact Link-Triangle ↔ 4-Set Conservation Laws):**
    For EVERY symmetric 2-coloring `c` of `K_n^(3)`:
    - `4 * L_3 = 4 * Q_4 + Q_3`
    - `4 * L_2 = 3 * Q_3 + 2 * Q_2`
    - `4 * L_1 = 2 * Q_2 + 3 * Q_1`
    - `4 * L_0 = Q_1 + 4 * Q_0`
    (In unordered sorted counts, `L_j_sorted = L_j / 6` and `Q_k_sorted = Q_k / 24`, so
    dividing by 24 gives `∑_v RRR(v) = 4 q_4 + q_3`, `∑_v RRB(v) = 3 q_3 + 2 q_2`, etc.) -/
theorem link_triangle_4set_conservation {n : Nat} {c : Fin n → Fin n → Fin n → Bool}
    (hc : Sym3 c) :
    (4 * linkTriCount c 3 = 4 * quadRedCount c 4 + quadRedCount c 3) ∧
    (4 * linkTriCount c 2 = 3 * quadRedCount c 3 + 2 * quadRedCount c 2) ∧
    (4 * linkTriCount c 1 = 2 * quadRedCount c 2 + 3 * quadRedCount c 1) ∧
    (4 * linkTriCount c 0 = quadRedCount c 1 + 4 * quadRedCount c 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold linkTriCount quadRedCount
    rw [← sumDiff4_four_slots]
    rw [sumDiff4_congr (fun a b d e _ => link_quad_pointwise_3 hc a b d e)]
    rw [sumDiff4_add, sumDiff4_mul_left]
  · unfold linkTriCount quadRedCount
    rw [← sumDiff4_four_slots]
    rw [sumDiff4_congr (fun a b d e _ => link_quad_pointwise_2 hc a b d e)]
    rw [sumDiff4_add, sumDiff4_mul_left, sumDiff4_mul_left]
  · unfold linkTriCount quadRedCount
    rw [← sumDiff4_four_slots]
    rw [sumDiff4_congr (fun a b d e _ => link_quad_pointwise_1 hc a b d e)]
    rw [sumDiff4_add, sumDiff4_mul_left, sumDiff4_mul_left]
  · unfold linkTriCount quadRedCount
    rw [← sumDiff4_four_slots]
    rw [sumDiff4_congr (fun a b d e _ => link_quad_pointwise_0 hc a b d e)]
    rw [sumDiff4_add, sumDiff4_mul_left]

/-! ## Section 6: Theorem 3.4 — `K_4^(3)-` Potts Ridge-Norm & Rainbow Conservation -/

def countColor4 (col x1 x2 x3 x4 : Fin 3) : Nat :=
  (if x1 = col then 1 else 0) + (if x2 = col then 1 else 0) +
  (if x3 = col then 1 else 0) + (if x4 = col then 1 else 0)

/-- A 3-coloring of `K_n^(3)` is `K_4^(3)-`-free iff no distinct 4-tuple has `≥ 3` triples
    of the same color. -/
def K4MinusFree {n : Nat} (c : Fin n → Fin n → Fin n → Fin 3) : Prop :=
  ∀ a b d e, Diff4 a b d e → ∀ col : Fin 3,
    countColor4 col (c a b d) (c a b e) (c a d e) (c b d e) ≤ 2

def isRainbow3 (x y z : Fin 3) : Bool :=
  (x != y) && (x != z) && (y != z)

def isQuad211 (x1 x2 x3 x4 : Fin 3) : Bool :=
  (x1 == ⟨0, by decide⟩ || x2 == ⟨0, by decide⟩ || x3 == ⟨0, by decide⟩ || x4 == ⟨0, by decide⟩) &&
  (x1 == ⟨1, by decide⟩ || x2 == ⟨1, by decide⟩ || x3 == ⟨1, by decide⟩ || x4 == ⟨1, by decide⟩) &&
  (x1 == ⟨2, by decide⟩ || x2 == ⟨2, by decide⟩ || x3 == ⟨2, by decide⟩ || x4 == ⟨2, by decide⟩)

def b2i (b : Bool) : Int := if b then 1 else 0

/-- Integer-scaled 3-state Potts inner product (`2` if equal, `-1` if distinct). -/
def pottsDot (x y : Fin 3) : Int := if x = y then 2 else -1

/-- Ridge color multiplicity `n_col(u, v)` for `col : Fin 3`. -/
def ridgeColorCount {n : Nat} (c : Fin n → Fin n → Fin n → Fin 3) (u v : Fin n) (col : Fin 3) : Int :=
  sumFin n fun w => if w ≠ u ∧ w ≠ v ∧ c u v w = col then 1 else 0

/-- Exact integer Potts squared ridge norm:
    `P(u, v) = (n_0 - n_1)^2 + (n_1 - n_2)^2 + (n_2 - n_0)^2 = 2 ‖v_{uv}‖^2`. -/
def pottsNormSq {n : Nat} (c : Fin n → Fin n → Fin n → Fin 3) (u v : Fin n) : Int :=
  let n0 := ridgeColorCount c u v ⟨0, by decide⟩
  let n1 := ridgeColorCount c u v ⟨1, by decide⟩
  let n2 := ridgeColorCount c u v ⟨2, by decide⟩
  (n0 - n1) * (n0 - n1) + (n1 - n2) * (n1 - n2) + (n2 - n0) * (n2 - n0)

def rainbowLinkDiff4 {n : Nat} (c : Fin n → Fin n → Fin n → Fin 3) : Int :=
  sumDiff4 n (fun v a b d => b2i (isRainbow3 (c v a b) (c v a d) (c v b d)))

def quad211Diff4 {n : Nat} (c : Fin n → Fin n → Fin n → Fin 3) : Int :=
  sumDiff4 n (fun a b d e => b2i (isQuad211 (c a b d) (c a b e) (c a d e) (c b d e)))

theorem rainbow_pointwise_fin3 :
    ∀ x1 x2 x3 x4 : Fin 3,
      (∀ col : Fin 3, countColor4 col x1 x2 x3 x4 ≤ 2) →
      b2i (isRainbow3 x1 x2 x3) + b2i (isRainbow3 x1 x2 x4) +
      b2i (isRainbow3 x1 x3 x4) + b2i (isRainbow3 x2 x3 x4) =
      2 * b2i (isQuad211 x1 x2 x3 x4) := by
  decide

theorem potts_six_dots_fin3 :
    ∀ x1 x2 x3 x4 : Fin 3,
      (∀ col : Fin 3, countColor4 col x1 x2 x3 x4 ≤ 2) →
      pottsDot x1 x2 + pottsDot x1 x3 + pottsDot x2 x3 +
      pottsDot x1 x4 + pottsDot x2 x4 + pottsDot x3 x4 =
      -3 * b2i (isQuad211 x1 x2 x3 x4) := by
  decide

theorem ridgeColorCount_sum {n : Nat} (c : Fin n → Fin n → Fin n → Fin 3) {u v : Fin n} (huv : u ≠ v) :
    ridgeColorCount c u v ⟨0, by decide⟩ +
    ridgeColorCount c u v ⟨1, by decide⟩ +
    ridgeColorCount c u v ⟨2, by decide⟩ = (n : Int) - 2 := by
  unfold ridgeColorCount
  rw [← sumFin_add, ← sumFin_add, ← sumFin_const_ne2 huv]
  apply sumFin_congr; intro w
  by_cases hw : w ≠ u ∧ w ≠ v
  · rcases hw with ⟨hwu, hwv⟩
    rcases hcw : c u v w with ⟨k, hk⟩
    have h0 : (⟨k, hk⟩ : Fin 3) = ⟨0, by decide⟩ ↔ k = 0 := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    have h1 : (⟨k, hk⟩ : Fin 3) = ⟨1, by decide⟩ ↔ k = 1 := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    have h2 : (⟨k, hk⟩ : Fin 3) = ⟨2, by decide⟩ ↔ k = 2 := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    match k, hk with
    | 0, _ => simp [hwu, hwv]
    | 1, _ => simp [hwu, hwv]
    | 2, _ => simp [hwu, hwv]
  · have hnot : ∀ col : Fin 3, ¬ (w ≠ u ∧ w ≠ v ∧ c u v w = col) := fun _ ⟨a, b, _⟩ => hw ⟨a, b⟩
    simp [hw, hnot]

theorem pottsDot_decomp (x y : Fin 3) :
    pottsDot x y =
      3 * ((if x = ⟨0, by decide⟩ then (1 : Int) else 0) * (if y = ⟨0, by decide⟩ then (1 : Int) else 0) +
           (if x = ⟨1, by decide⟩ then (1 : Int) else 0) * (if y = ⟨1, by decide⟩ then (1 : Int) else 0) +
           (if x = ⟨2, by decide⟩ then (1 : Int) else 0) * (if y = ⟨2, by decide⟩ then (1 : Int) else 0)) - 1 := by
  revert x y; decide

theorem pottsNormSq_sub_eq_offdiag {n : Nat} (c : Fin n → Fin n → Fin n → Fin 3)
    {u v : Fin n} (huv : u ≠ v) :
    pottsNormSq c u v - 2 * ((n : Int) - 2) =
    sumFin n fun w1 => sumFin n fun w2 =>
      if Diff4 u v w1 w2 then pottsDot (c u v w1) (c u v w2) else 0 := by
  let n0 := ridgeColorCount c u v ⟨0, by decide⟩
  let n1 := ridgeColorCount c u v ⟨1, by decide⟩
  let n2 := ridgeColorCount c u v ⟨2, by decide⟩
  have hsum_n : n0 + n1 + n2 = (n : Int) - 2 := ridgeColorCount_sum c huv
  -- First prove: pottsNormSq c u v = ∑_{w1, w2 ∉ {u,v}} pottsDot (c u v w1) (c u v w2)
  have hdouble_sq : ∀ col : Fin 3,
      ridgeColorCount c u v col * ridgeColorCount c u v col =
      sumFin n fun w1 => sumFin n fun w2 =>
        if w1 ≠ u ∧ w1 ≠ v ∧ w2 ≠ u ∧ w2 ≠ v then
          (if c u v w1 = col then (1 : Int) else 0) * (if c u v w2 = col then (1 : Int) else 0)
        else 0 := by
    intro col
    unfold ridgeColorCount
    rw [← sumFin_mul_right]
    apply sumFin_congr; intro w1
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro w2
    by_cases h1 : w1 ≠ u ∧ w1 ≠ v
    · by_cases h2 : w2 ≠ u ∧ w2 ≠ v
      · by_cases hc1 : c u v w1 = col <;> by_cases hc2 : c u v w2 = col <;>
          simp [h1.1, h1.2, h2.1, h2.2, hc1, hc2]
      · have hnot : ¬ (w1 ≠ u ∧ w1 ≠ v ∧ w2 ≠ u ∧ w2 ≠ v) := fun ⟨_,_,a,b⟩ => h2 ⟨a,b⟩
        have hnot2 : ¬ (w2 ≠ u ∧ w2 ≠ v ∧ c u v w2 = col) := fun ⟨a,b,_⟩ => h2 ⟨a,b⟩
        simp [hnot, hnot2]
    · have hnot : ¬ (w1 ≠ u ∧ w1 ≠ v ∧ w2 ≠ u ∧ w2 ≠ v) := fun ⟨a,b,_,_⟩ => h1 ⟨a,b⟩
      have hnot1 : ¬ (w1 ≠ u ∧ w1 ≠ v ∧ c u v w1 = col) := fun ⟨a,b,_⟩ => h1 ⟨a,b⟩
      simp [hnot, hnot1]
  have hdouble_one :
      ((n : Int) - 2) * ((n : Int) - 2) =
      sumFin n fun w1 => sumFin n fun w2 =>
        if w1 ≠ u ∧ w1 ≠ v ∧ w2 ≠ u ∧ w2 ≠ v then (1 : Int) else 0 := by
    rw [← sumFin_const_ne2 huv, ← sumFin_mul_right]
    apply sumFin_congr; intro w1
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro w2
    by_cases h1 : w1 ≠ u ∧ w1 ≠ v
    · by_cases h2 : w2 ≠ u ∧ w2 ≠ v
      · simp [h1.1, h1.2, h2.1, h2.2]
      · simp [h1.1, h1.2, h2]
    · have hnot : ¬ (w1 ≠ u ∧ w1 ≠ v ∧ w2 ≠ u ∧ w2 ≠ v) := fun ⟨a,b,_,_⟩ => h1 ⟨a,b⟩
      simp [h1, hnot]
  have halg : pottsNormSq c u v = 3 * (n0 * n0 + n1 * n1 + n2 * n2) - (n0 + n1 + n2) * (n0 + n1 + n2) := by
    change (n0 - n1) * (n0 - n1) + (n1 - n2) * (n1 - n2) + (n2 - n0) * (n2 - n0) = _
    have h1 : (n0 - n1) * (n0 - n1) = n0 * n0 - 2 * (n0 * n1) + n1 * n1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm n1 n0]; omega
    have h2 : (n1 - n2) * (n1 - n2) = n1 * n1 - 2 * (n1 * n2) + n2 * n2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm n2 n1]; omega
    have h3 : (n2 - n0) * (n2 - n0) = n2 * n2 - 2 * (n2 * n0) + n0 * n0 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm n0 n2]; omega
    have h4 : (n0 + n1 + n2) * (n0 + n1 + n2) =
        n0 * n0 + n1 * n1 + n2 * n2 + 2 * (n0 * n1) + 2 * (n1 * n2) + 2 * (n2 * n0) := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
          Int.mul_add, Int.mul_add, Int.mul_comm n1 n0, Int.mul_comm n2 n1, Int.mul_comm n0 n2]
      omega
    omega
  have hpotts_double :
      pottsNormSq c u v =
      sumFin n fun w1 => sumFin n fun w2 =>
        if w1 ≠ u ∧ w1 ≠ v ∧ w2 ≠ u ∧ w2 ≠ v then pottsDot (c u v w1) (c u v w2) else 0 := by
    rw [halg, hsum_n, hdouble_sq ⟨0, by decide⟩, hdouble_sq ⟨1, by decide⟩, hdouble_sq ⟨2, by decide⟩, hdouble_one]
    simp only [← sumFin_add, ← sumFin_mul_left, ← sumFin_sub]
    apply sumFin_congr; intro w1; apply sumFin_congr; intro w2
    by_cases h12 : w1 ≠ u ∧ w1 ≠ v ∧ w2 ≠ u ∧ w2 ≠ v
    · rw [ite_pos h12, ite_pos h12, ite_pos h12, ite_pos h12, ite_pos h12]
      exact (pottsDot_decomp (c u v w1) (c u v w2)).symm
    · rw [ite_neg h12, ite_neg h12, ite_neg h12, ite_neg h12, ite_neg h12]; rfl
  rw [hpotts_double]
  -- Split diagonal w1 = w2 (pottsDot = 2) and off-diagonal w1 ≠ w2 (Diff4 u v w1 w2)
  have hsplit : ∀ w1 w2 : Fin n,
      (if w1 ≠ u ∧ w1 ≠ v ∧ w2 ≠ u ∧ w2 ≠ v then pottsDot (c u v w1) (c u v w2) else 0) =
      (if w1 ≠ u ∧ w1 ≠ v ∧ w2 = w1 then (2 : Int) else 0) +
      (if Diff4 u v w1 w2 then pottsDot (c u v w1) (c u v w2) else 0) := by
    intro w1 w2
    by_cases h1 : w1 ≠ u ∧ w1 ≠ v
    · by_cases h2 : w2 ≠ u ∧ w2 ≠ v
      · by_cases heq : w2 = w1
        · subst heq
          have hnot : ¬ Diff4 u v w2 w2 := by rintro ⟨_,_,_,_,_,h⟩; exact h rfl
          simp [h1.1, h1.2, hnot, pottsDot]
        · have hd4 : Diff4 u v w1 w2 :=
            ⟨huv, h1.1.symm, h2.1.symm, h1.2.symm, h2.2.symm, Ne.symm heq⟩
          simp [h1.1, h1.2, h2.1, h2.2, heq, hd4]
      · have hnot1 : ¬ (w1 ≠ u ∧ w1 ≠ v ∧ w2 ≠ u ∧ w2 ≠ v) := fun ⟨_,_,a,b⟩ => h2 ⟨a,b⟩
        have hnot2 : ¬ Diff4 u v w1 w2 := by rintro ⟨_,_,h3,_,h5,_⟩; exact h2 ⟨h3.symm, h5.symm⟩
        have hneq : w2 ≠ w1 := by intro h; subst h; exact h2 h1
        simp [hnot1, hnot2, hneq]
    · have hnot1 : ¬ (w1 ≠ u ∧ w1 ≠ v ∧ w2 ≠ u ∧ w2 ≠ v) := fun ⟨a,b,_,_⟩ => h1 ⟨a,b⟩
      have hnot2 : ¬ Diff4 u v w1 w2 := by rintro ⟨_,h2,_,h4,_,_⟩; exact h1 ⟨h2.symm, h4.symm⟩
      have hnot3 : ¬ (w1 ≠ u ∧ w1 ≠ v ∧ w2 = w1) := fun ⟨a,b,_⟩ => h1 ⟨a,b⟩
      simp [hnot1, hnot2, hnot3]
  have hsum_split :
      (sumFin n fun w1 => sumFin n fun w2 =>
        if w1 ≠ u ∧ w1 ≠ v ∧ w2 ≠ u ∧ w2 ≠ v then pottsDot (c u v w1) (c u v w2) else 0) =
      (sumFin n fun w1 => sumFin n fun w2 => if w1 ≠ u ∧ w1 ≠ v ∧ w2 = w1 then (2 : Int) else 0) +
      (sumFin n fun w1 => sumFin n fun w2 => if Diff4 u v w1 w2 then pottsDot (c u v w1) (c u v w2) else 0) := by
    simp only [hsplit, sumFin_add]
  rw [hsum_split]
  have hdiag :
      (sumFin n fun w1 => sumFin n fun w2 => if w1 ≠ u ∧ w1 ≠ v ∧ w2 = w1 then (2 : Int) else 0) =
      2 * ((n : Int) - 2) := by
    have hi : ∀ w1 : Fin n,
        (sumFin n fun w2 => if w1 ≠ u ∧ w1 ≠ v ∧ w2 = w1 then (2 : Int) else 0) =
        2 * (if w1 ≠ u ∧ w1 ≠ v then (1 : Int) else 0) := by
      intro w1
      by_cases h1 : w1 ≠ u ∧ w1 ≠ v
      · rw [ite_pos h1, Int.mul_one]
        have heq : (fun w2 : Fin n => if w1 ≠ u ∧ w1 ≠ v ∧ w2 = w1 then (2 : Int) else 0) =
            (fun w2 => if w2 = w1 then (2 : Int) else 0) := by
          funext w2; by_cases hw : w2 = w1
          · rw [ite_pos ⟨h1.1, h1.2, hw⟩, ite_pos hw]
          · rw [ite_neg (fun ⟨_,_,h⟩ => hw h), ite_neg hw]
        rw [heq]
        exact sumFin_single n w1 2
      · rw [ite_neg h1, Int.mul_zero]
        refine (sumFin_congr fun w2 => ?_).trans (sumFin_zero n)
        have hnot : ¬ (w1 ≠ u ∧ w1 ≠ v ∧ w2 = w1) := fun ⟨a, b, _⟩ => h1 ⟨a, b⟩
        rw [ite_neg hnot]
    simp only [hi, sumFin_mul_left, sumFin_const_ne2 huv]
  rw [hdiag]; omega

/-- **Theorem 3.4a (Mod-3 Discrete Potts Parity):**
    For every ridge `u ≠ v`, `P(u, v) ≥ 0`, and whenever `(n - 2) % 3 ≠ 0` (i.e. `n % 3 ≠ 2`),
    the discrete Potts squared norm satisfies `P(u, v) ≥ 2`! -/
theorem pottsNormSq_ge_two_of_mod3 {n : Nat} (c : Fin n → Fin n → Fin n → Fin 3)
    {u v : Fin n} (huv : u ≠ v) (hmod : ((n : Int) - 2) % 3 ≠ 0) :
    2 ≤ pottsNormSq c u v := by
  unfold pottsNormSq
  let n0 := ridgeColorCount c u v ⟨0, by decide⟩
  let n1 := ridgeColorCount c u v ⟨1, by decide⟩
  let n2 := ridgeColorCount c u v ⟨2, by decide⟩
  have hsum : n0 + n1 + n2 = (n : Int) - 2 := ridgeColorCount_sum c huv
  change 2 ≤ (n0 - n1) * (n0 - n1) + (n1 - n2) * (n1 - n2) + (n2 - n0) * (n2 - n0)
  by_cases h01 : n0 = n1
  · have h12 : n1 ≠ n2 := by intro h; omega
    have h20 : n2 ≠ n0 := by intro h; omega
    have s1 := int_sq_nonneg (n0 - n1)
    have s2 := int_sq_ge_one_of_ne_zero (show n1 - n2 ≠ 0 by omega)
    have s3 := int_sq_ge_one_of_ne_zero (show n2 - n0 ≠ 0 by omega)
    omega
  · have s1 := int_sq_ge_one_of_ne_zero (show n0 - n1 ≠ 0 by omega)
    by_cases h12 : n1 = n2
    · have h20 : n2 ≠ n0 := by intro h; omega
      have s2 := int_sq_nonneg (n1 - n2)
      have s3 := int_sq_ge_one_of_ne_zero (show n2 - n0 ≠ 0 by omega)
      omega
    · have s2 := int_sq_ge_one_of_ne_zero (show n1 - n2 ≠ 0 by omega)
      have s3 := int_sq_nonneg (n2 - n0)
      omega

/-- **Theorem 3.4b (`K_4^(3)-` Rainbow & Potts Conservation Laws):**
    For EVERY symmetric `K_4^(3)-`-free 3-coloring `c` of `K_n^(3)`:
    1. `2 * rainbowLinkDiff4 c = quad211Diff4 c` (in sorted counts: `∑_v T_111(L(v)) = 2 q_211`).
    2. `2 * ∑_{u ≠ v} (P(u,v) - 2(n - 2)) = - quad211Diff4 c`
       (in sorted counts: `∑_{u < v} ‖v_{uv}‖^2 = C(n,2)(n - 2) - 3 q_211`). -/
theorem k4minus_potts_conservation {n : Nat} {c : Fin n → Fin n → Fin n → Fin 3}
    (hc : Sym3 c) (hf : K4MinusFree c) :
    (2 * rainbowLinkDiff4 c = quad211Diff4 c) ∧
    (2 * sumDiff2 n (fun u v => pottsNormSq c u v - 2 * ((n : Int) - 2)) = - quad211Diff4 c) := by
  constructor
  · -- Part 1: 4 * rainbowLinkDiff4 c = 2 * quad211Diff4 c
    have h4 : 4 * rainbowLinkDiff4 c = 2 * quad211Diff4 c := by
      unfold rainbowLinkDiff4 quad211Diff4
      rw [← sumDiff4_four_slots, ← sumDiff4_mul_left]
      apply sumDiff4_congr; intro a b d e hd
      rw [sym3_bac hc a b d, sym3_bac hc a b e, sym3_cab hc a b d, sym3_bac hc a d e,
          sym3_bac hc b d e, sym3_cab hc a b e, sym3_cab hc a d e, sym3_cab hc b d e]
      exact rainbow_pointwise_fin3 (c a b d) (c a b e) (c a d e) (c b d e) (hf a b d e hd)
    omega
  · -- Part 2: 6 * ∑_{u≠v} (P(u,v) - 2(n-2)) = -3 * quad211Diff4 c
    have h1 : sumDiff2 n (fun u v => pottsNormSq c u v - 2 * ((n : Int) - 2)) =
        sumDiff4 n (fun a b d e => pottsDot (c a b d) (c a b e)) := by
      unfold sumDiff2 sumDiff4
      apply sumFin_congr; intro u; apply sumFin_congr; intro v
      by_cases huv : u ≠ v
      · rw [ite_pos huv]
        exact pottsNormSq_sub_eq_offdiag c huv
      · rw [ite_neg huv]
        symm
        refine (sumFin_congr fun w1 => ?_).trans (sumFin_zero n)
        refine (sumFin_congr fun w2 => ?_).trans (sumFin_zero n)
        have hnot : ¬ Diff4 u v w1 w2 := fun h => huv h.1
        rw [ite_neg hnot]
    let S := sumDiff4 n (fun a b d e => pottsDot (c a b d) (c a b e))
    have hp2 : sumDiff4 n (fun a b d e => pottsDot (c a b d) (c a d e)) = S := by
      have h := sumDiff4_swap23 n (fun a b d e => pottsDot (c a b d) (c a b e))
      dsimp only [S]
      rw [← h]
      apply sumDiff4_congr; intro a b d e _; rw [sym3_acb hc a b d]
    have hp3 : sumDiff4 n (fun a b d e => pottsDot (c a b e) (c a d e)) = S := by
      have h := sumDiff4_swap34 n (fun a b d e => pottsDot (c a b d) (c a d e))
      rw [← hp2, ← h]
      apply sumDiff4_congr; intro a b d e _; rw [sym3_acb hc a d e]
    have hp4 : sumDiff4 n (fun a b d e => pottsDot (c a b d) (c b d e)) = S := by
      have h := sumDiff4_swap12 n (fun a b d e => pottsDot (c a b d) (c a d e))
      rw [← hp2, ← h]
      apply sumDiff4_congr; intro a b d e _; rw [sym3_bac hc a b d]
    have hp5 : sumDiff4 n (fun a b d e => pottsDot (c a b e) (c b d e)) = S := by
      have h := sumDiff4_swap12 n (fun a b d e => pottsDot (c a b e) (c a d e))
      rw [← hp3, ← h]
      apply sumDiff4_congr; intro a b d e _; rw [sym3_bac hc a b e]
    have hp6 : sumDiff4 n (fun a b d e => pottsDot (c a d e) (c b d e)) = S := by
      have h := sumDiff4_swap23 n (fun a b d e => pottsDot (c a b e) (c b d e))
      rw [← hp5, ← h]
      apply sumDiff4_congr; intro a b d e _; rw [sym3_bac hc b d e]
    have h6 : 6 * S = -3 * quad211Diff4 c := by
      have hadd : 6 * S =
          sumDiff4 n (fun a b d e =>
            pottsDot (c a b d) (c a b e) + pottsDot (c a b d) (c a d e) +
            pottsDot (c a b e) (c a d e) + pottsDot (c a b d) (c b d e) +
            pottsDot (c a b e) (c b d e) + pottsDot (c a d e) (c b d e)) := by
        rw [sumDiff4_add, sumDiff4_add, sumDiff4_add, sumDiff4_add, sumDiff4_add]
        rw [hp2, hp3, hp4, hp5, hp6]; omega
      rw [hadd]
      unfold quad211Diff4
      rw [← sumDiff4_mul_left]
      exact sumDiff4_congr (fun a b d e hd =>
        potts_six_dots_fin3 (c a b d) (c a b e) (c a d e) (c b d e) (hf a b d e hd))
    rw [h1]
    change 2 * S = - quad211Diff4 c
    omega

/-! ## Section 7: Theorem 3.5 — Pure-Kernel Constructive Lower Bound `r_3(K_4^(3)-) ≥ 13` -/

/-- Exact 440-bit colex-indexed `Z_3 (4×3)`-equivariant 3-coloring of `K_12^(3)`
    (220 triples × 2 bits/triple, extracted from `CERT_STEP3_ZERO_CENSUS_AND_LYM.json`). -/
def witness12Bits : Nat :=
  0x44a5a426a5a94298102a5469064416a6a02a5a12941a154245968480aa6065258154501014189568451019614a5515986911a00a220aa0

def sort3 (a b d : Nat) : Nat × Nat × Nat :=
  (min a (min b d), a + b + d - min a (min b d) - max a (max b d), max a (max b d))

theorem sort3_sym12 (a b d : Nat) : sort3 a b d = sort3 b a d := by
  unfold sort3
  have h1 : min a (min b d) = min b (min a d) := by omega
  have h3 : max a (max b d) = max b (max a d) := by omega
  rw [h1, h3, Nat.add_comm a b]

theorem sort3_sym23 (a b d : Nat) : sort3 a b d = sort3 a d b := by
  unfold sort3
  have h1 : min a (min b d) = min a (min d b) := by omega
  have h3 : max a (max b d) = max a (max d b) := by omega
  rw [h1, h3, Nat.add_right_comm a b d]

def colexRank3 (x y z : Nat) : Nat :=
  z * (z - 1) * (z - 2) / 6 + y * (y - 1) / 2 + x

def witness12Raw (a b d : Nat) : Fin 3 :=
  let (x, y, z) := sort3 a b d
  let v := (witness12Bits >>> (2 * colexRank3 x y z)) &&& 3
  ⟨v % 3, Nat.mod_lt v (by decide)⟩

def witness12 (a b d : Fin 12) : Fin 3 := witness12Raw a.val b.val d.val

theorem witness12_sym3 : Sym3 witness12 := by
  intro a b d
  unfold witness12 witness12Raw
  constructor
  · rw [sort3_sym12]
  · rw [sort3_sym23]

def quadOkBool (a b d e : Nat) : Bool :=
  let c1 := witness12Raw a b d
  let c2 := witness12Raw a b e
  let c3 := witness12Raw a d e
  let c4 := witness12Raw b d e
  (decide (countColor4 ⟨0, by decide⟩ c1 c2 c3 c4 ≤ 2)) &&
  (decide (countColor4 ⟨1, by decide⟩ c1 c2 c3 c4 ≤ 2)) &&
  (decide (countColor4 ⟨2, by decide⟩ c1 c2 c3 c4 ≤ 2))

def checkAllSortedQuads12 : Bool :=
  (List.range 12).all fun a =>
    (List.range 12).all fun b =>
      if a < b then
        (List.range 12).all fun d =>
          if b < d then
            (List.range 12).all fun e =>
              if d < e then quadOkBool a b d e else true
          else true
      else true

/-- Pure-kernel evaluation of all `C(12, 4) = 495` four-subsets (ZERO `native_decide`). -/
theorem checkAllSortedQuads12_eq_true : checkAllSortedQuads12 = true := by decide

theorem mem_range_of_lt {n x : Nat} (hx : x < n) : x ∈ List.range n := by
  exact List.mem_range.mpr hx

theorem witness12_sorted_quad_ok {a b d e : Fin 12}
    (hab : a.val < b.val) (hbd : b.val < d.val) (hde : d.val < e.val) :
    ∀ col : Fin 3, countColor4 col (witness12 a b d) (witness12 a b e)
      (witness12 a d e) (witness12 b d e) ≤ 2 := by
  have hall := checkAllSortedQuads12_eq_true
  unfold checkAllSortedQuads12 at hall
  have ha := List.all_eq_true.mp hall a.val (mem_range_of_lt a.isLt)
  have hb := List.all_eq_true.mp ha b.val (mem_range_of_lt b.isLt)
  simp only [hab, ↓reduceIte] at hb
  have hd := List.all_eq_true.mp hb d.val (mem_range_of_lt d.isLt)
  simp only [hbd, ↓reduceIte] at hd
  have he := List.all_eq_true.mp hd e.val (mem_range_of_lt e.isLt)
  simp only [hde, ↓reduceIte] at he
  unfold quadOkBool at he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  rcases he with ⟨⟨h0, h1⟩, h2⟩
  intro col
  rcases col with ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

/-- Symmetry of `countColor4` under swapping adjacent vertices of a 4-tuple. -/
theorem countColor4_quad_swap12 {n : Nat} {c : Fin n → Fin n → Fin n → Fin 3} (hc : Sym3 c)
    (col : Fin 3) (a b d e : Fin n) :
    countColor4 col (c b a d) (c b a e) (c b d e) (c a d e) =
    countColor4 col (c a b d) (c a b e) (c a d e) (c b d e) := by
  unfold countColor4
  rw [sym3_bac hc a b d, sym3_bac hc a b e]
  omega

theorem countColor4_quad_swap23 {n : Nat} {c : Fin n → Fin n → Fin n → Fin 3} (hc : Sym3 c)
    (col : Fin 3) (a b d e : Fin n) :
    countColor4 col (c a d b) (c a d e) (c a b e) (c d b e) =
    countColor4 col (c a b d) (c a b e) (c a d e) (c b d e) := by
  unfold countColor4
  rw [sym3_acb hc a b d, sym3_bac hc b d e]
  omega

theorem countColor4_quad_swap34 {n : Nat} {c : Fin n → Fin n → Fin n → Fin 3} (hc : Sym3 c)
    (col : Fin 3) (a b d e : Fin n) :
    countColor4 col (c a b e) (c a b d) (c a e d) (c b e d) =
    countColor4 col (c a b d) (c a b e) (c a d e) (c b d e) := by
  unfold countColor4
  rw [sym3_acb hc a d e, sym3_acb hc b d e]
  omega

/-- Bubble-sort reduction from arbitrary `Diff4` to strictly sorted `a < b < d < e`. -/
theorem k4MinusFree_of_sorted {n : Nat} {c : Fin n → Fin n → Fin n → Fin 3} (hc : Sym3 c)
    (hsorted : ∀ a b d e : Fin n, a.val < b.val → b.val < d.val → d.val < e.val →
      ∀ col : Fin 3, countColor4 col (c a b d) (c a b e) (c a d e) (c b d e) ≤ 2) :
    K4MinusFree c := by
  -- Helper: any predicate invariant under adjacent swaps holds on all Diff4 if it holds when sorted
  let P : Fin n → Fin n → Fin n → Fin n → Prop := fun a b d e =>
    ∀ col : Fin 3, countColor4 col (c a b d) (c a b e) (c a d e) (c b d e) ≤ 2
  have s12 : ∀ a b d e, P b a d e → P a b d e := fun a b d e h col => by
    have := h col; rw [countColor4_quad_swap12 hc] at this; exact this
  have s23 : ∀ a b d e, P a d b e → P a b d e := fun a b d e h col => by
    have := h col; rw [countColor4_quad_swap23 hc] at this; exact this
  have s34 : ∀ a b d e, P a b e d → P a b d e := fun a b d e h col => by
    have := h col; rw [countColor4_quad_swap34 hc] at this; exact this
  -- Sort (a, b, d, e) with 6-comparator sorting network: (1,2), (3,4), (1,3), (2,4), (2,3)
  have step23 : ∀ a b d e, Diff4 a b d e → a.val < b.val → a.val < d.val →
      b.val < e.val → d.val < e.val → P a b d e := by
    intro a b d e hd hab had hbe hde
    by_cases hbd : b.val < d.val
    · exact hsorted a b d e hab hbd hde
    · have hdb : d.val < b.val := by
        have hne : b.val ≠ d.val := fun h => hd.2.2.2.1 (Fin.ext h)
        omega
      exact s23 a b d e (hsorted a d b e had hdb hbe)
  have step24 : ∀ a b d e, Diff4 a b d e → a.val < b.val → a.val < d.val → a.val < e.val →
      d.val < e.val → P a b d e := by
    intro a b d e hd hab had hae hde
    by_cases hbe : b.val < e.val
    · exact step23 a b d e hd hab had hbe hde
    · have heb : e.val < b.val := by
        have hne : b.val ≠ e.val := fun h => hd.2.2.2.2.1 (Fin.ext h)
        omega
      have hd' : Diff4 a e d b := by
        rcases hd with ⟨h1,h2,h3,h4,h5,h6⟩
        exact ⟨h3, h2, h1, h6.symm, h5.symm, h4.symm⟩
      -- Swap b and e via s23 ∘ s34 ∘ s23
      exact s23 a b d e (s34 a d b e (s23 a d e b (step23 a e d b hd' hae had heb (by omega))))
  have step13 : ∀ a b d e, Diff4 a b d e → a.val < b.val → d.val < e.val → P a b d e := by
    intro a b d e hd hab hde
    by_cases had : a.val < d.val
    · exact step24 a b d e hd hab had (by omega) hde
    · have hda : d.val < a.val := by
        have hne : a.val ≠ d.val := fun h => hd.2.1 (Fin.ext h)
        omega
      have hd' : Diff4 d b a e := by
        rcases hd with ⟨h1,h2,h3,h4,h5,h6⟩
        exact ⟨h4.symm, h2.symm, h6, h1.symm, h5, h3⟩
      -- Swap a and d via s12 ∘ s23 ∘ s12, then order (a, e) if needed
      apply s12 a b d e
      apply s23 b a d e
      apply s12 b d a e
      by_cases hae : a.val < e.val
      · exact step24 d b a e hd' (by omega) hda hde hae
      · have hea : e.val < a.val := by
          have hne : a.val ≠ e.val := fun h => hd.2.2.1 (Fin.ext h)
          omega
        have hd'' : Diff4 d b e a := by
          rcases hd' with ⟨h1,h2,h3,h4,h5,h6⟩
          exact ⟨h1, h3, h2, h5, h4, h6.symm⟩
        exact s34 d b a e (step24 d b e a hd'' (by omega) hde hda hea)
  have step34 : ∀ a b d e, Diff4 a b d e → a.val < b.val → P a b d e := by
    intro a b d e hd hab
    by_cases hde : d.val < e.val
    · exact step13 a b d e hd hab hde
    · have hed : e.val < d.val := by
        have hne : d.val ≠ e.val := fun h => hd.2.2.2.2.2 (Fin.ext h)
        omega
      have hd' : Diff4 a b e d := by
        rcases hd with ⟨h1,h2,h3,h4,h5,h6⟩
        exact ⟨h1, h3, h2, h5, h4, h6.symm⟩
      exact s34 a b d e (step13 a b e d hd' hab hed)
  intro a b d e hd
  by_cases hab : a.val < b.val
  · exact step34 a b d e hd hab
  · have hba : b.val < a.val := by
      have hne : a.val ≠ b.val := fun h => hd.1 (Fin.ext h)
      omega
    have hd' : Diff4 b a d e := by
      rcases hd with ⟨h1,h2,h3,h4,h5,h6⟩
      exact ⟨h1.symm, h4, h5, h2, h3, h6⟩
    exact s12 a b d e (step34 b a d e hd' hba)

/-- **Theorem 3.5 (Pure-Kernel Lower Bound `r_3(K_4^(3)-) ≥ 13`):**
    There exists a symmetric `K_4^(3)-`-free 3-coloring of `K_12^(3)`.
    Verified purely in Lean 4's kernel (ZERO `native_decide`, ZERO `sorry`). -/
theorem r3_K4minus_ge_13 :
    ∃ c : Fin 12 → Fin 12 → Fin 12 → Fin 3, Sym3 c ∧ K4MinusFree c :=
  ⟨witness12, witness12_sym3, k4MinusFree_of_sorted witness12_sym3 (fun _ _ _ _ h1 h2 h3 =>
    witness12_sorted_quad_ok h1 h2 h3)⟩

end GRBridgeParts.HypergraphBridge

#print axioms GRBridgeParts.HypergraphBridge.hypergraph_k5_parity_balanced
#print axioms GRBridgeParts.HypergraphBridge.ridge_square_identity
#print axioms GRBridgeParts.HypergraphBridge.R_4_4_3_le_19
#print axioms GRBridgeParts.HypergraphBridge.odd_parity_ridge_tightness_17
#print axioms GRBridgeParts.HypergraphBridge.link_triangle_4set_conservation
#print axioms GRBridgeParts.HypergraphBridge.pottsNormSq_ge_two_of_mod3
#print axioms GRBridgeParts.HypergraphBridge.k4minus_potts_conservation
#print axioms GRBridgeParts.HypergraphBridge.r3_K4minus_ge_13

