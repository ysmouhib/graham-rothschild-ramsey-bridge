/-
  GRRamseyBridge.InternalPathLength
  Pure-kernel Lean 4.35.0 formalization of:
    1. Binary logarithm `ilog2`,
    2. Exact minimum internal path length function `phi k = ∑_{j=1}^k ⌊log₂ j⌋`,
    3. Closed-form identity `phi k + 2^(ilog2 (k + 1) + 1) = ilog2 (k + 1) * (k + 1) + 2`,
    4. Tight binary tree bound `T.ipl ≥ phi T.size`.
-/

namespace GRRamseyBridge

/-- Floor of base-2 logarithm for `n ≥ 1`, with `ilog2 0 = 0`. -/
def ilog2 (n : Nat) : Nat :=
  if h : n < 2 then 0 else 1 + ilog2 (n / 2)
termination_by n

theorem ilog2_zero : ilog2 0 = 0 := by rw [ilog2]; decide
theorem ilog2_one : ilog2 1 = 0 := by rw [ilog2]; decide

theorem ilog2_of_ge_two {n : Nat} (hn : 2 ≤ n) :
    ilog2 n = 1 + ilog2 (n / 2) := by
  rw [ilog2]
  simp only [show ¬(n < 2) by omega, ↓reduceDIte]

theorem ilog2_two_mul {n : Nat} (hn : 1 ≤ n) :
    ilog2 (2 * n) = ilog2 n + 1 := by
  rw [ilog2_of_ge_two (by omega)]
  have hdiv : (2 * n) / 2 = n := Nat.mul_div_right n (by omega)
  rw [hdiv]
  omega

theorem ilog2_two_mul_add_one {n : Nat} (hn : 1 ≤ n) :
    ilog2 (2 * n + 1) = ilog2 n + 1 := by
  rw [ilog2_of_ge_two (by omega)]
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hdiv]
  omega

theorem ilog2_mono_aux (fuel : Nat) :
    ∀ {a b : Nat}, a ≤ fuel → a ≤ b → ilog2 a ≤ ilog2 b := by
  induction fuel with
  | zero =>
    intro a b ha _
    have ha0 : a = 0 := by omega
    subst ha0
    simp [ilog2_zero]
  | succ fuel ih =>
    intro a b ha hab
    by_cases ha2 : a < 2
    · by_cases ha0 : a = 0
      · subst ha0; simp [ilog2_zero]
      · have ha1 : a = 1 := by omega
        subst ha1; simp [ilog2_one]
    · have ha_ge2 : 2 ≤ a := by omega
      have hb_ge2 : 2 ≤ b := by omega
      rw [ilog2_of_ge_two ha_ge2, ilog2_of_ge_two hb_ge2]
      have hdiv_fuel : a / 2 ≤ fuel := by omega
      have hdiv_le : a / 2 ≤ b / 2 := Nat.div_le_div_right hab
      have ih' := ih hdiv_fuel hdiv_le
      omega

theorem ilog2_mono {a b : Nat} (h : a ≤ b) : ilog2 a ≤ ilog2 b :=
  ilog2_mono_aux a (Nat.le_refl a) h

theorem pow2_le_of_ilog2_aux (fuel : Nat) :
    ∀ {n : Nat}, 1 ≤ n → n ≤ fuel →
      2 ^ ilog2 n ≤ n ∧ n < 2 ^ (ilog2 n + 1) := by
  induction fuel with
  | zero =>
    intro n hn1 hn0
    omega
  | succ fuel ih =>
    intro n hn1 hnf
    by_cases hn2 : n < 2
    · have hn1' : n = 1 := by omega
      subst hn1'
      simp [ilog2_one]
    · have hn_ge2 : 2 ≤ n := by omega
      have hhalf_ge1 : 1 ≤ n / 2 := by omega
      have hhalf_fuel : n / 2 ≤ fuel := by omega
      obtain ⟨h1, h2⟩ := ih hhalf_ge1 hhalf_fuel
      rw [ilog2_of_ge_two hn_ge2]
      have hp1 : 2 ^ (1 + ilog2 (n / 2)) = 2 * 2 ^ ilog2 (n / 2) := by
        rw [Nat.add_comm, Nat.pow_succ]; omega
      have hp2 : 2 ^ (1 + ilog2 (n / 2) + 1) = 2 * 2 ^ (ilog2 (n / 2) + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 (ilog2 (n / 2) + 1), Nat.pow_succ]; omega
      omega

theorem pow2_le_of_ilog2 {n : Nat} (hn : 1 ≤ n) :
    2 ^ ilog2 n ≤ n ∧ n < 2 ^ (ilog2 n + 1) :=
  pow2_le_of_ilog2_aux n hn (Nat.le_refl n)

theorem ilog2_eq_of_pow2_bounds {n h : Nat} (h1 : 2 ^ h ≤ n) (h2 : n < 2 ^ (h + 1)) :
    ilog2 n = h := by
  have hn1 : 1 ≤ n := Nat.le_trans (Nat.one_le_pow h 2 (by omega)) h1
  obtain ⟨a1, a2⟩ := pow2_le_of_ilog2 hn1
  by_cases hlt : ilog2 n < h
  · have hp : 2 ^ (ilog2 n + 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · by_cases hgt : h < ilog2 n
    · have hp : 2 ^ (h + 1) ≤ 2 ^ ilog2 n := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · omega

/-- Minimum ancestor-descendant pair count `phi k = ∑_{j=1}^k ⌊log₂ j⌋`. -/
def phi : Nat → Nat
  | 0 => 0
  | k + 1 => phi k + ilog2 (k + 1)

theorem phi_zero : phi 0 = 0 := rfl
theorem phi_one : phi 1 = 0 := by simp [phi, ilog2_one]

/-- Exact closed-form identity:
    `phi k + 2 ^ (ilog2 (k + 1) + 1) = ilog2 (k + 1) * (k + 1) + 2`. -/
theorem phi_closed_form (k : Nat) :
    phi k + 2 ^ (ilog2 (k + 1) + 1) = ilog2 (k + 1) * (k + 1) + 2 := by
  induction k with
  | zero => simp [phi, ilog2_one]
  | succ k ih =>
    obtain ⟨hb1, hb2⟩ := pow2_le_of_ilog2 (show 1 ≤ k + 1 by omega)
    have hphi : phi (k + 1) = phi k + ilog2 (k + 1) := rfl
    have hk12 : k + 1 + 1 = k + 2 := by omega
    have hk2_eq : k + 2 = (k + 1) + 1 := by omega
    rw [hk12]
    by_cases hstep : k + 2 < 2 ^ (ilog2 (k + 1) + 1)
    · have hle : 2 ^ ilog2 (k + 1) ≤ k + 2 := by omega
      have hk2 : ilog2 (k + 2) = ilog2 (k + 1) := ilog2_eq_of_pow2_bounds hle hstep
      have hmul : ilog2 (k + 1) * (k + 2) =
          ilog2 (k + 1) * (k + 1) + ilog2 (k + 1) := by
        rw [hk2_eq, Nat.mul_add, Nat.mul_one]
      rw [hk2, hphi, hmul]
      omega
    · have heq : k + 2 = 2 ^ (ilog2 (k + 1) + 1) := by omega
      have hpow_step : 2 ^ (ilog2 (k + 1) + 1 + 1) = 2 * 2 ^ (ilog2 (k + 1) + 1) := by
        rw [Nat.pow_succ]; omega
      have hpow2 : 2 ^ (ilog2 (k + 1) + 1) < 2 ^ (ilog2 (k + 1) + 1 + 1) := by
        have hpos : 1 ≤ 2 ^ (ilog2 (k + 1) + 1) := Nat.one_le_pow _ 2 (by omega)
        omega
      have hk2 : ilog2 (k + 2) = ilog2 (k + 1) + 1 := by
        apply ilog2_eq_of_pow2_bounds (by omega)
        omega
      have hmul : (ilog2 (k + 1) + 1) * (k + 2) =
          ilog2 (k + 1) * (k + 1) + ilog2 (k + 1) + (k + 2) := by
        rw [Nat.add_mul, Nat.one_mul, hk2_eq, Nat.mul_add, Nat.mul_one]
      rw [hk2, hpow_step, hphi, hmul]
      omega

/-- Exact parity doubling formula `phi (2 * b + 1) = 2 * phi b + 2 * b`. -/
theorem phi_two_mul_add_one (b : Nat) :
    phi (2 * b + 1) = 2 * phi b + 2 * b := by
  induction b with
  | zero => simp [phi, ilog2_one]
  | succ b ih =>
    have h1 : 2 * (b + 1) + 1 = (2 * b + 1) + 2 := by omega
    have hphi1 : phi ((2 * b + 1) + 2) =
        phi (2 * b + 1) + ilog2 (2 * (b + 1)) + ilog2 (2 * (b + 1) + 1) := by
      have h_eq1 : (2 * b + 1) + 2 = ((2 * b + 1) + 1) + 1 := rfl
      have ha1 : (2 * b + 1) + 1 = 2 * (b + 1) := by omega
      rw [h_eq1]
      change phi ((2 * b + 1) + 1) + ilog2 (((2 * b + 1) + 1) + 1) = _
      rw [show phi ((2 * b + 1) + 1) = phi (2 * b + 1) + ilog2 ((2 * b + 1) + 1) by rfl]
      rw [ha1]
    have hl1 : ilog2 (2 * (b + 1)) = ilog2 (b + 1) + 1 :=
      ilog2_two_mul (by omega)
    have hl2 : ilog2 (2 * (b + 1) + 1) = ilog2 (b + 1) + 1 :=
      ilog2_two_mul_add_one (by omega)
    have hphi_b : phi (b + 1) = phi b + ilog2 (b + 1) := rfl
    rw [h1, hphi1, hl1, hl2, ih, hphi_b]
    omega

/-- Superadditivity of `phi` for `b ≤ a`, expressed via `a = b + d`. -/
theorem phi_node_bound_ge (b d : Nat) :
    phi (2 * b + d + 1) ≤ phi (b + d) + (b + d) + phi b + b := by
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    have h := phi_two_mul_add_one b
    omega
  | succ d ih =>
    have hstepL : phi (2 * b + (d + 1) + 1) =
        phi (2 * b + d + 1) + ilog2 (2 * b + d + 2) := by
      have h_eq : 2 * b + (d + 1) + 1 = (2 * b + d + 1) + 1 := by omega
      rw [h_eq]
      simp only [phi]
    have hstepR : phi (b + (d + 1)) = phi (b + d) + ilog2 (b + d + 1) := by
      have h_eq : b + (d + 1) = (b + d) + 1 := by omega
      rw [h_eq]
      simp only [phi]
    have hl : ilog2 (2 * b + d + 2) ≤ ilog2 (b + d + 1) + 1 := by
      rw [← ilog2_two_mul (show 1 ≤ b + d + 1 by omega)]
      exact ilog2_mono (by omega)
    rw [hstepL, hstepR]
    omega

/-- Key tree-merging inequality: `phi (a + b + 1) ≤ phi a + a + phi b + b` for all `a, b`. -/
theorem phi_node_bound (a b : Nat) :
    phi (a + b + 1) ≤ phi a + a + phi b + b := by
  by_cases hba : b ≤ a
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hba
    have h := phi_node_bound_ge b d
    have ha1 : d + b + b + 1 = 2 * b + d + 1 := by omega
    have ha2 : d + b = b + d := by omega
    rw [ha1, ha2]
    exact h
  · have hab : a ≤ b := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hab
    have h := phi_node_bound_ge a d
    have ha1 : a + (d + a) + 1 = 2 * a + d + 1 := by omega
    have ha2 : d + a = a + d := by omega
    rw [ha1, ha2]
    omega

/-- Binary trees for the Max-Cartesian tree of `C_3` jumps. -/
inductive BinTree where
  | leaf : BinTree
  | node : BinTree → BinTree → BinTree

/-- Number of vertices in a binary tree. -/
def BinTree.size : BinTree → Nat
  | .leaf => 0
  | .node l r => 1 + l.size + r.size

/-- Internal path length `∑_{v ∈ T} depth_T(v)` (= number of strict ancestor-descendant pairs). -/
def BinTree.ipl : BinTree → Nat
  | .leaf => 0
  | .node l r => l.size + r.size + l.ipl + r.ipl

/-- Main Internal Path Length Theorem: every binary tree on `k` vertices has at least `phi k`
    ancestor-descendant pairs. -/
theorem BinTree.ipl_ge_phi (T : BinTree) : phi T.size ≤ T.ipl := by
  induction T with
  | leaf => simp [BinTree.size, BinTree.ipl, phi_zero]
  | node l r ihl ihr =>
    simp only [BinTree.size, BinTree.ipl]
    have h1 : 1 + l.size + r.size = l.size + r.size + 1 := by omega
    rw [h1]
    have hnode := phi_node_bound l.size r.size
    omega

end GRRamseyBridge
