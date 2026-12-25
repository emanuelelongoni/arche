import Arche.Lessons.Next.N10Shapes.Turns
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.ZMod.Basic

/-!
# Every polygon becomes regular

A polygon with `n` corners is a map `ZMod n → ℂ`. Certificates for `geo.shapes.polygons.proof`,
`geo.shapes.eg-squares` and `x.geo.shapes.parallelogram.solution`.
-/

namespace Arche.Lessons.Next.N10Shapes.Polygons

open Complex Finset
open Arche.Lessons.Next.N10Shapes.Turns (turn cross)
open scoped Real

/-- `ζ = exp (2πi/n)`. -/
noncomputable def zeta (n : ℕ) : ℂ := exp (2 * π * I / n)

/-- One round, by the formula of step 1. -/
noncomputable def T (n k : ℕ) (z : ZMod n → ℂ) (j : ZMod n) : ℂ :=
  (z (j + 1) - zeta n ^ k * z j) / (1 - zeta n ^ k)

/-- The rounds of a list, one after the other. -/
noncomputable def rounds (n : ℕ) (L : List ℕ) (z : ZMod n → ℂ) : ZMod n → ℂ := L.foldr (T n) z

/-- The polygon `e_l` with the corners `ζ ^ (l j)`. -/
noncomputable def e (n l : ℕ) (j : ZMod n) : ℂ := zeta n ^ (l * j.val)

/-- The number `c_l` of a polygon. -/
noncomputable def coef (n : ℕ) [NeZero n] (z : ZMod n → ℂ) (l : ℕ) : ℂ :=
  (∑ j, z j * (e n l j)⁻¹) / n

/-- The factor `λ_{k,l}`. -/
noncomputable def lam (n k l : ℕ) : ℂ := (zeta n ^ l - zeta n ^ k) / (1 - zeta n ^ k)

/-- A regular polygon around `g`: its corners are different, and each arises from the last one by the
turn by `t` about `g`. -/
def IsRegular {n : ℕ} (w : ZMod n → ℂ) (g : ℂ) (t : ℝ) : Prop :=
  Function.Injective w ∧ (∀ j, w j ≠ g) ∧ ∀ j, w (j + 1) = turn g t (w j)

section
variable {n : ℕ} [NeZero n]

lemma prim : IsPrimitiveRoot (zeta n) n := isPrimitiveRoot_exp n (NeZero.ne n)

omit [NeZero n] in
lemma zeta_ne : zeta n ≠ 0 := exp_ne_zero _

lemma pow_ne_one {k : ℕ} (h1 : 1 ≤ k) (h2 : k < n) : zeta n ^ k ≠ 1 :=
  prim.pow_ne_one_of_pos_of_lt (by omega) h2

lemma one_sub_ne {k : ℕ} (h1 : 1 ≤ k) (h2 : k < n) : 1 - zeta n ^ k ≠ 0 :=
  sub_ne_zero.2 (pow_ne_one h1 h2).symm

omit [NeZero n] in
lemma exp_turn (k : ℕ) : exp ((2 * π * k / n : ℝ) * I) = zeta n ^ k := by
  rw [zeta, ← exp_natCast_mul]; congr 1; push_cast; ring

/-- Step 1. The turn by `2πk/n` about `w_j` carries `z_j` to `z_{j+1}` for exactly one `w_j`. -/
lemma turn_iff {k : ℕ} (h1 : 1 ≤ k) (h2 : k < n) (z w : ZMod n → ℂ) :
    (∀ j, turn (w j) (2 * π * k / n) (z j) = z (j + 1)) ↔ w = T n k z := by
  have h := one_sub_ne h1 h2
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  rw [turn, exp_turn, T, eq_div_iff h]
  constructor <;> intro h3 <;> linear_combination h3

/-- For `2k = n` the turn is a half turn, and `w_j` is the midpoint. -/
lemma T_mid {k : ℕ} (h1 : 1 ≤ k) (h2 : 2 * k = n) (z : ZMod n → ℂ) (j : ZMod n) :
    T n k z j = (z j + z (j + 1)) / 2 := by
  have h3 : zeta n ^ k = -1 := by
    have h4 : (zeta n ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm k 2, h2]; exact prim.pow_eq_one
    exact (mul_self_eq_one_iff.1 (by rw [← sq]; exact h4)).resolve_left (pow_ne_one h1 (by omega))
  rw [T, h3]; ring

/-- The next corner of `e_l` is `ζ ^ l` times the last one. -/
lemma e_next (l : ℕ) (j : ZMod n) : e n l (j + 1) = zeta n ^ l * e n l j := by
  have h : zeta n ^ (j + 1).val = zeta n ^ (j.val + 1) := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
    conv_rhs => rw [← Nat.mod_add_div (j.val + 1) n, pow_add, pow_mul, prim.pow_eq_one, one_pow,
      mul_one]
  rw [e, e, mul_comm l, mul_comm l, pow_mul, h, ← pow_mul, ← pow_add]
  congr 1; ring

/-- Step 2. -/
lemma T_e {k : ℕ} (l : ℕ) (j : ZMod n) : T n k (e n l) j = lam n k l * e n l j := by
  rw [T, e_next, lam]; ring

lemma lam_zero {k : ℕ} (h1 : 1 ≤ k) (h2 : k < n) : lam n k 0 = 1 := by
  rw [lam, pow_zero, div_self (one_sub_ne h1 h2)]

omit [NeZero n] in
lemma lam_self (k : ℕ) : lam n k k = 0 := by simp [lam]

lemma lam_ne {k l : ℕ} (h1 : 1 ≤ k) (h2 : k < n) (h3 : l < n) (h : k ≠ l) : lam n k l ≠ 0 :=
  div_ne_zero (sub_ne_zero.2 fun h4 => h (prim.pow_inj h2 h3 h4.symm)) (one_sub_ne h1 h2)

/-- Every polygon is the sum of its parts (`ana.finfourier.transform`). -/
lemma parts (z : ZMod n → ℂ) (j : ZMod n) : z j = ∑ l ∈ range n, coef n z l * e n l j := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have orth : ∀ i : ZMod n, ∑ l ∈ range n, (e n l i)⁻¹ * e n l j = if i = j then (n : ℂ) else 0 := by
    intro i
    have h1 : ∀ l, (e n l i)⁻¹ * e n l j = (zeta n ^ j.val / zeta n ^ i.val) ^ l := by
      intro l
      rw [e, e, div_pow, ← pow_mul, ← pow_mul, mul_comm l, mul_comm l]; ring
    simp only [h1]
    split_ifs with h
    · subst h
      simp [div_self (pow_ne_zero _ (zeta_ne (n := n)))]
    · have h2 : zeta n ^ j.val / zeta n ^ i.val ≠ 1 := by
        rw [Ne, div_eq_one_iff_eq (pow_ne_zero _ zeta_ne)]
        exact fun h3 => h (ZMod.val_injective n
          (prim.pow_inj (ZMod.val_lt j) (ZMod.val_lt i) h3)).symm
      rw [geom_sum_eq h2, div_pow, ← pow_mul, ← pow_mul, mul_comm _ n, mul_comm _ n, pow_mul,
        pow_mul, prim.pow_eq_one]
      simp
  have h : ∑ l ∈ range n, coef n z l * e n l j =
      (∑ i, z i * ∑ l ∈ range n, (e n l i)⁻¹ * e n l j) / n := by
    simp only [coef, mul_sum, sum_div, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
  rw [h]
  simp [orth, hn]

/-- `c_0` is the mean. -/
lemma coef_zero (z : ZMod n → ℂ) : coef n z 0 = (∑ j, z j) / n := by simp [coef, e]

omit [NeZero n] in
/-- `T_k` is linear. -/
lemma T_sum (k : ℕ) (a : ℕ → ℂ) (u : ℕ → ZMod n → ℂ) (j : ZMod n) :
    T n k (fun j => ∑ l ∈ range n, a l * u l j) j = ∑ l ∈ range n, a l * T n k (u l) j := by
  simp only [T, mul_sum, ← sum_sub_distrib, sum_div]
  exact sum_congr rfl fun l _ => by ring

lemma T_parts (k : ℕ) (a : ℕ → ℂ) :
    T n k (fun j => ∑ l ∈ range n, a l * e n l j) =
      fun j => ∑ l ∈ range n, (lam n k l * a l) * e n l j := by
  funext j
  rw [T_sum]
  exact sum_congr rfl fun l _ => by rw [T_e]; ring

/-- The rounds of a list multiply `c_l` by the product of the factors. -/
lemma rounds_eq (L : List ℕ) (z : ZMod n → ℂ) :
    rounds n L z = fun j => ∑ l ∈ range n, ((L.map fun k => lam n k l).prod * coef n z l) *
      e n l j := by
  induction L with
  | nil => funext j; simpa [rounds] using parts z j
  | cons k L ih =>
    have : rounds n (k :: L) z = T n k (rounds n L z) := rfl
    rw [this, ih, T_parts]
    simp only [List.map_cons, List.prod_cons, mul_assoc]

/-- Step 4. All rounds but the one with `k = m` leave the mean and the part `e_m`. -/
lemma rounds_all {m : ℕ} (h1 : 1 ≤ m) (h2 : m < n) (z : ZMod n → ℂ) {L : List ℕ} (hL : L.Nodup)
    (hm : ∀ k, k ∈ L ↔ 1 ≤ k ∧ k < n ∧ k ≠ m) (j : ZMod n) :
    rounds n L z j = (∑ i, z i) / n +
      coef n z m * (∏ k ∈ (Ico 1 n).erase m, lam n k m) * zeta n ^ (m * j.val) := by
  have hS : L.toFinset = (Ico 1 n).erase m := by
    ext k; simp only [List.mem_toFinset, hm, mem_erase, mem_Ico]; tauto
  rw [rounds_eq]
  dsimp only
  rw [sum_eq_add_of_mem 0 m (mem_range.2 (by omega)) (mem_range.2 h2) (by omega)]
  · have p0 : (L.map fun k => lam n k 0).prod = 1 := by
      refine List.prod_eq_one fun x hx => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
      exact lam_zero ((hm k).1 hk).1 ((hm k).1 hk).2.1
    rw [p0, coef_zero, ← hS, List.prod_toFinset _ hL]
    simp only [e, zero_mul, pow_zero]; ring
  · intro l hl h
    have : (L.map fun k => lam n k l).prod = 0 :=
      List.prod_eq_zero (List.mem_map.2 ⟨l, (hm l).2 ⟨by omega, mem_range.1 hl, h.2⟩, lam_self l⟩)
    rw [this]; ring

/-- The corners `g + C ζ ^ (m j)` with `C ≠ 0` are those of a regular polygon, if `m` is prime to
`n`. -/
lemma regular_of {m : ℕ} {t : ℝ} (hm : m.Coprime n) (ht : exp (t * I) = zeta n ^ m) {g C : ℂ}
    (hC : C ≠ 0) {w : ZMod n → ℂ} (hw : ∀ j, w j = g + C * zeta n ^ (m * j.val)) :
    IsRegular w g t := by
  refine ⟨fun i j h => ?_, fun j h => ?_, fun j => ?_⟩
  · rw [hw, hw, pow_mul, pow_mul] at h
    exact ZMod.val_injective n ((prim.pow_of_coprime m hm).pow_inj (ZMod.val_lt i) (ZMod.val_lt j)
      (mul_left_cancel₀ hC (add_left_cancel h)))
  · rw [hw, add_eq_left] at h
    exact mul_ne_zero hC (pow_ne_zero _ zeta_ne) h
  · have := e_next m j
    rw [e, e] at this
    rw [turn, ht, hw, hw, this]; ring

end

/-- **Certifies `geo.shapes.polygons.proof`.** -/
theorem polygons {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    -- Step 1: the polygon `T_k(z)` exists, is unique and is given by the formula
    (∀ k, 1 ≤ k → k < n → ∀ z w : ZMod n → ℂ,
      (∀ j, turn (w j) (2 * π * k / n) (z j) = z (j + 1)) ↔ w = T n k z) ∧
    (∀ k, 1 ≤ k → 2 * k = n → ∀ (z : ZMod n → ℂ) j, T n k z j = (z j + z (j + 1)) / 2) ∧
    -- (a)
    (∀ k k', 1 ≤ k → k < n → 1 ≤ k' → k' < n → ∀ z : ZMod n → ℂ,
      T n k (T n k' z) = T n k' (T n k z)) ∧
    -- (b), and when only a point is left
    (∀ (z : ZMod n → ℂ) m, 1 ≤ m → m < n → ∃ C : ℂ, (C = 0 ↔ coef n z m = 0) ∧
      ∀ L : List ℕ, L.Nodup → (∀ k, k ∈ L ↔ 1 ≤ k ∧ k < n ∧ k ≠ m) →
        ∀ j, rounds n L z j = (∑ i, z i) / n + C * zeta n ^ (m * j.val)) ∧
    -- the regular polygons
    (∀ (z : ZMod n → ℂ) (L : List ℕ), L.Nodup →
      ((∀ k, k ∈ L ↔ 1 ≤ k ∧ k < n ∧ k ≠ 1) →
        (∀ j, rounds n L z j = (∑ i, z i) / n) ∨
          IsRegular (rounds n L z) ((∑ i, z i) / n) (2 * π / n)) ∧
      ((∀ k, k ∈ L ↔ 1 ≤ k ∧ k < n ∧ k ≠ n - 1) →
        (∀ j, rounds n L z j = (∑ i, z i) / n) ∨
          IsRegular (rounds n L z) ((∑ i, z i) / n) (-(2 * π / n)))) := by
  refine ⟨fun k h1 h2 => turn_iff h1 h2, fun k h1 h2 => T_mid h1 h2, ?_, ?_, ?_⟩
  · intro k k' _ _ _ _ z
    -- Step 3
    have h : z = fun j => ∑ l ∈ range n, coef n z l * e n l j := funext (parts z)
    rw [h, T_parts, T_parts, T_parts, T_parts]
    funext j
    exact sum_congr rfl fun l _ => by ring
  · intro z m h1 h2
    refine ⟨coef n z m * ∏ k ∈ (Ico 1 n).erase m, lam n k m, ?_, fun L hL hm j =>
      rounds_all h1 h2 z hL hm j⟩
    have hP : ∏ k ∈ (Ico 1 n).erase m, lam n k m ≠ 0 := by
      refine prod_ne_zero_iff.2 fun k hk => ?_
      rw [mem_erase, mem_Ico] at hk
      exact lam_ne hk.2.1 hk.2.2 h2 hk.1
    simp [hP]
  · intro z L hL
    constructor
    · intro hm
      have h := rounds_all le_rfl (by omega) z hL hm
      by_cases hC : coef n z 1 * (∏ k ∈ (Ico 1 n).erase 1, lam n k 1) = 0
      · left; intro j; rw [h, hC]; ring
      · right
        refine regular_of (Nat.coprime_one_left n) ?_ hC h
        rw [← exp_turn]; simp
    · intro hm
      have h := rounds_all (m := n - 1) (by omega) (by omega) z hL hm
      by_cases hC : coef n z (n - 1) * (∏ k ∈ (Ico 1 n).erase (n - 1), lam n k (n - 1)) = 0
      · left; intro j; rw [h, hC]; ring
      · right
        refine regular_of ?_ ?_ hC h
        · have := Nat.coprime_self_sub_left (m := 1) (n := n) (by omega)
          simpa using this
        · have h3 : zeta n ^ (n - 1) * zeta n = 1 := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]; exact prim.pow_eq_one
          rw [eq_inv_of_mul_eq_one_left h3, zeta, ← exp_neg]
          congr 1; push_cast; ring

/-! ### Four corners -/

lemma zeta_four : zeta 4 = I := by
  calc zeta 4 = exp (π / 2 * I) := by rw [zeta]; congr 1; push_cast; ring
    _ = I := exp_pi_div_two_mul_I

lemma all4 {P : ZMod 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ j, P j := by
  intro j
  change Fin 4 at j
  fin_cases j
  exacts [h0, h1, h2, h3]

lemma one_add_I_ne : (1 : ℂ) + I ≠ 0 := fun h => by simpa using congrArg re h

/-- The round with `k = 3` for four corners. -/
lemma T43 (z : ZMod 4 → ℂ) (j : ZMod 4) : T 4 3 z j = (z (j + 1) + I * z j) / (1 + I) := by
  rw [T, zeta_four, I_pow_three]; ring

lemma T42 (z : ZMod 4 → ℂ) (j : ZMod 4) : T 4 2 z j = (z j + z (j + 1)) / 2 :=
  T_mid (by norm_num) (by norm_num) z j

/-- The centre `w` of the square that is erected on the right of the side from `p` to `q`: the
counterclockwise quarter turn about `w` carries `q` to `p`. For a polygon in counterclockwise order
the right side is the outer side. -/
def IsCentre (p q w : ℂ) : Prop := turn w (π / 2) q = p

lemma isCentre_iff (p q w : ℂ) : IsCentre p q w ↔ w = (q + I * p) / (1 + I) := by
  have e2 : exp ((π / 2 : ℝ) * I) = I := by push_cast; exact exp_pi_div_two_mul_I
  rw [IsCentre, turn, e2, eq_div_iff one_add_I_ne]
  constructor <;> intro h
  · linear_combination I * h + (w - q) * I_sq
  · linear_combination -I * h + (w - p) * I_sq

/-- The centre is on the right of the side. -/
lemma IsCentre.right {p q w : ℂ} (hpq : p ≠ q) (h : IsCentre p q w) : cross p q w < 0 := by
  have h1 : w = (p + q) / 2 - I / 2 * (q - p) := by
    rw [(isCentre_iff p q w).1 h, div_eq_iff one_add_I_ne]
    linear_combination (q - p) / 2 * I_sq
  have h2 : cross p q w = -normSq (q - p) / 2 := by
    rw [h1, normSq_apply]; simp [cross]; ring
  rw [h2]
  have := normSq_pos.2 (sub_ne_zero.2 hpq.symm)
  linarith

/-- The quadrilateral of the example. -/
noncomputable def quad : ZMod 4 → ℂ := (![0, 4, 6 + 4 * I, 2 * I] : Fin 4 → ℂ)

/-- The four centres. -/
noncomputable def centres : ZMod 4 → ℂ := (![2 - 2 * I, 7 + I, 2 + 6 * I, -1 + I] : Fin 4 → ℂ)

/-- The four midpoints. -/
noncomputable def mids : ZMod 4 → ℂ :=
  (![(9 - I) / 2, (9 + 7 * I) / 2, (1 + 7 * I) / 2, (1 - I) / 2] : Fin 4 → ℂ)

/-- The theorem of van Aubel, from the last round. -/
lemma van_aubel (z : ZMod 4 → ℂ) :
    T 4 3 z 3 - T 4 3 z 1 = I * (T 4 3 z 2 - T 4 3 z 0) := by
  obtain ⟨-, -, -, h, -⟩ := polygons (n := 4) (by norm_num)
  obtain ⟨C, -, hC⟩ := h z 1 le_rfl (by norm_num)
  have h1 := hC [2, 3] (by decide) (by intro k; simp; omega)
  have h2 : ∀ j, rounds 4 [2, 3] z j = (T 4 3 z j + T 4 3 z (j + 1)) / 2 := fun j => T42 _ j
  have a0 := (h2 0).symm.trans (h1 0)
  have a1 := (h2 1).symm.trans (h1 1)
  have a2 := (h2 2).symm.trans (h1 2)
  rw [zeta_four] at a0 a1 a2
  rw [show (0 : ZMod 4) + 1 = 1 from rfl, show (0 : ZMod 4).val = 0 from rfl] at a0
  rw [show (1 : ZMod 4) + 1 = 2 from rfl, show (1 : ZMod 4).val = 1 from rfl] at a1
  rw [show (2 : ZMod 4) + 1 = 3 from rfl, show (2 : ZMod 4).val = 2 from rfl] at a2
  norm_num at a0 a1 a2
  linear_combination 2 * a2 - 2 * a1 - I * (2 * a1 - 2 * a0) - 2 * C * I_sq

/-- **Certifies `geo.shapes.eg-squares`.** -/
theorem eg_squares :
    -- counterclockwise order and convex, no two sides parallel
    (∀ j, 0 < cross (quad j) (quad (j + 1)) (quad (j + 2))) ∧
    (∀ i j, i ≠ j → ((quad (i + 1) - quad i) * (starRingEnd ℂ) (quad (j + 1) - quad j)).im ≠ 0) ∧
    -- the centres of the squares outside
    zeta 4 = I ∧ (∀ j, IsCentre (quad j) (quad (j + 1)) (centres j)) ∧ T 4 3 quad = centres ∧
    -- the midpoints are the corners of a square with the side `4` around the mean
    T 4 2 centres = mids ∧ (∀ j, mids j = (centres j + centres (j + 1)) / 2) ∧
    (∑ j, quad j) / 4 = (5 + 3 * I) / 2 ∧
    IsRegular mids ((5 + 3 * I) / 2) (π / 2) ∧ (∀ j, dist (mids j) (mids (j + 1)) = 4) ∧
    -- the segments between opposite centres
    centres 2 - centres 0 = 8 * I ∧ centres 3 - centres 1 = -8 ∧
    -- van Aubel, for every quadrilateral
    (∀ z : ZMod 4 → ℂ, T 4 3 z 3 - T 4 3 z 1 = I * (T 4 3 z 2 - T 4 3 z 0)) := by
  have q0 : quad 0 = 0 := rfl
  have q1 : quad 1 = 4 := rfl
  have q2 : quad 2 = 6 + 4 * I := rfl
  have q3 : quad 3 = 2 * I := rfl
  have c0 : centres 0 = 2 - 2 * I := rfl
  have c1 : centres 1 = 7 + I := rfl
  have c2 : centres 2 = 2 + 6 * I := rfl
  have c3 : centres 3 = -1 + I := rfl
  have m0 : mids 0 = (9 - I) / 2 := rfl
  have m1 : mids 1 = (9 + 7 * I) / 2 := rfl
  have m2 : mids 2 = (1 + 7 * I) / 2 := rfl
  have m3 : mids 3 = (1 - I) / 2 := rfl
  have s0 : (0 : ZMod 4) + 1 = 1 := rfl
  have s1 : (1 : ZMod 4) + 1 = 2 := rfl
  have s2 : (2 : ZMod 4) + 1 = 3 := rfl
  have s3 : (3 : ZMod 4) + 1 = 0 := rfl
  have t0 : (0 : ZMod 4) + 2 = 2 := rfl
  have t1 : (1 : ZMod 4) + 2 = 3 := rfl
  have t2 : (2 : ZMod 4) + 2 = 0 := rfl
  have t3 : (3 : ZMod 4) + 2 = 1 := rfl
  have hT : ∀ j, centres j = (quad (j + 1) + I * quad j) / (1 + I) := by
    refine all4 ?_ ?_ ?_ ?_ <;> rw [eq_div_iff one_add_I_ne] <;>
      simp only [s0, s1, s2, s3, q0, q1, q2, q3, c0, c1, c2, c3]
    · linear_combination -2 * I_sq
    · linear_combination I_sq
    · linear_combination 2 * I_sq
    · linear_combination -I_sq
  have hM : ∀ j, mids j = (centres j + centres (j + 1)) / 2 := by
    refine all4 ?_ ?_ ?_ ?_ <;>
      simp only [s0, s1, s2, s3, m0, m1, m2, m3, c0, c1, c2, c3] <;> ring
  have e2 : exp ((π / 2 : ℝ) * I) = I := by push_cast; exact exp_pi_div_two_mul_I
  have hreg : ∀ j, mids (j + 1) = turn ((5 + 3 * I) / 2) (π / 2) (mids j) := by
    refine all4 ?_ ?_ ?_ ?_ <;> rw [turn, e2] <;> simp only [s0, s1, s2, s3, m0, m1, m2, m3]
    · linear_combination 2 * I_sq
    · linear_combination -2 * I_sq
    · linear_combination -2 * I_sq
    · linear_combination 2 * I_sq
  refine ⟨?_, ?_, zeta_four, fun j => (isCentre_iff _ _ _).2 (hT j),
    funext fun j => (T43 quad j).trans (hT j).symm, funext fun j => (T42 _ j).trans (hM j).symm, hM,
    ?_, ⟨?_, ?_, hreg⟩, ?_, ?_, ?_, van_aubel⟩
  · refine all4 ?_ ?_ ?_ ?_ <;> simp only [s0, s1, s2, s3, t0, t1, t2, t3, q0, q1, q2, q3] <;>
      simp [cross] <;> norm_num
  · refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> intro h <;>
      first
      | exact absurd rfl h
      | (simp only [s0, s1, s2, s3, q0, q1, q2, q3]; norm_num)
  · have : ∑ j, quad j = quad 0 + quad 1 + quad 2 + quad 3 := Fin.sum_univ_four (f := quad)
    rw [this, q0, q1, q2, q3]; ring
  · intro i j
    revert i j
    refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> intro h <;>
      first
      | rfl
      | (exfalso; simp only [m0, m1, m2, m3, Complex.ext_iff] at h; norm_num at h)
  · refine all4 ?_ ?_ ?_ ?_ <;> intro h <;>
      simp only [m0, m1, m2, m3, Complex.ext_iff] at h <;> norm_num at h
  · refine all4 ?_ ?_ ?_ ?_ <;> simp only [s0, s1, s2, s3, m0, m1, m2, m3, dist_eq]
    · rw [show (9 - I) / 2 - (9 + 7 * I) / 2 = -(4 * I) by ring]; simp
    · rw [show (9 + 7 * I) / 2 - (1 + 7 * I) / 2 = 4 by ring]; simp
    · rw [show (1 + 7 * I) / 2 - (1 - I) / 2 = 4 * I by ring]; simp
    · rw [show (1 - I) / 2 - (9 - I) / 2 = -4 by ring]; simp
  · rw [c0, c2]; ring
  · rw [c1, c3]; ring

/-- **Certifies `x.geo.shapes.parallelogram.solution`.** A quadrilateral `z` that is convex and in
counterclockwise order turns left at each corner. -/
theorem parallelogram {z w : ZMod 4 → ℂ} (hz : ∀ j, 0 < cross (z j) (z (j + 1)) (z (j + 2)))
    (hw : ∀ j, IsCentre (z j) (z (j + 1)) (w j)) :
    -- the squares are outside
    (∀ j, cross (z j) (z (j + 1)) (w j) < 0) ∧
    -- the answer
    (∃ g C D : ℂ, (∀ j : ZMod 4, w j = g + C * I ^ j.val + D * (-1) ^ j.val) ∧
      (D = 0 ↔ z 0 + z 2 = z 1 + z 3)) ∧
    ((∃ g, IsRegular w g (π / 2)) ↔ z 1 - z 0 = z 2 - z 3) := by
  have hwT : ∀ j, w j = T 4 3 z j := fun j => by rw [T43]; exact (isCentre_iff _ _ _).1 (hw j)
  -- the parts of `z`
  have parts4 : ∀ (u : ZMod 4 → ℂ) (j : ZMod 4), u j = coef 4 u 0 + coef 4 u 1 * I ^ j.val +
      coef 4 u 2 * (-1) ^ j.val + coef 4 u 3 * (-I) ^ j.val := by
    intro u j
    have h := parts u j
    simp only [sum_range_succ, sum_range_zero, e, zeta_four, pow_mul, I_sq, I_pow_three, pow_zero,
      pow_one, one_pow, mul_one, zero_add] at h
    exact h
  have c2 : ∀ u : ZMod 4 → ℂ, 4 * coef 4 u 2 = u 0 - u 1 + u 2 - u 3 := by
    intro u
    have h : ∀ f : ZMod 4 → ℂ, ∑ j, f j = f 0 + f 1 + f 2 + f 3 := fun f =>
      Fin.sum_univ_four (f := f)
    rw [coef, h]
    simp only [e, zeta_four, show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl,
      show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl, pow_mul, I_sq]
    norm_num
    ring
  -- Step 1: the factors of the round with `k = 3`
  set C := coef 4 z 1 * ((I + I) / (1 + I)) with hCdef
  set D := coef 4 z 2 * ((-1 + I) / (1 + I)) with hDdef
  have step1 : ∀ j : ZMod 4, w j = coef 4 z 0 + C * I ^ j.val + D * (-1) ^ j.val := by
    intro j
    have h := congrFun (T_parts (n := 4) 3 (coef 4 z)) j
    have hz' : (fun j => ∑ l ∈ range 4, coef 4 z l * e 4 l j) = z := (funext (parts z)).symm
    rw [hz', ← hwT] at h
    rw [h]
    simp only [sum_range_succ, sum_range_zero, e, lam, zeta_four, pow_mul, I_sq, I_pow_three,
      pow_zero, pow_one, one_pow, mul_one, zero_add, sub_neg_eq_add, neg_add_cancel, zero_div,
      zero_mul, add_zero, div_self one_add_I_ne, one_mul]
    rw [hCdef, hDdef]; ring
  have hfac : (-1 + I) / (1 + I) ≠ 0 :=
    div_ne_zero (fun h => by simpa using congrArg im h) one_add_I_ne
  have hD : D = 0 ↔ z 0 + z 2 = z 1 + z 3 := by
    rw [hDdef, mul_eq_zero, or_iff_left hfac]
    have h := c2 z
    constructor <;> intro h1
    · rw [h1] at h; linear_combination -h
    · have : 4 * coef 4 z 2 = 0 := by rw [h]; linear_combination h1
      simpa using this
  have e2 : exp ((π / 2 : ℝ) * I) = I := by push_cast; exact exp_pi_div_two_mul_I
  refine ⟨fun j => (hw j).right fun h => ?_, ⟨_, C, D, step1, hD⟩, ?_⟩
  · have := hz j
    rw [h] at this
    exact (Turns.cross_ne this).1 rfl
  · have hpar : z 1 - z 0 = z 2 - z 3 ↔ z 0 + z 2 = z 1 + z 3 := by
      constructor <;> intro h <;> linear_combination -h
    rw [hpar, ← hD]
    constructor
    · -- Step 2: in a square the alternating part is zero
      rintro ⟨g, -, -, h⟩
      have a0 := h 0
      have a1 := h 1
      have a2 := h 2
      rw [turn, e2] at a0 a1 a2
      rw [show (0 : ZMod 4) + 1 = 1 from rfl] at a0
      rw [show (1 : ZMod 4) + 1 = 2 from rfl] at a1
      rw [show (2 : ZMod 4) + 1 = 3 from rfl] at a2
      have b0 := step1 0
      have b1 := step1 1
      have b2 := step1 2
      have b3 := step1 3
      rw [show (0 : ZMod 4).val = 0 from rfl] at b0
      rw [show (1 : ZMod 4).val = 1 from rfl] at b1
      rw [show (2 : ZMod 4).val = 2 from rfl, I_sq] at b2
      rw [show (3 : ZMod 4).val = 3 from rfl, I_pow_three] at b3
      have h1 : 4 * D = w 0 - w 1 + w 2 - w 3 := by rw [b0, b1, b2, b3]; ring
      have h2 : w 0 - w 1 + w 2 - w 3 = 0 := by
        rw [a2, a1, a0]; linear_combination -(I - 1) * (w 0 - g) * I_sq
      rw [h2] at h1
      simpa using h1
    · intro h0
      -- Step 3: `C ≠ 0`
      have hc2 : coef 4 z 2 = 0 := by
        rw [hDdef, mul_eq_zero, or_iff_left hfac] at h0; exact h0
      have hC : C ≠ 0 := by
        intro hC
        have hc1 : coef 4 z 1 = 0 := by
          rw [hCdef, mul_eq_zero] at hC
          refine hC.resolve_right (div_ne_zero (fun h => ?_) one_add_I_ne)
          have := congrArg im h
          norm_num at this
        have p0 := parts4 z 0
        have p1 := parts4 z 1
        have p2 := parts4 z 2
        rw [hc1, hc2] at p0 p1 p2
        rw [show (0 : ZMod 4).val = 0 from rfl] at p0
        rw [show (1 : ZMod 4).val = 1 from rfl] at p1
        rw [show (2 : ZMod 4).val = 2 from rfl, neg_sq, I_sq] at p2
        have h := hz 0
        rw [show (0 : ZMod 4) + 1 = 1 from rfl, show (0 : ZMod 4) + 2 = 2 from rfl, p0, p1, p2] at h
        simp [cross] at h
        nlinarith [sq_nonneg (coef 4 z 3).re, sq_nonneg (coef 4 z 3).im]
      refine ⟨coef 4 z 0, regular_of (m := 1) (Nat.coprime_one_left 4) ?_ hC fun j => ?_⟩
      · rw [e2, zeta_four, pow_one]
      · rw [step1, h0, zeta_four, one_mul]; ring

end Arche.Lessons.Next.N10Shapes.Polygons
