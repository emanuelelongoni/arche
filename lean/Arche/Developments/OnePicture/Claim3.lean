import Arche.Developments.OnePicture.Claim1
import Arche.Lessons.ProjectivePlanes.BruckRyser

set_option autoImplicit false

namespace Arche.Developments.OnePicture.Claim3

/-!
Certificate for the claim `m3` of `dev.geo.projective.order.one-picture-in-common`, stated in the
section "Forty-three sums".

The numbers `x_1, ..., x_44` of the page are `x 0, ..., x 43` here.
-/

open Finset
open Claim1 (IsPlane)
open scoped Classical

/-- The sum of the numbers on the card `c`. -/
noncomputable def cardSum {P L R : Type*} [Fintype P] [CommRing R] (I : P → L → Prop) (x : P → R)
    (c : L) : R := ∑ p with I p c, x p

/-- The four expressions of the page. -/
def four {R : Type*} [CommRing R] (x : Fin 4 → R) : Fin 4 → R :=
  ![2 * x 0 + x 1 + x 2, -x 0 + 2 * x 1 + x 3, -x 0 + 2 * x 2 - x 3, -x 1 + x 2 + 2 * x 3]

/-- The formulas of the note, divided by 6. -/
def back (y : Fin 4 → ℚ) : Fin 4 → ℚ :=
  ![(2 * y 0 - y 1 - y 2) / 6, (y 0 + 2 * y 1 - y 3) / 6, (y 0 + 2 * y 2 + y 3) / 6,
    (y 1 - y 2 + 2 * y 3) / 6]

/-- The place `j` of the block `i`, counted from 0, among the 44 numbers. -/
def place : Fin 11 × Fin 4 ≃ Fin 44 := finProdFinEquiv

theorem place_val (i : Fin 11) (j : Fin 4) : (place (i, j) : ℕ) = j + 4 * i := rfl

/-- The numbers `y_1, ..., y_44`: the four expressions in each of the eleven blocks of four. -/
def blocks (x : Fin 44 → ℚ) (t : Fin 44) : ℚ :=
  four (fun j => x (place ((place.symm t).1, j))) (place.symm t).2

/-- The way back in each block. -/
def unblocks (y : Fin 44 → ℚ) (t : Fin 44) : ℚ :=
  back (fun j => y (place ((place.symm t).1, j))) (place.symm t).2

theorem four_back (y : Fin 4 → ℚ) : four (back y) = y := by
  funext j
  fin_cases j <;> simp [four, back] <;> ring

theorem back_four (x : Fin 4 → ℚ) : back (four x) = x := by
  funext j
  fin_cases j <;> simp [four, back] <;> ring

theorem four_squares {R : Type*} [CommRing R] (x : Fin 4 → R) :
    6 * ∑ j, x j ^ 2 = ∑ j, four x j ^ 2 := by
  simp [four, Fin.sum_univ_four]
  ring

theorem blocks_unblocks (y : Fin 44 → ℚ) : blocks (unblocks y) = y := by
  funext t
  simp only [blocks, unblocks, Equiv.symm_apply_apply, four_back, Prod.mk.eta,
    Equiv.apply_symm_apply]

theorem unblocks_blocks (x : Fin 44 → ℚ) : unblocks (blocks x) = x := by
  funext t
  simp only [blocks, unblocks, Equiv.symm_apply_apply, back_four, Prod.mk.eta,
    Equiv.apply_symm_apply]

theorem blocks_squares (x : Fin 44 → ℚ) : 6 * ∑ t, x t ^ 2 = ∑ t, blocks x t ^ 2 := by
  rw [← place.sum_comp fun t => x t ^ 2, ← place.sum_comp fun t => blocks x t ^ 2, Fintype.sum_prod_type,
    Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [four_squares]
  simp only [blocks, Equiv.symm_apply_apply]

/-- `x` is a linear expression in `y`. -/
def unblocksLinear : (Fin 44 → ℚ) →ₗ[ℚ] (Fin 44 → ℚ) where
  toFun := unblocks
  map_add' x y := by
    funext t
    simp only [unblocks, Pi.add_apply]
    generalize (place.symm t).2 = j
    fin_cases j <;> simp [back] <;> ring
  map_smul' c x := by
    funext t
    simp only [unblocks, Pi.smul_apply, RingHom.id_apply]
    generalize (place.symm t).2 = j
    fin_cases j <;> simp [back] <;> ring

/-- Add the squares: how often `x_j ^ 2` and `x_j x_k` occur on both sides. -/
theorem squares {P L R : Type*} [Fintype P] [Fintype L] [CommRing R] {I : P → L → Prop}
    (h : IsPlane I) {n : ℕ} (size : ∀ c, Nat.card {p // I p c} = n + 1) (x : P → R) :
    ∑ c, cardSum I x c ^ 2 = n * ∑ p, x p ^ 2 + (∑ p, x p) ^ 2 := by
  obtain ⟨k, -, hl, hp, -, -⟩ := Claim1.order h
  have kn : k = n := by
    obtain ⟨a, -⟩ := h.2.2
    obtain ⟨c, -⟩ := Claim1.without h a
    have := hl c
    have := size c
    omega
  subst kn
  have pairs (p q : P) : ∑ c, (if I p c ∧ I q c then (1 : R) else 0) =
      (if p = q then (k : R) else 0) + 1 := by
    rw [sum_boole]
    split_ifs with e
    · subst e
      have := hp p
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
      simp [this]
    · obtain ⟨c, hc, uc⟩ := h.2.1 p q e
      have : (univ.filter fun c => I p c ∧ I q c) = {c} := by
        ext d
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨uc d, fun e => e ▸ hc⟩
      simp [this]
  calc ∑ c, cardSum I x c ^ 2
      = ∑ c, ∑ p, ∑ q, (if I p c ∧ I q c then (1 : R) else 0) * (x p * x q) := by
        refine sum_congr rfl fun c _ => ?_
        rw [cardSum, sum_filter, sq, sum_mul_sum]
        refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
        by_cases a : I p c <;> by_cases b : I q c <;> simp [a, b]
    _ = ∑ p, ∑ q, ((if p = q then (k : R) else 0) + 1) * (x p * x q) := by
        rw [sum_comm]
        refine sum_congr rfl fun p _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun q _ => ?_
        rw [← sum_mul, pairs]
    _ = _ := by
        simp only [add_mul, one_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ,
          ite_true]
        rw [mul_sum, sq (∑ p, x p), sum_mul_sum]
        congr 1
        exact sum_congr rfl fun p _ => by ring

/-- The choice of the signs, for `k` linear expressions in `k + 1` unknowns. -/
theorem signs (k : ℕ) (M : Fin k → (Fin (k + 1) → ℚ) →ₗ[ℚ] ℚ) :
    ∃ y : Fin (k + 1) → ℚ, y (Fin.last k) = 1 ∧ ∀ i, M i y ^ 2 = y i.castSucc ^ 2 := by
  let e := finSuccEquivLast (n := k)
  obtain ⟨y, h1, h2⟩ := Lessons.ProjectivePlanes.BruckRyser.cancel
    (fun i => (M i).comp (LinearMap.funLeft ℚ ℚ e)) univ
  refine ⟨LinearMap.funLeft ℚ ℚ e y, ?_, fun i => ?_⟩
  · simpa [LinearMap.funLeft_apply, e] using h1
  · have := h2 i (mem_univ i)
    rw [LinearMap.comp_apply] at this
    rw [this]
    simp [LinearMap.funLeft_apply, e]

/-- The sum on a card is a linear expression in `x_1, ..., x_44`. -/
noncomputable def cardLinear (J : Fin 43 → Fin 43 → Prop) (i : Fin 43) :
    (Fin 44 → ℚ) →ₗ[ℚ] ℚ where
  toFun x := cardSum J (fun j => x j.castSucc) i
  map_add' x y := by simp [cardSum, sum_add_distrib]
  map_smul' c x := by simp [cardSum, mul_sum]

/-- The three rules do not depend on the names of the pictures and cards. -/
theorem renumber {P L A B : Type*} {I : P → L → Prop} (h : IsPlane I) (a : A ≃ P) (b : B ≃ L) :
    IsPlane fun j i => I (a j) (b i) := by
  obtain ⟨one, two, p, q, r, s, h1, h2, h3, h4, h5, h6, t⟩ := h
  refine ⟨fun c d ne => ?_, fun x y ne => ?_, a.symm p, a.symm q, a.symm r, a.symm s, ?_⟩
  · obtain ⟨z, hz, uz⟩ := one (b c) (b d) (b.injective.ne ne)
    exact ⟨a.symm z, by simpa using hz, fun w hw => by simp [← uz (a w) hw]⟩
  · obtain ⟨z, hz, uz⟩ := two (a x) (a y) (a.injective.ne ne)
    exact ⟨b.symm z, by simpa using hz, fun w hw => by simp [← uz (b w) hw]⟩
  · refine ⟨a.symm.injective.ne h1, a.symm.injective.ne h2, a.symm.injective.ne h3,
      a.symm.injective.ne h4, a.symm.injective.ne h5, a.symm.injective.ne h6, fun l => ?_⟩
    simpa using t (b l)

/-- The equation with `6 x_44 ^ 2` on both sides. -/
theorem deck_equation {J : Fin 43 → Fin 43 → Prop} (h : IsPlane J)
    (size : ∀ c, Nat.card {p // J p c} = 7) (x : Fin 44 → ℚ) :
    ∑ i, cardSum J (fun j => x j.castSucc) i ^ 2 + 6 * x (Fin.last 43) ^ 2 =
      ∑ t, blocks x t ^ 2 + (∑ j : Fin 43, x j.castSucc) ^ 2 := by
  have a := squares h (n := 6) size fun j => x j.castSucc
  have b := blocks_squares x
  rw [Fin.sum_univ_castSucc] at b
  push_cast at a
  linarith

theorem deck_choice {J : Fin 43 → Fin 43 → Prop} (h : IsPlane J)
    (size : ∀ c, Nat.card {p // J p c} = 7) :
    ∃ x : Fin 44 → ℚ,
      (∀ i, cardSum J (fun j => x j.castSucc) i ^ 2 = blocks x i.castSucc ^ 2) ∧
      blocks x (Fin.last 43) = 1 ∧
      6 * x (Fin.last 43) ^ 2 = 1 + (∑ j : Fin 43, x j.castSucc) ^ 2 := by
  obtain ⟨y, h1, h2⟩ := signs 43 fun i => (cardLinear J i).comp unblocksLinear
  have e : blocks (unblocks y) = y := blocks_unblocks y
  have h3 (i : Fin 43) : cardSum J (fun j => unblocks y j.castSucc) i ^ 2 = y i.castSucc ^ 2 := h2 i
  refine ⟨unblocks y, fun i => by rw [e]; exact h3 i, by rw [e]; exact h1, ?_⟩
  have := deck_equation h size (unblocks y)
  rw [e, Fin.sum_univ_castSucc (fun t => y t ^ 2), h1, sum_congr rfl fun i _ => h3 i] at this
  linarith

/-- The claim `m3`. -/
theorem certificate :
    -- a plane with `n + 1` pictures on each card, and any numbers on its pictures, from any
    -- commutative ring (so rational or real numbers): the sum of the squares of the card sums
    (∀ (P L R : Type*) [Fintype P] [Fintype L] [CommRing R] (I : P → L → Prop) (n : ℕ),
      IsPlane I → (∀ c, Nat.card {p // I p c} = n + 1) → ∀ x : P → R,
      ∑ c, cardSum I x c ^ 2 = n * ∑ p, x p ^ 2 + (∑ p, x p) ^ 2) ∧
    -- the identity with the four expressions of the page
    (∀ x1 x2 x3 x4 y1 y2 y3 y4 : ℚ, y1 = 2 * x1 + x2 + x3 → y2 = -x1 + 2 * x2 + x4 →
      y3 = -x1 + 2 * x3 - x4 → y4 = -x2 + x3 + 2 * x4 →
      6 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) = y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2) ∧
    -- the note: these expressions have the values `y` exactly if `x` is computed from `y` like this
    (∀ x1 x2 x3 x4 y1 y2 y3 y4 : ℚ,
      (y1 = 2 * x1 + x2 + x3 ∧ y2 = -x1 + 2 * x2 + x4 ∧ y3 = -x1 + 2 * x3 - x4 ∧
        y4 = -x2 + x3 + 2 * x4) ↔
      (6 * x1 = 2 * y1 - y2 - y3 ∧ 6 * x2 = y1 + 2 * y2 - y4 ∧ 6 * x3 = y1 + 2 * y3 + y4 ∧
        6 * x4 = y2 - y3 + 2 * y4)) ∧
    -- eleven blocks of four: `6 (x_1 ^ 2 + ... + x_44 ^ 2) = y_1 ^ 2 + ... + y_44 ^ 2`, and the `y_j`
    -- may be chosen freely
    ((∀ x : Fin 44 → ℚ, 6 * ∑ t, x t ^ 2 = ∑ t, blocks x t ^ 2) ∧ Function.Bijective blocks) ∧
    -- one step of the choice of signs: `y` has the coefficient `c`, and `r` is the rest
    (∀ c r : ℚ, (c ≠ 1 → ∃! y, c * y + r = y) ∧ (c = 1 → ∃! y, c * y + r = -y)) ∧
    -- all steps: for linear expressions `L_1, ..., L_43` in `y_1, ..., y_44` there are values with
    -- `y_44 = 1` and `L_i ^ 2 = y_i ^ 2` for all `i ≤ 43`
    (∀ M : Fin 43 → (Fin 44 → ℚ) →ₗ[ℚ] ℚ,
      ∃ y : Fin 44 → ℚ, y (Fin.last 43) = 1 ∧ ∀ i, M i y ^ 2 = y i.castSucc ^ 2) ∧
    -- a deck with 7 pictures on each card has 43 pictures and 43 cards; number them in any way
    ∀ (P L : Type*) (I : P → L → Prop), Finite P → IsPlane I →
      (∀ c, Nat.card {p // I p c} = 7) →
      (Nonempty (Fin 43 ≃ P) ∧ Nonempty (Fin 43 ≃ L)) ∧
      (∀ (a : Fin 43 ≃ P) (b : Fin 43 ≃ L),
        -- the equation with `x_44`
        (∀ x : Fin 44 → ℚ,
          ∑ i, cardSum (fun j i => I (a j) (b i)) (fun j => x j.castSucc) i ^ 2 +
              6 * x (Fin.last 43) ^ 2 =
            ∑ t, blocks x t ^ 2 + (∑ j : Fin 43, x j.castSucc) ^ 2) ∧
        -- a choice of the numbers after which three squares remain
        ∃ x : Fin 44 → ℚ,
          (∀ i, cardSum (fun j i => I (a j) (b i)) (fun j => x j.castSucc) i ^ 2 =
            blocks x i.castSucc ^ 2) ∧
          blocks x (Fin.last 43) = 1 ∧
          6 * x (Fin.last 43) ^ 2 = 1 + (∑ j : Fin 43, x j.castSucc) ^ 2) ∧
      -- so there are rational numbers `x` and `w` with `6 x ^ 2 = 1 + w ^ 2`
      ∃ x w : ℚ, 6 * x ^ 2 = 1 + w ^ 2 := by
  refine ⟨fun P L R _ _ _ I n h size x => squares h size x, ?_, ?_,
    ⟨blocks_squares, Function.bijective_iff_has_inverse.mpr
      ⟨unblocks, unblocks_blocks, blocks_unblocks⟩⟩, fun c r => ⟨fun hc => ?_, fun hc => ?_⟩,
    signs 43, ?_⟩
  · rintro x1 x2 x3 x4 y1 y2 y3 y4 rfl rfl rfl rfl
    ring
  · intro x1 x2 x3 x4 y1 y2 y3 y4
    constructor
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · have ne : 1 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
    refine ⟨r / (1 - c), ?_, fun y hy => ?_⟩
    · field_simp
      ring
    · rw [eq_div_iff ne]
      linear_combination -hy
  · subst hc
    exact ⟨-r / 2, by ring, fun y hy => by linear_combination hy / 2⟩
  · intro P L I fin h size
    obtain ⟨n, -, hl, -, cp, cl⟩ := Claim1.order h
    have n6 : n = 6 := by
      obtain ⟨a, -⟩ := h.2.2
      obtain ⟨c, -⟩ := Claim1.without h a
      have := hl c
      have := size c
      omega
    subst n6
    have : Finite L := Nat.finite_of_card_ne_zero (by omega)
    have a := (Finite.equivFinOfCardEq cp).symm
    have b := (Finite.equivFinOfCardEq cl).symm
    have all (a : Fin 43 ≃ P) (b : Fin 43 ≃ L) := And.intro
      (deck_equation (renumber h a b) fun c => by
        rw [Nat.card_congr (a.subtypeEquiv (q := fun p => I p (b c)) fun _ => Iff.rfl), size])
      (deck_choice (renumber h a b) fun c => by
        rw [Nat.card_congr (a.subtypeEquiv (q := fun p => I p (b c)) fun _ => Iff.rfl), size])
    obtain ⟨-, x, -, -, hx⟩ := all a b
    exact ⟨⟨⟨a⟩, ⟨b⟩⟩, all, _, _, hx⟩

end Arche.Developments.OnePicture.Claim3
