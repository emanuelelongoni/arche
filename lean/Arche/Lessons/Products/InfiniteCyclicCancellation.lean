import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

/-! The infinite cyclic group cannot be cancelled from a direct product:
`grp.products.false-infinite-cyclic-is-cancellable.witness`. -/

namespace Arche.Lessons.Products.InfiniteCyclicCancellation

open Multiplicative

/-- The additive groups `ℤ/11` and `ℤ`, with their operation written as a product. -/
abbrev N := Multiplicative (ZMod 11)
abbrev Z := Multiplicative ℤ

/-- A unit of `ℤ/11` acts on `ℤ/11` by multiplication. -/
def scale : (ZMod 11)ˣ →* MulAut N where
  toFun k :=
    { toFun := fun x => ofAdd (k * x.toAdd)
      invFun := fun x => ofAdd ((k⁻¹ : (ZMod 11)ˣ) * x.toAdd)
      left_inv := fun x => congrArg ofAdd (k.inv_mul_cancel_left x.toAdd)
      right_inv := fun x => congrArg ofAdd (k.mul_inv_cancel_left x.toAdd)
      map_mul' := fun x y => congrArg ofAdd (mul_add (k : ZMod 11) x.toAdd y.toAdd) }
  map_one' := MulEquiv.ext fun x => congrArg ofAdd (one_mul x.toAdd)
  map_mul' k l := MulEquiv.ext fun x => congrArg ofAdd (mul_assoc (k : ZMod 11) l x.toAdd)

/-- `1 ∈ ℤ` acts on `ℤ/11` as `x ↦ kx`. -/
def action (k : (ZMod 11)ˣ) : Z →* MulAut N := scale.comp (zpowersHom _ k)

/-- The group `G_k = ℤ/11 ⋊ ℤ`. -/
abbrev G (k : (ZMod 11)ˣ) := N ⋊[action k] Z

/-- The element `(x, j)` of `G_k`. -/
def pt (k : (ZMod 11)ˣ) (x : ZMod 11) (j : ℤ) : G k := ⟨ofAdd x, ofAdd j⟩

theorem pt_ext {k : (ZMod 11)ˣ} {x x' : ZMod 11} {j j' : ℤ} :
    pt k x j = pt k x' j' ↔ x = x' ∧ j = j' :=
  ⟨fun h => ⟨congrArg (fun p : G k => p.left.toAdd) h, congrArg (fun p : G k => p.right.toAdd) h⟩,
    fun h => by rw [h.1, h.2]⟩

theorem one_eq (k : (ZMod 11)ˣ) : (1 : G k) = pt k 0 0 := rfl

/-- `(x, j)(x', j') = (x + k^j x', j + j')`. -/
theorem pt_mul (k : (ZMod 11)ˣ) (x x' : ZMod 11) (j j' : ℤ) :
    pt k x j * pt k x' j' = pt k (x + (k ^ j : (ZMod 11)ˣ) * x') (j + j') := rfl

/-- The second coordinate is a homomorphism to `ℤ`. -/
def second (k : (ZMod 11)ˣ) : G k →* Z := SemidirectProduct.rightHom

theorem pt_pow_left (k : (ZMod 11)ˣ) (x : ZMod 11) (m : ℕ) : pt k x 0 ^ m = pt k (m * x) 0 := by
  induction m with
  | zero => simp [one_eq]
  | succ m ih =>
    rw [pow_succ, ih, pt_mul, pt_ext]
    exact ⟨by push_cast; simp; ring, rfl⟩

theorem pt_zpow_right (k : (ZMod 11)ˣ) (j : ℤ) : pt k 0 1 ^ j = pt k 0 j := by
  have h : pt k 0 1 = SemidirectProduct.inr (ofAdd (1 : ℤ)) := rfl
  rw [h, ← map_zpow, ← ofAdd_zsmul]
  simp [pt]

/-- Every element is `(x, 0)(0, 1)^l`. -/
theorem pt_split (k : (ZMod 11)ˣ) (x : ZMod 11) (l : ℤ) : pt k x l = pt k x 0 * pt k 0 1 ^ l := by
  rw [pt_zpow_right, pt_mul, pt_ext]
  exact ⟨by simp, by simp⟩

/-- `(1, 0)` and `(0, 1)` generate `G_k`. -/
theorem finitely_generated (k : (ZMod 11)ˣ) : Group.FG (G k) := by
  refine Group.fg_iff.mpr ⟨{pt k 1 0, pt k 0 1}, ?_, by simp⟩
  refine (Subgroup.eq_top_iff' _).mpr fun p => ?_
  have left : pt k p.left.toAdd 0 = pt k 1 0 ^ p.left.toAdd.val := by
    rw [pt_pow_left, ZMod.natCast_zmod_val, mul_one]
  have split : p = pt k 1 0 ^ p.left.toAdd.val * pt k 0 1 ^ p.right.toAdd := by
    rw [← left]; exact pt_split k p.left.toAdd p.right.toAdd
  rw [split]
  exact mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _)
    (zpow_mem (Subgroup.subset_closure (by simp)) _)

/-- The multipliers 2 and 8 as units modulo 11. -/
def two : (ZMod 11)ˣ := ⟨2, 6, by decide, by decide⟩
def eight : (ZMod 11)ˣ := ⟨8, 7, by decide, by decide⟩

/-- The decisive congruence of step 1: `8^(7a + 10b) = 2^(21a + 30b) = 2^a (2^10)^(2a + 3b) = 2^a`. -/
theorem multiplier (a b : ℤ) : eight ^ (7 * a + 10 * b) = two ^ a := by
  have cube : eight = two ^ (3 : ℤ) := by decide
  have ten : two ^ (10 : ℤ) = 1 := by decide
  calc
    eight ^ (7 * a + 10 * b) = two ^ (21 * a + 30 * b) := by
      rw [cube, ← zpow_mul]; congr 1; ring
    _ = two ^ a * (two ^ (10 : ℤ)) ^ (2 * a + 3 * b) := by
      rw [← zpow_mul, ← zpow_add]; congr 1; ring
    _ = two ^ a := by rw [ten, one_zpow, mul_one]

/-- `Φ((x, a), b) = ((x, 7a + 10b), 2a + 3b)`. -/
def Phi (p : G two × Z) : G eight × Z :=
  (pt eight p.1.left.toAdd (7 * p.1.right.toAdd + 10 * p.2.toAdd),
    ofAdd (2 * p.1.right.toAdd + 3 * p.2.toAdd))

/-- `Ψ((x, c), d) = ((x, 3c - 10d), -2c + 7d)`. -/
def Psi (q : G eight × Z) : G two × Z :=
  (pt two q.1.left.toAdd (3 * q.1.right.toAdd - 10 * q.2.toAdd),
    ofAdd (-2 * q.1.right.toAdd + 7 * q.2.toAdd))

theorem Psi_Phi (p : G two × Z) : Psi (Phi p) = p := by
  obtain ⟨⟨x, a⟩, b⟩ := p
  have first : 3 * (7 * a.toAdd + 10 * b.toAdd) - 10 * (2 * a.toAdd + 3 * b.toAdd) = a.toAdd := by
    ring
  have last : -2 * (7 * a.toAdd + 10 * b.toAdd) + 7 * (2 * a.toAdd + 3 * b.toAdd) = b.toAdd := by
    ring
  exact Prod.ext (pt_ext.mpr ⟨rfl, first⟩) (congrArg ofAdd last)

theorem Phi_Psi (q : G eight × Z) : Phi (Psi q) = q := by
  obtain ⟨⟨x, c⟩, d⟩ := q
  have first : 7 * (3 * c.toAdd - 10 * d.toAdd) + 10 * (-2 * c.toAdd + 7 * d.toAdd) = c.toAdd := by
    ring
  have last : 2 * (3 * c.toAdd - 10 * d.toAdd) + 3 * (-2 * c.toAdd + 7 * d.toAdd) = d.toAdd := by
    ring
  exact Prod.ext (pt_ext.mpr ⟨rfl, first⟩) (congrArg ofAdd last)

theorem Phi_mul (p q : G two × Z) : Phi (p * q) = Phi p * Phi q := by
  obtain ⟨⟨x, a⟩, b⟩ := p
  obtain ⟨⟨x', a'⟩, b'⟩ := q
  refine Prod.ext ?_ ?_
  · change pt eight (x.toAdd + (two ^ a.toAdd : (ZMod 11)ˣ) * x'.toAdd)
        (7 * (a.toAdd + a'.toAdd) + 10 * (b.toAdd + b'.toAdd)) =
      pt eight x.toAdd (7 * a.toAdd + 10 * b.toAdd) *
        pt eight x'.toAdd (7 * a'.toAdd + 10 * b'.toAdd)
    rw [pt_mul, multiplier, pt_ext]
    exact ⟨rfl, by ring⟩
  · change ofAdd (2 * (a.toAdd + a'.toAdd) + 3 * (b.toAdd + b'.toAdd)) =
      ofAdd ((2 * a.toAdd + 3 * b.toAdd) + (2 * a'.toAdd + 3 * b'.toAdd))
    congr 1; ring

/-- Step 1: `G₂ × ℤ ≅ G₈ × ℤ`, with both directions named. -/
def productIso : G two × Z ≃* G eight × Z where
  toFun := Phi
  invFun := Psi
  left_inv := Psi_Phi
  right_inv := Phi_Psi
  map_mul' := Phi_mul

/-- The elements of finite order are exactly the `(x, 0)`. -/
theorem finite_order_iff (k : (ZMod 11)ˣ) (x : ZMod 11) (j : ℤ) :
    IsOfFinOrder (pt k x j) ↔ j = 0 := by
  constructor
  · intro h
    obtain ⟨m, mpos, hm⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    have image : (ofAdd j : Z) ^ m = 1 := by
      have := congrArg (second k) hm
      rwa [map_pow, map_one] at this
    have multiple : (m : ℤ) * j = 0 := by
      rw [← ofAdd_nsmul] at image
      simpa using congrArg toAdd image
    rcases mul_eq_zero.mp multiple with h | h
    · omega
    · exact h
  · rintro rfl
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨11, by decide, ?_⟩
    have eleven : ((11 : ℕ) : ZMod 11) = 0 := by decide
    rw [pt_pow_left, eleven, zero_mul, one_eq]

/-- Step 2: an isomorphism `θ : G₂ → G₈` has `θ(1, 0) = (u, 0)` with `u ≠ 0`, and
`θ(0, 1) = (y, j)` with `j = 1` or `j = -1`. -/
theorem shape (θ : G two ≃* G eight) : ∃ (u y : ZMod 11) (j : ℤ), u ≠ 0 ∧
    θ (pt two 1 0) = pt eight u 0 ∧ θ (pt two 0 1) = pt eight y j ∧ (j = 1 ∨ j = -1) := by
  -- θ preserves finite order, so it maps the (x, 0) to elements (x', 0).
  have torsion (x : ZMod 11) : ∃ u, θ (pt two x 0) = pt eight u 0 := by
    have h : IsOfFinOrder (θ (pt two x 0)) :=
      
      θ.toMonoidHom.isOfFinOrder ((finite_order_iff two x 0).mpr rfl)
    have zero := (finite_order_iff eight (θ (pt two x 0)).left.toAdd
      (θ (pt two x 0)).right.toAdd).mp h
    exact ⟨(θ (pt two x 0)).left.toAdd, pt_ext.mpr ⟨rfl, zero⟩⟩
  obtain ⟨u, hu⟩ := torsion 1
  let y := (θ (pt two 0 1)).left.toAdd
  let j := (θ (pt two 0 1)).right.toAdd
  have hy : θ (pt two 0 1) = pt eight y j := rfl
  have nonzero : u ≠ 0 := by
    intro h
    have : pt two 1 0 = pt two 0 0 := θ.injective (by
      rw [hu, h, ← one_eq, ← one_eq, map_one])
    exact absurd (pt_ext.mp this).1 (by decide)
  -- The image of (x, 0)(0, 1)^l has second coordinate l * j.
  have coordinate (x : ZMod 11) (l : ℤ) : second eight (θ (pt two x l)) = ofAdd (l * j) := by
    obtain ⟨v, hv⟩ := torsion x
    rw [pt_split, map_mul, map_zpow, hv, hy, map_mul, map_zpow]
    change (1 : Z) * (ofAdd j) ^ l = _
    rw [one_mul, ← ofAdd_zsmul, smul_eq_mul]
  obtain ⟨p, hp⟩ := θ.surjective (pt eight 0 1)
  have unit : p.right.toAdd * j = 1 := by
    have h := coordinate p.left.toAdd p.right.toAdd
    have hp' : θ (pt two p.left.toAdd p.right.toAdd) = pt eight 0 1 := hp
    rw [hp'] at h
    exact (congrArg toAdd h).symm
  exact ⟨u, y, j, nonzero, hu, hy, Int.eq_one_or_neg_one_of_mul_eq_one' unit |>.imp And.right
    And.right⟩

/-- Step 3: neither sign is possible, so `G₂` and `G₈` are not isomorphic. -/
theorem not_isomorphic : IsEmpty (G two ≃* G eight) := by
  refine ⟨fun θ => ?_⟩
  obtain ⟨u, y, j, nonzero, hu, hy, sign⟩ := shape θ
  have relation : pt two 0 1 * pt two 1 0 = pt two 2 0 * pt two 0 1 := by decide +revert
  have square : θ (pt two 2 0) = pt eight (2 * u) 0 := by
    have : pt two 2 0 = pt two 1 0 ^ 2 := by rw [pt_pow_left, pt_ext]; decide
    rw [this, map_pow, hu, pt_pow_left]; rfl
  have image := congrArg θ relation
  rw [map_mul, map_mul, hu, hy, square, pt_mul, pt_mul, pt_ext] at image
  have equation : ((eight ^ j : (ZMod 11)ˣ) : ZMod 11) * u = 2 * u := by
    have h := image.1
    simp only [zpow_zero, Units.val_one, one_mul] at h
    linear_combination h
  have plus : ((eight ^ (1 : ℤ) : (ZMod 11)ˣ) : ZMod 11) ≠ 2 := by decide
  have minus : ((eight ^ (-1 : ℤ) : (ZMod 11)ˣ) : ZMod 11) ≠ 2 := by decide
  -- u ≠ 0 can be cancelled because 11 is prime.
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have clash : ((eight ^ j : (ZMod 11)ˣ) : ZMod 11) = 2 := mul_right_cancel₀ nonzero equation
  rcases sign with rfl | rfl
  · exact plus clash
  · exact minus clash

/-- The witness: two finitely generated groups, isomorphic after a factor `ℤ`, not before. -/
theorem witness : Group.FG (G two) ∧ Group.FG (G eight) ∧
    Nonempty (G two × Z ≃* G eight × Z) ∧ IsEmpty (G two ≃* G eight) :=
  ⟨finitely_generated two, finitely_generated eight, ⟨productIso⟩, not_isomorphic⟩

/-- The claim `grp.products.false-infinite-cyclic-is-cancellable` is false. -/
theorem claim_false : ¬∀ (A B : Type) [Group A] [Group B], Group.FG A → Group.FG B →
    Nonempty (A × Z ≃* B × Z) → Nonempty (A ≃* B) := fun claim =>
  let ⟨fgA, fgB, product, distinct⟩ := witness
  not_nonempty_iff.mpr distinct (claim _ _ fgA fgB product)

end Arche.Lessons.Products.InfiniteCyclicCancellation
