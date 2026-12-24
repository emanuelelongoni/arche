import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.GroupTheory.CoprodI
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Used in `grp.congruence.not-every-subgroup.proof`: the quotient `PSL_2(ℤ)` is the free product
of a group of order `2` and a group of order `3` (`grp.free.psl2z-is-free-product`). -/

namespace Arche.Lessons.IntegerMatrices.FreeProduct

open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped Pointwise MatrixGroups

/-- `PSL_2(ℤ)`. -/
abbrev P := SL(2, ℤ) ⧸ Subgroup.center SL(2, ℤ)

/-- The homomorphism from `ℤ/n` that sends `1` to `p`, if `p ^ n = 1`. -/
def pw {G : Type*} [Group G] (n : ℕ) [NeZero n] (p : G) (h : p ^ n = 1) :
    Multiplicative (ZMod n) →* G where
  toFun k := p ^ (Multiplicative.toAdd k).val
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ h, pow_add]

/-- The matrix `U` of order `6`, with `U ^ 3 = -1`. -/
def U : SL(2, ℤ) := ⟨!![0, -1; 1, 1], by simp [det_fin_two]⟩

/-- The two orders. -/
def ord (b : Bool) : ℕ := if b then 3 else 2
instance (b : Bool) : NeZero (ord b) := ⟨by cases b <;> simp [ord]⟩

/-- The two generators. -/
def gen (b : Bool) : SL(2, ℤ) := if b then U else S

lemma mem_center {A : SL(2, ℤ)} (h : A.1 = -1) : A ∈ Subgroup.center SL(2, ℤ) := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  refine ⟨-1, by simp, ?_⟩
  rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp

lemma gen_pow (b : Bool) : ((gen b : SL(2, ℤ)) : P) ^ ord b = 1 := by
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  apply mem_center
  cases b <;> decide

/-- The factors. -/
abbrev H (b : Bool) := Multiplicative (ZMod (ord b))

/-- The inclusions of the factors into `PSL_2(ℤ)`. -/
def inc (b : Bool) : H b →* P := pw (ord b) _ (gen_pow b)

/-- The product of the two entries of the first column does not change if the matrix is multiplied
by `-1`. -/
def φ : P → ℤ := Quotient.lift (fun A : SL(2, ℤ) => A 0 0 * A 1 0) (by
  intro A B h
  have h' := QuotientGroup.leftRel_apply.mp h
  obtain ⟨r, hr, e⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp h'
  have hB : B.1 = A.1 * scalar (Fin 2) r := by
    rw [e, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
  have hr2 : r * r = 1 := by simpa [pow_two] using hr
  change A.1 0 0 * A.1 1 0 = B.1 0 0 * B.1 1 0
  rw [hB]
  simp only [scalar_apply, mul_diagonal]
  linear_combination (-(A.1 0 0 * A.1 1 0)) * hr2)

lemma φ_mk (A : SL(2, ℤ)) : φ (A : P) = A 0 0 * A 1 0 := rfl

/-- The two sets of the ping-pong argument: positive and negative numbers. -/
def Y (b : Bool) : Set P := if b then {g | φ g < 0} else {g | 0 < φ g}

/-- `S` carries the negative numbers to the positive ones; `U` and `U²` carry the positive numbers
to the negative ones. -/
lemma pingpong : Pairwise fun i j => ∀ h : H i, h ≠ 1 → inc i h • Y j ⊆ Y i := by
  intro i j hij h hh
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  cases i <;> cases j <;> try exact absurd rfl hij
  · have e : h = Multiplicative.ofAdd (1 : ZMod 2) := 
      (by decide : ∀ h : ZMod 2, h ≠ 0 → h = 1) h hh
    subst e
    change 0 < φ (((S ^ 1 * A : SL(2, ℤ))) : P)
    have hg' : A 0 0 * A 1 0 < 0 := hg
    rw [φ_mk]
    simp [S, Matrix.mul_apply, Fin.sum_univ_two] at hg' ⊢
    linarith
  · have hg' : 0 < A 0 0 * A 1 0 := hg
    have e : h = Multiplicative.ofAdd (1 : ZMod 3) ∨ h = Multiplicative.ofAdd (2 : ZMod 3) := 
      (by decide : ∀ h : ZMod 3, h ≠ 0 → h = 1 ∨ h = 2) h hh
    rcases e with rfl | rfl
    · change φ (((U ^ 1 * A : SL(2, ℤ))) : P) < 0
      have e : (U ^ 1 * A).1 = !![0, -1; 1, 1] * A.1 := by rw [pow_one]; rfl
      rw [φ_mk, e]
      simp [Matrix.mul_apply, Fin.sum_univ_two] at hg' ⊢
      nlinarith [sq_nonneg (A.1 1 0)]
    · change φ (((U ^ 2 * A : SL(2, ℤ))) : P) < 0
      have e : (U ^ 2 * A).1 = !![-1, -1; 1, 0] * A.1 := by
        rw [Matrix.SpecialLinearGroup.coe_mul]; congr 1; decide
      rw [φ_mk, e]
      simp [Matrix.mul_apply, Fin.sum_univ_two] at hg' ⊢
      nlinarith [sq_nonneg (A.1 0 0)]

lemma inc_injective : Function.Injective (Monoid.CoprodI.lift inc) := by
  refine Monoid.CoprodI.lift_injective_of_ping_pong inc (Or.inr ⟨true, ?_⟩) Y ?_ ?_ pingpong
  · change 3 ≤ Cardinal.mk (ZMod 3)
    rw [Cardinal.mk_fintype, ZMod.card]; norm_num
  · intro b
    cases b
    · exact ⟨QuotientGroup.mk (⟨!![1, 0; 1, 1], by simp [det_fin_two]⟩ : SL(2, ℤ)), 
        (by decide : (0 : ℤ) < 1 * 1)⟩
    · exact ⟨QuotientGroup.mk (⟨!![1, 0; -1, 1], by simp [det_fin_two]⟩ : SL(2, ℤ)), 
        by
        change (!![1, 0; -1, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * !![1, 0; -1, 1] 1 0 < 0
        decide⟩
  · intro i j hij
    refine Set.disjoint_left.mpr fun g h1 h2 => ?_
    cases i <;> cases j <;> try exact hij rfl
    · exact lt_asymm (show 0 < φ g from h1) h2
    · exact lt_asymm (show φ g < 0 from h1) h2

lemma inc_surjective : Function.Surjective (Monoid.CoprodI.lift inc) := by
  have key : ∀ b, ((gen b : SL(2, ℤ)) : P) ∈ (Monoid.CoprodI.lift inc).range := fun b =>
    ⟨Monoid.CoprodI.of (i := b) (Multiplicative.ofAdd (1 : ZMod (ord b))), by
      rw [Monoid.CoprodI.lift_of]
      cases b <;> exact pow_one _⟩
  have hT : T = S⁻¹ * U := by
    rw [eq_inv_mul_iff_mul_eq]; decide
  rw [← MonoidHom.range_eq_top, ← top_le_iff]
  rintro x -
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective x
  have : (⊤ : Subgroup SL(2, ℤ)) ≤
      (Monoid.CoprodI.lift inc).range.comap (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) := by
    rw [← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact key false
    · rw [hT]
      exact mul_mem (inv_mem (key false)) (key true)
  exact this (Subgroup.mem_top A)

/-- `PSL_2(ℤ)` is the free product of a group of order `2` and a group of order `3`. -/
noncomputable def freeProduct : Monoid.CoprodI H ≃* P :=
  MulEquiv.ofBijective (Monoid.CoprodI.lift inc) ⟨inc_injective, inc_surjective⟩

/-- Homomorphisms out of the free product can be chosen on the factors. -/
theorem exists_hom {G : Type*} [Group G] (x y : G) (hx : x ^ 2 = 1) (hy : y ^ 3 = 1) :
    ∃ f : SL(2, ℤ) →* G, f S = x ∧ f U = y := by
  let k : ∀ b, H b →* G := fun b => match b with
    | false => pw 2 x hx
    | true => pw 3 y hy
  have hk : ∀ b, freeProduct.symm ((gen b : SL(2, ℤ)) : P)
      = Monoid.CoprodI.of (i := b) (Multiplicative.ofAdd (1 : ZMod (ord b))) := fun b => by
    rw [MulEquiv.symm_apply_eq]
    have h : Monoid.CoprodI.lift inc (Monoid.CoprodI.of (i := b)
        (Multiplicative.ofAdd (1 : ZMod (ord b)))) = ((gen b : SL(2, ℤ)) : P) := by
      rw [Monoid.CoprodI.lift_of]
      cases b <;> exact pow_one _
    exact h.symm
  refine ⟨((Monoid.CoprodI.lift k).comp freeProduct.symm.toMonoidHom).comp
    (QuotientGroup.mk' _), ?_, ?_⟩
  · change Monoid.CoprodI.lift k (freeProduct.symm ((gen false : SL(2, ℤ)) : P)) = x
    rw [hk, Monoid.CoprodI.lift_of]; exact pow_one x
  · change Monoid.CoprodI.lift k (freeProduct.symm ((gen true : SL(2, ℤ)) : P)) = y
    rw [hk, Monoid.CoprodI.lift_of]; exact pow_one y

end Arche.Lessons.IntegerMatrices.FreeProduct
