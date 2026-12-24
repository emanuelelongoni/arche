import Arche.Lessons.Galois.Correspondence
import Arche.Lessons.Galois.Radicals
import Arche.Lessons.InverseGalois.AffineGroup
import Arche.Lessons.InverseGalois.Discriminant
/-! The proof of fld.inverse-galois.prime-degree: two roots and their common stabiliser. -/
namespace Arche.Lessons.InverseGalois.PrimeDegree
noncomputable section
open Polynomial Module Shared IntermediateField
universe u v
variable {K : Type u} [Field K]

/-- Solvable by radicals, as in fld.galois.radicals: a finite tower of fields, each of which arises
from the one before by a root of one of its elements, contains the splitting field. All fields are
taken inside an algebraic closure. -/
def SolvableByRadicals (f : K[X]) : Prop :=
  ∃ M : IntermediateField K (AlgebraicClosure K), Galois.Radicals.Tower M ∧
    adjoin K (f.rootSet (AlgebraicClosure K)) ≤ M

variable {L : Type v} [Field L] [Algebra K L]

/-- The certified theorem on radicals, for any splitting field. -/
lemma radicals_iff [CharZero K] {f : K[X]} (pos : 0 < f.degree) [IsSplittingField K L f] :
    SolvableByRadicals f ↔ Group.IsSolvable (L ≃ₐ[K] L) := by
  let N := adjoin K (f.rootSet (AlgebraicClosure K))
  have : IsSplittingField K N f :=
    adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  let e : N ≃ₐ[K] L := (IsSplittingField.algEquiv N f).trans (IsSplittingField.algEquiv L f).symm
  unfold SolvableByRadicals
  rw [Galois.Radicals.radicals f pos N]
  constructor
  · intro s
    exact Group.isSolvable_of_surjective (f := e.autCongr.toMonoidHom) e.autCongr.surjective
  · intro s
    exact Group.isSolvable_of_surjective (f := e.autCongr.symm.toMonoidHom)
      e.autCongr.symm.surjective

variable {f : K[X]}

/-- The roots, numbered by themselves. -/
lemma roots (f : K[X]) : Roots f (Subtype.val : f.rootSet L → L) :=
  ⟨Subtype.val_injective,Subtype.range_coe⟩

/-- Step 1. The group of an irreducible polynomial is transitive. A constant factor makes the
polynomial monic without a change of the roots. -/
lemma transitive (irr : Irreducible f) (sep : f.Separable) [sp : IsSplittingField K L f] :
    ∀ x y : f.rootSet L, ∃ π ∈ group (roots f : Roots f (Subtype.val : f.rootSet L → L)), π x = y := by
  classical
  intro x y
  let g := f * C f.leadingCoeff⁻¹
  have lc : f.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr irr.ne_zero)
  have mon : g.Monic := monic_mul_leadingCoeff_inv irr.ne_zero
  have unit : IsUnit (C f.leadingCoeff⁻¹ : K[X]) := isUnit_C.mpr lc.isUnit
  have same : g.rootSet L = f.rootSet L := by
    ext z
    rw [mem_rootSet,mem_rootSet,map_mul,aeval_C,mul_eq_zero,
      or_iff_left ((_root_.map_ne_zero (algebraMap K L)).mpr lc)]
    exact and_congr_left fun _ => ⟨fun _ => irr.ne_zero,fun _ => mon.ne_zero⟩
  have : IsSplittingField K L g := by
    refine ⟨?_,by rw [same]; exact IsSplittingField.adjoin_rootSet L f⟩
    rw [Polynomial.map_mul,map_C]
    exact (IsSplittingField.splits L f).mul (Splits.C _)
  have h : Roots g (Subtype.val : f.rootSet L → L) := ⟨Subtype.val_injective,by
    rw [same]; exact Subtype.range_coe⟩
  have : Nonempty (f.rootSet L) := ⟨x⟩
  have irr' : Irreducible g := (irreducible_mul_isUnit unit).mpr irr
  have sep' : g.Separable := sep.mul_unit unit
  obtain ⟨σ,hs⟩ := (Discriminant.irreducible_iff h mon sep').mp irr' x y
  exact ⟨_,⟨σ,rfl⟩,Subtype.ext ((acts (roots f) σ x).trans hs)⟩

/-- Step 2. Two roots generate the splitting field exactly if only the identity fixes both. -/
lemma two_roots [FiniteDimensional K L] [IsGalois K L] (x y : L) :
    adjoin K {x,y} = ⊤ ↔ ∀ σ : L ≃ₐ[K] L, σ x = x → σ y = y → σ = 1 := by
  have cor := Galois.Correspondence.correspondence (K := K) (L := L)
  -- The group of the elements that fix both roots has `[L : K(x,y)]` elements.
  have card : finrank (adjoin K {x,y}) L = Nat.card (adjoin K {x,y}).fixingSubgroup := by
    rw [← (cor.2.2.2.2 _).2.1,cor.2.1 (adjoin K {x,y})]
  have mem (σ : L ≃ₐ[K] L) : σ ∈ (adjoin K {x,y}).fixingSubgroup ↔ σ x = x ∧ σ y = y := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h
      exact ⟨h x (subset_adjoin _ _ (by simp)),h y (subset_adjoin _ _ (by simp))⟩
    · rintro ⟨hx,hy⟩ z hz
      induction hz using adjoin_induction with
      | mem z hz => rcases hz with rfl|rfl <;> assumption
      | algebraMap => exact AlgEquiv.commutes _ _
      | add _ _ _ _ h k => rw [map_add,h,k]
      | mul _ _ _ _ h k => rw [map_mul,h,k]
      | inv _ _ h => rw [map_inv₀,h]
  rw [← finrank_eq_one_iff_eq_top,card,Subgroup.card_eq_one,Subgroup.eq_bot_iff_forall]
  exact ⟨fun h σ hx hy => h σ ((mem σ).mpr ⟨hx,hy⟩),
    fun h σ hs => h σ ((mem σ).mp hs).1 ((mem σ).mp hs).2⟩

/-- fld.inverse-galois.prime-degree.proof -/
theorem primeDegree [CharZero K] (f : K[X]) (irr : Irreducible f) (p : ℕ) (hp : p.Prime)
    (deg : f.natDegree = p) [IsSplittingField K L f] :
    List.TFAE [SolvableByRadicals f,
      ∃ α : ZMod p → L, Roots f α ∧ ∀ σ : L ≃ₐ[K] L, ∃ a b : ZMod p, a ≠ 0 ∧
        ∀ x, σ (α x) = α (a * x + b),
      ∀ α ∈ f.rootSet L, ∀ β ∈ f.rootSet L, α ≠ β → adjoin K {α,β} = ⊤] := by
  classical
  have sep := irr.separable
  have := IsSplittingField.finiteDimensional L f
  have : IsGalois K L := IsGalois.of_separable_splitting_field sep
  let h : Roots f (Subtype.val : f.rootSet L → L) := roots f
  -- Step 1.
  have card : Nat.card (f.rootSet L) = p := by
    rw [Nat.card_eq_fintype_card,card_rootSet_eq_natDegree sep (IsSplittingField.splits L f),deg]
  have solv : SolvableByRadicals f ↔ Group.IsSolvable (group h) := by
    rw [radicals_iff (L := L) (natDegree_pos_iff_degree_pos.mp (deg ▸ hp.pos))]
    constructor
    · intro s
      exact Group.isSolvable_of_surjective (f := (groupEquiv h).toMonoidHom) (groupEquiv h).surjective
    · intro s
      exact Group.isSolvable_of_surjective (f := (groupEquiv h).symm.toMonoidHom)
        (groupEquiv h).symm.surjective
  -- Step 3. The three statements are those on the group of permutations.
  have main := AffineGroup.affineGroup p hp (f.rootSet L) card (group h) (transitive irr sep)
  have second : (∃ e : f.rootSet L ≃ ZMod p, ∀ g ∈ group h, ∃ a b : ZMod p, a ≠ 0 ∧
      ∀ x, e (g x) = a * e x + b) ↔ ∃ α : ZMod p → L, Roots f α ∧ ∀ σ : L ≃ₐ[K] L,
      ∃ a b : ZMod p, a ≠ 0 ∧ ∀ x, σ (α x) = α (a * x + b) := by
    constructor
    · rintro ⟨e,he⟩
      refine ⟨fun x => (e.symm x).val,⟨Subtype.val_injective.comp e.symm.injective,?_⟩,?_⟩
      · exact (e.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe
      · intro σ
        obtain ⟨a,b,a0,ab⟩ := he _ ⟨σ,rfl⟩
        refine ⟨a,b,a0,fun x => ?_⟩
        rw [← acts h]
        apply congrArg Subtype.val
        rw [Equiv.eq_symm_apply,ab,Equiv.apply_symm_apply]
    · rintro ⟨α,r,hα⟩
      let e : ZMod p ≃ f.rootSet L := Equiv.ofBijective (fun x => ⟨α x,r.mem x⟩)
        ⟨fun x y q => r.inj (congrArg Subtype.val q),fun x => by
          obtain ⟨i,hi⟩ := r.exists x.2; exact ⟨i,Subtype.ext hi⟩⟩
      refine ⟨e.symm,?_⟩
      rintro _ ⟨σ,rfl⟩
      obtain ⟨a,b,a0,ab⟩ := hα σ
      refine ⟨a,b,a0,fun x => ?_⟩
      rw [Equiv.symm_apply_eq]
      apply Subtype.ext
      rw [acts h]
      obtain ⟨i,rfl⟩ := e.surjective x
      rw [Equiv.symm_apply_apply]
      exact ab i
  have third : (∀ g ∈ group h, ∀ x y : f.rootSet L, x ≠ y → g x = x → g y = y → g = 1) ↔
      ∀ α ∈ f.rootSet L, ∀ β ∈ f.rootSet L, α ≠ β → adjoin K {α,β} = ⊤ := by
    have fix (σ : L ≃ₐ[K] L) (x : f.rootSet L) : toPerm h σ x = x ↔ σ x = x := by
      rw [← acts h]; exact Subtype.ext_iff
    constructor
    · intro s α hα β hβ ne
      refine (two_roots α β).mpr fun σ ha hb => faithful h ?_
      rw [map_one]
      exact s _ ⟨σ,rfl⟩ ⟨α,hα⟩ ⟨β,hβ⟩ (fun e => ne (congrArg Subtype.val e))
        ((fix σ _).mpr ha) ((fix σ _).mpr hb)
    · rintro s _ ⟨σ,rfl⟩ x y ne hx hy
      rw [(two_roots x.1 y.1).mp (s x x.2 y y.2 (Subtype.val_injective.ne ne)) σ
        ((fix σ x).mp hx) ((fix σ y).mp hy),map_one]
  rw [second,third,← solv] at main
  exact main

end
end Arche.Lessons.InverseGalois.PrimeDegree
