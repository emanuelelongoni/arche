import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic
/-!
The Galois group of a polynomial as a group of permutations of its numbered roots, as in
fld.inverse-galois.discriminant.
-/
namespace Arche.Lessons.InverseGalois.Shared
noncomputable section
open Polynomial Module
variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]

/-- The family `a` numbers the roots of `f` in `L`: each root occurs exactly once. -/
structure Roots (f : K[X]) (a : ι → L) : Prop where
  inj : Function.Injective a
  range : Set.range a = f.rootSet L

variable {f : K[X]} {a : ι → L}

lemma Roots.mem (h : Roots f a) (i : ι) : a i ∈ f.rootSet L := h.range ▸ ⟨i,rfl⟩

lemma Roots.exists (h : Roots f a) {x : L} (hx : x ∈ f.rootSet L) : ∃ i, a i = x := by
  rwa [← h.range] at hx

lemma moves (σ : L ≃ₐ[K] L) {x : L} (hx : x ∈ f.rootSet L) : σ x ∈ f.rootSet L := by
  rw [mem_rootSet] at hx ⊢
  exact ⟨hx.1,by rw [aeval_algHom_apply,hx.2,map_zero]⟩

/-- The number of the image of a root. -/
def index (h : Roots f a) (σ : L ≃ₐ[K] L) (i : ι) : ι := (h.exists (moves σ (h.mem i))).choose

lemma index_spec (h : Roots f a) (σ : L ≃ₐ[K] L) (i : ι) : a (index h σ i) = σ (a i) :=
  (h.exists (moves σ (h.mem i))).choose_spec

/-- The permutation of the numbers of the roots that belongs to an automorphism. -/
def toPerm (h : Roots f a) : (L ≃ₐ[K] L) →* Equiv.Perm ι where
  toFun σ := ⟨index h σ,index h σ.symm,
    fun i => h.inj (by rw [index_spec h,index_spec h,AlgEquiv.symm_apply_apply]),
    fun i => h.inj (by rw [index_spec h,index_spec h,AlgEquiv.apply_symm_apply])⟩
  map_one' := Equiv.ext fun i => h.inj (index_spec h 1 i)
  map_mul' σ τ := Equiv.ext fun i => h.inj (by
    change a (index h (σ*τ) i) = a (index h σ (index h τ i))
    rw [index_spec h,index_spec h,index_spec h]; rfl)

lemma acts (h : Roots f a) (σ : L ≃ₐ[K] L) (i : ι) : a (toPerm h σ i) = σ (a i) :=
  index_spec h σ i

/-- An automorphism of the splitting field is determined by its permutation. -/
lemma faithful [IsSplittingField K L f] (h : Roots f a) : Function.Injective (toPerm h) := by
  intro σ τ e
  have eq : σ.toAlgHom = τ.toAlgHom := by
    apply AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet L f)
    intro x hx
    obtain ⟨i,rfl⟩ := h.exists hx
    exact (acts h σ i).symm.trans (by rw [e]; exact acts h τ i)
  exact AlgEquiv.ext fun x => DFunLike.congr_fun eq x

/-- The Galois group of `f` as a subgroup of the symmetric group on the numbers of the roots. -/
def group (h : Roots f a) : Subgroup (Equiv.Perm ι) := (toPerm h).range

/-- The Galois group is isomorphic to the group of automorphisms. -/
def groupEquiv [IsSplittingField K L f] (h : Roots f a) : (L ≃ₐ[K] L) ≃* group h :=
  MonoidHom.ofInjective (faithful h)

lemma mem_group {h : Roots f a} {π : Equiv.Perm ι} :
    π ∈ group h ↔ ∃ σ : L ≃ₐ[K] L, ∀ i, σ (a i) = a (π i) := by
  constructor
  · rintro ⟨σ,rfl⟩
    exact ⟨σ,fun i => (acts h σ i).symm⟩
  · rintro ⟨σ,hs⟩
    exact ⟨σ,Equiv.ext fun i => h.inj ((acts h σ i).trans (hs i))⟩

/-- The same numbering, when the polynomial is considered over a larger field. -/
lemma Roots.extend (h : Roots f a) (E : Type*) [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L] (mon : f.Monic) : Roots (f.map (algebraMap K E)) a := by
  refine ⟨h.inj,h.range.trans ?_⟩
  ext x
  rw [mem_rootSet,mem_rootSet,aeval_map_algebraMap]
  exact and_congr_left fun _ => ⟨fun _ => (mon.map _).ne_zero,fun _ => mon.ne_zero⟩

/-- A separable polynomial of degree `n` has `n` roots in its splitting field. -/
lemma numbering (f : K[X]) (sep : f.Separable) [IsSplittingField K L f] {n : ℕ}
    (deg : f.natDegree = n) : ∃ a : Fin n → L, Roots f a := by
  classical
  have card : Fintype.card (f.rootSet L) = n := by
    rw [card_rootSet_eq_natDegree sep (IsSplittingField.splits L f),deg]
  let e := (Fintype.equivFinOfCardEq card).symm
  refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,?_⟩
  ext x
  exact ⟨by rintro ⟨i,rfl⟩; exact (e i).property,fun hx => ⟨e.symm ⟨x,hx⟩,by simp⟩⟩

lemma factorisation [Fintype ι] (h : Roots f a) (mon : f.Monic) (sep : f.Separable)
    [IsSplittingField K L f] : f.map (algebraMap K L) = ∏ i, (X - C (a i)) := by
  classical
  have nd := nodup_roots (sep.map (f := algebraMap K L))
  have eq : (f.map (algebraMap K L)).roots = (Finset.univ.image a).val := by
    apply (Multiset.Nodup.ext nd (Finset.nodup _)).mpr
    intro x
    have := Set.ext_iff.mp h.range x
    simp only [Set.mem_range] at this
    simp only [Finset.mem_val,Finset.mem_image,Finset.mem_univ,true_and,this,rootSet_def,
      aroots_def,Finset.mem_coe,Multiset.mem_toFinset]
  rw [(IsSplittingField.splits L f).eq_prod_roots_of_monic (mon.map _),eq,
    ← Finset.prod_image (s := Finset.univ) (g := a) (f := fun x => X - C x)
      (fun _ _ _ _ e => h.inj e)]
  rfl

end
end Arche.Lessons.InverseGalois.Shared
