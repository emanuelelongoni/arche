import Mathlib
import Arche.Lessons.Characters.Frobenius
noncomputable section
namespace Arche.Lessons.Characters.FalseInduced
open Representation
open scoped Classical ComplexConjugate
open InducedFormula (extChar formula)
open Frobenius (res adj)
variable {G W : Type*} [Group G] [Fintype G] (H : Subgroup G)
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : Representation ℂ H W)

universe v
variable {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (σ : Representation ℂ G V)

open Module
abbrev triv := trivial ℂ H ℂ
abbrev perm := coind H.subtype (triv H)

omit [Fintype G] in
lemma simpleLine : IsIrreducible (triv H) := by
  refine { toNontrivial := ?_, eq_bot_or_eq_top := ?_ }
  · exact ⟨⟨⊥,⊤,fun h => (one_ne_zero : (1 : ℂ) ≠ 0)
      (show (1 : ℂ) ∈ (⊥ : Subrepresentation (triv H)) by rw [h]; trivial)⟩⟩
  intro p
  rcases eq_bot_or_eq_top p.toSubmodule with h|h
  · exact Or.inl (Subrepresentation.toSubmodule_injective h)
  · exact Or.inr (Subrepresentation.toSubmodule_injective h)

lemma degree : finrank ℂ (coindV H.subtype (triv H)) = H.index := by
  have eq := formula H (triv H) 1
  rw [char_one] at eq
  have he : extChar H (triv H) 1 = 1 := by
    rw [extChar, dite_eq_left H.one_mem]
    change (triv H).character 1 = 1
    simp [char_one]
  have hc : Fintype.card G = Fintype.card H * H.index := by
    simpa [Nat.card_eq_fintype_card] using H.card_mul_index.symm
  simp [he, hc, Fintype.card_ne_zero] at eq
  exact eq

def constLine : Subrepresentation (perm H) where
  toSubmodule := {
    carrier := {f | ∀ x y, f.val x = f.val y}
    add_mem' := by
      intro f g hf hg x y
      exact congrArg₂ (· + ·) (hf x y) (hg x y)
    zero_mem' := fun _ _ => rfl
    smul_mem' := fun a _ hf x y => congrArg (a • ·) (hf x y) }
  apply_mem_toSubmodule g _ hf x y := hf (x*g) (y*g)

/-- grp.chars.false-induced.witness -/
theorem witness (hp : H ≠ ⊤) :
    IsIrreducible (triv H) ∧ finrank ℂ (coindV H.subtype (triv H)) = H.index ∧
    2 ≤ H.index ∧ ¬ IsIrreducible (perm H) := by
  refine ⟨simpleLine H, degree H, Subgroup.one_lt_index_of_ne_top hp, ?_⟩
  intro h
  rcases h.eq_bot_or_eq_top (constLine H) with hb|ht
  · let f : coindV H.subtype (triv H) := ⟨fun _ => 1, fun _ _ => rfl⟩
    have hf : f ∈ constLine H := fun _ _ => rfl
    rw [hb] at hf
    have hz : f = 0 := hf
    exact one_ne_zero (show (1 : ℂ) = 0 from congrArg (fun z => z.val 1) hz)
  · obtain ⟨g,hg⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr hp)
    let f : coindV H.subtype (triv H) := ⟨fun x => if x ∈ H then 1 else 0, by
      intro a x
      change (if a.val*x ∈ H then (1 : ℂ) else 0) = (if x ∈ H then 1 else 0)
      rw [H.mul_mem_cancel_left a.property]⟩
    have hf : f ∈ constLine H := by rw [ht]; trivial
    have eq : f.val 1 = f.val g := hf 1 g
    simp [f,hg] at eq

open scoped MonoidAlgebra
variable [IsIrreducible σ]

omit [Fintype G] [FiniteDimensional ℂ V] in
include σ in
lemma nonzeroV : Nontrivial V := by
  have := IsSimpleModule.nontrivial ℂ[G] σ.asModule
  exact this

omit [Fintype G] in
/-- grp.chars.false-induced.witness, the regular case. -/
theorem regular : ∃ T : σ.IntertwiningMap (perm ⊥), Function.Injective T := by
  have := nonzeroV σ
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨l,hl⟩ := Projective.exists_dual_ne_zero ℂ hv
  let S : IntertwiningMap (res ⊥ σ) (triv ⊥) := ⟨l, by
    intro h
    have he : h.val = 1 := h.property
    change l.comp (σ h.val) = LinearMap.id.comp l
    rw [he, map_one]; rfl⟩
  let T := (adj ⊥ (triv ⊥) σ).symm S
  refine ⟨T, (IsIrreducible.injective_or_eq_zero T).resolve_right ?_⟩
  intro ht
  have hs : S = 0 := (map_eq_zero_iff _ (adj ⊥ (triv ⊥) σ).symm.injective).mp ht
  exact hl (show S v = 0 by rw [hs]; rfl)

set_option backward.isDefEq.respectTransparency false in
/-- grp.chars.false-induced.witness, an irreducible inducing representation. -/
theorem occurs :
    ∃ (U : Type v) (_ : AddCommGroup U) (_ : Module ℂ U) (_ : FiniteDimensional ℂ U)
      (τ : Representation ℂ H U), IsIrreducible τ ∧
        ∃ T : σ.IntertwiningMap (coind H.subtype τ), Function.Injective T := by
  have := nonzeroV σ
  let M := (res H σ).asModule
  have : Nontrivial M := this
  have : Module.Finite ℂ M := Module.Finite.equiv (res H σ).asModuleEquiv.symm
  obtain ⟨p,hp,_⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule ℂ[H] M)).resolve_left bot_ne_top
  let inst : Module ℂ (RestrictScalars ℂ ℂ[H] (M ⧸ p)) := RestrictScalars.module ℂ ℂ[H] (M ⧸ p)
  let τ := Representation.ofModule (k := ℂ) (G := H) (M ⧸ p)
  have hi : Representation.IsIrreducible τ := (isSimpleModule_iff_irreducible_ofModule _).mp
    (isSimpleModule_iff_isCoatom.mpr hp)
  let S : IntertwiningMap (res H σ) τ := {
    toLinearMap := {
      toFun := fun v => p.mkQ ((res H σ).asModuleEquiv.symm v)
      map_add' := fun v w => p.mkQ.map_add _ _
      map_smul' := by
        intro a v
        rw [(res H σ).asModuleEquiv_symm_map_smul]
        exact p.mkQ.map_smul _ _ }
    isIntertwining' := by
      intro h
      apply LinearMap.ext
      intro v
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, (res H σ).asModuleEquiv_symm_map_rho]
      exact p.mkQ.map_smul (MonoidAlgebra.of ℂ H h) ((res H σ).asModuleEquiv.symm v) }
  have hn : S ≠ 0 := by
    intro hz
    apply hp.1
    apply eq_top_iff.mpr
    intro x _
    apply (Submodule.Quotient.mk_eq_zero p).mp
    change S ((res H σ).asModuleEquiv x) = 0
    rw [hz]; rfl
  let T := (adj H τ σ).symm S
  refine ⟨_,_,_,?_,τ,hi,T,(IsIrreducible.injective_or_eq_zero T).resolve_right ?_⟩
  · apply Module.Finite.of_surjective S.toLinearMap
    intro y
    obtain ⟨x,hx⟩ := p.mkQ_surjective (show M ⧸ p from y)
    exact ⟨(res H σ).asModuleEquiv x,hx⟩
  · exact (map_ne_zero_iff _ (adj H τ σ).symm.injective).mpr hn
/-- grp.chars.false-induced.witness, evaluation identifies the invariant line with ℂ. -/
def constantEquiv : (constLine H).toSubmodule ≃ₗ[ℂ] ℂ where
  toFun f := f.val.val 1
  invFun z := ⟨⟨fun _ => z, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact f.property 1 g
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype G] in
/-- grp.chars.false-induced.witness, dimension of the constant functions. -/
theorem lineDimension : finrank ℂ (constLine H).toSubmodule = 1 := by
  rw [(constantEquiv H).finrank_eq, finrank_self]
