import Mathlib
noncomputable section
namespace Arche.Lessons.Characters.FalseInduced
open Representation
open scoped Classical ComplexConjugate
variable {G W : Type*} [Group G] [Fintype G] (H : Subgroup G)
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : Representation ℂ H W)

def extChar (g : G) : ℂ := if h : g ∈ H then ρ.character ⟨g,h⟩ else 0

variable {T : Set G} (c : Subgroup.IsComplement H T)
include c in
omit [Fintype G] in
lemma coords (h : H) (r : T) : c.equiv (h.val * r.val) = (h,r) :=
  c.equiv.apply_symm_apply (h,r)

def put (c : Subgroup.IsComplement H T) (r : T) : W →ₗ[ℂ] coindV H.subtype ρ where
  toFun w := ⟨fun g => if (c.equiv g).2 = r then ρ (c.equiv g).1 w else 0, by
    intro h g
    change (if (c.equiv (h.val * g)).2 = r then ρ (c.equiv (h.val * g)).1 w else 0) = _
    rw [c.equiv_mul_left]
    split <;> simp_all⟩
  map_add' u v := by ext g; simp; split <;> simp
  map_smul' a u := by ext g; simp

def ev (r : T) : coindV H.subtype ρ →ₗ[ℂ] W :=
  (LinearMap.proj r.val).comp (coindV H.subtype ρ).subtype

include c in
omit [Fintype G] [FiniteDimensional ℂ W] in
lemma blocks [Fintype T] :
    ∑ r : T, (put H ρ c r).comp (ev H ρ r) = LinearMap.id := by
  ext f g
  rw [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  simp only [put, ev, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.proj_apply, Submodule.subtype_apply, LinearMap.id_apply]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  simpa only [Subgroup.subtype_apply, c.equiv_fst_mul_equiv_snd] using
    (f.property (c.equiv g).1 (c.equiv g).2.val).symm

include c in
omit [Fintype G] [FiniteDimensional ℂ W] in
lemma diagonal (r : T) (x : G) :
    LinearMap.trace ℂ W (((ev H ρ r).comp (coind H.subtype ρ x)).comp (put H ρ c r)) =
      extChar H ρ (r.val * x * r.val⁻¹) := by
  unfold extChar
  split
  next h =>
    let a : H := ⟨r.val * x * r.val⁻¹,h⟩
    have hr : c.equiv (r.val * x) = (a,r) := by
      simpa [a] using coords H c a r
    change _ = LinearMap.trace ℂ W (ρ a)
    congr 1
    ext w
    change (if (c.equiv (r.val*x)).2 = r then ρ (c.equiv (r.val*x)).1 w else 0) = _
    simp [hr]
  next h =>
    have hn : (c.equiv (r.val*x)).2 ≠ r := by
      intro he
      apply h
      rw [← show ((c.equiv (r.val*x)).1 : G) = r.val*x*r.val⁻¹ by
        rw [c.equiv_fst_eq_mul_inv, he]]
      exact Subtype.property _
    rw [← map_zero (LinearMap.trace ℂ W)]
    congr 1
    ext w
    change (if (c.equiv (r.val*x)).2 = r then ρ (c.equiv (r.val*x)).1 w else 0) = 0
    simp [hn]

omit [Fintype G] [FiniteDimensional ℂ W] in
lemma same (h : H) (y : G) : extChar H ρ (h.val*y*h.val⁻¹) = extChar H ρ y := by
  by_cases hy : y ∈ H
  · have hm := H.mul_mem (H.mul_mem h.property hy) (H.inv_mem h.property)
    simp only [extChar, dite_eq_left hm, dite_eq_left hy]
    exact ρ.char_conj ⟨y,hy⟩ h
  · have hn : h.val*y*h.val⁻¹ ∉ H := fun p => hy (by
      simpa [mul_assoc] using H.mul_mem (H.inv_mem h.property) (H.mul_mem p h.property))
    simp [extChar, hn, hy]

/-- grp.chars.induced-formula.proof -/
theorem formula (x : G) :
    (coind H.subtype ρ).character x =
      (Fintype.card H : ℂ)⁻¹ * ∑ g : G, extChar H ρ (g*x*g⁻¹) := by
  obtain ⟨T,c,_⟩ := H.exists_isComplement_right 1
  let := Fintype.ofFinite T
  have tr : (coind H.subtype ρ).character x =
      ∑ r : T, extChar H ρ (r.val*x*r.val⁻¹) := by
    unfold character
    conv_lhs => arg 2; rw [← LinearMap.id_comp (coind H.subtype ρ x), ← blocks H ρ c]
    have distribute : (∑ r : T, (put H ρ c r).comp (ev H ρ r)).comp (coind H.subtype ρ x) =
        ∑ r : T, ((put H ρ c r).comp (ev H ρ r)).comp (coind H.subtype ρ x) := by
      apply LinearMap.ext
      intro v
      simp only [LinearMap.comp_apply, LinearMap.sum_apply]
    rw [distribute]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [LinearMap.comp_assoc, LinearMap.trace_comp_comm']
    exact diagonal H ρ c r x
  rw [tr, ← Equiv.sum_comp c.equiv.symm, Fintype.sum_prod_type]
  have term (h : H) (r : T) :
      extChar H ρ (c.equiv.symm (h,r)*x*(c.equiv.symm (h,r))⁻¹) =
      extChar H ρ (r.val*x*r.val⁻¹) := by
    change extChar H ρ (h.val*r.val*x*(h.val*r.val)⁻¹) = _
    simpa [mul_assoc] using same H ρ h (r.val*x*r.val⁻¹)
  simp_rw [term]
  simp [nsmul_eq_mul, Fintype.card_ne_zero]

/-- grp.chars.induced-formula.proof, empty sum. -/
theorem vanishes (x : G) (hx : ∀ g : G, g*x*g⁻¹ ∉ H) :
    (coind H.subtype ρ).character x = 0 := by simp [formula, extChar, hx]

universe v
variable {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (σ : Representation ℂ G V)

abbrev res : Representation ℂ H V := σ.comp H.subtype

def down (T : σ.IntertwiningMap (coind H.subtype ρ)) :
    IntertwiningMap (res H σ) ρ where
  toLinearMap := (LinearMap.proj 1).comp ((coindV H.subtype ρ).subtype.comp T.toLinearMap)
  isIntertwining' h := by
    apply LinearMap.ext
    intro v
    change (T (σ h.val v)).val 1 = ρ h ((T v).val 1)
    rw [T.isIntertwining]
    change (T v).val (1*h.val) = _
    simpa using (T v).property h 1

def up (S : IntertwiningMap (res H σ) ρ) :
    σ.IntertwiningMap (coind H.subtype ρ) where
  toLinearMap := {
    toFun := fun v => ⟨fun g => S (σ g v), by
      intro h g
      change S (σ (h.val*g) v) = _
      rw [map_mul]
      exact IntertwiningMap.isIntertwining (res H σ) ρ S h (σ g v)⟩
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  isIntertwining' x := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext g
    change S (σ g (σ x v)) = S (σ (g*x) v)
    rw [map_mul]; rfl

def adj : σ.IntertwiningMap (coind H.subtype ρ) ≃ₗ[ℂ] IntertwiningMap (res H σ) ρ where
  toFun := down H ρ σ
  invFun := up H ρ σ
  left_inv T := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext g
    change (T (σ g v)).val 1 = (T v).val g
    rw [T.isIntertwining]
    change (T v).val (1*g) = _
    rw [one_mul]
  right_inv S := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    change S (σ 1 v) = S v
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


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
