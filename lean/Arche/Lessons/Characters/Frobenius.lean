import Mathlib
noncomputable section
namespace Arche.Lessons.Characters.Frobenius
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

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (σ : Representation ℂ G V)

def pair {K : Type*} [Fintype K] (a b : K → ℂ) :=
  (Fintype.card K : ℂ)⁻¹ * ∑ g, a g * conj (b g)

omit [FiniteDimensional ℂ V] in
/-- grp.chars.frobenius.proof-by-the-formula -/
theorem byFormula :
    pair σ.character (coind H.subtype ρ).character =
    pair (fun h : H => σ.character h.val) ρ.character := by
  have inner (g : G) : ∑ x, σ.character x * conj (extChar H ρ (g*x*g⁻¹)) =
      ∑ y : H, σ.character y.val * conj (ρ.character y) := by
    calc
      _ = ∑ y : G, σ.character y * conj (extChar H ρ y) := by
        conv_rhs => rw [← Equiv.sum_comp (MulAut.conj g).toEquiv]
        simp [MulAut.conj_apply, σ.char_conj]
      _ = _ := by
        rw [← Fintype.sum_subtype_add_sum_subtype (fun y => y ∈ H)]
        simp [extChar]
        apply Finset.sum_eq_zero
        intro i _
        simp [i.property]
  unfold pair
  simp_rw [formula, map_mul, map_inv₀, map_natCast, map_sum, mul_left_comm (σ.character _)
    ((Fintype.card H : ℂ)⁻¹), Finset.mul_sum _ _ (σ.character _)]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [inner]
  simp [nsmul_eq_mul]
  field_simp

open scoped ComplexOrder
open Matrix in
lemma conjugate (x : G) : conj (σ.character x) = σ.character x⁻¹ := by
  let b := Module.finBasis ℂ V
  let A := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp σ
  let P := ∑ g : G, (A g)ᴴ * A g
  have unit : IsUnit P := by
    apply PosDef.isUnit
    apply posDef_sum Finset.univ_nonempty
    intro g _
    exact PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.mpr (Group.isUnit g |>.map A))
  have inv : (A x)ᴴ * P * A x = P := by
    unfold P
    rw [Finset.mul_sum, Finset.sum_mul]
    simpa [mul_assoc] using Equiv.sum_comp (Equiv.mulRight x) (fun g => (A g)ᴴ * A g)
  have commute : (A x)ᴴ * P = P * A x⁻¹ := by
    conv_rhs => rw [← inv]
    simp only [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  unfold character
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b]
  change conj (A x).trace = (A x⁻¹).trace
  change star (A x).trace = _
  rw [← trace_conjTranspose]
  obtain ⟨u,hu⟩ := unit
  rw [← hu] at commute
  calc
    _ = ((A x)ᴴ * u.val * (u⁻¹).val).trace := by simp [mul_assoc]
    _ = _ := by rw [commute, trace_mul_comm]; simp [← mul_assoc]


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

open scoped MonoidAlgebra
open Module
set_option backward.isDefEq.respectTransparency false in
lemma splitSimple :
    ∃ (n : ℕ) (S : Fin n → Subrepresentation σ)
      (p : ∀ i, σ.IntertwiningMap (S i).toRepresentation)
      (j : ∀ i, (S i).toRepresentation.IntertwiningMap σ),
      (∀ i, IsIrreducible (S i).toRepresentation) ∧
      (∀ i x, p i (j i x) = x) ∧ ∀ x, ∑ i, j i (p i x) = x := by
  have : Module.Finite ℂ[G] σ.asModule :=
    Module.Finite.of_restrictScalars_finite ℂ _ _
  obtain ⟨n,U,E,hU⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp ℂ[G] σ.asModule
  let e := E.trans DFinsupp.linearEquivFunOnFintype
  let S := fun i => Subrepresentation.ofSubmodule' (U i)
  let d : ∀ i, (S i).toRepresentation.asModule ≃ₗ[ℂ[G]] U i := fun i => {
    toFun := fun x => x
    invFun := fun x => x
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := by
      intro c x
      simp only [RingHom.id_apply]
      induction c using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => rw [add_smul,add_smul,← ha,← hb]
      | single g a =>
        apply Subtype.ext
        rw [Representation.single_smul]
        exact (Representation.single_smul σ a g (show U i from x).val).symm }
  let p := fun i => (IntertwiningMap.equivLinearMapAsModule σ (S i).toRepresentation).symm
    ((d i).symm.toLinearMap.comp ((LinearMap.proj i).comp e.toLinearMap))
  let j := fun i => (IntertwiningMap.equivLinearMapAsModule (S i).toRepresentation σ).symm
    ((e.symm.toLinearMap.comp (LinearMap.single ℂ[G] (fun i => ↥(U i)) i)).comp (d i).toLinearMap)
  refine ⟨n,S,p,j,?_,?_,?_⟩
  · intro i
    rw [irreducible_iff_isSimpleModule_asModule]
    exact (d i).isSimpleModule_iff.mpr (hU i)
  · intro i x
    change e (e.symm (Pi.single i (show U i from x))) i = _
    simp
  · intro x
    change ∑ i, e.symm (Pi.single i (e (show σ.asModule from x) i)) = (show σ.asModule from x)
    rw [← map_sum]
    apply e.injective
    rw [e.apply_symm_apply]
    ext i
    simp [Finset.sum_apply]


lemma splitTrace {I : Type*} [Fintype I] {U : I → Type*} [∀ i, AddCommGroup (U i)]
    [∀ i, Module ℂ (U i)] [∀ i, FiniteDimensional ℂ (U i)]
    (p : ∀ i, V →ₗ[ℂ] U i) (j : ∀ i, U i →ₗ[ℂ] V)
    (hj : ∀ x, ∑ i, j i (p i x) = x) (f : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ V f = ∑ i, LinearMap.trace ℂ (U i) ((p i).comp (f.comp (j i))) := by
  have he : f = ∑ i, (f.comp (j i)).comp (p i) := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, ← map_sum, hj]
  conv_lhs => rw [he, map_sum]
  exact Finset.sum_congr rfl fun i _ => LinearMap.trace_comp_comm' _ _

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (τ : Representation ℂ G U)
omit [Fintype G] in
lemma splitChars {n : ℕ} (S : Fin n → Subrepresentation σ)
    (p : ∀ i, σ.IntertwiningMap (S i).toRepresentation)
    (j : ∀ i, (S i).toRepresentation.IntertwiningMap σ)
    (hp : ∀ i x, p i (j i x) = x) (hj : ∀ x, ∑ i, j i (p i x) = x) (x : G) :
    σ.character x = ∑ i, (S i).toRepresentation.character x := by
  rw [character, splitTrace (fun i => (p i).toLinearMap) (fun i => (j i).toLinearMap) hj]
  apply Finset.sum_congr rfl
  intro i _
  unfold character
  congr 1
  apply LinearMap.ext
  intro y
  change p i (σ x (j i y)) = _
  rw [(p i).isIntertwining, hp]

def sandwich {L R : Type*} [AddCommGroup L] [Module ℂ L] [AddCommGroup R] [Module ℂ R]
    {A : Representation ℂ G L} {B : Representation ℂ G R}
    {X : Representation ℂ G V} {Y : Representation ℂ G U}
    (l : A.IntertwiningMap X) (r : Y.IntertwiningMap B) :
    X.IntertwiningMap Y →ₗ[ℂ] A.IntertwiningMap B where
  toFun f := r.comp (f.comp l)
  map_add' f g := by ext; simp
  map_smul' t f := by ext; simp


lemma oneBlock [IsIrreducible σ] [IsIrreducible τ] :
    pair σ.character τ.character = (finrank ℂ (σ.IntertwiningMap τ) : ℂ) := by
  unfold pair
  simp_rw [conjugate]
  rw [← Nat.card_eq_fintype_card, ← Equiv.sum_comp (Equiv.inv G)]
  simp only [Equiv.inv_apply, inv_inv, mul_comm (σ.character _)]
  rw [char_orthonormal]
  cases isEmpty_or_nonempty (σ.Equiv τ)
  · simp [finrank_eq_zero_of_subsingleton]; assumption
  · obtain ⟨e⟩ := ‹Nonempty (σ.Equiv τ)›
    let L : σ.IntertwiningMap τ ≃ₗ[ℂ] σ.IntertwiningMap σ := {
      toFun f := e.symm.toIntertwiningMap.comp f
      invFun f := e.toIntertwiningMap.comp f
      left_inv := by intro f; ext x; exact e.toLinearEquiv.apply_symm_apply (f x)
      right_inv := by intro f; ext x; exact e.toLinearEquiv.symm_apply_apply (f x)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
    rw [L.finrank_eq]
    simp [show Nonempty (σ.Equiv τ) from ⟨e⟩]

lemma schurCount :
    pair σ.character τ.character = (finrank ℂ (σ.IntertwiningMap τ) : ℂ) := by
  obtain ⟨n,S,p,j,hS,hp,hj⟩ := splitSimple σ
  obtain ⟨m,T,q,k,hT,hq,hk⟩ := splitSimple τ
  let P := fun a : Fin n × Fin m => sandwich (j a.1) (q a.2)
  let J := fun a : Fin n × Fin m => sandwich (p a.1) (k a.2)
  have total (f : σ.IntertwiningMap τ) : ∑ a, J a (P a f) = f := by
    ext x
    rw [Fintype.sum_prod_type]
    simp only [IntertwiningMap.toLinearMap_apply, IntertwiningMap.sum_apply, J, P, sandwich, LinearMap.coe_mk, AddHom.coe_mk,
      IntertwiningMap.comp_apply]
    calc
      _ = ∑ i, f (j i (p i x)) := Finset.sum_congr rfl fun i _ => hk _
      _ = _ := by rw [← map_sum, hj]
  have count := splitTrace P J total LinearMap.id
  rw [LinearMap.trace_id] at count
  rw [count, Fintype.sum_prod_type]
  have expand : pair σ.character τ.character = ∑ i, ∑ l,
      pair (S i).toRepresentation.character (T l).toRepresentation.character := by
    unfold pair
    simp_rw [splitChars σ S p j hp hj, splitChars τ T q k hq hk, map_sum,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  rw [expand]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  have block : (P (i,l)).comp (LinearMap.id.comp (J (i,l))) = LinearMap.id := by
    ext f x
    simp [P,J,sandwich,hq,hp]
  rw [block, LinearMap.trace_id]
  exact oneBlock _ _

/-- grp.chars.frobenius.proof-by-adjunction -/
theorem byAdj :
    pair σ.character (coind H.subtype ρ).character =
    pair (res H σ).character ρ.character := by
  rw [schurCount, schurCount, (adj H ρ σ).finrank_eq]
lemma symmetry {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (τ : Representation ℂ G U) :
    pair σ.character τ.character = pair τ.character σ.character := by
  calc
    _ = conj (pair σ.character τ.character) := by rw [schurCount]; simp
    _ = _ := by simp [pair, mul_comm]

/-- Multiplicity form shared by both proofs of grp.chars.frobenius. -/
theorem multiplicity (h : pair σ.character (coind H.subtype ρ).character =
    pair (res H σ).character ρ.character) :
    Module.finrank ℂ (σ.IntertwiningMap (coind H.subtype ρ)) =
    Module.finrank ℂ (ρ.IntertwiningMap (res H σ)) := by
  rw [symmetry (res H σ), schurCount, schurCount] at h
  exact_mod_cast h
