import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.Tactic

/-!
# Induced class functions and integer combinations of characters

Common tools for the certificates of the cluster `grp-induction`. The induced representation is
Mathlib's `Representation.coind`: the functions `f : G → W` with `f (h * g) = h • f g`, on which
`G` acts by translation from the right. This is the definition of the atoms.
-/
noncomputable section
namespace Arche.Lessons.Induction.Support
open Representation Module
open scoped Classical MonoidAlgebra
attribute [local instance 2000] Fintype.ofFinite

/-- A sum over a group is a sum over the cosets of a subgroup. -/
lemma sum_quot {G M : Type*} [Group G] [Finite G] [AddCommGroup M] [Module ℂ M] (Z : Subgroup G)
    (q : G ⧸ Z → M) : ∑ g : G, q (QuotientGroup.mk g) = (Nat.card Z : ℂ) • ∑ x : G ⧸ Z, q x := by
  rw [← Finset.sum_fiberwise Finset.univ (fun g : G => (QuotientGroup.mk g : G ⧸ Z)),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => q x)
    (fun g hg => by rw [(Finset.mem_filter.mp hg).2]), Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℂ]
  congr 2
  let e : Z ≃ {g // g ∈ Finset.univ.filter fun g : G => (QuotientGroup.mk g : G ⧸ Z) = x} :=
    { toFun := fun z => ⟨x.out * z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [QuotientGroup.mk_mul_of_mem _ z.2]; exact Quotient.out_eq' x⟩⟩
      invFun := fun g => ⟨x.out⁻¹ * g.1, by
        rw [← QuotientGroup.eq]
        exact (Quotient.out_eq' x).trans (Finset.mem_filter.mp g.2).2.symm⟩
      left_inv := fun z => Subtype.ext (inv_mul_cancel_left _ _)
      right_inv := fun g => Subtype.ext (mul_inv_cancel_left _ _) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

section Trace
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

lemma splitTrace {I : Type*} [Fintype I] {U : I → Type*} [∀ i, AddCommGroup (U i)]
    [∀ i, Module k (U i)] [∀ i, FiniteDimensional k (U i)]
    (p : ∀ i, V →ₗ[k] U i) (j : ∀ i, U i →ₗ[k] V)
    (hj : ∀ x, ∑ i, j i (p i x) = x) (f : V →ₗ[k] V) :
    LinearMap.trace k V f = ∑ i, LinearMap.trace k (U i) ((p i).comp (f.comp (j i))) := by
  have he : f = ∑ i, (f.comp (j i)).comp (p i) := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, ← map_sum, hj]
  conv_lhs => rw [he, map_sum]
  exact Finset.sum_congr rfl fun i _ => LinearMap.trace_comp_comm' _ _
end Trace

section Ind
variable {k G H : Type*} [Field k] [CharZero k] [Group G] [Finite G] [Group H] [Finite H]

/-- The induced class function, by the formula of `grp.chars.induced-formula`. For a subgroup
`i` is the inclusion, and the inner sum has at most one term. -/
def ind (i : H →* G) (φ : H → k) (x : G) : k :=
  (Nat.card H : k)⁻¹ * ∑ g : G, ∑ h : H, if i h = g * x * g⁻¹ then φ h else 0

omit [Finite G] [CharZero k] in
lemma ind_term (H : Subgroup G) [Fintype H] (φ : H → k) (y : G) :
    (∑ h : H, if H.subtype h = y then φ h else 0) = if m : y ∈ H then φ ⟨y, m⟩ else 0 := by
  split_ifs with m
  · rw [Finset.sum_eq_single ⟨y, m⟩]
    · simp
    · intro b _ hb
      exact ite_eq_right (fun e => hb (Subtype.ext e))
    · simp
  · exact Finset.sum_eq_zero fun h _ => ite_eq_right (fun e => m (by rw [← e]; exact h.2))

omit [CharZero k] in
/-- The formula for a subgroup, as in the prose. -/
lemma ind_subgroup (H : Subgroup G) (φ : H → k) (x : G) :
    ind H.subtype φ x = (Nat.card H : k)⁻¹ *
      ∑ g : G, if m : g * x * g⁻¹ ∈ H then φ ⟨g * x * g⁻¹, m⟩ else 0 := by
  unfold ind
  simp_rw [ind_term]

def indHom (i : H →* G) : (H → k) →+ (G → k) where
  toFun := ind i
  map_zero' := by ext; simp [ind]
  map_add' a b := by
    ext x
    simp only [ind, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
    split <;> simp

/-- The character of the induced representation. -/
theorem coind_character {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (i : H →* G) (ρ : Representation k H W) :
    (coind i ρ).character = ind i ρ.character := by
  ext x
  have hc : (Nat.card H : k) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  let r : (G → W) →ₗ[k] coindV i ρ :=
    { toFun := fun f => ⟨fun g => (Nat.card H : k)⁻¹ • ∑ h : H, ρ h (f (i h⁻¹ * g * x)), by
        intro a g
        change (Nat.card H : k)⁻¹ • ∑ h : H, ρ h (f (i h⁻¹ * (i a * g) * x)) =
          ρ a ((Nat.card H : k)⁻¹ • ∑ h : H, ρ h (f (i h⁻¹ * g * x)))
        rw [map_smul, map_sum]
        congr 1
        rw [← Equiv.sum_comp (Equiv.mulLeft a)]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [← mul_apply_eq_comp, ← map_mul]
        simp [mul_assoc]⟩
      map_add' := by
        intro a b; ext g; simp [Finset.sum_add_distrib]
      map_smul' := by
        intro a b; ext g
        simp only [Pi.smul_apply, map_smul, ← Finset.smul_sum, RingHom.id_apply]
        exact smul_comm _ _ _ }
  have h1 : r.comp (coindV i ρ).subtype = coind i ρ x := by
    refine LinearMap.ext fun f => Subtype.ext (funext fun g => ?_)
    change (Nat.card H : k)⁻¹ • ∑ h : H, ρ h (f.1 (i h⁻¹ * g * x)) = f.1 (g * x)
    have : ∀ h : H, ρ h (f.1 (i h⁻¹ * g * x)) = f.1 (g * x) := by
      intro h
      rw [mul_assoc, f.2 h⁻¹ (g * x), ← mul_apply_eq_comp, ← map_mul]
      simp
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul k,
      inv_smul_smul₀ hc]
  unfold character
  rw [← h1, LinearMap.trace_comp_comm',
    splitTrace (fun g => LinearMap.proj (φ := fun _ : G => W) g)
      (fun g => LinearMap.single k (fun _ : G => W) g)
      (fun f => by ext a; simp [Finset.sum_apply])]
  unfold ind
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h2 : (LinearMap.proj (φ := fun _ : G => W) g).comp
      (((coindV i ρ).subtype.comp r).comp (LinearMap.single k (fun _ : G => W) g)) =
      (Nat.card H : k)⁻¹ • ∑ h : H, if i h = g * x * g⁻¹ then ρ h else 0 := by
    ext w
    change (Nat.card H : k)⁻¹ • ∑ h : H,
      ρ h ((Pi.single g w : G → W) (i h⁻¹ * g * x)) = _
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    have e : i h⁻¹ * g * x = g ↔ i h = g * x * g⁻¹ := by
      rw [map_inv, mul_assoc, inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq, eq_comm]
    by_cases q : i h = g * x * g⁻¹
    · rw [e.mpr q]; simp [q]
    · rw [Pi.single_eq_of_ne (fun z => q (e.mp z))]; simp [q]
  rw [h2, map_smul, map_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  split <;> simp

omit [CharZero k] in
lemma ind_conj (i : H →* G) (φ : H → k) (x a : G) : ind i φ (a * x * a⁻¹) = ind i φ x := by
  unfold ind
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulRight a⁻¹)]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [mul_assoc]

/-- Pairing of functions on a group. For characters it is the usual inner product. -/
def pr (a b : G → k) : k := (Nat.card G : k)⁻¹ * ∑ g : G, a g * b g⁻¹

omit [CharZero k] in
lemma pr_symm (a b : G → k) : pr a b = pr b a := by
  unfold pr
  rw [← Equiv.sum_comp (Equiv.inv G)]
  simp [mul_comm]

omit [CharZero k] in
lemma pr_add (a b c : G → k) : pr (a + b) c = pr a c + pr b c := by
  simp [pr, add_mul, Finset.sum_add_distrib, mul_add]

omit [CharZero k] in
lemma pr_smul (n : k) (a c : G → k) : pr (n • a) c = n * pr a c := by
  unfold pr
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum, mul_left_comm]

/-- Frobenius reciprocity for class functions. -/
lemma reciprocity (i : H →* G) (φ : H → k) (f : G → k) (hf : ∀ g x, f (g * x * g⁻¹) = f x) :
    pr (ind i φ) f = pr φ (fun h => f (i h)) := by
  have hc : (Nat.card G : k) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have inner (g : G) : ∑ x : G, ∑ h : H, (if i h = g * x * g⁻¹ then φ h else 0) * f x⁻¹ =
      ∑ h : H, φ h * f (i h⁻¹) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_eq_single (g⁻¹ * i h * g)]
    · have : f (g⁻¹ * i h * g)⁻¹ = f (i h⁻¹) := by
        rw [← hf g⁻¹ (i h⁻¹)]; congr 1; simp [mul_assoc]
      rw [this, ite_eq_left (by group)]
    · intro b _ hb
      rw [ite_eq_right, zero_mul]
      intro e; apply hb; rw [e]; group
    · simp
  unfold pr ind
  simp_rw [mul_assoc (Nat.card H : k)⁻¹, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [inner]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  field_simp

end Ind

section Hom
variable {k G V W : Type*} [Field k] [CharZero k] [Group G] [Finite G] [AddCommGroup V]
  [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  (ρ : Representation k G V) (σ : Representation k G W)

lemma pr_char : pr σ.character ρ.character = (finrank k (ρ.IntertwiningMap σ) : k) := by
  have : Invertible (Nat.card G : k) := invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  exact card_inv_mul_sum_char_mul_char_eq_finrank ρ σ

omit [CharZero k] [Finite G] [FiniteDimensional k V] [FiniteDimensional k W] in
lemma irr_congr (e : ρ.Equiv σ) [IsIrreducible ρ] : IsIrreducible σ := by
  let C : Subrepresentation σ → Subrepresentation ρ := fun U =>
    ⟨U.toSubmodule.comap e.toLinearMap, fun g v hv => by
      change e (ρ g v) ∈ U.toSubmodule
      rw [show e (ρ g v) = σ g (e v) from
        IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap g v]
      exact U.apply_mem_toSubmodule g hv⟩
  have hC (U : Subrepresentation σ) (w : W) : w ∈ U.toSubmodule ↔ e.symm w ∈ (C U).toSubmodule := by
    change _ ↔ e (e.symm w) ∈ U.toSubmodule
    rw [e.apply_symm_apply]
  have : Nontrivial V := IsSimpleModule.nontrivial k[G] ρ.asModule
  have : Nontrivial W := e.toLinearEquiv.symm.toEquiv.nontrivial
  have nt : Nontrivial (Subrepresentation σ) :=
    ⟨⊥, ⊤, fun h => (bot_ne_top : (⊥ : Submodule k W) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule h)⟩
  refine { eq_bot_or_eq_top := fun U => ?_ }
  rcases eq_bot_or_eq_top (C U) with h | h
  · left
    apply Subrepresentation.toSubmodule_injective
    refine (Submodule.eq_bot_iff _).mpr fun w hw => ?_
    rw [hC, h] at hw
    have : e.symm w = 0 := hw
    simpa using congrArg e this
  · right
    apply Subrepresentation.toSubmodule_injective
    refine Submodule.eq_top_iff'.mpr fun w => ?_
    rw [hC, h]
    trivial

/-- A representation with the character of an irreducible one is isomorphic to it. -/
lemma iso_of_char [IsIrreducible ρ] (h : σ.character = ρ.character) : Nonempty (ρ.Equiv σ) := by
  have e : (finrank k (ρ.IntertwiningMap σ) : k) = finrank k (ρ.IntertwiningMap ρ) := by
    rw [← pr_char, ← pr_char, h]
  have e' : finrank k (ρ.IntertwiningMap σ) = finrank k (ρ.IntertwiningMap ρ) := by exact_mod_cast e
  have : Nontrivial V := IsSimpleModule.nontrivial k[G] ρ.asModule
  have nt : Nontrivial (ρ.IntertwiningMap ρ) := ⟨1, 0, fun h => by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (congrArg (fun f : ρ.IntertwiningMap ρ => f v) h)⟩
  have pos : 0 < finrank k (ρ.IntertwiningMap σ) := by rw [e']; exact finrank_pos
  obtain ⟨f, hf⟩ := finrank_pos_iff_exists_ne_zero.mp pos
  have inj : Function.Injective f := (IsIrreducible.injective_or_eq_zero f).resolve_right hf
  have d : finrank k V = finrank k W := by
    have := congrFun h 1
    rw [char_one, char_one] at this
    exact_mod_cast this.symm
  exact ⟨IntertwiningMap.ofBijective f
    ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) d).mp inj⟩⟩

omit [FiniteDimensional k V] in
lemma pr_irr [FiniteDimensional k V] [IsIrreducible ρ] : ∃ n : ℕ, 1 ≤ n ∧
    pr ρ.character ρ.character = (n : k) := by
  refine ⟨_, ?_, pr_char ρ ρ⟩
  have : Nontrivial V := IsSimpleModule.nontrivial k[G] ρ.asModule
  have nt : Nontrivial (ρ.IntertwiningMap ρ) := ⟨1, 0, fun h => by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (congrArg (fun f : ρ.IntertwiningMap ρ => f v) h)⟩
  exact finrank_pos

/-- Schur's lemma in terms of characters. -/
lemma pr_ne [IsIrreducible ρ] [IsIrreducible σ] (h : σ.character ≠ ρ.character) :
    pr σ.character ρ.character = 0 := by
  have : IsEmpty (ρ.Equiv σ) := ⟨fun e => h (char_iso e).symm⟩
  rw [pr_char, finrank_eq_zero_of_subsingleton, Nat.cast_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Complete reducibility, with projections and inclusions. -/
lemma splitSimple :
    ∃ (n : ℕ) (S : Fin n → Subrepresentation ρ)
      (p : ∀ i, ρ.IntertwiningMap (S i).toRepresentation)
      (j : ∀ i, (S i).toRepresentation.IntertwiningMap ρ),
      (∀ i, IsIrreducible (S i).toRepresentation) ∧
      (∀ i x, p i (j i x) = x) ∧ ∀ x, ∑ i, j i (p i x) = x := by
  have : NeZero (Nat.card G : k) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  have : Module.Finite k[G] ρ.asModule :=
    Module.Finite.of_restrictScalars_finite k _ _
  obtain ⟨n,U,E,hU⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp k[G] ρ.asModule
  let e := E.trans DFinsupp.linearEquivFunOnFintype
  let S := fun i => Subrepresentation.ofSubmodule' (U i)
  let d : ∀ i, (S i).toRepresentation.asModule ≃ₗ[k[G]] U i := fun i => {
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
        exact (Representation.single_smul ρ a g (show U i from x).val).symm }
  let p := fun i => (IntertwiningMap.equivLinearMapAsModule ρ (S i).toRepresentation).symm
    ((d i).symm.toLinearMap.comp ((LinearMap.proj i).comp e.toLinearMap))
  let j := fun i => (IntertwiningMap.equivLinearMapAsModule (S i).toRepresentation ρ).symm
    ((e.symm.toLinearMap.comp (LinearMap.single k[G] (fun i => ↥(U i)) i)).comp (d i).toLinearMap)
  refine ⟨n,S,p,j,?_,?_,?_⟩
  · intro i
    rw [irreducible_iff_isSimpleModule_asModule]
    exact (d i).isSimpleModule_iff.mpr (hU i)
  · intro i x
    change e (e.symm (Pi.single i (show U i from x))) i = _
    simp
  · intro x
    change ∑ i, e.symm (Pi.single i (e (show ρ.asModule from x) i)) = (show ρ.asModule from x)
    rw [← map_sum]
    apply e.injective
    rw [e.apply_symm_apply]
    ext i
    simp [Finset.sum_apply]

lemma splitChars : ∃ (n : ℕ) (S : Fin n → Subrepresentation ρ),
    (∀ i, IsIrreducible (S i).toRepresentation) ∧
    ρ.character = ∑ i, (S i).toRepresentation.character := by
  obtain ⟨n, S, p, j, hS, hp, hj⟩ := splitSimple ρ
  refine ⟨n, S, hS, funext fun x => ?_⟩
  rw [Finset.sum_apply, character,
    splitTrace (fun i => (p i).toLinearMap) (fun i => (j i).toLinearMap) hj]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold character
  congr 1
  apply LinearMap.ext
  intro y
  change p i (ρ x (j i y)) = _
  rw [(p i).isIntertwining, hp]

end Hom

section Sets
variable (k G : Type*) [Field k] [CharZero k] [Group G] [Finite G]

/-- The characters of the finite-dimensional representations of `G` over `k`. -/
def Chars : Set (G → k) :=
  {f | ∃ (n : ℕ) (ρ : Representation k G (Fin n → k)), ρ.character = f}

/-- The irreducible characters. -/
def Irr : Set (G → k) :=
  {f | ∃ (n : ℕ) (ρ : Representation k G (Fin n → k)), IsIrreducible ρ ∧ ρ.character = f}

/-- Sums of characters with integer coefficients. -/
def Virt : AddSubgroup (G → k) := AddSubgroup.closure (Chars k G)

variable {k G}
omit [CharZero k] [Finite G] in
lemma model {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) :
    ∃ σ : Representation k G (Fin (finrank k V) → k), Nonempty (ρ.Equiv σ) := by
  let e := (finBasis k V).equivFun
  exact ⟨e.conjRingEquiv.toMonoidHom.comp ρ, ⟨.mk e fun g => by ext v; simp⟩⟩

omit [CharZero k] [Finite G] in
lemma char_mem {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) : ρ.character ∈ Chars k G := by
  obtain ⟨σ, ⟨e⟩⟩ := model ρ
  exact ⟨_, σ, (char_iso e).symm⟩

omit [CharZero k] [Finite G] in
lemma irr_mem {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) [IsIrreducible ρ] : ρ.character ∈ Irr k G := by
  obtain ⟨σ, ⟨e⟩⟩ := model ρ
  exact ⟨_, σ, irr_congr ρ σ e, (char_iso e).symm⟩

omit [CharZero k] [Finite G] in
lemma irr_sub : Irr k G ⊆ Chars k G := fun _ ⟨n, ρ, _, h⟩ => ⟨n, ρ, h⟩

lemma chars_sub : Chars k G ⊆ AddSubgroup.closure (Irr k G) := by
  rintro _ ⟨n, ρ, rfl⟩
  obtain ⟨n, S, hS, h⟩ := splitChars ρ
  rw [h]
  exact sum_mem fun i _ => AddSubgroup.subset_closure (have := hS i; irr_mem _)

lemma virt_eq : Virt k G = AddSubgroup.closure (Irr k G) :=
  le_antisymm ((AddSubgroup.closure_le _).mpr chars_sub) (AddSubgroup.closure_mono irr_sub)

omit [CharZero k] [Finite G] in
lemma chars_mul {a b : G → k} (ha : a ∈ Chars k G) (hb : b ∈ Chars k G) : a * b ∈ Chars k G := by
  obtain ⟨n, ρ, rfl⟩ := ha
  obtain ⟨m, σ, rfl⟩ := hb
  rw [← char_tensor]
  exact char_mem _

omit [CharZero k] [Finite G] in
lemma chars_one : (1 : G → k) ∈ Chars k G := by
  convert! char_mem (Representation.trivial k G k) using 1
  ext g
  simp [character, Representation.trivial]

omit [CharZero k] [Finite G] in
lemma chars_comp {H : Type*} [Group H] (i : H →* G) {a : G → k} (ha : a ∈ Chars k G) :
    (fun h => a (i h)) ∈ Chars k H := by
  obtain ⟨n, ρ, rfl⟩ := ha
  exact ⟨n, ρ.comp i, rfl⟩

lemma chars_ind {H : Type*} [Group H] [Finite H] (i : H →* G) {a : H → k} (ha : a ∈ Chars k H) :
    ind i a ∈ Chars k G := by
  obtain ⟨n, ρ, rfl⟩ := ha
  rw [← coind_character]
  exact char_mem _

omit [CharZero k] [Finite G] in
lemma virt_mul {a b : G → k} (ha : a ∈ Virt k G) (hb : b ∈ Virt k G) : a * b ∈ Virt k G := by
  unfold Virt at *
  induction ha, hb using AddSubgroup.closure_induction₂ with
  | mem x y hx hy => exact AddSubgroup.subset_closure (chars_mul hx hy)
  | zero_left x hx => simp
  | zero_right x hx => simp
  | add_left x y z _ _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | add_right x y z _ _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
  | neg_left x y _ _ h => rw [neg_mul]; exact neg_mem h
  | neg_right x y _ _ h => rw [mul_neg]; exact neg_mem h

omit [CharZero k] [Finite G] in
lemma virt_conj {f : G → k} (hf : f ∈ Virt k G) (g x : G) : f (g * x * g⁻¹) = f x := by
  unfold Virt at hf
  induction hf using AddSubgroup.closure_induction with
  | mem a ha => obtain ⟨n, ρ, rfl⟩ := ha; exact ρ.char_conj x g
  | zero => rfl
  | add a b _ _ h1 h2 => simp [h1, h2]
  | neg a _ h => simp [h]

/-- An integer combination of characters of norm one is an irreducible character up to sign. -/
lemma norm_one {f : G → k} (hf : f ∈ Virt k G) (h : pr f f = 1) :
    ∃ s ∈ Irr k G, f = s ∨ f = -s := by
  rw [virt_eq, ← Submodule.span_int_eq_addSubgroupClosure] at hf
  obtain ⟨c, hc, rfl⟩ := (Submodule.mem_span_set (R := ℤ)).mp hf
  have ex (s : G → k) (hs : s ∈ Irr k G) : ∃ n : ℕ, 1 ≤ n ∧ pr s s = (n : k) := by
    obtain ⟨n, ρ, _, rfl⟩ := hs
    exact pr_irr ρ
  have ne (s t : G → k) (hs : s ∈ Irr k G) (ht : t ∈ Irr k G) (q : s ≠ t) : pr s t = 0 := by
    obtain ⟨n, ρ, _, rfl⟩ := hs
    obtain ⟨m, σ, _, rfl⟩ := ht
    exact pr_ne σ ρ q
  have sumL (F : Finset (G → k)) (a : (G → k) → (G → k)) (b : G → k) :
      pr (∑ s ∈ F, a s) b = ∑ s ∈ F, pr (a s) b := by
    induction F using Finset.induction_on with
    | empty => simp [pr]
    | insert a F ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pr_add, ih]
  have smulL (n : ℤ) (a b : G → k) : pr (n • a) b = n * pr a b := by
    rw [← Int.cast_smul_eq_zsmul k, pr_smul]
  choose! n hn1 hn using ex
  have key : pr (c.sum fun s a => a • s) (c.sum fun s a => a • s) =
      ((∑ s ∈ c.support, c s ^ 2 * n s : ℤ) : k) := by
    rw [Finsupp.sum, sumL]
    push_cast
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [smulL, pr_symm, sumL, Finset.sum_eq_single s]
    · rw [smulL, hn s (hc hs)]; ring
    · intro t ht q
      rw [smulL, ne t s (hc ht) (hc hs) q, mul_zero]
    · intro q; exact absurd hs q
  rw [key] at h
  have h' : ∑ s ∈ c.support, c s ^ 2 * (n s : ℤ) = 1 := by exact_mod_cast h
  have pos : ∀ s ∈ c.support, 1 ≤ c s ^ 2 * (n s : ℤ) := by
    intro s hs
    have h1 : (1 : ℤ) ≤ n s := by exact_mod_cast hn1 s (hc hs)
    have h2 : 0 < c s ^ 2 := by have := Finsupp.mem_support_iff.mp hs; positivity
    nlinarith
  have card : c.support.card = 1 := by
    have h1 : (c.support.card : ℤ) ≤ 1 := by
      rw [← h']
      simpa using Finset.sum_le_sum pos
    have h2 : c.support.card ≠ 0 := by
      intro q
      rw [Finset.card_eq_zero.mp q] at h'
      simp at h'
    omega
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp card
  have ms : s ∈ c.support := by rw [hs]; simp
  rw [hs, Finset.sum_singleton] at h'
  have h1 : (1 : ℤ) ≤ n s := by exact_mod_cast hn1 s (hc ms)
  have h2 : 0 < c s ^ 2 := by have := Finsupp.mem_support_iff.mp ms; positivity
  have h3 : c s ^ 2 = 1 := by nlinarith
  refine ⟨s, hc ms, ?_⟩
  rw [Finsupp.sum, hs, Finset.sum_singleton]
  rcases sq_eq_one_iff.mp h3 with q | q <;> simp [q]

omit [CharZero k] [Finite G] in
lemma virt_one {f : G → k} (hf : f ∈ Virt k G) : ∃ n : ℤ, f 1 = n := by
  unfold Virt at hf
  induction hf using AddSubgroup.closure_induction with
  | mem a ha => obtain ⟨n, ρ, rfl⟩ := ha; exact ⟨finrank k (Fin n → k), by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ h1 h2 =>
    obtain ⟨x, hx⟩ := h1
    obtain ⟨y, hy⟩ := h2
    exact ⟨x + y, by simp [hx, hy]⟩
  | neg a _ h => obtain ⟨x, hx⟩ := h; exact ⟨-x, by simp [hx]⟩

omit [CharZero k] [Finite G] in
lemma irr_one {f : G → k} (hf : f ∈ Irr k G) : ∃ n : ℕ, 1 ≤ n ∧ f 1 = n := by
  obtain ⟨n, ρ, _, rfl⟩ := hf
  have : Nontrivial (Fin n → k) := IsSimpleModule.nontrivial k[G] ρ.asModule
  exact ⟨finrank k (Fin n → k), finrank_pos, char_one ρ⟩

/-- The sign is positive if the value at `1` is. -/
lemma irr_of_norm {f : G → k} (hf : f ∈ Virt k G) (h : pr f f = 1) {n : ℕ} (h1 : f 1 = n) :
    f ∈ Irr k G := by
  obtain ⟨s, hs, rfl | rfl⟩ := norm_one hf h
  · exact hs
  · obtain ⟨m, hm, e⟩ := irr_one hs
    rw [Pi.neg_apply, e] at h1
    have : (m : k) + n = 0 := by rw [← h1]; ring
    have : m + n = 0 := by exact_mod_cast this
    omega

lemma pr_self [IsAlgClosed k] {f : G → k} (hf : f ∈ Irr k G) : pr f f = 1 := by
  obtain ⟨n, ρ, _, rfl⟩ := hf
  rw [pr_char, IsIrreducible.finrank_intertwiningMap_self, Nat.cast_one]

omit [CharZero k] in
lemma ind_one {H : Type*} [Group H] [Finite H] (i : H →* G) (hi : Function.Injective i)
    (φ : H → k) : ind i φ 1 = (Nat.card H : k)⁻¹ * Nat.card G * φ 1 := by
  unfold ind
  have (g : G) : (∑ h : H, if i h = g * 1 * g⁻¹ then φ h else 0) = φ 1 := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      intro e
      exact hb (hi (by simpa using e))
    · simp
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_assoc]

end Sets

section Linear
variable {G : Type*} [Group G]

/-- The characters of degree `1`: a representation of degree `1` is one on `ℂ`. -/
def Lin (G : Type*) [Group G] : Set (G → ℂ) := {f | ∃ L : Representation ℂ G ℂ, L.character = f}

/-- The characters `Ind_H^G λ` with `H` of a given kind and `λ` of degree `1`. -/
def LinInd (P : Subgroup G → Prop) : Set (G → ℂ) :=
  {f | ∃ H : Subgroup G, P H ∧ ∃ L : Representation ℂ H ℂ, (coind H.subtype L).character = f}

lemma lin_of_degree {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (h : finrank ℂ V = 1) : ρ.character ∈ Lin G := by
  let e : V ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq V ℂ (by rw [h, finrank_self])
  let L : Representation ℂ G ℂ := e.conjRingEquiv.toMonoidHom.comp ρ
  let E : ρ.Equiv L := .mk e fun g => by ext v; simp [L]
  exact ⟨L, (char_iso E).symm⟩

lemma lin_sub : Lin G ⊆ Chars ℂ G := by
  rintro _ ⟨L, rfl⟩; exact char_mem L

/-- The product of two characters of degree `1` has degree `1`. -/
lemma lin_mul {a b : G → ℂ} (ha : a ∈ Lin G) (hb : b ∈ Lin G) : a * b ∈ Lin G := by
  obtain ⟨L, rfl⟩ := ha
  obtain ⟨M, rfl⟩ := hb
  rw [← char_tensor]
  exact lin_of_degree _ (by simp)

/-- Every character of a finite abelian group is a sum of characters of degree `1`. -/
lemma virt_abelian [Finite G] [IsMulCommutative G] : Virt ℂ G ≤ AddSubgroup.closure (Lin G) := by
  rw [virt_eq]
  refine AddSubgroup.closure_mono ?_
  rintro _ ⟨n, ρ, _, rfl⟩
  exact lin_of_degree ρ (IsIrreducible.finrank_eq_one_of_isMulCommutative ρ)

/-- Induction maps integer combinations to integer combinations. -/
lemma ind_closure {H : Type*} [Group H] [Finite H] [Finite G] (i : H →* G) {S : Set (H → ℂ)}
    {T : AddSubgroup (G → ℂ)} (h : ∀ s ∈ S, ind i s ∈ T) {f : H → ℂ}
    (hf : f ∈ AddSubgroup.closure S) : ind i f ∈ T := by
  have := (AddSubgroup.closure_le (K := T.comap (indHom (k := ℂ) i)) (k := S)).mpr
    (fun s hs => h s hs)
  exact this hf

end Linear
end Arche.Lessons.Induction.Support
