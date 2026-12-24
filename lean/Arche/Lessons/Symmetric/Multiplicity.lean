import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Arche.Lessons.Induction.Support

/-!
# Multiplicities in representations of a finite group

A family of irreducible representations whose endomorphisms are the scalars, no two of them
isomorphic, occurs in the regular representation with multiplicities equal to the dimensions.
-/
namespace Arche.Lessons.Symmetric.Multiplicity
open Representation Module Arche.Lessons.Induction.Support Finset
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical MonoidAlgebra
attribute [local instance 2000] Fintype.ofFinite

variable {k G : Type} [Field k] [CharZero k] [Group G] [Finite G]

section
variable {V W : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  (ρ : Representation k G V) (σ : Representation k G W)

omit [CharZero k] [Finite G] [FiniteDimensional k V] in
lemma end_eq (e : ρ.Equiv σ) : finrank k (ρ.IntertwiningMap ρ) = finrank k (ρ.IntertwiningMap σ) := by
  refine LinearEquiv.finrank_eq
    { toFun := fun f => e.toIntertwiningMap.comp f
      invFun := fun f => e.symm.toIntertwiningMap.comp f
      map_add' := fun f g => IntertwiningMap.comp_add _ _ _ _ _ _
      map_smul' := fun c f => IntertwiningMap.comp_smul _ _ _ _ _ _
      left_inv := fun f => ?_
      right_inv := fun f => ?_ }
  · ext v
    exact e.symm_apply_apply _
  · ext v
    exact e.apply_symm_apply _

/-- Schur's lemma, with the endomorphisms counted. -/
lemma hom_irr [IsIrreducible ρ] [IsIrreducible σ] (one : finrank k (ρ.IntertwiningMap ρ) = 1) :
    finrank k (ρ.IntertwiningMap σ) = if Nonempty (ρ.Equiv σ) then 1 else 0 := by
  split_ifs with h
  · obtain ⟨e⟩ := h
    rw [← end_eq ρ σ e, one]
  · have : IsEmpty (ρ.Equiv σ) := not_nonempty_iff.mp h
    exact finrank_eq_zero_of_subsingleton _ _

lemma hom_symm : finrank k (ρ.IntertwiningMap σ) = finrank k (σ.IntertwiningMap ρ) := by
  have h := pr_symm σ.character ρ.character
  rw [pr_char, pr_char] at h
  exact_mod_cast h
end

section
variable {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (ρ : Representation k G V)

/-- Homomorphisms into a direct sum of irreducible parts are counted part by part. -/
lemma parts : ∃ (m : ℕ) (T : Fin m → Subrepresentation ρ),
    (∀ j, IsIrreducible (T j).toRepresentation) ∧
    (ρ.character = ∑ j, (T j).toRepresentation.character) ∧
    ∀ {W : Type} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (σ : Representation k G W), finrank k (σ.IntertwiningMap ρ) =
        ∑ j, finrank k (σ.IntertwiningMap (T j).toRepresentation) := by
  obtain ⟨m, T, hT, hc⟩ := splitChars ρ
  refine ⟨m, T, hT, hc, fun {W} _ _ _ σ => ?_⟩
  have h : (finrank k (σ.IntertwiningMap ρ) : k) =
      ∑ j, (finrank k (σ.IntertwiningMap (T j).toRepresentation) : k) := by
    simp only [← pr_char, hc]
    unfold pr
    simp only [Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
  exact_mod_cast h
end

set_option backward.isDefEq.respectTransparency false in
/-- By complete reducibility a homomorphism onto a representation has a section. -/
lemma section_ex {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : Representation k G V) (σ : Representation k G W) (g : ρ.IntertwiningMap σ)
    (surj : Function.Surjective g) : ∃ s : σ.IntertwiningMap ρ, ∀ w, g (s w) = w := by
  have : NeZero (Nat.card G : k) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  have : Module.Projective k[G] σ.asModule := Module.projective_of_isSemisimpleRing _ _
  obtain ⟨h, e⟩ := Module.projective_lifting_property
    (IntertwiningMap.equivLinearMapAsModule ρ σ g) LinearMap.id surj
  exact ⟨(IntertwiningMap.equivLinearMapAsModule σ ρ).symm h, fun w => LinearMap.congr_fun e w⟩

variable {I : Type} [Fintype I] {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, FiniteDimensional k (V i)] (ρ : ∀ i, Representation k G (V i))
  (irr : ∀ i, IsIrreducible (ρ i)) (one : ∀ i, finrank k ((ρ i).IntertwiningMap (ρ i)) = 1)
  (dist : ∀ i j, Nonempty ((ρ i).Equiv (ρ j)) → i = j)

instance finReg : FiniteDimensional k k[G] :=
  (MonoidAlgebra.coeffLinearEquiv (S := k) (M := G) k).symm.finiteDimensional

omit [CharZero k] in
lemma finrank_reg : finrank k k[G] = Nat.card G := by
  rw [(MonoidAlgebra.coeffLinearEquiv (S := k) (M := G) k).finrank_eq, finrank_finsupp_self,
    Nat.card_eq_fintype_card]

/-- The multiplicity of an irreducible representation in the regular one is its dimension. -/
lemma regular_hom {W : Type} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (σ : Representation k G W) :
    finrank k (σ.IntertwiningMap (leftRegular k G)) = finrank k W := by
  rw [hom_symm]
  exact (leftRegularMapEquiv σ).finrank_eq

include irr one dist in
/-- The dimensions of the irreducible parts of the regular representation, sorted by type. -/
lemma sorted : ∃ (m : ℕ) (T : Fin m → Subrepresentation (leftRegular k G)),
    (∀ j, IsIrreducible (T j).toRepresentation) ∧
    (∑ j, finrank k (T j).toSubmodule = Nat.card G) ∧
    (∑ i, finrank k (V i) ^ 2 = ∑ j, if ∃ i, Nonempty ((ρ i).Equiv (T j).toRepresentation) then
      finrank k (T j).toSubmodule else 0) ∧
    ∀ {W : Type} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (σ : Representation k G W), finrank k W =
        ∑ j, finrank k (σ.IntertwiningMap (T j).toRepresentation) := by
  obtain ⟨m, T, hT, hc, hh⟩ := parts (leftRegular k G)
  refine ⟨m, T, hT, ?_, ?_, fun σ => by rw [← hh, regular_hom]⟩
  · have := congrFun hc 1
    rw [Finset.sum_apply] at this
    simp only [char_one, finrank_reg] at this
    exact_mod_cast this.symm
  · have count (i) : finrank k (V i) =
        ∑ j, if Nonempty ((ρ i).Equiv (T j).toRepresentation) then 1 else 0 := by
      rw [← regular_hom (ρ i), hh]
      exact Finset.sum_congr rfl fun j _ => hom_irr _ _ (one i)
    have sq (i) : finrank k (V i) ^ 2 =
        ∑ j, if Nonempty ((ρ i).Equiv (T j).toRepresentation) then
          finrank k (T j).toSubmodule else 0 := by
      rw [pow_two]
      nth_rewrite 2 [count i]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · obtain ⟨e⟩ := h
        rw [mul_one]
        exact e.toLinearEquiv.finrank_eq
      · rw [mul_zero]
    simp only [sq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · obtain ⟨i, e⟩ := h
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i), ite_eq_left e]
      intro l _ ne
      refine ite_eq_right fun g => ne (dist l i ?_)
      obtain ⟨e⟩ := e
      obtain ⟨g⟩ := g
      exact ⟨g.trans e.symm⟩
    · exact Finset.sum_eq_zero fun i _ => ite_eq_right fun g => h ⟨i, g⟩

include irr one dist in
/-- The squares of the dimensions add up to at most the order of the group. -/
theorem squares_le : ∑ i, finrank k (V i) ^ 2 ≤ Nat.card G := by
  obtain ⟨m, T, _, hn, hs, _⟩ := sorted ρ irr one dist
  rw [hs, ← hn]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

include irr one dist in
/-- If the squares fill the order of the group, no irreducible representation is missing. -/
theorem complete (full : ∑ i, finrank k (V i) ^ 2 = Nat.card G) {W : Type} [AddCommGroup W]
    [Module k W] [FiniteDimensional k W] (σ : Representation k G W) [IsIrreducible σ] :
    ∃ i, Nonempty ((ρ i).Equiv σ) := by
  obtain ⟨m, T, hT, hn, hs, hh⟩ := sorted ρ irr one dist
  have pos {U : Type} [AddCommGroup U] [Module k U] [FiniteDimensional k U]
      (τ : Representation k G U) [IsIrreducible τ] : 0 < finrank k U := by
    have : Nontrivial U := IsSimpleModule.nontrivial k[G] τ.asModule
    exact finrank_pos
  have hit (j) : ∃ i, Nonempty ((ρ i).Equiv (T j).toRepresentation) := by
    by_contra no
    have : ∑ i, finrank k (V i) ^ 2 < Nat.card G := by
      rw [hs, ← hn]
      refine Finset.sum_lt_sum (fun l _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
      · split_ifs
        · exact le_rfl
        · exact Nat.zero_le _
      · rw [ite_eq_right no]
        have := hT j
        exact pos (T j).toRepresentation
    omega
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ j, finrank k (σ.IntertwiningMap (T j).toRepresentation) ≠ 0 by
      rw [← hh σ]; exact (pos σ).ne')
  have := hT j
  have e : Nonempty (σ.Equiv (T j).toRepresentation) := by
    by_contra no
    have : IsEmpty (σ.Equiv (T j).toRepresentation) := not_nonempty_iff.mp no
    exact hj (finrank_eq_zero_of_subsingleton _ _)
  obtain ⟨i, ⟨g⟩⟩ := hit j
  obtain ⟨e⟩ := e
  exact ⟨i, ⟨g.trans e.symm⟩⟩

include irr one dist in
/-- A character is the combination of the irreducible ones with the dimensions of the spaces of
homomorphisms as coefficients. -/
theorem expand (all : ∀ {W : Type} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (σ : Representation k G W), IsIrreducible σ → ∃ i, Nonempty ((ρ i).Equiv σ))
    {U : Type} [AddCommGroup U] [Module k U] [FiniteDimensional k U] (τ : Representation k G U)
    (g : G) : τ.character g =
      ∑ i, (finrank k ((ρ i).IntertwiningMap τ) : k) * (ρ i).character g := by
  obtain ⟨m, T, hT, hc, hh⟩ := parts τ
  choose c hcc using fun j => all (T j).toRepresentation (hT j)
  have one' (i j) : finrank k ((ρ i).IntertwiningMap (T j).toRepresentation) =
      if i = c j then 1 else 0 := by
    have := hT j
    rw [hom_irr _ _ (one i)]
    refine if_congr ⟨fun ⟨e⟩ => dist _ _ ⟨e.trans (hcc j).some.symm⟩, ?_⟩ rfl rfl
    rintro rfl
    exact hcc j
  simp only [hh, one', Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_mul]
  rw [hc, Finset.sum_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact (congrFun (char_iso (hcc j).some) g).symm

end
end Arche.Lessons.Symmetric.Multiplicity
