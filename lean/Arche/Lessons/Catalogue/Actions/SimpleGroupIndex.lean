import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! A simple group with a proper subgroup of finite index `n` embeds in the symmetric group of
degree `n`, and in the alternating group when it has more than two elements. -/

namespace Arche.Lessons.Catalogue.Actions.SimpleGroupIndex

open MulAction Equiv

variable {G : Type*} [Group G]

/-- The coset action written on `n` labels, for a numbering of the cosets. -/
def labelled (H : Subgroup G) {n : ℕ} (e : G ⧸ H ≃ Fin n) : G →* Perm (Fin n) :=
  e.permCongrHom.toMonoidHom.comp (toPermHom G (G ⧸ H))

lemma labelled_apply (H : Subgroup G) {n : ℕ} (e : G ⧸ H ≃ Fin n) (g : G) (q : G ⧸ H) :
    labelled H e g (e q) = e (g • q) := by
  simp [labelled, Equiv.permCongrHom]

/-- The cosets of a subgroup of finite index `n` can be numbered by `n` labels. -/
lemma numbering (H : Subgroup G) (h : 1 < H.index) : Nonempty (G ⧸ H ≃ Fin H.index) := by
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (show H.index ≠ 0 by omega)
  exact ⟨Finite.equivFin (G ⧸ H)⟩

/-- The kernel of the coset action lies in `H`, hence is trivial when `G` is simple and `H` proper. -/
lemma labelled_injective [IsSimpleGroup G] (H : Subgroup G) (h : 1 < H.index)
    (e : G ⧸ H ≃ Fin H.index) : Function.Injective (labelled H e) := by
  have inside : (labelled H e).ker ≤ H := by
    intro g hg
    have a := labelled_apply H e g ((1 : G) : G ⧸ H)
    rw [MonoidHom.mem_ker.mp hg] at a
    have b : g • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := (e.injective a).symm
    have c : g ∈ stabilizer G ((1 : G) : G ⧸ H) := b
    rwa [stabilizer_quotient] at c
  rw [← MonoidHom.ker_eq_bot_iff]
  refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal (labelled H e).ker).resolve_right ?_
  intro top
  rw [top, top_le_iff] at inside
  rw [inside, Subgroup.index_top] at h
  omega

/-- A homomorphism from a simple group with more than two elements to a group of order two is
trivial: its kernel is `1` or `G`, and it is not injective. -/
lemma signTrivial [IsSimpleGroup G] [Finite G] (big : 2 < Nat.card G) (ε : G →* ℤˣ) (g : G) :
    ε g = 1 := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ε.ker with h | h
  · have small := Nat.card_le_card_of_injective ε (ε.ker_eq_bot_iff.mp h)
    rw [Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int] at small
    omega
  · exact MonoidHom.mem_ker.mp (h ▸ Subgroup.mem_top g)

/-- Atom: `grp.actions.simple-group-index-bound.proof-test-the-two-kernels`.
For every numbering of the `n` cosets the action is an embedding in the symmetric group; `G` is
finite of order dividing `n!`; and the image is in the alternating group if `|G| > 2`. -/
theorem testTheTwoKernels [IsSimpleGroup G] (H : Subgroup G) (h : 1 < H.index) :
    Function.Injective (toPermHom G (G ⧸ H)) ∧
    Nonempty (G ⧸ H ≃ Fin H.index) ∧
    (∀ e : G ⧸ H ≃ Fin H.index, Function.Injective (labelled H e) ∧
      (2 < Nat.card G → (labelled H e).range ≤ alternatingGroup (Fin H.index))) ∧
    Finite G ∧ Nat.card G ∣ H.index.factorial := by
  obtain ⟨e₀⟩ := numbering H h
  have inj := labelled_injective H h
  have fin : Finite G := Finite.of_injective _ (inj e₀)
  refine ⟨?_, ⟨e₀⟩, fun e => ⟨inj e, ?_⟩, fin, ?_⟩
  · intro a b eq
    apply inj e₀
    change e₀.permCongrHom _ = e₀.permCongrHom _
    rw [eq]
  · rintro big _ ⟨g, rfl⟩
    exact Perm.mem_alternatingGroup.mpr (signTrivial big (Perm.sign.comp (labelled H e)) g)
  · have d := Subgroup.card_dvd_of_injective _ (inj e₀)
    rwa [Nat.card_perm, Nat.card_fin] at d

/-- Atom: `grp.actions.simple-group-embeds-in-an.proof-intersect-with-the-even-permutations`.
A simple group with more than two elements (it may be infinite a priori) and a subgroup of finite
index `n > 1` is isomorphic to a subgroup of `A_n`, is finite, and has order dividing `n!/2`. -/
theorem intersectWithEvenPermutations [IsSimpleGroup G] (big : 2 < ENat.card G)
    (H : Subgroup G) (h : 1 < H.index) :
    (∃ L : Subgroup (alternatingGroup (Fin H.index)), Nonempty (G ≃* L)) ∧
    Finite G ∧ Nat.card G ∣ H.index.factorial / 2 := by
  obtain ⟨e⟩ := numbering H h
  let ψ := labelled H e
  have inj : Function.Injective ψ := labelled_injective H h e
  have fin : Finite G := Finite.of_injective _ inj
  have large : 2 < Nat.card G := by
    rw [ENat.card_eq_coe_natCard] at big
    exact_mod_cast big
  -- the action followed by the sign is trivial
  have even (g : G) : ψ g ∈ alternatingGroup (Fin H.index) :=
    Perm.mem_alternatingGroup.mpr (signTrivial large (Perm.sign.comp ψ) g)
  let θ : G →* alternatingGroup (Fin H.index) := ψ.codRestrict _ even
  have injθ : Function.Injective θ := fun a b eq => inj (congrArg Subtype.val eq)
  refine ⟨⟨θ.range, ⟨MonoidHom.ofInjective injθ⟩⟩, fin, ?_⟩
  have : Nontrivial (Fin H.index) := Fin.nontrivial_iff_two_le.mpr h
  have d := Subgroup.card_dvd_of_injective θ injθ
  rwa [nat_card_alternatingGroup, Nat.card_fin] at d

end Arche.Lessons.Catalogue.Actions.SimpleGroupIndex
