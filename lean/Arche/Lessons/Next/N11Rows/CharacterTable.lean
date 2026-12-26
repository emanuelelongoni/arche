import Arche.Lessons.Characters.GroupAlgebra
import Arche.Lessons.GroupProofs.ExtensionsCharacters1.CharacterDetermines
import Arche.Lessons.Induction.Support

/-!
The blocks of the group algebra and the rows of the character table, for the certificates of
`grp.rows.real-classes.proof` and `grp.rows.class-numbers.proof`. The set `Irr ℂ G` of irreducible
characters is that of `Arche.Lessons.Induction.Support`. The input is the isomorphism of `ℂ[G]` with a
product of matrix algebras (`grp.chars.group-algebra`).
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N11Rows.CharacterTable
open Module Representation Finset
open Arche.Lessons.Induction.Support (Irr irr_mem)
open Arche.Lessons.GroupProofs.ExtensionsCharacters1
open scoped Classical

universe v
variable {G : Type v} [Group G] {J : Type v} {d : J → ℕ}

/-- The product of the matrix algebras. -/
abbrev Mats (d : J → ℕ) := ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ

/-- The action of the group algebra on the coordinate space of the `i`-th block. -/
def act (alg : MonoidAlgebra ℂ G ≃ₐ[ℂ] Mats d) (i : J) :
    MonoidAlgebra ℂ G →ₐ[ℂ] End ℂ (Fin (d i) → ℂ) :=
  Matrix.toLinAlgEquiv'.toAlgHom.comp ((Pi.evalAlgHom ℂ _ i).comp alg.toAlgHom)

/-- The representation of the group on the coordinate space of the `i`-th block. -/
def R (alg : MonoidAlgebra ℂ G ≃ₐ[ℂ] Mats d) (i : J) : Representation ℂ G (Fin (d i) → ℂ) :=
  (act alg i).toMonoidHom.comp (MonoidAlgebra.of ℂ G)

/-- The identity `1_χ` of a block. -/
def e (alg : MonoidAlgebra ℂ G ≃ₐ[ℂ] Mats d) (i : J) : MonoidAlgebra ℂ G := alg.symm (Pi.single i 1)

variable (alg : MonoidAlgebra ℂ G ≃ₐ[ℂ] Mats d)

lemma act_apply (i : J) (a : MonoidAlgebra ℂ G) : act alg i a = Matrix.toLinAlgEquiv' (alg a i) := rfl

lemma act_surjective (i : J) : Function.Surjective (act alg i) := fun T =>
  ⟨alg.symm (Pi.single i (Matrix.toLinAlgEquiv'.symm T)), by simp [act_apply]⟩

lemma act_e (i : J) : act alg i (e alg i) = 1 := by simp [act_apply, e]

lemma act_e_ne {i j : J} (h : j ≠ i) : act alg j (e alg i) = 0 := by simp [act_apply, e, h]

/-- An invariant subspace is invariant under the group algebra. -/
lemma act_mem (i : J) (W : Subrepresentation (R alg i)) (a : MonoidAlgebra ℂ G) (v : Fin (d i) → ℂ)
    (hv : v ∈ W.toSubmodule) : act alg i a v ∈ W.toSubmodule := by
  induction a using MonoidAlgebra.induction_on with
  | of g => exact W.apply_mem_toSubmodule g hv
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- All linear maps of the coordinate space come from the group algebra, so it is irreducible. -/
lemma irreducible (i : J) (pos : 0 < d i) : IsIrreducible (R alg i) := by
  have : Nonempty (Fin (d i)) := ⟨⟨0, pos⟩⟩
  have : Nontrivial (Subrepresentation (R alg i)) :=
    ⟨⊥, ⊤, fun h => bot_ne_top (α := Submodule ℂ (Fin (d i) → ℂ))
      (congrArg Subrepresentation.toSubmodule h)⟩
  refine { eq_bot_or_eq_top := fun W => or_iff_not_imp_left.mpr fun ne => ?_ }
  apply Subrepresentation.toSubmodule_injective
  obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff W.toSubmodule).mp
    fun h => ne (Subrepresentation.toSubmodule_injective h)
  refine Submodule.eq_top_iff'.mpr fun u => ?_
  obtain ⟨k, hk⟩ := Function.ne_iff.mp v0
  obtain ⟨a, ha⟩ := act_surjective alg i ((LinearMap.proj k).smulRight ((v k)⁻¹ • u))
  have := act_mem alg i W a v hv
  rwa [ha, LinearMap.smulRight_apply, LinearMap.proj_apply, smul_smul, mul_inv_cancel₀ hk,
    one_smul] at this

/-- Different blocks give representations that are not isomorphic: `1_i` acts as `1` on one of them and
as `0` on the other. -/
lemma separate (pos : ∀ i, 0 < d i) (i j : J) (h : Nonempty ((R alg i).Equiv (R alg j))) : i = j := by
  obtain ⟨φ⟩ := h
  by_contra ne
  have inter (a : MonoidAlgebra ℂ G) (v : Fin (d i) → ℂ) : φ (act alg i a v) = act alg j a (φ v) := by
    induction a using MonoidAlgebra.induction_on with
    | of g => exact IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g v
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  have : Nonempty (Fin (d i)) := ⟨⟨0, pos i⟩⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : Fin (d i) → ℂ)
  have := inter (e alg i) v
  rw [act_e, act_e_ne alg (Ne.symm ne)] at this
  apply hv
  apply φ.toLinearEquiv.injective
  exact this.trans (map_zero φ.toLinearEquiv).symm

/-- The blocks of `ℂ[G]`: the characters of the coordinate spaces are all irreducible characters, each
once, and there are as many of them as classes. -/
theorem blocks (G : Type v) [Group G] [Fintype G] :
    ∃ (J : Type v) (_ : Fintype J) (d : J → ℕ) (alg : MonoidAlgebra ℂ G ≃ₐ[ℂ] Mats d),
      (∀ i, 0 < d i) ∧ (∀ i, IsIrreducible (R alg i)) ∧
      LinearIndependent ℂ (fun i => (R alg i).character) ∧
      Set.range (fun i => (R alg i).character) = Irr ℂ G ∧
      Nat.card J = Nat.card (ConjClasses G) := by
  obtain ⟨J, ft, S, d, simple, _, _, dim, ⟨alg⟩, _, card⟩ := Characters.GroupAlgebra.groupAlgebra G
  have pos (i : J) : 0 < d i := by
    have := simple i
    have : Nontrivial (S i) := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) (S i)
    have : FiniteDimensional ℂ (S i) :=
      Module.Finite.of_injective ((S i).subtype.restrictScalars ℂ) (S i).subtype_injective
    rw [← dim i]
    exact finrank_pos
  have irr (i : J) := irreducible alg i (pos i)
  have sep := separate alg pos
  have card' : Nat.card J = Nat.card (ConjClasses G) := by
    rw [Nat.card_eq_fintype_card, card, Nat.card_eq_fintype_card]
  refine ⟨J, ft, d, alg, pos, irr, CharacterDetermines.independent _ irr sep, ?_, card'⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨i, rfl⟩
    have := irr i
    exact irr_mem (R alg i)
  · rintro _ ⟨n, τ, hτ, rfl⟩
    by_contra hne
    -- otherwise there would be one irreducible representation more than classes
    let f : Option J → CharacterDetermines.Coord G
      | none => ⟨n, τ, hτ⟩
      | some i => ⟨d i, R alg i, irr i⟩
    have sep' : ∀ a b, Nonempty ((f a).2.1.Equiv (f b).2.1) → a = b
      | none, none, _ => rfl
      | none, some i, ⟨φ⟩ => absurd ⟨i, (char_iso φ).symm⟩ hne
      | some i, none, ⟨φ⟩ => absurd ⟨i, char_iso φ⟩ hne
      | some i, some j, h => congrArg some (sep i j h)
    have := (CharacterDetermines.count (fun a => (f a).2.1) (fun a => (f a).2.2) sep').2
    rw [Finite.card_option, card'] at this
    omega

/-- The rows of the character table are linearly independent. -/
theorem rows_independent (G : Type v) [Group G] [Finite G] :
    LinearIndependent ℂ (fun χ : Irr ℂ G => χ.1) := by
  have := Fintype.ofFinite G
  obtain ⟨J, _, d, alg, _, _, ind, range, _⟩ := blocks G
  rw [← range]
  exact ind.linearIndepOn_id

/-- The character table is square. -/
theorem card_rows (G : Type v) [Group G] [Finite G] :
    Nat.card (Irr ℂ G) = Nat.card (ConjClasses G) := by
  have := Fintype.ofFinite G
  obtain ⟨J, _, d, alg, _, _, ind, range, card⟩ := blocks G
  rw [← card, ← range]
  exact Nat.card_range_of_injective ind.injective

end Arche.Lessons.Next.N11Rows.CharacterTable
