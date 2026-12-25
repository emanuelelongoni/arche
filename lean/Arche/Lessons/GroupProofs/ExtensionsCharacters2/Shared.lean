import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
Words shared by the certificates of this folder: the permutation representation on the functions `X → F`,
its standard basis, and two facts on irreducible representations and invariant lines.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared
open Module Representation Finset

/-- The permutation representation of `G` on the coordinate space `X → F`: the coefficient that stood at
`x` now stands at `g • x`. -/
def perm (F G X : Type*) [Field F] [Group G] [MulAction G X] : Representation F G (X → F) where
  toFun g :=
    { toFun := fun a x => a (g⁻¹ • x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext a x; simp
  map_mul' g h := by ext a x; simp [mul_smul]

section
variable {F G X : Type*} [Field F] [Group G] [MulAction G X]

lemma perm_apply (g : G) (a : X → F) (x : X) : perm F G X g a x = a (g⁻¹ • x) := rfl

/-- The basis vector `e x` goes to `e (g • x)`. -/
lemma perm_single [DecidableEq X] (g : G) (x : X) (c : F) :
    perm F G X g (Pi.single x c) = Pi.single (g • x) c := by
  funext y
  simp [perm_apply, Pi.single_apply, inv_smul_eq_iff]

/-- The action does not change the sum of the coefficients. -/
lemma perm_sum [Fintype X] (g : G) (a : X → F) : ∑ x, perm F G X g a x = ∑ x, a x :=
  Equiv.sum_comp (MulAction.toPerm g⁻¹) a

end

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V] {ρ : Representation F G V}

/-- An irreducible representation is not zero. -/
lemma nontrivial (h : IsIrreducible ρ) : Nontrivial V := by
  by_contra e
  rw [not_nontrivial_iff_subsingleton] at e
  exact (bot_ne_top (α := Subrepresentation ρ))
    (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))

/-- In an irreducible representation a non-zero invariant subspace is everything. -/
lemma eq_top (h : IsIrreducible ρ) (W : Submodule F V) (inv : ∀ g, ∀ w ∈ W, ρ g w ∈ W) (ne : W ≠ ⊥) :
    W = ⊤ := by
  rcases h.eq_bot_or_eq_top (⟨W, fun g w hw => inv g w hw⟩ : Subrepresentation ρ) with e | e
  · exact absurd (congrArg Subrepresentation.toSubmodule e) ne
  · exact congrArg Subrepresentation.toSubmodule e

/-- An irreducible representation in which a non-zero vector spans an invariant line is that line. -/
lemma line (h : IsIrreducible ρ) (v : V) (hv : v ≠ 0) (inv : ∀ g, ∃ c : F, ρ g v = c • v) :
    Submodule.span F {v} = ⊤ ∧ finrank F V = 1 := by
  have top : Submodule.span F {v} = ⊤ := by
    refine eq_top h _ (fun g w hw => ?_) (by simpa using hv)
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    obtain ⟨c, hc⟩ := inv g
    rw [map_smul, hc]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
  exact ⟨top, by rw [← finrank_top, ← top, finrank_span_singleton hv]⟩

/-- A one-dimensional representation is irreducible. -/
lemma irreducible_of_line (h : finrank F V = 1) (ρ : Representation F G V) : IsIrreducible ρ := by
  have : IsSimpleOrder (Submodule F V) := is_simple_module_of_finrank_eq_one h
  have : Nontrivial (Subrepresentation ρ) :=
    ⟨⊥, ⊤, fun e => bot_ne_top (α := Submodule F V) (congrArg Subrepresentation.toSubmodule e)⟩
  refine { eq_bot_or_eq_top := fun W => ?_ }
  rcases eq_bot_or_eq_top W.toSubmodule with e | e
  · exact .inl (Subrepresentation.toSubmodule_injective e)
  · exact .inr (Subrepresentation.toSubmodule_injective e)

/-- An irreducible representation of a finite group, over any field, has dimension at most `|G|`: the
vectors `ρ(g)v` span a non-zero invariant subspace. -/
lemma finite_dimensional [Finite G] (h : IsIrreducible ρ) :
    FiniteDimensional F V ∧ finrank F V ≤ Nat.card G := by
  have := Fintype.ofFinite G
  have := nontrivial h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have top : Submodule.span F (Set.range fun g => ρ g v) = ⊤ := by
    refine eq_top h _ (fun g w hw => ?_) fun e => hv ?_
    · induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        exact Submodule.subset_span ⟨g * k, by simp⟩
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
    · have : v ∈ Submodule.span F (Set.range fun g => ρ g v) := Submodule.subset_span ⟨1, by simp⟩
      simpa [e] using this
  refine ⟨⟨top ▸ Submodule.fg_span (Set.finite_range _)⟩, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact finrank_top F V ▸ top ▸ finrank_range_le_card (R := F) (fun g => ρ g v)

end Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared
