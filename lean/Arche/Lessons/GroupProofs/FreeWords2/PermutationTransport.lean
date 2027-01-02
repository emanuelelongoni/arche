import Arche.Lessons.GroupProofs.FreeWords2.Shared
import Arche.Lessons.GroupProofs.FreeWords2.ReductionOrder
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Submonoid.BigOperators

/-! The group axioms for reduced words, carried across from a group of permutations. The reduced
form is obtained here from the permutations and not from the theorem on its uniqueness. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeWords2.PermutationTransport

open FreeGroup FreeWords1.Shared FreeWords1.ReducedProduct Shared

variable {X : Type*}

/-- The reduced form of `w`, read off from the permutation of `w`. -/
noncomputable def form (w : List (X × Bool)) : ReducedWord X := permWord w eps

/-- Any reduced word reached from `w` by deleting inverse pairs is `form w`. -/
theorem eq_form {w : List (X × Bool)} {r : ReducedWord X} (h : Red w r.1) : r = form w := by
  rw [form, permWord_red h, permWord_eps]

theorem red_form (w : List (X × Bool)) : Red w (form w).1 := by
  obtain ⟨μ, h, r⟩ := ReductionOrder.exists_reduced w
  rwa [← eq_form (r := ⟨μ, r⟩) h]

/-- The map `Φ` from reduced words to permutations of the set of reduced words. -/
noncomputable def Phi (u : ReducedWord X) : Equiv.Perm (ReducedWord X) := permWord u.1

theorem Phi_injective : Function.Injective (Phi (X := X)) := fun u v h => by
  rw [← permWord_eps u, ← permWord_eps v]
  exact congrArg (· eps) h

/-- `Φ` turns the product of reduced words into composition. -/
theorem Phi_form (u v : ReducedWord X) : Phi (form (u.1 ++ v.1)) = Phi u * Phi v := by
  rw [Phi, ← permWord_red (red_form _), permWord_append]
  rfl

/-- The permutation of the formal inverse of a word. -/
theorem permWord_invRev (w : List (X × Bool)) : permWord (invRev w) = (permWord w)⁻¹ := by
  induction w with
  | nil => simp [permWord, invRev]
  | cons y w ih =>
    rw [invRev_cons', permWord_append, ih, permWord_cons, permWord_cons, perm_bar, mul_inv_rev]
    simp [permWord]

/-- The formal inverse of a reduced word is reduced: `y_{j+1}⁻¹ y_j⁻¹` is an inverse pair exactly
when `y_j y_{j+1}` is one. -/
theorem isReduced_inverse {u : List (X × Bool)} (h : IsReduced u) : IsReduced (invRev u) := by
  induction u with
  | nil => exact .nil
  | cons y t ih =>
    obtain ⟨ht, ne⟩ := isReduced_cons.mp h
    rw [invRev_cons', isReduced_append]
    refine ⟨ih ht, .singleton, fun a ha b hb e => ne ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    cases t with
    | nil => simp [invRev] at ha
    | cons z t =>
      rw [invRev_cons', List.getLast?_concat, Option.mem_def, Option.some.injEq] at ha
      subst ha hb
      rw [bar_bar] at e
      rw [List.head?_cons, e]

theorem Phi_eps : Phi (eps : ReducedWord X) = 1 := rfl

/-- The group `F(X)` of reduced words, with the product `u * v = ρ(uv)`. The axioms are those of the
permutations `Φ u`. -/
noncomputable instance group : Group (ReducedWord X) where
  mul u v := form (u.1 ++ v.1)
  one := eps
  inv u := ⟨invRev u.1, isReduced_inverse u.2⟩
  mul_assoc u v w := Phi_injective <| by
    change Phi (form ((form (u.1 ++ v.1)).1 ++ w.1)) = Phi (form (u.1 ++ (form (v.1 ++ w.1)).1))
    rw [Phi_form, Phi_form, Phi_form, Phi_form, mul_assoc]
  one_mul u := (eq_form (r := u) .refl).symm
  mul_one u := (eq_form (r := u) (by
    change Red (u.1 ++ []) u.1
    rw [List.append_nil])).symm
  inv_mul_cancel u := Phi_injective <| by
    change Phi (form (invRev u.1 ++ u.1)) = Phi eps
    rw [Phi_form (⟨invRev u.1, isReduced_inverse u.2⟩ : ReducedWord X) u, Phi_eps]
    change permWord (invRev u.1) * permWord u.1 = 1
    rw [permWord_invRev, inv_mul_cancel]

theorem mul_def (u v : ReducedWord X) : u * v = form (u.1 ++ v.1) := rfl

/-- The one-letter word `y`. -/
def one (y : X × Bool) : ReducedWord X := ⟨[y], .singleton⟩

/-- Statement 2: without an inverse pair at the junction the product is the concatenation. -/
theorem mul_of_junction {u v : ReducedWord X}
    (h : ∀ a ∈ u.1.getLast?, ∀ b ∈ v.1.head?, b ≠ bar a) : (u * v).1 = u.1 ++ v.1 := by
  have red : IsReduced (u.1 ++ v.1) := isReduced_append.mpr ⟨u.2, v.2, h⟩
  exact (congrArg Subtype.val (eq_form (r := ⟨_, red⟩) .refl)).symm

/-- A reduced word is the product of its letters. -/
theorem eq_prod (w : List (X × Bool)) (h : IsReduced w) :
    (⟨w, h⟩ : ReducedWord X) = (w.map one).prod := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton p y ih =>
    obtain ⟨hp, -, j⟩ := isReduced_append.mp h
    rw [List.map_append, List.prod_append, ← ih hp, List.map_singleton, List.prod_singleton]
    exact (Subtype.ext (mul_of_junction (u := ⟨p, hp⟩) (v := one y) j)).symm

/-- `grp.free.reduced-words-form-a-group.proof-transport-from-permutations`.

0. The product is well defined: `u * v` is the only reduced word reached from the concatenation `u v`
by deleting inverse pairs.
1. The product is associative, the empty word is an identity, and the formal inverse of a reduced word
is reduced and is its inverse. (These are the axioms of the instance `group`.)
2. If the last letter of `u` and the first letter of `v` do not form an inverse pair, or one of the
words is empty, then `u * v` is the concatenation.
3. A reduced word is the product of its one-letter words, the one-letter word `x⁻¹` is the inverse of
`x`, and `X` generates the group.
4. `Φ` is an injective homomorphism into the permutations of the set of reduced words, and
`Φ(u)(ε) = u`. -/
theorem reduced_words_form_a_group :
    (∀ (u v : ReducedWord X), Red (u.1 ++ v.1) (u * v).1 ∧
      ∀ r, Red (u.1 ++ v.1) r → IsReduced r → r = (u * v).1) ∧
    ((∀ u v w : ReducedWord X, u * v * w = u * (v * w)) ∧
      (∀ u : ReducedWord X, eps * u = u ∧ u * eps = u) ∧
      ∀ (u : ReducedWord X), ∃ h : IsReduced (invRev u.1),
        ⟨invRev u.1, h⟩ * u = eps ∧ u * ⟨invRev u.1, h⟩ = eps) ∧
    (∀ u v : ReducedWord X,
      (u.1 = [] ∨ v.1 = [] ∨ ∀ a ∈ u.1.getLast?, ∀ b ∈ v.1.head?, b ≠ bar a) →
        (u * v).1 = u.1 ++ v.1) ∧
    ((∀ u : ReducedWord X, u = (u.1.map one).prod) ∧
      (∀ x : X, one (x, false) = (one (x, true))⁻¹) ∧
      Subgroup.closure (Set.range fun x : X => one (x, true)) = ⊤) ∧
    ∃ Φ : ReducedWord X →* Equiv.Perm (ReducedWord X), Function.Injective Φ ∧
      ∀ u, Φ u = permWord u.1 ∧ Φ u eps = u := by
  refine ⟨fun u v => ⟨red_form _, fun r h hr => congrArg Subtype.val (eq_form (r := ⟨r, hr⟩) h)⟩,
    ⟨mul_assoc, fun u => ⟨one_mul u, mul_one u⟩, fun u => ⟨isReduced_inverse u.2,
      inv_mul_cancel u, mul_inv_cancel u⟩⟩, ?_, ⟨fun u => eq_prod u.1 u.2, fun _ => rfl, ?_⟩,
    ⟨⟨Phi, Phi_eps⟩, Phi_form⟩, Phi_injective, fun u => ⟨rfl, permWord_eps u⟩⟩
  · rintro u v (h | h | h) <;> refine mul_of_junction ?_
    · simp [h]
    · simp [h]
    · exact h
  · rw [eq_top_iff]
    intro u _
    rw [show u = (u.1.map one).prod from eq_prod u.1 u.2]
    refine list_prod_mem fun r hr => ?_
    obtain ⟨⟨x, b⟩, -, rfl⟩ := List.mem_map.mp hr
    have hx : one (x, true) ∈ Subgroup.closure (Set.range fun x : X => one (x, true)) :=
      Subgroup.subset_closure ⟨x, rfl⟩
    cases b
    · exact Subgroup.inv_mem _ hx
    · exact hx

end Arche.Lessons.GroupProofs.FreeWords2.PermutationTransport
