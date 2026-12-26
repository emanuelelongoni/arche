import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-!
# Uniqueness of identities and inverses, and the rules for inverses

Short computations from the group and monoid laws, each following the bracketing of the prose proof.
-/

namespace Arche.Lessons.GroupProofs.Foundations.InverseLaws

/-- `grp.foundations.identity-and-inverse-unique-left-identity.proof`: evaluate `u * 1` twice,
by the right identity law and by the hypothesis on `u`. -/
theorem left_identity_unique {M : Type*} [Monoid M] (u : M) (hu : ∀ x : M, u * x = x) :
    u = 1 :=
  calc u = u * 1 := (mul_one u).symm
    _ = 1 := hu 1

/-- `grp.foundations.identity-and-inverse-unique-right-identity.proof`: evaluate `1 * u` twice,
by the left identity law and by the hypothesis on `u`. -/
theorem right_identity_unique {M : Type*} [Monoid M] (u : M) (hu : ∀ x : M, x * u = x) :
    u = 1 :=
  calc u = 1 * u := (one_mul u).symm
    _ = 1 := hu 1

/-- `grp.foundations.identity-and-inverse-unique-left-inverse.proof`:
`b = b (a a⁻¹) = (b a) a⁻¹ = a⁻¹`. -/
theorem left_inverse_unique {G : Type*} [Group G] (a b : G) (h : b * a = 1) : b = a⁻¹ :=
  calc b = b * (a * a⁻¹) := by rw [mul_inv_cancel, mul_one]
    _ = (b * a) * a⁻¹ := (mul_assoc _ _ _).symm
    _ = a⁻¹ := by rw [h, one_mul]

/-- `grp.foundations.identity-and-inverse-unique-right-inverse.proof`:
`b = (a⁻¹ a) b = a⁻¹ (a b) = a⁻¹`. -/
theorem right_inverse_unique {G : Type*} [Group G] (a b : G) (h : a * b = 1) : b = a⁻¹ :=
  calc b = (a⁻¹ * a) * b := by rw [inv_mul_cancel, one_mul]
    _ = a⁻¹ * (a * b) := mul_assoc _ _ _
    _ = a⁻¹ := by rw [h, mul_one]

/-- `b` is a (two-sided) inverse of `a` in a monoid. -/
def IsInverse {M : Type*} [Monoid M] (a b : M) : Prop := a * b = 1 ∧ b * a = 1

/-- Bracket the product `b a c` in two ways. -/
theorem left_eq_right {M : Type*} [Monoid M] {a b c : M} (hb : b * a = 1) (hc : a * c = 1) :
    b = c :=
  calc b = b * 1 := (mul_one b).symm
    _ = b * (a * c) := by rw [hc]
    _ = (b * a) * c := (mul_assoc _ _ _).symm
    _ = 1 * c := by rw [hb]
    _ = c := one_mul c

/-- `grp.foundations.inverse-in-a-monoid-unique.proof-bracket-three-factors-two-ways`.
"`x` is invertible and `x⁻¹ = y`" is written: `y` is an inverse of `x`, and every inverse of `x`
is `y`. The first statement brackets `b a c` in two ways; the second checks each candidate and
quotes the first for uniqueness. -/
theorem monoid_inverses {M : Type*} [Monoid M] :
    (∀ a b c : M, b * a = 1 → a * c = 1 → b = c) ∧
    (∀ a b b' : M, IsInverse a b → IsInverse a b' → b = b') ∧
    (∀ a b c : M, b * a = 1 → a * c = 1 →
      IsInverse a b ∧ IsInverse a c ∧ ∀ d, IsInverse a d → d = b ∧ d = c) ∧
    (IsInverse (1 : M) 1 ∧ ∀ d : M, IsInverse 1 d → d = 1) ∧
    (∀ a a' : M, IsInverse a a' → IsInverse a' a ∧ ∀ d, IsInverse a' d → d = a) ∧
    (∀ a a' b b' : M, IsInverse a a' → IsInverse b b' →
      IsInverse (a * b) (b' * a') ∧ ∀ d, IsInverse (a * b) d → d = b' * a') := by
  have uniq : ∀ a b b' : M, IsInverse a b → IsInverse a b' → b = b' :=
    fun a b b' h h' => left_eq_right h.2 h'.1
  have one : IsInverse (1 : M) 1 := ⟨mul_one 1, mul_one 1⟩
  refine ⟨fun a b c => left_eq_right, uniq, ?_, ⟨one, fun d hd => uniq 1 d 1 hd one⟩, ?_, ?_⟩
  · intro a b c hb hc
    have hbc : b = c := left_eq_right hb hc
    have h1 : IsInverse a b := ⟨by rw [hbc]; exact hc, hb⟩
    have h2 : IsInverse a c := hbc ▸ h1
    exact ⟨h1, h2, fun d hd => ⟨uniq a d b hd h1, uniq a d c hd h2⟩⟩
  · intro a a' h
    have h' : IsInverse a' a := ⟨h.2, h.1⟩
    exact ⟨h', fun d hd => uniq a' d a hd h'⟩
  · intro a a' b b' ha hb
    have h : IsInverse (a * b) (b' * a') := by
      constructor
      · calc a * b * (b' * a') = a * (b * b') * a' := by simp only [mul_assoc]
          _ = a * a' := by rw [hb.1, mul_one]
          _ = 1 := ha.1
      · calc b' * a' * (a * b) = b' * (a' * a) * b := by simp only [mul_assoc]
          _ = b' * b := by rw [ha.2, mul_one]
          _ = 1 := hb.2
    exact ⟨h, fun d hd => uniq _ d _ hd h⟩

/-- `grp.foundations.inverse-of-product.proof-check-the-candidate`. Each candidate is checked
to be a left inverse, which suffices by `left_inverse_unique`; the case of `n` factors is an
induction that splits off the last factor. -/
theorem inverse_of_product {G : Type*} [Group G] :
    (∀ a : G, (a⁻¹)⁻¹ = a) ∧
    (∀ a b : G, (a * b)⁻¹ = b⁻¹ * a⁻¹) ∧
    (∀ l : List G, l.prod⁻¹ = (l.reverse.map (fun x => x⁻¹)).prod) := by
  have two : ∀ a b : G, (a * b)⁻¹ = b⁻¹ * a⁻¹ := fun a b =>
    (left_inverse_unique (a * b) (b⁻¹ * a⁻¹) (by
      calc b⁻¹ * a⁻¹ * (a * b) = b⁻¹ * (a⁻¹ * a) * b := by simp only [mul_assoc]
        _ = b⁻¹ * b := by rw [inv_mul_cancel, mul_one]
        _ = 1 := inv_mul_cancel b)).symm
  refine ⟨fun a => (left_inverse_unique a⁻¹ a (mul_inv_cancel a)).symm, two, fun l => ?_⟩
  induction l using List.reverseRecOn with
  | nil => exact (left_inverse_unique (1 : G) 1 (mul_one 1)).symm
  | append_singleton l a ih =>
    rw [List.prod_append, List.prod_singleton, two, ih, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.map_cons, List.prod_cons]

end Arche.Lessons.GroupProofs.Foundations.InverseLaws
