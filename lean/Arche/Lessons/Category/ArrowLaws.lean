import Arche.Lessons.Category.RoundTrips

namespace Arche.RoundTrips

/-- Smith, Theorem 2. Only closure needs the product rules for the given
maps. Each identity is itself an arrow by the first component of idle. -/
theorem laws {G H K L : Type*} [Group G] [Group H] [Group K] [Group L] :
    (∀ (f : G → H) (g : H → K), (∀ a b, f (a * b) = f a * f b) →
      (∀ a b, g (a * b) = g a * g b) →
      ∀ a b, (g ∘ f) (a * b) = (g ∘ f) a * (g ∘ f) b) ∧
    (∀ (f : G → H) (g : H → K) (h : K → L), (∀ a b, f (a * b) = f a * f b) →
      (∀ a b, g (a * b) = g a * g b) → (∀ a b, h (a * b) = h a * h b) →
      h ∘ (g ∘ f) = (h ∘ g) ∘ f) ∧
    (∀ a b : G, id (a * b) = id a * id b) ∧
    (∀ f : G → H, (∀ a b, f (a * b) = f a * f b) → f ∘ id = f ∧ id ∘ f = f) :=
  ⟨fun f g F D => composite f g F D,
   fun f g h _ _ _ => regroup f g h,
   (idle (@id G)).1, fun f _ => (idle f).2⟩

end Arche.RoundTrips
