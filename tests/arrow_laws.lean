import Arche

open Arche.RoundTrips

-- The three clauses have independent hypotheses. Associativity is a fact
-- about the underlying functions, even if none preserves multiplication.
example {G H K : Type*} [Group G] [Group H] [Group K] (f : G → H) (g : H → K)
    (F : ∀ a b, f (a * b) = f a * f b) (D : ∀ a b, g (a * b) = g a * g b) :
    ∀ a b, (g ∘ f) (a * b) = (g ∘ f) a * (g ∘ f) b :=
  composite f g F D

example {A B C D : Type*} (f : A → B) (g : B → C) (h : C → D) :
    h ∘ (g ∘ f) = (h ∘ g) ∘ f := regroup f g h

example {G H : Type*} [Group G] (f : G → H) :
    (∀ a b : G, id (a * b) = id a * id b) ∧ f ∘ id = f ∧ id ∘ f = f :=
  idle f

-- In the assembled statement every arrow comes with just the product rule.
example {G H K L : Type*} [Group G] [Group H] [Group K] [Group L] :
    (∀ (f : G → H) (g : H → K), (∀ a b, f (a * b) = f a * f b) →
      (∀ a b, g (a * b) = g a * g b) →
      ∀ a b, (g ∘ f) (a * b) = (g ∘ f) a * (g ∘ f) b) ∧
    (∀ (f : G → H) (g : H → K) (h : K → L), (∀ a b, f (a * b) = f a * f b) →
      (∀ a b, g (a * b) = g a * g b) → (∀ a b, h (a * b) = h a * h b) →
      h ∘ (g ∘ f) = (h ∘ g) ∘ f) ∧
    (∀ a b : G, id (a * b) = id a * id b) ∧
    (∀ f : G → H, (∀ a b, f (a * b) = f a * f b) → f ∘ id = f ∧ id ∘ f = f) :=
  laws

#print axioms Arche.RoundTrips.laws
