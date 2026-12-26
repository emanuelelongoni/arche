import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
Pulling a map back copies its fibres: the bijection of one fibre with another, the properties that
follow from it, the number of matching pairs, and the kernels for homomorphisms of groups.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Match.Fibres

universe u v w t

/-- The set `P` of the matching pairs. -/
abbrev Pairs {X : Type u} {Y : Type v} {Z : Type w} (f : X → Z) (g : Y → Z) : Type (max u v) :=
  {t : X × Y // f t.1 = g t.2}

/-- The fibre of `h` over `b`. -/
abbrev Fibre {A : Type u} {B : Type v} (h : A → B) (b : B) : Type u := {a : A // h a = b}

section Sets

variable {X : Type u} {Y : Type v} {Z : Type w} (f : X → Z) (g : Y → Z)

/-- The first projection `p : P → X`. -/
def first (t : Pairs f g) : X := t.1.1

/-- The map `(x, y) ↦ y` from `p⁻¹(x)` to `g⁻¹(f(x))`. -/
def second (x : X) (t : Fibre (first f g) x) : Fibre g (f x) :=
  ⟨t.1.1.2, t.1.2.symm.trans (congrArg f t.2)⟩

/-- Step 1. The elements of `p⁻¹(x)` are the pairs `(x, y)` with `g(y) = f(x)`. -/
theorem second_bijective (x : X) : Function.Bijective (second f g x) := by
  constructor
  · rintro ⟨⟨⟨x₁, y₁⟩, h₁⟩, e₁⟩ ⟨⟨⟨x₂, y₂⟩, h₂⟩, e₂⟩ same
    have hy : y₁ = y₂ := congrArg Subtype.val same
    have hx : x₁ = x₂ := e₁.trans e₂.symm
    subst hy hx
    rfl
  · rintro ⟨y, hy⟩
    exact ⟨⟨⟨(x, y), hy.symm⟩, rfl⟩, rfl⟩

/-- Step 1. The bijection of the two fibres. -/
noncomputable def copy (x : X) : Fibre (first f g) x ≃ Fibre g (f x) :=
  Equiv.ofBijective _ (second_bijective f g x)

end Sets

/-! Step 2. Surjective, injective and bijective maps, read from the fibres. -/

section Reading

variable {A : Type u} {B : Type v} (h : A → B)

theorem surjective_iff : Function.Surjective h ↔ ∀ b, Nonempty (Fibre h b) :=
  ⟨fun s b => (s b).elim fun a e => ⟨a, e⟩, fun s b => (s b).elim fun a => ⟨a.1, a.2⟩⟩

theorem injective_iff : Function.Injective h ↔ ∀ b, Subsingleton (Fibre h b) :=
  ⟨fun i _ => ⟨fun a a' => Subtype.ext (i (a.2.trans a'.2.symm))⟩,
    fun s a a' e => congrArg Subtype.val ((s (h a')).elim ⟨a, e⟩ ⟨a', rfl⟩)⟩

theorem bijective_iff : Function.Bijective h ↔
    ∀ b, Subsingleton (Fibre h b) ∧ Nonempty (Fibre h b) := by
  rw [Function.Bijective, surjective_iff, injective_iff, ← forall_and]

end Reading

/-- Step 3. The number of matching pairs. -/
theorem count {X : Type u} {Y : Type v} {Z : Type w} [Finite X] [Finite Y] [Fintype Z]
    (f : X → Z) (g : Y → Z) :
    Nat.card (Pairs f g) = ∑ z, Nat.card (Fibre f z) * Nat.card (Fibre g z) := by
  classical
  have := Fintype.ofFinite X
  -- The sum over all `x`, by step 1.
  have one : Nat.card (Pairs f g) = ∑ x, Nat.card (Fibre g (f x)) := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (first f g)), Nat.card_sigma]
    exact Finset.sum_congr rfl fun x _ => Nat.card_congr (copy f g x)
  -- The `x` with `f(x) = z` contribute the same number.
  rw [one, ← Finset.sum_fiberwise Finset.univ f]
  refine Finset.sum_congr rfl fun z _ => ?_
  have same : ∀ x ∈ Finset.univ.filter (fun x => f x = z),
      Nat.card (Fibre g (f x)) = Nat.card (Fibre g z) := by
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl same, Finset.sum_const, smul_eq_mul,
    Nat.card_eq_fintype_card (α := Fibre f z), Fintype.card_subtype]

section Groups

variable {X : Type u} {Y : Type v} {Z : Type w} [Group X] [Group Y] [Group Z] (f : X →* Z) (g : Y →* Z)

/-- Step 4. The matching pairs form a subgroup. -/
def subgroup : Subgroup (X × Y) where
  carrier := {t | f t.1 = g t.2}
  one_mem' := (map_one f).trans (map_one g).symm
  mul_mem' {s t} hs ht := by
    change f (s.1 * t.1) = g (s.2 * t.2)
    rw [map_mul, map_mul, show f s.1 = g s.2 from hs, show f t.1 = g t.2 from ht]
  inv_mem' {s} hs := by
    change f s.1⁻¹ = g s.2⁻¹
    rw [map_inv, map_inv, show f s.1 = g s.2 from hs]

/-- The first projection as a homomorphism. -/
def firstHom : subgroup f g →* X where
  toFun t := t.1.1
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Step 4. The map `(e, y) ↦ y` from `ker p` to `ker g`. -/
def kernels : (firstHom f g).ker ≃* g.ker where
  toFun t := ⟨t.1.1.2, by
    have h₁ : t.1.1.1 = 1 := t.2
    have h₂ : f t.1.1.1 = g t.1.1.2 := t.1.2
    rw [MonoidHom.mem_ker, ← h₂, h₁, map_one]⟩
  invFun y := ⟨⟨(1, y.1), show f 1 = g y.1 by rw [map_one, show g y.1 = 1 from y.2]⟩, rfl⟩
  left_inv t := Subtype.ext (Subtype.ext (Prod.ext (show (1 : X) = t.1.1.1 from
    (show t.1.1.1 = 1 from t.2).symm) rfl))
  right_inv _ := rfl
  map_mul' _ _ := rfl

end Groups

/-- **cat.match.fibres.proof.** Parts (a) to (d). In (b) the fibres of `g` may be of any size: if each is
in bijection with a set `N`, so is each fibre of `p`. -/
theorem fibres :
    (∀ {X : Type u} {Y : Type v} {Z : Type w} (f : X → Z) (g : Y → Z),
      -- (a)
      (∀ x : X, Function.Bijective (second f g x) ∧ ∀ t, (second f g x t).1 = t.1.1.2) ∧
      -- (b)
      (Function.Surjective g → Function.Surjective (first f g)) ∧
      (Function.Injective g → Function.Injective (first f g)) ∧
      (Function.Bijective g → Function.Bijective (first f g)) ∧
      (∀ N : Type t, (∀ z, Nonempty (Fibre g z ≃ N)) → ∀ x, Nonempty (Fibre (first f g) x ≃ N)) ∧
      -- (c)
      (∀ [Finite X] [Finite Y] [Fintype Z],
        Nat.card (Pairs f g) = ∑ z, Nat.card (Fibre f z) * Nat.card (Fibre g z))) ∧
    -- (d)
    (∀ {X : Type u} {Y : Type v} {Z : Type w} [Group X] [Group Y] [Group Z] (f : X →* Z) (g : Y →* Z),
      ∃ (P : Subgroup (X × Y)) (p : P →* X), (∀ t, t ∈ P ↔ f t.1 = g t.2) ∧ (∀ t, p t = t.1.1) ∧
        ∃ k : p.ker ≃* g.ker, ∀ t, (k t : Y) = t.1.1.2) := by
  refine ⟨fun f g => ⟨fun x => ⟨second_bijective f g x, fun _ => rfl⟩, fun h => ?_, fun h => ?_,
    fun h => ?_, fun N h x => ?_, count f g⟩,
    fun f g => ⟨subgroup f g, firstHom f g, fun _ => Iff.rfl, fun _ => rfl, kernels f g,
      fun _ => rfl⟩⟩
  · rw [surjective_iff] at h ⊢
    exact fun x => (copy f g x).nonempty_congr.mpr (h (f x))
  · rw [injective_iff] at h ⊢
    exact fun x => (copy f g x).subsingleton_congr.mpr (h (f x))
  · rw [bijective_iff] at h ⊢
    exact fun x => ⟨(copy f g x).subsingleton_congr.mpr (h (f x)).1,
      (copy f g x).nonempty_congr.mpr (h (f x)).2⟩
  · exact (h (f x)).map fun k => (copy f g x).trans k

end Arche.Lessons.Next.N6Match.Fibres
