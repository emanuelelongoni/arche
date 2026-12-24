import Arche.Lessons.Completion.Adic
import Mathlib.RingTheory.Filtration

/-! Completion keeps surjective maps, and over a Noetherian ring short exact sequences of
finitely generated modules. -/

namespace Arche.Lessons.Completion.Exact

open Adic

variable {R : Type*} [CommRing R] {I : Ideal R} {A B C : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

/-- For a surjective map `IⁿC = g(IⁿB)`. -/
theorem lift_mem {g : B →ₗ[R] C} (hg : Function.Surjective g) {n : ℕ} {c : C}
    (hc : c ∈ (I ^ n • ⊤ : Submodule R C)) : ∃ e ∈ (I ^ n • ⊤ : Submodule R B), g e = c := by
  rw [← LinearMap.range_eq_top.2 hg, LinearMap.range_eq_map, ← Submodule.map_smul''] at hc
  exact hc

/-- One step of the construction in step 1. -/
theorem next {g : B →ₗ[R] C} (hg : Function.Surjective g) {c : ℕ → C} (hc : Represents I c)
    (n : ℕ) (b : B) (hb : g b - c n ∈ (I ^ n • ⊤ : Submodule R C)) :
    ∃ b₁ : B, g b₁ - c (n + 1) ∈ (I ^ (n + 1) • ⊤ : Submodule R C) ∧
      b₁ - b ∈ (I ^ n • ⊤ : Submodule R B) := by
  obtain ⟨b', hb'⟩ := hg (c (n + 1))
  have h : g (b' - b) ∈ (I ^ n • ⊤ : Submodule R C) := by
    have := sub_mem (hc n) hb
    rwa [sub_sub_sub_cancel_right, ← hb', ← map_sub] at this
  obtain ⟨e, he, hge⟩ := lift_mem hg h
  -- `b' - b = e + a` with `g a = 0`; take `b' - a`.
  refine ⟨b' - (b' - b - e), ?_, by convert he using 1; abel⟩
  have h0 : g (b' - b - e) = 0 := by rw [map_sub, hge, sub_self]
  rw [map_sub, h0, hb', sub_zero, sub_self]
  exact zero_mem _

/-- Step 1, part (a): a surjective map has a surjective completion. -/
theorem surjective {g : B →ₗ[R] C} (hg : Function.Surjective g) :
    Function.Surjective (AdicCompletion.map I g) := by
  intro x
  obtain ⟨c, hc, rfl⟩ := exists_elt x
  choose! f hf1 hf2 using next (I := I) hg hc
  let b : ℕ → B := fun n => Nat.rec 0 (fun n b => f n b) n
  have hb : ∀ n, g (b n) - c n ∈ (I ^ n • ⊤ : Submodule R C) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => exact hf1 n _ ih
  have hr : Represents I b := fun n => hf2 n _ (hb n)
  exact ⟨elt b hr, by rw [map_elt]; exact elt_eq_iff.2 hb⟩

/-- The lemma of Artin and Rees for an injective map `f : A → B`: elements of `A` that are deep
in `B` are deep in `A`, up to `d` steps. -/
theorem depth [IsNoetherianRing R] [Module.Finite R B] {f : A →ₗ[R] B}
    (hf : Function.Injective f) : ∃ d, ∀ n, d ≤ n → ∀ a : A,
      f a ∈ (I ^ n • ⊤ : Submodule R B) → a ∈ (I ^ (n - d) • ⊤ : Submodule R A) := by
  obtain ⟨d, hd⟩ := Ideal.exists_pow_inf_eq_pow_smul I (LinearMap.range f)
  refine ⟨d, fun n hn a ha => ?_⟩
  have h1 : f a ∈ I ^ (n - d) • (I ^ d • ⊤ ⊓ LinearMap.range f) := by
    rw [← hd n hn]; exact ⟨ha, a, rfl⟩
  have h2 : f a ∈ Submodule.map f (I ^ (n - d) • ⊤) := by
    rw [Submodule.map_smul'', ← LinearMap.range_eq_map]
    exact Submodule.smul_mono le_rfl inf_le_right h1
  obtain ⟨a', ha', h⟩ := h2
  rwa [← hf h]

/-- Step 2: the completed inclusion is injective. -/
theorem injective [IsNoetherianRing R] [Module.Finite R B] {f : A →ₗ[R] B}
    (hf : Function.Injective f) : Function.Injective (AdicCompletion.map I f) := by
  obtain ⟨d, hd⟩ := depth (I := I) hf
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, ha, rfl⟩ := exists_elt x
  rw [map_elt, elt_eq_zero_iff] at hx
  refine elt_eq_zero_iff.2 fun n => ?_
  have h1 := hd (n + d) (Nat.le_add_left _ _) _ (hx (n + d))
  rw [Nat.add_sub_cancel] at h1
  have := sub_mem h1 (ha.far (Nat.le_add_right n d))
  rwa [sub_sub_cancel] at this

/-- Step 3: the completed sequence is exact in the middle. -/
theorem middle [IsNoetherianRing R] [Module.Finite R B] {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Exact (AdicCompletion.map I f) (AdicCompletion.map I g) := by
  obtain ⟨d, hd⟩ := depth (I := I) hf
  intro x
  constructor
  · intro hx
    obtain ⟨b, hb, rfl⟩ := exists_elt x
    rw [map_elt, elt_eq_zero_iff] at hx
    -- `bₙ = f(aₙ) + eₙ` with `eₙ ∈ IⁿB`.
    have split : ∀ n, ∃ a : A, b n - f a ∈ (I ^ n • ⊤ : Submodule R B) := by
      intro n
      obtain ⟨e, he, hge⟩ := lift_mem hg (hx n)
      obtain ⟨a, ha⟩ := (hfg (b n - e)).1 (by rw [map_sub, hge, sub_self])
      exact ⟨a, by rw [ha, sub_sub_cancel]; exact he⟩
    choose a ha using split
    have hrep : Represents I fun n => a (n + d) := by
      intro n
      have h1 : f (a (n + d + 1) - a (n + d)) ∈ (I ^ (n + d) • ⊤ : Submodule R B) := by
        have := sub_mem (add_mem (hb (n + d)) (ha (n + d)))
          (pow_anti (n + d).le_succ (ha (n + d + 1)))
        rw [map_sub]
        convert this using 1
        abel
      have h2 := hd (n + d) (Nat.le_add_left _ _) _ h1
      rw [Nat.add_sub_cancel] at h2
      have e : n + 1 + d = n + d + 1 := by omega
      change a (n + 1 + d) - a (n + d) ∈ _
      rwa [e]
    refine ⟨elt _ hrep, ?_⟩
    rw [map_elt, elt_eq_iff]
    intro n
    have := sub_mem (hb.far (Nat.le_add_right n d)) (pow_anti (Nat.le_add_right n d) (ha (n + d)))
    convert this using 1
    abel
  · rintro ⟨y, rfl⟩
    obtain ⟨a, ha, rfl⟩ := exists_elt y
    rw [map_elt, map_elt, elt_eq_zero_iff]
    intro n
    rw [(hfg _).2 ⟨a n, rfl⟩]
    exact zero_mem _

/-- ring.completion.exact.proof. (a) A surjective map has a surjective completion, for every ring
and every ideal. (b) Over a Noetherian ring the completion of a short exact sequence with a
finitely generated middle term is exact. -/
theorem certificate (R : Type*) [CommRing R] (I : Ideal R) (A B C : Type*)
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] :
    (∀ g : B →ₗ[R] C, Function.Surjective g → Function.Surjective (AdicCompletion.map I g)) ∧
    (IsNoetherianRing R → Module.Finite R B → ∀ (f : A →ₗ[R] B) (g : B →ₗ[R] C),
      Function.Injective f → Function.Exact f g → Function.Surjective g →
      Function.Injective (AdicCompletion.map I f) ∧
      Function.Exact (AdicCompletion.map I f) (AdicCompletion.map I g) ∧
      Function.Surjective (AdicCompletion.map I g)) :=
  ⟨fun _ hg => surjective hg, fun _ _ _ _ hf hfg hg =>
    ⟨injective hf, middle hf hfg hg, surjective hg⟩⟩

end Arche.Lessons.Completion.Exact
