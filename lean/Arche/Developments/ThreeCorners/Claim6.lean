import Arche.Developments.OnceForAll.Claim5
import Arche.Lessons.First.W2Structures.Products
import Mathlib.Logic.Relation

set_option autoImplicit false

namespace Arche.Developments.ThreeCorners.Claim6
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Products
open Arche.Lessons.First.W2Structures.OneClass (GroupOps rel_mul)
open Arche.Lessons.First.W2Structures.Signatures (groupAlg ringAlg moduleAlg)
open Arche.Developments.OnceForAll.Claim5 (sameCoset sameCoset_rel)
universe s u v

/-!
Certificate for the claim `m6` of `dev.alg.structures.two-factors.three-corners`, stated in the
section "Is it enough that one can get everywhere?". `GroupOps A` says that `A` is a group whose
product, inverse and neutral element are among the keys of the algebra `A`; there may be any further
keys. `classes α β` is the map `a ↦ ([a]_α, [a]_β)`, and `groupAlg G` is the group `G` with the keys
product, inverse and neutral element.
-/

section
variable {σ : Signature.{s}} {A : Alg.{s,u} σ} [Group A]

/-- Three corners give the fourth: `a b⁻¹ c` is in the row of `c` and in the column of `a`. -/
theorem fourth (hA : GroupOps A) (α β : Cong A) {a b c : A} (h : α.rel a b) (k : β.rel b c) :
    α.rel (a * b⁻¹ * c) c ∧ β.rel (a * b⁻¹ * c) a := by
  constructor
  · -- exchange `a` for `b`
    have := rel_mul hA α (rel_mul hA α h (α.equiv.refl b⁻¹)) (α.equiv.refl c)
    rwa [mul_inv_cancel, one_mul] at this
  · -- exchange `c` for `b`
    have := rel_mul hA β (β.equiv.refl (a * b⁻¹)) (β.equiv.symm k)
    rwa [inv_mul_cancel_right] at this

/-- Two steps can be exchanged. -/
theorem permute (hA : GroupOps A) (α β : Cong A) (a c : A) :
    (∃ b, α.rel a b ∧ β.rel b c) ↔ ∃ b, β.rel a b ∧ α.rel b c := by
  constructor
  · rintro ⟨b, h, k⟩
    obtain ⟨h', k'⟩ := fourth hA α β h k
    exact ⟨_, β.equiv.symm k', h'⟩
  · rintro ⟨b, h, k⟩
    obtain ⟨h', k'⟩ := fourth hA β α h k
    exact ⟨_, α.equiv.symm k', h'⟩

/-- Every zigzag has a short cut. -/
theorem short_cut (hA : GroupOps A) (α β : Cong A) {a c : A}
    (h : Relation.ReflTransGen (fun x y => α.rel x y ∨ β.rel x y) a c) :
    ∃ b, α.rel a b ∧ β.rel b c := by
  induction h with
  | refl => exact ⟨a, α.equiv.refl a, β.equiv.refl a⟩
  | @tail y z _ step ih =>
    obtain ⟨b, h, k⟩ := ih
    rcases step with t | t
    · -- the last step is one along a row: exchange it with the step before
      obtain ⟨d, h', k'⟩ := (permute hA α β b z).2 ⟨y, k, t⟩
      exact ⟨d, α.equiv.trans h h', k'⟩
    · exact ⟨b, h, β.equiv.trans k t⟩

end

/-- The group `G`, on the set of the algebra `groupAlg G`. -/
instance groupOn (G : Type u) [Group G] : Group (groupAlg G) := inferInstanceAs (Group G)

/-- The keys of a group are those of a group. -/
theorem group_ops (G : Type u) [Group G] : GroupOps (groupAlg G) :=
  ⟨⟨.mul, rfl, fun _ => rfl⟩, ⟨.inv, rfl, fun _ => rfl⟩, ⟨.one, rfl, fun _ => rfl⟩⟩

/-- An abelian group that is written with `+`, as a group. -/
abbrev plusGroup (M : Type u) [AddCommGroup M] : Group M := inferInstanceAs (Group (Multiplicative M))

theorem ring_ops (R : Type u) [Ring R] : @GroupOps _ (ringAlg R) (plusGroup R) :=
  letI : Group (ringAlg R) := plusGroup R
  ⟨⟨.add, rfl, fun _ => rfl⟩, ⟨.neg, rfl, fun _ => rfl⟩, ⟨.zero, rfl, fun _ => rfl⟩⟩

theorem module_ops (K : Type v) (V : Type u) [Ring K] [AddCommGroup V] [Module K V] :
    @GroupOps _ (moduleAlg K V) (plusGroup V) :=
  letI : Group (moduleAlg K V) := plusGroup V
  ⟨⟨.add, rfl, fun _ => rfl⟩, ⟨.neg, rfl, fun _ => rfl⟩, ⟨.zero, rfl, fun _ => rfl⟩⟩

section
variable {G : Type u} [Group G] (N M : Subgroup G) [N.Normal] [M.Normal]

theorem coset_iff (a b : G) : (sameCoset N).rel a b ↔ ∃ n ∈ N, b = a * n :=
  (sameCoset_rel N a b).trans ⟨fun h => ⟨a⁻¹ * b, h, (mul_inv_cancel_left a b).symm⟩, by
    rintro ⟨n, hn, rfl⟩
    rwa [inv_mul_cancel_left]⟩

/-- No double places means that `N` and `M` share only the neutral element. -/
theorem no_doubles :
    Function.Injective (classes (sameCoset N) (sameCoset M)) ↔ (N : Set G) ∩ M = {1} := by
  rw [classes_injective]
  constructor
  · intro h
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨N.one_mem, M.one_mem⟩, fun x hx => ?_⟩
    refine ((h (1 : G) x).1 ⟨(sameCoset_rel N 1 x).2 ?_, (sameCoset_rel M 1 x).2 ?_⟩).symm
    · rw [inv_one, one_mul]
      exact hx.1
    · rw [inv_one, one_mul]
      exact hx.2
  · intro h (a : G) (b : G)
    refine ⟨fun r => ?_, ?_⟩
    · have : a⁻¹ * b ∈ (N : Set G) ∩ M := ⟨(sameCoset_rel N a b).1 r.1, (sameCoset_rel M a b).1 r.2⟩
      rw [h] at this
      exact inv_mul_eq_one.1 this
    · rintro rfl
      exact ⟨(sameCoset N).equiv.refl _, (sameCoset M).equiv.refl _⟩

/-- No empty places means that every element is a product `n m`. -/
theorem no_gaps :
    Function.Surjective (classes (sameCoset N) (sameCoset M)) ↔
      ∀ g : G, ∃ n ∈ N, ∃ m ∈ M, g = n * m := by
  rw [classes_surjective]
  constructor
  · intro h g
    obtain ⟨b, h1, h2⟩ := h (1 : G) g
    obtain ⟨n, hn, e⟩ := (coset_iff N 1 b).1 h1
    obtain ⟨m, hm, e'⟩ := (coset_iff M b g).1 h2
    exact ⟨n, hn, m, hm, by rw [e', e, one_mul]⟩
  · intro h (a : G) (c : G)
    obtain ⟨n, hn, m, hm, e⟩ := h (a⁻¹ * c)
    refine ⟨(a * n : G), (coset_iff N a _).2 ⟨n, hn, rfl⟩, (coset_iff M _ c).2 ⟨m, hm, ?_⟩⟩
    rw [mul_assoc, ← e, mul_inv_cancel_left]

/-- Under both conditions `g ↦ (g N, g M)` is an isomorphism of groups. -/
theorem group_iso (h : (N : Set G) ∩ M = {1}) (k : ∀ g : G, ∃ n ∈ N, ∃ m ∈ M, g = n * m) :
    ∃ e : G ≃* (G ⧸ N) × (G ⧸ M), ∀ g : G, e g = (QuotientGroup.mk g, QuotientGroup.mk g) := by
  let f : G →* (G ⧸ N) × (G ⧸ M) := (QuotientGroup.mk' N).prod (QuotientGroup.mk' M)
  refine ⟨MulEquiv.ofBijective f ⟨fun a b e => ?_, ?_⟩, fun _ => rfl⟩
  · exact (no_doubles N M).2 h ((classes_eq (sameCoset N) (sameCoset M) a b).2
      ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)
  · rintro ⟨⟨a⟩, ⟨c⟩⟩
    obtain ⟨b, h1, h2⟩ := (classes_surjective _ _).1 ((no_gaps N M).2 k) a c
    exact ⟨b, Prod.ext (Eq.symm h1) h2⟩

end

/-- The claim `m6`. -/
theorem certificate :
    -- let `A` be an algebra with a group among its operations, and `α`, `β` congruences on `A`
    (∀ (σ : Signature.{s}) (A : Alg.{s,u} σ) [Group A], GroupOps A → ∀ α β : Cong A,
      -- if `a α b β c`, then `d = a b⁻¹ c` satisfies `d α c` and `d β a`
      (∀ a b c : A, α.rel a b → β.rel b c →
        α.rel (a * b⁻¹ * c) c ∧ β.rel (a * b⁻¹ * c) a) ∧
      -- so `α ∘ β = β ∘ α`
      (∀ a c, (∃ b, α.rel a b ∧ β.rel b c) ↔ ∃ b, β.rel a b ∧ α.rel b c) ∧
      -- if `x β y α z β w`, there is a `u` with `x α u β w`
      (∀ x y z w, β.rel x y → α.rel y z → β.rel z w → ∃ u, α.rel x u ∧ β.rel u w) ∧
      -- any two elements joined by a finite sequence of steps are joined by one step of each
      (∀ a c, Relation.ReflTransGen (fun x y => α.rel x y ∨ β.rel x y) a c →
        ∃ b, α.rel a b ∧ β.rel b c) ∧
      -- if any two elements are joined by such a sequence, then `α ∘ β` relates any two elements,
      -- and `a ↦ ([a]_α, [a]_β)` is onto; if moreover `α ∩ β` is equality, it is an isomorphism
      ((∀ a c, Relation.ReflTransGen (fun x y => α.rel x y ∨ β.rel x y) a c) →
        (∀ a c, ∃ b, α.rel a b ∧ β.rel b c) ∧ Function.Surjective (classes α β) ∧
        ((∀ a b, α.rel a b ∧ β.rel a b ↔ a = b) → IsIso (classes α β)))) ∧
    -- groups, rings and vector spaces (even modules) are such algebras, the last two with `+`
    (∀ (G : Type u) [Group G], GroupOps (groupAlg G)) ∧
    (∀ (R : Type u) [Ring R], ∃ g : Group (ringAlg R),
      (∀ a b : R, g.mul a b = (a + b : R)) ∧ @GroupOps _ (ringAlg R) g) ∧
    (∀ (K : Type v) (V : Type u) [Ring K] [AddCommGroup V] [Module K V],
      ∃ g : Group (moduleAlg K V), (∀ a b : V, g.mul a b = (a + b : V)) ∧
        @GroupOps _ (moduleAlg K V) g) ∧
    -- let `N` and `M` be normal subgroups of a group `G`, and `α`, `β` the congruences "same coset"
    ∀ (G : Type u) [Group G] (N M : Subgroup G) [N.Normal] [M.Normal],
      ∃ α β : Cong (groupAlg G),
        (∀ a b : G, α.rel a b ↔ ∃ n ∈ N, b = a * n) ∧ (∀ a b : G, β.rel a b ↔ ∃ m ∈ M, b = a * m) ∧
        -- no double places means `N ∩ M = {e}`, no empty places means that every element is some `n m`
        (Function.Injective (classes α β) ↔ (N : Set G) ∩ M = {1}) ∧
        (Function.Surjective (classes α β) ↔ ∀ g : G, ∃ n ∈ N, ∃ m ∈ M, g = n * m) ∧
        -- under both conditions `G ≅ G/N × G/M`, by `g ↦ (g N, g M)`
        ((N : Set G) ∩ M = {1} → (∀ g : G, ∃ n ∈ N, ∃ m ∈ M, g = n * m) →
          ∃ e : G ≃* (G ⧸ N) × (G ⧸ M), ∀ g : G, e g = (QuotientGroup.mk g, QuotientGroup.mk g)) := by
  refine ⟨fun σ A _ hA α β => ⟨fun a b c => fourth hA α β, permute hA α β, ?_,
    fun a c => short_cut hA α β, fun h => ?_⟩, group_ops,
    fun R _ => ⟨plusGroup R, fun _ _ => rfl, ring_ops R⟩,
    fun K V _ _ _ => ⟨plusGroup V, fun _ _ => rfl, module_ops K V⟩,
    fun G _ N M _ _ => ⟨sameCoset N, sameCoset M, coset_iff N, coset_iff M, no_doubles N M,
      no_gaps N M, group_iso N M⟩⟩
  · intro x y z w h k l
    obtain ⟨u, hu, hu'⟩ := (permute hA α β x z).2 ⟨y, h, k⟩
    exact ⟨u, hu, β.equiv.trans hu' l⟩
  · have way := fun a c => short_cut hA α β (h a c)
    have onto := (classes_surjective α β).2 way
    exact ⟨way, onto, fun meet => (isIso_iff _).2 ⟨(classes_injective α β).2 meet, onto⟩⟩

end Arche.Developments.ThreeCorners.Claim6
