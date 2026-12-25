import Arche.Drills.Claims.OneIsomorphism
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.CategoryTheory.Category.Preorder

/-!
Certificates for the fixed drills of `cat.quotients.initial-iso`.

The definitions are those of the claims of the same page: `IsInit` in any category, and
`IsInitialSystem`, `IsInitialRing` and `IsSystemMap` written out with maps. The group `ℤ` is
`Multiplicative ℤ` where a group is written with a product.
-/

set_option autoImplicit false

open CategoryTheory

universe u v w

namespace Arche.Drills.Items.OneIsomorphism

open Arche.Drills.Claims.OneIsomorphism

/-- Drill `cat.quotients.initial-iso/which-are-initial`. A set with one element is not initial: it has
two maps to a set with two elements. The ring `ℤ/6` is not: it has no homomorphism to `ℤ`. The empty subset of `ℝ` and the group with one
element are initial. The group `ℤ` is not: it has the two different homomorphisms `n ↦ n` and
`n ↦ 2 n` to itself. -/
theorem which_are_initial :
    (∀ X : Type u, Nat.card X = 1 → ¬ IsInit X ∧
      ∀ Y : Type v, Nat.card Y = 2 → Nat.card (X → Y) = 2) ∧
    (IsEmpty (ZMod 6 →+* ℤ) ∧ ¬ IsInitialRing.{0, 0} (ZMod 6)) ∧
    (IsInit (∅ : Set ℝ) ∧ ∀ A B : Set ℝ, Nonempty (A ⟶ B) ↔ A ⊆ B) ∧
    (∀ E : GrpCat.{u}, Nat.card E = 1 → IsInit E) ∧
    (¬ IsInit (GrpCat.of (Multiplicative ℤ)) ∧
      ∃ f g : ℤ →+ ℤ, (∀ n, f n = n) ∧ (∀ n, g n = 2 * n) ∧ f ≠ g) := by
  have six : IsEmpty (ZMod 6 →+* ℤ) := ⟨fun f => by
    have h : f 6 = 0 := by rw [show (6 : ZMod 6) = 0 by decide, map_zero]
    rw [map_ofNat] at h
    norm_num at h⟩
  refine ⟨fun X hX => ⟨fun h => ?_, fun Y hY => ?_⟩,
    ⟨six, fun h => six.elim (h ℤ).choose⟩,
    ⟨fun X => ⟨homOfLE (Set.empty_subset X), fun g => Subsingleton.elim _ _⟩,
      fun A B => ⟨fun ⟨f⟩ => leOfHom f, fun h => ⟨homOfLE h⟩⟩⟩, fun E hE G => ?_, fun h => ?_,
    AddMonoidHom.id ℤ, AddMonoidHom.mulLeft 2, fun _ => rfl, fun _ => rfl, fun h => ?_⟩
  · obtain ⟨-, ⟨x⟩⟩ := Nat.card_eq_one_iff_unique.1 hX
    obtain ⟨f, one⟩ := h (ULift.{u} Bool)
    have := ConcreteCategory.congr_hom
      ((one (↾fun _ => ⟨true⟩)).trans (one (↾fun _ => ⟨false⟩)).symm) x
    exact Bool.noConfusion (congrArg ULift.down this)
  · have := Nat.finite_of_card_ne_zero (α := X) (by omega)
    rw [Nat.card_fun, hX, hY, pow_one]
  · have := (Nat.card_eq_one_iff_unique.1 hE).1
    refine ⟨GrpCat.ofHom 1, fun g => ?_⟩
    ext e
    rw [Subsingleton.elim e 1, map_one, map_one]
  · obtain ⟨f, one⟩ := h (GrpCat.of (Multiplicative ℤ))
    have := ConcreteCategory.congr_hom ((one (𝟙 _)).trans (one (GrpCat.ofHom 1)).symm) (num 1)
    have : num 1 = num 0 := this
    exact absurd (Multiplicative.ofAdd.injective this) one_ne_zero
  · have : (1 : ℤ) = 2 * 1 := DFunLike.congr_fun h 1
    omega

/-- Drill `cat.quotients.initial-iso/count-arrows`: 6, 1, 1, 5. A homomorphism from the group `ℤ` is
given by the image of `1`, which can be any element. -/
theorem count_arrows :
    (∀ (G : Type u) [Group G], Function.Bijective (fun f : Multiplicative ℤ →* G => f (num 1)) ∧
      (Nat.card G = 6 → Nat.card (Multiplicative ℤ →* G) = 6)) ∧
    Nat.card (ℤ →+* ZMod 6) = 1 ∧
    (∀ (E : Type u) (Y : Type v), IsEmpty E → Nat.card Y = 5 → Nat.card (E → Y) = 1) ∧
    (∀ (X : Type u) (Y : Type v), Nat.card X = 1 → Nat.card Y = 5 → Nat.card (X → Y) = 5) := by
  have bij : ∀ (G : Type u) [Group G],
      Function.Bijective (fun f : Multiplicative ℤ →* G => f (num 1)) := fun G _ =>
    (Function.bijective_iff_existsUnique _).2 fun g => int_initial G g
  refine ⟨fun G _ => ⟨bij G, fun h => by rw [Nat.card_congr (Equiv.ofBijective _ (bij G)), h]⟩,
    ?_, fun E Y _ _ => ?_, fun X Y hX hY => ?_⟩
  · exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨Int.castRingHom _⟩⟩
  · exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨isEmptyElim⟩⟩
  · have := Nat.finite_of_card_ne_zero (α := X) (by omega)
    rw [Nat.card_fun, hX, hY, pow_one]

/-- Drill `cat.quotients.initial-iso/one-arrow-back`: no. Among groups the group `E` with one element is
initial and every group has exactly one arrow to it, but no group with two different elements is
initial, and there are such groups. -/
theorem one_arrow_back :
    (∀ E : GrpCat.{u}, Nat.card E = 1 → IsInit E ∧
      ∀ Q : GrpCat.{u}, ∃ f : Q ⟶ E, ∀ g : Q ⟶ E, g = f) ∧
    (∀ Q : GrpCat.{u}, Nontrivial Q → ¬ IsInit Q) ∧
    (∃ E : GrpCat.{u}, Nat.card E = 1) ∧ ∃ Q : GrpCat.{u}, Nontrivial Q := by
  refine ⟨fun E hE => ⟨which_are_initial.{u, 0}.2.2.2.1 E hE, fun Q => ?_⟩, fun Q _ h => ?_,
    ⟨GrpCat.of PUnit, by simp⟩,
    ⟨GrpCat.of (ULift (Multiplicative ℤ)), inferInstanceAs (Nontrivial (ULift _))⟩⟩
  · have := (Nat.card_eq_one_iff_unique.1 hE).1
    refine ⟨GrpCat.ofHom 1, fun g => ?_⟩
    ext e
    exact Subsingleton.elim _ _
  · obtain ⟨x, hx⟩ := exists_ne (1 : Q)
    obtain ⟨f, one⟩ := h Q
    exact hx (ConcreteCategory.congr_hom ((one (𝟙 _)).trans (one (GrpCat.ofHom 1)).symm) x)

/-- Drill `cat.quotients.initial-iso/nothing-to-check`. If `R` is initial among rings with `1`, every
homomorphism `f : ℤ → R` with `1 ↦ 1` is an isomorphism, with nothing more assumed: it is one to one
and onto, there is a homomorphism `R → ℤ`, and it is the inverse. There is only one such `f`. -/
theorem nothing_to_check (R : Type u) [Ring R] (h : IsInitialRing.{u, u} R) (f : ℤ →+* R) :
    (∃ e : ℤ ≃+* R, ∀ n, e n = f n) ∧ Function.Bijective f ∧ (∀ g : ℤ →+* R, g = f) ∧
      ∃ v : R →+* ℤ, v.comp f = RingHom.id ℤ ∧ f.comp v = RingHom.id R := by
  obtain ⟨g, -⟩ := h (ULift.{u} ℤ)
  let v : R →+* ℤ := (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).toRingHom.comp g
  have h1 : v.comp f = RingHom.id ℤ := Subsingleton.elim _ _
  have h2 : f.comp v = RingHom.id R := by
    obtain ⟨_, one⟩ := h R
    exact (one _).trans (one _).symm
  let e : ℤ ≃+* R := RingEquiv.ofRingHom f v h2 h1
  exact ⟨⟨e, fun _ => rfl⟩, e.bijective, fun g => Subsingleton.elim _ _, v, h1, h2⟩

/-- Drill `cat.quotients.initial-iso/at-least-one`. The arrows of the first line exist in every
category, and the second line composes them. The third does not follow, and the claim is false: among
the non-empty sets each has a map to each, but if `P` has two different elements and `Q` one, `v ∘ u`
is never the identity of `P`, and `P` and `Q` are not in bijection. -/
theorem at_least_one :
    (∀ (C : Type u) [Category.{v} C] (P Q : C), (∀ X, Nonempty (P ⟶ X)) → (∀ X, Nonempty (Q ⟶ X)) →
      Nonempty (P ⟶ Q) ∧ Nonempty (Q ⟶ P)) ∧
    (∀ X Y : Type u, Nonempty X → Nonempty Y → Nonempty (X → Y)) ∧
    (∀ P Q : Type u, Nontrivial P → Nat.card Q = 1 →
      (∀ (u : P → Q) (v : Q → P), v ∘ u ≠ id) ∧ IsEmpty (P ≃ Q)) ∧
    ∃ P Q : Type u, Nontrivial P ∧ Nat.card Q = 1 := by
  have key : ∀ P Q : Type u, Nontrivial P → Nat.card Q = 1 →
      ∀ (u : P → Q) (v : Q → P), v ∘ u ≠ id := fun P Q _ hQ u v h => by
    have := (Nat.card_eq_one_iff_unique.1 hQ).1
    obtain ⟨x, y, hxy⟩ := exists_pair_ne P
    refine hxy ((congrFun h x).symm.trans (Eq.trans ?_ (congrFun h y)))
    exact congrArg v (Subsingleton.elim _ _)
  refine ⟨fun C _ P Q hP hQ => ⟨hP Q, hQ P⟩, fun X Y _ ⟨y⟩ => ⟨fun _ => y⟩, fun P Q hP hQ =>
    ⟨key P Q hP hQ, ⟨fun e => key P Q hP hQ e e.symm (funext e.symm_apply_apply)⟩⟩,
    ULift Bool, PUnit, inferInstance, by simp⟩

/-- Drill `cat.quotients.initial-iso/count-isomorphisms`: 6, 2, 1, 1. An isomorphism from the group `ℤ`
to itself sends `1` to `1` or to `-1`, and is `n ↦ n` in the first case and `n ↦ -n` in the second. -/
theorem count_isomorphisms :
    (∀ (X : Type u) (Y : Type v), Nat.card X = 3 → Nat.card Y = 3 → Nat.card (X ≃ Y) = 6) ∧
    (Nat.card (ℤ ≃+ ℤ) = 2 ∧ ∀ f : ℤ ≃+ ℤ, f 1 = 1 ∨ f 1 = -1) ∧
    (Nat.card {f : ℤ ≃+ ℤ // f 1 = 1} = 1 ∧ ∀ f : ℤ ≃+ ℤ, f 1 = 1 ↔ ∀ n, f n = n) ∧
    (Nat.card {f : ℤ ≃+ ℤ // f 1 = -1} = 1 ∧ ∀ f : ℤ ≃+ ℤ, f 1 = -1 ↔ ∀ n, f n = -n) := by
  obtain ⟨-, -, -, -, aut, two⟩ := chosen_element.{0}
  have pos : ∀ f : ℤ ≃+ ℤ, f 1 = 1 ↔ ∀ n, f n = n := fun f =>
    ⟨fun h => (aut f).resolve_right fun k => by have := k 1; omega, fun h => h 1⟩
  have neg : ∀ f : ℤ ≃+ ℤ, f 1 = -1 ↔ ∀ n, f n = -n := fun f =>
    ⟨fun h => (aut f).resolve_left fun k => by have := k 1; omega, fun h => h 1⟩
  refine ⟨apples, ⟨two, fun f => (aut f).imp (fun h => h 1) fun h => h 1⟩, ⟨?_, pos⟩, ?_, neg⟩
  · refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun f g => ?_⟩, ⟨AddEquiv.refl ℤ, rfl⟩⟩
    exact Subtype.ext (AddEquiv.ext fun n => by rw [(pos _).1 f.2, (pos _).1 g.2])
  · refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun f g => ?_⟩, ⟨AddEquiv.neg ℤ, rfl⟩⟩
    exact Subtype.ext (AddEquiv.ext fun n => by rw [(neg _).1 f.2, (neg _).1 g.2])

/-- A system on which counting from the first element meets every element exactly once is initial. -/
theorem initial_of_bijective {X : Type u} (x₀ : X) (s : X → X)
    (h : Function.Bijective fun n : ℕ => s^[n] x₀) : IsInitialSystem.{u, w} x₀ s := by
  intro Y y₀ t
  let e : ℕ ≃ X := Equiv.ofBijective _ h
  have e0 : e.symm x₀ = 0 := (Equiv.symm_apply_eq e).2 rfl
  have es : ∀ x, e.symm (s x) = e.symm x + 1 := fun x => by
    rw [Equiv.symm_apply_eq]
    change s x = s^[e.symm x + 1] x₀
    rw [Function.iterate_succ_apply']
    exact congrArg s (e.apply_symm_apply x).symm
  refine ⟨fun x => t^[e.symm x] y₀, ⟨by simp [e0], fun x => ?_⟩, fun f hf => ?_⟩
  · simp only [es, Function.iterate_succ_apply']
  · have := (counting y₀ t (f ∘ e)).1 ⟨hf.1, fun n => by
      change f (s^[n + 1] x₀) = t (f (s^[n] x₀))
      rw [Function.iterate_succ_apply', hf.2]⟩
    funext x
    rw [← congrFun this (e.symm x)]
    simp

/-- Drill `cat.quotients.initial-iso/which-count`. Options 0 and 3 are initial. In option 1 the number
`1` is never reached from `0`, and it can be sent to any element of any system. Options 2 and 4 have no
arrow to the counting numbers. -/
theorem which_count :
    -- 1, 2, 3, ...
    IsInitialSystem.{0, w} (X := {n : ℕ // 1 ≤ n}) ⟨1, le_rfl⟩
      (fun n => ⟨n.1 + 1, Nat.le_add_left 1 n.1⟩) ∧
    -- 0, 1, 2, ... with steps of two
    (¬ IsInitialSystem.{0, 0} (0 : ℕ) (fun n => n + 2) ∧ (∀ k, (fun n => n + 2)^[k] 0 ≠ 1) ∧
      ∀ (Y : Type w) (y₀ : Y) (t : Y → Y) (y : Y),
        ∃ f : ℕ → Y, IsSystemMap 0 (fun n => n + 2) y₀ t f ∧ f 1 = y) ∧
    -- all integers
    (¬ IsInitialSystem.{0, 0} (0 : ℤ) (fun n => n + 1) ∧
      ¬ ∃ f : ℤ → ℕ, IsSystemMap 0 (fun n => n + 1) 0 (fun n => n + 1) f) ∧
    -- 1, 2, 4, 8, ...
    IsInitialSystem.{0, w} (X := {n : ℕ // ∃ k, n = 2 ^ k}) ⟨1, 0, rfl⟩
      (fun n => ⟨2 * n.1, n.2.imp' (· + 1) fun k hk => by rw [hk, pow_succ']⟩) ∧
    -- only 0
    (¬ IsInitialSystem.{0, 0} (X := {n : ℕ // n = 0}) ⟨0, rfl⟩ (fun n => n) ∧
      ¬ ∃ f : {n : ℕ // n = 0} → ℕ, IsSystemMap ⟨0, rfl⟩ (fun n => n) 0 (fun n => n + 1) f) := by
  have two : ∀ (Y : Type w) (y₀ : Y) (t : Y → Y) (y : Y),
      ∃ f : ℕ → Y, IsSystemMap 0 (fun n => n + 2) y₀ t f ∧ f 1 = y := fun Y y₀ t y =>
    ⟨fun n => t^[n / 2] (if n % 2 = 0 then y₀ else y), ⟨rfl, fun n => by
      simp only [Nat.add_mod_right, Nat.add_div_right n two_pos, Function.iterate_succ_apply']⟩, rfl⟩
  have ints : ¬ ∃ f : ℤ → ℕ, IsSystemMap 0 (fun n => n + 1) 0 (fun n => n + 1) f := by
    rintro ⟨f, h0, h⟩
    have := h (-1)
    simp [h0] at this
  have only : ¬ ∃ f : {n : ℕ // n = 0} → ℕ,
      IsSystemMap ⟨0, rfl⟩ (fun n => n) 0 (fun n => n + 1) f := by
    rintro ⟨f, h0, h⟩
    exact (Nat.succ_ne_self _).symm (h ⟨0, rfl⟩)
  refine ⟨initial_of_bijective _ _ ?_, ⟨fun h => ?_, fun k => ?_, two⟩,
    ⟨fun h => ints (h ℕ 0 _).exists, ints⟩, initial_of_bijective _ _ ?_,
    fun h => only (h ℕ 0 _).exists, only⟩
  · have key : ∀ n : ℕ, ((fun n : {n : ℕ // 1 ≤ n} => (⟨n.1 + 1, Nat.le_add_left 1 n.1⟩ :
        {n : ℕ // 1 ≤ n}))^[n] ⟨1, le_rfl⟩).1 = n + 1 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply']; simp only [ih]
    refine ⟨fun a b hab => ?_, fun x => ⟨x.1 - 1, Subtype.ext ?_⟩⟩
    · have := congrArg Subtype.val hab
      simp only [key] at this
      omega
    · have := x.2
      simp only [key]
      omega
  · have pick : ∀ y : ℕ, ∃ f : ℕ → ℕ, IsSystemMap 0 (fun n => n + 2) 0 id f ∧ f 1 = y := fun y =>
      ⟨fun n => if n % 2 = 0 then 0 else y, ⟨rfl, fun n => by simp⟩, rfl⟩
    obtain ⟨f, hf, f1⟩ := pick 0
    obtain ⟨g, hg, g1⟩ := pick 1
    have := congrFun ((h ℕ 0 id).unique hf hg) 1
    omega
  · have : (fun n => n + 2)^[k] 0 = 2 * k := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih]; ring
    omega
  · have key : ∀ n : ℕ, ((fun n : {n : ℕ // ∃ k, n = 2 ^ k} => (⟨2 * n.1,
        n.2.imp' (· + 1) fun k hk => by rw [hk, pow_succ']⟩ :
        {n : ℕ // ∃ k, n = 2 ^ k}))^[n] ⟨1, 0, rfl⟩).1 = 2 ^ n := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply']; simp only [ih, pow_succ']
    refine ⟨fun a b hab => ?_, fun x => ?_⟩
    · have := congrArg Subtype.val hab
      simp only [key] at this
      exact Nat.pow_right_injective le_rfl this
    · obtain ⟨k, hk⟩ := x.2
      exact ⟨k, Subtype.ext ((key k).trans hk.symm)⟩

/-- Drill `cat.quotients.initial-iso/follow-the-arrow`: 4, 1, 5. In the first system, on the remainders
modulo 7, the only arrow is `n ↦ 3 ^ n`, with the values that the explanation lists. In the second
every number goes to the first element. -/
theorem follow_the_arrow :
    ((∃! f : ℕ → ZMod 7, IsSystemMap 0 (fun n => n + 1) 1 (fun x => 3 * x) f) ∧
      ∀ f : ℕ → ZMod 7, IsSystemMap 0 (fun n => n + 1) 1 (fun x => 3 * x) f →
        f 4 = 4 ∧ f 6 = 1 ∧ (∀ n, f n = 3 ^ n) ∧
        (List.range 7).map f = [1, 3, 2, 6, 4, 5, 1]) ∧
    ((∃! f : ℕ → Fin 10, IsSystemMap 0 (fun n => n + 1) 5 (fun x => x) f) ∧
      ∀ f : ℕ → Fin 10, IsSystemMap 0 (fun n => n + 1) 5 (fun x => x) f →
        f 10 = 5 ∧ ∀ n, f n = 5) := by
  have init := table.{0, 0}.1.1
  refine ⟨⟨init _ _ _, fun f hf => ?_⟩, init _ _ _, fun f hf => ?_⟩
  · have key : ∀ n, f n = 3 ^ n := fun n => by
      induction n with
      | zero => simpa using hf.1
      | succ n ih => rw [hf.2 n, ih, pow_succ']
    refine ⟨by rw [key]; decide, by rw [key]; decide, key, ?_⟩
    rw [funext key]
    decide
  · have key : ∀ n, f n = 5 := fun n => by
      induction n with
      | zero => exact hf.1
      | succ n ih => rw [hf.2 n, ih]
    exact ⟨key 10, key⟩

end Arche.Drills.Items.OneIsomorphism
