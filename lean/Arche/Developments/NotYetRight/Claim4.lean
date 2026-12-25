import Arche.Lessons.First.W2Sequences.Short

set_option autoImplicit false

namespace Arche.Developments.NotYetRight.Claim4

/-!
Certificate for the claim `m4` of `dev.mod.sequences.short-five.not-yet-right`, the problem
"Two out of three".
-/

open Function Arche.Lessons.First.W2Sequences.Ends Arche.Lessons.First.W2Sequences.Short

section
variable {R A B C A' B' C' : Type*} [Ring R]
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
variable [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
variable [AddCommGroup C'] [Module R C']
variable {f : A →ₗ[R] B} {g : B →ₗ[R] C} {f' : A' →ₗ[R] B'} {g' : B' →ₗ[R] C'}
variable {α : A →ₗ[R] A'} {β : B →ₗ[R] B'} {γ : C →ₗ[R] C'}

/-- The first part, by the chase of the page. -/
theorem right_map (upper : ShortExact f g) (lower : ShortExact f' g')
    (left : ∀ a, β (f a) = f' (α a)) (right : ∀ b, γ (g b) = g' (β b))
    (hα : Bijective α) (hβ : Bijective β) : Bijective γ := by
  have sg := (exact_right g).1 upper.2.2
  have sg' := (exact_right g').1 lower.2.2
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨b, rfl⟩ := sg c
    rw [right] at hc
    obtain ⟨a', ha'⟩ := (lower.2.1.mem_iff _).1 hc
    obtain ⟨a, rfl⟩ := hα.2 a'
    have : b = f a := hβ.1 (ha'.symm.trans (left a).symm)
    exact (upper.2.1.mem_iff b).2 ⟨a, this.symm⟩
  · intro c'
    obtain ⟨b', rfl⟩ := sg' c'
    obtain ⟨b, rfl⟩ := hβ.2 b'
    exact ⟨g b, right b⟩

/-- The second part, by the chase of the page. -/
theorem left_map (upper : ShortExact f g) (lower : ShortExact f' g')
    (left : ∀ a, β (f a) = f' (α a)) (right : ∀ b, γ (g b) = g' (β b))
    (hβ : Bijective β) (hγ : Bijective γ) : Bijective α := by
  have jf := (exact_left f).1 upper.1
  have jf' := (exact_left f').1 lower.1
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    have h : β (f a) = β 0 := by rw [left, ha, map_zero, map_zero]
    exact jf ((hβ.1 h).trans (map_zero f).symm)
  · intro a'
    obtain ⟨b, hb⟩ := hβ.2 (f' a')
    have h : γ (g b) = γ 0 := by
      rw [right, hb, map_zero]
      exact (lower.2.1.mem_iff _).2 ⟨a', rfl⟩
    obtain ⟨a, rfl⟩ := (upper.2.1.mem_iff b).1 (hγ.1 h)
    exact ⟨a, jf' ((left a).symm.trans hb)⟩

end

/-- The multiples of `n`, as a subgroup of `ℤ`. -/
def multiples (n : ℕ) : Submodule ℤ ℤ := LinearMap.range (times n)

theorem mem_multiples (n : ℕ) (x : ℤ) : x ∈ multiples n ↔ (n : ℤ) ∣ x :=
  ⟨fun ⟨y, h⟩ => ⟨y, h.symm⟩, fun ⟨y, h⟩ => ⟨y, h.symm⟩⟩

/-- `0 → nℤ → ℤ → ℤ/n → 0` is short exact. -/
theorem exact_multiples (n : ℕ) (hn : n ≠ 0) : ShortExact (multiples n).subtype (residue n) :=
  ⟨(exact_left _).2 Subtype.val_injective, (Submodule.range_subtype _).trans (exact_times n hn).2.1,
    (exact_right _).2 ZMod.intCast_surjective⟩

/-- The inclusion of `4ℤ` in `2ℤ`. -/
def incl : multiples 4 →ₗ[ℤ] multiples 2 := Submodule.inclusion fun x hx => by
  rw [mem_multiples] at *; omega

/-- The claim `m4`, for left modules over any ring in the first two parts. -/
theorem certificate {R A B C A' B' C' : Type*} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (f' : A' →ₗ[R] B') (g' : B' →ₗ[R] C')
    (α : A →ₗ[R] A') (β : B →ₗ[R] B') (γ : C →ₗ[R] C')
    (upper : ShortExact f g) (lower : ShortExact f' g')
    (left : ∀ a, β (f a) = f' (α a)) (right : ∀ b, γ (g b) = g' (β b)) :
    (Bijective α → Bijective β → Bijective γ) ∧
    (Bijective β → Bijective γ → Bijective α) ∧
    -- the example: the rows `0 → 4ℤ → ℤ → ℤ/4 → 0` and `0 → 2ℤ → ℤ → ℤ/2 → 0`
    ((∀ x : ℤ, x ∈ multiples 4 ↔ 4 ∣ x) ∧ (∀ x : ℤ, x ∈ multiples 2 ↔ 2 ∣ x) ∧
      (∀ x : ℤ, residue 4 x = (x : ZMod 4)) ∧ (∀ x : ℤ, residue 2 x = (x : ZMod 2)) ∧
      ShortExact (multiples 4).subtype (residue 4) ∧ ShortExact (multiples 2).subtype (residue 2)) ∧
    -- with the identity in the middle both squares commute
    ((∀ x, LinearMap.id (R := ℤ) ((multiples 4).subtype x) = (multiples 2).subtype (incl x)) ∧
      ∀ x : ℤ, rem2 (residue 4 x) = residue 2 (LinearMap.id (R := ℤ) x)) ∧
    -- and neither of the outer maps is bijective
    (Injective incl ∧ ¬ Surjective incl) ∧ Surjective rem2 ∧ ¬ Injective rem2 := by
  have sq : ∀ x : ℤ, rem2 (residue 4 x) = residue 2 (LinearMap.id (R := ℤ) x) := fun x =>
    map_intCast (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)) x
  refine ⟨right_map upper lower left right, left_map upper lower left right,
    ⟨mem_multiples 4, mem_multiples 2, fun _ => rfl, fun _ => rfl, exact_multiples 4 (by norm_num),
      exact_multiples 2 (by norm_num)⟩, ⟨fun _ => rfl, sq⟩,
    ⟨Submodule.inclusion_injective _, fun h => ?_⟩, by unfold Surjective; decide,
    fun h => absurd (@h 0 2 (by decide)) (by decide)⟩
  -- `2` is not a multiple of `4`
  obtain ⟨⟨x, hx⟩, e⟩ := h ⟨2, (mem_multiples 2 2).2 (by norm_num)⟩
  have e' : x = 2 := congrArg Subtype.val e
  rw [mem_multiples] at hx
  omega

end Arche.Developments.NotYetRight.Claim4
