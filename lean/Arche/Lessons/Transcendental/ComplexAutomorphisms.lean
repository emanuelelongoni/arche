import Arche.Lessons.Transcendental.Steinitz

/-!
# The automorphisms of the complex numbers
(`fld.transcendental.complex-automorphisms.proof`)
-/

set_option autoImplicit false

namespace Arche.Lessons.Transcendental.ComplexAutomorphisms

open Cardinal Arche.Lessons.Transcendental.Basis

universe u

/-- Step 1. An automorphism is determined by its graph, a subset of `ℂ × ℂ`. -/
theorem not_more : #(ℂ ≃+* ℂ) ≤ #(Set ℂ) := by
  let graph : (ℂ ≃+* ℂ) → Set (ℂ × ℂ) := fun τ => {p | p.2 = τ p.1}
  have hinj : Function.Injective graph := by
    intro τ τ' h
    ext1 z
    have hz : (z, τ z) ∈ graph τ := rfl
    rw [h] at hz
    exact hz
  calc #(ℂ ≃+* ℂ) ≤ #(Set (ℂ × ℂ)) := mk_le_of_injective hinj
    _ = 2 ^ (#ℂ * #ℂ) := by rw [mk_set, mk_prod, lift_id]
    _ = #(Set ℂ) := by rw [mul_eq_self (aleph0_le_mk ℂ), mk_set]

open Classical in
/-- Step 2. The permutation of `B × {0,1}` that exchanges `(b,0)` and `(b,1)` for `b ∈ A`. -/
noncomputable def swap {B : Type u} (A : Set B) : Equiv.Perm (B × Bool) :=
  Function.Involutive.toPerm (fun p => if p.1 ∈ A then (p.1, !p.2) else p) (by
    rintro ⟨b, i⟩
    by_cases h : b ∈ A <;> simp [h])

open Classical in
theorem swap_apply {B : Type u} (A : Set B) (p : B × Bool) :
    swap A p = if p.1 ∈ A then (p.1, !p.2) else p := rfl

/-- Step 2. Different subsets give different permutations. -/
theorem swap_injective {B : Type u} : Function.Injective (swap (B := B)) := by
  have key : ∀ (A : Set B) b, b ∈ A ↔ swap A (b, false) ≠ (b, false) := by
    intro A b
    by_cases h : b ∈ A <;> simp [swap_apply, h]
  intro A A' h
  ext b
  rw [key A b, key A' b, h]

/-- Step 2. Every set of pairs of basis elements gives an automorphism. -/
theorem not_fewer : #(Set ℂ) ≤ #(ℂ ≃+* ℂ) := by
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨B, hB⟩ := exists_basis_univ ℚ ℂ
  have hBc : #B = #ℂ := Steinitz.card_basis hB
  have hBi : ℵ₀ ≤ #B := hBc ▸ aleph0_le_mk ℂ
  have hh : Nonempty (B × Bool ≃ B) := Cardinal.eq.mp (by
    rw [mk_prod, lift_id, lift_id, mk_bool]
    exact mul_eq_left hBi (ofNat_lt_aleph0.le.trans hBi) two_ne_zero)
  obtain ⟨h⟩ := hh
  let π : Set B → Equiv.Perm B := fun A => (h.symm.trans (swap A)).trans h
  have hπ : Function.Injective π := by
    intro A A' e
    apply swap_injective
    ext1 p
    have := DFunLike.congr_fun e (h p)
    simpa [π] using this
  choose τ _ hτ using fun A : Set B =>
    ClosedExtension.closed_extension hB hB (RingEquiv.refl ℚ) (π A)
  have hτi : Function.Injective τ := by
    intro A A' e
    apply hπ
    ext1 b
    exact Subtype.ext (by rw [← hτ A b, ← hτ A' b, e])
  calc #(Set ℂ) = #(Set B) := by rw [mk_set, mk_set, hBc]
    _ ≤ #(ℂ ≃+* ℂ) := mk_le_of_injective hτi

/-- Step 4. A continuous automorphism fixes the rational numbers, so it fixes the real numbers. -/
theorem fixes_real {τ : ℂ ≃+* ℂ} (hτ : Continuous τ) (x : ℝ) : τ x = x := by
  have h : (fun x : ℝ => τ x) = fun x : ℝ => (x : ℂ) :=
    Rat.denseRange_cast.equalizer (hτ.comp Complex.continuous_ofReal) Complex.continuous_ofReal
      (funext fun q => by simp)
  exact congrFun h x

/-- Step 4. The continuous automorphisms are the identity and the conjugation. -/
theorem continuous_iff (τ : ℂ ≃+* ℂ) :
    Continuous τ ↔ τ = RingEquiv.refl ℂ ∨ τ = starRingAut := by
  constructor
  · intro hτ
    have hz : ∀ z : ℂ, τ z = z.re + z.im * τ Complex.I := by
      intro z
      conv_lhs => rw [← Complex.re_add_im z]
      rw [map_add, map_mul, fixes_real hτ, fixes_real hτ]
    have hI : τ Complex.I * τ Complex.I = Complex.I * Complex.I := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    rcases mul_self_eq_mul_self_iff.mp hI with h | h
    · left
      ext1 z
      rw [hz, h]
      exact Complex.re_add_im z
    · right
      ext1 z
      rw [hz, h]
      apply Complex.ext <;> simp
  · rintro (rfl | rfl)
    · exact continuous_id
    · exact Complex.continuous_conj

/-- `fld.transcendental.complex-automorphisms.proof`. (a) `ℂ` has as many automorphisms as
subsets, and this number is `2 ^ 2 ^ ℵ₀`. (b) Exactly two automorphisms are continuous, the
identity and the conjugation. -/
theorem complex_automorphisms :
    (#(ℂ ≃+* ℂ) = #(Set ℂ) ∧ #(Set ℂ) = 2 ^ (2 : Cardinal) ^ ℵ₀) ∧
    {τ : ℂ ≃+* ℂ | Continuous τ} = {RingEquiv.refl ℂ, starRingAut} ∧
    {τ : ℂ ≃+* ℂ | Continuous τ}.ncard = 2 := by
  have hset : {τ : ℂ ≃+* ℂ | Continuous τ} = {RingEquiv.refl ℂ, starRingAut} :=
    Set.ext continuous_iff
  refine ⟨⟨le_antisymm not_more not_fewer, ?_⟩, hset, ?_⟩
  · rw [mk_set, mk_complex, two_power_aleph0]
  · rw [hset]
    refine Set.ncard_pair fun h => ?_
    have := congrArg Complex.im (DFunLike.congr_fun h Complex.I)
    norm_num at this

end Arche.Lessons.Transcendental.ComplexAutomorphisms
