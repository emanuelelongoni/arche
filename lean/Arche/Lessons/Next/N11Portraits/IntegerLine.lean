import Arche.Lessons.Next.N11Portraits.Shared
import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# The infinite polygon keeps its neighbours

Certificate for `grp.portrait.line-keeps-neighbours.proof`.  `Dinf` is the group `D_∞` of the maps
`x ↦ ±x + b` of the whole numbers, `T` the group of the maps `x ↦ ±x + c` of the real line with a
whole number `2c`, and `line` extends the elements of `D_∞` to the real line by the same formulas.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N11Portraits.IntegerLine

open Equiv Shared

/-- The shift by one. -/
def τ : Dinf := affine 1 1

/-- The reflection at `0`. -/
def σ : Dinf := affine (-1) 0

theorem shift_zpow (m k : ℤ) : affine 1 m ^ k = affine 1 (k * m) := by
  let f : Multiplicative ℤ →* Dinf := MonoidHom.mk' (fun m => affine 1 m.toAdd) fun a b => by
    rw [affine_mul, toAdd_mul]; simp
  have := map_zpow f (.ofAdd m) k
  rw [← ofAdd_zsmul, smul_eq_mul] at this
  exact this.symm

theorem τ_zpow (k : ℤ) : τ ^ k = affine 1 k := by rw [τ, shift_zpow, mul_one]

theorem reflect (b : ℤ) : affine (-1) b = τ ^ b * σ := by rw [τ_zpow, σ, affine_mul]; simp

/-- Every `x ↦ -x + b` has the square `e`. -/
theorem reflect_sq (b : ℤ) : affine (-1) b * affine (-1) b = 1 := by
  rw [affine_mul, ← affine_one]; congr 1; simp

/-- `τ` and `σ` generate `D_∞`: automorphisms that agree on both are equal. -/
theorem agree {α β : MulAut Dinf} (h1 : α τ = β τ) (h2 : α σ = β σ) : α = β := by
  ext1 g
  obtain ⟨ε, b, rfl⟩ := eq_affine g
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [← τ_zpow, map_zpow, map_zpow, h1]
  · rw [reflect, map_mul, map_mul, map_zpow, map_zpow, h1, h2]

/-- An automorphism carries `τ` to a shift, because the other elements have the square `e`. -/
theorem to_shift (α : MulAut Dinf) : ∃ m, α τ = affine 1 m := by
  obtain ⟨ε, m, h⟩ := eq_affine (α τ)
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨m, h⟩
  · have : α (τ * τ) = α 1 := by rw [map_mul, h, reflect_sq, map_one]
    have := α.injective this
    rw [τ, affine_mul, ← affine_one] at this
    have := (affine_inj this).2
    norm_num at this

/-- Step 1: `α(τ)` is `τ` or `τ⁻¹`. -/
theorem step1 (α : MulAut Dinf) : ∃ ε : ℤˣ, α τ = affine 1 ε := by
  obtain ⟨m, hm⟩ := to_shift α
  obtain ⟨k, hk⟩ := to_shift α⁻¹
  -- `α(τ)` generates `τ`
  have : τ = affine 1 (k * m) := by
    rw [← shift_zpow, ← hm, ← map_zpow, τ_zpow, ← hk, ← MulAut.mul_apply, mul_inv_cancel,
      MulAut.one_apply]
  have h := (affine_inj this).2
  exact ⟨⟨m, k, by linarith, by linarith⟩, hm⟩

theorem step1' (α : MulAut Dinf) : α τ = τ ∨ α τ = τ⁻¹ := by
  obtain ⟨ε, h⟩ := step1 α
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact .inl h
  · right; rw [h, ← zpow_neg_one, τ_zpow]; rfl

/-- A permutation that normalises `D_∞` gives an automorphism. -/
theorem automorphism {π : Perm ℤ} (h : ∀ g, g ∈ Dinf ↔ π * g * π⁻¹ ∈ Dinf) :
    ∃ α : MulAut Dinf, ∀ g : Dinf, (α g : Perm ℤ) = π * g * π⁻¹ :=
  ⟨Dinf.normalizerMonoidHom ⟨π, Subgroup.mem_normalizer_iff.2 h⟩, fun _ => rfl⟩

/-- Step 2: a relabelling is `x ↦ εx + π(0)`. -/
theorem step2 {π : Perm ℤ} (h : ∀ g, g ∈ Dinf ↔ π * g * π⁻¹ ∈ Dinf) :
    ∃ ε : ℤˣ, (∀ x, π (x + 1) = π x + ε) ∧ ∀ x, π x = ε * x + π 0 := by
  obtain ⟨α, hα⟩ := automorphism h
  obtain ⟨ε, hε⟩ := step1 α
  have next (x : ℤ) : π (x + 1) = π x + ε := by
    have := congrArg (fun g : Perm ℤ => g (π x)) (hα τ)
    rw [hε] at this
    simp [τ, Perm.mul_apply] at this
    linarith
  refine ⟨ε, next, fun x => ?_⟩
  induction x with
  | zero => simp
  | succ i ih => rw [next, ih]; ring
  | pred i ih =>
    have := next (-i - 1)
    rw [sub_add_cancel, ih] at this
    linarith

/-! ### The real line -/

/-- The extension of `x ↦ εx + b` to the real line. -/
def extend (g : Dinf) (x : ℝ) : ℝ := ((g : Perm ℤ) 1 - (g : Perm ℤ) 0 : ℤ) * x + (g : Perm ℤ) 0

theorem extend_affine (ε : ℤˣ) (b : ℤ) (x : ℝ) : extend (affine ε b) x = (ε : ℤ) * x + b := by
  simp [extend]

/-- The extension as a homomorphism. -/
def line : Dinf →* Perm ℝ := MonoidHom.toHomPerm
  { toFun := extend
    map_one' := by
      funext x
      rw [← affine_one, extend_affine]
      change _ = x
      simp
    map_mul' := by
      intro g h
      obtain ⟨ε, b, rfl⟩ := eq_affine g
      obtain ⟨δ, c, rfl⟩ := eq_affine h
      funext x
      change _ = extend _ (extend _ x)
      rw [affine_mul, extend_affine, extend_affine, extend_affine]
      push_cast; ring }

theorem line_apply (ε : ℤˣ) (b : ℤ) (x : ℝ) : line (affine ε b) x = (ε : ℤ) * x + b :=
  extend_affine ε b x

theorem line_int (g : Dinf) (n : ℤ) : line g n = ((g : Perm ℤ) n : ℤ) := by
  obtain ⟨ε, b, rfl⟩ := eq_affine g
  rw [line_apply, affine_apply]; push_cast; ring

theorem line_injective : Function.Injective line := fun g h e =>
  Subtype.ext (Equiv.ext fun n => by
    have := congrArg (fun p : Perm ℝ => p n) e
    simp only [line_int] at this
    exact_mod_cast this)

theorem unit_real (ε : ℤˣ) : ((ε : ℤ) : ℝ) * (ε : ℤ) = 1 := by
  rw [← Int.cast_mul, unit_sq, Int.cast_one]

/-- The maps `x ↦ ±x + c` of the real line with a whole number `2c`. -/
def T : Subgroup (Perm ℝ) where
  carrier := {t | ∃ (δ : ℤˣ) (c : ℝ), (∃ k : ℤ, 2 * c = k) ∧ ∀ x, t x = (δ : ℤ) * x + c}
  one_mem' := ⟨1, 0, ⟨0, by simp⟩, fun x => by simp⟩
  mul_mem' := by
    rintro s t ⟨δ, c, ⟨k, hk⟩, hs⟩ ⟨ε, d, ⟨l, hl⟩, ht⟩
    refine ⟨δ * ε, (δ : ℤ) * d + c, ⟨δ * l + k, ?_⟩, fun x => ?_⟩
    · push_cast; rw [← hk, ← hl]; ring
    · rw [Perm.mul_apply, ht, hs]; push_cast; ring
  inv_mem' := by
    rintro t ⟨δ, c, ⟨k, hk⟩, ht⟩
    refine ⟨δ, -((δ : ℤ) * c), ⟨-(δ * k), ?_⟩, fun x => ?_⟩
    · push_cast; rw [← hk]; ring
    · rw [Perm.inv_eq_iff_eq, ht]
      linear_combination (c - x) * unit_real δ

/-- The element `x ↦ δx + k/2` of `T`. -/
noncomputable def half (δ : ℤˣ) (k : ℤ) : T :=
  ⟨⟨fun x => (δ : ℤ) * x + k / 2, fun x => (δ : ℤ) * (x - k / 2), fun x => by
      linear_combination x * unit_real δ, fun x => by
      linear_combination (x - k / 2) * unit_real δ⟩, δ, k / 2, ⟨k, by ring⟩, fun _ => rfl⟩

@[simp] theorem half_apply (δ : ℤˣ) (k : ℤ) (x : ℝ) :
    (half δ k : Perm ℝ) x = (δ : ℤ) * x + k / 2 := rfl

theorem eq_half (t : T) : ∃ δ k, t = half δ k := by
  obtain ⟨δ, c, ⟨k, hk⟩, ht⟩ := t.2
  exact ⟨δ, k, Subtype.ext (Equiv.ext fun x => by rw [ht, half_apply, ← hk]; ring)⟩

/-- `(1 - ε)c` for `c = k/2`: it is `0` or `2c`. -/
def jump (ε : ℤˣ) (k : ℤ) : ℤ := if ε = 1 then 0 else k

theorem jump_eq (ε : ℤˣ) (k : ℤ) : (jump ε k : ℝ) = (1 - (ε : ℤ)) * (k / 2) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp [jump]
  · rw [jump, ite_eq_right (by decide)]; push_cast; ring

/-- Step 3: `tgt⁻¹` is `x ↦ εx + δb + (1 - ε)c`. -/
theorem step3 (δ ε : ℤˣ) (k b : ℤ) :
    (half δ k : Perm ℝ) * line (affine ε b) * (half δ k : Perm ℝ)⁻¹ =
      line (affine ε (δ * b + jump ε k)) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext x
  rw [Perm.mul_apply, Perm.mul_apply, line_apply, line_apply, half_apply, half_apply]
  push_cast
  rw [jump_eq]; ring

theorem normalises : T ≤ Subgroup.normalizer (line.range : Set (Perm ℝ)) := by
  have key (t : T) (p) (hp : p ∈ line.range) : (t : Perm ℝ) * p * (t : Perm ℝ)⁻¹ ∈ line.range := by
    obtain ⟨g, rfl⟩ := hp
    obtain ⟨δ, k, rfl⟩ := eq_half t
    obtain ⟨ε, b, rfl⟩ := eq_affine g
    exact ⟨_, (step3 δ ε k b).symm⟩
  intro t ht
  refine Subgroup.mem_normalizer_iff.2 fun p => ⟨key ⟨t, ht⟩ p, fun h => ?_⟩
  -- the same holds for `t⁻¹`
  have := key ⟨t, ht⟩⁻¹ _ h
  simpa [mul_assoc] using this

/-- The homomorphism `t ↦ (g ↦ tgt⁻¹)` from `T` to `Aut(D_∞)`. -/
noncomputable def conj : T →* MulAut Dinf :=
  (MulAut.congr (MonoidHom.ofInjective line_injective).symm).toMonoidHom.comp
    (line.range.normalizerMonoidHom.comp (Subgroup.inclusion normalises))

theorem line_conj (t : T) (g : Dinf) :
    line (conj t g) = (t : Perm ℝ) * line g * (t : Perm ℝ)⁻¹ :=
  congrArg Subtype.val ((MonoidHom.ofInjective line_injective).apply_symm_apply
    (line.range.normalizerMonoidHom (Subgroup.inclusion normalises t)
      (MonoidHom.ofInjective line_injective g)))

theorem conj_half (δ ε : ℤˣ) (k b : ℤ) :
    conj (half δ k) (affine ε b) = affine ε (δ * b + jump ε k) :=
  line_injective (by rw [line_conj, step3])

theorem conj_τ (δ : ℤˣ) (k : ℤ) : conj (half δ k) τ = affine 1 δ := by
  rw [τ, conj_half]; simp [jump]

theorem conj_σ (δ : ℤˣ) (k : ℤ) : conj (half δ k) σ = affine (-1) k := by
  rw [σ, conj_half, jump, ite_eq_right (by decide)]; simp

/-- Step 4: the homomorphism is injective, because the images of `τ` and `σ` give `δ` and `2c`. -/
theorem conj_injective : Function.Injective conj := by
  intro s t h
  obtain ⟨δ, k, rfl⟩ := eq_half s
  obtain ⟨ε, l, rfl⟩ := eq_half t
  have h1 := congrArg (fun α : MulAut Dinf => α τ) h
  have h2 := congrArg (fun α : MulAut Dinf => α σ) h
  simp only [conj_τ, conj_σ] at h1 h2
  rw [Units.ext (affine_inj h1).2, (affine_inj h2).2]

/-- Step 4: an automorphism carries `σ` to some `x ↦ -x + b`. -/
theorem to_reflect (α : MulAut Dinf) : ∃ b, α σ = affine (-1) b := by
  obtain ⟨ε, b, h⟩ := eq_affine (α σ)
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have : α σ * α σ = 1 := by rw [← map_mul, σ, reflect_sq, map_one]
    rw [h, affine_mul, ← affine_one] at this
    have hb := (affine_inj this).2
    obtain rfl : b = 0 := by simp at hb; omega
    rw [affine_one, ← map_one α] at h
    have := α.injective h
    rw [σ, ← affine_one] at this
    exact absurd (affine_inj this).1 (by decide)
  · exact ⟨b, h⟩

theorem conj_surjective : Function.Surjective conj := by
  intro α
  obtain ⟨δ, h1⟩ := step1 α
  obtain ⟨b, h2⟩ := to_reflect α
  exact ⟨half δ b, agree (by rw [conj_τ, h1]) (by rw [conj_σ, h2])⟩

/-- An automorphism of `D_∞` is visible on `ℤ` if a permutation of `ℤ` induces it. -/
def Visible (α : MulAut Dinf) : Prop :=
  ∃ π : Perm ℤ, ∀ g : Dinf, (α g : Perm ℤ) = π * g * π⁻¹

/-- `D_∞ ⊆ T`. -/
theorem line_mem (d : Dinf) : line d ∈ T := by
  obtain ⟨ε, b, rfl⟩ := eq_affine d
  exact ⟨ε, b, ⟨2 * b, by push_cast; ring⟩, line_apply ε b⟩

theorem conj_line (d : Dinf) : conj ⟨line d, line_mem d⟩ = MulAut.conj d := by
  ext1 g
  exact line_injective (by rw [line_conj, MulAut.conj_apply, map_mul, map_mul, map_inv])

/-- Step 5: for `c ∈ ℤ` the element `t` lies in `D_∞`. -/
theorem whole {t : T} (h : ∃ c : ℤ, (t : Perm ℝ) 0 = c) : ∃ d : Dinf, t = ⟨line d, line_mem d⟩ := by
  obtain ⟨δ, k, rfl⟩ := eq_half t
  obtain ⟨c, hc⟩ := h
  rw [half_apply, mul_zero, zero_add] at hc
  exact ⟨affine δ c, Subtype.ext (Equiv.ext fun x => by
    change _ = line (affine δ c) x
    rw [half_apply, line_apply, hc])⟩

/-- Step 5: visible exactly if `c` is a whole number. -/
theorem step5 (t : T) : Visible (conj t) ↔ ∃ c : ℤ, (t : Perm ℝ) 0 = c := by
  constructor
  · rintro ⟨π, h⟩
    have norm (g : Perm ℤ) : g ∈ Dinf ↔ π * g * π⁻¹ ∈ Dinf := by
      refine ⟨fun hg => h ⟨g, hg⟩ ▸ (conj t ⟨g, hg⟩).2, fun hg => ?_⟩
      have := h ((conj t).symm ⟨_, hg⟩)
      rw [MulEquiv.apply_symm_apply] at this
      have := mul_left_cancel (mul_right_cancel this)
      exact this ▸ ((conj t).symm ⟨_, hg⟩).2
    obtain ⟨ε, -, hπ⟩ := step2 norm
    let d : Dinf := ⟨π, ε, π 0, hπ⟩
    have : conj t = conj ⟨line d, line_mem d⟩ := by
      rw [conj_line]
      ext1 g
      exact Subtype.ext (h g)
    refine ⟨π 0, ?_⟩
    rw [conj_injective this]
    simpa using line_int d 0
  · intro h
    obtain ⟨d, rfl⟩ := whole h
    exact ⟨d, fun g => by rw [conj_line]; rfl⟩

/-- `grp.portrait.line-keeps-neighbours.proof`: parts (a), (b) and (c). -/
theorem line_keeps_neighbours :
    -- (a)
    (∀ π : Perm ℤ, Dinf.map (MulAut.conj π).toMonoidHom = Dinf →
      π ∈ Dinf ∧ ∀ x, π (x + 1) = π x + 1 ∨ π (x + 1) = π x - 1) ∧
    -- (b)
    ∃ Φ : T ≃* MulAut Dinf,
      (∀ (t : T) (g : Dinf), line (Φ t g) = (t : Perm ℝ) * line g * (t : Perm ℝ)⁻¹) ∧
      -- (c)
      (∀ t : T, (Visible (Φ t) ↔ ∃ c : ℤ, (t : Perm ℝ) 0 = c) ∧
        ((∃ c : ℤ, (t : Perm ℝ) 0 = c) → ∃ d : Dinf, Φ t = MulAut.conj d)) ∧
      ∀ h : T, (∀ x, (h : Perm ℝ) x = x + 1 / 2) →
        ¬ Visible (Φ h) ∧
        ((∀ x : ℤ, (σ : Perm ℤ) x = -x) ∧ ∀ x : ℝ, line σ x = x ↔ x = 0) ∧
        (∀ x : ℤ, (Φ h σ : Perm ℤ) x = 1 - x ∧ (Φ h σ : Perm ℤ) x ≠ x) ∧
        ∀ x : ℝ, line (Φ h σ) x = x ↔ x = 1 / 2 := by
  refine ⟨fun π hπ => ?_, MulEquiv.ofBijective conj ⟨conj_injective, conj_surjective⟩, line_conj,
    fun t => ⟨step5 t, fun h => ?_⟩, fun h hh => ?_⟩
  · have norm (g : Perm ℤ) : g ∈ Dinf ↔ π * g * π⁻¹ ∈ Dinf := by
      conv_rhs => rw [← hπ]
      exact (Subgroup.mem_map_iff_mem (f := (MulAut.conj π).toMonoidHom)
        (MulAut.conj π).injective).symm
    obtain ⟨ε, next, formula⟩ := step2 norm
    refine ⟨⟨ε, π 0, formula⟩, fun x => ?_⟩
    rcases Int.units_eq_one_or ε with rfl | rfl
    · left; simpa using next x
    · right; simpa [sub_eq_add_neg] using next x
  · obtain ⟨d, rfl⟩ := whole h
    exact ⟨d, conj_line d⟩
  · obtain rfl : h = half 1 1 := Subtype.ext (Equiv.ext fun x => by
      rw [hh, half_apply]; simp)
    have image : conj (half 1 1) σ = affine (-1) 1 := conj_σ 1 1
    refine ⟨fun v => ?_, ⟨fun x => by simp [σ], fun x => ?_⟩, fun x => ?_, fun x => ?_⟩
    · obtain ⟨c, hc⟩ := (step5 _).1 v
      rw [half_apply, mul_zero, zero_add] at hc
      have : (1 : ℤ) = 2 * c := by
        have : (1 : ℝ) = 2 * c := by rw [← hc]; norm_num
        exact_mod_cast this
      omega
    · rw [σ, line_apply]; push_cast
      constructor <;> intro e <;> linarith
    · change (conj (half 1 1) σ : Perm ℤ) x = _ ∧ (conj (half 1 1) σ : Perm ℤ) x ≠ x
      rw [image, affine_apply]; push_cast
      constructor <;> omega
    · change line (conj (half 1 1) σ) x = x ↔ _
      rw [image, line_apply]; push_cast
      constructor <;> intro e <;> linarith

end Arche.Lessons.Next.N11Portraits.IntegerLine
