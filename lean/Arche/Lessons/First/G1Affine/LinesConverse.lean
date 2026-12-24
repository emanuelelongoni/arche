import Arche.Lessons.First.G1Affine.Lines
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace Arche.Lessons.First.G1Affine.LinesConverse

open Lines

/-!
Steps 5 and 6 of `geo.affine.lines.proof` and the whole statement `geo.affine.lines`: the converse,
and the fields whose only automorphism is the identity.
-/

section Converse
variable {K K' V V' X Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
  [Field K'] [AddCommGroup V'] [Module K' V'] [AddTorsor V' Y] {f : X → Y}

/-- Step 5, the image of one line: `P + K v` goes to `f(P) + K' g(v)`. Surjectivity of `σ` is
used. -/
theorem image_line_of (σ : K ≃+* K') {g : V → V'} (h1 : ∀ (P : X) (v : V), f (v +ᵥ P) = g v +ᵥ f P)
    (h3 : ∀ (a : K) (v : V), g (a • v) = σ a • g v) (P : X) (v : V) :
    f '' line K P v = line K' (f P) (g v) := by
  ext R
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨σ t, by rw [h1, h3]⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨a, rfl⟩ := σ.surjective t
    exact ⟨_, ⟨a, rfl⟩, by rw [h1, h3]⟩

/-- Step 5, part (b) of `geo.affine.lines`. -/
theorem part_b (hf : Function.Bijective f) (σ : K ≃+* K') {g : V → V'}
    (h1 : ∀ (P : X) (v : V), f (v +ᵥ P) = g v +ᵥ f P)
    (h3 : ∀ (a : K) (v : V), g (a • v) = σ a • g v) : KeepsLines K K' f := by
  rintro _ ⟨P, v, hv, rfl⟩
  refine ⟨f P, g v, fun h => hv ?_, image_line_of σ h1 h3 P v⟩
  have h4 : f (v +ᵥ P) = f P := by rw [h1, h, zero_vadd]
  simpa using congrArg (· -ᵥ P) (hf.1 h4)

end Converse

/-- `f` is affine: there is a linear map `L` with `f(P + v) = f(P) + L(v)` (`geo.affine.map`). -/
def IsAffine (K : Type*) {V W X Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    [AddCommGroup W] [Module K W] [AddTorsor W Z] (f : X → Z) : Prop :=
  ∃ L : V →ₗ[K] W, ∀ (P : X) (v : V), f (v +ᵥ P) = L v +ᵥ f P

section OneField
variable {K V W X Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
  [AddCommGroup W] [Module K W] [AddTorsor W Z] {f : X → Z}

/-- By (b) every bijective affine map sends lines to lines. -/
theorem keepsLines_of_affine (hf : Function.Bijective f) (h : IsAffine K f) :
    KeepsLines K K f := by
  obtain ⟨L, hL⟩ := h
  exact part_b hf (RingEquiv.refl K) (g := L) hL (fun a v => L.map_smul a v)

/-- Step 6, the first sentence of part (c). -/
theorem part_c (hV : 2 ≤ Module.rank K V) (hK : 2 < Cardinal.mk K)
    (hid : ∀ σ : K ≃+* K, σ = RingEquiv.refl K) (hf : Function.Bijective f) :
    KeepsLines K K f ↔ IsAffine K f := by
  refine ⟨fun hl => ?_, keepsLines_of_affine hf⟩
  obtain ⟨σ, g, h1, h2, h3⟩ := part_a hV hK hf hl
  rw [hid σ] at h3
  exact ⟨{ toFun := g, map_add' := h2, map_smul' := h3 }, h1⟩

end OneField

section Automorphisms

/-- An automorphism fixes `1` and hence all sums `1 + ... + 1`. -/
theorem fix_nat {K : Type*} [Field K] (σ : K ≃+* K) (n : ℕ) : σ (n : K) = n := by
  induction n with
  | zero => rw [Nat.cast_zero, map_zero]
  | succ n ih => rw [Nat.cast_succ, map_add, ih, map_one]

/-- ... and the quotients of such numbers and their negatives. -/
theorem fix_rat {K : Type*} [Field K] [CharZero K] (σ : K ≃+* K) (q : ℚ) : σ (q : K) = q := by
  have hint : ∀ n : ℤ, σ (n : K) = n := by
    intro n
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [Int.cast_natCast, fix_nat]
    · rw [Int.cast_neg, Int.cast_natCast, map_neg, fix_nat]
  rw [Rat.cast_def, map_div₀, hint, fix_nat]

theorem aut_rat (σ : ℚ ≃+* ℚ) : σ = RingEquiv.refl ℚ :=
  RingEquiv.ext fun q => fix_rat σ q

/-- In a field with a prime number of elements every element is a sum `1 + ... + 1`. -/
theorem aut_prime {K : Type*} [Field K] {p : ℕ} (hp : p.Prime) (hK : Nat.card K = p)
    (σ : K ≃+* K) : σ = RingEquiv.refl K := by
  have : Finite K := Nat.finite_of_card_ne_zero (hK ▸ hp.ne_zero)
  have := Fintype.ofFinite K
  have : NeZero p := ⟨hp.ne_zero⟩
  let e : ZMod p ≃+* K := ZMod.ringEquivOfPrime K hp (by rw [← hK, Nat.card_eq_fintype_card])
  refine RingEquiv.ext fun x => ?_
  have hx : ((e.symm x).val : K) = x := by
    rw [← map_natCast e, ZMod.natCast_zmod_val, e.apply_symm_apply]
  change σ x = x
  rw [← hx, fix_nat]

/-- An automorphism of `ℝ` keeps the order, because the numbers `x > 0` are the squares `y ^ 2` with
`y ≠ 0`. -/
theorem aut_real_lt (σ : ℝ ≃+* ℝ) {a b : ℝ} (h : a < b) : σ a < σ b := by
  have h0 : 0 < b - a := sub_pos.2 h
  obtain ⟨y, hy⟩ : ∃ y : ℝ, b - a = y ^ 2 := ⟨√(b - a), (Real.sq_sqrt h0.le).symm⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [hy] at h0
    norm_num at h0
  have h1 : σ b - σ a = σ y ^ 2 := by rw [← map_sub, hy, map_pow]
  have h2 : 0 < σ y ^ 2 := sq_pos_of_ne_zero ((map_ne_zero σ).2 hy0)
  linarith

theorem aut_real (σ : ℝ ≃+* ℝ) : σ = RingEquiv.refl ℝ := by
  refine RingEquiv.ext fun a => ?_
  change σ a = a
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · -- `σ(a) < r < a`
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn h
    have h3 := aut_real_lt σ h2
    rw [fix_rat] at h3
    exact lt_asymm h1 h3
  · -- `a < r < σ(a)`
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn h
    have h3 := aut_real_lt σ h1
    rw [fix_rat] at h3
    exact lt_asymm h2 h3

end Automorphisms

/-- Certificate for `geo.affine.lines.proof`: the statement `geo.affine.lines`, all parts. The
dimension of `V` is the cardinal `Module.rank K V`, so it may be infinite. -/
theorem certificate {K K' V V' X Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    [Field K'] [AddCommGroup V'] [Module K' V'] [AddTorsor V' Y]
    (hV : 2 ≤ Module.rank K V) (hK : 2 < Cardinal.mk K) :
    -- (a) a bijection that sends lines to lines comes from an isomorphism `σ` and a map `g`
    (∀ f : X → Y, Function.Bijective f → KeepsLines K K' f →
      ∃ (σ : K ≃+* K') (g : V → V'), (∀ (P : X) (v : V), f (v +ᵥ P) = g v +ᵥ f P) ∧
        (∀ v w, g (v + w) = g v + g w) ∧ ∀ (a : K) (v : V), g (a • v) = σ a • g v) ∧
    -- (b) conversely, every bijection with such `σ` and `g` sends lines to lines
    (∀ f : X → Y, Function.Bijective f →
      (∃ (σ : K ≃+* K') (g : V → V'), (∀ (P : X) (v : V), f (v +ᵥ P) = g v +ᵥ f P) ∧
        (∀ v w, g (v + w) = g v + g w) ∧ ∀ (a : K) (v : V), g (a • v) = σ a • g v) →
      KeepsLines K K' f) ∧
    -- (c) if `K = K'` has no automorphism except the identity, these are the bijective affine maps
    ((∀ σ : K ≃+* K, σ = RingEquiv.refl K) →
      ∀ (W : Type*) (Z : Type*) [AddCommGroup W] [Module K W] [AddTorsor W Z] (f : X → Z),
        Function.Bijective f → (KeepsLines K K f ↔ IsAffine K f)) ∧
    -- this is the case for `ℝ`, for `ℚ` and for the fields with a prime number of elements
    (∀ σ : ℝ ≃+* ℝ, σ = RingEquiv.refl ℝ) ∧ (∀ σ : ℚ ≃+* ℚ, σ = RingEquiv.refl ℚ) ∧
    (∀ (F : Type*) [Field F], (Nat.card F).Prime → ∀ σ : F ≃+* F, σ = RingEquiv.refl F) :=
  ⟨fun _ hf hl => part_a hV hK hf hl, fun _ hf ⟨σ, _, h1, _, h3⟩ => part_b hf σ h1 h3,
    fun hid _ _ _ _ _ _ hf => part_c hV hK hid hf, aut_real, aut_rat,
    fun _ _ hp => aut_prime hp rfl⟩

end Arche.Lessons.First.G1Affine.LinesConverse
