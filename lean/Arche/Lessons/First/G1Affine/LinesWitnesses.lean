import Arche.Lessons.First.G1Affine.LinesConverse
import Arche.Developments.PointsWithoutOrigin.Claim5
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

namespace Arche.Lessons.First.G1Affine.LinesWitnesses

open Lines LinesConverse
open Arche.Developments.PointsWithoutOrigin

/-!
Two refuted claims next to the fundamental theorem of affine geometry: conjugation of both
coordinates of `ℂ²` keeps lines and is not affine, and over the field with two elements every
bijection keeps lines.
-/

section Coordinates
variable {K : Type*} [Field K]

/-- The automorphism `σ` applied to both coordinates. -/
def both (σ : K ≃+* K) (x : K × K) : K × K := (σ x.1, σ x.2)

theorem both_bijective (σ : K ≃+* K) : Function.Bijective (both σ) :=
  σ.bijective.prodMap σ.bijective

/-- The line `p + K v` is sent to the set of all `f(p) + σ(t) f(v)`, the line `f(p) + K f(v)`. -/
theorem both_line (σ : K ≃+* K) (p v : K × K) :
    both σ '' line K p v = line K (both σ p) (both σ v) := by
  ext R
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨σ t, by simp [both]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨σ.symm t, rfl⟩, by simp [both]⟩

theorem both_keepsLines (σ : K ≃+* K) : KeepsLines K K (both σ) := by
  rintro _ ⟨p, v, hv, rfl⟩
  refine ⟨both σ p, both σ v, fun h => hv ((both_bijective σ).1 ?_), both_line σ p v⟩
  rw [h]
  simp [both, Prod.ext_iff]

/-- If `σ` moves `a`, the map is not affine: since `f(0) = 0` it would be linear, but
`f(a, 0) = (σ(a), 0)` and `a f(1, 0) = (a, 0)`. -/
theorem both_not_affine (σ : K ≃+* K) {a : K} (ha : σ a ≠ a) : ¬ IsAffine K (both σ) := by
  rintro ⟨L, hL⟩
  have h0 : ∀ v : K × K, both σ v = L v := fun v => by simpa [both, Prod.ext_iff] using hL 0 v
  have h1 : both σ (a • ((1, 0) : K × K)) = a • both σ (1, 0) := by rw [h0, h0, map_smul]
  exact ha (by simpa [both] using congrArg Prod.fst h1)

/-- Every automorphism except the identity gives an example. -/
theorem both_example (σ : K ≃+* K) (h : σ ≠ RingEquiv.refl K) :
    Function.Bijective (both σ) ∧ KeepsLines K K (both σ) ∧ ¬ IsAffine K (both σ) := by
  obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by
    by_contra hc
    push Not at hc
    exact h (RingEquiv.ext hc)
  exact ⟨both_bijective σ, both_keepsLines σ, both_not_affine σ ha⟩

theorem rank_plane : 2 ≤ Module.rank K (K × K) := by
  rw [rank_prod', Module.rank_self, one_add_one_eq_two]

/-- What is true: the claim holds if the identity is the only automorphism, by `geo.affine.lines`
(c). -/
theorem claim_of_rigid (hK : 2 < Cardinal.mk K) (h : ∀ σ : K ≃+* K, σ = RingEquiv.refl K)
    (f : K × K → K × K) (hf : Function.Bijective f) (hl : KeepsLines K K f) : IsAffine K f :=
  (part_c (V := K × K) (W := K × K) rank_plane hK h hf).1 hl

end Coordinates

/-- Complex conjugation as an automorphism of the field `ℂ`. -/
noncomputable def conjAut : ℂ ≃+* ℂ := starRingAut

/-- `f(z, w) = (z̄, w̄)`. -/
def conjBoth (x : ℂ × ℂ) : ℂ × ℂ := (star x.1, star x.2)

theorem conjBoth_eq : conjBoth = both conjAut := rfl

theorem conjAut_I : conjAut Complex.I ≠ Complex.I := by
  change star Complex.I ≠ Complex.I
  intro h
  have h1 := congrArg Complex.im h
  simp at h1
  norm_num at h1

theorem two_lt_of_infinite (F : Type) [Infinite F] : 2 < Cardinal.mk F :=
  (Cardinal.natCast_lt_aleph0 (n := 2)).trans_le (Cardinal.aleph0_le_mk F)

theorem conjBoth_line (p v : ℂ × ℂ) :
    conjBoth '' line ℂ p v = line ℂ (conjBoth p) (conjBoth v) := both_line conjAut p v

theorem conjBoth_bijective : Function.Bijective conjBoth := both_bijective conjAut

theorem conjBoth_keepsLines : KeepsLines ℂ ℂ conjBoth := both_keepsLines conjAut

/-- `f(i, 0) = (-i, 0)`, and `i f(1, 0) = (i, 0)`. -/
theorem conjBoth_not_affine : ¬ IsAffine ℂ conjBoth := both_not_affine conjAut conjAut_I

/-- Certificate for `geo.affine.false-lines.witness`. -/
theorem conjugation :
    -- `f(z, w) = (z̄, w̄)` is a bijection of `ℂ²` that sends lines to lines and is not affine
    (Function.Bijective conjBoth ∧
      (∀ p v : ℂ × ℂ, conjBoth '' line ℂ p v = line ℂ (conjBoth p) (conjBoth v)) ∧
      KeepsLines ℂ ℂ conjBoth ∧
      ¬ IsAffine ℂ conjBoth) ∧
    -- so the claim `geo.affine.false-lines` is false
    (¬ ∀ (K : Type) [Field K], 2 < Cardinal.mk K → ∀ f : K × K → K × K,
      Function.Bijective f → KeepsLines K K f → IsAffine K f) ∧
    -- what is true: a field with more than two elements satisfies the claim iff the identity is its
    -- only automorphism; if `σ` is another one, then `σ` on both coordinates is an example
    (∀ (K : Type*) [Field K], 2 < Cardinal.mk K →
      ((∀ f : K × K → K × K, Function.Bijective f → KeepsLines K K f → IsAffine K f) ↔
        ∀ σ : K ≃+* K, σ = RingEquiv.refl K)) ∧
    (∀ (K : Type*) [Field K] (σ : K ≃+* K), σ ≠ RingEquiv.refl K →
      Function.Bijective (both σ) ∧ KeepsLines K K (both σ) ∧ ¬ IsAffine K (both σ)) ∧
    -- in particular `ℝ` satisfies it
    (∀ f : ℝ × ℝ → ℝ × ℝ, Function.Bijective f → KeepsLines ℝ ℝ f → IsAffine ℝ f) := by
  refine ⟨⟨conjBoth_bijective, conjBoth_line, conjBoth_keepsLines, conjBoth_not_affine⟩,
    fun h => ?_, fun K _ hK => ⟨fun h σ => ?_, claim_of_rigid hK⟩,
    fun K _ σ h => both_example σ h,
    claim_of_rigid (two_lt_of_infinite ℝ) aut_real⟩
  · exact conjBoth_not_affine
      (h ℂ (two_lt_of_infinite ℂ) conjBoth conjBoth_bijective conjBoth_keepsLines)
  · by_contra hne
    obtain ⟨h1, h2, h3⟩ := both_example σ hne
    exact h3 (h _ h1 h2)

/-! ### The field with two elements -/

section Two
variable {V V' X Y : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddTorsor V X]
  [AddCommGroup V'] [Module (ZMod 2) V'] [AddTorsor V' Y]

/-- A line consists of two points. -/
theorem line_two (P : X) (v : V) : line (ZMod 2) P v = {P, v +ᵥ P} := by
  ext R
  constructor
  · rintro ⟨t, rfl⟩
    obtain rfl | rfl : t = 0 ∨ t = 1 := by revert t; decide
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
  · rintro (rfl | rfl)
    · exact self_mem_line _ _
    · exact vadd_mem_line _ _

/-- The lines are exactly the sets of two different points. -/
theorem isLine_two_iff (s : Set X) : IsLine (ZMod 2) s ↔ ∃ P Q : X, P ≠ Q ∧ s = {P, Q} := by
  constructor
  · rintro ⟨P, v, hv, rfl⟩
    exact ⟨P, v +ᵥ P, fun h => hv (by simpa using (congrArg (· -ᵥ P) h).symm), line_two P v⟩
  · rintro ⟨P, Q, h, rfl⟩
    exact ⟨P, Q -ᵥ P, fun e => h (vsub_eq_zero_iff_eq.1 e).symm, by rw [line_two, vsub_vadd]⟩

/-- So every bijection sends lines to lines. -/
theorem keepsLines_two {f : X → Y} (hf : Function.Bijective f) :
    KeepsLines (ZMod 2) (ZMod 2) f := by
  intro s hs
  obtain ⟨P, Q, h, rfl⟩ := (isLine_two_iff s).1 hs
  exact (isLine_two_iff _).2 ⟨f P, f Q, hf.1.ne h, Set.image_pair f P Q⟩

end Two

/-- The space `K³` over the field `K` with two elements. -/
abbrev Cube : Type := Fin 3 → ZMod 2

/-- The plane `K²` over the field `K` with two elements. -/
abbrev Square : Type := ZMod 2 × ZMod 2

/-- The map that exchanges `0` and `e_1 = (1, 0, 0)` and fixes the other six points. -/
def exchange : Cube ≃ Cube := Equiv.swap 0 ![1, 0, 0]

/-- The point `0` is the average `e_2 + e_3 + (e_2 + e_3)` with the weights `1, 1, 1`. The three
points are fixed by the exchange, but `0` is not. -/
theorem exchange_not_affine : ¬ IsAffine (ZMod 2) exchange := by
  intro h
  have h1 := ((Claim5.certificate (ZMod 2) Cube Cube Cube Cube exchange).1.2 h) 3 ![1, 1, 1]
    ![![0, 1, 0], ![0, 0, 1], ![0, 1, 1]] (by decide) 0 0
  have h2 : (fun i => exchange ((![![0, 1, 0], ![0, 0, 1], ![0, 1, 1]] : Fin 3 → Cube) i))
      = ![![0, 1, 0], ![0, 0, 1], ![0, 1, 1]] := by decide
  have h3 : Claim2.average (![1, 1, 1] : Fin 3 → ZMod 2)
      (![![0, 1, 0], ![0, 0, 1], ![0, 1, 1]] : Fin 3 → Cube) (0 : Cube) = 0 := by decide
  rw [h2, h3] at h1
  revert h1
  decide

/-- The affine map of the plane `K²` with `0 ↦ P`, `e_1 ↦ Q`, `e_2 ↦ R`. -/
def frameMap (P Q R : Square) (x : Square) : Square := x.1 • (Q - P) + x.2 • (R - P) + P

/-- The ordered triples of different points of the plane `K²`. -/
abbrev Frames : Type := {T : Square × Square × Square // T.1 ≠ T.2.1 ∧ T.1 ≠ T.2.2 ∧ T.2.1 ≠ T.2.2}

/-- Any three different points of the plane with four points are a frame: the affine map that sends
`0, e_1, e_2` to them is bijective. -/
theorem frameMap_bijective : ∀ T : Frames,
    Function.Bijective (frameMap T.1.1 T.1.2.1 T.1.2.2) := by
  intro T
  refine Finite.injective_iff_bijective.1 ?_
  revert T
  unfold Function.Injective
  decide

theorem frameMap_affine (P Q R : Square) : IsAffine (ZMod 2) (frameMap P Q R) := by
  refine ⟨(LinearMap.fst _ _ _).smulRight (Q - P) + (LinearMap.snd _ _ _).smulRight (R - P), ?_⟩
  intro x v
  simp only [frameMap, vadd_eq_add, LinearMap.add_apply, LinearMap.smulRight_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, Prod.fst_add, Prod.snd_add]
  module

/-- Every bijection of the plane with four points is affine, by counting: there are `24` ordered
frames, they give `24` different bijective affine maps, and there are only `24` bijections. -/
theorem square_affine (f : Square ≃ Square) : IsAffine (ZMod 2) f := by
  let F : Frames → (Square ≃ Square) := fun T => Equiv.ofBijective _ (frameMap_bijective T)
  have hF : Function.Injective F := by
    rintro ⟨⟨P, Q, R⟩, h⟩ ⟨⟨P', Q', R'⟩, h'⟩ e
    have e1 : ∀ x, frameMap P Q R x = frameMap P' Q' R' x := fun x => congrArg (fun g => g x) e
    have h0 := e1 (0, 0)
    have h1 := e1 (1, 0)
    have h2 := e1 (0, 1)
    simp only [frameMap, zero_smul, one_smul, zero_add, add_zero, sub_add_cancel] at h0 h1 h2
    subst h0 h1 h2
    rfl
  have hcard : Fintype.card Frames = Fintype.card (Square ≃ Square) := by
    have h1 : Fintype.card Frames = 24 := by decide
    have h2 : Fintype.card (Square ≃ Square) = 24 := by
      rw [Fintype.card_perm]
      decide
    rw [h1, h2]
  obtain ⟨T, rfl⟩ := ((Fintype.bijective_iff_injective_and_card F).2 ⟨hF, hcard⟩).2 f
  exact frameMap_affine _ _ _

/-- Certificate for `geo.affine.false-eight.witness`. -/
theorem eight :
    -- the field with two elements has no automorphism except the identity, and `K³` has dimension at
    -- least 2 and eight points
    (∀ σ : ZMod 2 ≃+* ZMod 2, σ = RingEquiv.refl (ZMod 2)) ∧
    2 ≤ Module.rank (ZMod 2) Cube ∧ Fintype.card Cube = 8 ∧
    -- the lines are the sets of two different points, so every bijection keeps lines
    (∀ s : Set Cube, IsLine (ZMod 2) s ↔ ∃ P Q : Cube, P ≠ Q ∧ s = {P, Q}) ∧
    (∀ f : Cube → Cube, Function.Bijective f → KeepsLines (ZMod 2) (ZMod 2) f) ∧
    -- the exchange of `0` and `e_1` fixes the other six points and is not affine
    (exchange 0 = ![1, 0, 0] ∧ exchange ![1, 0, 0] = 0 ∧
      (∀ x : Cube, x ≠ 0 → x ≠ ![1, 0, 0] → exchange x = x) ∧ ¬ IsAffine (ZMod 2) exchange) ∧
    -- so the claim `geo.affine.false-eight` is false
    (¬ ∀ (K V X : Type) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X],
      (∀ σ : K ≃+* K, σ = RingEquiv.refl K) → 2 ≤ Module.rank K V →
      ∀ f : X → X, Function.Bijective f → KeepsLines K K f → IsAffine K f) ∧
    -- what is true: the claim holds if `K` has more than two elements
    (∀ (K V X : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X],
      2 < Cardinal.mk K → (∀ σ : K ≃+* K, σ = RingEquiv.refl K) → 2 ≤ Module.rank K V →
      ∀ f : X → X, Function.Bijective f → KeepsLines K K f → IsAffine K f) ∧
    -- and it holds in the plane with four points, by the count `4 * 3 * 2 = 24`
    (∀ f : Square → Square, Function.Bijective f → IsAffine (ZMod 2) f) := by
  have hid : ∀ σ : ZMod 2 ≃+* ZMod 2, σ = RingEquiv.refl (ZMod 2) :=
    aut_prime Nat.prime_two (Nat.card_zmod 2)
  have hr : 2 ≤ Module.rank (ZMod 2) Cube := by
    rw [rank_fin_fun]
    exact_mod_cast (by norm_num : 2 ≤ 3)
  refine ⟨hid, hr, by decide, isLine_two_iff, fun f hf => keepsLines_two hf,
    ⟨by decide, by decide, by decide, exchange_not_affine⟩, fun h => ?_,
    fun K V X _ _ _ _ hK hσ hV f hf => (part_c hV hK hσ hf).1,
    fun f hf => square_affine (Equiv.ofBijective f hf)⟩
  exact exchange_not_affine (h (ZMod 2) Cube Cube hid hr exchange exchange.bijective
    (keepsLines_two exchange.bijective))

end Arche.Lessons.First.G1Affine.LinesWitnesses
