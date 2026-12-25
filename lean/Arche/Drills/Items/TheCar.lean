import Arche.Drills.Items.TwoRails
import Arche.Lessons.First.G1Affine.Averages
import Arche.Lessons.First.G1Infinity.Sleepers
import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificates for the drills of `library/drills/dev.geo.infinity.cross-ratio.the-car.yaml`.

The real line with its point at infinity is `ℙ ℝ (ℝ × ℝ)`, as in `G1Infinity.Sleepers`: the number `x`
is the point `pt x`, given by the vector `(1, x)`, and `inf` is the point at infinity, given by `(0, 1)`.
The projective map of a linear bijection `T` is `pmap T`, and `cr` is the cross ratio, both as in
`G1Infinity.CrossRatio`.
-/

namespace Arche.Drills.Items.TheCar

open Module Filter Topology
open scoped LinearAlgebra.Projectivization OnePoint
open Arche.Lessons.First.G1Affine.Averages (IsAffine)
open Arche.Lessons.First.G1Affine.Thales (IsRatio)
open Arche.Lessons.First.G1Infinity.CrossRatio
open Arche.Lessons.First.G1Infinity.Sleepers (pt inf isPt_inf inf_ne pt_ne inf_or_pt cr_inf cr_pt
  finrank_plane)

/-! ### One road, one formula -/

/-- The place in the picture at which the post with the number `s` is seen. -/
noncomputable def seen (α γ δ s : ℝ) : ℝ := δ * s / (α + γ * s)

/-- Two posts, seen at places different from `0`, give two equations of the first degree. -/
theorem seen_eq {α γ δ s x : ℝ} (hx : x ≠ 0) (h : seen α γ δ s = x) :
    α + γ * s ≠ 0 ∧ x * (α + γ * s) = δ * s := by
  have h0 : α + γ * s ≠ 0 := by
    intro h0
    rw [seen, h0, div_zero] at h
    exact hx h.symm
  exact ⟨h0, ((div_eq_iff h0).1 h).symm⟩

/-- `next-post`. Let the posts `1` and `2` be seen at `12` and `16` (the post `0` is always seen at
`0`). Then `α = γ` and `δ = 24γ`, and the post `s` is seen at `24s / (1 + s)`. So the post `3`, which is
the fourth one, is seen at `18`; for growing `s` the places grow and come as near to `24` as one likes,
without reaching it; and `7` is the only number `s` with the place `21`. Such numbers `α, γ, δ`
exist. -/
theorem next_post :
    (∀ α γ δ : ℝ, seen α γ δ 0 = 0 → seen α γ δ 1 = 12 → seen α γ δ 2 = 16 →
      seen α γ δ 3 = 18 ∧
      (Tendsto (seen α γ δ) atTop (𝓝 24) ∧ StrictMonoOn (seen α γ δ) (Set.Ici 0) ∧
        ∀ s, 0 ≤ s → seen α γ δ s < 24) ∧
      (∀ s, seen α γ δ s = 21 ↔ s = 7) ∧
      (12 * (α + γ) = δ ∧ 16 * (α + 2 * γ) = 2 * δ ∧ α = γ ∧ δ = 24 * γ ∧
        ∀ s, seen α γ δ s = 24 * s / (1 + s))) ∧
    ∃ α γ δ : ℝ, seen α γ δ 0 = 0 ∧ seen α γ δ 1 = 12 ∧ seen α γ δ 2 = 16 := by
  refine ⟨fun α γ δ _ h1 h2 => ?_, 1, 1, 24, by norm_num [seen], by norm_num [seen],
    by norm_num [seen]⟩
  obtain ⟨n1, e1⟩ := seen_eq (by norm_num) h1
  obtain ⟨-, e2⟩ := seen_eq (by norm_num) h2
  obtain rfl : α = γ := by linarith
  obtain rfl : δ = 24 * α := by linarith
  have hα : α ≠ 0 := by rintro rfl; simp at n1
  have key : ∀ s, seen α α (24 * α) s = 24 * s / (1 + s) := by
    intro s
    rw [seen, show 24 * α * s = α * (24 * s) by ring, show α + α * s = α * (1 + s) by ring,
      mul_div_mul_left _ _ hα]
  have key' : ∀ s, 0 ≤ s → seen α α (24 * α) s = 24 - 24 / (1 + s) := by
    intro s hs
    have : 1 + s ≠ 0 := by positivity
    rw [key]
    field_simp
    ring
  refine ⟨by rw [key]; norm_num, ⟨?_, ?_, ?_⟩, fun s => ?_, by linarith, by linarith, rfl, rfl, key⟩
  · have h : Tendsto (fun s : ℝ => 24 - 24 / (1 + s)) atTop (𝓝 (24 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with s hs
    exact (key' s hs).symm
  · intro s hs t ht hst
    have hs : 0 ≤ s := hs
    have ht : 0 ≤ t := ht
    rw [key' s hs, key' t ht]
    have : 24 / (1 + t) < 24 / (1 + s) := by gcongr
    linarith
  · intro s hs
    have : 0 < 24 / (1 + s) := by positivity
    rw [key' s hs]
    linarith
  · constructor
    · intro h
      obtain ⟨-, h⟩ := seen_eq (by norm_num) h
      have : α * (s - 7) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left hα]
    · rintro rfl
      rw [key]
      norm_num

/-- The map `G` of the completed line is given by the formula `num x / den x`, wherever this is
defined. -/
def Gives (G : ℙ ℝ (ℝ × ℝ) → ℙ ℝ (ℝ × ℝ)) (num den : ℝ → ℝ) : Prop :=
  ∀ x, den x ≠ 0 → G (pt x) = pt (num x / den x)

/-- The formula `num x / den x` comes from an invertible matrix. -/
def FromMatrix (num den : ℝ → ℝ) : Prop :=
  ∃ T : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ), Gives (pmap T) num den

/-- The linear map with the entries `a, b, c, d`, with the height first: the vector `(1, x)` goes to
`(cx + d, ax + b)`. -/
noncomputable def matrixMap (a b c d : ℝ) (h : a * d - b * c ≠ 0) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (d * p.1 + c * p.2, b * p.1 + a * p.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' r p := by ext <;> simp <;> ring
  invFun p := ((a * p.1 - c * p.2) / (a * d - b * c), (d * p.2 - b * p.1) / (a * d - b * c))
  left_inv p := by ext <;> simp only <;> rw [div_eq_iff h] <;> ring
  right_inv p := by
    ext <;> simp only [mul_div_assoc', ← add_div] <;> rw [div_eq_iff h] <;> ring

/-- If `ad - bc ≠ 0`, the map of the matrix is given by the formula; a number with the denominator `0`
goes to infinity, and infinity goes to `a / c`, or to infinity if `c = 0`. -/
theorem matrixMap_gives (a b c d : ℝ) (h : a * d - b * c ≠ 0) :
    Gives (pmap (matrixMap a b c d h)) (fun x => a * x + b) (fun x => c * x + d) ∧
    (∀ x, c * x + d = 0 → pmap (matrixMap a b c d h) (pt x) = inf) ∧
    (c ≠ 0 → pmap (matrixMap a b c d h) inf = pt (a / c)) ∧
    (c = 0 → pmap (matrixMap a b c d h) inf = inf) := by
  have hx : ∀ x : ℝ, IsPt (pmap (matrixMap a b c d h) (pt x)) (c * x + d, a * x + b) := fun x => by
    convert (isPt_hat (K := ℝ) (0 : ℝ) x).pmap (matrixMap a b c d h) using 1
    ext <;> simp [matrixMap] <;> ring
  have hi : IsPt (pmap (matrixMap a b c d h) inf) (c, a) := by
    convert isPt_inf.pmap (matrixMap a b c d h) using 1
    ext <;> simp [matrixMap]
  have fin : ∀ {P : ℙ ℝ (ℝ × ℝ)} {u v : ℝ}, IsPt P (u, v) → u ≠ 0 → P = pt (v / u) := by
    intro P u v hP hu
    refine (hP.smul (inv_ne_zero hu)).eq ?_
    convert isPt_hat (K := ℝ) (0 : ℝ) (v / u) using 1
    ext
    · simp [hu]
    · simp [div_eq_inv_mul]
  have infi : ∀ {P : ℙ ℝ (ℝ × ℝ)} {v : ℝ}, IsPt P (0, v) → P = inf := by
    intro P v hP
    refine IsPt.eq (w := ((0 : ℝ), (1 : ℝ))) (IsPt.of_smul (c := v) ?_) isPt_inf
    simpa using hP
  refine ⟨fun x h0 => fin (hx x) h0, fun x h0 => ?_, fun h0 => fin hi h0, fun h0 => ?_⟩
  · have := hx x
    rw [h0] at this
    exact infi this
  · exact infi (v := a) (by simpa only [h0] using hi)

/-- If `ad - bc = 0`, the formula has the same value wherever it is defined, so no injective map is
given by it. -/
theorem not_injective (a b c d : ℝ) (h : a * d - b * c = 0) (hcd : ¬ (c = 0 ∧ d = 0)) :
    ¬ ∃ G, Function.Injective G ∧ Gives G (fun x => a * x + b) (fun x => c * x + d) := by
  rintro ⟨G, hG, hf⟩
  obtain ⟨x, y, hxy, hx, hy⟩ : ∃ x y : ℝ, x ≠ y ∧ c * x + d ≠ 0 ∧ c * y + d ≠ 0 := by
    by_cases hc : c = 0
    · have hd : d ≠ 0 := fun hd => hcd ⟨hc, hd⟩
      exact ⟨0, 1, by norm_num, by simpa [hc] using hd, by simpa [hc] using hd⟩
    · refine ⟨(c - d) / c, (2 * c - d) / c, fun e => hc ?_, ?_, ?_⟩
      · rw [div_left_inj₀ hc] at e
        linarith
      · rw [mul_div_cancel₀ _ hc]; simpa using hc
      · rw [mul_div_cancel₀ _ hc]; simpa using hc
  refine pt_ne hxy (hG ?_)
  rw [hf x hx, hf y hy]
  congr 1
  rw [div_eq_div_iff hx hy]
  linear_combination (x - y) * h

/-- `which-are-projective`. The formulas `0`, `2` and `4` come from invertible matrices, and the map
is a bijection of the completed line. The formulas `1` and `3` are not even formulas of an injective map,
whatever value one takes at the places where the formula is not defined.
Then the explanation. For any numbers `a, b, c, d`, where `c` and `d` are not both `0`, the formula
`(ax + b) / (cx + d)` comes from an invertible matrix exactly if `ad - bc ≠ 0`. This number is `5`, `0`,
`-1` and `3`. The second formula is `2` for each `x ≠ -2`, and for `x = -2` the denominator is `0`. And
`x²` is `1` for `1` and for `-1`. -/
theorem which_are_projective :
    (FromMatrix (fun x => 2 * x + 1) (fun x => x + 3) ∧
      (¬ ∃ G, Function.Injective G ∧ Gives G (fun x => 2 * x + 4) (fun x => x + 2)) ∧
      FromMatrix (fun _ => 1) (fun x => x) ∧
      (¬ ∃ G, Function.Injective G ∧ Gives G (fun x => x ^ 2) (fun _ => 1)) ∧
      FromMatrix (fun x => 3 * x - 5) (fun _ => 1)) ∧
    (∀ T : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ), Function.Bijective (pmap T)) ∧
    (∀ a b c d : ℝ, ¬ (c = 0 ∧ d = 0) →
      (FromMatrix (fun x => a * x + b) (fun x => c * x + d) ↔ a * d - b * c ≠ 0)) ∧
    ((2 * 3 - 1 * 1 : ℝ) = 5 ∧ (2 * 2 - 4 * 1 : ℝ) = 0 ∧ (0 * 0 - 1 * 1 : ℝ) = -1 ∧
      (3 * 1 - -5 * 0 : ℝ) = 3) ∧
    (∀ x : ℝ, x ≠ -2 → (2 * x + 4) / (x + 2) = 2) ∧ (-2 + 2 : ℝ) = 0 ∧
    ((1 : ℝ) ^ 2 = 1 ∧ (-1 : ℝ) ^ 2 = 1) := by
  have yes : ∀ a b c d : ℝ, a * d - b * c ≠ 0 →
      FromMatrix (fun x => a * x + b) (fun x => c * x + d) :=
    fun a b c d h => ⟨_, (matrixMap_gives a b c d h).1⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun T => ⟨pmap_injective T, fun P => ?_⟩, fun a b c d hcd =>
    ⟨fun ⟨T, hT⟩ h => not_injective a b c d h hcd ⟨_, pmap_injective T, hT⟩, yes a b c d⟩,
    by norm_num, fun x hx => ?_, by norm_num, by norm_num⟩
  · simpa using yes 2 1 1 3 (by norm_num)
  · simpa using not_injective 2 4 1 2 (by norm_num) (by norm_num)
  · simpa using yes 0 1 1 0 (by norm_num)
  · rintro ⟨G, hG, hf⟩
    refine pt_ne (show (1 : ℝ) ≠ -1 by norm_num) (hG ?_)
    rw [hf 1 one_ne_zero, hf (-1) one_ne_zero]
    norm_num
  · simpa [sub_eq_add_neg] using yes 3 (-5) 0 1 (by norm_num)
  · obtain ⟨w, hw⟩ := IsPt.exists P
    have h0 : T.symm w ≠ 0 := fun h => hw.1 (by simpa using h)
    refine ⟨Projectivization.mk ℝ (T.symm w) h0, ?_⟩
    have : IsPt (Projectivization.mk ℝ (T.symm w) h0) (T.symm w) := ⟨h0, rfl⟩
    have := this.pmap T
    rw [T.apply_symm_apply] at this
    exact this.eq hw
  · have : x + 2 ≠ 0 := fun h => hx (by linarith)
    rw [div_eq_iff this]
    ring

/-- `a-forged-photograph`. No numbers `α, γ, δ` give the places `0, 10, 15, 19` to the sleepers
`0, 1, 2, 3`. If the sleepers `1` and `2` are seen at `10` and `15`, then `α = 2γ` and `δ = 30γ`, and the
sleeper `3` is seen at `18`; and this does occur. Nor does it help to give another number `m` to the
first of the four sleepers: if it is really seen at `0`, its number is `0`. -/
theorem a_forged_photograph :
    (¬ ∃ α γ δ : ℝ, seen α γ δ 0 = 0 ∧ seen α γ δ 1 = 10 ∧ seen α γ δ 2 = 15 ∧
      seen α γ δ 3 = 19) ∧
    (∀ α γ δ : ℝ, seen α γ δ 1 = 10 → seen α γ δ 2 = 15 →
      10 * (α + γ) = δ ∧ 15 * (α + 2 * γ) = 2 * δ ∧ α = 2 * γ ∧ δ = 30 * γ ∧
      seen α γ δ 3 = 90 / 5 ∧ (90 / 5 : ℝ) = 18) ∧
    (∃ α γ δ : ℝ, seen α γ δ 0 = 0 ∧ seen α γ δ 1 = 10 ∧ seen α γ δ 2 = 15 ∧
      seen α γ δ 3 = 18) ∧
    (∀ α γ δ m : ℝ, α + γ * m ≠ 0 → seen α γ δ m = 0 → seen α γ δ (m + 1) = 10 → m = 0) := by
  have key : ∀ α γ δ : ℝ, seen α γ δ 1 = 10 → seen α γ δ 2 = 15 →
      10 * (α + γ) = δ ∧ 15 * (α + 2 * γ) = 2 * δ ∧ α = 2 * γ ∧ δ = 30 * γ ∧
      seen α γ δ 3 = 90 / 5 ∧ (90 / 5 : ℝ) = 18 := by
    intro α γ δ h1 h2
    obtain ⟨n1, e1⟩ := seen_eq (by norm_num) h1
    obtain ⟨-, e2⟩ := seen_eq (by norm_num) h2
    obtain rfl : α = 2 * γ := by linarith
    obtain rfl : δ = 30 * γ := by linarith
    have hγ : γ ≠ 0 := by rintro rfl; simp at n1
    refine ⟨by ring, by ring, rfl, rfl, ?_, by norm_num⟩
    rw [seen, show 2 * γ + γ * 3 = γ * 5 by ring, show 30 * γ * 3 = γ * 90 by ring,
      mul_div_mul_left _ _ hγ]
  refine ⟨?_, key, ⟨2, 1, 30, by norm_num [seen], by norm_num [seen], by norm_num [seen],
    by norm_num [seen]⟩, fun α γ δ m hm h0 h1 => ?_⟩
  · rintro ⟨α, γ, δ, -, h1, h2, h3⟩
    have := (key α γ δ h1 h2).2.2.2.2.1
    rw [h3] at this
    norm_num at this
  · rw [seen, div_eq_zero_iff] at h0
    rcases mul_eq_zero.1 (h0.resolve_right hm) with rfl | h
    · simp [seen] at h1
    · exact h

/-! ### What happens to infinity? -/

section Midpoints
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `q` is the image of `p` on the surface `S`, in a picture with the centre `0` (the lens, or the
lamp): it lies on `S` and on the line through `0` and `p`. -/
def Central (S : Set V) (p q : V) : Prop := q ∈ S ∧ ∃ t : ℝ, q = t • p

/-- `q` is the shadow of `p` on the surface `S`, in parallel light with the direction `e`. -/
def Shadow (S : Set V) (e p q : V) : Prop := q ∈ S ∧ ∃ t : ℝ, q = p + t • e

/-- The plane with the equation `φ = c`. -/
def plane (φ : V →ₗ[ℝ] ℝ) (c : ℝ) : Set V := {p | φ p = c}

theorem central_iff (ψ : V →ₗ[ℝ] ℝ) (p q : V) :
    Central (plane ψ 1) p q ↔ ψ p ≠ 0 ∧ q = (ψ p)⁻¹ • p := by
  constructor
  · rintro ⟨h, t, rfl⟩
    have h : t * ψ p = 1 := by simpa [plane] using h
    have h0 : ψ p ≠ 0 := right_ne_zero_of_mul_eq_one h
    exact ⟨h0, by rw [eq_inv_of_mul_eq_one_left h]⟩
  · rintro ⟨h0, rfl⟩
    exact ⟨by simp [plane, h0], _, rfl⟩

theorem shadow_iff (ψ : V →ₗ[ℝ] ℝ) (c : ℝ) {e : V} (he : ψ e ≠ 0) (p q : V) :
    Shadow (plane ψ c) e p q ↔ q = p + ((c - ψ p) / ψ e) • e := by
  constructor
  · rintro ⟨h, t, rfl⟩
    have h : ψ p + t * ψ e = c := by simpa [plane] using h
    rw [← h, add_sub_cancel_left, mul_div_cancel_right₀ _ he]
  · rintro rfl
    exact ⟨by simp [plane, he], _, rfl⟩

/-- A centre `0` and a plane `ψ = 1`. Let `A` and `B` not be on one line with the centre, and let `A`,
`B` and their midpoint have images `A'`, `B'`, `M'`. Then the two halves of the image are to each other
as the factors `1/ψ(A)` and `1/ψ(B)`, and `M'` is the midpoint exactly if `ψ(A) = ψ(B)`. -/
theorem central_midpoint (ψ : V →ₗ[ℝ] ℝ) {A B A' B' M' : V} (h : LinearIndependent ℝ ![A, B])
    (hA : Central (plane ψ 1) A A') (hB : Central (plane ψ 1) B B')
    (hM : Central (plane ψ 1) (midpoint ℝ A B) M') :
    ψ A • (M' - A') = ψ B • (B' - M') ∧ (M' = midpoint ℝ A' B' ↔ ψ A = ψ B) := by
  rw [central_iff] at hA hB hM
  obtain ⟨a0, rfl⟩ := hA
  obtain ⟨b0, rfl⟩ := hB
  obtain ⟨m0, rfl⟩ := hM
  have hm : midpoint ℝ A B = (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B := by
    rw [midpoint_eq_smul_add, smul_add]; norm_num
  have hψ : ψ (midpoint ℝ A B) = (ψ A + ψ B) / 2 := by
    rw [hm]; simp; ring
  rw [hψ] at m0 ⊢
  have s0 : ψ A + ψ B ≠ 0 := fun h => m0 (by rw [h, zero_div])
  rw [hm, midpoint_eq_smul_add]
  constructor
  · match_scalars <;> field_simp <;> ring
  · constructor
    · intro e
      have e' : (((ψ A + ψ B) / 2)⁻¹ * (1 / 2) - 1 / 2 * (ψ A)⁻¹) • A +
          (((ψ A + ψ B) / 2)⁻¹ * (1 / 2) - 1 / 2 * (ψ B)⁻¹) • B = 0 := by
        rw [← sub_eq_zero] at e
        rw [← e, invOf_eq_inv]
        match_scalars <;> ring
      have := (LinearIndependent.pair_iff.1 h _ _ e').1
      field_simp at this
      linarith
    · intro e
      rw [← e, invOf_eq_inv]
      match_scalars <;> field_simp <;> ring

end Midpoints

/-- `which-keep-midpoints`: the linear algebra behind the four situations, in every real vector space
(such as our space).

First part, a centre and two parallel planes (a wall and a film parallel to it). The centre is `0`, the
wall is `φ = 1` and the film `φ = k` with `k ≠ 0`. The image of `p` is `k p`, so the picture is a copy on
the scale `k`, and midpoints go to midpoints.

Second part, parallel rays (the sun). The ground is any plane `ψ = c`, and the rays have a direction
`e` that is not parallel to it. The shadow is given by one affine map of the space, and midpoints go to
midpoints, whatever the position of the fence.

Third part, a centre and two planes that are not parallel (the lamp, and the slanted screen). The
centre is `0` and the planes are `φ = 1` and `ψ = 1`, with linearly independent `φ` and `ψ`. For a
segment `AB` of the first plane whose ends and midpoint have images, the midpoint is kept exactly if
`AB` is parallel to the second plane (`ψ(B - A) = 0`). Otherwise the two halves of the image are
different, and the half on the side of `B` is `(1/ψ(B)) / (1/ψ(A))` times the other. Through each point
of the first plane there are segments that are not parallel to the second. There are such segments
between the centre and the second plane, so that each point `p` of the segment is met before its image
`tp`, that is, `t > 1`.

Fourth part: this also holds if the lamp is in the plane of the fence, for each segment that is not on
one line with the lamp. -/
theorem which_keep_midpoints {V : Type*} [AddCommGroup V] [Module ℝ V] :
    (∀ (φ : V →ₗ[ℝ] ℝ) (k : ℝ), k ≠ 0 →
      (∀ p ∈ plane φ 1, ∀ q, Central (plane φ k) p q ↔ q = AffineMap.homothety (0 : V) k p) ∧
      ∀ A ∈ plane φ 1, ∀ B ∈ plane φ 1, ∀ A' B' M', Central (plane φ k) A A' →
        Central (plane φ k) B B' → Central (plane φ k) (midpoint ℝ A B) M' →
        M' = midpoint ℝ A' B') ∧
    (∀ (ψ : V →ₗ[ℝ] ℝ) (c : ℝ) (e : V), ψ e ≠ 0 →
      (∃ f : V →ᵃ[ℝ] V, ∀ p q, Shadow (plane ψ c) e p q ↔ q = f p) ∧
      ∀ A B A' B' M', Shadow (plane ψ c) e A A' → Shadow (plane ψ c) e B B' →
        Shadow (plane ψ c) e (midpoint ℝ A B) M' → M' = midpoint ℝ A' B') ∧
    (∀ φ ψ : V →ₗ[ℝ] ℝ, LinearIndependent ℝ ![φ, ψ] →
      (∀ A ∈ plane φ 1, ∀ B ∈ plane φ 1, A ≠ B → ∀ A' B' M', Central (plane ψ 1) A A' →
        Central (plane ψ 1) B B' → Central (plane ψ 1) (midpoint ℝ A B) M' →
        (M' = midpoint ℝ A' B' ↔ ψ (B - A) = 0) ∧
        B' - M' = ((ψ B)⁻¹ / (ψ A)⁻¹) • (M' - A')) ∧
      (∀ A ∈ plane φ 1, ∃ v, ψ v ≠ 0 ∧ ∀ s : ℝ, A + s • v ∈ plane φ 1) ∧
      ∃ A ∈ plane φ 1, ∃ B ∈ plane φ 1, ∃ A' B' M' : V, ∃ a b m : ℝ, 1 < a ∧ 1 < b ∧ 1 < m ∧
        (A' ∈ plane ψ 1 ∧ A' = a • A) ∧ (B' ∈ plane ψ 1 ∧ B' = b • B) ∧
        (M' ∈ plane ψ 1 ∧ M' = m • midpoint ℝ A B) ∧ M' ≠ midpoint ℝ A' B') ∧
    (∀ (ψ : V →ₗ[ℝ] ℝ) (A B A' B' M' : V), LinearIndependent ℝ ![A, B] →
      Central (plane ψ 1) A A' → Central (plane ψ 1) B B' →
      Central (plane ψ 1) (midpoint ℝ A B) M' → (M' = midpoint ℝ A' B' ↔ ψ (B - A) = 0)) := by
  have sub0 : ∀ (ψ : V →ₗ[ℝ] ℝ) (A B : V), ψ (B - A) = 0 ↔ ψ A = ψ B := fun ψ A B => by
    rw [map_sub, sub_eq_zero, eq_comm]
  refine ⟨fun φ k hk => ?_, fun ψ c e he => ?_, fun φ ψ hi => ?_, fun ψ A B A' B' M' h hA hB hM => ?_⟩
  · have key : ∀ p ∈ plane φ 1, ∀ q,
        Central (plane φ k) p q ↔ q = AffineMap.homothety (0 : V) k p := by
      intro p hp q
      have hp : φ p = 1 := hp
      simp only [AffineMap.homothety_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
      constructor
      · rintro ⟨h, t, rfl⟩
        have h : t = k := by simpa [plane, hp] using h
        rw [h]
      · rintro rfl
        exact ⟨by simp [plane, hp], k, rfl⟩
    refine ⟨key, fun A hA B hB A' B' M' h1 h2 h3 => ?_⟩
    have hM : midpoint ℝ A B ∈ plane φ 1 := by
      have hA : φ A = 1 := hA
      have hB : φ B = 1 := hB
      simp only [plane, Set.mem_ofPred_eq, midpoint_eq_smul_add, map_smul, map_add, hA, hB]
      norm_num
    rw [(key A hA A').1 h1, (key B hB B').1 h2, (key _ hM M').1 h3, AffineMap.map_midpoint]
  · let f : V →ᵃ[ℝ] V :=
      { toFun := fun p => p + ((c - ψ p) / ψ e) • e
        linear := LinearMap.id - (ψ e)⁻¹ • ψ.smulRight e
        map_vadd' := fun p v => by
          simp only [vadd_eq_add, map_add, LinearMap.sub_apply, LinearMap.id_apply,
            LinearMap.smul_apply, LinearMap.smulRight_apply]
          match_scalars <;> field_simp; ring }
    have key : ∀ p q, Shadow (plane ψ c) e p q ↔ q = f p := fun p q => shadow_iff ψ c he p q
    refine ⟨⟨f, key⟩, fun A B A' B' M' h1 h2 h3 => ?_⟩
    rw [(key _ _).1 h1, (key _ _).1 h2, (key _ _).1 h3, AffineMap.map_midpoint]
  · -- vectors with prescribed values of the two forms
    have ex : ∀ a b : ℝ, ∃ v, φ v = a ∧ ψ v = b := by
      let F : V →ₗ[ℝ] ℝ × ℝ := φ.prod ψ
      have hF : LinearMap.range F = ⊤ := by
        by_contra hF
        obtain ⟨g, hg0, hg⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hF)
        have e1 : g (1, 0) • φ + g (0, 1) • ψ = 0 := by
          ext v
          have h1 : g (φ v, ψ v) = 0 := hg ⟨v, rfl⟩
          have h2 : ((φ v, ψ v) : ℝ × ℝ) = φ v • (1, 0) + ψ v • (0, 1) := by ext <;> simp
          rw [h2, map_add, map_smul, map_smul] at h1
          simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul]
            at h1 ⊢
          linarith
        obtain ⟨g1, g2⟩ := LinearIndependent.pair_iff.1 hi _ _ e1
        refine hg0 (LinearMap.ext fun x => ?_)
        have h2 : x = x.1 • ((1, 0) : ℝ × ℝ) + x.2 • (0, 1) := by ext <;> simp
        rw [h2, map_add, map_smul, map_smul, g1, g2]
        simp
      intro a b
      obtain ⟨v, hv⟩ := LinearMap.range_eq_top.1 hF (a, b)
      exact ⟨v, congrArg Prod.fst hv, congrArg Prod.snd hv⟩
    -- two points of the first plane are not on one line with the centre
    have ind : ∀ A ∈ plane φ 1, ∀ B ∈ plane φ 1, A ≠ B → LinearIndependent ℝ ![A, B] := by
      intro A hA B hB hAB
      have hA : φ A = 1 := hA
      have hB : φ B = 1 := hB
      refine LinearIndependent.pair_iff.2 fun s t e => ?_
      have h1 : s + t = 0 := by simpa [hA, hB] using congrArg φ e
      obtain rfl : s = -t := by linarith
      have h2 : t • (B - A) = 0 := by rw [← e]; module
      have h3 := (smul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 hAB.symm)
      simp [h3]
    refine ⟨fun A hA B hB hAB A' B' M' h1 h2 h3 => ?_, fun A hA => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := central_midpoint ψ (ind A hA B hB hAB) h1 h2 h3
      refine ⟨e2.trans (sub0 ψ A B).symm, ?_⟩
      have b0 := ((central_iff ψ _ _).1 h2).1
      rw [show (ψ B)⁻¹ / (ψ A)⁻¹ = (ψ B)⁻¹ * ψ A by rw [div_inv_eq_mul], mul_smul, e1,
        inv_smul_smul₀ b0]
    · obtain ⟨v, hv, hv'⟩ := ex 0 1
      have hA : φ A = 1 := hA
      exact ⟨v, by rw [hv']; exact one_ne_zero, fun s => by simp [plane, hA, hv]⟩
    · obtain ⟨A, hA, hA'⟩ := ex 1 (1 / 2)
      obtain ⟨B, hB, hB'⟩ := ex 1 (1 / 4)
      have hAB : A ≠ B := by
        rintro rfl
        rw [hA'] at hB'
        norm_num at hB'
      have hm : ψ (midpoint ℝ A B) = 3 / 8 := by
        rw [midpoint_eq_smul_add, map_smul, map_add, hA', hB']
        norm_num
      have c1 : Central (plane ψ 1) A ((2 : ℝ) • A) := ⟨by simp [plane, hA'], _, rfl⟩
      have c2 : Central (plane ψ 1) B ((4 : ℝ) • B) := ⟨by simp [plane, hB'], _, rfl⟩
      have c3 : Central (plane ψ 1) (midpoint ℝ A B) ((8 / 3 : ℝ) • midpoint ℝ A B) :=
        ⟨by simp [plane, hm], _, rfl⟩
      refine ⟨A, hA, B, hB, _, _, _, 2, 4, 8 / 3, by norm_num, by norm_num, by norm_num,
        ⟨c1.1, rfl⟩, ⟨c2.1, rfl⟩, ⟨c3.1, rfl⟩, fun h => ?_⟩
      have := (central_midpoint ψ (ind A hA B hB hAB) c1 c2 c3).2.1 h
      rw [hA', hB'] at this
      norm_num at this
  · exact (central_midpoint ψ h hA hB hM).2.trans (sub0 ψ A B).symm

section OneMidpoint
variable {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X]

/-- If `M` is the midpoint of `A` and `B`, the point at infinity `K (0, B - A)` of their line has the
cross ratio `2` with `A`, `M`, `B`. -/
theorem midpoint_infinity (O : X) {A M B : X} (hM : M = midpoint ℝ A B)
    {I : ℙ ℝ (ℝ × V)} (hI : IsPt I ((0 : ℝ), B -ᵥ A)) :
    HasCrossRatio (hat O A) (hat O M) (hat O B) I ((2 : ℝ) : OnePoint ℝ) := by
  have e : (M -ᵥ O : V) = (1 / 2 : ℝ) • (A -ᵥ O) + (1 / 2 : ℝ) • (B -ᵥ O) := by
    rw [hM, midpoint_vsub, invOf_eq_inv]
    norm_num
  have e' : (B -ᵥ A : V) = (B -ᵥ O) - (A -ᵥ O) := (vsub_sub_vsub_cancel_right B A O).symm
  refine Or.inr ⟨2, (-1 : ℝ) • (1, A -ᵥ O), (2 : ℝ) • (1, M -ᵥ O), rfl,
    (isPt_hat O A).smul (by norm_num), (isPt_hat O M).smul (by norm_num), ?_, ?_⟩
  · convert isPt_hat (K := ℝ) O B using 1
    ext
    · norm_num
    · simp only [Prod.snd_add, Prod.smul_snd, e]; module
  · convert hI using 1
    ext
    · norm_num
    · simp only [Prod.snd_add, Prod.smul_snd, e, e']; module

omit [AddTorsor V X] in
/-- A line has only one point at infinity: every vector `w ≠ 0` of its direction gives it. -/
theorem infinity_of_line (hV : finrank ℝ V = 1) {w : V} (hw : w ≠ 0) {I : ℙ ℝ (ℝ × V)}
    (hI : ∃ v, IsPt I ((0 : ℝ), v)) : IsPt I ((0 : ℝ), w) := by
  obtain ⟨v, hv⟩ := hI
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' w hw).1 hV v
  refine IsPt.of_smul (c := c) ?_
  simpa [hc] using hv

end OneMidpoint

/-- `one-midpoint`. `X` and `Y` are any two real affine lines, completed by their points at infinity
(with any origins `O` and `O'`), and `ℙ(T)` is any projective map between them. Let `A`, `M`, `B` be
different points with the images `A'`, `M'`, `B'`, none at infinity, and let `M` and `M'` be the
midpoints. Then the point at infinity `I` of `X` has the same cross ratio with `A`, `M`, `B` as the point
at infinity `I'` of `Y` with `A'`, `M'`, `B'`, and `ℙ(T)` sends `I` to `I'`. So every point of `X` goes to a
point of `Y`, this map `f` is affine and injective, and it keeps all ratios: if `Q - P` is `t` times
`S - R`, then `f(Q) - f(P)` is `t` times `f(S) - f(R)`. -/
theorem one_midpoint {V X V' Y : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X]
    [AddCommGroup V'] [Module ℝ V'] [AddTorsor V' Y] (hV : finrank ℝ V = 1)
    (hV' : finrank ℝ V' = 1) (O : X) (O' : Y) (T : (ℝ × V) ≃ₗ[ℝ] (ℝ × V'))
    {A M B : X} {A' M' B' : Y} (hAM : A ≠ M) (hAB : A ≠ B) (_hMB : M ≠ B)
    (hA : pmap T (hat O A) = hat O' A') (hM : pmap T (hat O M) = hat O' M')
    (hB : pmap T (hat O B) = hat O' B') (hmid : M = midpoint ℝ A B)
    (hmid' : M' = midpoint ℝ A' B') :
    (∀ (I : ℙ ℝ (ℝ × V)) (I' : ℙ ℝ (ℝ × V')), (∃ v, IsPt I (0, v)) → (∃ v', IsPt I' (0, v')) →
      cr (hat O A) (hat O M) (hat O B) I = cr (hat O' A') (hat O' M') (hat O' B') I' ∧
      pmap T I = I') ∧
    ∃ f : X → Y, (∀ P, pmap T (hat O P) = hat O' (f P)) ∧ IsAffine ℝ f ∧ Function.Injective f ∧
      ∀ (P Q R S : X) (t : ℝ), IsRatio (Q -ᵥ P) (S -ᵥ R) t →
        IsRatio (f Q -ᵥ f P) (f S -ᵥ f R) t := by
  have hAM' : A' ≠ M' := by
    rintro rfl
    exact hAM (hat_injective O (pmap_injective T (hA.trans hM.symm)))
  have hAB' : A' ≠ B' := by
    rintro rfl
    exact hAB (hat_injective O (pmap_injective T (hA.trans hB.symm)))
  have v0 : (B -ᵥ A : V) ≠ 0 := fun h => hAB (vsub_eq_zero_iff_eq.1 h).symm
  have v0' : (B' -ᵥ A' : V') ≠ 0 := fun h => hAB' (vsub_eq_zero_iff_eq.1 h).symm
  have main : ∀ (I : ℙ ℝ (ℝ × V)) (I' : ℙ ℝ (ℝ × V')), (∃ v, IsPt I (0, v)) →
      (∃ v', IsPt I' (0, v')) →
      cr (hat O A) (hat O M) (hat O B) I = cr (hat O' A') (hat O' M') (hat O' B') I' ∧
      pmap T I = I' := by
    intro I I' hI hI'
    have h1 := midpoint_infinity O hmid (infinity_of_line hV v0 hI)
    have h2 := midpoint_infinity O' hmid' (infinity_of_line hV' v0' hI')
    refine ⟨?_, ?_⟩
    · rw [h1.cr_eq ((hat_injective O).ne hAM), h2.cr_eq ((hat_injective O').ne hAM')]
    · have h3 := h1.pmap T
      rw [hA, hM, hB] at h3
      exact h3.point_unique ((hat_injective O').ne hAM') h2
  refine ⟨main, ?_⟩
  -- so `T` keeps the vectors of height `0`
  have height : ∀ v : V, (T (0, v)).1 = 0 := by
    intro v
    by_cases hv : v = 0
    · rw [hv, Prod.mk_zero_zero, map_zero]; rfl
    have p1 : IsPt (Projectivization.mk ℝ ((0 : ℝ), v) fun h => hv (congrArg Prod.snd h))
        ((0 : ℝ), v) := ⟨_, rfl⟩
    have p2 : IsPt (Projectivization.mk ℝ ((0 : ℝ), (B' -ᵥ A' : V'))
        fun h => v0' (congrArg Prod.snd h)) ((0 : ℝ), (B' -ᵥ A' : V')) := ⟨_, rfl⟩
    have p3 := p1.pmap T
    rw [(main _ _ ⟨_, p1⟩ ⟨_, p2⟩).2] at p3
    obtain ⟨c, -, hc⟩ := p2.exists_smul p3
    rw [hc]
    simp
  let a : ℝ := (T (1, 0)).1
  have split : ∀ v : V, T (1, v) = T (1, 0) + T (0, v) := fun v => by
    rw [← map_add]; simp
  have ha : ∀ v : V, (T (1, v)).1 = a := fun v => by
    rw [split, Prod.fst_add, height, add_zero]
  have a0 : a ≠ 0 := by
    intro h0
    have h1 := (isPt_hat (K := ℝ) O A).pmap T
    rw [hA] at h1
    obtain ⟨c, hc0, hc⟩ := (isPt_hat (K := ℝ) O' A').exists_smul h1
    have h2 := congrArg Prod.fst hc
    rw [ha, h0] at h2
    exact hc0 (by simpa using h2.symm)
  let N : V →ₗ[ℝ] V' := a⁻¹ • (LinearMap.snd ℝ ℝ V' ∘ₗ T.toLinearMap ∘ₗ LinearMap.inr ℝ ℝ V)
  have hN : ∀ v, N v = a⁻¹ • (T (0, v)).2 := fun v => rfl
  let f : X → Y := fun P => (a⁻¹ • (T (1, P -ᵥ O)).2) +ᵥ O'
  have hf : ∀ P, pmap T (hat O P) = hat O' (f P) := by
    intro P
    refine (((isPt_hat (K := ℝ) O P).pmap T).smul (inv_ne_zero a0)).eq ?_
    convert isPt_hat (K := ℝ) O' (f P) using 1
    ext
    · simp [ha, a0]
    · simp [f]
  have hinj : Function.Injective f := fun P Q h =>
    hat_injective O (pmap_injective T (by rw [hf, hf, h]))
  have haff : ∀ (P : X) (v : V), f (v +ᵥ P) = N v +ᵥ f P := by
    intro P v
    simp only [f, vadd_vadd, hN]
    rw [vadd_vsub_assoc, split (v + (P -ᵥ O)), split (P -ᵥ O)]
    congr 1
    have : ((0 : ℝ), v + (P -ᵥ O)) = (0, v) + (0, P -ᵥ O) := by simp
    rw [this, map_add]
    simp only [Prod.snd_add]
    module
  have hsub : ∀ P Q, f Q -ᵥ f P = N (Q -ᵥ P) := fun P Q => by
    have := haff P (Q -ᵥ P)
    rw [vsub_vadd] at this
    rw [this, vadd_vsub]
  refine ⟨f, hf, ⟨N, haff⟩, hinj, fun P Q R S t ⟨h0, h⟩ => ⟨fun h1 => h0 ?_, ?_⟩⟩
  · rw [hinj (vsub_eq_zero_iff_eq.1 h1), vsub_self]
  · rw [hsub, hsub, h, map_smul]

open Arche.Lessons.First.G1Infinity.Height (hInf mk_mem_hInf)

/-- The linear bijection `(h, x, y) ↦ (x + 2y - 4h, x, y)`. -/
noncomputable def vanish : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ) where
  toFun p := (p.2.1 + 2 * p.2.2 - 4 * p.1, p.2.1, p.2.2)
  map_add' p q := by ext <;> simp; ring
  map_smul' r p := by ext <;> simp; ring
  invFun p := ((p.2.1 + 2 * p.2.2 - p.1) / 4, p.2.1, p.2.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp; ring

/-- `which-line-vanishes`. The point `(x, y)` of the plane is `[1 : x : y]`, the point at infinity with
the direction `(u, v)` is `[0 : u : v]`, and `ℙ(vanish)` is the map of the drill: this is the first part.
Second part: of all points of the completed plane, those that go to infinity are exactly the points of
the completed line `x + 2y = 4h`. Among the points of the plane these are the points with `x + 2y = 4`.
Third part, the other options: `(0, 0)` goes to itself; no point of the plane with `x + 2y = 0` goes to
infinity; the point at infinity with the direction `(1, 0)` goes to the point `(1, 0)` of the plane, and
the point `(4, 0)` of the plane goes to infinity.
Fourth part, the explanation: on the line `x + 2y = 4` the numerators are not both `0`. A point at
infinity with the direction `(u, v)` goes to `(u / (u + 2v), v / (u + 2v))` if `u + 2v ≠ 0`, and to
infinity exactly if `u + 2v = 0`; so the point at infinity with the direction `(2, -1)`, which is on the
line `x + 2y = 4h`, goes to infinity too. -/
theorem which_line_vanishes :
    (∀ x y : ℝ, x + 2 * y - 4 ≠ 0 → pmap vanish (TwoRails.pt 1 x y (by simp)) =
      TwoRails.pt 1 (x / (x + 2 * y - 4)) (y / (x + 2 * y - 4)) (by simp)) ∧
    ((∀ p, pmap vanish p ∈ hInf ℝ (ℝ × ℝ) ↔ p ∈ TwoRails.eqLine 1 2 4) ∧
      ∀ x y : ℝ, pmap vanish (TwoRails.pt 1 x y (by simp)) ∈ hInf ℝ (ℝ × ℝ) ↔ x + 2 * y = 4) ∧
    (pmap vanish (TwoRails.pt 1 0 0 (by simp)) = TwoRails.pt 1 0 0 (by simp) ∧
      TwoRails.pt (1 : ℝ) 0 0 (by simp) ∉ hInf ℝ (ℝ × ℝ) ∧
      (∀ x y : ℝ, x + 2 * y = 0 →
        pmap vanish (TwoRails.pt 1 x y (by simp)) ∉ hInf ℝ (ℝ × ℝ)) ∧
      (TwoRails.pt (0 : ℝ) 1 0 (by simp) ∈ hInf ℝ (ℝ × ℝ) ∧
        pmap vanish (TwoRails.pt 0 1 0 (by simp)) = TwoRails.pt 1 1 0 (by simp) ∧
        TwoRails.pt (1 : ℝ) 1 0 (by simp) ∉ hInf ℝ (ℝ × ℝ)) ∧
      (TwoRails.pt (1 : ℝ) 4 0 (by simp) ∉ hInf ℝ (ℝ × ℝ) ∧
        pmap vanish (TwoRails.pt 1 4 0 (by simp)) ∈ hInf ℝ (ℝ × ℝ))) ∧
    ((∀ x y : ℝ, x + 2 * y = 4 → ¬ (x = 0 ∧ y = 0)) ∧
      (∀ (u v : ℝ) (h : ((0 : ℝ), u, v) ≠ 0),
        (u + 2 * v ≠ 0 → pmap vanish (TwoRails.pt 0 u v h) =
          TwoRails.pt 1 (u / (u + 2 * v)) (v / (u + 2 * v)) (by simp)) ∧
        (pmap vanish (TwoRails.pt 0 u v h) ∈ hInf ℝ (ℝ × ℝ) ↔ u + 2 * v = 0)) ∧
      TwoRails.pt (0 : ℝ) 2 (-1) (by simp) ∈ TwoRails.eqLine 1 2 4 ∧
      pmap vanish (TwoRails.pt 0 2 (-1) (by simp)) ∈ hInf ℝ (ℝ × ℝ)) := by
  have img : ∀ (h x y : ℝ) (hn : (h, x, y) ≠ 0), ∃ hn', pmap vanish (TwoRails.pt h x y hn) =
      TwoRails.pt (x + 2 * y - 4 * h) x y hn' := fun h x y hn =>
    ⟨fun e => hn (vanish.injective (e.trans vanish.map_zero.symm)), rfl⟩
  have memInf : ∀ (h x y : ℝ) (hn : (h, x, y) ≠ 0),
      TwoRails.pt h x y hn ∈ hInf ℝ (ℝ × ℝ) ↔ h = 0 := fun h x y hn => mk_mem_hInf hn
  have goes : ∀ (h x y : ℝ) (hn : (h, x, y) ≠ 0),
      pmap vanish (TwoRails.pt h x y hn) ∈ hInf ℝ (ℝ × ℝ) ↔ x + 2 * y = 4 * h := by
    intro h x y hn
    obtain ⟨hn', e⟩ := img h x y hn
    rw [e, memInf, sub_eq_zero]
  have place : ∀ (h x y : ℝ) (hn : (h, x, y) ≠ 0), x + 2 * y - 4 * h ≠ 0 →
      pmap vanish (TwoRails.pt h x y hn) = TwoRails.pt 1 (x / (x + 2 * y - 4 * h))
        (y / (x + 2 * y - 4 * h)) (by simp) := by
    intro h x y hn h0
    obtain ⟨hn', e⟩ := img h x y hn
    rw [e, TwoRails.pt_eq_iff]
    exact ⟨_, (mul_one _).symm, (mul_div_cancel₀ _ h0).symm, (mul_div_cancel₀ _ h0).symm⟩
  refine ⟨fun x y h0 => ?_, ⟨fun p => ?_, fun x y => ?_⟩,
    ⟨?_, ?_, fun x y h => ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, fun u v h => ⟨fun h0 => ?_, ?_⟩, ?_, ?_⟩
  · simpa only [mul_one] using place 1 x y (by simp) (by simpa only [mul_one] using h0)
  · induction p using Projectivization.ind with
    | h w hw =>
      obtain ⟨h, x, y⟩ := w
      change pmap vanish (TwoRails.pt h x y hw) ∈ _ ↔ TwoRails.pt h x y hw ∈ _
      rw [goes, TwoRails.pt_mem, one_mul]
  · rw [goes, mul_one]
  · rw [place 1 0 0 (by simp) (by norm_num), TwoRails.pt_eq_iff]
    exact ⟨1, by norm_num⟩
  · rw [memInf]; norm_num
  · rw [goes, h]; norm_num
  · rw [memInf]
  · rw [place 0 1 0 (by simp) (by norm_num), TwoRails.pt_eq_iff]
    exact ⟨1, by norm_num⟩
  · rw [memInf]; norm_num
  · rw [memInf]; norm_num
  · rw [goes]; norm_num
  · rintro x y h ⟨rfl, rfl⟩
    norm_num at h
  · simpa only [mul_zero, sub_zero] using place 0 u v h (by simpa only [mul_zero, sub_zero] using h0)
  · rw [goes, mul_zero]
  · rw [TwoRails.pt_mem]; norm_num
  · rw [goes]; norm_num

/-! ### Four points -/

/-- `two-cross-ratios`. The two cross ratios are `2` and `4`, and the factors in the explanation are
right. The formula of the question is the cross ratio of the definition, for all real numbers. -/
theorem two_cross_ratios :
    cr inf (pt 0) (pt 2) (pt 4) = ((2 : ℝ) : OnePoint ℝ) ∧
    cr (pt 6) (pt 0) (pt 2) (pt 4) = ((4 : ℝ) : OnePoint ℝ) ∧
    ((4 - 0) / (2 - 0) = (2 : ℝ) ∧ (2 - 6) / (4 - 6) = (2 : ℝ) ∧
      (4 - 0) / (2 - 0) * ((2 - 6) / (4 - 6)) = (4 : ℝ)) ∧
    (∀ b c d : ℝ, b ≠ c → cr inf (pt b) (pt c) (pt d) = (((d - b) / (c - b) : ℝ) : OnePoint ℝ)) ∧
    ∀ a b c d : ℝ, a ≠ b → a ≠ c → b ≠ c → d ≠ a → cr (pt a) (pt b) (pt c) (pt d) =
      (((d - b) / (c - b) * ((c - a) / (d - a)) : ℝ) : OnePoint ℝ) := by
  refine ⟨?_, ?_, by norm_num, fun b c d => cr_inf, fun a b c d => cr_pt⟩
  · rw [cr_inf (by norm_num)]; norm_num
  · rw [cr_pt (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- `where-is-the-fourth`. On the completed line, `4` is the only point `D` with `cr(∞, 3, 2, D) = -1`,
and `6` is the only one with `cr(0, 3, 2, D) = -1`. In the first case `3` is the midpoint of `2` and `4`;
in the second it is not the midpoint of `2` and `6`. -/
theorem where_is_the_fourth :
    (∀ D, cr inf (pt 3) (pt 2) D = ((-1 : ℝ) : OnePoint ℝ) ↔ D = pt 4) ∧
    (∀ D, cr (pt 0) (pt 3) (pt 2) D = ((-1 : ℝ) : OnePoint ℝ) ↔ D = pt 6) ∧
    (∀ d : ℝ, (d - 3) / (2 - 3) = -1 ↔ d = 4) ∧
    (∀ d : ℝ, d ≠ 0 → ((d - 3) / (2 - 3) * ((2 - 0) / (d - 0)) = -1 ↔ 2 * (d - 3) = d) ∧
      (2 * (d - 3) = d ↔ d = 6)) ∧
    midpoint ℝ (2 : ℝ) 4 = 3 ∧ midpoint ℝ (2 : ℝ) 6 ≠ 3 := by
  have uniq : ∀ {A B C D D' : ℙ ℝ (ℝ × ℝ)} {x : OnePoint ℝ}, A ≠ B → A ≠ C → B ≠ C →
      cr A B C D' = x → (cr A B C D = x ↔ D = D') := by
    intro A B C D D' x hAB hAC hBC h'
    refine ⟨fun h => ?_, fun h => h ▸ h'⟩
    have s := cr_spec (D := D) finrank_plane le_top le_top le_top le_top hAB hAC hBC
    have s' := cr_spec (D := D') finrank_plane le_top le_top le_top le_top hAB hAC hBC
    rw [h] at s
    rw [h'] at s'
    exact s.point_unique hAB s'
  have e : (2 - 3 : ℝ) = -1 := by norm_num
  refine ⟨fun D => uniq (inf_ne _) (inf_ne _) (pt_ne (by norm_num)) ?_,
    fun D => uniq (pt_ne (by norm_num)) (pt_ne (by norm_num)) (pt_ne (by norm_num)) ?_,
    fun d => ?_, fun d hd => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [cr_inf (by norm_num)]; norm_num
  · rw [cr_pt (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [e, div_neg, div_one]
    constructor <;> intro h <;> linarith
  · rw [e, div_neg, div_one, sub_zero, sub_zero, ← mul_div_assoc, div_eq_iff hd]
    constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · rw [midpoint_eq_smul_add]; norm_num
  · rw [midpoint_eq_smul_add]; norm_num

end Arche.Drills.Items.TheCar
