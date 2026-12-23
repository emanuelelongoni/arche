import Arche.Lessons.IntegralGeometry.Hadwiger

/-!
# Steiner's formula in the plane (`geo.integral.steiner`)

The function `K ↦ A (K + r B)` is a continuous invariant valuation. By Hadwiger's theorem it is a
combination of `χ`, `P` and `A`, and the discs give the coefficients.
-/

open MeasureTheory Set Real Metric Filter
open scoped RealInnerProductSpace ENNReal Pointwise Topology

noncomputable section

namespace Arche.Lessons.IntegralGeometry.Steiner

open Lines Body SharedA Perimeter Hadwiger

variable {K L N : Set Plane} {r s : ℝ}

/-- For a convex union, `(K ∩ L) + N = (K + N) ∩ (L + N)`. -/
theorem inter_add_eq (hK : IsBody K) (hL : IsBody L) (hN : IsBody N) (hU : Convex ℝ (K ∪ L)) :
    (K ∩ L) + N = (K + N) ∩ (L + N) := by
  refine Subset.antisymm (subset_inter (add_subset_add_right inter_subset_left)
    (add_subset_add_right inter_subset_right)) ?_
  rintro z ⟨⟨x, hx, b, hb, hz⟩, ⟨y, hy, b', hb', hz'⟩⟩
  simp only at hz hz'
  obtain ⟨w, ⟨α, β, hα, hβ, hαβ, rfl⟩, hw⟩ := exists_mem_inter hK hL hU hx hy
  refine ⟨_, hw, α • b + β • b', hN.2 hb hb' hα hβ hαβ, ?_⟩
  have : z = α • (x + b) + β • (y + b') := by rw [hz, hz', ← add_smul, hαβ, one_smul]
  simp only
  rw [this]; module

/-- `K ↦ A (K + N)` satisfies the equation of a valuation. -/
theorem A_add_valuation (hK : IsBody K) (hL : IsBody L) (hN : IsBody N) (hU : IsBody (K ∪ L)) :
    A (K ∪ L + N) + A (K ∩ L + N) = A (K + N) + A (L + N) := by
  have h1 := hU.add hN
  rw [union_add] at h1
  have := isCIV_A.val.union _ _ (hK.add hN) (hL.add hN) h1
  rwa [← inter_add_eq hK hL hN hU.2, ← union_add] at this

/-- The addition of a fixed body does not increase distances. -/
theorem dist_add_le (hK : IsBody K) (hL : IsBody L) (hKn : K.Nonempty) (hLn : L.Nonempty) :
    hausdorffDist (K + N) (L + N) ≤ hausdorffDist K L := by
  obtain ⟨h0, h1, h2⟩ := (isLeast_dist hK hL hKn hLn).1
  refine hausdorffDist_le_of_mem_dist h0 ?_ ?_
  · rintro _ ⟨x, hx, b, hb, rfl⟩
    obtain ⟨y, hy, hd⟩ := mem_add_closedBall.1 (h1 hx)
    exact ⟨y + b, add_mem_add hy hb, by simpa using hd⟩
  · rintro _ ⟨x, hx, b, hb, rfl⟩
    obtain ⟨y, hy, hd⟩ := mem_add_closedBall.1 (h2 hx)
    exact ⟨y + b, add_mem_add hy hb, by simpa using hd⟩

lemma tendsto_A_add_right {K : ℕ → Set Plane} {K₀ : Set Plane} (hK : ∀ n, IsBody (K n))
    (hK₀ : IsBody K₀) (hn : ∀ n, (K n).Nonempty) (hn₀ : K₀.Nonempty) (hN : IsBody N)
    (hNn : N.Nonempty) (hlim : Tendsto (fun n => hausdorffDist (K n) K₀) atTop (𝓝 0)) :
    Tendsto (fun n => A (K n + N)) atTop (𝓝 (A (K₀ + N))) :=
  tendsto_A (fun n => (hK n).add hN) (hK₀.add hN) (fun n => (hn n).add hNn) (hn₀.add hNn)
    (squeeze_zero (fun _ => hausdorffDist_nonneg)
      (fun n => dist_add_le (hK n) hK₀ (hn n) hn₀) hlim)

lemma motion_add (ψ : ℝ) (a : Plane) (K N : Set Plane) :
    motion ψ a '' K + rot ψ '' N = motion ψ a '' (K + N) := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x + y, add_mem_add hx hy, by simp only [motion, map_add]; abel⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, by simp only [motion, map_add]; abel⟩

/-- Step 1: `K ↦ A (K + r B)` is a continuous invariant valuation. -/
theorem isCIV_neighbourhood (hr : 0 ≤ r) : IsCIV fun K => A (K + closedBall 0 r) := by
  have hB := isBody_closedBall 0 r
  refine ⟨⟨by simp, fun K L hK hL hU => A_add_valuation hK hL hB hU⟩, fun K _ ψ a => ?_,
    fun K K₀ hK hK₀ hn hn₀ hl =>
      tendsto_A_add_right hK hK₀ hn hn₀ hB (nonempty_closedBall.2 hr) hl⟩
  have h1 : rot ψ '' closedBall (0 : Plane) r = closedBall 0 r := by
    rw [(rot ψ).image_closedBall, map_zero]
  have h2 := motion_add ψ a K (closedBall 0 r)
  rw [h1] at h2
  rw [h2, A_motion]

/-- `geo.integral.steiner.proof`: Steiner's formula. -/
theorem steiner (hK : IsBody K) (hne : K.Nonempty) (hr : 0 ≤ r) :
    A (K + closedBall 0 r) = A K + r * P K + π * r ^ 2 := by
  obtain ⟨a, b, c, h⟩ := exists_coefficients (isCIV_neighbourhood hr)
  -- Step 2: the values on the discs
  have hd : ∀ s : ℝ, 0 ≤ s → π * (s + r) ^ 2 = a + b * (2 * π * s) + c * (π * s ^ 2) := by
    intro s hs
    have h1 := h _ (isBody_closedBall 0 s)
    rwa [closedBall_add_closedBall hs hr, add_zero, A_closedBall _ (by positivity),
      χ_of_nonempty (nonempty_closedBall.2 hs), P_closedBall hs, A_closedBall _ hs, mul_one] at h1
  have hπ := pi_pos.ne'
  have h0 := hd 0 le_rfl
  have h1 := hd 1 zero_le_one
  have h2 := hd 2 zero_le_two
  have ha : a = π * r ^ 2 := by linarith
  have hc : c = 1 := by
    apply mul_left_cancel₀ hπ
    linarith
  have hb : b = r := by
    apply mul_left_cancel₀ hπ
    rw [ha, hc] at h1
    linarith
  rw [h K hK, χ_of_nonempty hne, ha, hb, hc]
  ring

end Arche.Lessons.IntegralGeometry.Steiner
