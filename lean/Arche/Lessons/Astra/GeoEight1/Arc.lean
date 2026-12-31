import Arche.Lessons.Astra.GeoEight1.Deform
import Arche.Lessons.Astra.GeoEight1.Invert

open Complex Set MeasureTheory Topology
noncomputable section
namespace Arche.Lessons.Astra.GeoEight1.Arc
open Shared Paths Deform

variable {ε : ℂ} {ρ : ℂ → ℂ} {C : ℝ} {b : ℝ}

lemma nz (hb : b = -1 ∨ b = 1) (t : ℝ) : seg b t ≠ 0 := by
  intro e
  have ht := congrArg Complex.im e
  simp [seg] at ht
  rcases hb with rfl | rfl <;> simp [ht,seg] at e

lemma inside (hb : b = -1 ∨ b = 1) : MapsTo (invS ∘ seg b) U (cap (-b)) := by
  intro t ht
  let z := seg b t
  have hn : z ≠ 0 := nz hb t
  have hz := segment b (by rcases hb with rfl | rfl <;> norm_num) ht
  have hi : 0 < z.im := hz.1
  have h := (member b hi).mp hz
  change invS z ∈ cap (-b)
  rw [member _ (by rw [reflect]; exact div_pos hi (normSq_pos.mpr hn))]
  have e : invS z - (↑(-b) : ℂ) = b * (z-b) / z := by
    unfold invS
    have e' : (b:ℂ)^2 = 1 := by rcases hb with rfl | rfl <;> norm_num
    rw [ofReal_neg]
    field_simp
    linear_combination e'
  have nb : normSq (b:ℂ) = 1 := by rcases hb with rfl | rfl <;> norm_num
  rw [e, normSq_div, normSq_mul, nb, one_mul,reflect,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (normSq_nonneg _)

set_option maxHeartbeats 450000 in
lemma deform (d : Data ε ρ C) (hb : b = -1 ∨ b = 1) (s : ℝ) (hs : 0 ≤ s) :
    (∫ t in U, weight ε ρ b t * ((seg b t)^4)⁻¹ * ker s (invS (seg b t))) =
    ε * piece ε ρ (-b) s := by
  let p := invS ∘ seg b
  let dp := fun t => (I-b)*((seg b t)^2)⁻¹
  let q := seg (-b)
  let dq := fun _ : ℝ => I - (↑(-b) : ℂ)
  have cseg : Continuous (seg b) := by unfold seg; fun_prop
  have cp : Continuous p := by
    exact (continuous_const (y := (-1:ℂ))).div₀ cseg (nz hb)
  have cq : Continuous q := by unfold q seg; fun_prop
  have p0 : p 0 = ↑(-b) := by rcases hb with rfl | rfl <;> norm_num [p,invS,seg]
  have q0 : q 0 = ↑(-b) := by simp [q,seg]
  have hdp (t : ℝ) : HasDerivAt p (dp t) t := by
    have h := (derivSeg b t).inv (nz hb t)
    unfold p invS dp
    simp only [Function.comp_def, neg_div, one_div]
    convert h.neg using 1
    ring
  have hq := segment (-b) (by rcases hb with rfl | rfl <;> norm_num)
  obtain ⟨G,hG⟩ := primitive (analytic d (-b) s)
  have ip := pathInt d (-b) s hs p dp (inside hb) cp.continuousOn (by
    exact ((continuous_const (y := I-(b:ℂ))).mul ((cseg.pow 2).inv₀ (fun t => pow_ne_zero _ (nz hb t)))).continuousOn)
  have iq := pathInt d (-b) s hs q dq hq cq.continuousOn continuousOn_const
  have h := Deform.compare hG (small d (-b) s hs) p q dp dq (inside hb) hq
    (by rw [← p0]; exact cp.continuousWithinAt.tendsto) (by rw [← q0]; exact cq.continuousWithinAt.tendsto)
    (fun t _ => hdp t) (fun t _ => derivSeg _ t) ip iq
  have he : p 1 = q 1 := by simp [p,q,seg,invS]
  rw [he, sub_self, sub_eq_zero] at h
  have eq : piece ε ρ (-b) s = ∫ t in U, dq t * integrand ε ρ (-b) s (q t) := by
    simp only [piece,dq,q,integrand,weight,mul_assoc]
  rw [eq,← h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have hz : seg b t ∈ H := by simpa [seg,H] using ht.1
  unfold weight dp integrand p
  simp only [Function.comp_apply,ofReal_neg]
  rw [mul_assoc (I-b) (Phi _ _ _), Invert.flip d b hb _ hz]
  ring

end Arche.Lessons.Astra.GeoEight1.Arc
