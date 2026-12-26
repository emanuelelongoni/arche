import Arche.Lessons.CircleMaps.Arnold
import Arche.Lessons.Next.N14Fixed.Multiplier

/-! The two clocks. Subtract one full turn from the second iterate to study the
return near zero, both for attraction and for the crossing as the rate varies. -/
namespace Arche.Lessons.Astra.TopCircle3.Locked

open Arche.Lessons.CircleMaps Arche.Lessons.CircleMaps.Shared
open Arche.Lessons.CircleMaps.Arnold
open Arche.Lessons.Next.N14Fixed Arche.Lessons.Next.N14Fixed.Shared
open Filter Topology Function Real Set

noncomputable section

variable {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1)

theorem at_zero (b : ℝ) : F (1/2) b 0 = 1/2 := by simp [F]

theorem at_half (b : ℝ) : F (1/2) b (1/2) = 1 := by
  unfold F
  rw [show 2 * π * (1/2) = π by ring, sin_pi]
  ring

theorem even_steps (n : ℕ) : (F (1/2) b)^[2*n] 0 = (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, iterate_add_apply]
    change (F (1/2) b)^[2*n] (F (1/2) b (F (1/2) b 0)) = _
    rw [at_zero, at_half]
    have h := (show Function.Commute (F (1/2) b) (fun x => x+1) from F_one (1/2) b).iterate_left (2*n) 0
    simp only [zero_add, ih] at h
    simpa using h

theorem half_rot {a x : ℝ} (hx : F a b (F a b x) = x + 1) :
    rot h0 h1 a = 1/2 := by
  have hf := Continuity.fractions (L h0 h1 a) 2 1 (by decide)
  norm_num at hf
  unfold rot
  refine le_antisymm (not_lt.mp fun h => ?_) (not_lt.mp fun h => ?_)
  · exact (hf.1.mp h x).ne hx.symm
  · exact (hf.2.mp h x).ne hx

/-- The return map in a chart about zero. -/
def R (a b x : ℝ) := F a b (F a b x) - 1

theorem fixed (b : ℝ) : R (1/2) b 0 = 0 := by
  rw [R, at_zero, at_half, sub_self]

theorem derivatives (b : ℝ) :
    HasDerivAt (F (1/2) b) (1+b) 0 ∧ HasDerivAt (F (1/2) b) (1-b) (1/2) ∧
    HasDerivAt (R (1/2) b) (1-b^2) 0 := by
  have a := F_deriv (1/2) b 0
  have c := F_deriv (1/2) b (1/2)
  simp only [mul_zero, cos_zero, mul_one] at a
  rw [show 2 * π * (1/2) = π by ring, cos_pi, mul_neg_one, ← sub_eq_add_neg] at c
  refine ⟨a,c,?_⟩
  have cv : HasDerivAt (F (1/2) b) (1-b) (F (1/2) b 0) := by rwa [at_zero]
  rw [show 1-b^2 = (1-b)*(1+b) by ring]
  exact (cv.comp 0 a).sub_const 1

private theorem project {u : ℝ → ℝ} {v : RZ → RZ} (p : ℝ → RZ)
    (op : IsOpenMap p) (cp : Continuous p) (comm : Semiconj p u v)
    (attr : Attracting u 0) : Attracting v (p 0) := by
  obtain ⟨δ,hd,h⟩ := attr
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    (op.image_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hd))
  refine ⟨r,hr,fun z hz => ?_⟩
  obtain ⟨x,hx,rfl⟩ := sub hz
  simp_rw [← comm.iterate_right _ x]
  exact (cp.tendsto 0).comp (h x hx)

def pulls (f : RZ → RZ) : Prop :=
  Attracting (f^[2]) 0 ∧ Attracting (f^[2]) ((1/2 : ℝ) : RZ)

theorem pulls_of_pos (hb : 0 < b) : pulls (L h0 h1 (1/2)).circle := by
  have small : |1-b^2| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith
  have attr := ((Multiplier.multiplier (fixed b) (derivatives b).2.2).1.2 small).2
  let f := (L h0 h1 (1/2)).circle
  have op : IsOpenMap (fun x : ℝ => (x : RZ)) := QuotientAddGroup.isOpenMap_coe
  have cp := AddCircle.continuous_mk' (1:ℝ)
  have hc : Semiconj (fun x : ℝ => (x : RZ)) (R (1/2) b) (f^[2]) := by
    intro x
    change ((F (1/2) b (F (1/2) b x) - 1 : ℝ) : RZ) = (F (1/2) b (F (1/2) b x) : RZ)
    rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
  have hc' : Semiconj (fun x : ℝ => f (x : RZ)) (R (1/2) b) (f^[2]) := by
    intro x
    exact congrArg f (hc x)
  constructor
  · exact project _ op cp hc attr
  · have hh := project _ (f.isOpenMap.comp op) (f.continuous.comp cp) hc' attr
    change Attracting (f^[2]) ((F (1/2) b 0 : ℝ) : RZ) at hh
    rwa [at_zero] at hh

theorem between {x : ℝ} (hx : 0 < x) (hx' : x < 1) : (x : RZ) ≠ 0 := by
  intro h
  obtain ⟨m,hm⟩ := coe_eq.mp (show ((0 : ℝ) : RZ) = x from h.symm)
  rw [zero_add] at hm
  rw [hm] at hx hx'
  have lo : 0 < m := by exact_mod_cast hx
  have hi : m < 1 := by exact_mod_cast hx'
  omega

theorem no_pull : ¬ pulls (L (b := 0) le_rfl zero_le_one (1/2)).circle := by
  rintro ⟨⟨δ,hd,h⟩,_⟩
  have near := (AddCircle.continuous_mk' (1:ℝ)).tendsto 0
  obtain ⟨ε,he,sub⟩ := Metric.tendsto_nhds_nhds.mp near δ hd
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min he zero_lt_one)
  have hc := h (x : RZ) (sub (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx]; exact hx'.trans_le (min_le_left _ _)))
  have eq : ((L (b := 0) le_rfl zero_le_one (1/2)).circle)^[2] (x : RZ) = x := by
    change ((F (1/2) 0 (F (1/2) 0 x) : ℝ) : RZ) = x
    rw [show F (1/2) 0 (F (1/2) 0 x) = x + 1 by simp [F]; ring,
      AddCircle.coe_add_period]
  simp_rw [iterate_fixed eq] at hc
  exact between hx (hx'.trans_le (min_le_right _ _)) (tendsto_nhds_unique tendsto_const_nhds hc)

def D (a b x : ℝ) := R a b x - x

theorem crossing (hb : 0 < b) :
    ∃ l r, l < 0 ∧ 0 < r ∧ 0 < D (1/2) b l ∧ D (1/2) b r < 0 := by
  have hd : HasDerivAt (D (1/2) b) (-(b^2)) 0 := by
    rw [show -(b^2) = 1-b^2-1 by ring]
    exact (derivatives b).2.2.sub (hasDerivAt_id 0)
  have hz : D (1/2) b 0 = 0 := by rw [D, fixed, sub_self]
  obtain ⟨r,hr,h⟩ := Multiplier.punctured
    ((Multiplier.q_tendsto hz hd).eventually (gt_mem_nhds (by nlinarith : -(b^2) < 0)))
  obtain ⟨t,ht,ht'⟩ := exists_between hr
  have hl := h (-t) (by linarith) (by rwa [sub_zero, abs_neg, abs_of_pos ht])
  have hu := h t ht.ne' (by rwa [sub_zero, abs_of_pos ht])
  change Multiplier.q _ _ _ < 0 at hl hu
  simp only [Multiplier.q, sub_zero] at hl hu
  refine ⟨-t,t,neg_neg_of_pos ht,ht,?_,?_⟩
  · simpa using (div_lt_iff_of_neg (neg_neg_of_pos ht)).mp hl
  · simpa using (div_lt_iff₀ ht).mp hu

theorem interval (hb : 0 < b) :
    ∃ ε > 0, ∀ a ∈ Ioo (1/2-ε) (1/2+ε), rot h0 h1 a = 1/2 := by
  obtain ⟨l,r,hl,hr,dl,dr⟩ := crossing hb
  have ct (x : ℝ) : Continuous (fun a => D a b x) := by unfold D R F; fun_prop
  have s := ((ct l).tendsto _).eventually (lt_mem_nhds dl)
  have t := ((ct r).tendsto _).eventually (gt_mem_nhds dr)
  obtain ⟨ε,he,h⟩ := Metric.eventually_nhds_iff.mp (s.and t)
  refine ⟨ε, he, fun a ha => ?_⟩
  obtain ⟨ha₁,ha₂⟩ := ha
  have hs : 0 < D a b l ∧ D a b r < 0 :=
    h (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have c : Continuous (D a b) := by unfold D R F; fun_prop
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc' (hl.le.trans hr.le) c.continuousOn
    (show (0:ℝ) ∈ Icc (D a b r) (D a b l) from ⟨hs.2.le,hs.1.le⟩)
  apply half_rot h0 h1 (x := x)
  unfold D R at hx
  linarith

theorem zero_rate (a : ℝ) :
    (∀ n : ℕ, ∀ x : ℝ, (F a 0)^[n] x = x + n*a) ∧
    rot (b := 0) le_rfl zero_le_one a = a := by
  constructor
  · intro n x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', ih]
      simp [F]
      ring
  · have eq : L (b := 0) le_rfl zero_le_one a = Lift.shift a := by
      ext x
      simp [L_apply, F]
    rw [rot, eq, Lift.rho_shift]

/-- The two phases form a genuine two-cycle on the circle. Attraction means
that the second iterate attracts at each of its two fixed points. -/
theorem locked_clock :
    F (1/2) b 0 = 1/2 ∧ F (1/2) b (1/2) = 1 ∧
    (∀ n : ℕ, (F (1/2) b)^[2*n] 0 = (n:ℝ)) ∧
    ((1/2 : ℝ) : RZ) ≠ 0 ∧
    (L h0 h1 (1/2)).circle 0 = ((1/2 : ℝ) : RZ) ∧
    (L h0 h1 (1/2)).circle ((1/2 : ℝ) : RZ) = 0 ∧
    rot h0 h1 (1/2) = 1/2 ∧
    deriv (F (1/2) b) 0 * deriv (F (1/2) b) (1/2) = 1-b^2 ∧
    (pulls (L h0 h1 (1/2)).circle ↔ 0 < b) ∧
    (0 < b → ∃ ε > 0, ∀ a ∈ Ioo (1/2-ε) (1/2+ε), rot h0 h1 a = 1/2) ∧
    (b = 0 → ∀ a : ℝ, (∀ n : ℕ, ∀ x : ℝ, (F a b)^[n] x = x + n*a) ∧
      rot h0 h1 a = a ∧ (rot h0 h1 a = 1/2 ↔ a = 1/2)) := by
  refine ⟨at_zero b, at_half b, even_steps, between (by norm_num) (by norm_num),
    ?_, ?_, half_rot h0 h1 (x := 0) ?_, ?_, ⟨?_,pulls_of_pos h0 h1⟩, interval h0 h1, ?_⟩
  · exact congrArg (fun x : ℝ => (x : RZ)) (at_zero b)
  · rw [Lift.circle_coe, L_apply, at_half, AddCircle.coe_period]
  · rw [at_zero, at_half, zero_add]
  · rw [(derivatives b).1.deriv, (derivatives b).2.1.deriv]
    ring
  · intro h
    rcases h0.eq_or_lt with he|hl
    · subst b
      exact (no_pull h).elim
    · exact hl
  · rintro rfl a
    refine ⟨(zero_rate a).1, (zero_rate a).2, ?_⟩
    rw [(zero_rate a).2]

end
end Arche.Lessons.Astra.TopCircle3.Locked
