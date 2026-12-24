import Arche.Lessons.GeoPlane.PoincareHyperbolic
import Arche.Lessons.GeoPlane.Polygon

/-! The heptagon formed by the fourteen triangles with the angles `π/2`, `π/3`, `π/7` around the
corner with the angle `π/7`. -/

noncomputable section
namespace Arche.Lessons.GeoPlane.Heptagon
open Set Metric Topology Real Reflect UpperHalfPlane Form PoincareHyperbolic
open Arche.Lessons.Hyperbolic Arche.Lessons.Hyperbolic.Parallels
open Triangles.Corner

/-- The angles `π/2`, `π/3`, `π/7` at the corners `A 0`, `A 1`, `A 2`. -/
def N : Fin 3 → ℕ := ![2, 3, 7]
lemma hN : ∀ k, 2 ≤ N k := by decide

variable {A : Fin 3 → ℍ} (T : AnglesTangent.Noncollinear (A 0) (A 1) (A 2))
include T

/-- The points of the triangle are limits of points inside. -/
lemma dense {z : ℍ} (hz : ∀ i, 0 ≤ ht A i (vec z)) : z ∈ closure {x : ℍ | ∀ i, 0 < ht A i (vec x)} := by
  obtain ⟨p, hp⟩ : ∃ p : ℍ, ∀ i, 0 < ht A i (vec p) := by
    refine ⟨toPoint (∑ i, (1:ℝ) • vec (A i)), fun i => ?_⟩
    have c := cone_pos (A := A) (fun _ => 1) (fun _ => zero_le_one) ⟨0, one_pos⟩
    rw [ht_point c]
    have q : 0 < -L (∑ i, (1:ℝ) • vec (A i)) (∑ i, (1:ℝ) • vec (A i)) := by linarith [c.2]
    refine mul_pos (by positivity) ?_
    have := ht_comb T (fun _ => 1) i
    have p : 0 < 2 * sn A i * ht A i (∑ i, (1:ℝ) • vec (A i)) := by
      rw [this, one_mul]; exact abs_pos.mpr (vol_ne T)
    have s := sn_pos T i
    exact pos_of_mul_pos_right p (by positivity)
  have U : IsOpen {x : V | 0 < x 2 ∧ L x x < 0} := by
    change IsOpen ({x : V | 0 < x 2} ∩ {x : V | L x x < 0})
    exact (isOpen_lt continuous_const (by fun_prop : Continuous fun x : V => x 2)).inter
      (isOpen_lt (by unfold L; fun_prop : Continuous fun x : V => L x x) continuous_const)
  have mem : vec z ∈ {x : V | 0 < x 2 ∧ L x x < 0} := ⟨vec_pos z, by rw [vec_one]; norm_num⟩
  let f : ℝ → V := fun t => (1-t) • vec z + t • vec p
  have cf : ContinuousAt f 0 := by fun_prop
  have f0 : f 0 = vec z := by simp [f]
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ {x : V | 0 < x 2 ∧ L x x < 0} :=
    nhdsWithin_le_nhds (cf.preimage_mem_nhds (by rw [f0]; exact U.mem_nhds mem))
  have cp : ContinuousAt toPoint (f 0) := by rw [f0]; exact point_cont.continuousAt (U.mem_nhds mem)
  have lim : Filter.Tendsto (fun t => toPoint (f t)) (𝓝[>] (0:ℝ)) (𝓝 z) := by
    have := (ContinuousAt.comp (f := f) cp cf).tendsto
    rw [Function.comp_apply, f0, point_vec] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto lim ?_
  filter_upwards [near, Ioo_mem_nhdsGT (one_pos : (0:ℝ) < 1)] with t h1 h2 i
  rw [ht_point h1]
  have q : 0 < -L (f t) (f t) := by linarith [h1.2]
  refine mul_pos (by positivity) ?_
  have : ht A i (f t) = (1-t) * ht A i (vec z) + t * ht A i (vec p) := by
    simp only [f, ht]; rw [L_add, L_smul, L_smul]
  rw [this]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [h2.2]) (hz i)) (mul_pos h2.1 (hp i))

omit T in
/-- The distance from a point to its mirror image. -/
lemma mirror_dist {n : V} (hn : L n n = 1) (z : ℍ) :
    cosh (HalfPlane.distance z (mirror n z)) = 1 + 2 * L n (vec z)^2 := by
  have := vec_law z (mirror n z)
  rw [vec_mirror hn, flipV, L_sub, L_smul, vec_one, L_comm (vec z) n] at this
  linarith

/-- The angle of the heptagon at the corner `A 1`, between the sides that lead to the images of
`A 1` in the two lines through `A 2`. -/
lemma interior_angle (a0 : Laws.angle (A 1) (A 2) (A 0) = π/2) (a1 : Laws.angle (A 2) (A 0) (A 1) = π/3)
    (a2 : Laws.angle (A 0) (A 1) (A 2) = π/7) (n0 : L (nor A 0) (nor A 0) = 1) (n1 : L (nor A 1) (nor A 1) = 1)
    (n01 : L (nor A 0) (nor A 1) = -cos (π/7)) (h0 : L (nor A 0) (vec (A 1)) = 0)
    (h1 : L (nor A 1) (vec (A 1)) ≠ 0)
    (w : cosh (HalfPlane.distance (A 0) (A 1))^2 = 1 + L (nor A 1) (vec (A 1))^2) :
    Laws.angle (mirror (nor A 1) (A 1)) (mirror (nor A 0) (mirror (nor A 1) (A 1))) (A 1) = 2*π/3 := by
  set h := L (nor A 1) (vec (A 1)) with hh
  set B := mirror (nor A 1) (A 1) with hB
  have p := Laws.proper_of_noncollinear T
  have sec := Laws.second p
  rw [a0, a1, a2, cos_pi_div_two, sin_pi_div_two, sin_pi_div_three] at sec
  have C2 : cos (π/7)^2 = 3/4 * (1 + h^2) := by
    rw [← w, sec]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  have d1 : cosh (HalfPlane.distance (A 1) B) = 1 + 2*h^2 := mirror_dist n1 _
  have f0 : mirror (nor A 0) (A 1) = A 1 := vec_inj (by rw [vec_mirror n0, flipV, h0]; simp)
  have d2 : cosh (HalfPlane.distance (mirror (nor A 0) B) (A 1)) = 1 + 2*h^2 := by
    rw [← d1]
    have x := vec_law (mirror (nor A 0) B) (mirror (nor A 0) (A 1))
    rw [vec_mirror n0, vec_mirror n0, L_flipV n0, f0, L_comm, vec_law] at x
    exact (neg_injective x).symm
  have d3 : cosh (HalfPlane.distance B (mirror (nor A 0) B)) = 1 + 8*cos (π/7)^2*h^2 := by
    rw [mirror_dist n0, hB, vec_mirror n1, flipV, L_sub, L_smul, h0, n01, ← hh]; ring
  have eqd : HalfPlane.distance (mirror (nor A 0) B) (A 1) = HalfPlane.distance (A 1) B :=
    cosh_strictMonoOn.injOn (Geodesics.formula _ _).2.1 (Geodesics.formula _ _).2.1 (d2.trans d1.symm)
  have cs := Laws.cosine B (mirror (nor A 0) B) (A 1)
  rw [eqd, d1, d3, C2] at cs
  have sq := sinh_sq (HalfPlane.distance (A 1) B)
  rw [d1] at sq
  have hp : 0 < h^2 * (1 + h^2) := by positivity
  have c : cos (Laws.angle B (mirror (nor A 0) B) (A 1)) = -1/2 := by
    apply mul_left_cancel₀ hp.ne'
    linear_combination (1/4) * cs - (cos (Laws.angle B (mirror (nor A 0) B) (A 1)))/4 * sq
  have e : cos (2*π/3) = -1/2 := by
    rw [show 2*π/3 = π - π/3 by ring, cos_pi_sub, cos_pi_div_three]; norm_num
  exact injOn_cos ⟨arccos_nonneg _, arccos_le_pi _⟩ ⟨by positivity, by linarith [pi_pos]⟩ (c.trans e.symm)

/-- The distance from `A 1` to the line of the side `1`, if the angle at `A 0` is a right one. -/
lemma foot (n12 : L (nor A 2) (nor A 1) = 0) :
    cosh (HalfPlane.distance (A 0) (A 1))^2 = 1 + L (nor A 1) (vec (A 1))^2 := by
  have z1 : L (nor A 1) (vec (A 0)) = 0 := (ht_zero T).mpr (wt_corner A 1).2.2
  have z2 : L (nor A 2) (vec (A 0)) = 0 := (ht_zero T).mpr (wt_corner A 2).2.1
  have z3 : L (nor A 2) (vec (A 1)) = 0 := (ht_zero T).mpr (wt_corner A 2).2.2
  have c := vec_law (A 0) (A 1)
  set k := cosh (HalfPlane.distance (A 0) (A 1))
  set h := L (nor A 1) (vec (A 1))
  -- the corner `A 1` lies in the plane of `A 0` and the normal
  let x : V := vec (A 1) - k • vec (A 0) - h • nor A 1
  have x1 : wt A 1 x = 0 := (ht_zero T).mp (by
    simp only [x, ht]; rw [L_sub, L_sub, L_smul, L_smul, z1, nor_one T]; simp [h])
  have x2 : wt A 2 x = 0 := (ht_zero T).mp (by
    simp only [x, ht]; rw [L_sub, L_sub, L_smul, L_smul, z2, z3, n12]; simp)
  have x0 : L (vec (A 0)) x = 0 := by
    simp only [x]; rw [L_sub, L_sub, L_smul, L_smul, vec_one, c, L_comm _ (nor A 1), z1]; ring
  have e := wt_point A x
  rw [x1, x2, zero_smul, zero_smul, add_zero, add_zero] at e
  have e0 := congrArg (L (vec (A 0))) e
  rw [L_smul, L_smul, x0, mul_zero, vec_one] at e0
  rw [show wt A 0 x = 0 by linarith, zero_smul] at e
  have xz : x = 0 := (smul_eq_zero.mp e.symm).resolve_left (vol_ne T)
  have v : vec (A 1) = k • vec (A 0) + h • nor A 1 := by
    have : vec (A 1) = x + k • vec (A 0) + h • nor A 1 := by simp only [x]; abel
    rw [xz, zero_add] at this; exact this
  have o := congrArg (L (vec (A 1))) v
  rw [vec_one, L_add, L_smul, L_smul, L_comm (vec (A 1)) (vec (A 0)), c, L_comm (vec (A 1)) (nor A 1)] at o
  change -1 = k * -k + h * h at o
  linarith

end Arche.Lessons.GeoPlane.Heptagon
