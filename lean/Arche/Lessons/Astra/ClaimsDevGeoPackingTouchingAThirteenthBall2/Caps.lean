import Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Caps
import Arche.Lessons.Astra.GeoPackingOTouchingBalls1.Twelve

set_option autoImplicit false
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall2.Caps

open Real Metric Set
open scoped RealInnerProductSpace
open Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Caps
open Arche.Lessons.Astra.GeoPackingOTouchingBalls1
open Arche.Lessons.Pde.MeanValue (E S σ)

abbrev V := E 3

private lemma unit (x : S 3) : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property

def centre (x : S 3) := (2 : ℝ) • x.val

/-- A direction is hidden in the interior of the cap precisely if its ray
meets the interior of the ball. -/
lemma shadow (x y : S 3) : y ∈ openCap x ↔ ∃ r : ℝ, 0 ≤ r ∧ r • y.val ∈ ball (centre x) 1 := by
  let a := ⟪x.val,y.val⟫
  have sqd (r : ℝ) (hr : 0 ≤ r) :
      dist (r • y.val) (centre x) ^ 2 = r^2 - 4*a*r + 4 := by
    rw [centre,dist_eq_norm,norm_sub_sq_real,norm_smul,norm_smul,
      real_inner_smul_left,real_inner_smul_right,real_inner_comm x.val y.val,
      unit,unit,Real.norm_of_nonneg hr,Real.norm_of_nonneg (by norm_num)]
    unfold a
    ring
  change cos (π/6) < a ↔ _
  rw [cos_pi_div_six]
  have e := sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have f := sqrt_nonneg (3:ℝ)
  constructor
  · intro h
    have hr : 0 ≤ 2*a := by linarith
    refine ⟨2*a,hr,mem_ball.mpr ?_⟩
    nlinarith [sqd _ hr, sq_pos_of_pos (show 0 < 2*a-√3 by linarith)]
  · rintro ⟨r, hr, h⟩
    have l := mem_ball.mp h
    have lt : r^2 - 4*a*r + 4 < 1 := by
      rw [← sqd _ hr]; nlinarith [dist_nonneg (x := r • y.val) (y := centre x)]
    have pa : 0 < a := by
      by_contra! h'
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h' hr]
    nlinarith [sq_nonneg (r-2*a)]

lemma cap_iff (x y : S 3) :
    Disjoint (openCap x) (openCap y) ↔ ⟪x.val,y.val⟫ ≤ 1/2 := by
  refine ⟨fun h => ?_, fun h => disjoint h⟩
  by_contra! gt
  let v := x.val + y.val
  have e : ‖v‖^2 = 2 + 2 * ⟪x.val,y.val⟫ := by
    unfold v; rw [norm_add_sq_real,unit,unit]; ring
  have pos : 0 < ‖v‖ := by nlinarith [norm_nonneg v]
  let z : S 3 := ⟨‖v‖⁻¹ • v,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ pos.ne'])⟩
  have high (u : S 3) (hu : ⟪u.val,v⟫ = 1 + ⟪x.val,y.val⟫) : z ∈ openCap u := by
    change cos (π/6) < ⟪u.val, ‖v‖⁻¹ • v⟫
    rw [cos_pi_div_six,real_inner_smul_right,hu,lt_inv_mul_iff₀ pos]
    have big : √3 < ‖v‖ := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    nlinarith [mul_lt_mul_of_pos_left big pos]
  exact Set.disjoint_left.mp h (high x (by
    rw [show v = x.val+y.val by rfl,inner_add_right,real_inner_self_eq_norm_sq,unit]; ring))
    (high y (by
      rw [show v = x.val+y.val by rfl,inner_add_right,real_inner_self_eq_norm_sq,unit,
        real_inner_comm y.val x.val]; ring))

lemma balls (x y : S 3) :
    Disjoint (ball (centre x) 1) (ball (centre y) 1) ↔ Disjoint (openCap x) (openCap y) := by
  rw [cap_iff,disjoint_ball_ball_iff one_pos one_pos,centre,centre,
    dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num)]
  have e := norm_sub_sq_real x.val y.val
  rw [unit,unit] at e
  constructor <;> intro <;> nlinarith [norm_nonneg (x.val-y.val)]

theorem fourteen_by_area :
    (∀ x : S 3, dist (centre x) 0 = 2 ∧
      ∀ y, y ∈ openCap x ↔ ∃ r : ℝ, 0 ≤ r ∧ r • y.val ∈ ball (centre x) 1) ∧
    (∀ x y, Disjoint (ball (centre x) 1) (ball (centre y) 1) ↔
      Disjoint (openCap x) (openCap y)) ∧
    (∀ x : S 3, (σ 3).real (cap x) / (σ 3).real univ = (1 - cos (π/6))/2) ∧
    14 * ((1 - cos (π/6))/2) < 1 ∧ 1 < 15 * ((1 - cos (π/6))/2) ∧
    (∀ n (x : Fin n → S 3), Pairwise (fun i j => Disjoint (openCap (x i)) (openCap (x j))) →
      n ≤ 14) ∧
    ¬ ∃ x : Fin 14 → S 3, Pairwise (fun i j => Disjoint (openCap (x i)) (openCap (x j))) := by
  refine ⟨fun x => ⟨by norm_num [centre,norm_smul,unit], shadow x⟩,balls,?_,
    by linarith [share3.2.1],by linarith [share3.1],?_,?_⟩
  · intro x
    exact (m3 x 0 Fin.elim0 (fun i => Fin.elim0 i)).1
  · intro n x h
    by_cases hn : n = 0
    · omega
    exact (m3 (x ⟨0,by omega⟩) n x
      (fun i j ne => (cap_iff _ _).mp (h ne))).2.2.2.2
  · rintro ⟨x,h⟩
    have := Twelve.angles (fun i => (x i).val) (fun _ => unit _)
      (fun i j ne => (cap_iff _ _).mp (h ne))
    omega


def north : V := !₂[0,0,1]

lemma dot (x y : V) : ⟪x,y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ]; ring

lemma unit_iff (x : V) : ‖x‖ = 1 ↔ ⟪x,x⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq]
  constructor <;> intro <;> nlinarith [norm_nonneg x]

lemma north_unit : ‖north‖ = 1 := by rw [unit_iff,dot]; simp [north]

lemma height (x : V) : ⟪north,x⟫ = x 2 := by rw [dot]; simp [north]

lemma rotate (p : V) (hp : ‖p‖ = 1) :
    ∃ r : V ≃ₗᵢ[ℝ] V, r p = north :=
  ⟨_, Submodule.reflection_sub (hp.trans north_unit.symm)⟩

/-- Cut the equator into half-open quadrants, so any two nonzero
horizontal projections in a common quadrant form an acute angle. -/
private def sector (x : V) : Fin 4 :=
  if 0 < x 0 ∧ 0 ≤ x 1 then 0 else
  if 0 < x 1 ∧ x 0 ≤ 0 then 1 else
  if x 0 < 0 ∧ x 1 ≤ 0 then 2 else 3

private lemma sector_pos (x y : V) (hx : x 0 ≠ 0 ∨ x 1 ≠ 0)
    (hy : y 0 ≠ 0 ∨ y 1 ≠ 0) (h : sector x = sector y) :
    0 < x 0 * y 0 + x 1 * y 1 := by
  have which (v : V) (hv : v 0 ≠ 0 ∨ v 1 ≠ 0) :
      (sector v = 0 ∧ 0 < v 0 ∧ 0 ≤ v 1) ∨ (sector v = 1 ∧ 0 < v 1 ∧ v 0 ≤ 0) ∨
      (sector v = 2 ∧ v 0 < 0 ∧ v 1 ≤ 0) ∨ (sector v = 3 ∧ v 1 < 0 ∧ 0 ≤ v 0) := by
    unfold sector
    split_ifs <;> grind
  rcases which x hx with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;>
    rcases which y hy with ⟨d,e,f⟩|⟨d,e,f⟩|⟨d,e,f⟩|⟨d,e,f⟩ <;>
    rw [a,d] at h <;> try contradiction
  · exact add_pos_of_pos_of_nonneg (mul_pos b e) (mul_nonneg c f)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg_of_nonpos_of_nonpos c f) (mul_pos b e)
  · exact add_pos_of_pos_of_nonneg (mul_pos_of_neg_of_neg b e) (mul_nonneg_of_nonpos_of_nonpos c f)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg c f) (mul_pos_of_neg_of_neg b e)


lemma closed_four {n : ℕ} (p : V) (hp : ‖p‖ = 1) (x : Fin n → V)
    (hx : Shared.Code x) (hi : ∀ i, cos (π/4) ≤ ⟪p,x i⟫) : n ≤ 4 := by
  obtain ⟨r, hr⟩ := rotate p hp
  let y (i) := r (x i)
  have high (i : Fin n) : √2/2 ≤ y i 2 := by
    rw [← height, ← hr, show y i = r (x i) from rfl, r.inner_map_map, ← cos_pi_div_four]
    exact hi i
  have sep (i j : Fin n) (h : i ≠ j) : ⟪y i,y j⟫ ≤ 1/2 := by
    unfold y; rw [r.inner_map_map]; exact hx.2 i j h
  have a : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have b : 1/2 < √2/2 := by nlinarith [sqrt_nonneg (2:ℝ)]
  by_cases hn : n ≤ 1
  · omega
  have nz (i : Fin n) : y i 0 ≠ 0 ∨ y i 1 ≠ 0 := by
    by_contra! h
    obtain ⟨j,hj⟩ : ∃ j : Fin n, i ≠ j := by
      by_cases hi : i.val = 0
      · exact ⟨⟨1,by omega⟩,by simp [Fin.ext_iff,hi]⟩
      · exact ⟨⟨0,by omega⟩,by simp [Fin.ext_iff,hi]⟩
    have hu := (unit_iff (y i)).mp ((r.norm_map _).trans (hx.1 i))
    rw [dot,h.1,h.2] at hu
    have one : y i 2 = 1 := by nlinarith [high i]
    have low := sep i j hj
    rw [dot,h.1,h.2,one] at low
    linarith [high j]
  have inj : Function.Injective (fun i => sector (y i)) := by
    intro i j h
    by_contra ne
    have low := sep i j ne
    rw [dot] at low
    have lower := mul_le_mul (high i) (high j) (by positivity)
      (by linarith [high i])
    nlinarith [sector_pos _ _ (nz i) (nz j) h]
  simpa using Fintype.card_le_of_injective _ inj

theorem how_many_near {n : ℕ} (p : V) (hp : ‖p‖ = 1) (x : Fin n → V) (hx : Shared.Code x) :
    ((∀ i, cos (π/6) < ⟪p,x i⟫) → n ≤ 1) ∧
    ((∀ i, cos (π/4) < ⟪p,x i⟫) → n ≤ 3) ∧
    ((∀ i, cos (π/4) ≤ ⟪p,x i⟫) → n ≤ 4) := by
  refine ⟨?_,?_,closed_four p hp x hx⟩
  · intro h
    by_contra! hn
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    let u : Fin n → S 3 := fun k => ⟨x k,mem_sphere_zero_iff_norm.mpr (hx.1 k)⟩
    have hit (k) : (⟨p,mem_sphere_zero_iff_norm.mpr hp⟩ : S 3) ∈ openCap (u k) := by
      change cos (π/6) < ⟪x k,p⟫
      rw [real_inner_comm]; exact h k
    exact Set.disjoint_left.mp ((cap_iff (u i) (u j)).mpr
      (hx.2 i j (by simp [i,j,Fin.ext_iff]))) (hit i) (hit j)
  · intro h
    rw [← Fintype.card_fin n]
    apply Pole.few p x hp hx.1 hx.2 (by simp [V,E])
    intro i
    rw [show 1/√2 = cos (π/4) by
      rw [cos_pi_div_four]
      field_simp
      nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]]
    exact h i

end Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall2.Caps

