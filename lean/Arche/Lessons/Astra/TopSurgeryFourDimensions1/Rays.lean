import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Borders
import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Round

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Rays
noncomputable section

open Set Metric Filter Function Module
open scoped ContDiff Topology Manifold
open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
variable {n : ℕ}

open Rims Borders Round

abbrev D := sphere (0:Plane) 1
abbrev S := sphere (0:Space) 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
lemma unit_norm (d : sphere (0:E) 1) : ‖(d:E)‖ = 1 := by simp
lemma write_unit {z : E} (h : z ≠ 0) : ∃ d : sphere (0:E) 1, ‖z‖ • (d:E) = z := by
  have p := norm_pos_iff.mpr h
  exact ⟨⟨‖z‖⁻¹ • z,by simp [norm_smul,p.ne']⟩,smul_inv_smul₀ p.ne' z⟩
lemma recover_dir {r s : ℝ} (pr : 0 < r) (ps : 0 < s) {d e : sphere (0:E) 1}
    (h : r • (d:E) = s • (e:E)) : r = s ∧ d = e := by
  have e' : r = s := by
    simpa [norm_smul,unit_norm,Real.norm_of_nonneg pr.le,Real.norm_of_nonneg ps.le]
      using congrArg norm h
  subst s
  exact ⟨rfl,Subtype.ext (by simpa only [inv_smul_smul₀ pr.ne'] using congrArg (r⁻¹ • ·) h)⟩

def beta (d : D) : ℝ := Real.sqrt (Real.sqrt (fourth d))

lemma beta_pos (d : D) : 0 < beta d := by
  have h := (fourth_bounds d).1
  rw [unit_norm,one_pow] at h
  exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))

lemma beta_pow (d : D) : beta d ^ 4 = fourth d := by
  have h := (fourth_bounds d).1
  rw [unit_norm,one_pow] at h
  rw [beta,show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (by linarith)]

@[fun_prop] lemma beta_cont : Continuous beta := by unfold beta fourth; fun_prop

/-- False selects the original square rims and true the quartics. -/
def side (b : Bool) (i : Rim n) := if b then quartic i else flat i
def radius (b : Bool) (i : Rim n) (d : D) := if b then rimRad i / beta d else rimRad i
def region (b : Bool) (n : ℕ) := if b then Q n else P n
def rad (b : Bool) (i : Rim n) (d : D) (u : ℝ) :=
  radius b i d + u * (coreRad i - radius b i d)
def ray (b : Bool) (i : Rim n) (d : D) (u : ℝ) :=
  point i (rad b i d u • d.val)

variable (b : Bool) (i : Rim n) (d : D)

lemma mem_region (q : Plane) :
    q ∈ region b n ↔ ∀ i : Rim n, 0 ≤ side b i q := by cases b <;> rfl

lemma side_pos (q : Plane) (h : 0 ≤ coreGap i q) : 0 < side b i q := by
  cases b
  · exact flat_pos i q h
  · exact gamma_pos.trans_le (quartic_bound i q h)

lemma radius_pos : 0 < radius b i d := by
  cases b
  · exact (radii i).1
  · exact div_pos (radii i).1 (beta_pos d)

@[fun_prop] lemma radius_cont : Continuous (radius b i) := by
  cases b
  · exact continuous_const
  · exact continuous_const.div beta_cont fun d => (beta_pos d).ne'

lemma side_on_ray {r : ℝ} (hr : 0 ≤ r) :
    (0 ≤ side b i (point i (r • d.val)) ↔ 0 ≤ gap i r (radius b i d)) ∧
    (side b i (point i (r • d.val)) = 0 ↔ r = radius b i d) := by
  have p := beta_pos d
  cases b with
  | false =>
    simp only [side,Bool.false_eq_true,ite_false,flat,rho,coords_point,norm_smul,unit_norm,
      Real.norm_of_nonneg hr,mul_one,radius,gap_zero,and_self]
  | true =>
    have e : fourth (r • d.val) = (r*beta d)^4 := by rw [four_smul,mul_pow,beta_pow]
    simp only [side,ite_true,quartic,coords_point,e,radius,gap_zero]
    have l := pow_le_pow_iff_left₀ (mul_nonneg hr p.le) (radii i).1.le (by decide : (4:ℕ) ≠ 0)
    have m := pow_le_pow_iff_left₀ (radii i).1.le (mul_nonneg hr p.le) (by decide : (4:ℕ) ≠ 0)
    constructor
    · cases i <;> simp only [gap,sign,neg_one_mul,neg_nonneg,sub_nonpos,one_mul,sub_nonneg]
      · rw [l,le_div_iff₀ p]
      · rw [m,div_le_iff₀ p]
    · rw [eq_div_iff p.ne',le_antisymm_iff,l,m,← le_antisymm_iff]

lemma radius_gap : 0 < gap i (coreRad i) (radius b i d) := by
  have c := (radii i).2.1
  have g : 0 ≤ coreGap i (point i (coreRad i • d.val)) := by
    simp [coreGap,rho,norm_smul,Real.norm_of_nonneg c.le,gap]
  have z := side_pos b i _ g
  obtain ⟨h,e⟩ := side_on_ray b i d c.le
  exact (h.mp z.le).lt_of_ne (Ne.symm (fun f => z.ne' (e.mpr ((gap_zero i).mp f))))

lemma rad_pos {u : ℝ} (h : u ∈ Icc (0:ℝ) 1) : 0 < rad b i d u := by
  have r := radius_pos b i d
  have c := (radii i).2.1
  unfold rad
  rcases h.1.eq_or_lt with e|l
  · rw [← e]; simpa
  nlinarith [mul_nonneg (sub_nonneg.mpr h.2) r.le,mul_pos l c]

lemma radial {u : ℝ} (h : u ∈ Icc (0:ℝ) 1) : rho i (ray b i d u) = rad b i d u := by
  simp [ray,rho,norm_smul,Real.norm_of_nonneg (rad_pos b i d h).le]

lemma core_value {u : ℝ} (h : u ∈ Icc (0:ℝ) 1) :
    coreGap i (ray b i d u) = (u-1) * gap i (coreRad i) (radius b i d) := by
  rw [coreGap,radial b i d h,rad]; unfold gap; ring

lemma core_sign {u : ℝ} (h : u ∈ Icc (0:ℝ) 1) :
    coreGap i (ray b i d u) ≤ 0 := by
  rw [core_value b i d h]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.2) (radius_gap b i d).le

lemma other {u : ℝ} (h : u ∈ Icc (0:ℝ) 1) {j : Rim n} (ne : j ≠ i) :
    0 < coreGap j (ray b i d u) := separated _ ne.symm (core_sign b i d h)

lemma ray_mem {u : ℝ} (h : u ∈ Icc (0:ℝ) 1) : ray b i d u ∈ region b n := by
  apply (mem_region _ _).mpr
  intro j
  by_cases e : j = i
  · subst j
    apply (side_on_ray b i d (rad_pos b i d h).le).1.mpr
    rw [show gap i (rad b i d u) (radius b i d) =
          u * gap i (coreRad i) (radius b i d) by unfold gap rad; ring]
    exact mul_nonneg h.1 (radius_gap b i d).le
  exact (side_pos b _ _ (other b i d h e).le).le

lemma ray_core {u : ℝ} (h : u ∈ Icc (0:ℝ) 1) :
    ray b i d u ∈ core n ↔ u = 1 := by
  constructor
  · intro l
    have q := l i
    rw [core_value b i d h] at q
    exact h.2.antisymm (sub_nonneg.mp
      (nonneg_of_mul_nonneg_left q (radius_gap b i d)))
  · intro e j
    by_cases hj : j = i
    · subst j
      rw [core_value b i d h,e]; simp
    exact (other b i d h hj).le

lemma ray_start {u : ℝ} (h : u ∈ Icc (0:ℝ) 1) :
    (∃ j : Rim n, side b j (ray b i d u) = 0) ↔ u = 0 := by
  have e : side b i (ray b i d u) = 0 ↔ u = 0 := by
    rw [ray,(side_on_ray b i d (rad_pos b i d h).le).2]
    have ne := mt (gap_zero i).mpr (radius_gap b i d).ne'
    simp [rad,sub_ne_zero.mpr ne]
  refine ⟨?_,fun u0 => ⟨i,e.mpr u0⟩⟩
  rintro ⟨j,hj⟩
  by_cases g : j = i
  · subst j; exact e.mp hj
  exact False.elim ((side_pos b j _ (other b i d h g).le).ne' hj)

lemma same_ray {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    {j : Rim n} {e : D} (h : ray b i d u = ray b j e v) :
    i = j ∧ d = e ∧ u = v := by
  have ij : i = j := by
    by_contra ne
    have k := other b j e hv ne
    rw [← h] at k
    exact (core_sign b i d hu).not_gt k
  subst j
  have w := congrArg (coords i) h
  simp only [ray,coords_point] at w
  obtain ⟨r,rfl⟩ := recover_dir (rad_pos b i d hu) (rad_pos b i e hv) w
  have ne := mt (gap_zero i).mpr (radius_gap b i d).ne'
  simp only [rad,add_right_inj] at r
  exact ⟨rfl,rfl,mul_right_cancel₀ (sub_ne_zero.mpr ne) r⟩

@[simp] lemma at_core : ray b i d 1 = point i (coreRad i • d.val) := by
  simp [ray,rad]

@[fun_prop] lemma ray_cont :
    Continuous (fun z : D × ℝ => ray b i z.1 z.2) := by
  unfold ray rad
  fun_prop

lemma write_ring (q : Plane) (h : q ∈ region b n) (k : coreGap i q ≤ 0) :
    ∃ (d : D) (u : unitInterval), ray b i d u = q := by
  have g := (mem_region _ _).mp h i
  have nz : coords i q ≠ 0 := by
    intro z
    cases i with
    | none =>
      norm_num [coreGap,gap,sign,coreRad,rho,z] at k
    | some j =>
      cases b <;> norm_num [side,quartic,flat,rho,z,fourth,gap,sign,rimRad] at g
  obtain ⟨d,e⟩ := write_unit nz
  let r := ‖coords i q‖
  have p := radius_gap b i d
  have lo : 0 ≤ gap i r (radius b i d) := by
    rw [← (side_on_ray b i d (norm_nonneg (coords i q))).1,e,point_coords]
    exact g
  have hi : gap i r (radius b i d) ≤ gap i (coreRad i) (radius b i d) := by
    have hh : gap i r (coreRad i) ≤ 0 := k
    rw [← add_gap i _ (coreRad i)]
    exact add_le_of_nonpos_left hh
  let t := gap i r (radius b i d) / gap i (coreRad i) (radius b i d)
  have ht : t ∈ unitInterval := ⟨div_nonneg lo p.le,(div_le_one p).mpr hi⟩
  have v : rad b i d t = r := by
    have a := mt (gap_zero i).mpr p.ne'
    have c := sign_ne i
    unfold rad t gap
    field_simp
    ring
  refine ⟨d,⟨t,ht⟩,?_⟩
  change ray b i d t = q
  rw [ray,v]
  exact (congrArg (point i) e).trans (point_coords i q)

lemma cases_region (b : Bool) (q : Plane) (h : q ∈ region b n) :
    q ∈ core n ∨ ∃ (i : Rim n) (d : D) (u : unitInterval), ray b i d u = q := by
  by_cases e : q ∈ core n
  · exact .inl e
  change ¬∀ i : Rim n, 0 ≤ coreGap i q at e
  push Not at e
  obtain ⟨i,l⟩ := e
  exact .inr ⟨i,write_ring b i q h l.le⟩

lemma ray_front {u : ℝ} (h : u ∈ Icc (0:ℝ) 1) :
    ray false i d u ∈ frontier (P n) ↔ u = 0 :=
  (rim_iff _ (ray_mem false i d h)).trans (ray_start false i d h)

lemma ray_zero {u : ℝ} (h : u ∈ Icc (0:ℝ) 1) :
    height n (ray true i d u) = 0 ↔ u = 0 :=
  (height_zero _).trans (ray_start true i d h)

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Rays
