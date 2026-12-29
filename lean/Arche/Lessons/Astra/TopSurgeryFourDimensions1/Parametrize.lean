import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Rays
import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Equation

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Parametrize
noncomputable section

open Set Metric Filter Function Module
open scoped ContDiff Topology Manifold
open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
variable {n : ℕ}

open Rims Borders Round Equation Rays

abbrev Coat (n : ℕ) := Σ _ : Rim n, D × unitInterval × S
abbrev Data (n : ℕ) := (core n × S) ⊕ Coat n

/-- The lower half of t runs across the cube face over the rim.
The upper half then runs along the planar collar with cube norm one. -/
def along (t : unitInterval) := max (2*t.val-1) 0
def size (t : unitInterval) := min (2*t.val) 1

@[fun_prop] lemma along_cont : Continuous along := by unfold along; fun_prop
@[fun_prop] lemma size_cont : Continuous size := by unfold size; fun_prop
lemma along_mem (t : unitInterval) : along t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_right _ _,max_le (by linarith [t.property.2]) zero_le_one⟩
lemma size_mem (t : unitInterval) : size t ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (by linarith [t.property.1]) zero_le_one,min_le_right _ _⟩
lemma cases_time (t : unitInterval) : along t = 0 ∨ size t = 1 := by
  rcases le_total (2*t.val) 1 with h|h
  · exact .inl (max_eq_right (sub_nonpos.mpr h))
  · exact .inr (min_eq_right h)
lemma sum_time (t : unitInterval) : along t + size t = 2*t.val := by
  unfold along size
  rcases le_total (2*t.val) 1 with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),min_eq_left h]; ring
  · rw [max_eq_left (sub_nonneg.mpr h),min_eq_right h]; ring
lemma size_zero (t : unitInterval) : size t = 0 ↔ t.val = 0 := by
  unfold size; have := t.property.1; grind
lemma along_one (t : unitInterval) : along t = 1 ↔ t.val = 1 := by
  unfold along; have := t.property.2; grind
lemma find_time {u s : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (j : u = 0 ∨ s = 1) : ∃ t : unitInterval, along t = u ∧ size t = s := by
  have ⟨p,q⟩ := hu
  have ⟨a,b⟩ := hs
  refine ⟨⟨(u+s)/2,by constructor <;> linarith⟩,?_⟩
  change max (2*((u+s)/2)-1) 0 = u ∧ min (2*((u+s)/2)) 1 = s
  rcases j with rfl|rfl <;> constructor <;> grind

def scaled (r : ℝ) (w : S) : Space := r • w.val
def stretch (h : ℝ) (w : S) := Real.sqrt (h / Shared.sq w.val)
def ballImage (h : ℝ) (w : S) := scaled (stretch h w) w

lemma sq_pos (w : S) : 0 < Shared.sq w.val := by
  have := norm_le_sq w.val
  rw [unit_norm,one_pow] at this
  linarith

lemma scale_norm {r : ℝ} (h : 0 ≤ r) (w : S) : ‖scaled r w‖ = r := by
  simp [scaled,norm_smul,Real.norm_of_nonneg h]

lemma stretch_eq {r : ℝ} (p : 0 ≤ r) (w : S) :
    stretch (Shared.sq (scaled r w)) w = r := by
  rw [stretch,scaled,sq_smul,mul_div_cancel_right₀ _ (sq_pos w).ne',Real.sqrt_sq p]

lemma image_sq {h : ℝ} (p : 0 ≤ h) (w : S) : Shared.sq (ballImage h w) = h := by
  have a := sq_pos w
  rw [ballImage,scaled,stretch,sq_smul,Real.sq_sqrt (div_nonneg p a.le),
    div_mul_cancel₀ _ a.ne']

lemma image_zero (w : S) : ballImage 0 w = 0 := by simp [ballImage,stretch,scaled]

lemma image_inj {h : ℝ} (p : 0 < h) : Injective (ballImage h) :=
  fun w v e => (recover_dir (Real.sqrt_pos.mpr (div_pos p (sq_pos w)))
    (Real.sqrt_pos.mpr (div_pos p (sq_pos v))) (d := w) (e := v) e).2

lemma image_unit (w : S) : ballImage 1 w = (Shared.length w.val)⁻¹ • w.val := by
  simp [ballImage,scaled,stretch,Shared.length]

@[fun_prop] lemma ball_cont : Continuous (fun z : ℝ × S => ballImage z.1 z.2) :=
  (continuous_fst.div (cont_sq.comp (continuous_subtypeVal.comp continuous_snd))
    (fun z => (sq_pos z.2).ne')).sqrt.smul (continuous_subtypeVal.comp continuous_snd)

def ringFlat (i : Rim n) (d : D) (t : unitInterval) (w : S) : Five :=
  (ray false i d (along t),scaled (size t) w)
def ringRound (i : Rim n) (d : D) (t : unitInterval) (w : S) : Five :=
  (ray true i d t,ballImage (height n (ray true i d t)) w)

def lay : Data n → Five
  | .inl (q,w) => (q,w)
  | .inr ⟨i,d,t,w⟩ => ringFlat i d t w
def bend : Data n → Five
  | .inl (q,w) => (q,ballImage 1 w)
  | .inr ⟨i,d,t,w⟩ => ringRound i d t w

lemma ball_map {A : Type*} [TopologicalSpace A] {f : A → ℝ} {g : A → S}
    (cf : Continuous f) (cg : Continuous g) :
    Continuous (fun x => ballImage (f x) (g x)) := by
  unfold ballImage scaled stretch
  exact (cf.div (cont_sq.comp (continuous_subtypeVal.comp cg))
    (fun z => (sq_pos (g z)).ne')).sqrt.smul (continuous_subtypeVal.comp cg)

lemma lay_cont : Continuous (lay (n := n)) := by
  refine continuous_sum_dom.mpr ⟨?_,continuous_sigma fun i => ?_⟩
  · exact (continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd)
  · have c := continuous_fst (X := unitInterval) (Y := S)
    exact ((ray_cont false i).comp (continuous_fst.prodMk
      (along_cont.comp (c.comp continuous_snd)))).prodMk
        ((size_cont.comp (c.comp continuous_snd)).smul
          (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)))

lemma round_cont : Continuous (bend (n := n)) := by
  refine continuous_sum_dom.mpr ⟨?_,continuous_sigma fun i => ?_⟩
  · change Continuous (fun z : core n × S => (z.1.val,ballImage 1 z.2))
    exact (continuous_subtypeVal.comp continuous_fst).prodMk
      (ball_map (g := Prod.snd) (f := fun _ => 1) continuous_const continuous_snd)
  · have c : Continuous (fun z : D × unitInterval × S => ray true i z.1 z.2.1) :=
      by unfold ray rad; fun_prop
    change Continuous (fun z : D × unitInterval × S => ringRound i z.1 z.2.1 z.2.2)
    exact c.prodMk (ball_map (f := fun z : D × unitInterval × S => height n (ray true i z.1 z.2.1))
      (g := fun z => z.2.2) ((height_cont n).comp c) (continuous_snd.comp continuous_snd))

lemma lay_mem (c : Data n) : lay c ∈ body n := by
  rcases c with ⟨q,w⟩|⟨i,d,t,w⟩
  · exact .inl ⟨core_P n q.property,(cube_frontier _).mpr (unit_norm w)⟩
  · have h := along_mem t
    apply (body_iff (ringFlat i d t w)).mpr
    change _ ∧ ‖scaled (size t) w‖ ≤ 1 ∧
      (‖scaled (size t) w‖ = 1 ∨ ray false i d (along t) ∈ frontier (P n))
    rw [scale_norm (size_mem t).1,ray_front i d h]
    exact ⟨ray_mem false i d h,(size_mem t).2,(cases_time t).symm⟩

lemma bend_mem (c : Data n) : bend c ∈ level n := by
  rcases c with ⟨q,w⟩|⟨i,d,t,w⟩
  · exact (level_iff _).mpr ((image_sq zero_le_one w).trans (on_core q.val q.property).symm)
  · exact (level_iff _).mpr (image_sq
      ((height_nn _).mpr (ray_mem true i d t.property)) w)

lemma polar (w : Space) : ∃ v : S, scaled ‖w‖ v = w := by
  by_cases z : w = 0
  · exact ⟨⟨pole,by simp [pole_norm]⟩,by simp [scaled,z]⟩
  exact write_unit z

lemma lay_full (z : Five) (hz : z ∈ body n) : ∃ c : Data n, lay c = z := by
  obtain ⟨q,w⟩ := z
  obtain ⟨p,h,r⟩ := (body_iff _).mp hz
  change q ∈ P n at p
  change ‖w‖ ≤ 1 at h
  change ‖w‖ = 1 ∨ q ∈ frontier (P n) at r
  rcases cases_region false q p with l|⟨i,d,u,rfl⟩
  · have e : ‖w‖ = 1 := r.resolve_right fun b => by
      obtain ⟨i,a⟩ := (rim_iff q p).mp b
      exact (flat_pos i q (l i)).ne' a
    exact ⟨.inl (⟨q,l⟩,⟨w,by simpa [mem_sphere] using e⟩),rfl⟩
  · obtain ⟨v,hv⟩ := polar w
    obtain ⟨t,a,b⟩ := find_time u.property ⟨norm_nonneg w,h⟩
      (r.symm.imp_left ((ray_front i d u.property).mp))
    exact ⟨.inr ⟨i,d,t,v⟩,by change ringFlat i d t v = _; rw [ringFlat,a,b,hv]⟩

lemma bend_full (z : Five) (hz : z ∈ level n) : ∃ c : Data n, bend c = z := by
  obtain ⟨q,w⟩ := z
  have e : Shared.sq w = height n q := (level_iff _).mp hz
  have m := (height_nn q).mp (e ▸ sq_nn w)
  obtain ⟨v,hv⟩ := polar w
  have b : ballImage (height n q) v = w := by
    have r : Shared.sq (scaled ‖w‖ v) = height n q := by rw [hv,e]
    rw [ballImage,← r,stretch_eq (norm_nonneg w),hv]
  rcases cases_region true q m with l|⟨i,d,u,rfl⟩
  · rw [on_core q l] at b
    exact ⟨.inl (⟨q,l⟩,v),Prod.ext rfl b⟩
  · exact ⟨.inr ⟨i,d,u,v⟩,Prod.ext rfl b⟩

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Parametrize
