import Arche.Lessons.Astra.AnaPiecesComputation1.Shared
import Arche.Lessons.GeoPlane.Lipschitz

namespace Arche.Lessons.Astra.AnaPiecesComputation1.Geometry
open MeasureTheory Set Filter Arche.Lessons.Astra.AnaPiecesComputation1.Shared
open scoped RealInnerProductSpace Topology ContDiff NNReal
noncomputable section

open Arche.Lessons.GeoPlane.Shared InnerProductGeometry

def cross (a b : P) := a 0 * b 1 - a 1 * b 0

lemma dot (a b : P) : ⟪a,b⟫ = a 0 * b 0 + a 1 * b 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

lemma norm2 (a : P) : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, dot]; ring

lemma det (a b : P) : Real.sin (angle a b) * (‖a‖ * ‖b‖) = |cross a b| := by
  rw [sin_angle_mul_norm_mul_norm, ← Real.sqrt_sq_eq_abs]
  congr 1
  simp only [dot, cross]
  ring

structure Cell (h σ : ℝ) where
  p : P
  q : P
  r : P
  full : (interior (tri p q r)).Nonempty
  qa : q ≠ p
  ra : r ≠ p
  short₁ : ‖q-p‖ ≤ h
  short₂ : ‖r-p‖ ≤ h
  sine : σ ≤ Real.sin (angle (q-p) (r-p))

variable {h σ : ℝ} {Ω : Set P} {ι : Type} [Fintype ι]

def Cell.T (t : Cell h σ) := tri t.p t.q t.r
def Cell.corners (t : Cell h σ) : Set P := {t.p, t.q, t.r}

lemma Cell.closed (t : Cell h σ) : IsClosed t.T :=
  ((Set.toFinite ({t.p,t.q,t.r} : Set P)).isCompact_convexHull ℝ).isClosed

lemma Cell.ae (t : Cell h σ) : t.T =ᵐ[volume] interior t.T := by
  have c : Convex ℝ t.T := convex_convexHull _ _
  filter_upwards [ae_iff.mpr (show volume {x | ¬ x ∉ frontier t.T} = 0 by
    simpa using c.addHaar_frontier volume)] with x hx
  exact ⟨fun h => by_contra fun k => hx ⟨subset_closure h,k⟩, fun h => interior_subset h⟩

/-- A conforming triangulation with the chosen angle first on each cell.
The shared segment may reduce to a single vertex. -/
structure Mesh (ι : Type) [Fintype ι] (Ω : Set P) (h σ : ℝ) where
  o : IsOpen Ω
  b : Bornology.IsBounded Ω
  pos : 0 < σ
  cell : ι → Cell h σ
  cover : closure Ω = ⋃ i, (cell i).T
  inside : ∀ i, interior (cell i).T ⊆ Ω
  sep : ∀ i j, i ≠ j → Disjoint (interior (cell i).T) (interior (cell j).T)
  meet : ∀ i j, i ≠ j → ∀ x ∈ (cell i).T, x ∈ (cell j).T →
    ∃ a ∈ (cell i).corners ∩ (cell j).corners, ∃ b ∈ (cell i).corners ∩ (cell j).corners,
      x ∈ segment ℝ a b
  border : ∀ x ∈ frontier Ω, ∃ i, ∃ a ∈ (cell i).corners ∩ frontier Ω,
    ∃ b ∈ (cell i).corners ∩ frontier Ω, x ∈ segment ℝ a b

def line (c : ℝ) (v : P) (x : P) := c + ⟪v,x⟫

lemma on_segment {c d : ℝ} {v w a b x : P} (hx : x ∈ segment ℝ a b)
    (ha : line c v a = line d w a) (hb : line c v b = line d w b) :
    line c v x = line d w x := by
  rw [segment_eq_image'] at hx
  obtain ⟨t,_,rfl⟩ := hx
  simp only [line, inner_add_right, real_inner_smul_right, inner_sub_right] at *
  linear_combination (1-t)*ha + t*hb

lemma fit (t : Cell h σ) (hs : 0 < σ) (u : P → ℝ) :
    ∃ c v, ∀ x ∈ t.corners, line c v x = u x := by
  let a := t.q-t.p
  let b := t.r-t.p
  have na := norm_pos_iff.mpr (sub_ne_zero.mpr t.qa)
  have nb := norm_pos_iff.mpr (sub_ne_zero.mpr t.ra)
  have nz : cross a b ≠ 0 := abs_pos.mp (by
    rw [← det]; exact mul_pos (hs.trans_le t.sine) (mul_pos na nb))
  let A := u t.q - u t.p
  let B := u t.r - u t.p
  let v : P := !₂[(A*b 1-B*a 1)/cross a b, (B*a 0-A*b 0)/cross a b]
  have va : ⟪v,a⟫ = A := by
    simp [dot, v]
    field_simp
    unfold cross
    ring
  have vb : ⟪v,b⟫ = B := by
    simp [dot, v]
    field_simp
    unfold cross
    ring
  unfold a A at va
  unfold b B at vb
  rw [inner_sub_right] at va vb
  refine ⟨u t.p - ⟪v,t.p⟫,v,?_⟩
  simp only [Cell.corners, mem_insert_iff, mem_singleton_iff]
  rintro x (rfl | rfl | rfl) <;> unfold line <;> linarith

variable (M : Mesh ι Ω h σ)

/-- Zero extension off the domain. -/
def V (f : P → ℝ) := (∀ x ∉ Ω, f x = 0) ∧ ∀ i, ∃ c v, EqOn f (line c v) (M.cell i).T

lemma interpolate (u : P → ℝ) (hu : ∀ x ∈ frontier Ω, u x = 0) :
    ∃ f, V M f ∧ ∀ i, EqOn f u (M.cell i).corners := by
  classical
  choose c v hit using fun i => fit (M.cell i) M.pos u
  let f (x : P) := if k : ∃ i, x ∈ (M.cell i).T then line (c k.choose) (v k.choose) x else 0
  have eq (i : ι) : EqOn f (line (c i) (v i)) (M.cell i).T := by
    intro x hx
    have k : ∃ j, x ∈ (M.cell j).T := ⟨i,hx⟩
    rw [show f x = line (c k.choose) (v k.choose) x by simp [f,k]]
    by_cases e : k.choose = i
    · rw [e]
    obtain ⟨a,ha,b,hb,hs⟩ := M.meet _ _ e _ k.choose_spec hx
    exact on_segment hs ((hit _ _ ha.1).trans (hit _ _ ha.2).symm)
      ((hit _ _ hb.1).trans (hit _ _ hb.2).symm)
  refine ⟨f,⟨?_,fun i => ⟨_,_,eq i⟩⟩,fun i x hx =>
    (eq i (subset_convexHull ℝ (M.cell i).corners hx)).trans (hit i x hx)⟩
  intro x hx
  by_cases hc : x ∈ closure Ω
  · obtain ⟨i,a,ha,b,hb,hx'⟩ := M.border x ⟨hc,fun k => hx (interior_subset k)⟩
    have cv : Convex ℝ (M.cell i).T := convex_convexHull _ _
    have sub : (M.cell i).corners ⊆ (M.cell i).T := subset_convexHull ℝ _
    rw [eq i (cv.segment_subset (sub ha.1) (sub hb.1) hx')]
    have z (y) (hy : y ∈ (M.cell i).corners ∩ frontier Ω) : line (c i) (v i) y = line 0 0 y := by
      rw [hit i y hy.1, hu y hy.2]; simp [line]
    simpa [line] using on_segment hx' (z a ha) (z b hb)
  · rw [M.cover,mem_iUnion] at hc
    simp [f,hc]


/-- Propagate a pointwise slope bound along a segment, as in GeoPlane.Gluing.Pieces.along. -/
lemma along {f : P → ℝ} {K : ℝ≥0}
    (near : ∀ x, ∀ᶠ y in 𝓝 x, |f y - f x| ≤ K * dist y x) : LipschitzWith K f := by
  have cf : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (by simpa only [Real.dist_eq] using near x : ∀ᶠ y in 𝓝 x, dist (f y) (f x) ≤ K * dist y x) ?_
    simpa using (show Continuous (fun y => (K:ℝ) * dist y x) by fun_prop).tendsto x
  apply LipschitzWith.of_dist_le_mul
  intro y x
  let c : ℝ → P := fun t => x + t • (y-x)
  have cc : Continuous c := by fun_prop
  let S : Set ℝ := {t | |f (c t) - f x| ≤ K * (t * dist y x)}
  have cl : IsClosed (S ∩ Icc 0 1) :=
    (isClosed_le (by fun_prop : Continuous (fun t => |f (c t) - f x|))
      (by fun_prop : Continuous (fun t : ℝ => (K:ℝ) * (t * dist y x)))).inter isClosed_Icc
  have one : (1:ℝ) ∈ S := by
    refine cl.mem_of_ge_of_forall_exists_gt (by simp [S,c]) zero_le_one fun t ht => ?_
    obtain ⟨r,hr,hrt⟩ := (((cc.tendsto t).eventually (near (c t))).filter_mono
      nhdsWithin_le_nhds |>.and (Ioc_mem_nhdsGT ht.2.2)).exists
    refine ⟨r,?_,hrt⟩
    have d : dist (c r) (c t) = (r-t) * dist y x := by
      simp only [c,dist_add_left]
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr hrt.1), dist_eq_norm]
    change |f (c r) - f x| ≤ K * (r * dist y x)
    rw [d] at hr
    exact (abs_sub_le _ (f (c t)) _).trans ((add_le_add hr
      (show |f (c t)-f x| ≤ K*(t*dist y x) from ht.1)).trans (by right; ring))
  rw [Real.dist_eq]
  simpa [S,c] using one

lemma conform {f : P → ℝ} (hf : V M f) : Rep Ω f (gradient f) := by
  choose a v eq using hf.2
  let K := ∑ i, ‖v i‖₊
  apply Arche.Lessons.GeoPlane.Lipschitz.lipschitz_rep M.b M.o (K := K) _ hf.1
  apply along
  intro x
  have each (i : ι) : ∀ᶠ y in 𝓝 x, y ∈ (M.cell i).T → x ∈ (M.cell i).T := by
    by_cases hx : x ∈ (M.cell i).T
    · exact Eventually.of_forall fun _ _ => hx
    filter_upwards [(M.cell i).closed.isOpen_compl.mem_nhds hx] with y hy k using absurd k hy
  have outside : ∀ᶠ y in 𝓝 x, x ∈ Ω → y ∈ Ω := by
    by_cases hx : x ∈ Ω
    · filter_upwards [M.o.mem_nhds hx] with _ k _ using k
    exact Eventually.of_forall fun _ k => absurd k hx
  filter_upwards [eventually_all.mpr each,outside] with y hy ho
  by_cases cy : y ∈ closure Ω
  · rw [M.cover,mem_iUnion] at cy
    obtain ⟨i,k⟩ := cy
    rw [eq i k, eq i (hy i k), line,line,add_sub_add_left_eq_sub, ← inner_sub_right, dist_eq_norm]
    have l : ‖v i‖₊ ≤ K := Finset.single_le_sum (f := fun j => ‖v j‖₊)
      (fun j _ => zero_le) (Finset.mem_univ i)
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (show ‖v i‖ ≤ (K:ℝ) from l) (norm_nonneg _))
  · rw [hf.1 y (fun k => cy (subset_closure k)), hf.1 x (fun k => cy (subset_closure (ho k)))]
    rw [sub_zero, abs_zero]; exact mul_nonneg K.2 dist_nonneg


lemma grad_line {f : P → ℝ} {i : ι} {c : ℝ} {v : P}
    (hf : EqOn f (line c v) (M.cell i).T) {x : P} (hx : x ∈ interior (M.cell i).T) :
    gradient f x = v := by
  have ev := hf.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hx)
  have d : HasFDerivAt (line c v) (InnerProductSpace.toDual ℝ P v) x :=
    (InnerProductSpace.toDual ℝ P v).hasFDerivAt.const_add c
  rw [gradient,ev.fderiv_eq,d.fderiv,LinearIsometryEquiv.symm_apply_apply]

lemma split_integral {F : P → ℝ} (hf : IntegrableOn F Ω) :
    (∫ x in Ω, F x) = ∑ i, ∫ x in (M.cell i).T, F x := by
  have ae : Ω =ᵐ[volume] ⋃ i, interior (M.cell i).T := by
    filter_upwards [eventually_all.mpr (fun i => (M.cell i).ae)] with x hx
    rw [mem_iUnion]
    constructor
    · intro h
      have k := subset_closure h
      rw [M.cover,mem_iUnion] at k
      obtain ⟨i,hi⟩ := k
      exact ⟨i,(hx i).mp hi⟩
    · rintro ⟨i,hi⟩
      exact M.inside i hi
  rw [setIntegral_congr_set ae, integral_iUnion_fintype (fun i => isOpen_interior.measurableSet)
    (fun i j => M.sep i j) (fun i => hf.mono_set (M.inside i))]
  exact Finset.sum_congr rfl fun i _ => setIntegral_congr_set (M.cell i).ae.symm

end
end Arche.Lessons.Astra.AnaPiecesComputation1.Geometry
