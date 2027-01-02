import Mathlib
set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDeterminant1.Walker
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical

abbrev V := ℝ × ℝ

def det (a b : V) : ℝ := a.1*b.2 - a.2*b.1

def ht (a b : V) (x : ℝ) : ℝ := a.2 + (b.2 - a.2) * ((x-a.1)/(b.1-a.1))

def hits (a b : V) (x y : ℝ) : Prop :=
  (x ∈ Ioo a.1 b.1 ∨ x ∈ Ioo b.1 a.1) ∧ y = ht a b x

/-- Signed count of this edge below a given height; the boundary itself
belongs to the field, so the two types of crossing use opposite endpoints. -/
def step (a b : V) (x y : ℝ) : ℝ :=
  if x ∈ Ioo a.1 b.1 then (if ht a b x ≤ y then 1 else 0)
  else if x ∈ Ioo b.1 a.1 then (if ht a b x < y then -1 else 0)
  else 0

def inside (S : Set V) (x y : ℝ) : ℝ := S.indicator (fun _ => 1) (x,y)

variable {ι : Type*} [Fintype ι] (P : ι → V) (next : Equiv.Perm ι) (S : Set V)

/-- Local description of a compact polygonal field with its boundary
on the left of the walk. On vertical lines not through a vertex, each
boundary point lies on exactly one side. In its neighbourhood the field
is the closed left half-plane of that side. No convexity is required. -/
structure FieldOnLeft : Prop where
  compact : IsCompact S
  boundary : ∀ x ∉ range (fun i => (P i).1), ∀ y, (x,y) ∈ frontier S ↔
    ∃ i, hits (P i) (P (next i)) x y
  simple : ∀ x ∉ range (fun i => (P i).1), ∀ y i j,
    hits (P i) (P (next i)) x y → hits (P j) (P (next j)) x y → i = j
  left : ∀ x ∉ range (fun i => (P i).1), ∀ y i, hits (P i) (P (next i)) x y →
    ∀ᶠ z in 𝓝 (x,y), z ∈ S ↔ 0 ≤ det (P (next i) - P i) (z - P i)

lemma away {a b : V} {x y : ℝ} (h : ¬hits a b x y) :
    ∀ᶠ t in 𝓝 y, step a b x t = step a b x y := by
  rcases lt_trichotomy y (ht a b x) with lt|eq|gt
  · filter_upwards [gt_mem_nhds lt] with t ht'
    change t < _ at ht'
    simp [step,lt.not_ge,lt.not_gt,ht'.not_ge,ht'.not_gt]
  · have notin : ¬ (x ∈ Ioo a.1 b.1 ∨ x ∈ Ioo b.1 a.1) := fun e => h ⟨e,eq⟩
    simp [step,(not_or.mp notin).1,(not_or.mp notin).2]
  · filter_upwards [lt_mem_nhds gt] with t ht'
    change _ < t at ht'
    simp [step,gt,gt.le,ht',ht'.le]

lemma at_side {a b : V} {x y : ℝ} (h : hits a b x y)
    (hl : ∀ᶠ z in 𝓝 (x,y), z ∈ S ↔ 0 ≤ det (b-a) (z-a)) :
    ∀ᶠ t in 𝓝 y, inside S x t - step a b x t = inside S x y - step a b x y := by
  have hw : ∀ᶠ t in 𝓝 y, (x,t) ∈ S ↔ 0 ≤ det (b-a) ((x,t)-a) :=
    (show ContinuousAt (Prod.mk x) y by fun_prop).eventually hl
  have ne : b.1 - a.1 ≠ 0 := by rcases h.1 with h|h <;> rcases h with ⟨u,v⟩ <;> linarith
  have eq (t : ℝ) : det (b-a) ((x,t)-a) = (b.1-a.1)*(t - ht a b x) := by
    simp only [det,Prod.fst_sub,Prod.snd_sub,ht]
    field_simp
    ring
  filter_upwards [hw] with t he
  have h0 := hw.self_of_nhds
  rw [eq] at h0 he
  rcases h.1 with ⟨u,v⟩|⟨u,v⟩
  · have pos : 0 < b.1-a.1 := by linarith
    simp only [inside,Set.indicator,he,h0,mul_nonneg_iff_of_pos_left pos,sub_nonneg,step,
      ite_eq_left (show x ∈ Ioo a.1 b.1 from ⟨u,v⟩), sub_self]
  · have neg : b.1-a.1 < 0 := by linarith
    have out : x ∉ Ioo a.1 b.1 := fun h => u.not_ge h.2.le
    simp only [inside,Set.indicator,he,h0,mul_nonneg_iff,neg.not_ge,neg.le,sub_nonpos,false_and,true_and,false_or,step,
      ite_eq_right out,ite_eq_left (show x ∈ Ioo b.1 a.1 from ⟨u,v⟩)]
    split_ifs <;> norm_num <;> linarith

lemma off_boundary (cl : IsClosed S) {x y : ℝ} (h : (x,y) ∉ frontier S) :
    ∀ᶠ t in 𝓝 y, inside S x t = inside S x y := by
  have hc : ContinuousAt (Prod.mk x) y := by fun_prop
  by_cases hy : (x,y) ∈ S
  · have e : (x,y) ∈ interior S := by
      by_contra ne
      exact h ⟨subset_closure hy,ne⟩
    filter_upwards [hc.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp e)] with t ht'
    simp [inside,hy,show (x,t) ∈ S from ht']
  · filter_upwards [hc.preimage_mem_nhds (cl.isOpen_compl.mem_nhds hy)] with t ht'
    simp [inside,hy,show (x,t) ∉ S from ht']

variable {P next S} (H : FieldOnLeft P next S) {x : ℝ}
include H
/-- On any vertical line avoiding vertices, the indicator and the edge
count have identical jumps. Their difference is therefore constant. -/
lemma count (hx : x ∉ range (fun i => (P i).1)) (y : ℝ) :
    inside S x y = ∑ i, step (P i) (P (next i)) x y := by
  let f := fun y : ℝ => inside S x y - ∑ i, step (P i) (P (next i)) x y
  have lc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    have stable (I : Finset ι) (hi : ∀ j ∈ I, ¬ hits (P j) (P (next j)) x s) :
        ∀ᶠ t in 𝓝 s, ∑ j ∈ I, step (P j) (P (next j)) x t =
          ∑ j ∈ I, step (P j) (P (next j)) x s := by
      have all : ∀ᶠ t in 𝓝 s, ∀ j : I, step (P j) (P (next j)) x t =
          step (P j) (P (next j)) x s := eventually_all.mpr fun j => away (hi j j.property)
      filter_upwards [all] with t ht'
      exact Finset.sum_congr rfl fun j hj => ht' ⟨j,hj⟩
    by_cases h : (x,s) ∈ frontier S
    · obtain ⟨i,hi⟩ := (H.boundary x hx s).mp h
      filter_upwards [at_side S hi (H.left x hx s i hi),
        stable (Finset.univ.erase i) (fun j hj h' => (Finset.mem_erase.mp hj).1
          (H.simple x hx s j i h' hi))] with t hm he
      unfold f
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _
        (Finset.mem_univ i),he]
      linarith
    · filter_upwards [off_boundary S H.compact.isClosed h,
        stable Finset.univ (fun i _ hi => h ((H.boundary x hx s).mpr ⟨i,hi⟩))] with t h1 h2
      exact congrArg₂ (· - ·) h1 h2
  obtain ⟨m,hm⟩ := H.compact.bddBelow_image continuous_snd.continuousOn
  obtain ⟨b,hb⟩ := (Set.finite_range fun i => ht (P i) (P (next i)) x).bddBelow
  let t := min m b - 1
  have h1 : (x,t) ∉ S := fun h => (show t < m by unfold t; linarith [min_le_left m b]).not_ge
    (hm ⟨_,h,rfl⟩)
  have h2 (i : ι) : step (P i) (P (next i)) x t = 0 := by
    have ht' : t < ht (P i) (P (next i)) x :=
      lt_of_lt_of_le (show t < b by unfold t; linarith [min_le_right m b]) (hb ⟨i,rfl⟩)
    simp [step,ht'.not_ge,ht'.not_gt]
  apply sub_eq_zero.mp
  change f y = 0
  rw [lc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ y) (mem_univ t)]
  simp [f,inside,h1,h2]

omit H
def strip (a b : V) (M x : ℝ) : ℝ :=
  (Ioo a.1 b.1).indicator (fun s => M - ht a b s) x -
  (Ioo b.1 a.1).indicator (fun s => M - ht a b s) x

lemma strip_cont (a b : V) (M : ℝ) : Continuous (fun s => M - ht a b s) := by
  unfold ht
  fun_prop

lemma strip_int (a b : V) (M : ℝ) : Integrable (strip a b M) := by
  have h (c d : ℝ) : Integrable ((Ioo c d).indicator (fun s => M - ht a b s)) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      ((strip_cont a b M).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  exact (h _ _).sub (h _ _)

lemma trapezoid (a b : V) (M : ℝ) :
    (∫ s, strip a b M s) = (b.1 - a.1) * (M - (a.2+b.2)/2) := by
  have h (c d : ℝ) : Integrable ((Ioo c d).indicator (fun s => M - ht a b s)) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      ((strip_cont a b M).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  unfold strip
  rw [integral_sub (h _ _) (h _ _), integral_indicator measurableSet_Ioo,
    integral_indicator measurableSet_Ioo, ← integral_Icc_eq_integral_Ioo,
    ← integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
  change (∫ s in a.1..b.1, M - ht a b s) = _
  have eq (s : ℝ) : M - ht a b s = (M-a.2) - (b.2-a.2)/(b.1-a.1)*(s-a.1) := by
    unfold ht; ring
  simp_rw [eq]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (f := fun s : ℝ => s) (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      integral_id,intervalIntegral.integral_const,intervalIntegral.integral_const, smul_eq_mul,
      smul_eq_mul]
  by_cases hz : b.1-a.1 = 0
  · rw [sub_eq_zero.mp hz]; ring
  field_simp
  ring


lemma vertical (a b : V) (x M : ℝ) (bound : hits a b x (ht a b x) → ht a b x ≤ M) :
    IntegrableOn (step a b x) (Iic M) ∧ (∫ y in Iic M, step a b x y) = strip a b M x := by
  by_cases h : x ∈ Ioo a.1 b.1
  · have no : x ∉ Ioo b.1 a.1 := fun k => h.1.not_ge k.2.le
    have eq : step a b x = (Ici (ht a b x)).indicator (fun _ => 1) := by
      funext y; simp [step,h,Set.indicator]
    rw [eq,integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet,
      inter_comm,Iic_inter_Ici,setIntegral_indicator measurableSet_Ici, Iic_inter_Ici]
    refine ⟨integrableOn_const,?_⟩
    simp [strip,h,no,Real.volume_real_Icc,
      max_eq_left (sub_nonneg.mpr (bound ⟨Or.inl h,rfl⟩))]
  by_cases k : x ∈ Ioo b.1 a.1
  · have eq : step a b x = (Ioi (ht a b x)).indicator (fun _ => -1) := by
      funext y; simp [step,h,k,Set.indicator]
    rw [eq,integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
      inter_comm,Iic_inter_Ioi,setIntegral_indicator measurableSet_Ioi, Iic_inter_Ioi]
    refine ⟨integrableOn_const,?_⟩
    simp [strip,h,k,Real.volume_real_Ioc,
      max_eq_left (sub_nonneg.mpr (bound ⟨Or.inr k,rfl⟩))]
  have e : step a b x = 0 := by funext y; simp [step,h,k]
  simp [e,h,k,strip]
  exact integrable_zero _ _ _

include H
lemma slice (M : ℝ) (hm : ∀ z ∈ S, z.2 ≤ M) (hx : x ∉ range (fun i => (P i).1)) :
    (∫ y, inside S x y) = ∑ i, strip (P i) (P (next i)) M x := by
  have h (i : ι) := vertical (P i) (P (next i)) x M (fun hh =>
    hm _ (H.compact.isClosed.frontier_subset ((H.boundary x hx _).mpr ⟨i,hh⟩)))
  have cut : inside S x = (Iic M).indicator (inside S x) := by
    funext y
    by_cases e : y ≤ M
    · exact (indicator_of_mem e _).symm
    have out : (x,y) ∉ S := fun h => e (hm _ h)
    rw [indicator_of_notMem (show y ∉ Iic M from e)]
    exact indicator_of_notMem out _
  conv_lhs => rw [cut,integral_indicator measurableSet_Iic]
  simp_rw [count H hx]
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  exact Finset.sum_congr rfl (fun i _ => (h i).2)

/-- Area of a compact polygonal field from its oriented sides, with
arbitrary origin. P indexes the vertices and next gives cyclic succession.
The proof also allows several disjoint boundary cycles. -/
theorem bySlices (O : V) :
    volume.real S = (1/2 : ℝ) * ∑ i, det (P i - O) (P (next i) - O) := by
  obtain ⟨M,hM⟩ := H.compact.bddAbove_image continuous_snd.continuousOn
  have sm := H.compact.measurableSet
  have int : Integrable (S.indicator (1 : V → ℝ)) volume :=
    (integrable_indicator_iff sm).mpr (integrableOn_const H.compact.measure_lt_top.ne)
  rw [← integral_indicator_one sm,Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod] at int
  rw [integral_prod _ int]
  change (∫ x, ∫ y, inside S x y) = _
  have h : (fun x => ∫ y, inside S x y) =ᵐ[volume]
      (fun x => ∑ i, strip (P i) (P (next i)) M x) := by
    have ae : ∀ᵐ x ∂volume, x ∉ range (fun i => (P i).1) := by
      simpa only [ae_iff, not_not] using! (Set.finite_range fun i => (P i).1).measure_zero volume
    filter_upwards [ae] with x hx
    exact slice H M (fun z hz => hM ⟨z,hz,rfl⟩) hx
  rw [integral_congr_ae h, integral_finsetSum _ (fun i _ => strip_int _ _ _)]
  let g := fun a : V => M*a.1 - a.1*a.2/2 - det a O/2
  have each (i : ι) : (∫ s, strip (P i) (P (next i)) M s) =
      (1/2 : ℝ) * det (P i - O) (P (next i) - O) + (g (P (next i)) - g (P i)) := by
    rw [trapezoid]
    simp only [g,det,Prod.fst_sub,Prod.snd_sub]
    ring
  simp_rw [each]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Equiv.sum_comp next (fun i => g (P i)),
    sub_self,add_zero,Finset.mul_sum]

omit H

lemma hits_open {a b : V} {y : ℝ} (hx : a.1 ≠ x) :
    hits a b x y ↔ (x,y) ∈ openSegment ℝ a b := by
  rw [openSegment_eq_image]
  constructor
  · rintro ⟨h,rfl⟩
    have ne : b.1-a.1 ≠ 0 := by rcases h with ⟨u,v⟩|⟨u,v⟩ <;> linarith
    refine ⟨(x-a.1)/(b.1-a.1),?_,?_⟩
    · rcases h with ⟨u,v⟩|⟨u,v⟩
      · have pos : 0 < b.1-a.1 := by linarith
        exact ⟨div_pos (by linarith) pos,(div_lt_one pos).mpr (by linarith)⟩
      · have neg : b.1-a.1 < 0 := by linarith
        exact ⟨div_pos_of_neg_of_neg (by linarith) neg,(div_lt_iff_of_neg neg).mpr (by linarith)⟩
    · apply Prod.ext <;> simp [ht] <;> field_simp <;> ring
  · rintro ⟨t,⟨h0,h1⟩,h⟩
    have ex := congrArg Prod.fst h
    have ey := congrArg Prod.snd h
    change (1-t)*a.1+t*b.1 = x at ex
    change (1-t)*a.2+t*b.2 = y at ey
    have ne : b.1-a.1 ≠ 0 := by
      intro e
      apply hx
      rw [sub_eq_zero.mp e] at ex
      linarith
    constructor
    · rcases lt_or_gt_of_ne ne with lt|gt
      · right; constructor <;> nlinarith
      · left; constructor <;> nlinarith
    · have e : (x-a.1)/(b.1-a.1) = t := (div_eq_iff ne).mpr (by linarith)
      rw [ht,e]
      linarith

/-- The walker's sum. The field is compact, with the indicated closed
segments as its boundary, no overlap of open sides, and the field locally
on the left at each interior point of a side. The successor permutation
can consist of a single cycle or several boundary components. -/
theorem certificate (P : ι → V) (next : Equiv.Perm ι) (S : Set V) (compact : IsCompact S)
    (boundary : frontier S = ⋃ i, segment ℝ (P i) (P (next i)))
    (simple : Pairwise fun i j => Disjoint (openSegment ℝ (P i) (P (next i)))
      (openSegment ℝ (P j) (P (next j))))
    (left : ∀ i, ∀ z ∈ openSegment ℝ (P i) (P (next i)),
      ∀ᶠ w in 𝓝 z, w ∈ S ↔ 0 ≤ det (P (next i) - P i) (w - P i)) (O : V) :
    volume.real S = (1/2 : ℝ) * ∑ i, det (P i - O) (P (next i) - O) := by
  apply bySlices (P := P) (next := next)
  refine ⟨compact,?_,?_,?_⟩
  · intro x hx y
    have ne (i : ι) : P i ≠ (x,y) := fun e => hx ⟨i,congrArg Prod.fst e⟩
    rw [boundary,mem_iUnion]
    apply exists_congr
    intro i
    rw [hits_open (fun e => hx ⟨i,e⟩)]
    exact ⟨mem_openSegment_of_ne_left_right (ne i) (ne _),fun h => openSegment_subset_segment _ _ _ h⟩
  · intro x hx y i j hi hj
    by_contra h
    exact Set.disjoint_left.mp (simple h) ((hits_open (fun e => hx ⟨i,e⟩)).mp hi)
      ((hits_open (fun e => hx ⟨j,e⟩)).mp hj)
  · intro x hx y i hi
    exact left i _ ((hits_open (fun e => hx ⟨i,e⟩)).mp hi)

end
end Arche.Lessons.Astra.ClaimsDeterminant1.Walker
