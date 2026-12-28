import Arche.Lessons.Astra.GeoCurvesCurves2.Lobes

namespace Arche.Lessons.Astra.GeoCurvesCurves2.Regions
noncomputable section
open _root_.MeasureTheory Set Filter Topology Metric Complex ComplexConjugate Bornology
open scoped Real ENNReal
open Arche.Lessons.Astra.GeoCurvesCurves2.Shared
open Arche.Lessons.EntirePaths.ResiduePaths
open Arche.Lessons.SecondProofs.Curves hiding side
open Arche.Lessons.Astra.GeoCurvesCurves2.Lobes
variable {z w : ℂ} {t : ℝ}

lemma away (h : F z ≠ 0) : z ∉ J := by rw [curve]; exact h
lemma rOff : R ⊆ Jᶜ := fun _ h => away h.2.ne
lemma lOff : L ⊆ Jᶜ := fun _ h => away h.2.ne

/-- All points of one component have the same strict sign of F. -/
lemma trap {S : Set ℂ} (pc : IsPreconnected S) (off : S ⊆ Jᶜ)
    (hz : z ∈ S) (neg : F z < 0) : S ⊆ R ∪ L := by
  intro w hw
  rw [negative]
  by_contra! h
  obtain ⟨u,hu,eq⟩ := pc.intermediate_value hz hw cF.continuousOn
    (show (0:ℝ) ∈ Icc (F z) (F w) from ⟨neg.le,h⟩)
  exact off hu (by rw [curve]; exact eq)

lemma sign {S : Set ℂ} (pc : IsPreconnected S) (sub : S ⊆ R ∪ L)
    (hz : z ∈ S) (hw : w ∈ S) (zn : z.re < 0) (wp : 0 < w.re) : False := by
  obtain ⟨u,hu,eq⟩ := pc.intermediate_value hz hw continuous_re.continuousOn
    (show (0:ℝ) ∈ Icc z.re w.re from ⟨zn.le,wp.le⟩)
  exact (bounds (negative.mp (sub hu))).1 eq

lemma rightComp (hz : z ∈ R) : connectedComponentIn Jᶜ z = R := by
  refine Set.Subset.antisymm ?_ (rightConnected.subset_connectedComponentIn hz rOff)
  have m := mem_connectedComponentIn (rOff hz)
  have pc := isPreconnected_connectedComponentIn (x := z) (F := Jᶜ)
  have sub := trap pc (connectedComponentIn_subset _ _) m hz.2
  intro w hw
  exact (sub hw).resolve_right (fun h => sign pc sub hw m h.1 hz.1)

lemma leftComp (hz : z ∈ L) : connectedComponentIn Jᶜ z = L := by
  refine Set.Subset.antisymm ?_ (leftConnected.subset_connectedComponentIn hz lOff)
  have m := mem_connectedComponentIn (lOff hz)
  have pc := isPreconnected_connectedComponentIn (x := z) (F := Jᶜ)
  have sub := trap pc (connectedComponentIn_subset _ _) m hz.2
  intro w hw
  exact (sub hw).resolve_left (fun h => sign pc sub m hw hz.1 h.1)

lemma rpoint : (1/2 : ℂ) ∈ R := by norm_num [R,F]
lemma lpoint : (-1/2 : ℂ) ∈ L := by norm_num [L,F]

/-- The vertical ray with increasing absolute ordinate stays off the trace. -/
lemma escape (pos : 0 < F z) : ¬ Bornology.IsBounded (connectedComponentIn Jᶜ z) := by
  let s : ℝ := if z.im < 0 then -1 else 1
  let f := fun t : ℝ => (z.re : ℂ) + (s*t : ℝ)*I
  have absIm (t : ℝ) : |(f t).im| = |t| := by
    have e : |s| = 1 := by unfold s; split <;> norm_num
    simp [f,abs_mul,e]
  have sub : f '' Ici |z.im| ⊆ Jᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    have sq : z.im^2 ≤ (f t).im^2 := by
      rw [sq_le_sq, absIm]
      exact (mem_Ici.mp ht).trans (le_abs_self _)
    have re' : (f t).re = z.re := by simp [f]
    apply away
    unfold F at pos ⊢
    rw [re']
    exact (pos.trans_le (sub_le_sub_right sq _)).ne'
  have start : z ∈ f '' Ici |z.im| := by
    have e : s * |z.im| = z.im := by
      dsimp [s]; split
      · next h => rw [abs_of_neg h]; ring
      · next h => rw [abs_of_nonneg (not_lt.mp h),one_mul]
    exact ⟨|z.im|,mem_Ici.mpr le_rfl,by dsimp only [f]; rw [e,Complex.re_add_im]⟩
  have ray := (isPreconnected_Ici.image f (by unfold f; fun_prop)).subset_connectedComponentIn start sub
  intro h
  obtain ⟨M, hM⟩ := h.exists_norm_le
  let t := max M |z.im| + 1
  have ht : |z.im| ≤ t := by unfold t; linarith [le_max_right M |z.im|]
  have mm := (abs_im_le_norm _).trans (hM (f t) (ray ⟨t,ht,rfl⟩))
  rw [absIm] at mm
  have q : t ≤ M := (le_abs_self _).trans mm
  unfold t at q
  linarith [le_max_left M |z.im|]

theorem exactComponents : {U ∈ components Jᶜ | Bornology.IsBounded U} = {R,L} := by
  ext S
  constructor
  · rintro ⟨⟨z,off,rfl⟩,bd⟩
    have ne : F z ≠ 0 := by rw [curve] at off; exact off
    have h := negative.mpr (ne.lt_or_gt.resolve_right fun p => escape p bd)
    rcases h with hr|hl
    · exact .inl (rightComp hr)
    · exact .inr (leftComp hl)
  · rintro (rfl | h)
    · exact ⟨⟨_,rOff rpoint,(rightComp rpoint).symm⟩,bounded.subset subset_union_left⟩
    · rw [mem_singleton_iff] at h; subst S
      exact ⟨⟨_,lOff lpoint,(leftComp lpoint).symm⟩,bounded.subset subset_union_right⟩

theorem unionEq : enclosed J = R ∪ L := by rw [enclosed,exactComponents]; simp
end
end Arche.Lessons.Astra.GeoCurvesCurves2.Regions

