import Arche.Lessons.Convex.Separation
import Arche.Lessons.Degree.Degree

open Set Metric Arche.Lessons.Convex.Separation
open scoped RealInnerProductSpace
namespace Arche.Lessons.Degree.BrouwerByDegree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {C : Set E}

/-- top.simplicial.brouwer.proof-by-degree, nearest-point reduction. -/
theorem projection (hC : IsCompact C) (hn : C.Nonempty) (cv : Convex ℝ C) :
    ∃ π : E → E, Continuous π ∧ (∀ x, π x ∈ C) ∧ (∀ x ∈ C, π x = x) ∧
      ∀ x, Best C x (π x) := by
  choose π hp hb using fun x => attain hC.isClosed hn x
  refine ⟨π, ?_, hp, ?_, hb⟩
  · apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    have a := angle cv (hp x) (hb x) _ (hp y)
    rw [← neg_sub (π x) (π y), inner_neg_right] at a
    have b := angle cv (hp y) (hb y) _ (hp x)
    have d : 0 ≤ ⟪x - π x - (y - π y), π x - π y⟫ := by
      rw [inner_sub_left]; linarith
    rw [show x - π x - (y - π y) = x-y-(π x-π y) by abel,
      inner_sub_left, real_inner_self_eq_norm_sq] at d
    nlinarith [real_inner_le_norm (x-y) (π x-π y), norm_nonneg (x-y)]
  · intro x hx
    have h := hb x x hx
    exact (sub_eq_zero.mp (by simpa using h : x - π x = 0)).symm

/-- top.simplicial.brouwer.proof-by-degree, deformation up to the degree comparison. -/
theorem deformation (hC : IsCompact C) (hn : C.Nonempty) (cv : Convex ℝ C)
    (f : E → E) (hf : ContinuousOn f C) (hm : MapsTo f C C) :
    (∃ x ∈ C, f x = x) ∨
    ∃ (R : ℝ) (h : E → E), 0 < R ∧ Continuous h ∧
      (∀ x, x - h x = 0 → x ∈ C ∧ f x = x) ∧
      Continuous (fun z : ℝ × E => z.2 - z.1 • h z.2) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ x, ‖x‖ = R → x - t • h x ≠ 0 := by
  obtain ⟨r, hr⟩ := hC.isBounded.exists_norm_le
  let R := max r 1
  have pos : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨π,hπ,hp,he,_⟩ := projection hC hn cv
  let h := f ∘ π
  have ch : Continuous h := hf.comp_continuous hπ hp
  have mem (x : E) : h x ∈ C := hm (hp x)
  have fixed (x : E) (hx : x - h x = 0) : x ∈ C ∧ f x = x := by
    have eq := sub_eq_zero.mp hx
    have hc : x ∈ C := eq.symm ▸ mem x
    exact ⟨hc, by simpa [h,he x hc] using eq.symm⟩
  by_cases b : ∃ x : E, ‖x‖ = R ∧ x - h x = 0
  · obtain ⟨x,_,hx⟩ := b
    exact .inl ⟨x,fixed x hx⟩
  refine .inr ⟨R,h,pos,ch,fixed, by fun_prop, ?_⟩
  intro t ht x hx hz
  rcases ht.2.eq_or_lt with e|e
  · exact b ⟨x,hx,by simpa [e] using hz⟩
  have lt : ‖t • h x‖ < R := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left ((hr _ (mem x)).trans (le_max_left r 1)) ht.1).trans_lt
      (mul_lt_of_lt_one_left pos e)
  rw [← sub_eq_zero.mp hz,hx] at lt
  exact lt_irrefl _ lt

/-- top.simplicial.brouwer.proof-by-degree. A continuous map of a nonempty compact convex set to
itself has a fixed point: `x - h x` can be deformed into the identity, so its degree is one. -/
theorem brouwer (hC : IsCompact C) (hn : C.Nonempty) (cv : Convex ℝ C)
    (f : C → C) (hf : Continuous f) : ∃ x, f x = x := by
  classical
  let F : E → E := fun x => if h : x ∈ C then f ⟨x,h⟩ else 0
  have eF (x : C) : F x = f x := by simp [F]
  have cF : ContinuousOn F C := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtypeVal.comp hf).congr fun x => (eF x).symm
  have mF : MapsTo F C C := fun x hx => by rw [eF ⟨x,hx⟩]; exact (f ⟨x,hx⟩).2
  suffices ∃ x ∈ C, F x = x by
    obtain ⟨x,hx,e⟩ := this
    exact ⟨⟨x,hx⟩,Subtype.ext ((eF ⟨x,hx⟩).symm.trans e)⟩
  rcases deformation hC hn cv F cF mF with h | ⟨R,h,hR,ch,fixed,cH,av⟩
  · exact h
  obtain ⟨deg,hdeg⟩ := Degree.degree E
  obtain ⟨_,one,hom,_,exc⟩ := hdeg (ball 0 R) isOpen_ball isBounded_ball
  have fr {x : E} (hx : x ∈ frontier (ball (0:E) R)) : ‖x‖ = R := by
    rw [frontier_ball _ hR.ne'] at hx
    simpa using hx
  have eq := hom (fun z => z.2 - z.1 • h z.2) (fun _ => 0) cH.continuousOn continuousOn_const
    (fun t ht x hx => av t ht x (fr hx)) 1 (by simp) 0 (by simp)
  simp only [one_smul, zero_smul, sub_zero] at eq
  rw [one 0 (mem_ball_self hR)] at eq
  obtain ⟨x,_,hx⟩ := (exc (fun x => x - h x) 0 (continuous_id.sub ch).continuousOn
    (fun x hx => by simpa using av 1 (by simp) x (fr hx))).2 (by rw [eq]; exact one_ne_zero)
  exact ⟨x,fixed x hx⟩

end Arche.Lessons.Degree.BrouwerByDegree
