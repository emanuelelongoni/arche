import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialBrouwerCrumpledSheet1.Tyre
open Set Metric
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Y (o : E) (a : Fin 3 → E) := ⋃ i, segment ℝ o (a i)

lemma ray (o p : E) : segment ℝ o p = (fun t : ℝ => o + t • (p - o)) '' Icc 0 1 := by
  rw [segment_eq_image]
  congr 1
  funext t
  module

/-- Select the arm containing the image of the junction. Distance from the junction on
that arm, extended by zero on the other two arms, is a continuous coordinate. -/
lemma fixed (o : E) (a : Fin 3 → E)
    (meet : ∀ i j, i ≠ j → segment ℝ o (a i) ∩ segment ℝ o (a j) ⊆ {o})
    (f : Y o a → Y o a) (hf : Continuous f) : ∃ x, f x = x := by
  classical
  let z : Y o a := ⟨o, mem_iUnion.mpr ⟨0,left_mem_segment ℝ o (a 0)⟩⟩
  by_cases h : f z = z
  · exact ⟨z,h⟩
  have hn : (f z).val ≠ o := fun e => h (Subtype.ext e)
  obtain ⟨i,hi⟩ := mem_iUnion.mp (f z).property
  let s := segment ℝ o (a i)
  let b := ⋃ j : {j : Fin 3 // i ≠ j}, segment ℝ o (a j)
  have eq : Y o a = s ∪ b := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      by_cases e : i = j
      · subst j; exact Or.inl hj
      exact Or.inr (mem_iUnion.mpr ⟨⟨j,e⟩,hj⟩)
    rintro (hx|hx)
    · exact mem_iUnion.mpr ⟨i,hx⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨j.val,hj⟩
  have cl (j : Fin 3) : IsClosed (segment ℝ o (a j)) := by
    rw [ray]
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  let d := fun x : E => if x ∈ s then ‖x-o‖ else 0
  have cd : ContinuousOn d (Y o a) := by
    rw [eq]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (cl i) (isClosed_iUnion_of_finite fun j => cl j)
    · exact (show Continuous (fun x : E => ‖x-o‖) by fun_prop).continuousOn.congr
        fun x hx => ite_eq_left hx
    refine (continuousOn_const (c := (0:ℝ))).congr ?_
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    by_cases hs : x ∈ s
    · have e : x = o := meet i j.val j.property ⟨hs,hj⟩
      simp [d,e]
    exact ite_eq_right hs
  let R := ‖a i - o‖
  have val (x : E) (hx : x ∈ s) :
      ∃ t ∈ Icc (0:ℝ) 1, o + t • (a i - o) = x ∧ d x = t * R := by
    have he : d x = ‖x-o‖ := ite_eq_left hx
    rw [show s = _ from ray o (a i)] at hx
    obtain ⟨t,ht,rfl⟩ := hx
    refine ⟨t,ht,rfl,?_⟩
    rw [he,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  have bd (x : Y o a) : d x.val ≤ R := by
    by_cases hs : x.val ∈ s
    · obtain ⟨t,ht,_,e⟩ := val _ hs
      rw [e]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    rw [show d x.val = 0 from ite_eq_right hs]
    exact norm_nonneg _
  have hp : 0 < d (f z).val := by
    rw [show d (f z).val = ‖(f z).val - o‖ from ite_eq_left hi]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have rp := hp.trans_le (bd (f z))
  let path : Icc (0:ℝ) 1 → Y o a := fun t =>
    ⟨o + t.val • (a i - o), mem_iUnion.mpr ⟨i,by rw [ray]; exact ⟨t,t.property,rfl⟩⟩⟩
  have cp : Continuous path := by unfold path; fun_prop
  let q : Icc (0:ℝ) 1 → ℝ := fun t => d (f (path t)).val - t.val * R
  have cq : Continuous q := ((continuousOn_iff_continuous_domRestrict.mp cd).comp (hf.comp cp)).sub
    (continuous_subtypeVal.mul continuous_const)
  let l : Icc (0:ℝ) 1 := ⟨0,left_mem_Icc.mpr zero_le_one⟩
  let r : Icc (0:ℝ) 1 := ⟨1,right_mem_Icc.mpr zero_le_one⟩
  have ql : 0 < q l := by
    have e : path l = z := Subtype.ext (by simp [path,l,z])
    unfold q; rw [e]; simpa [l] using hp
  have qr : q r ≤ 0 := by simpa [q,r] using sub_nonpos.mpr (bd (f (path r)))
  obtain ⟨t,ht⟩ := intermediate_value_univ r l cq (show (0:ℝ) ∈ Icc (q r) (q l) from ⟨qr,ql.le⟩)
  have tp : 0 < t.val := lt_of_le_of_ne t.property.1 fun e =>
    ql.ne (by rw [← ht, show t = l from Subtype.ext e.symm])
  have et := sub_eq_zero.mp ht
  have hs : (f (path t)).val ∈ s := by
    by_contra h'
    exact (mul_pos tp rp).ne ((show (0:ℝ) = d (f (path t)).val from (ite_eq_right h').symm).trans et)
  obtain ⟨u,_,eu,du⟩ := val _ hs
  have ut := mul_right_cancel₀ rp.ne' (du.symm.trans et)
  exact ⟨path t, Subtype.ext (by rw [← eu,ut])⟩

theorem certificate :
    (∀ u : Circle, u ≠ 1 →
      Continuous (fun p : Circle × Circle => (u * p.1,p.2)) ∧
      ∀ p : Circle × Circle, (u * p.1,p.2) ≠ p) ∧
    (∀ r : ℝ, 0 < r → Continuous (fun x : sphere (0:E) r => -x) ∧
      ∀ x : sphere (0:E) r, -x ≠ x) ∧
    (∀ (o : E) (a : Fin 3 → E),
      (∀ i j, i ≠ j → segment ℝ o (a i) ∩ segment ℝ o (a j) ⊆ {o}) →
      ∀ f : Y o a → Y o a, Continuous f → ∃ x, f x = x) := by
  refine ⟨fun u hu => ⟨by fun_prop, ?_⟩, fun r hr => ⟨?_,?_⟩,fixed⟩
  · intro p h
    have he : u * p.1 = p.1 := congrArg Prod.fst h
    exact hu (mul_right_cancel (he.trans (one_mul _).symm))
  · exact (continuous_subtypeVal.neg).subtype_mk _
  intro x hx
  have e : -x.val = x.val := congrArg Subtype.val hx
  have z : (2:ℝ) • x.val = 0 := by
    rw [two_smul]
    simpa only [e] using neg_add_cancel x.val
  have h0 := (smul_eq_zero.mp z).resolve_left two_ne_zero
  have h1 := mem_sphere_zero_iff_norm.mp x.property
  rw [h0,norm_zero] at h1
  exact hr.ne h1

end
end Arche.Lessons.Astra.ClaimsDevTopSimplicialBrouwerCrumpledSheet1.Tyre
