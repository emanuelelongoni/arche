import Mathlib

open Set MeasureTheory Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadStringFingerInTheMiddle1.Speed

def u (F : ℝ → ℝ) (x t : ℝ) := (F (x+t)+F (x-t))/2

structure Tent (F : ℝ → ℝ) (a : ℝ) : Prop where
  pos : 0 < a
  lt : a < 1
  odd : ∀ y, F (-y) = -F y
  per : Function.Periodic F 2
  left : ∀ y ∈ Icc 0 a, F y = y/a
  right : ∀ y ∈ Icc a 1, F y = (1-y)/(1-a)

variable {F : ℝ → ℝ} {a x t : ℝ} (h : Tent F a)
include h

private lemma up (y : ℝ) (hy : y ∈ Icc (-a) a) : F y = y/a := by
  rcases le_total 0 y with p|p
  · exact h.left y ⟨p,hy.2⟩
  · have e := h.left (-y) ⟨by linarith,by linarith [hy.1]⟩
    rw [h.odd, neg_div] at e
    exact neg_inj.mp e

private lemma down (y : ℝ) (hy : y ∈ Icc a (2-a)) : F y = (1-y)/(1-a) := by
  rcases le_total y 1 with p|p
  · exact h.right y ⟨hy.1,p⟩
  · have e := h.right (2-y) ⟨by linarith [hy.2],by linarith⟩
    rw [show 2-y = -y+2 by ring,h.per,h.odd] at e
    rw [← neg_inj, e,← neg_div]
    ring

private lemma du (y : ℝ) (hy : y ∈ Icc (-a) a) :
    HasDerivWithinAt F (1/a) (Icc (-a) a) y :=
  ((hasDerivAt_id' y).div_const a).hasDerivWithinAt.congr (up h) (up h y hy)

private lemma dd (y : ℝ) (hy : y ∈ Icc a (2-a)) :
    HasDerivWithinAt F (-1/(1-a)) (Icc a (2-a)) y :=
  (((hasDerivAt_id' y).const_sub 1).div_const (1-a)).hasDerivWithinAt.congr
    (down h) (down h y hy)

omit h in
private lemma slide {z c d : ℝ} (p : Function.Periodic F c) (q : HasDerivAt F d (z+c)) : HasDerivAt F d z := by
  have v := q.comp z ((hasDerivAt_id' z).add_const c)
  rw [show F ∘ (fun w => w+c) = F from funext p,mul_one] at v
  exact v

private lemma slopes (y : ℝ) (dy : DifferentiableAt ℝ F y) :
    deriv F y = 1/a ∨ deriv F y = -1/(1-a) := by
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico (by norm_num : (0:ℝ)<2) y (-a)
  let z := y - n • (2:ℝ)
  have e : z + n • (2:ℝ) = y := sub_add_cancel _ _
  have d : HasDerivAt F (deriv F y) z := by
    have q := (show HasDerivAt F (deriv F y) (z+n • (2:ℝ)) by rw [e]; exact dy.hasDerivAt)
    exact slide (z := z) (h.per.zsmul n) q
  change z ∈ Ico (-a) (-a+2) at hn
  rcases le_total z a with p|p
  · left
    have m : z ∈ Icc (-a) a := ⟨hn.1,p⟩
    have w := uniqueDiffOn_Icc (by linarith [h.pos] : -a < a) z m
    exact (d.hasDerivWithinAt.derivWithin w).symm.trans ((du h z m).derivWithin w)
  · right
    have m : z ∈ Icc a (2-a) := ⟨p,by linarith [hn.2]⟩
    have w := uniqueDiffOn_Icc (by linarith [h.lt] : a < 2-a) z m
    exact (d.hasDerivWithinAt.derivWithin w).symm.trans ((dd h z m).derivWithin w)

omit h in
private lemma velocity {p q : ℝ} (l : HasDerivAt F p (x+t)) (r : HasDerivAt F q (x-t)) :
    HasDerivAt (u F x) ((p-q)/2) t := by
  convert! ((l.comp t ((hasDerivAt_id' t).const_add x)).add
    (r.comp t ((hasDerivAt_id' t).const_sub x))).div_const 2 using 1
  ring

private lemma active (hx : x ∈ Icc (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
    (p : x+t ≠ a) (q : x+t ≠ 2-a) (r : x-t ≠ a) (s : x-t ≠ -a) :
    deriv (u F x) t ≠ 0 ↔ t ∈ Ioo |x-a| (min (a+x) (2-a-x)) := by
  have ap := h.pos
  have al := h.lt
  obtain ⟨x0,x1⟩ := hx
  obtain ⟨t0,t1⟩ := ht
  have U {y : ℝ} (l : -a < y) (b : y < a) :=
    (du h y ⟨l.le,b.le⟩).hasDerivAt (Icc_mem_nhds l b)
  have D {y : ℝ} (l : a < y) (b : y < 2-a) :=
    (dd h y ⟨l.le,b.le⟩).hasDerivAt (Icc_mem_nhds l b)
  have R {y : ℝ} (l : -a < y-2) (b : y-2 < a) : HasDerivAt F (1/a) y := by
    have v := (U l b).comp y ((hasDerivAt_id' y).sub_const 2)
    simpa only [Function.comp_def,h.per.sub_eq,mul_one] using v
  have L {y : ℝ} (l : a < y+2) (b : y+2 < 2-a) : HasDerivAt F (-1/(1-a)) y := by
    exact slide h.per (D l b)
  rw [mem_Ioo,abs_lt,lt_min_iff]
  rcases lt_or_gt_of_ne p with e|e
  · rw [(velocity (U (by linarith) e) (U (by linarith) (by linarith))).deriv]
    simp only [sub_self,zero_div,ne_eq,not_true,false_iff]
    intro z
    linarith [z.1.1]
  rcases lt_or_gt_of_ne q with f|f
  · rcases lt_or_gt_of_ne r with g|g
    · rcases lt_or_gt_of_ne s with j|j
      · rw [(velocity (D e f) (L (by linarith) (by linarith))).deriv]
        simp only [sub_self,zero_div,ne_eq,not_true,false_iff]
        intro z
        linarith [z.2.1]
      · rw [(velocity (D e f) (U j g)).deriv]
        have m : 0 < 1-a := by linarith
        exact iff_of_true (by have := div_pos one_pos ap; have := div_pos one_pos m; rw [neg_div]; linarith)
          ⟨⟨by linarith,by linarith⟩,by constructor <;> linarith⟩
    · rw [(velocity (D e f) (D g (by linarith))).deriv]
      simp only [sub_self,zero_div,ne_eq,not_true,false_iff]
      intro z
      linarith [z.1.2]
  · rw [(velocity (R (by linarith) (by linarith)) (U (by linarith) (by linarith))).deriv]
    simp only [sub_self,zero_div,ne_eq,not_true,false_iff]
    intro z
    linarith [z.2.2]

private lemma width (hx : x ∈ Icc (0:ℝ) 1) :
    min (a+x) (2-a-x) - |x-a| = 2*a*(1-a)*(F x+F (1-x)) := by
  have ha := h.pos
  have hb : 0 < 1-a := by linarith [h.lt]
  obtain ⟨x0,x1⟩ := hx
  rcases le_total x a with p|p
  · rw [abs_of_nonpos (by linarith : x-a ≤ 0), h.left x ⟨x0,p⟩]
    rcases le_total (1-x) a with q|q
    · rw [min_eq_right (by linarith),h.left _ ⟨by linarith,q⟩]
      field_simp
      ring
    · rw [min_eq_left (by linarith),h.right _ ⟨q,by linarith⟩]
      field_simp
      ring
  · rw [abs_of_nonneg (by linarith : 0 ≤ x-a), h.right x ⟨p,x1⟩]
    rcases le_total (1-x) a with q|q
    · rw [min_eq_right (by linarith),h.left _ ⟨by linarith,q⟩]
      field_simp
      ring
    · rw [min_eq_left (by linarith),h.right _ ⟨q,by linarith⟩]
      field_simp
      ring

private lemma duration (hx : x ∈ Icc (0:ℝ) 1) :
    volume.real {t ∈ Icc (0:ℝ) 2 | deriv (u F x) t ≠ 0} = 4*a*(1-a)*(F x+F (1-x)) := by
  let l := |x-a|
  let b := min (a+x) (2-a-x)
  have l0 : 0 ≤ l := abs_nonneg _
  have b1 : b ≤ 1 := min_le_iff.mpr (by by_cases e : a+x ≤ 1; exact Or.inl e; exact Or.inr (by linarith))
  have lb : l ≤ b := by
    have a0 := h.pos
    have a1 := h.lt
    have x0 := hx.1
    have x1 := hx.2
    exact le_min (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have mirror (t : ℝ) : deriv (u F x) t = -deriv (u F x) (2-t) := by
    have e : (fun t => u F x (2-t)) = u F x := by
      funext z
      unfold u
      rw [show x+(2-z) = x-z+2 by ring,show x-(2-z) = x+z-2 by ring,h.per,h.per.sub_eq,add_comm]
    simpa only [e] using deriv_comp_const_sub (u F x) 2 t
  have eq : {t ∈ Icc (0:ℝ) 2 | deriv (u F x) t ≠ 0} =ᵐ[volume] Ioo l b ∪ Ioo (2-b) (2-l) := by
    filter_upwards [volume.ae_ne (0:ℝ),volume.ae_ne (1:ℝ),volume.ae_ne (2:ℝ),
      volume.ae_ne (a-x),volume.ae_ne (2-a-x),volume.ae_ne (x-a),volume.ae_ne (x+a),
      volume.ae_ne (2-(a-x)),volume.ae_ne (2-(2-a-x)),volume.ae_ne (2-(x-a)),volume.ae_ne (2-(x+a))]
      with t e0 e1 e2 p q r s p' q' r' s'
    simp only [mem_Icc,mem_union,mem_Ioo]
    by_cases i : 0 < t ∧ t < 2
    · simp only [i.1.le,i.2.le,true_and]
      rcases lt_or_gt_of_ne e1 with j|j
      · rw [active h hx ⟨i.1,j⟩ (by contrapose! p; linarith) (by contrapose! q; linarith)
          (by contrapose! r; linarith) (by contrapose! s; linarith)]
        exact (or_iff_left (by intro k; linarith [k.1])).symm
      · rw [mirror,neg_ne_zero,active h hx ⟨by linarith [i.2],by linarith⟩
          (by contrapose! p'; linarith) (by contrapose! q'; linarith)
          (by contrapose! r'; linarith) (by contrapose! s'; linarith)]
        rw [or_iff_right (by intro k; linarith [k.2])]
        change l < 2-t ∧ 2-t < b ↔ _
        constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
    · exact iff_of_false (fun k => i ⟨lt_of_le_of_ne k.1.1 e0.symm,lt_of_le_of_ne k.1.2 e2⟩)
        (by rintro (⟨u,v⟩|⟨u,v⟩) <;> apply i <;> constructor <;> linarith)
  have dis : Disjoint (Ioo l b) (Ioo (2-b) (2-l)) :=
    disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2,h2.1]
  rw [measureReal_congr eq, measureReal_union dis measurableSet_Ioo, Real.volume_real_Ioo,
    Real.volume_real_Ioo,max_eq_left (by linarith : 0 ≤ b-l),max_eq_left (by linarith : 0 ≤ 2-l-(2-b))]
  have w : b-l = _ := width h hx
  linarith

theorem certificate :
    (∀ x t, DifferentiableAt ℝ F (x+t) → DifferentiableAt ℝ F (x-t) →
      let v := deriv (u F x) t
      v = 0 ∨ v = 1/(2*a*(1-a)) ∨ v = -1/(2*a*(1-a))) ∧
    ∀ x ∈ Icc (0:ℝ) 1, volume.real {t ∈ Icc (0:ℝ) 2 | deriv (u F x) t ≠ 0} =
      4*a*(1-a)*(F x+F (1-x)) := by
  refine ⟨?_,fun _ hx => duration h hx⟩
  intro x t p q
  dsimp only
  rw [(velocity p.hasDerivAt q.hasDerivAt).deriv]
  have ha := h.pos
  have hb : 0 < 1-a := by linarith [h.lt]
  rcases slopes h _ p with e|e <;> rcases slopes h _ q with f|f <;> rw [e,f]
  · left; ring
  · right; left; field_simp; ring
  · right; right; field_simp; ring
  · left; ring

end Arche.Lessons.Astra.ClaimsDevAnaSpreadStringFingerInTheMiddle1.Speed
