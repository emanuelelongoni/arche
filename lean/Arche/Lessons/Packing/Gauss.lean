import Mathlib
import Arche.Lessons.Packing.Density
import Arche.Lessons.Packing.MinkowskiHlawka

noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped Real RealInnerProductSpace
namespace Arche.Lessons.Packing.Gauss
open Density

def gram (a b c f g h : ℝ) := a*b*c + 2*f*g*h - a*f^2 - b*g^2 - c*h^2

private lemma endpoints (F : ℝ → ℝ) (x l r m A : ℝ) (hl : l ≤ x) (hr : x ≤ r)
    (ha : 0 ≤ A) (h₁ : m ≤ F l) (h₂ : m ≤ F r)
    (eq : (r-l)*F x = (r-x)*F l+(x-l)*F r+A*(x-l)*(r-x)*(r-l)) : m ≤ F x := by
  rcases (hl.trans hr).eq_or_lt with he|he
  · exact (show x = l by linarith) ▸ h₁
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  rw [eq]
  nlinarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hl),
    show 0 ≤ A*(x-l)*(r-x)*(r-l) by
      exact mul_nonneg (mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hl))
        (sub_nonneg.mpr hr)) (sub_nonneg.mpr he.le)]

variable {a b c f g h : ℝ}

private lemma corners (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hf : f = 0 ∨ f = b/2) (hg : g = 0 ∨ g = a/2) (hh : h = 0 ∨ h = a/2) :
    a*b*c/2 ≤ gram a b c f g h := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have h₁ := mul_le_mul_of_nonneg_left hbc (mul_nonneg ha hb)
  have h₂ := mul_le_mul_of_nonneg_right hab (mul_nonneg ha hc)
  have h₃ := mul_le_mul_of_nonneg_right (hab.trans hbc) (mul_nonneg ha hb)
  have h₄ := mul_nonneg (mul_nonneg ha hb) hc
  unfold gram
  rcases hf with rfl|rfl <;> rcases hg with rfl|rfl <;> rcases hh with rfl|rfl <;> nlinarith

/-- geo.packing.gauss.proof, step 2. Minimise along each axis of the box. -/
theorem positiveBox (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hf : f ∈ Icc 0 (b/2)) (hg : g ∈ Icc 0 (a/2)) (hh : h ∈ Icc 0 (a/2)) :
    a*b*c/2 ≤ gram a b c f g h := by
  have third (u v : ℝ) (hu : u = 0 ∨ u = b/2) (hv : v = 0 ∨ v = a/2) :
      a*b*c/2 ≤ gram a b c u v h := by
    refine endpoints (gram a b c u v) h 0 (a/2) _ c hh.1 hh.2 (ha.trans (hab.trans hbc))
      (corners ha hab hbc hu hv (.inl rfl)) (corners ha hab hbc hu hv (.inr rfl)) ?_
    unfold gram
    ring
  have second (u : ℝ) (hu : u = 0 ∨ u = b/2) : a*b*c/2 ≤ gram a b c u g h := by
    refine endpoints (fun t => gram a b c u t h) g 0 (a/2) _ b hg.1 hg.2 (ha.trans hab)
      (third u _ hu (.inl rfl)) (third u _ hu (.inr rfl)) ?_
    unfold gram
    ring
  refine endpoints (fun t => gram a b c t g h) f 0 (b/2) _ a hf.1 hf.2 ha
    (second _ (.inl rfl)) (second _ (.inr rfl)) ?_
  unfold gram
  ring

def negGram (a b c f g h : ℝ) := gram a b c (-f) (-g) (-h)

set_option maxHeartbeats 800000 in
private lemma face (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hf : f ∈ Icc 0 (b/2)) (hg : g ∈ Icc 0 (a/2)) (hh : h ∈ Icc 0 (a/2))
    (hs : f+g+h = (a+b)/2) : a*b*c/2 ≤ negGram a b c f g h := by
  have v₁ : a*b*c/2 ≤ negGram a b c (b/2) 0 (a/2) := by
    simpa [negGram,gram] using corners ha hab hbc (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
  have v₂ : a*b*c/2 ≤ negGram a b c (b/2) (a/2) 0 := by
    simpa [negGram,gram] using corners ha hab hbc (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
  have v₃ : a*b*c/2 ≤ negGram a b c ((b-a)/2) (a/2) (a/2) := by
    convert v₁ using 1
    unfold negGram gram
    ring
  have edge₁ : a*b*c/2 ≤ negGram a b c (b/2-h) (a/2) h := by
    refine endpoints (fun t => negGram a b c (b/2-t) (a/2) t) h 0 (a/2) _ (a+c-2*(a/2))
      hh.1 hh.2 (by linarith) (by simpa using v₂) (by rwa [← sub_div]) ?_
    unfold negGram gram
    ring
  have edge₂ : a*b*c/2 ≤ negGram a b c (b/2) (a/2-h) h := by
    refine endpoints (fun t => negGram a b c (b/2) (a/2-t) t) h 0 (a/2) _ (b+c-2*(b/2))
      hh.1 hh.2 (by linarith) (by simpa using v₂) (by simpa using v₁) ?_
    unfold negGram gram
    ring
  rw [show g = (a+b)/2-h-f by linarith]
  refine endpoints (fun t => negGram a b c t ((a+b)/2-h-t) h) f (b/2-h) (b/2) _
    (a+b-2*h) (by linarith [hg.2]) hf.2 (by linarith [hh.2]) ?_ ?_ ?_
  · convert edge₁ using 2; ring
  · convert edge₂ using 2; ring
  · unfold negGram gram
    ring

/-- geo.packing.gauss.proof, step 3. Increase to the sloping face and move along its edges. -/
theorem negativeBox (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hf : f ∈ Icc 0 (b/2)) (hg : g ∈ Icc 0 (a/2)) (hh : h ∈ Icc 0 (a/2))
    (hs : f+g+h ≤ (a+b)/2) : a*b*c/2 ≤ negGram a b c f g h := by
  let F := min (b/2) ((a+b)/2-g-h)
  let G := min (a/2) ((a+b)/2-F-h)
  let H := (a+b)/2-F-G
  have hf' : f ≤ F := le_min hf.2 (by linarith)
  have f₁ : F ≤ b/2 := min_le_left _ _
  have f₂ : F ≤ (a+b)/2-g-h := min_le_right _ _
  have hg' : g ≤ G := le_min hg.2 (by linarith)
  have g₁ : G ≤ a/2 := min_le_left _ _
  have g₂ : G ≤ (a+b)/2-F-h := min_le_right _ _
  have hh' : h ≤ H := by unfold H; linarith
  have h₁ : H ≤ a/2 := by
    unfold H G F
    simp only [min_def]; split_ifs <;> linarith [hh.2,hg.2]
  have hF := hf.1.trans hf'
  have hG := hg.1.trans hg'
  have hH := hh.1.trans hh'
  refine (face ha hab hbc ⟨hF,f₁⟩ ⟨hG,g₁⟩ ⟨hH,h₁⟩ (by unfold H; ring)).trans ?_
  have hprod := mul_le_mul (mul_le_mul hf' hg' hg.1 hF) hh' hh.1 (mul_nonneg hF hG)
  unfold negGram gram
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf.1 hf' 2) ha,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.1 hg' 2) (ha.trans hab),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.1 hh' 2) (ha.trans (hab.trans hbc))]

abbrev E := Space 3
variable {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

omit [IsZLattice ℝ L] in
lemma shortest (S : Set L) (hs : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, ‖x.val‖ ≤ ‖y.val‖ := by
  obtain ⟨x,hx⟩ := hs
  have hc : IsClosed (L : Set E) :=
    (show IsClosed (L.toAddSubgroup : Set E) from AddSubgroup.isClosed_of_discreteTopology)
  have hf : (cut (L : Set E) ‖x.val‖).Finite :=
    ((isCompact_closedBall _ _).inter_left hc).finite
      ((isDiscrete_iff_discreteTopology.mpr (inferInstance : DiscreteTopology L)).mono inter_subset_left)
  let T := {y ∈ S | ‖y.val‖ ≤ ‖x.val‖}
  have ht : T.Finite := (hf.preimage (f := Subtype.val) Subtype.val_injective.injOn).subset
    (fun y hy => ⟨y.property,by simpa using hy.2⟩)
  obtain ⟨z,hz,h⟩ := Set.exists_min_image T (fun y => ‖y.val‖) ht ⟨x,hx,le_rfl⟩
  refine ⟨z,hz.1,fun y hy => ?_⟩
  rcases le_total ‖y.val‖ ‖x.val‖ with h'|h'
  · exact h y ⟨hy,h'⟩
  · exact hz.2.trans h'

variable (B : Module.Basis (Fin 3) ℤ L)
def D (u v : L) : L →ₗ[ℤ] ℤ where
  toFun w := B.det ![u,v,w]
  map_add' x y := by
    simp [Module.Basis.det_apply,Module.Basis.toMatrix_apply, Matrix.det_fin_three]
    ring
  map_smul' t x := by
    simp [Module.Basis.det_apply,Module.Basis.toMatrix_apply, Matrix.det_fin_three]
    ring

omit [DiscreteTopology L] [IsZLattice ℝ L] in
lemma Dself (u v : L) : D B u v u = 0 ∧ D B u v v = 0 ∧ D B u u v = 0 := by
  simp [D,Module.Basis.det_apply,Module.Basis.toMatrix_apply,Matrix.det_fin_three]

lemma castD (u v w : L) :
    (B.ofZLatticeBasis ℝ).det ![u.val,v.val,w.val] = (D B u v w : ℝ) := by
  simp [D,Module.Basis.det_apply,Module.Basis.toMatrix_apply,Matrix.det_fin_three,
    Module.Basis.ofZLatticeBasis_repr_apply]

omit [DiscreteTopology L] [IsZLattice ℝ L] in
lemma alter (u v w : L) (s : ℤ) :
    D B u (v + s • u) w = D B u v w ∧ D B u w v = -D B u v w := by
  simp [D,Module.Basis.det_apply,Module.Basis.toMatrix_apply,Matrix.det_fin_three]
  constructor <;> ring

def independent (u v : L) := ∃ w, D B u v w ≠ 0

def completes (u v w : L) := D B u v w ≠ 0 ∧ ∀ x, ∃ t : ℤ, D B u v x = t • D B u v w

omit [DiscreteTopology L] [IsZLattice ℝ L] in
lemma completion {u v : L} (hi : independent B u v) : ∃ w, completes B u v w := by
  let S := (D B u v).range
  obtain ⟨w,hw⟩ := LinearMap.mem_range.mp (Submodule.IsPrincipal.generator_mem S)
  have h (x) : ∃ t : ℤ, D B u v x = t • D B u v w := by
    rw [hw]
    exact (Submodule.IsPrincipal.mem_iff_eq_smul_generator S).mp ⟨x,rfl⟩
  refine ⟨w,?_,h⟩
  intro hz
  obtain ⟨y,hy⟩ := hi
  obtain ⟨t,ht⟩ := h y
  exact hy (by rw [ht,hz,smul_zero])

structure Reduced (u v w : L) : Prop where
  base : completes B u v w
  first : ∀ x : L, x ≠ 0 → ‖u.val‖ ≤ ‖x.val‖
  second : ∀ x : L, independent B u x → ‖v.val‖ ≤ ‖x.val‖
  third : ∀ x : L, completes B u v x → ‖w.val‖ ≤ ‖x.val‖

omit [IsZLattice ℝ L] in
lemma reduce : ∃ u v w, Reduced B u v w := by
  obtain ⟨u,hu,hu'⟩ := shortest {x : L | x ≠ 0} ⟨B 0,B.ne_zero _⟩
  have hi : ∃ v, independent B u v := by
    by_contra! h
    have hz (x y) : D B u x y = 0 := by
      by_contra hn
      exact h x ⟨y,hn⟩
    have h₀ := hz (B 1) (B 2)
    have h₁ := hz (B 0) (B 2)
    have h₂ := hz (B 0) (B 1)
    simp [D,Module.Basis.det_apply,Module.Basis.toMatrix_apply,Matrix.det_fin_three] at h₀ h₁ h₂
    apply hu
    apply B.repr.injective
    ext i
    fin_cases i <;> simp_all
  obtain ⟨v,hv,hv'⟩ := shortest {x | independent B u x} hi
  obtain ⟨w,hw,hw'⟩ := shortest {x | completes B u v x} (completion B hv)
  exact ⟨u,v,w,hw,hu',hv',hw'⟩

variable {B} {u v w : L}

omit [DiscreteTopology L] [IsZLattice ℝ L] in
lemma bounds (h : Reduced B u v w) :
    0 < ‖u.val‖ ∧ ‖u.val‖ ≤ ‖v.val‖ ∧ ‖v.val‖ ≤ ‖w.val‖ ∧
    2 * |⟪u.val,v.val⟫| ≤ ‖u.val‖^2 := by
  have hn := h.base.1
  have hu : u ≠ 0 := by
    intro he
    apply hn
    simp [he,D,Module.Basis.det_apply,Module.Basis.toMatrix_apply,Matrix.det_fin_three]
  have hv : v ≠ 0 := by
    intro he
    apply hn
    simp [he,D,Module.Basis.det_apply,Module.Basis.toMatrix_apply,Matrix.det_fin_three]
  have hm (t : ℤ) := h.second (v+t • u) ⟨w,by rw [(alter B u v w t).1]; exact hn⟩
  have plus := pow_le_pow_left₀ (norm_nonneg _) (hm 1) 2
  have minus := pow_le_pow_left₀ (norm_nonneg _) (hm (-1)) 2
  simp [norm_add_sq_real,real_inner_comm u.val v.val] at plus minus
  refine ⟨norm_pos_iff.mpr (fun he => hu (Subtype.ext he)),h.first v hv,
    h.second w ⟨v,by rw [(alter B u v w 0).2]; exact neg_ne_zero.mpr hn⟩,?_⟩
  cases le_total 0 ⟪u.val,v.val⟫ with
  | inl hp => rw [abs_of_nonneg hp]; linarith
  | inr hp => rw [abs_of_nonpos hp]; linarith

lemma plane (h : Reduced B u v w) (x : L) (hx : D B u v x = 0) :
    ∃ r s : ℝ, x.val = r • u.val + s • v.val := by
  let C := B.ofZLatticeBasis ℝ
  have hn : C.det ![u.val,v.val,w.val] ≠ 0 := by
    rw [castD]; exact_mod_cast h.base.1
  have hi := (C.is_basis_iff_det).mpr (isUnit_iff_ne_zero.mpr hn)
  let T := Module.Basis.mk hi.1 hi.2.ge
  have ht := T.sum_repr x.val
  simp only [Fin.sum_univ_succ,T,Module.Basis.coe_mk,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero] at ht
  have hz : C.det ![u.val,v.val,x.val] = 0 := by rw [castD,hx]; simp
  have eq (r s t : ℝ) :
      C.det ![u.val,v.val,r • u.val + s • v.val + t • w.val] =
        t * C.det ![u.val,v.val,w.val] := by
    simp [Module.Basis.det_apply,Module.Basis.toMatrix_apply,Matrix.det_fin_three]
    ring
  let c := T.repr x.val
  have ex : c 0 • u.val + c 1 • v.val + c 2 • w.val = x.val := by
    rw [add_assoc]
    exact ht
  have hz' := eq (c 0) (c 1) (c 2)
  rw [ex,hz] at hz'
  have := (mul_eq_zero.mp hz'.symm).resolve_right hn
  rw [this,zero_smul,add_zero] at ex
  exact ⟨_,_,ex.symm⟩

lemma tiny (h : Reduced B u v w) (y : L) (r s : ℝ)
    (hr : |r| ≤ 1/2) (hs : |s| ≤ 1/2)
    (hy : y.val = r • u.val + s • v.val) : y = 0 := by
  obtain ⟨hu,hab,_,hh⟩ := bounds h
  have eq : ‖y.val‖^2 = r^2*‖u.val‖^2 + 2*r*s*⟪u.val,v.val⟫ + s^2*‖v.val‖^2 := by
    rw [hy,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
      norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
    ring
  have hv := hu.trans_le hab
  have hsmall : ‖y.val‖ < ‖v.val‖ := by
    have H := mul_le_mul (mul_le_mul hr hs (abs_nonneg _) (by norm_num))
      (show |⟪u.val,v.val⟫| ≤ ‖u.val‖^2/2 by linarith) (abs_nonneg _) (by norm_num)
    rw [← abs_mul,← abs_mul] at H
    have a1 := pow_le_pow_left₀ (abs_nonneg _) hr 2
    have a2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs] at a1 a2
    nlinarith [mul_le_mul_of_nonneg_right a1 (sq_nonneg ‖u.val‖),
      mul_le_mul_of_nonneg_right a2 (sq_nonneg ‖v.val‖),le_abs_self (r*s*⟪u.val,v.val⟫),
      norm_nonneg y.val]
  have hz : D B u y w = 0 := by
    by_contra hn
    exact hsmall.not_ge (h.second y ⟨w,hn⟩)
  have he : (D B u y w : ℝ) = s * D B u v w := by
    rw [← castD,← castD,hy]
    simp [Module.Basis.det_apply,Module.Basis.toMatrix_apply,Matrix.det_fin_three]
    ring
  rw [hz,Int.cast_zero] at he
  have hs0 := (mul_eq_zero.mp he.symm).resolve_right (Int.cast_ne_zero.mpr h.base.1)
  by_contra hn
  have H := h.first y hn
  rw [hy,hs0,zero_smul,add_zero,norm_smul,Real.norm_eq_abs] at H
  nlinarith

lemma integralBasis (h : Reduced B u v w) : Submodule.span ℤ (range ![u,v,w]) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨t,ht⟩ := h.base.2 x
  obtain ⟨r,s,he⟩ := plane h (x-t • w) (by rw [map_sub,map_smul,ht,sub_self])
  let y := x-t • w - round r • u - round s • v
  have hz : y = 0 := by
    refine tiny h y _ _ (abs_sub_round r) (abs_sub_round s) ?_
    unfold y
    rw [Submodule.coe_sub,Submodule.coe_sub,he]
    simp [← Int.cast_smul_eq_zsmul ℝ,sub_smul]
    module
  apply (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
  refine ⟨![round r,round s,t],?_⟩
  simp [Fin.sum_univ_succ]
  unfold y at hz
  rw [← sub_eq_zero]
  convert congrArg Neg.neg hz using 1 <;> abel

lemma volumeGram (h : Reduced B u v w) :
    ZLattice.covolume L ^ 2 = gram (‖u.val‖^2) (‖v.val‖^2) (‖w.val‖^2)
      ⟪v.val,w.val⟫ ⟪u.val,w.val⟫ ⟪u.val,v.val⟫ := by
  have hi : LinearIndependent ℤ ![u,v,w] := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · exact (integralBasis h).ge
    · rw [ZLattice.rank ℝ L]; simp [E,Space]
  let T := Module.Basis.mk hi (integralBasis h).ge
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let z : Fin 3 → E := ![u.val,v.val,w.val]
  rw [ZLattice.covolume_eq_det_mul_measureReal L volume T e.toBasis,
    show Subtype.val ∘ ⇑T = z by funext i; fin_cases i <;> simp [T,z,Module.Basis.coe_mk],
    measureReal_def, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume)]
  have he : volume (parallelepiped ℝ e.toBasis) = 1 := e.volume_parallelepiped
  rw [he,ENNReal.toReal_one,mul_one,sq_abs]
  trans (Matrix.gram ℝ z).det
  · rw [Matrix.gram_eq_conjTranspose_mul e,Matrix.det_mul,Matrix.det_conjTranspose,
      star_trivial,sq,Module.Basis.det_apply]
    rfl
  · simp [Matrix.det_fin_three,Matrix.gram_apply,z,
      real_inner_comm u.val v.val,real_inner_comm u.val w.val,real_inner_comm v.val w.val,gram]
    ring

private lemma signs (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hf : 2*|f| ≤ b) (hg : 2*|g| ≤ a) (hh : 2*|h| ≤ a)
    (hpp : 0 ≤ a+b+2*(f+g+h)) (hpm : 0 ≤ a+b+2*(-f+g-h))
    (hmp : 0 ≤ a+b+2*(f-g-h)) (hmm : 0 ≤ a+b+2*(-f-g+h)) :
    a*b*c/2 ≤ gram a b c f g h := by
  have pos := positiveBox ha hab hbc (f := |f|) (g := |g|) (h := |h|)
    ⟨abs_nonneg _,by linarith⟩ ⟨abs_nonneg _,by linarith⟩ ⟨abs_nonneg _,by linarith⟩
  have neg := negativeBox ha hab hbc (f := |f|) (g := |g|) (h := |h|)
    ⟨abs_nonneg _,by linarith⟩ ⟨abs_nonneg _,by linarith⟩ ⟨abs_nonneg _,by linarith⟩
  unfold negGram at neg
  simp only [abs_eq_max_neg] at pos neg
  simp only [max_def] at pos neg
  split_ifs at pos neg
  all_goals first
    | (convert pos using 1; unfold gram; ring1)
    | (convert neg (by linarith) using 1; unfold gram; ring1)
    | exact pos

omit [DiscreteTopology L] [IsZLattice ℝ L] in
lemma replacements (h : Reduced B u v w) (i j : ℤ) :
    0 ≤ (i:ℝ)^2*‖u.val‖^2 + (j:ℝ)^2*‖v.val‖^2 +
      2*((j:ℝ)*⟪v.val,w.val⟫ + (i:ℝ)*⟪u.val,w.val⟫ + (i:ℝ)*j*⟪u.val,v.val⟫) := by
  have he : completes B u v (i • u + j • v + w) := by
    unfold completes
    rw [map_add,map_add,map_zsmul,map_zsmul,(Dself B u v).1,(Dself B u v).2.1,
      smul_zero,smul_zero,zero_add,zero_add]
    exact h.base
  have ht := pow_le_pow_left₀ (norm_nonneg _) (h.third _ he) 2
  simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,← Int.cast_smul_eq_zsmul ℝ,
    norm_add_sq_real,inner_add_left,real_inner_smul_left,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at ht
  linarith

lemma determinant (h : Reduced B u v w) : ‖u.val‖^6 ≤ 2 * ZLattice.covolume L ^ 2 := by
  obtain ⟨hu,hab,hbc,hh⟩ := bounds h
  have ab := pow_le_pow_left₀ hu.le hab 2
  have bc := pow_le_pow_left₀ (hu.le.trans hab) hbc 2
  have m := replacements h
  have aux : ‖u.val‖^2*‖v.val‖^2*‖w.val‖^2/2 ≤ ZLattice.covolume L ^ 2 := by
    rw [volumeGram h]
    refine signs (sq_nonneg _) ab bc ?_ ?_ hh ?_ ?_ ?_ ?_
    · have h₁ := m 0 1
      have h₂ := m 0 (-1)
      norm_num at h₁ h₂
      rw [abs_eq_max_neg,max_def]; split <;> linarith
    · have h₁ := m 1 0
      have h₂ := m (-1) 0
      norm_num at h₁ h₂
      rw [abs_eq_max_neg,max_def]; split <;> linarith
    · simpa using m 1 1
    · simpa [sub_eq_add_neg] using m 1 (-1)
    · simpa [sub_eq_add_neg] using m (-1) 1
    · simpa [sub_eq_add_neg] using m (-1) (-1)
  have := mul_le_mul (mul_le_mul_of_nonneg_left ab (sq_nonneg ‖u.val‖)) (ab.trans bc)
    (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith

open MinkowskiHlawka

lemma ball3 : V 3 = π*4/3 := by
  rw [← one_mul (V 3), ← one_pow 3 (M := ℝ), ← vol (0:E) zero_le_one,
    measureReal_def, EuclideanSpace.volume_closedBall_fin_three]
  simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ π*4/3)]

lemma root18 : Real.sqrt 18 = 3*Real.sqrt 2 := by
  apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).mpr
  rw [mul_pow,Real.sq_sqrt (by norm_num)]
  norm_num

/-- geo.packing.gauss.proof. The lattice upper bound for unit balls. -/
theorem gauss (hp : Packing (L : Set E)) : upperDensity (L : Set E) ≤ π / Real.sqrt 18 := by
  let := ZLattice.module_free ℝ L
  let := ZLattice.module_finite ℝ L
  let B := (Module.finBasis ℤ L).reindex (finCongr (show Module.finrank ℤ L = 3 by
    rw [ZLattice.rank ℝ L]; simp [E,Space]))
  obtain ⟨u,v,w,h⟩ := reduce B
  have hn := (bounds h).1
  have hu : 2 ≤ ‖u.val‖ := by
    simpa using hp u.property L.zero_mem (norm_pos_iff.mp hn)
  have hc : 4*Real.sqrt 2 ≤ ZLattice.covolume L := by
    apply le_of_sq_le_sq _ (ZLattice.covolume_pos L volume).le
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    linarith [determinant h,pow_le_pow_left₀ (by norm_num) hu 6]
  rw [upperDensity,(asymptotic L).limsup_eq,ball3,root18]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hc).trans_eq (by ring)

def faceVectors : Fin 3 → E := ![!₂[1,1,0],!₂[1,0,1],!₂[0,1,1]]

lemma faceDet : (std 3).det faceVectors = -2 := by
  norm_num [Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply,
    std,faceVectors]

def faceBasis : Module.Basis (Fin 3) ℝ E :=
  let ht := ((std 3).is_basis_iff_det (v := faceVectors)).mpr
    (by rw [faceDet,isUnit_iff_ne_zero]; norm_num)
  Module.Basis.mk ht.1 ht.2.ge

abbrev FCC := Submodule.span ℤ (range faceBasis)

lemma fv : ⇑faceBasis = faceVectors := by simp [faceBasis,Module.Basis.coe_mk]

lemma fccVol : ZLattice.covolume FCC = 2 := by
  rw [ZLattice.covolume_eq_det_mul_measureReal FCC volume (faceBasis.restrictScalars ℤ) (std 3),
    show Subtype.val ∘ ⇑(faceBasis.restrictScalars ℤ) = faceVectors from
      funext fun i => (faceBasis.restrictScalars_apply ℤ i).trans (congrFun fv i),faceDet,
    measureReal_def,measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume)]
  norm_num [std, OrthonormalBasis.volume_parallelepiped]

lemma evenSum (x : E) : x ∈ FCC ↔ ∃ i j k : ℤ, Even (i+j+k) ∧ x = !₂[(i:ℝ),j,k] := by
  rw [FCC,Submodule.mem_span_range_iff_exists_fun,fv]
  constructor
  · rintro ⟨c,rfl⟩
    refine ⟨c 0+c 1,c 0+c 2,c 1+c 2,⟨c 0+c 1+c 2,by ring⟩,?_⟩
    ext i
    fin_cases i <;> simp [Fin.sum_univ_succ,faceVectors,← Int.cast_smul_eq_zsmul ℝ]
  · rintro ⟨i,j,k,⟨t,ht⟩,rfl⟩
    refine ⟨![t-k,t-j,t-i],?_⟩
    have H : (i:ℝ)+j+k = t+(t:ℝ) := by exact_mod_cast ht
    ext z
    fin_cases z <;> simp [Fin.sum_univ_succ,faceVectors,← Int.cast_smul_eq_zsmul ℝ] <;> linarith

lemma fccLower (x : E) (hx : x ∈ FCC) (hn : x ≠ 0) : Real.sqrt 2 ≤ ‖x‖ := by
  obtain ⟨i,j,k,⟨t,ht⟩,rfl⟩ := (evenSum x).mp hx
  have he : i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0 := by
    by_contra! h
    apply hn
    ext l
    fin_cases l <;> simp [h.1,h.2.1,h.2.2]
  have low : 2 ≤ i^2+j^2+k^2 := by
    have hp : 0 < i^2+j^2+k^2 := by
      rcases he with hi|hj|hk
      · nlinarith [sq_pos_of_ne_zero hi,sq_nonneg j,sq_nonneg k]
      · nlinarith [sq_pos_of_ne_zero hj,sq_nonneg i,sq_nonneg k]
      · nlinarith [sq_pos_of_ne_zero hk,sq_nonneg i,sq_nonneg j]
    have hh : i^2+j^2+k^2 = 2*(2*t^2-i*j-j*k-i*k) := by
      nlinarith [congrArg (· ^2) ht]
    omega
  rw [Real.sqrt_le_iff]
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  rw [← add_assoc]
  exact_mod_cast low

def scaled := scale FCC (Real.sqrt 2 / 2) (by positivity)

/-- geo.packing.gauss.proof. Scale the even-sum lattice to minimum distance two. -/
theorem equality : Packing (scaled : Set E) ∧ upperDensity (scaled : Set E) = π / Real.sqrt 18 := by
  constructor
  · intro x hx y hy hn
    have hr : 0 < Real.sqrt 2 / 2 := by positivity
    have hm : (Real.sqrt 2 / 2) • (x-y) ∈ FCC := by rw [smul_sub]; exact FCC.sub_mem hx hy
    have hb := fccLower _ hm (smul_ne_zero hr.ne' (sub_ne_zero.mpr hn))
    rw [norm_smul,Real.norm_of_nonneg hr.le,← dist_eq_norm] at hb
    nlinarith
  · unfold scaled
    rw [upperDensity,(asymptotic _).limsup_eq,scaleVol,fccVol,ball3,root18]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- geo.packing.gauss.proof. A shortest vector of the unscaled even-sum lattice. -/
theorem minimumFCC : ∃ x ∈ FCC, x ≠ 0 ∧ ‖x‖ = Real.sqrt 2 ∧
    ∀ y ∈ FCC, y ≠ 0 → ‖x‖ ≤ ‖y‖ := by
  let x : E := !₂[1,1,0]
  have hx : x ∈ FCC := (evenSum x).mpr ⟨1,1,0,⟨1,by norm_num⟩,by simp [x]⟩
  have he : ‖x‖ = Real.sqrt 2 := by
    symm
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _)]
    norm_num [x,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  refine ⟨x,hx,norm_pos_iff.mp (by rw [he]; positivity),he,?_⟩
  rw [he]
  exact fccLower

/-- geo.packing.gauss.proof. Gauss's bound and the normalized even-sum lattice. -/
theorem gaussSharp :
    (∀ (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M],
      Packing (M : Set E) → upperDensity (M : Set E) ≤ π / Real.sqrt 18) ∧
    (∀ x : E, x ∈ FCC ↔ ∃ i j k : ℤ, Even (i+j+k) ∧ x = !₂[(i:ℝ),j,k]) ∧
    Packing (scaled : Set E) ∧ upperDensity (scaled : Set E) = π / Real.sqrt 18 :=
  ⟨fun _ _ _ hp => gauss hp,evenSum,equality⟩

end Arche.Lessons.Packing.Gauss
