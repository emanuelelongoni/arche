import Mathlib
open Set Filter Topology Metric
namespace Arche.Lessons.Contractions.Lagrange
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma directions (A B : E →L[ℝ] ℝ) (hb : B ≠ 0)
    (h : ¬ ∃ c : ℝ, A = c • B) :
    ∃ v w : E, A v = 1 ∧ B v = 0 ∧ A w = 0 ∧ B w = 1 := by
  obtain ⟨z,hz⟩ : ∃ z, B z ≠ 0 := by
    by_contra! H
    exact hb (by ext; apply H)
  let t := (B z)⁻¹ • z
  have ht : B t = 1 := by simp [t,hz]
  obtain ⟨u,hu⟩ : ∃ u, A u ≠ A t * B u := by
    by_contra! H
    exact h ⟨A t, by ext; apply H⟩
  let d := u - B u • t
  have hd : A d ≠ 0 := by simpa [d,sub_eq_zero,mul_comm] using hu
  let v := (A d)⁻¹ • d
  have hv : A v = 1 := by simp [v,hd]
  have hv' : B v = 0 := by simp [v,d,ht]
  exact ⟨v,t - A t • v,hv,hv',by simp [hv],by simp [hv',ht]⟩

/-- ana.contract.lagrange.proof -/
theorem multiplier {U : Set E} (ho : IsOpen U) {a : E} (ha : a ∈ U)
    {f g : E → ℝ} (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g U)
    (hz : g a = 0) (hb : fderiv ℝ g a ≠ 0)
    (he : IsMaxOn f {x ∈ U | g x = 0} a ∨ IsMinOn f {x ∈ U | g x = 0} a) :
    ∃ c : ℝ, fderiv ℝ f a = c • fderiv ℝ g a := by
  by_contra H
  obtain ⟨v,w,hv,hv',hw,hw'⟩ := directions _ _ hb H
  let P := fun p : ℝ × ℝ => a + p.1 • v + p.2 • w
  have hp : P 0 = a := by simp [P]
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w
  have dp : HasStrictFDerivAt P L 0 := by
    exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt.smul_const v).const_add a).add
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt.smul_const w)
  have D {q : E → ℝ} (hq : ContDiffOn ℝ 1 q U) :
      HasStrictFDerivAt q (fderiv ℝ q a) (P 0) := by
    rw [hp]
    have h := hq.contDiffAt (ho.mem_nhds ha)
    exact h.hasStrictFDerivAt (h.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  let F := fun p => (f (P p), g (P p))
  have dF : HasStrictFDerivAt F (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).toContinuousLinearMap 0 := by
    convert ((D hf).prodMk (D hg)).comp 0 dp using 1
    ext <;> simp [L,hv,hv',hw,hw']
  have hn : F '' (P ⁻¹' U) ∈ 𝓝 (f a, (0 : ℝ)) := by
    have e : (f a, (0 : ℝ)) = F 0 := by simp [F,hp,hz]
    rw [e, ← dF.map_nhds_eq_of_equiv]
    rw [Filter.mem_map]
    exact mem_of_superset (show P ⁻¹' U ∈ 𝓝 0 from
      dp.hasFDerivAt.continuousAt (ho.mem_nhds (by rw [hp]; exact ha))) (subset_preimage_image F _)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hn
  have hit (s : ℝ) (hs : |s| < r) : ∃ x ∈ U, g x = 0 ∧ f x = f a + s := by
    obtain ⟨p,hp',eq⟩ := sub (show (f a + s, (0 : ℝ)) ∈ ball (f a,0) r by
      simp [mem_ball,Prod.dist_eq,hs])
    exact ⟨P p,hp',congrArg Prod.snd eq,congrArg Prod.fst eq⟩
  obtain ⟨x,hx,gx,fx⟩ := hit (r/2) (by rw [abs_lt]; constructor <;> linarith)
  obtain ⟨y,hy,gy,fy⟩ := hit (-r/2) (by rw [abs_lt]; constructor <;> linarith)
  rcases he with h|h
  · have : f x ≤ f a := h (a := x) ⟨hx,gx⟩
    linarith
  · have : f a ≤ f y := h (a := y) ⟨hy,gy⟩
    linarith

private abbrev X := ContinuousLinearMap.fst ℝ ℝ ℝ
private abbrev Y := ContinuousLinearMap.snd ℝ ℝ ℝ

/-- ana.contract.eg-lagrange, circle and supporting line. -/
theorem circle :
    IsMaxOn (fun p : ℝ × ℝ => p.1 + 2*p.2) {p | p.1^2+p.2^2=5} (1,2) ∧
    ∀ x y : ℝ, x^2+y^2=5 → x+2*y=5 → x=1 ∧ y=2 := by
  let f := fun p : ℝ × ℝ => p.1 + 2*p.2
  let g := fun p : ℝ × ℝ => p.1^2 + p.2^2 - 5
  let S := {p | g p = 0}
  have cg : ContDiff ℝ 1 g := by unfold g; fun_prop
  have cf : ContDiff ℝ 1 f := by unfold f; fun_prop
  have hs : IsCompact S := by
    apply (isCompact_Icc (a := ((-3,-3) : ℝ × ℝ)) (b := (3,3))).of_isClosed_subset
      (isClosed_eq cg.continuous continuous_const)
    rintro ⟨x,y⟩ (h : x^2+y^2-5=0)
    change (-3 ≤ x ∧ -3 ≤ y) ∧ x ≤ 3 ∧ y ≤ 3
    constructor <;> constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]
  obtain ⟨p,hp,mx⟩ := hs.exists_isMaxOn ⟨(1,2),by norm_num [S,g]⟩ cf.continuous.continuousOn
  have eq : p.1^2+p.2^2-5=0 := hp
  have dg : fderiv ℝ g p = (2*p.1) • X + (2*p.2) • Y := by
    have d := (((X.hasFDerivAt (x := p)).pow 2).add (Y.hasFDerivAt.pow 2)).sub_const (5:ℝ)
    simpa [g,X,Y,two_smul,two_mul] using d.fderiv
  have nz : fderiv ℝ g p ≠ 0 := by
    rw [dg]
    intro h
    have h1 := DFunLike.congr_fun h (1,0)
    have h2 := DFunLike.congr_fun h (0,1)
    simp [X,Y] at h1 h2
    simp [h1,h2] at eq
  obtain ⟨c,hc⟩ := multiplier isOpen_univ (mem_univ p) cf.contDiffOn cg.contDiffOn hp nz
    (.inl (fun _ h => mx h.2))
  have df : fderiv ℝ f p = X + (2:ℝ) • Y :=
    (X.hasFDerivAt.add (Y.hasFDerivAt.const_mul (2:ℝ))).fderiv
  rw [df,dg] at hc
  have h1 := DFunLike.congr_fun hc (1,0)
  have h2 := DFunLike.congr_fun hc (0,1)
  simp [X,Y] at h1 h2
  have hy : p.2 = 2*p.1 := by linear_combination p.2*h1 - p.1*h2
  rw [hy] at eq
  have cases : p.1 = 1 ∨ p.1 = -1 := by
    have : (p.1-1)*(p.1+1)=0 := by nlinarith
    rcases mul_eq_zero.mp this with h|h <;> [left;right] <;> linarith
  constructor
  · intro q hq
    have h := mx (a := q) (show g q = 0 from sub_eq_zero.mpr hq)
    change f q ≤ f (1,2)
    apply h.trans
    rcases cases with h|h <;> norm_num [f,hy,h]
  · intro x y he hl
    have : (x-1)^2+(y-2)^2=0 := by nlinarith
    constructor <;> nlinarith [sq_nonneg (x-1),sq_nonneg (y-2)]

/-- ana.contract.eg-lagrange, singular constraint. -/
theorem cusp :
    IsMinOn Prod.fst {p : ℝ × ℝ | p.2^2-p.1^3=0} (0,0) ∧
    ¬ ∃ c : ℝ, fderiv ℝ (@Prod.fst ℝ ℝ) (0,0) =
      c • fderiv ℝ (fun p : ℝ × ℝ => p.2^2-p.1^3) (0,0) := by
  constructor
  · rintro ⟨x,y⟩ (h : y^2-x^3=0)
    change 0 ≤ x
    by_contra! hn
    nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_neg hn) hn,sq_nonneg y]
  · rintro ⟨c,h⟩
    have d := ((Y.hasFDerivAt (x := (0,0))).pow 2).sub (X.hasFDerivAt.pow 3)
    change fderiv ℝ X (0,0) = c • fderiv ℝ ((fun p => Y p ^ 2) - fun p => X p ^ 3) (0,0) at h
    rw [X.hasFDerivAt.fderiv,d.fderiv] at h
    have := DFunLike.congr_fun h (1,0)
    norm_num [X,Y] at this

/-- ana.contract.eg-lagrange, both examples with the attained values. -/
theorem examples :
    (1:ℝ)^2 + (2:ℝ)^2 = 5 ∧ (1:ℝ)+2*2 = 5 ∧
    (-1:ℝ)^2 + (-2:ℝ)^2 = 5 ∧ (-1:ℝ)+2*(-2) = -5 ∧
    IsMaxOn (fun p : ℝ × ℝ => p.1 + 2*p.2) {p | p.1^2+p.2^2=5} (1,2) ∧
    (∀ x y : ℝ, x^2+y^2=5 → x+2*y=5 → x=1 ∧ y=2) ∧
    (0:ℝ)^2 - (0:ℝ)^3 = 0 ∧
    IsMinOn Prod.fst {p : ℝ × ℝ | p.2^2-p.1^3=0} (0,0) ∧
    ¬ ∃ c : ℝ, fderiv ℝ (@Prod.fst ℝ ℝ) (0,0) =
      c • fderiv ℝ (fun p : ℝ × ℝ => p.2^2-p.1^3) (0,0) :=
  ⟨by norm_num,by norm_num,by norm_num,by norm_num,circle.1,circle.2,by norm_num,cusp⟩
end Arche.Lessons.Contractions.Lagrange


