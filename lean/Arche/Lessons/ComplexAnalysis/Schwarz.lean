import Mathlib

open Set Filter Metric Function Complex Real
open scoped Topology ComplexConjugate
noncomputable section
namespace Arche.Lessons.ComplexAnalysis.Schwarz

def D := ball (0 : ℂ) 1
variable {f g : ℂ → ℂ} {a z : ℂ}
private lemma mem : z ∈ D ↔ ‖z‖ < 1 := by simp [D]
private lemma center : (0 : ℂ) ∈ D := mem.mpr (by simp)

private lemma quotientBound (dg : DifferentiableOn ℂ g D) (maps : MapsTo f D D)
    (fact : ∀ z, z * g z = f z) (hz : z ∈ D) : ‖g z‖ ≤ 1 := by
  have bound (r : ℝ) (hzr : ‖z‖ < r) (hr : r < 1) : ‖g z‖ * r ≤ 1 := by
    have pos := (norm_nonneg z).trans_lt hzr
    have sub : closedBall (0 : ℂ) r ⊆ D := closedBall_subset_ball hr
    have cg := dg.continuousOn.mono sub
    obtain ⟨x,hx,maxi⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
      ⟨0,mem_closedBall_self pos.le⟩ cg.norm
    have boundary : ∃ w ∈ sphere (0 : ℂ) r, ‖g z‖ ≤ ‖g w‖ := by
      have zx : ‖g z‖ ≤ ‖g x‖ := maxi (by simpa using hzr.le : z ∈ closedBall 0 r)
      rcases (mem_closedBall.mp hx).eq_or_lt with e|lt
      · exact ⟨x,mem_sphere.mpr e,zx⟩
      have constant := eqOn_closure_of_isPreconnected_of_isMaxOn_norm
        (convex_ball (0 : ℂ) r).isPreconnected isOpen_ball (dg.diffContOnCl_ball sub)
        (mem_ball.mpr lt) (fun _ hy => maxi (ball_subset_closedBall hy))
      obtain ⟨w,hw⟩ := NormedSpace.sphere_nonempty (x := (0 : ℂ)) |>.mpr pos.le
      rw [closure_ball _ pos.ne'] at constant
      exact ⟨w,hw,by rw [constant (sphere_subset_closedBall hw)]; exact zx⟩
    obtain ⟨w,hw,le⟩ := boundary
    apply (mul_le_mul_of_nonneg_right le pos.le).trans
    have e : ‖w‖ = r := by simpa using mem_sphere.mp hw
    rw [mul_comm,← e,← norm_mul,fact]
    exact (mem.mp (maps (sub (sphere_subset_closedBall hw)))).le
  have t : Tendsto (fun r : ℝ => ‖g z‖ * r) (𝓝[<] 1) (𝓝 (‖g z‖ * 1)) :=
    tendsto_const_nhds.mul nhdsWithin_le_nhds
  simpa using le_of_tendsto t (by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (mem.mp hz)),self_mem_nhdsWithin]
      with r hr h using bound r hr h : ∀ᶠ r in 𝓝[<] (1 : ℝ), ‖g z‖ * r ≤ 1)

/-- ana.complex.schwarz.proof. Both equalities force the quotient to attain its maximum. -/
theorem schwarz (df : DifferentiableOn ℂ f D) (maps : MapsTo f D D) (zero : f 0 = 0) :
    (∀ z ∈ D, ‖f z‖ ≤ ‖z‖) ∧ ‖deriv f 0‖ ≤ 1 ∧
    ((∃ z ∈ D, z ≠ 0 ∧ ‖f z‖ = ‖z‖) ∨ ‖deriv f 0‖ = 1 →
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ D, f z = c*z) := by
  let g := dslope f 0
  have dg : DifferentiableOn ℂ g D := fun z hz =>
    ((df.analyticAt (isOpen_ball.mem_nhds hz)).dslope 0).differentiableAt.differentiableWithinAt
  have fact (z) : z * g z = f z := by simpa [zero,smul_eq_mul,g] using sub_smul_dslope f 0 z
  have b := fun z (hz : z ∈ D) => quotientBound dg maps fact hz
  have atZero : g 0 = deriv f 0 := dslope_same _ _
  refine ⟨fun z hz => ?_,atZero ▸ b 0 center,fun e => ?_⟩
  · rw [← fact,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (b z hz)
  have attained : ∃ x ∈ D, ‖g x‖ = 1 := by
    rcases e with ⟨z,hz,nz,eq⟩|eq
    · rw [← fact,norm_mul] at eq
      exact ⟨z,hz,mul_left_cancel₀ (norm_ne_zero_iff.mpr nz) (by rwa [mul_one])⟩
    exact ⟨0,center,by rwa [atZero]⟩
  obtain ⟨x,hx,ex⟩ := attained
  have const := eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball _ _).isPreconnected
    isOpen_ball dg hx (fun y hy => (b y hy).trans_eq ex.symm)
  exact ⟨g x,ex,fun z hz => by rw [← fact,const hz,mul_comm]; rfl⟩

def phi (a z : ℂ) := (z-a)/(1-conj a*z)
def Sym (f : ℂ → ℂ) := DifferentiableOn ℂ f D ∧ MapsTo f D D ∧
  ∃ h : ℂ → ℂ, DifferentiableOn ℂ h D ∧ MapsTo h D D ∧ LeftInvOn h f D ∧ RightInvOn h f D

private lemma shift (ha : a ∈ D) (hz : z ∈ D) : ‖z-a‖ < ‖1-conj a*z‖ := by
  have eq : ‖1-conj a*z‖^2 - ‖z-a‖^2 = (1-‖a‖^2)*(1-‖z‖^2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_mul,
      Complex.normSq_conj, Complex.normSq_one, one_mul, Complex.conj_re,Complex.mul_re,
      Complex.conj_im]
    ring
  have aux {x : ℂ} (h : x ∈ D) : 0 < 1-‖x‖^2 := by nlinarith [mem.mp h,norm_nonneg x]
  nlinarith [mul_pos (aux ha) (aux hz),norm_nonneg z, norm_nonneg (z-a),norm_nonneg (1-conj a*z)]

private lemma denom (ha : a ∈ D) (hz : z ∈ D) : 1-conj a*z ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (shift ha hz))

private lemma moves (ha : a ∈ D) : MapsTo (phi a) D D := by
  intro z hz
  apply mem.mpr
  rw [phi,norm_div]
  exact (div_lt_one (norm_pos_iff.mpr (denom ha hz))).mpr (shift ha hz)

private lemma hol (ha : a ∈ D) : DifferentiableOn ℂ (phi a) D := by
  intro z hz
  unfold phi
  exact ((show DifferentiableAt ℂ (fun w : ℂ => w) z from differentiableAt_id).sub_const a |>.div
    (differentiableAt_const (1 : ℂ) |>.sub
      ((show DifferentiableAt ℂ (fun w : ℂ => w) z from differentiableAt_id).const_mul (conj a))) (denom ha hz)).differentiableWithinAt

private lemma negD (ha : a ∈ D) : -a ∈ D := mem.mpr (by simpa using mem.mp ha)

private lemma undo (ha : a ∈ D) (hz : z ∈ D) : phi (-a) (phi a z) = z := by
  rw [phi,div_eq_iff (denom (negD ha) (moves ha hz)),map_neg,phi]
  have e := div_mul_cancel₀ (z-a) (denom ha hz)
  linear_combination e

private lemma rotation (s : Sym g) (zero : g 0 = 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ D, g z = c*z := by
  obtain ⟨dg,mg,h,dh,mh,left,_⟩ := s
  have sh := schwarz dg mg zero
  have inv := schwarz dh mh (by simpa [zero] using left center)
  obtain ⟨z,hz⟩ := NormedSpace.sphere_nonempty (x := (0 : ℂ)) (r := 1/2) |>.mpr (by norm_num)
  have e : ‖z‖ = 1/2 := by simpa using mem_sphere.mp hz
  have zd := mem.mpr (show ‖z‖ < 1 by linarith)
  apply sh.2.2
  exact Or.inl ⟨z,zd,norm_pos_iff.mp (by linarith),le_antisymm (sh.1 z zd)
    (by simpa only [left zd] using inv.1 _ (mg zd))⟩

private lemma redo (ha : a ∈ D) (hz : z ∈ D) : phi a (phi (-a) z) = z := by
  simpa only [neg_neg] using undo (negD ha) hz

/-- ana.complex.disc-automorphisms.proof. Normalize at the preimage of zero and undo the shift. -/
theorem classification : Sym f ↔ ∃ a ∈ D, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ D, f z = c * phi a z := by
  constructor
  · rintro ⟨df,mf,h,dh,mh,left,right⟩
    let a := h 0
    have ha : a ∈ D := mh center
    have s : Sym (f ∘ phi (-a)) := by
      refine ⟨df.comp (hol (negD ha)) (moves (negD ha)),mf.comp (moves (negD ha)),
        phi a ∘ h,(hol ha).comp dh mh,(moves ha).comp mh,?_,?_⟩
      · intro z hz
        simp only [comp_apply,left (moves (negD ha) hz),redo ha hz]
      · intro z hz
        simp only [comp_apply,undo ha (mh hz),right hz]
    obtain ⟨c,hc,e⟩ := rotation s (by simpa [phi,a] using right center)
    refine ⟨a,ha,c,hc,fun z hz => ?_⟩
    simpa only [comp_apply,undo ha hz] using e _ (moves ha hz)
  · rintro ⟨a,ha,c,hc,e⟩
    have nz : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; norm_num)
    have m : MapsTo (fun z => z/c) D D := by
      intro z hz
      exact mem.mpr (by simpa [norm_div,hc] using mem.mp hz)
    refine ⟨((hol ha).const_mul c).congr e,?_,phi (-a) ∘ (fun z => z/c),
      (hol (negD ha)).comp (differentiableOn_id.div_const c) m,(moves (negD ha)).comp m,?_,?_⟩
    · intro z hz
      apply mem.mpr
      rw [e z hz,norm_mul,hc,one_mul]
      exact mem.mp (moves ha hz)
    · intro z hz
      simp only [comp_apply,e z hz,mul_div_cancel_left₀ _ nz,undo ha hz]
    · intro z hz
      rw [comp_apply,e _ (moves (negD ha) (m hz)),redo ha (m hz),mul_div_cancel₀ _ nz]

