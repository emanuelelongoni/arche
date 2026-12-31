import Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Away
import Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Profile
import Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Extension

/-! # The uniformly convergent remainder and the scaled limit -/

noncomputable section
namespace Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Residual

open Set Filter Topology _root_.MeasureTheory
open scoped Real
open Arche.Lessons.FourierPointwise Arche.Lessons.FourierPointwise.Shared Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Shared Localize

def rest (f : Fn) (c : ℝ) (J : ℂ) (n : ℕ) (x : ℝ) :=
  S f n x - J * (Gibbs.s n (x-c) : ℂ)

structure Data (f : Fn) (c δ : ℝ) (l r : ℂ) (g : Fn) (M : ℝ) : Prop where
  per : Per f
  small : δ < 1/2
  pos : 0 < M
  lip : Lip g univ M
  center : g c = middle l r
  agree : ∀ x, 0 < |x-c| → |x-c| < δ → g x = f x - (r-l)*saw c x
  uniform : ∀ η, 0 < η → η < δ →
    TendstoUniformlyOn (rest f c (r-l)) g atTop (core c δ η)

variable {f g : Fn} {c δ M L : ℝ} {l r : ℂ}

lemma construct (hf : Per f) (p : 0 < δ) (q : δ < 1/2)
    (u : 0 ≤ L) (side : Sides f c δ L) :
    ∃ (l r : ℂ) (g : Fn) (M : ℝ), Tendsto f (𝓝[<] c) (𝓝 l) ∧
      Tendsto f (𝓝[>] c) (𝓝 r) ∧ Data f c δ l r g M := by
  obtain ⟨l,r,g,M,tl,tr,pg,pm,lip,center,ag⟩ := Extension.remove_jump p q u side
  refine ⟨l,r,g,M,tl,tr,hf,q,pm,lip,center,ag,?_⟩
  let v := (r-l) • saw c
  obtain ⟨w,ws⟩ := saw_sum c
  have iv : Per v := ⟨fun x ↦ congrArg ((r-l) * ·) (w.periodic x),w.integrable.const_mul _⟩
  have ig := per_cont pg lip.cont
  let k := (f-v)-g
  have ik : Per k := minus (minus hf iv) ig
  have z : ∀ x, 0 < |x-c| → |x-c| < δ → k x = 0 := by
    intro x h b
    simp only [k,v,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ag x h b,sub_self]
  have K {h : Fn} (t : Per h) (n x) : S h n x = R 0 h n x := Kernel.formula t n x
  have e : rest f c (r-l) = S k + S g := by
    ext1 n
    ext1 x
    have d := R_add (η := 0) ik ig n x
    have a := R_add (η := 0) (minus hf iv) iv n x
    rw [show k+g = f-v by unfold k;abel] at d
    rw [sub_add_cancel, d] at a
    simp only [rest,Pi.add_apply, K hf,K ik,K ig,a]
    rw [show R 0 v n x = (r-l) * (Gibbs.s n (x-c) : ℂ) by
      unfold v
      rw [R_mul,← K w,ws]]
    abel
  intro η h b
  rw [e]
  simpa only [zero_add] using (remote ik z h b q.le).add
    (gentle pg lip).tendstoUniformlyOn


lemma scaled (d : Data f c δ l r g M) (p : 0 < δ) (u : ℝ) :
    Tendsto (fun n ↦ S f n (c + u / width n)) atTop
      (𝓝 (middle l r + (r-l) * (Profile.profile u : ℂ))) := by
  have t : Tendsto (fun n ↦ c + u / width n) atTop (𝓝[core c δ (δ/2)] c) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (shrinks u).const_add c,?_⟩
    filter_upwards [((shrinks u).abs).eventually
      (ge_mem_nhds (show |(0:ℝ)| < δ-δ/2 by rw [abs_zero];linarith))] with n hn
    rw [core_iff,add_sub_cancel_left]
    exact hn
  have a := (d.uniform _ (half_pos p) (half_lt_self p)).tendsto_comp
    d.lip.cont.continuousWithinAt t
  rw [d.center] at a
  have b := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (Profile.limit u)).const_mul (r-l)
  exact (a.add b).congr fun n ↦ by
    simp only [rest,Function.comp_apply,add_sub_cancel_left,sub_add_cancel]

lemma reduced {b : ℝ} (h : Sides f c δ L) (u : b ≤ δ) : Sides f c b L :=
  ⟨h.1.sub (Ioo_subset_Ioo (by linarith) le_rfl),
    h.2.sub (Ioo_subset_Ioo le_rfl (by linarith))⟩


lemma outside (d : Data f c δ l r g M) {η : ℝ} (p : 0 < η) (q : η < δ) :
    TendstoUniformlyOn (S f) f atTop (away c δ η) := by
  let J := r-l
  have t := Away.sawtail p (q.trans d.small).le
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε u ↦ ?_
  have e : 0 < ε/2 / (‖J‖+1) := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp t _ e,
    Metric.tendstoUniformlyOn_iff.mp (d.uniform η p q) _ (half_pos u)] with n a b x h
  have h1 := h.1
  have h2 := h.2
  have T := a (x-c) ⟨h1,h2.trans (by linarith [d.small])⟩
  have B := b x (core_iff.mpr h2)
  rw [dist_eq_norm] at T B ⊢
  have h3 : |x-c| < δ := by linarith
  have v := d.agree x (p.trans_le h1) h3
  have de : f x-S f n x = (g x-rest f c (r-l) n x) +
      J * ↑(Gibbs.w (x-c)-Gibbs.s n (x-c)) := by
    unfold J
    rw [v,rest,saw,Complex.ofReal_sub]
    ring
  rw [de]
  refine (norm_add_le _ _).trans_lt ((add_lt_add B ?_).trans_eq (add_halves ε))
  rw [norm_mul,Complex.norm_real]
  have z := (lt_div_iff₀ (by positivity : 0 < ‖J‖+1)).mp T
  nlinarith only [z,norm_nonneg (Gibbs.w (x-c)-Gibbs.s n (x-c))]

/-- At δ = 1/2 there need not be room for a linear bridge.
Leave half of the requested margin for that bridge. -/
lemma annulus (hf : Per f) (q : δ ≤ 1/2) (u : 0 ≤ L) (side : Sides f c δ L)
    {η : ℝ} (p : 0 < η) (h : η < δ/2) :
    TendstoUniformlyOn (S f) f atTop (away c δ η) := by
  obtain ⟨_,_,_,_,_,_,d⟩ := construct hf (show 0 < δ-η/2 by linarith) (by linarith)
    u (reduced side (by linarith))
  refine (outside d (half_pos p) (by linarith)).mono fun x hx ↦ ?_
  exact ⟨(half_lt_self p).le.trans hx.1,hx.2.trans (by linarith)⟩

end Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Residual
