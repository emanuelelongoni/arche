import Arche.Lessons.Astra.AnaEndsTwoEnds2.Angle
import Arche.Lessons.Astra.AnaEndsTwoEnds2.AngleLift
import Arche.Lessons.Astra.AnaEndsTwoEnds2.OneEnd

namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.AngleReal
open Set Filter Real Topology Shared OneEnd

private lemma realBC (d : BC) (P : Coeff) (x : ℝ) (u v : ℝ → ℝ) :
    d.holds P x (cx u) (cx v) ↔ d.α * u x + d.β / P.p x * v x = 0 := by
  rw [← Complex.ofReal_eq_zero]
  simp [BC.holds, cx, Coeff.r, div_eq_mul_inv, mul_assoc]

private lemma coeff (d : BC) (P : Coeff) (x : ℝ) (hx : x ∈ P.I) :
    d.α ≠ 0 ∨ d.β / P.p x ≠ 0 :=
  d.nz.imp_right fun h => div_ne_zero h (P.pos x hx).ne'

lemma spectrum {P : Coeff} {q w : ℝ → ℝ} (cq : ContinuousOn q P.I)
    (cw : ContinuousOn w P.I) (pw : ∀ x ∈ P.I, 0 < w x) (l r : BC) :
    ∃ (Λ : ℕ → ℝ) (u v : ℝ → ℝ → ℝ), StrictMono Λ ∧ Tendsto Λ atTop atTop ∧
      (∀ t, Sol P (cx (fun x => q x - t*w x)) 0 (cx (u t)) (cx (v t)) ∧
        ¬ EqOn (cx (u t)) 0 P.I ∧ l.holds P P.a (cx (u t)) (cx (v t)) ∧
        (r.holds P P.b (cx (u t)) (cx (v t)) ↔ ∃ n, t = Λ n)) ∧
      ∀ n, {x ∈ Ioo P.a P.b | u (Λ n) x = 0}.Finite ∧
        {x ∈ Ioo P.a P.b | u (Λ n) x = 0}.ncard = n := by
  obtain ⟨A,ha,_,_,left,_⟩ := Angle.endpoint (coeff l P P.a P.left)
  obtain ⟨_,_,B,hb,_,right⟩ := Angle.endpoint (coeff r P P.b P.right)
  have c (t : ℝ) : ContinuousOn (fun x => q x - t*w x) P.I :=
    cq.sub (continuousOn_const.mul cw)
  choose u v ua va sol der using fun t => realSol (c t) P.left (sin A) (cos A)
  have non (t) : ¬ EqOn (cx (u t)) 0 P.I := by
    intro h
    have hu := h P.left
    have hv := Identity.fluxEq (sol t) (Sol.zero P _) h P.left
    simp only [cx, ua, va, Pi.zero_apply, Complex.ofReal_eq_zero] at hu hv
    have eq := sin_sq_add_cos_sq A
    rw [hu, hv] at eq
    norm_num at eq
  have nz (t x) (hx : x ∈ P.I) : u t x ≠ 0 ∨ v t x ≠ 0 := by
    simpa [cx] using Identity.nonvanish (cc (c t)) (sol t) (non t) hx
  obtain ⟨θ,H,rep⟩ := Angle.liftFamily P.lt P.cont cq cw P.pos pw ha
    (fun t => ⟨ua t, va t⟩) nz der
  obtain ⟨Λ,sm,lim,all,hit,count⟩ := Angle.tones H hb
  refine ⟨Λ,u,v,sm,lim, fun t => ⟨sol t, non t, ?_, ?_⟩, fun n => ?_⟩
  · rw [realBC, ua, va]; exact left
  · obtain ⟨R,hr,hu,hv⟩ := rep t P.b P.right
    rw [realBC, hu, hv, mul_left_comm r.α R, mul_left_comm (r.β / P.p P.b) R,
      ← mul_add, mul_eq_zero, or_iff_right hr.ne', right, all]
    exact exists_congr fun _ => eq_comm
  · have eq : {x ∈ Ioo P.a P.b | u (Λ n) x = 0} =
        {x ∈ Ioo P.a P.b | sin (θ (Λ n) x) = 0} := by
      ext x
      simp only [mem_ofPred_eq]
      refine and_congr_right fun hx => ?_
      obtain ⟨R,hr,hu,_⟩ := rep (Λ n) x (Ioo_subset_Icc_self hx)
      rw [hu, mul_eq_zero, or_iff_right hr.ne']
    rw [eq]
    exact ⟨Angle.finite_zeros H _ hb n (hit n), count n⟩

end Arche.Lessons.Astra.AnaEndsTwoEnds2.AngleReal
