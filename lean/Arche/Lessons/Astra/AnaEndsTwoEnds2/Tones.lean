import Arche.Lessons.Astra.AnaEndsTwoEnds2.AngleReal
import Arche.Lessons.Astra.AnaEndsTwoEnds2.Sturm

namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.Tones
open Set Filter Shared OneEnd Sturm

variable {P : Coeff} {q w : ℝ → ℝ} {l r : BC} {u v y z : F} {L : ℂ}

private lemma transport {d : BC} {x : ℝ} (hx : x ∈ P.I)
    {c : ℂ} (hc : c ≠ 0) (eq : EqOn y (c • u) P.I) (ev : EqOn z (c • v) P.I) :
    d.holds P x y z ↔ d.holds P x u v := by
  simp only [BC.holds, eq hx, ev hx, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm (d.α : ℂ) c, mul_left_comm (P.r x) c, mul_left_comm (d.β : ℂ) c,
    ← mul_add, mul_eq_zero, or_iff_right hc]

private lemma rescale (h : Eigen P q w l r L u v)
    {c : ℂ} (hc : c ≠ 0) (eq : EqOn y (c • u) P.I) (ev : EqOn z (c • v) P.I) :
    Eigen P q w l r L y z := by
  refine ⟨⟨?_, (transport P.left hc eq ev).mpr h.1.2.1,
    (transport P.right hc eq ev).mpr h.1.2.2⟩, ?_⟩
  · intro x hx
    obtain ⟨dy,dz⟩ := h.1.1 x hx
    constructor
    · rw [ev hx, Pi.smul_apply, smul_eq_mul, mul_left_comm (P.r x) c]
      exact (dy.const_mul c).congr eq (eq hx)
    · dsimp only
      rw [eq hx, Pi.smul_apply, smul_eq_mul, mul_left_comm (cx q x) c,
        mul_left_comm (L * cx w x) c, ← mul_sub]
      exact (dz.const_mul c).congr ev (ev hx)
  · intro he
    apply h.2
    intro x hx
    have e := he hx
    simpa [eq hx, hc] using e

private lemma simple (cq : ContinuousOn q P.I) (cw : ContinuousOn w P.I)
    (h : Eigen P q w l r L u v) (k : Eigen P q w l r L y z) :
    ∃ c : ℂ, c ≠ 0 ∧ EqOn y (c • u) P.I ∧ EqOn z (c • v) P.I :=
  Identity.prop ((cc cq).sub (continuousOn_const.mul (cc cw)))
    (Identity.shift h.1.1) (Identity.shift k.1.1) h.2 k.2
    (Identity.same h.1.2.1 k.1.2.1 P.left)

private lemma shift {t : ℝ} :
    Sol P (cx (fun x => q x - t * w x)) 0 u v ↔
      Sol P (cx q) (fun x => (t : ℂ) * cx w x * u x) u v := by
  simp only [Sol, cx, Pi.zero_apply, Complex.ofReal_sub, Complex.ofReal_mul, sub_zero, sub_mul]

theorem certificate (cq : ContinuousOn q P.I) (cw : ContinuousOn w P.I)
    (pw : ∀ x ∈ P.I, 0 < w x) (l r : BC) :
    ∃ (Λ : ℕ → ℝ) (U V : ℕ → ℝ → ℝ), StrictMono Λ ∧ Tendsto Λ atTop atTop ∧
      (∀ L : ℂ, (∃ u v, Eigen P q w l r L u v) ↔ ∃ n, L = ↑(Λ n)) ∧
      (∀ n, Eigen P q w l r (Λ n) (cx (U n)) (cx (V n))) ∧
      (∀ n u v, Eigen P q w l r (Λ n) u v ↔
        ∃ c : ℂ, c ≠ 0 ∧ EqOn u (c • cx (U n)) P.I ∧ EqOn v (c • cx (V n)) P.I) ∧
      (∀ n, {x ∈ Ioo P.a P.b | U n x = 0}.Finite ∧ {x ∈ Ioo P.a P.b | U n x = 0}.ncard = n) ∧
      (∀ n m, n ≠ m → (∫ x in P.a..P.b, U n x * w x * U m x) = 0) ∧
      ∀ n c d, c ∈ P.I → d ∈ P.I → c < d → U n c = 0 → U n d = 0 →
        (∀ x ∈ Ioo c d, U n x ≠ 0) → ∃ x ∈ Ioo c d, U (n+1) x = 0 := by
  obtain ⟨Λ,u,v,sm,lim,ivp,count⟩ := AngleReal.spectrum cq cw pw l r
  have eigen (n) : Eigen P q w l r (Λ n) (cx (u (Λ n))) (cx (v (Λ n))) := by
    obtain ⟨h,hn,hl,hr⟩ := ivp (Λ n)
    exact ⟨⟨shift.mp h, hl, hr.mpr ⟨n,rfl⟩⟩,hn⟩
  refine ⟨Λ,u ∘ Λ,v ∘ Λ,sm,lim,?_,eigen,?_,count,?_,?_⟩
  · intro z
    constructor
    · rintro ⟨y,Z,hy⟩
      have re := reality cw pw hy
      rw [re] at hy ⊢
      obtain ⟨h,hn,hl,hr⟩ := ivp z.re
      obtain ⟨c,hc,eq,ev⟩ := Identity.prop (cc (cq.sub (continuousOn_const.mul cw)))
        h (shift.mpr hy.1.1) hn hy.2 (Identity.same hl hy.1.2.1 P.left)
      obtain ⟨n,en⟩ := hr.mp ((transport P.right hc eq ev).mp hy.1.2.2)
      exact ⟨n,congrArg Complex.ofReal en⟩
    · rintro ⟨n,rfl⟩
      exact ⟨_,_,eigen n⟩
  · intro n y z
    exact ⟨simple cq cw (eigen n), fun ⟨_,hc,eq,ev⟩ => rescale (eigen n) hc eq ev⟩
  · intro n m ne
    exact orth cw (eigen n) (eigen m) (sm.injective.ne ne)
  · intro n c d
    exact separate cw pw (eigen n) (eigen (n+1)) (sm (Nat.lt_succ_self _))

end Arche.Lessons.Astra.AnaEndsTwoEnds2.Tones
