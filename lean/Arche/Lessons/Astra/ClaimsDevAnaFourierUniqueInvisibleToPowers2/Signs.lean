import Arche.Lessons.Next.CxWaves.SignChanges

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierUniqueInvisibleToPowers2.Signs
open Arche.Lessons.Next.CxWaves.SignChanges
open Real MeasureTheory
noncomputable section

/-- Count alternations in a full circuit, including the last-to-first pair. -/
def Circuit (f : ℝ → ℝ) (m : ℕ) :=
  0 < m ∧ ∃ x, Alternates f m x ∧ f (x (m-1)) * f (x 0) < 0

def Admissible (f : ℝ → ℝ) :=
  Continuous f ∧ Function.Periodic f 1 ∧ ∃ t, f t ≠ 0

def wave (N : ℕ) (x : ℝ) := cos (2*π*(N+1)*x)

/-- A universal lower bound, with a specified example realizing it exactly. -/
def Sharp (P : (ℝ → ℝ) → Prop) (m : ℕ) (g : ℝ → ℝ) :=
  (∀ f, Admissible f → P f → Circuit f m) ∧
  Admissible g ∧ P g ∧ IsGreatest {k | Circuit g k} m

lemma parity {f : ℝ → ℝ} {m : ℕ} {x : ℕ → ℝ} (h : Alternates f m x) (hm : 0 < m) :
    f (x (m-1)) * f (x 0) < 0 ↔ Even m := by
  have flip (i : ℕ) (hi : i < m) :
      f (x i) * f (x 0) < 0 ↔ Odd i := by
    induction i with
    | zero => simp [not_lt_of_ge (mul_self_nonneg (f (x 0)))]
    | succ i ih =>
      have a := h.1 0 hm
      have b := (h.2.1 i hi).2
      rw [Nat.odd_add_one,← ih (by omega)]
      rcases mul_neg_iff.mp b with ⟨l,r⟩|⟨l,r⟩ <;>
        rcases lt_or_gt_of_ne a with c|c <;>
          simp [mul_neg_iff, l,r,c,l.not_gt,r.not_gt,c.not_gt]
  rw [flip _ (by omega),Nat.odd_iff,Nat.even_iff]
  omega

lemma restrict {f : ℝ → ℝ} {m k : ℕ} {x : ℕ → ℝ} (h : Alternates f m x)
    (hk : 0 < k) (le : k ≤ m) : Alternates f k x := by
  induction le with
  | refl => exact h
  | @step j hj ih =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 from (hk.trans_le hj).ne')
    exact ih h.fewer

lemma sharp (N : ℕ) (P : (ℝ → ℝ) → Prop)
    (low : ∀ f, P f → ∀ n : ℤ, |n| ≤ N → fhat f n = 0) (ex : P (wave N)) :
    Sharp P (2*N+2) (wave N) := by
  obtain ⟨all,c,p,z,_,_,no⟩ := sign_changes N
  have lower (f) (a : Admissible f) (u : P f) : Circuit f (2*N+2) := by
    obtain ⟨x,h⟩ := (all f a.1 a.2.1 a.2.2 (low f u)).1
    exact ⟨by omega,x,h,(parity h (by omega)).mpr (by rw [Nat.even_iff]; omega)⟩
  refine ⟨lower,⟨c,p,z⟩,ex,lower _ ⟨c,p,z⟩ ex,?_⟩
  rintro k ⟨hk,x,h,fin⟩
  have e := (parity h hk).mp fin
  rw [Nat.even_iff] at e
  by_contra! lt
  exact no ⟨x,restrict h (by omega) (by omega)⟩

lemma linear (a b : ℝ) (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (n : ℤ) :
    fhat (fun t => a*f t + b*g t) n = a*fhat f n + b*fhat g n := by
  let w (t : ℝ) := Complex.exp (-(2 * π * n * t * Complex.I))
  have int (u : ℝ) (v : ℝ → ℝ) (hv : Continuous v) :
      IntervalIntegrable (fun t => (u:ℂ)*((v t:ℂ)*w t)) volume 0 1 :=
    Continuous.intervalIntegrable (by unfold w; fun_prop) _ _
  unfold fhat
  simp only [Complex.ofReal_add,Complex.ofReal_mul,add_mul,mul_assoc (a:ℂ),mul_assoc (b:ℂ)]
  rw [intervalIntegral.integral_add (int a f hf) (int b g hg),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

theorem least_changes :
    Sharp (fun f => fhat f 0 = 0) 2 (fun x => cos (2*π*x)) ∧
    Sharp (fun f => ∀ n : ℤ, |n| ≤ 2 → fhat f n = 0) 6 (fun x => cos (6*π*x)) ∧
    Sharp (fun f => ∃ a b : ℝ, ∀ x, f x = a*cos (10*π*x)+b*cos (14*π*x)) 10
      (fun x => cos (10*π*x)) := by
  have w₀ : wave 0 = fun x => cos (2*π*x) := by ext; simp [wave]
  have w₂ : wave 2 = fun x => cos (6*π*x) := by ext; unfold wave; push_cast; ring_nf
  have w₄ : wave 4 = fun x => cos (10*π*x) := by ext; unfold wave; push_cast; ring_nf
  have w₆ : wave 6 = fun x => cos (14*π*x) := by ext; unfold wave; push_cast; ring_nf
  rw [← w₀,← w₂,← w₄]
  refine ⟨sharp 0 _ ?_ (cos_coeff 0 0 (by simp)),sharp 2 _ ?_ ?_,sharp 4 _ ?_ ?_⟩
  · intro f h n hn
    rw [abs_le] at hn
    rwa [show n = 0 by omega]
  · exact fun f h n hn => h n (by simpa using hn)
  · exact fun n hn => cos_coeff 2 n (by simpa using hn)
  · rintro f ⟨a,b,h⟩ n hn
    simp_rw [← show ∀ x, wave 4 x = cos (10*π*x) from congrFun w₄,← show ∀ x, wave 6 x = cos (14*π*x) from congrFun w₆] at h
    rw [funext h, linear a b (wave 4) (wave 6) (by unfold wave; fun_prop)
      (by unfold wave; fun_prop)]
    have p : fhat (wave 4) n = 0 := cos_coeff 4 n hn
    have q : fhat (wave 6) n = 0 := cos_coeff 6 n (by omega)
    rw [p,q,mul_zero,mul_zero,zero_add]
  · exact ⟨1,0,fun x => by simp [w₄]⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierUniqueInvisibleToPowers2.Signs
