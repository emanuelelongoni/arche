import Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Step

namespace Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Estimates
noncomputable section

open Set Filter Topology MeasureTheory
open Arche.Lessons.ConservationLaws
open scoped Classical ContDiff ENNReal
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Shared
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Step
variable {M B L τ R T : ℝ} {w z f : State} {u v φ : Field}

variable {Λ : ℝ}

structure Lip (Λ : ℝ) (w : State) : Prop where
  nn : 0 ≤ Λ
  le : ∀ x y, |w x - w y| ≤ Λ*|x-y|

lemma shifted (f : State) (L τ y : ℝ) (w : State) (n : ℕ) (x : ℝ) :
    run f L τ (fun z => w (z+y)) n x = run f L τ w n (x+y) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [run,step,ih]
    rw [add_right_comm x _ y,add_right_comm x (L*τ) y]

lemma space (H : Speed f M L) (hw : Data M w) (lip : Lip Λ w) (hτ : 0 < τ)
    (hR : 0 ≤ R) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ T) (y : ℝ) :
    D R (fun x => game f L w τ (x+y,t)) (slice (game f L w τ) t) ≤ 2*(R+L*T)*Λ*|y| := by
  have e : (fun x => game f L w τ (x+y,t)) = slice (game f L (fun x => w (x+y)) τ) t :=
    funext fun x => (shifted _ _ _ _ _ _ _).symm
  rw [e,mul_assoc (2*_)]
  apply (contraction H (hw.shift y) hw hτ hR ht ht').trans
  apply D_bound (add_nonneg hR (mul_nonneg H.pos.le (ht.trans ht')))
  intro x
  simpa only [add_sub_cancel_left] using lip.le (x+y) x

lemma start (H : Speed f M L) (hw : Data M w) (lip : Lip Λ w) (hτ : 0 < τ) (x : ℝ) :
    |step f L τ w x - w x| ≤ 2*Λ*L*τ := by
  have a : |P f L (w (x + -(L*τ))) - P f L (w x)| ≤ Λ*(L*τ) := by
    refine le_trans (le_add_of_nonneg_right (abs_nonneg _))
      ((equal_dist H (hw.bd _) (hw.bd _)).trans_le ?_)
    simpa [abs_of_pos (mul_pos H.pos hτ)] using lip.le (x + -(L*τ)) x
  have b : |N f L (w (x + L*τ)) - N f L (w x)| ≤ Λ*(L*τ) := by
    refine le_trans (le_add_of_nonneg_left (abs_nonneg _))
      ((equal_dist H (hw.bd _) (hw.bd _)).trans_le ?_)
    simpa only [add_sub_cancel_left,abs_of_pos (mul_pos H.pos hτ)] using lip.le (x + L*τ) x
  have e : step f L τ w x - w x = (P f L (w (x + -(L*τ))) - P f L (w x)) +
      (N f L (w (x + L*τ)) - N f L (w x)) := by
    unfold step; linarith [split_state f L (w x)]
  rw [e]
  exact (abs_add_le _ _).trans ((add_le_add a b).trans_eq (by ring))

lemma run_succ (f : State) (L τ : ℝ) (w : State) (n : ℕ) :
    run f L τ w (n+1) = run f L τ (step f L τ w) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,ih]; rfl

def coeff (R T Λ L : ℝ) := 4*(R+L*T)*Λ*L

lemma coeff_nn (hR : 0 ≤ R) (hT : 0 ≤ T) (hΛ : 0 ≤ Λ) (hL : 0 < L) :
    0 ≤ coeff R T Λ L := by unfold coeff; positivity

lemma tick (H : Speed f M L) (hw : Data M w) (lip : Lip Λ w) (hτ : 0 < τ)
    (hR : 0 ≤ R) {n : ℕ} (ht : n*τ ≤ T) :
    D R (run f L τ w (n+1)) (run f L τ w n) ≤ coeff R T Λ L * τ := by
  rw [run_succ]
  have hw' : Data M (step f L τ w) := run_data H hw τ 1
  apply (many H hw' hw hτ n hR).trans
  apply (D_mono hw' hw (add_le_add_right (mul_le_mul_of_nonneg_left ht H.pos.le) R)).trans
  have t0 : 0 ≤ T := (by positivity : 0 ≤ (n:ℝ)*τ).trans ht
  apply (D_bound (add_nonneg hR (mul_nonneg H.pos.le t0)) (start H hw lip hτ)).trans
  exact le_of_eq (by unfold coeff; ring)

lemma ticks (H : Speed f M L) (hw : Data M w) (lip : Lip Λ w) (hτ : 0 < τ) (hR : 0 ≤ R)
    {m n : ℕ} (e : m ≤ n) (ht : n*τ ≤ T) :
    D R (run f L τ w n) (run f L τ w m) ≤ coeff R T Λ L * ((n:ℝ)*τ - m*τ) := by
  induction n, e using Nat.le_induction with
  | base => simp [D]
  | succ n le ih =>
    rw [Nat.cast_succ] at ht ⊢
    have a : (n:ℝ)*τ ≤ T := by nlinarith
    apply (D_tri (run_data H hw τ (n+1)) (run_data H hw τ n) (run_data H hw τ m) R).trans
    exact (add_le_add (tick H hw lip hτ hR a) (ih a)).trans_eq (by ring)

lemma time_le (H : Speed f M L) (hw : Data M w) (lip : Lip Λ w) (hτ : 0 < τ) (hR : 0 ≤ R)
    {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) (ht : t ≤ T) :
    D R (slice (game f L w τ) t) (slice (game f L w τ) s) ≤ coeff R T Λ L*(|t-s| + τ) := by
  have e : count τ s ≤ count τ t := Nat.floor_mono (div_le_div_of_nonneg_right h hτ.le)
  have ht' := count_le hτ (hs.trans h)
  apply (ticks H hw lip hτ hR e (ht'.trans ht)).trans
  apply mul_le_mul_of_nonneg_left _ (coeff_nn hR (hs.trans (h.trans ht)) lip.nn H.pos)
  linarith [count_lt hτ s, le_abs_self (t-s)]

lemma time (H : Speed f M L) (hw : Data M w) (lip : Lip Λ w) (hτ : 0 < τ) (hR : 0 ≤ R)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    D R (slice (game f L w τ) t) (slice (game f L w τ) s) ≤ coeff R T Λ L*(|t-s| + τ) := by
  rcases le_total s t with e|e
  · exact time_le H hw lip hτ hR hs.1 e ht.2
  rw [D_symm,abs_sub_comm]
  exact time_le H hw lip hτ hR ht.1 e hs.2

lemma trace (H : Speed f M L) (hw : Data M w) (lip : Lip Λ w) (hτ : 0 < τ) (hR : 0 ≤ R)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ T) :
    D R (slice (game f L w τ) t) w ≤ coeff R T Λ L * t := by
  have hn := count_le hτ ht
  apply (ticks H hw lip hτ hR (Nat.zero_le _) (hn.trans ht')).trans
  apply mul_le_mul_of_nonneg_left _ (coeff_nn hR (ht.trans ht') lip.nn H.pos)
  simpa using hn

end
end Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Estimates
