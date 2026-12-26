import Arche.Lessons.Next.N1Circle.Cut

namespace Arche.Lessons.Astra.ClaimsDevRingCircleCutOnePointRemoved2.Circle

open Arche.Lessons.Next.N1Circle
open Real (pi)

def Helps (f : Trig) := ∀ J : Ideal (Cut.Frac f), ∃ g, J = Ideal.span {g}

private lemma yes (f : Trig) (h : val 0 f ≠ 0) (t : ℝ) (hz : val t f = 0) : Helps f :=
  Cut.principal (fun e => h (by simp [e])) hz

private lemma no (f : Trig) (h : ∀ t, val t f ≠ 0) : ¬ Helps f := by
  have hf : f ≠ 0 := fun e => h 0 (by simp [e])
  have := Cut.frac_domain hf
  exact fun a => Cut.not_unique hf h (Cut.unique_of_principal (Cut.Frac f) a)

theorem helpful : Helps (cos 1) ∧ ¬ Helps (2 - cos 1) ∧ ¬ Helps 3 ∧
    Helps (1 + cos 1) ∧ Helps (sin 1 - cos 1) ∧ ¬ Helps (cos 1 ^ 2 + 2 * sin 1 ^ 2) := by
  refine ⟨yes _ (by simp) (pi/2) (by simp), no _ ?_, no _ ?_,
    yes _ (by norm_num) pi (by simp), yes _ (by simp) (pi/4)
      (by simp [Real.sin_pi_div_four, Real.cos_pi_div_four]), no _ ?_⟩
  · intro t
    norm_num [show (↑(2 : Trig) : A) = 2 by rfl, map_ofNat]
    exact_mod_cast (show (2 : ℝ) - Real.cos t ≠ 0 by linarith [Real.cos_le_one t])
  · intro t
    norm_num [show (↑(3 : Trig) : A) = 3 by rfl, map_ofNat]
  · intro t
    norm_num [show (↑(2 : Trig) : A) = 2 by rfl, map_ofNat]
    exact_mod_cast (show Real.cos t ^ 2 + 2 * Real.sin t ^ 2 ≠ 0 by
      nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t)])

theorem project :
    (1 : ℝ) / (1 - 0) = 1 ∧ (0 : ℝ) / (1 - (-1)) = 0 ∧
    (4/5 : ℝ) / (1 - 3/5) = 2 ∧ (-3/5 : ℝ) / (1 - 4/5) = -3 := by norm_num

def Whole (J : Ideal Trig) := J.map (Cut.inc (cos 1)) = ⊤

private lemma test (J : Ideal Trig) : Whole J ↔ ∃ k : ℕ, cos 1 ^ k ∈ J := by
  unfold Whole Cut.inc
  rw [Ideal.eq_top_iff_one, ← map_one (algebraMap Trig (Cut.Frac (cos 1))),
    IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers (cos 1))]
  simp [Submonoid.mem_powers_iff]

private lemma proper (f : Trig) (hf : val 0 f = 0) : ¬ Whole (Ideal.span {f}) := by
  intro h
  obtain ⟨k, hk⟩ := (test _).mp h
  have := Degree.val_dvd (Ideal.mem_span_singleton.mp hk) hf
  simp at this

theorem removal :
    Whole (RingHom.ker ((val (pi/2)).comp Trig.val)) ∧
    ¬ Whole (Ideal.span {sin 1}) ∧ Whole (Ideal.span {1 - sin 1}) ∧
    ¬ Whole (Ideal.span {1 - cos 1}) := by
  refine ⟨(test _).mpr ⟨1, by simp [RingHom.mem_ker]⟩, proper _ (by simp),
    (test _).mpr ⟨2, Ideal.mem_span_singleton.mpr ⟨1 + sin 1, ?_⟩⟩, proper _ (by simp)⟩
  linear_combination Degree.circle

end Arche.Lessons.Astra.ClaimsDevRingCircleCutOnePointRemoved2.Circle
