import Arche.Lessons.Fractals.Triangle

open MeasureTheory Set
open scoped ENNReal
open Arche.Lessons.Fractals SelfSimilar
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsMeasureTwoCopies2.Copies

def OSC {I : Type} (S : I → ℝ → ℝ) : Prop :=
  ∃ V : Set ℝ, IsOpen V ∧ V.Nonempty ∧ Bornology.IsBounded V ∧
    (∀ i, MapsTo (S i) V V) ∧ ∀ i j, i ≠ j → Disjoint (S i '' V) (S j '' V)

lemma power {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    a ^ (ENNReal.ofReal (Real.log b / Real.log a)).toReal = b := by
  have pa := Real.log_pos ha
  have pb := Real.log_pos hb
  rw [ENNReal.toReal_ofReal (by positivity), Real.rpow_def_of_pos (by linarith),
    mul_div_cancel₀ _ pa.ne', Real.exp_log (by linarith)]

theorem equation :
    (∀ b : AffineBasis (Fin 3) ℝ Triangle.Plane,
      (2 : ℝ) ^ (dimH (Triangle.sierpinski b)).toReal = 3) ∧
    (3 : ℝ) ^ (dimH Triangle.square).toReal = 4 ∧
    (∀ S : Fin 2 → ℝ → ℝ, (∀ i x y, dist (S i x) (S i y) = (1/4 : ℝ) * dist x y) →
      OSC S → ∀ K : Set ℝ, IsCompact K → K.Nonempty → K = copies S K →
        (dimH K).toReal = 1/2 ∧ (256 : ℝ) ^ (dimH K).toReal = 16) := by
  refine ⟨fun b => ?_, ?_, ?_⟩
  · rw [Triangle.sierpinski_dim]
    exact power (by norm_num) (by norm_num)
  · rw [Triangle.square_dim]
    exact power (by norm_num) (by norm_num)
  rintro S h ⟨V,o,n,b,i,d⟩ K c k e
  have eq : ∑ _j : Fin 2, (1/4 : ℝ) ^ (1/2 : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Real.sqrt_eq_rpow]
    norm_num [Real.sqrt_div]
  have hd := (selfSimilar (r := fun _ => 1/4) (fun _ => by norm_num)
    (fun _ => by norm_num) h V o n b i d).2.2 K c k e _ eq
  rw [hd.2.2, ENNReal.toReal_ofReal (by norm_num)]
  constructor
  · rfl
  · rw [← Real.sqrt_eq_rpow]
    norm_num

end Arche.Lessons.Astra.ClaimsDevAnaFractalsMeasureTwoCopies2.Copies
