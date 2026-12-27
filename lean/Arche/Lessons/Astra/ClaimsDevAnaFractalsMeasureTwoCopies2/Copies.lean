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

def maps : Fin 3 → ℝ → ℝ :=
  ![fun x => x/2, fun x => (x+1)/2, fun x => x/2+1/4]

lemma cover : Icc (0:ℝ) 1 = copies maps (Icc 0 1) := by
  ext x
  rw [copies, mem_iUnion]
  constructor
  · rintro ⟨a,b⟩
    by_cases h : x ≤ 1/2
    · exact ⟨0,2*x,⟨by linarith,by linarith⟩,by simp [maps]⟩
    · exact ⟨1,2*x-1,⟨by linarith,by linarith⟩,by simp [maps]⟩
  · rintro ⟨i,y,⟨a,b⟩,rfl⟩
    fin_cases i <;> simp [maps] <;> constructor <;> linarith

theorem overlap :
    Icc (0:ℝ) 1 = copies maps (Icc 0 1) ∧ dimH (Icc (0:ℝ) 1) = 1 ∧
    (∀ s : ℝ, 3 * (2:ℝ)^(-s) = 1 ↔ s = Real.log 3 / Real.log 2) ∧
    1 < Real.log 3 / Real.log 2 ∧
    (3:ℝ) * (2:ℝ)^(-(dimH (Icc (0:ℝ) 1)).toReal) ≠ 1 ∧
    (maps 0 '' Icc 0 1 ∩ maps 2 '' Icc 0 1).Nonempty ∧ ¬ OSC maps := by
  have hd : dimH (Icc (0:ℝ) 1) = 1 := by
    rw [Real.dimH_of_mem_nhds (Icc_mem_nhds (show (0:ℝ) < 1/2 by norm_num)
      (show (1:ℝ)/2 < 1 by norm_num)), Module.finrank_self, Nat.cast_one]
  have gt : 1 < Real.log 3 / Real.log 2 := by
    rw [lt_div_iff₀ (Real.log_pos (by norm_num)), one_mul]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have eq := Triangle.equation (I := Fin 3) (n := 3) (k := 2)
    (by norm_num) (by norm_num) (by simp)
  have hs (s : ℝ) : 3 * (2:ℝ)^(-s) = 1 ↔ ∑ _ : Fin 3, (2⁻¹ : ℝ)^s = 1 := by
    simp [Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  have pos : ∀ _ : Fin 3, (0:ℝ) < 2⁻¹ := fun _ => by norm_num
  have lt : ∀ _ : Fin 3, (2:ℝ)⁻¹ < 1 := fun _ => by norm_num
  refine ⟨cover,hd,fun s => ⟨fun h => (exponent (r := fun _ : Fin 3 => 2⁻¹) pos lt).unique
    ((hs s).mp h) eq,fun h => (hs s).mpr (h.symm ▸ eq)⟩,gt,?_,?_,?_⟩
  · rw [hd]
    norm_num
  · exact ⟨1/4,⟨1/2,by norm_num,by norm_num [maps]⟩,⟨0,by norm_num,by norm_num [maps]⟩⟩
  · rintro ⟨V,o,n,b,i,d⟩
    have sim : ∀ j x y, dist (maps j x) (maps j y) = (2:ℝ)⁻¹ * dist x y := by
      intro j x y
      rw [Real.dist_eq,Real.dist_eq, ← abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹), ← abs_mul]
      congr 1
      fin_cases j <;> simp [maps] <;> ring
    have e := (selfSimilar (r := fun _ => 2⁻¹) pos lt sim V o n b i d).2.2 _
      isCompact_Icc (nonempty_Icc.mpr zero_le_one) cover _ eq
    have z := e.2.2
    rw [hd] at z
    have w := congrArg ENNReal.toReal z
    rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (by linarith)] at w
    exact gt.ne w

end Arche.Lessons.Astra.ClaimsDevAnaFractalsMeasureTwoCopies2.Copies
