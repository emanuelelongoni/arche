import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevRingPolyGridPutInNumbers2.Test
open MvPolynomial MeasureTheory ProbabilityTheory
open scoped ENNReal

abbrev Poly := MvPolynomial (Fin 5) ℚ

/-- One fair bit for the first letter, then four for the remaining letters. -/
abbrev Bits := Bool × (Fin 4 → Bool)

def draw (b : Bits) : Fin 5 → ℚ :=
  Fin.cases (if b.1 then 1 else 0) (fun i => if b.2 i then 1 else 0)

def quad : Poly := X 0 ^ 2 - X 0

lemma different : quad ≠ 0 := by
  intro h
  have H := congrArg (eval (fun _ : Fin 5 => (2 : ℚ))) h
  norm_num [quad] at H

lemma matches_zero (b : Bits) : eval (draw b) quad = eval (draw b) 0 := by
  simp [quad,draw]

/-- A fair independent bit chooses a true or false claim before the test. -/
abbrev Ω := Bool × Bits

def candidate (ω : Ω) : Poly := if ω.1 then 0 else quad

def pass : Set Ω := {ω | eval (draw ω.2) (candidate ω) = eval (draw ω.2) 0}
def correct : Set Ω := {ω | candidate ω = 0}
def law : Measure Ω := uniformOn Set.univ

lemma half {A : Type} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] (v : Bool) :
    uniformOn (Set.univ : Set (Bool × A)) ({v} ×ˢ Set.univ) =
      ENNReal.ofReal (1 / 2) := by
  rw [uniformOn_univ,Measure.count_apply (by measurability), Set.encard_prod,
    Set.encard_singleton,one_mul,Set.encard_univ,ENat.card_eq_coe_fintype_card,
    Fintype.card_prod,Fintype.card_bool]
  have h : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  rw [show (1/2 : ℝ) = (Fintype.card A : ℝ) / (2 * Fintype.card A) by field_simp,
    ENNReal.ofReal_div_of_pos (by positivity)]
  simp

lemma posterior :
    law pass = 1 ∧ law[correct | pass] = ENNReal.ofReal (1/2) ∧
    law[correct | pass] < ENNReal.ofReal (99/100) := by
  have E : pass = Set.univ := by
    ext ω
    simp only [pass,Set.mem_ofPred,Set.mem_univ,iff_true,candidate]
    split
    · rfl
    · exact matches_zero _
  have C : correct = {true} ×ˢ Set.univ := by
    ext ω
    simp [correct,candidate,different]
  unfold law
  rw [E,C,cond_univ,measure_univ,half]
  exact ⟨rfl,rfl,ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)⟩

/-- Vary the degree on the same grid, then shift the grid for the same quadratic. -/
lemma rates :
    uniformOn Set.univ {b : Bits | eval (draw b) quad = 0} = 1 ∧
    uniformOn Set.univ {b : Bits | eval (draw b) (X 0 : Poly) = 0} = ENNReal.ofReal (1/2) ∧
    uniformOn Set.univ {b : Bits | eval (fun i => draw b i + 2) quad = 0} = 0 := by
  have A : {b : Bits | eval (draw b) quad = 0} = Set.univ := by
    ext b
    simpa using matches_zero b
  have B : {b : Bits | eval (draw b) (X 0 : Poly) = 0} = {false} ×ˢ Set.univ := by
    ext b
    simp [draw]
  have C : {b : Bits | eval (fun i => draw b i + 2) quad = 0} = ∅ := by
    ext b
    simp [quad,draw]
    split <;> norm_num
  rw [A,B,C,measure_univ,half,measure_empty]
  exact ⟨rfl,rfl,rfl⟩

theorem test :
    (∀ (S : Type*) [CommRing S] (c : ℚ →+* S) (p q : Poly) (x : Fin 5 → S),
      (p = q → eval₂ c x p = eval₂ c x q) ∧ (eval₂ c x p ≠ eval₂ c x q → p ≠ q)) ∧
    (∀ (p q : Poly) (x : Fin 5 → ℚ), eval x p ≠ eval x q → p ≠ q) ∧
    (∀ (p q : Poly) (x : Fin 5 → ℚ), p = q → eval x p = eval x q) ∧
    (∀ (p q : Poly) (x : Fin 5 → ℚ), eval x p = eval x q ↔ eval x (p-q) = 0) ∧
    quad ≠ 0 ∧ (∀ b, eval (draw b) quad = eval (draw b) 0) ∧
    law pass = 1 ∧ law[correct | pass] = ENNReal.ofReal (1/2) ∧
    law[correct | pass] < ENNReal.ofReal (99/100) ∧
    uniformOn Set.univ {b : Bits | eval (draw b) quad = 0} = 1 ∧
    uniformOn Set.univ {b : Bits | eval (draw b) (X 0 : Poly) = 0} = ENNReal.ofReal (1/2) ∧
    uniformOn Set.univ {b : Bits | eval (fun i => draw b i + 2) quad = 0} = 0 :=
  ⟨fun _ _ c _ _ x => ⟨congrArg (eval₂ c x),fun h e => h (congrArg (eval₂ c x) e)⟩,
    fun _ _ x h e => h (congrArg (eval x) e),fun _ _ x => congrArg (eval x),
    fun _ _ _ => by rw [map_sub,sub_eq_zero],different,matches_zero,
    posterior.1,posterior.2.1,posterior.2.2,rates⟩

end Arche.Lessons.Astra.ClaimsDevRingPolyGridPutInNumbers2.Test

