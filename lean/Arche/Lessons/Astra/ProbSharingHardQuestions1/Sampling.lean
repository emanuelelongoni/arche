import Arche.Lessons.Astra.ProbSharingHardQuestions1.Groups
import Arche.Lessons.Astra.ProbSharingHardQuestions1.Rows

/-! The extension of the original probability space by independent conditioned rows. -/

namespace Arche.Lessons.Astra.ProbSharingHardQuestions1.Sampling

open Arche.Lessons.FiniteChance Space Entropy Finset Gain Shared
open scoped Classical
noncomputable section

variable {P Ω G : Type} [Fintype P] [DecidableEq P] [Fintype Ω] [AddCommGroup G] [Fintype G]

variable (Γ : Rule P) (p : Law Ω) (S : Ω → G)

private theorem simultaneous {J : Type} [Fintype J] [DecidableEq J]
    (R : J → Type) [∀ j, Fintype (R j)] (w : J → ℝ) (D : ∀ j, R j → Prop) :
    (∑ r : (∀ j, R j), if ∀ j, D j (r j) then ∏ j, w j else 0) =
      ∏ j, ∑ u : R j, if D j u then w j else 0 := by
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun r _ => Fintype.prod_ite_zero.symm

private theorem row_eval {I : Type} [Fintype I] (s : G) (D : (I → G) → Prop)
    (F : Fintype (Row I s)) :
    (∑ r ∈ @Finset.univ _ F, if D r.val then (@Fintype.card _ F : ℝ)⁻¹ else 0) =
      rowMass s D := by
  let canonical : Fintype (Row I s) := by clear F; infer_instance
  have he : F = canonical := Subsingleton.elim _ _
  subst F
  rfl

/-- Factor an arbitrary simultaneous test on the different groups' lists. -/
theorem factor (s : G) (D : Tests Γ G) :
    (∑ r : Table Γ s, if ∀ A, D A (r A).val then
        ∏ A : GroupIndex Γ, (Fintype.card (Row (↥A.val) s) : ℝ)⁻¹ else 0) =
      ∏ A : GroupIndex Γ, rowMass s (D A) := by
  refine Eq.trans (simultaneous (J := GroupIndex Γ) (fun A => Row (↥A.val) s)
    (fun A => (Fintype.card (Row (↥A.val) s) : ℝ)⁻¹) (fun A r => D A r.val)) ?_
  refine prod_congr rfl fun A _ => ?_
  exact row_eval s (D A) (inferInstance : Fintype (Row (↥A.val) s))

theorem conditional (μ : Law (Outcome Γ S)) (h : μ.w = sampleWeight Γ p S)
    (s : G) (D : Tests Γ G) :
    jointMass μ s D = mass p S s * ∏ A : GroupIndex Γ, rowMass s (D A) := by
  rw [jointMass,Fintype.sum_sigma,mass,Finset.sum_mul]
  refine sum_congr rfl fun ω _ => ?_
  simp only [secret,h,sampleWeight]
  by_cases he : S ω = s
  · subst s
    rw [← factor Γ, Finset.mul_sum]
    exact sum_congr rfl fun r _ => by simp [mul_ite]
  · simp [he]

/-- Summing all values of the first component gives the marginal law. -/
theorem sum_joint {I W V : Type} [Fintype I] [Fintype W] (μ : Law I)
    (X : I → W) (Y : I → V) (y : V) :
    ∑ s, mass μ (pair X Y) (s,y) = mass μ Y y := by
  unfold mass
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : Y i = y <;> simp [pair,h]

omit [DecidableEq P] in
/-- Each row has total mass one, also when the smallest group has a single member. -/
theorem row_total (A : GroupIndex Γ) (s : G) :
    rowMass (I := ↥A.val) s (fun _ => True) = 1 := by
  obtain ⟨q⟩ := Groups.member A
  have := Rows.nonempty q s
  simp [rowMass]

omit [DecidableEq P] in
theorem all_events (s : G) :
    (∏ A : GroupIndex Γ, rowMass (I := ↥A.val) s (fun _ => True)) = 1 :=
  prod_eq_one fun A _ => row_total Γ A s

def extension : Law (Outcome Γ S) where
  w := sampleWeight Γ p S
  pos z := mul_nonneg (p.pos z.1) (prod_nonneg fun _ _ => by positivity)
  total := by
    rw [Fintype.sum_sigma,← p.total]
    refine sum_congr rfl fun ω _ => ?_
    have h := factor Γ (S ω) (fun _ _ => True)
    rw [all_events] at h
    simpa only [sampleWeight,← mul_sum,forall_true_iff,ite_true,mul_one] using
      congrArg (p.w ω * ·) h

theorem marginal (s : G) :
    mass (extension Γ p S) (secret Γ S) s = mass p S s := by
  have h := conditional Γ p S (extension Γ p S) rfl s (fun _ _ => True)
  rw [all_events,mul_one] at h
  simpa only [mass,jointMass,forall_true_iff,and_true] using h

theorem lift_pos (ω : Ω) (hω : 0 < p.w ω) :
    ∃ z : Outcome Γ S, 0 < (extension Γ p S).w z ∧ secret Γ S z = S ω := by
  have hr (A : GroupIndex Γ) : Nonempty (Row (↥A.val) (S ω)) :=
    Rows.nonempty (Classical.choice (Groups.member A)) _
  refine ⟨⟨ω,fun A => Classical.choice (hr A)⟩,mul_pos hω (prod_pos ?_),rfl⟩
  intro A _
  have := hr A
  dsimp only
  positivity

end

end Arche.Lessons.Astra.ProbSharingHardQuestions1.Sampling
