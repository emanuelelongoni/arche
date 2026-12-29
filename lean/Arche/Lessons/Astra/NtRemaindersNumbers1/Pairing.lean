import Arche.Lessons.Astra.NtRemaindersNumbers1.Classify
import Arche.Lessons.Astra.NtRemaindersNumbers1.Cantor

namespace Arche.Lessons.Astra.NtRemaindersNumbers1.Pairing
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtRemaindersNumbers1.Shared
open Arche.Lessons.Astra.NtRemaindersNumbers1


open MvPolynomial
abbrev Poly := MvPolynomial (Fin 2) ℝ

def Written (P : Poly) : Prop :=
  ∃ A : Form, ∀ z : Fin 2 → ℝ, eval z P = A.val (z 0) (z 1)

theorem add {P Q : Poly} (h : Written P) (k : Written Q) : Written (P+Q) := by
  obtain ⟨A,u⟩ := h
  obtain ⟨B,v⟩ := k
  refine ⟨⟨A.a+B.a,A.b+B.b,A.c+B.c,A.d+B.d,A.e+B.e,A.f+B.f⟩,fun z => ?_⟩
  rw [map_add,u,v]
  dsimp only [Form.val,Form.Q,Form.L]
  ring

theorem mono (s : Fin 2 →₀ ℕ) (c : ℝ) (h : s 0 + s 1 ≤ 2) : Written (monomial s c) := by
  have E (z : Fin 2 → ℝ) :
      eval z (monomial s c) = c*((z 0)^(s 0)*(z 1)^(s 1)) := by
    rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
  have parts : (s 0 = 0 ∧ s 1 = 0) ∨ (s 0 = 1 ∧ s 1 = 0) ∨
      (s 0 = 0 ∧ s 1 = 1) ∨ (s 0 = 2 ∧ s 1 = 0) ∨
      (s 0 = 1 ∧ s 1 = 1) ∨ (s 0 = 0 ∧ s 1 = 2) := by omega
  rcases parts with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · exact ⟨⟨0,0,0,0,0,c⟩,fun z => by simp [E,u,v,Form.val,Form.Q,Form.L]⟩
  · exact ⟨⟨0,0,0,c,0,0⟩,fun z => by simp [E,u,v,Form.val,Form.Q,Form.L]⟩
  · exact ⟨⟨0,0,0,0,c,0⟩,fun z => by simp [E,u,v,Form.val,Form.Q,Form.L]⟩
  · exact ⟨⟨2*c,0,0,0,0,0⟩,fun z => by simp [E,u,v,Form.val,Form.Q,Form.L]; ring⟩
  · exact ⟨⟨0,c,0,0,0,0⟩,fun z => by simp [E,u,v,Form.val,Form.Q,Form.L]; ring⟩
  · exact ⟨⟨0,0,2*c,0,0,0⟩,fun z => by simp [E,u,v,Form.val,Form.Q,Form.L]; ring⟩

theorem write (P : Poly) (h : P.totalDegree ≤ 2) : Written P := by
  rw [P.as_sum]
  apply Finset.sum_induction _ Written (fun _ _ => add)
  · exact ⟨⟨0,0,0,0,0,0⟩,fun _ => by simp [Form.val,Form.Q,Form.L]⟩
  · intro s hs
    have le := (le_totalDegree hs).trans h
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at le
    exact mono _ _ le

/-- Bijection onto ℕ, including the requirement of natural values. -/
def Numbers (P : Poly) := ∃ g : Numbering, ∀ x y : ℕ,
  (g (x,y) : ℝ) = eval ![(x:ℝ),(y:ℝ)] P

def cantor (i : Fin 2) : Poly :=
  C (1/2 : ℝ) * (X 0 + X 1) * (X 0 + X 1 + 1) + X i

theorem at_point (i : Fin 2) (z : Fin 2 → ℝ) :
    eval z (cantor i) = (z 0 + z 1) * (z 0 + z 1 + 1) / 2 + z i := by
  simp [cantor]
  ring

theorem both : Numbers (cantor 0) ∧ Numbers (cantor 1) := by
  constructor
  · refine ⟨Cantor.pairing,fun x y => ?_⟩
    rw [at_point,Cantor.eval]
    rfl
  · refine ⟨(Equiv.prodComm _ _).trans Cantor.pairing,fun x y => ?_⟩
    rw [at_point,Equiv.trans_apply,Equiv.prodComm_apply, Prod.swap_prod_mk,Cantor.eval,
      add_comm (y:ℝ) (x:ℝ)]
    rfl

/-- nt.remainders.pairing.proof, the Fueter–Pólya theorem and its converse. -/
theorem certificate (P : MvPolynomial (Fin 2) ℝ) (degree : P.totalDegree ≤ 2) :
    Numbers P ↔ P = cantor 0 ∨ P = cantor 1 := by
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨A,hA⟩ := write P degree
    have fits : Fits A g := fun x y => (hg x y).trans (hA _)
    rcases Classify.classify fits with h|h
    · exact .inl (MvPolynomial.funext fun z => by rw [hA, h, at_point])
    · exact .inr (MvPolynomial.funext fun z => by rw [hA, h, at_point])
  · rintro (rfl|rfl)
    · exact both.1
    · exact both.2
end
end Arche.Lessons.Astra.NtRemaindersNumbers1.Pairing

