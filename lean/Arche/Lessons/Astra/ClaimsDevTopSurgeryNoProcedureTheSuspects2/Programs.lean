import Mathlib

open Set

namespace Arche.Lessons.Astra.ClaimsDevTopSurgeryNoProcedureTheSuspects2.Programs

def halt (i : ℕ) : Prop :=
  (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code i) 0).Dom

private theorem halt_not_computable : ¬ ComputablePred halt := by
  classical
  intro h
  apply ComputablePred.halting_problem 0
  exact (h.decide.comp Primrec.encode.to_comp).computablePred.of_eq
    (fun c => by simp [halt, Denumerable.ofNat_encode])

noncomputable def family (i : ℕ) : Bool × ℕ := by
  classical
  exact (decide (halt i), i)

private theorem family_injective : Function.Injective family := by
  intro i j h
  exact congrArg Prod.snd h

private theorem prefix_computable (N : ℕ) :
    ComputablePred (fun d => ∃ i < N, family i = d) := by
  let xs := (List.range N).map family
  have h := (Primrec.eq (α := Bool × ℕ)).exists_mem_list.comp (Primrec.const xs) Primrec.id
  apply h.computablePred.of_eq
  intro d
  simp [xs, List.mem_map, List.mem_range]

private theorem test_bit (i : ℕ) : family i = (true, i) ↔ halt i := by
  classical
  simp [family]

theorem infinitely_many :
    Function.Injective family ∧
    (∀ i, ComputablePred (fun d => family i = d)) ∧
    (∀ N, ComputablePred (fun d => ∃ i < N, family i = d)) ∧
    (¬ ComputablePred (fun p : ℕ × (Bool × ℕ) => family p.1 = p.2)) ∧
    (¬ ComputablePred (fun d => ∃ i, family i = d)) := by
  classical
  refine ⟨family_injective, fun i => (Primrec.eq.comp (Primrec.const (family i)) Primrec.id).computablePred,
    prefix_computable, ?_, ?_⟩
  · intro h
    have hc : Primrec (fun i : ℕ => (i, (true, i))) :=
      Primrec.id.pair ((Primrec.const true).pair Primrec.id)
    exact halt_not_computable ((h.decide.comp hc.to_comp).computablePred.of_eq test_bit)
  · intro h
    have hc : Primrec (fun i : ℕ => (true, i)) := (Primrec.const true).pair Primrec.id
    apply halt_not_computable
    refine (h.decide.comp hc.to_comp).computablePred.of_eq ?_
    intro i
    constructor
    · rintro ⟨j, hj⟩
      have e : j = i := congrArg Prod.snd hj
      exact (test_bit i).mp (e ▸ hj)
    · intro hi
      exact ⟨i, (test_bit i).mpr hi⟩

end Arche.Lessons.Astra.ClaimsDevTopSurgeryNoProcedureTheSuspects2.Programs
