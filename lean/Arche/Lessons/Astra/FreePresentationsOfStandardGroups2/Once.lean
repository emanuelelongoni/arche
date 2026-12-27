import Arche.Lessons.Astra.FreePresentationsOfStandardGroups2.Shared

namespace Arche.Lessons.Astra.FreePresentationsOfStandardGroups2.Once
open Shared Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Symmetric

private lemma push {m i : ℕ} {u : List ℕ} (h : i < m) (hu : Low m u) : Low m (i::u) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|hj
  · exact h
  · exact hu j hj

private lemma append {m : ℕ} {u v : List ℕ} (hu : Low m u) (hv : Low m v) : Low m (u++v) :=
  fun j hj => (List.mem_append.mp hj).elim (hu j) (hv j)

private lemma inc {m : ℕ} {u : List ℕ} (hu : Low m u) : Low (m+1) u :=
  fun j hj => Nat.lt_succ_of_lt (hu j hj)

/-- Claim Q. Process the word from the right. Every new top letter either
stands alone or can be merged with the sole top letter already present. -/
theorem once {n m : ℕ} (hm : m < n) (w : List ℕ) (hw : Low (m+1) w) :
    (∃ u, Low m u ∧ val n w = val n u) ∨
    (∃ u v, Low m u ∧ Low m v ∧ val n w = val n u * s n m * val n v) := by
  induction w with
  | nil => exact .inl ⟨[],by simp [Low],rfl⟩
  | cons i w ih =>
    have hi := hw i (by simp)
    specialize ih (fun j hj => hw j (List.mem_cons_of_mem _ hj))
    rw [cons]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
    · rcases ih with ⟨u,hu,e⟩|⟨u,v,hu,hv,e⟩
      · exact .inl ⟨_,push h hu,by rw [e,cons]⟩
      · exact .inr ⟨_,_,push h hu,hv,by simp only [e,cons,mul_assoc]⟩
    rcases ih with ⟨u,hu,e⟩|⟨u,v,hu,hv,e⟩
    · exact .inr ⟨[],u,by simp [Low],hu,by simp [e]⟩
    rw [e,← mul_assoc,← mul_assoc]
    cases i with
    | zero =>
      have eu : u = [] := by
        cases u with
        | nil => rfl
        | cons j l => exact False.elim (Nat.not_lt_zero j (hu j (by simp)))
      exact .inl ⟨_,hv,by rw [eu,nil,mul_one,invol hm,one_mul]⟩
    | succ i =>
      rcases once (show i < n by omega) u hu with ⟨a,ha,ea⟩|⟨a,b,ha,hb,eab⟩
      · refine .inl ⟨_,append (inc ha) hv,?_⟩
        rw [ea,commute ha hm,mul_assoc (val n a),invol hm,mul_one,app]
      · have hs : Low (i+1) [i] := by simp [Low]
        refine .inr ⟨_,_,append (inc ha) hs,append (push (Nat.lt_succ_self i) (inc hb)) hv,?_⟩
        rw [eab,← mul_assoc,← mul_assoc,commute ha hm,
          mul_assoc _ (val n b),← commute hb hm]
        simp only [app,cons,nil,mul_one,mul_assoc]
        rw [← mul_assoc (s n (i+1)) (s n i),← mul_assoc _ (s n (i+1)),
          ← braid hm]
        simp only [mul_assoc]
termination_by m

end Arche.Lessons.Astra.FreePresentationsOfStandardGroups2.Once
