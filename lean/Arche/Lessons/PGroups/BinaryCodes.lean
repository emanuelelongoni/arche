import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.PGroups.BinaryCodes

abbrev Word (n : ℕ) := Fin n → ZMod 2

variable {n : ℕ}

def Closed (C : Set (Word n)) : Prop := ∀ u ∈ C, ∀ v ∈ C, u + v ∈ C

def IsSubgroup (C : Set (Word n)) : Prop :=
  ∃ H : AddSubgroup (Word n), (H : Set (Word n)) = C

def IsSubspace (C : Set (Word n)) : Prop :=
  ∃ W : Submodule (ZMod 2) (Word n), (W : Set (Word n)) = C

def IsLinearCode (C : Set (Word n)) : Prop := C.Nontrivial ∧ IsSubgroup C

variable {C : Set (Word n)}

/-- grp.pgroups.binary-code-closed-under-addition.proof-two-scalars · two-facts -/
lemma two_facts (v : Word n) : v + v = 0 ∧ -v = v ∧
    ∀ a : ZMod 2, (a = 0 ∧ a • v = 0) ∨ (a = 1 ∧ a • v = v) := by
  have letter : ∀ b : ZMod 2, b + b = 0 := by decide
  have self : v + v = 0 := funext fun i => letter (v i)
  refine ⟨self, neg_eq_of_add_eq_zero_right self, ?_⟩
  intro a
  rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) a with rfl | rfl
  · exact Or.inl ⟨rfl, zero_smul _ _⟩
  · exact Or.inr ⟨rfl, one_smul _ _⟩

/-- grp.pgroups.binary-code-closed-under-addition.proof-two-scalars · subgroup -/
lemma closed_gives_subgroup : C.Nonempty ∧ Closed C → IsSubgroup C := by
  rintro ⟨⟨c, hc⟩, add⟩
  have hz := add c hc c hc
  rw [(two_facts c).1] at hz
  exact ⟨{ carrier := C
           zero_mem' := hz
           add_mem' := fun {u v} hu hv => add u hu v hv
           neg_mem' := fun {v} hv => (two_facts v).2.1.symm ▸ hv }, rfl⟩

/-- grp.pgroups.binary-code-closed-under-addition.proof-two-scalars · combinations -/
lemma combination_is_sum (k : ℕ) (a : Fin k → ZMod 2) (v : Fin k → Word n) :
    ∑ i, a i • v i = ∑ i ∈ Finset.univ.filter (fun i => a i = 1), v i := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (two_facts (v i)).2.2 (a i) with ⟨h, e⟩ | ⟨h, e⟩
  · rw [e, ite_eq_right (by rw [h]; exact zero_ne_one)]
  · rw [e, ite_eq_left h]

/-- grp.pgroups.binary-code-closed-under-addition.proof-two-scalars · subspace -/
lemma subgroup_gives_subspace : IsSubgroup C → IsSubspace C := by
  intro h
  have combos (k : ℕ) (a : Fin k → ZMod 2) (v : Fin k → Word n)
      (hv : ∀ i, v i ∈ C) : ∑ i, a i • v i ∈ C := by
    obtain ⟨H, rfl⟩ := h
    rw [combination_is_sum]
    exact H.sum_mem fun i _ => hv i
  refine ⟨{ carrier := C
            zero_mem' := ?_
            add_mem' := ?_
            smul_mem' := ?_ }, rfl⟩
  swap
  · simpa using combos 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)
  · intro u v hu hv
    have mem : ∀ i : Fin 2, ![u, v] i ∈ C := by
      intro i
      fin_cases i
      · exact hu
      · exact hv
    simpa [Fin.sum_univ_two] using combos 2 (fun _ => 1) ![u, v] mem
  · intro a v hv
    simpa using combos 1 (fun _ => a) (fun _ => v) (fun _ => hv)

/-- grp.pgroups.binary-code-closed-under-addition.proof-two-scalars · back -/
lemma subspace_gives_closed : IsSubspace C → C.Nonempty ∧ Closed C := by
  rintro ⟨W, rfl⟩
  exact ⟨⟨0, W.zero_mem⟩, fun _ hu _ hv => W.add_mem hu hv⟩

/-- grp.pgroups.binary-code-closed-under-addition and
grp.pgroups.binary-code-closed-under-addition.proof-two-scalars · codes -/
theorem closed_iff_subgroup_iff_subspace (n : ℕ) :
    (∀ C : Set (Word n),
      ((C.Nonempty ∧ Closed C) ↔ IsSubgroup C) ∧ (IsSubgroup C ↔ IsSubspace C) ∧
      (C.Nontrivial → (IsLinearCode C ↔ Closed C))) ∧
    (Closed (∅ : Set (Word n)) ∧ ¬ (∅ : Set (Word n)).Nonempty ∧
      ¬ IsSubgroup (∅ : Set (Word n)) ∧ ¬ IsSubspace (∅ : Set (Word n))) ∧
    ((({0} : Set (Word n)).Nonempty ∧ Closed ({0} : Set (Word n))) ∧
      IsSubgroup ({0} : Set (Word n)) ∧ IsSubspace ({0} : Set (Word n)) ∧
      ¬ ({0} : Set (Word n)).Nontrivial) := by
  have cycle (S : Set (Word n)) :
      ((S.Nonempty ∧ Closed S) ↔ IsSubgroup S) ∧ (IsSubgroup S ↔ IsSubspace S) :=
    ⟨⟨closed_gives_subgroup, fun h => subspace_gives_closed (subgroup_gives_subspace h)⟩,
     ⟨subgroup_gives_subspace, fun h => closed_gives_subgroup (subspace_gives_closed h)⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro S
    obtain ⟨e, f⟩ := cycle S
    exact ⟨e, f, fun ht => ⟨fun h => (e.mpr h.2).2,
      fun hc => ⟨ht, e.mp ⟨ht.nonempty, hc⟩⟩⟩⟩
  · have hn : ¬ (∅ : Set (Word n)).Nonempty := by simp
    exact ⟨fun _ h => False.elim h, hn, fun h => hn (((cycle ∅).1.mpr h).1),
      fun h => hn (subspace_gives_closed h).1⟩
  · have z : ({0} : Set (Word n)).Nonempty ∧ Closed ({0} : Set (Word n)) := by
      refine ⟨⟨0, rfl⟩, ?_⟩
      simp [Closed]
    obtain ⟨e, f⟩ := cycle {0}
    exact ⟨z, e.mp z, f.mp (e.mp z), by simp [Set.Nontrivial]⟩

def M : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  !![0, 0, 0, 1, 1, 1, 1;
     0, 1, 1, 0, 0, 1, 1;
     1, 0, 1, 0, 1, 0, 1]

def H3 : Set (Word 7) := {v | M.mulVec v = 0}
def sent : Word 7 := ![1, 1, 0, 1, 0, 0, 1]
def received : Word 7 := ![1, 1, 1, 1, 0, 0, 1]
def flip (i : Fin 7) : Word 7 := Pi.single i 1

/-- grp.pgroups.eg-hamming-decode-1101001 · sent, linear, syndrome, position, recover.
Column numbers in the example are one greater than the corresponding Fin indices. -/
theorem decode_third_place :
    (∀ k : Fin 7, 4 * (M 0 k).val + 2 * (M 1 k).val + (M 2 k).val = k.val + 1) ∧
    sent ∈ H3 ∧
    (Closed H3 ∧ IsLinearCode H3) ∧
    (M.mulVec received = ![0, 1, 1] ∧
      4 * (M.mulVec received 0).val + 2 * (M.mulVec received 1).val +
        (M.mulVec received 2).val = 3) ∧
    (received = sent + flip 2 ∧ M.mulVec received = M.mulVec (flip 2) ∧
      M.mulVec (flip 2) = fun j => M j 2) ∧
    (received ∉ H3 ∧ (∀ i, received + flip i ∈ H3 → i = 2) ∧ received + flip 2 = sent ∧
      ∀ d ∈ H3, hammingDist d received ≤ 1 → d = sent) := by
  have columns : ∀ k : Fin 7,
      4 * (M 0 k).val + 2 * (M 1 k).val + (M 2 k).val = k.val + 1 := by decide
  have sent_mem : sent ∈ H3 := by
    have expansion : M.mulVec sent = M.col 0 + M.col 1 + M.col 3 + M.col 6 := by
      funext j
      fin_cases j <;> decide
    change M.mulVec sent = 0
    rw [expansion]
    funext j
    fin_cases j <;> decide
  have linear : Closed H3 ∧ IsLinearCode H3 := by
    have hc : Closed H3 := by
      intro u hu v hv
      change M.mulVec u = 0 at hu
      change M.mulVec v = 0 at hv
      change M.mulVec (u + v) = 0
      rw [Matrix.mulVec_add, hu, hv, zero_add]
    have ht : H3.Nontrivial := by
      refine ⟨0, M.mulVec_zero, sent, sent_mem, fun h => ?_⟩
      exact (show (0 : Word 7) 0 ≠ sent 0 by decide) (congrFun h 0)
    exact ⟨hc, (((closed_iff_subgroup_iff_subspace 7).1 H3).2.2 ht).mpr hc⟩
  have syndrome : M.mulVec received = ![0, 1, 1] ∧
      4 * (M.mulVec received 0).val + 2 * (M.mulVec received 1).val +
        (M.mulVec received 2).val = 3 := by
    have rows : M.mulVec received = ![0, 1, 1] := by
      funext j
      fin_cases j <;> decide
    exact ⟨rows, by rw [rows]; decide⟩
  have position : received = sent + flip 2 ∧ M.mulVec received = M.mulVec (flip 2) ∧
      M.mulVec (flip 2) = fun j => M j 2 := by
    have err : received = sent + flip 2 := by
      funext i
      fin_cases i <;> decide
    refine ⟨err, ?_, M.mulVec_single_one 2⟩
    change M.mulVec sent = 0 at sent_mem
    rw [err, Matrix.mulVec_add, sent_mem, zero_add]
  have recover : received ∉ H3 ∧ (∀ i, received + flip i ∈ H3 → i = 2) ∧
      received + flip 2 = sent ∧ ∀ d ∈ H3, hammingDist d received ≤ 1 → d = sent := by
    have bad : received ∉ H3 := by
      change M.mulVec received ≠ 0
      rw [syndrome.1]
      intro h
      exact (show (![0, 1, 1] : Word 3) 1 ≠ 0 by decide) (congrFun h 1)
    have unique (i : Fin 7) (hi : received + flip i ∈ H3) : i = 2 := by
      change M.mulVec (received + flip i) = 0 at hi
      rw [Matrix.mulVec_add] at hi
      have same : M.col i = M.col 2 := calc
        M.col i = M.mulVec (flip i) := (M.mulVec_single_one i).symm
        _ = -M.mulVec received := (neg_eq_of_add_eq_zero_right hi).symm
        _ = M.mulVec received := (two_facts _).2.1
        _ = M.col 2 := position.2.1.trans position.2.2
      have num := columns i
      change 4 * (M.col i 0).val + 2 * (M.col i 1).val + (M.col i 2).val = i.val + 1 at num
      rw [same] at num
      exact Fin.ext (Nat.succ.inj (num.symm.trans (columns 2)))
    have undo : received + flip 2 = sent := by
      rw [position.1, add_assoc, (two_facts (flip 2)).1, add_zero]
    refine ⟨bad, unique, undo, ?_⟩
    intro d hd dist
    by_cases eq : d = received
    · exact (bad (eq ▸ hd)).elim
    obtain ⟨i, hi⟩ := Function.ne_iff.mp eq
    have single : d = received + flip i := by
      funext j
      rw [Pi.add_apply, flip]
      by_cases ji : j = i
      · subst j
        rw [Pi.single_eq_same]
        exact (show ∀ x y : ZMod 2, x ≠ y → x = y + 1 by decide) _ _ hi
      rw [Pi.single_eq_of_ne ji, add_zero]
      by_contra hj
      unfold hammingDist at dist
      exact ji (Finset.card_le_one.mp dist j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
    rw [single] at hd
    rw [single, unique i hd, undo]
  exact ⟨columns, sent_mem, linear, syndrome, position, recover⟩

/-- grp.pgroups.binary-code-closed-under-addition.proof-two-scalars, step 6. -/
theorem smallest_codes :
    (∀ v : Word 0, v = 0) ∧ ∀ n : ℕ,
      {d | ∃ u ∈ ({0} : Set (Word n)), ∃ v ∈ ({0} : Set (Word n)),
        u ≠ v ∧ hammingDist u v = d} = ∅ := by
  refine ⟨fun _ => funext fun i => Fin.elim0 i, fun n => ?_⟩
  ext d
  simp

end Arche.Lessons.PGroups.BinaryCodes
