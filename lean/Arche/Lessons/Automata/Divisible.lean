import Mathlib

namespace Arche.Lessons.Automata.Divisible

abbrev Word := List (Fin 2)

def value (w : Word) : ℕ := w.foldl (fun n a => 2*n + a.val) 0

lemma digit (w : Word) (a : Fin 2) : value (w ++ [a]) = 2*value w + a.val := by
  simp [value]

lemma shift (u w : Word) : value (u ++ w) = 2^w.length * value u + value w := by
  induction w using List.reverseRecOn with
  | nil => simp [value]
  | append_singleton w a ih =>
    rw [← List.append_assoc, digit, ih, digit, List.length_append, List.length_singleton,
      pow_succ]
    ring

variable (m : ℕ) [NeZero m]

def machine : DFA (Fin 2) (Fin m) where
  start := 0
  step q a := ⟨(2*q.val + a.val) % m, Nat.mod_lt _ (NeZero.pos m)⟩
  accept := {0}

def lang : Language (Fin 2) := {w | m ∣ value w}

lemma correct : (machine m).accepts = lang m := by
  have inv (w : Word) : ((machine m).eval w).val = value w % m := by
    induction w using List.reverseRecOn with
    | nil => simp [value, DFA.eval, DFA.evalFrom_nil, machine]
    | append_singleton w a ih =>
      rw [DFA.eval_append_singleton, digit]
      change (2*((machine m).eval w).val + a.val) % m = _
      rw [ih]
      simp [Nat.add_mod, Nat.mul_mod]
  ext w
  change (machine m).eval w = 0 ↔ m ∣ value w
  rw [Fin.ext_iff, inv, Fin.val_zero, Nat.dvd_iff_mod_eq_zero]

lemma represent (k x : ℕ) (h : x < 2^k) : ∃ w : Word, w.length = k ∧ value w = x := by
  induction k generalizing x with
  | zero =>
    simp at h
    exact ⟨[],rfl,h.symm⟩
  | succ k ih =>
    rw [pow_succ] at h
    obtain ⟨w, hw, e⟩ := ih (x/2) (by omega)
    refine ⟨w ++ [⟨x%2,by omega⟩],by simp [hw],?_⟩
    rw [digit, e]
    exact (Nat.add_comm _ _).trans (Nat.mod_add_div x 2)

lemma separate (odd : Odd m) (u v : Word) (hne : ¬value u ≡ value v [MOD m]) :
    ∃ w : Word, u ++ w ∈ lang m ∧ v ++ w ∉ lang m := by
  let k := m
  have big : m ≤ 2^k := (Nat.lt_two_pow_self (n := m)).le
  let r := (2^k * value u) % m
  have hr : r < m := Nat.mod_lt _ (NeZero.pos m)
  obtain ⟨w,hw,ew⟩ := represent k ((m-r)%m) ((Nat.mod_lt _ (NeZero.pos m)).trans_le big)
  have ok : value (u ++ w) ≡ 0 [MOD m] := by
    rw [shift, hw, ew]
    apply Nat.ModEq.trans (b := r + (m-r))
    · exact (Nat.mod_modEq _ _).symm.add (Nat.mod_modEq _ _)
    rw [Nat.add_sub_of_le hr.le]
    exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  refine ⟨w,Nat.modEq_zero_iff_dvd.mp ok,fun bad => hne ?_⟩
  have eq := ok.trans (Nat.modEq_zero_iff_dvd.mpr bad).symm
  rw [shift, shift, hw] at eq
  exact Nat.ModEq.cancel_left_of_coprime
    ((Nat.coprime_two_left.mpr odd).symm.pow_right k)
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) eq)

/-- x.logic.automata.divisible.solution -/
theorem divisible (odd : Odd m) :
    (lang m).IsRegular ∧ (∃ M : DFA (Fin 2) (Fin m), M.accepts = lang m) ∧
    ∀ {Q : Type} [Fintype Q] (M : DFA (Fin 2) Q), M.accepts = lang m →
      m ≤ Fintype.card Q := by
  refine ⟨⟨Fin m,inferInstance,machine m,correct m⟩,⟨machine m,correct m⟩,?_⟩
  intro Q hQ M hM
  choose u _hu eu using fun i : Fin m =>
    represent m i.val (i.isLt.trans (Nat.lt_two_pow_self))
  have inj : Function.Injective (fun i => M.eval (u i)) := by
    intro i j eq
    by_contra ne
    have diff : ¬ value (u i) ≡ value (u j) [MOD m] := by
      unfold Nat.ModEq
      rw [eu, eu, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
      exact fun e => ne (Fin.ext e)
    obtain ⟨w,hw,hn⟩ := separate m odd _ _ diff
    rw [← hM,DFA.mem_accepts,DFA.eval,DFA.evalFrom_of_append] at hw hn
    change M.evalFrom M.start (u i) = M.evalFrom M.start (u j) at eq
    rw [eq] at hw
    exact hn hw
  simpa using Fintype.card_le_of_injective _ inj

end Arche.Lessons.Automata.Divisible
