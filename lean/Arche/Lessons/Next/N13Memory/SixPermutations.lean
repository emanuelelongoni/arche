import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic
import Arche.Lessons.Automata.Divisible
import Arche.Lessons.Next.N13Memory.Syntactic

/-! The binary words divisible by three: their smallest monoid is the group of six permutations. -/

namespace Arche.Lessons.Next.N13Memory.SixPermutations

open Arche.Lessons.Automata Syntactic Equiv

/-- The binary words whose number is divisible by three. -/
abbrev D : Language (Fin 2) := Divisible.lang 3

/-- The automaton on the remainders `0, 1, 2`. -/
abbrev T : DFA (Fin 2) (Fin 3) := Divisible.machine 3

/-! ### It is the smallest one -/

lemma leads (x : Fin 3) (w : List (Fin 2)) :
    (T.evalFrom x w).val = (2 ^ w.length * x.val + Divisible.value w) % 3 := by
  induction w using List.reverseRecOn with
  | nil => simp [Divisible.value, Nat.mod_eq_of_lt x.isLt]
  | append_singleton w a ih =>
    rw [DFA.evalFrom_append_singleton, Divisible.digit, List.length_append,
      List.length_singleton, pow_succ]
    change (2 * (T.evalFrom x w).val + a.val) % 3 = _
    rw [ih, mul_right_comm]
    omega

lemma tests : (∀ x, T.evalFrom x [] = 0 ↔ x = 0) ∧ (∀ x, T.evalFrom x [1] = 0 ↔ x = 1) ∧
    ∀ x, T.evalFrom x [0, 1] = 0 ↔ x = 2 := by decide

lemma futures : Function.Injective T.acceptsFrom := by
  intro x y h
  have same (w : List (Fin 2)) : T.evalFrom x w = 0 ↔ T.evalFrom y w = 0 :=
    Set.ext_iff.mp h w
  have h0 := same []
  have h1 := same [1]
  have h2 := same [0, 1]
  rw [tests.1, tests.1] at h0
  rw [tests.2.1, tests.2.1] at h1
  rw [tests.2.2, tests.2.2] at h2
  clear same h
  revert x y
  decide

/-- Every state is reached, by the empty word, by `1` and by `10`. -/
lemma reached : Function.Surjective T.eval := by
  intro x
  fin_cases x
  · exact ⟨[], rfl⟩
  · exact ⟨[1], rfl⟩
  · exact ⟨[1, 0], rfl⟩

lemma smallest : Smallest T := by
  intro P _ E hE
  choose w hw using reached
  refine Fintype.card_le_of_injective (fun x => E.eval (w x)) fun x y h => futures ?_
  have := MyhillNerode.same E h
  rwa [hE, MyhillNerode.future, MyhillNerode.future, hw, hw] at this

/-! ### Six maps -/

/-- The two exchanges. -/
def letter (a : Fin 2) : Perm (Fin 3) := if a = 0 then swap 1 2 else swap 0 1

lemma letter_map (a : Fin 2) (x : Fin 3) : T.step x a = letter a x := by
  revert a x
  decide

/-- The permutation of a word, the first letter acting first. -/
def perm : FreeMonoid (Fin 2) →* (Perm (Fin 3))ᵐᵒᵖ :=
  FreeMonoid.lift fun a => MulOpposite.op (letter a)

lemma perm_map (w : List (Fin 2)) (x : Fin 3) :
    (perm (FreeMonoid.ofList w)).unop x = T.evalFrom x w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [FreeMonoid.ofList_cons, map_mul, DFA.evalFrom_cons, ← ih, letter_map]
    rfl

lemma products : ∀ p : Perm (Fin 3), p = 1 ∨ p = letter 0 ∨ p = letter 1 ∨
    p = letter 1 * letter 0 ∨ p = letter 0 * letter 1 ∨ p = letter 0 * (letter 1 * letter 0) := by
  decide

lemma perm_surj : Function.Surjective perm := by
  intro p
  rcases products p.unop with h | h | h | h | h | h
  · exact ⟨FreeMonoid.ofList [], MulOpposite.unop_injective h.symm⟩
  · exact ⟨FreeMonoid.ofList [0], MulOpposite.unop_injective h.symm⟩
  · exact ⟨FreeMonoid.ofList [1], MulOpposite.unop_injective h.symm⟩
  · exact ⟨FreeMonoid.ofList [0, 1], MulOpposite.unop_injective h.symm⟩
  · exact ⟨FreeMonoid.ofList [1, 0], MulOpposite.unop_injective h.symm⟩
  · exact ⟨FreeMonoid.ofList [0, 1, 0], MulOpposite.unop_injective h.symm⟩

lemma rel_iff (u v : List (Fin 2)) : Rel D u v ↔ ∀ x, T.evalFrom x u = T.evalFrom x v := by
  have h := step3 T smallest u v
  rwa [Divisible.correct] at h

lemma group : ∃ e : S D ≃* (Perm (Fin 3))ᵐᵒᵖ, ∀ w x, (e (cls D w)).unop x = T.evalFrom x w := by
  obtain ⟨e, he⟩ := isoOf D perm perm_surj fun u v => by
    rw [rel_iff, ← MulOpposite.unop_injective.eq_iff, Equiv.ext_iff]
    simp only [perm_map]
  exact ⟨e, fun w x => by rw [he, perm_map]⟩

/-! ### Two names of the number one -/

lemma front : [1] ++ [1] ∈ D ∧ [1] ++ [0, 1] ∉ D := by
  change 3 ∣ Divisible.value [1, 1] ∧ ¬ 3 ∣ Divisible.value [1, 0, 1]
  decide

/-- logic.finite.eg-six-permutations -/
theorem sixPermutations :
    -- it is the smallest one
    (T.accepts = D ∧
      (∀ x w, (T.evalFrom x w).val = (2 ^ w.length * x.val + Divisible.value w) % 3) ∧
      ((∀ x, T.evalFrom x [] = 0 ↔ x = 0) ∧ (∀ x, T.evalFrom x [1] = 0 ↔ x = 1) ∧
        ∀ x, T.evalFrom x [0, 1] = 0 ↔ x = 2) ∧
      Function.Injective T.acceptsFrom ∧ Smallest T) ∧
    -- six maps
    ((∀ x, T.step x 0 = swap 1 2 x) ∧ (∀ x, T.step x 1 = swap 0 1 x) ∧
      Submonoid.closure {swap 1 2, swap 0 1} = (⊤ : Submonoid (Perm (Fin 3))) ∧
      (∃ e : S D ≃* (Perm (Fin 3))ᵐᵒᵖ, ∀ w x, (e (cls D w)).unop x = T.evalFrom x w) ∧
      Nat.card (S D) = 6) ∧
    -- two names of the number one
    (Divisible.value [1] = 1 ∧ Divisible.value [0, 1] = 1 ∧ T.eval [1] = T.eval [0, 1] ∧
      (∀ x, T.evalFrom x [1] = swap 0 1 x) ∧
      (T.evalFrom 0 [0, 1] = 1 ∧ T.evalFrom 1 [0, 1] = 2 ∧ T.evalFrom 2 [0, 1] = 0) ∧
      cls D [1] ≠ cls D [0, 1] ∧
      Divisible.value [1, 1] = 3 ∧ [1, 1] ∈ D ∧
      Divisible.value [1, 0, 1] = 5 ∧ [1, 0, 1] ∉ D) := by
  refine ⟨⟨Divisible.correct 3, leads, tests, futures, smallest⟩,
    ⟨by decide, by decide, ?_, group, ?_⟩,
    rfl, rfl, rfl, by decide, by decide, ?_, rfl, front.1, rfl, front.2⟩
  · refine eq_top_iff.mpr fun p _ => ?_
    have h0 : letter 0 ∈ Submonoid.closure {swap (1 : Fin 3) 2, swap 0 1} :=
      Submonoid.subset_closure (Or.inl rfl)
    have h1 : letter 1 ∈ Submonoid.closure {swap (1 : Fin 3) 2, swap 0 1} :=
      Submonoid.subset_closure (Or.inr rfl)
    rcases products p with h | h | h | h | h | h <;> rw [h]
    · exact one_mem _
    · exact h0
    · exact h1
    · exact mul_mem h1 h0
    · exact mul_mem h0 h1
    · exact mul_mem h0 (mul_mem h1 h0)
  · obtain ⟨e, _⟩ := group
    rw [Nat.card_congr e.toEquiv, Nat.card_congr MulOpposite.opEquiv.symm,
      Nat.card_eq_fintype_card, Fintype.card_perm]
    rfl
  · intro h
    exact absurd ((rel_iff _ _).mp ((cls_eq D).mp h) 1) (by decide)

/-! ### The false claim -/

/-- The claim of logic.finite.false-interchange for all finite alphabets and languages. -/
def Claim : Prop :=
  ∀ (A Q : Type) [Fintype A] [Fintype Q] (L : Language A) (M : DFA A Q),
    M.accepts = L → Smallest M → ∀ u v, M.eval u = M.eval v →
      ∀ x y, x ++ u ++ y ∈ L ↔ x ++ v ++ y ∈ L

/-- logic.finite.false-interchange.witness -/
theorem witness :
    (T.accepts = D ∧ Smallest T ∧ T.eval [1] = 1 ∧ T.eval [0, 1] = 1 ∧
      Divisible.value ([1] ++ [1] ++ []) = 3 ∧ [1] ++ [1] ++ [] ∈ D ∧
      Divisible.value ([1] ++ [0, 1] ++ []) = 5 ∧ [1] ++ [0, 1] ++ [] ∉ D) ∧
    ¬ Claim ∧
    -- what is true
    ∀ (A Q : Type) [Fintype Q] (L : Language A) (M : DFA A Q), M.accepts = L → Smallest M →
      ∀ u v, (M.eval u = M.eval v → ∀ y, u ++ y ∈ L ↔ v ++ y ∈ L) ∧
        ((∀ x y, x ++ u ++ y ∈ L ↔ x ++ v ++ y ∈ L) ↔
          ∀ q, M.evalFrom q u = M.evalFrom q v) := by
  refine ⟨⟨Divisible.correct 3, smallest, rfl, rfl, rfl, front.1, rfl, front.2⟩, ?_, ?_⟩
  · intro claim
    have h := claim (Fin 2) (Fin 3) D T (Divisible.correct 3) smallest [1] [0, 1] rfl [1] []
    exact front.2 (h.mp front.1)
  · rintro A Q _ L M rfl hM u v
    exact ⟨fun h y => Set.ext_iff.mp (MyhillNerode.same M h) y, step3 M hM u v⟩

end Arche.Lessons.Next.N13Memory.SixPermutations
