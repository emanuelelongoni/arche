import Mathlib.Tactic
import TauCeti.Algebra.Polynomial.Eval.Monotone
import TauCeti.Computability.ComplexityClasses
import TauCeti.Computability.TuringMachine.BitPrinter.Encoding
import Batteries.Tactic.OpenPrivate

/-!
# Loops of machines that carry a state

`TauCeti.BitPrinter` has programs for finite stack machines that print a word, but its loops
cannot change a state between two passes. Here such a loop is built: a finite family of words
is replaced again and again by a family of printed words, as long as a test on the first bit of
one of them succeeds. The number of steps is at most the number of passes times a polynomial in
the length of the longest word that occurs. The number of passes may be exponential.
-/

namespace Arche.Lessons.Complexity.Loops

open Function Polynomial Turing Turing.TM2 TauCeti TauCeti.Computability TauCeti.BitPrinter

abbrev Word := List Bool

variable {V U K : Type} [DecidableEq K]

abbrev Ev (c : Code K) (r : Option Bool) (S : K → Word) (t : ℕ) (r' : Option Bool)
    (S' : K → Word) : Prop :=
  Program.Eval c (((), r), S) t (((), r'), S')

/-- Run the programs of a list one after the other. -/
def seqs : List (Code K) → Code K
  | [] => .instruction .halt
  | c :: cs => .seq c (seqs cs)

omit [DecidableEq K] in
lemma ev_halt [DecidableEq K] (r : Option Bool) (S : K → Word) :
    Ev (K := K) (.instruction .halt) r S 1 r S := by
  simpa [Stmt.execute_def, stepAux] using
    Program.Eval.instruction (Γ := fun _ : K => Bool) (.halt) (((), r), S)

/-- Print a finite family of words, each on its own empty stack, from the same arguments. -/
lemma printAll (arg : V → K) (B : U → K) (hB : Injective B) (hAB : ∀ v u, arg v ≠ B u)
    (E : K → Prop) (hE : ∀ k, E k → ∀ u, B u ≠ k) (g : U → (V → Word) → Word) (c : U → Code K)
    (q n : ℕ)
    (hc : ∀ u S r, (∀ v, (S (arg v)).length ≤ n) → (∀ k, E k → S k = []) →
      ∃ t ≤ q, ∃ r', Ev (c u) r S t r'
        (update S (B u) ((g u (S ∘ arg)).reverse ++ S (B u))))
    (us : List U) (hus : us.Nodup) : ∀ S r, (∀ v, (S (arg v)).length ≤ n) →
      (∀ k, E k → S k = []) → (∀ u ∈ us, S (B u) = []) →
      ∃ t ≤ us.length * q + 1, ∃ r' S', Ev (seqs (us.map c)) r S t r' S' ∧
        (∀ u ∈ us, S' (B u) = (g u (S ∘ arg)).reverse) ∧
        ∀ k, (∀ u ∈ us, B u ≠ k) → S' k = S k := by
  induction us with
  | nil =>
    intro S r _ _ _
    exact ⟨1, by simp, r, S, ev_halt r S, by simp, fun _ _ => rfl⟩
  | cons u us ih =>
    intro S r hn hw hb
    obtain ⟨hu, hus⟩ := List.nodup_cons.mp hus
    obtain ⟨t, ht, r₁, h₁⟩ := hc u S r hn hw
    rw [hb u (by simp), List.append_nil] at h₁
    set T := update S (B u) (g u (S ∘ arg)).reverse with hT
    have hTa : T ∘ arg = S ∘ arg := by
      funext v
      exact update_of_ne (hAB v u) _ _
    have hTo : ∀ k, B u ≠ k → T k = S k := fun k hk => update_of_ne hk.symm _ _
    obtain ⟨t', ht', r₂, S', h₂, hs, ho⟩ := ih hus T r₁
      (fun v => by rw [hTo _ (hAB v u).symm]; exact hn v)
      (fun k hk => by rw [hTo _ (hE k hk u)]; exact hw k hk)
      (fun v hv => by
        rw [hTo _ (hB.ne (by rintro rfl; exact hu hv))]
        exact hb v (by simp [hv]))
    refine ⟨t' + t, ?_, r₂, S', .seq h₁ h₂, ?_, ?_⟩
    · rw [List.length_cons, add_mul, one_mul]; omega
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · rw [ho _ (fun w hw => hB.ne (by rintro rfl; exact hu hw)), hT, update_self]
      · rw [hs v hv, hTa]
    · intro k hk
      rw [ho k (fun w hw => hk w (by simp [hw])), hTo k (hk u (by simp))]

/-- Replace the words on the stacks `A u` by the words that stand in reverse on `B u`. -/
lemma moveAll (A B : U → K) (hA : Injective A) (hB : Injective B) (hAB : ∀ u v, A u ≠ B v)
    (m : ℕ) (us : List U) (hus : us.Nodup) : ∀ S r, (∀ u, (S (A u)).length ≤ m) →
      (∀ u, (S (B u)).length ≤ m) →
      ∃ t ≤ us.length * (6 * m + 4) + 1, ∃ r' S',
        Ev (seqs (us.map fun u => .seq (Program.clear (A u)) (Program.transfer (B u) (A u) false)))
          r S t r' S' ∧
        (∀ u ∈ us, S' (A u) = (S (B u)).reverse ∧ S' (B u) = []) ∧
        ∀ k, (∀ u ∈ us, A u ≠ k ∧ B u ≠ k) → S' k = S k := by
  induction us with
  | nil =>
    intro S r _ _
    exact ⟨1, by simp, r, S, ev_halt r S, by simp, fun _ _ => rfl⟩
  | cons u us ih =>
    intro S r ha hb
    obtain ⟨hu, hus⟩ := List.nodup_cons.mp hus
    obtain ⟨t₁, ht₁, h₁⟩ := Program.eval_clear (Γ := fun _ : K => Bool) (A u) () r S
    obtain ⟨t₂, ht₂, h₂⟩ := Program.eval_transfer (hAB u u) false () none (update S (A u) [])
    rw [update_of_ne (hAB u u).symm] at ht₂ h₂
    set T := update (update (update S (A u) []) (B u) []) (A u)
      ((S (B u)).reverse ++ update S (A u) [] (A u)) with hT
    have hTo : ∀ k, A u ≠ k → B u ≠ k → T k = S k := fun k h h' => by
      rw [hT, update_of_ne h.symm, update_of_ne h'.symm, update_of_ne h.symm]
    have hTA : T (A u) = (S (B u)).reverse := by simp [hT]
    have hTB : T (B u) = [] := by rw [hT, update_of_ne (hAB u u).symm, update_self]
    obtain ⟨t', ht', r₂, S', h₃, hs, ho⟩ := ih hus T none
      (fun v => by
        by_cases h : u = v
        · subst h; rw [hTA, List.length_reverse]; exact hb _
        · rw [hTo _ (hA.ne h) (hAB v u).symm]; exact ha v)
      (fun v => by
        by_cases h : u = v
        · subst h; rw [hTB]; simp
        · rw [hTo _ (hAB u v) (hB.ne h)]; exact hb v)
    refine ⟨t' + (t₂ + t₁), ?_, r₂, S', .seq (.seq h₁ h₂) h₃, ?_, ?_⟩
    · have := ha u
      have := hb u
      rw [List.length_cons, add_mul, one_mul]; omega
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · have hne : ∀ w ∈ us, w ≠ v := by rintro w hw rfl; exact hu hw
        exact ⟨(ho _ fun w hw => ⟨hA.ne (hne w hw), (hAB _ _).symm⟩).trans hTA,
          (ho _ fun w hw => ⟨hAB _ _, hB.ne (hne w hw)⟩).trans hTB⟩
      · have hne : u ≠ v := by rintro rfl; exact hu hv
        rw [(hs v hv).1, (hs v hv).2, hTo _ (hAB _ _) (hB.ne hne)]
        exact ⟨rfl, rfl⟩
    · intro k hk
      rw [ho k (fun w hw => hk w (by simp [hw])), hTo k (hk u (by simp)).1 (hk u (by simp)).2]

omit [DecidableEq K] in
/-- One polynomial bounds the time of a finite family of printers. -/
lemma family [Finite U] {g : U → (V → Word) → Word} (hg : ∀ u, IsPoly (g u)) :
    ∃ W : U → Type, (∀ u, Finite (W u)) ∧ ∃ q : Polynomial ℕ, ∀ u, ∀ (K : Type) [DecidableEq K]
      (l : Layout V (W u) K), ∃ c : Code K, ∀ S r n, (∀ v, (S (l.arg v)).length ≤ n) →
        (∀ w, S (l.work w) = []) → (g u (S ∘ l.arg)).length ≤ q.eval n ∧
          ∃ t ≤ q.eval n, ∃ r', Ev c r S t r'
            (update S l.out ((g u (S ∘ l.arg)).reverse ++ S l.out)) := by
  have := Fintype.ofFinite U
  choose W hW q h using fun u => isPoly_iff.mp (hg u)
  refine ⟨W, hW, ∑ u, q u, fun u K _ l => ?_⟩
  obtain ⟨c, hc⟩ := h u K l
  refine ⟨c, fun S r n hn hw => ?_⟩
  obtain ⟨h₁, t, ht, r', h₂⟩ := realizes_iff.mp hc S r n hn hw
  have hle : (q u).eval n ≤ (∑ u, q u).eval n := by
    rw [eval_finsetSum]
    exact Finset.single_le_sum (f := fun u => (q u).eval n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ u)
  exact ⟨h₁.trans hle, t, ht.trans hle, r', h₂⟩

/-- The loop. It runs while the first bit of the word at `u₀` passes the test. -/
lemma whileLoop [Finite U] {F : (U → Word) → U → Word} (hF : ∀ u, IsPoly fun Y => F Y u)
    (u₀ : U) (test : Option Bool → Bool) :
    ∃ W : Type, Finite W ∧ ∃ q : Polynomial ℕ, ∀ (K : Type) [DecidableEq K]
      (A B : U → K) (w : W → K), Injective A → Injective B → Injective w →
      (∀ u v, A u ≠ B v) → (∀ u v, A u ≠ w v) → (∀ u v, B u ≠ w v) →
      ∃ c : Code K, ∀ (N m : ℕ) (S : K → Word) (r : Option Bool),
        (∀ u, S (B u) = []) → (∀ v, S (w v) = []) →
        (∀ i < N, test (F^[i] (S ∘ A) u₀).head? = true) →
        test (F^[N] (S ∘ A) u₀).head? = false →
        (∀ i ≤ N, ∀ u, (F^[i] (S ∘ A) u).length ≤ m) →
        ∃ t ≤ (N + 1) * q.eval m, ∃ r' S', Ev c r S t r' S' ∧
          S' ∘ A = F^[N] (S ∘ A) ∧ ∀ k, (∀ u, A u ≠ k) → S' k = S k := by
  have := Fintype.ofFinite U
  obtain ⟨W, hW, q, hq⟩ := family (g := fun u Y => F Y u) hF
  let us := (Finset.univ : Finset U).toList
  have hus : us.Nodup := Finset.nodup_toList _
  have mem : ∀ u, u ∈ us := by simp [us]
  let L := us.length
  refine ⟨Σ u, W u, inferInstance, C L * q + C L * (6 * X + 4) + 5, ?_⟩
  intro K _ A B w hA hB hw hAB hAw hBw
  let lay (u : U) : Layout U (W u) K :=
    { arg := A, out := B u, work := ⟨fun x => w ⟨u, x⟩, fun x y h => by simpa using hw h⟩,
      arg_ne_out := fun v => hAB v u, work_ne_out := fun x => (hBw _ _).symm,
      arg_ne_work := fun _ _ => hAw _ _ }
  choose c hc using fun u => hq u K (lay u)
  let body : Code K := .seq (seqs (us.map c)) (seqs (us.map fun u =>
    .seq (Program.clear (A u)) (Program.transfer (B u) (A u) false)))
  let peek : Code K := .instruction (.peek (A u₀) (fun _ b => ((), b)) .halt)
  have hpeek (S : K → Word) (r) : Ev peek r S 1 (S (A u₀)).head? S := by
    simpa only [peek, Stmt.execute_def, stepAux] using
      Program.Eval.instruction (.peek (A u₀) (fun _ b => ((), b)) .halt) (((), r), S)
  have hbody (m : ℕ) (S : K → Word) (r) (hb : ∀ u, S (B u) = []) (hv : ∀ v, S (w v) = [])
      (h₀ : ∀ u, (S (A u)).length ≤ m) (h₁ : ∀ u, (F (S ∘ A) u).length ≤ m) :
      ∃ t ≤ L * q.eval m + L * (6 * m + 4) + 2, ∃ r' S', Ev body r S t r' S' ∧
        S' ∘ A = F (S ∘ A) ∧ ∀ k, (∀ u, A u ≠ k) → S' k = S k := by
    obtain ⟨t₁, ht₁, r₁, T, e₁, p₁, o₁⟩ := printAll A B hB hAB (fun k => ∃ v, w v = k)
      (by rintro _ ⟨v, rfl⟩ u; exact hBw _ _) (fun u Y => F Y u) c (q.eval m) m
      (fun u S r hn hE => (hc u S r m hn (fun x => hE _ ⟨_, rfl⟩)).2) us hus S r h₀
      (by rintro _ ⟨v, rfl⟩; exact hv v) (fun u _ => hb u)
    have hTA u : T (A u) = S (A u) := o₁ _ fun v _ => (hAB _ _).symm
    obtain ⟨t₂, ht₂, r₂, S', e₂, p₂, o₂⟩ := moveAll A B hA hB hAB m us hus T r₁
      (fun u => by rw [hTA]; exact h₀ u)
      (fun u => by rw [p₁ u (mem u), List.length_reverse]; exact h₁ u)
    refine ⟨t₂ + t₁, by simp only [L]; omega, r₂, S', .seq e₁ e₂, ?_, ?_⟩
    · funext u
      simp only [comp_apply, (p₂ u (mem u)).1, p₁ u (mem u), List.reverse_reverse]
    · intro k hk
      by_cases h : ∃ u, B u = k
      · obtain ⟨u, rfl⟩ := h
        rw [(p₂ u (mem u)).2, hb]
      · push Not at h
        rw [o₂ k (fun u _ => ⟨hk u, h u⟩), o₁ k (fun u _ => h u)]
  refine ⟨.seq peek (.while (fun s => test s.2) (.seq body peek)), ?_⟩
  have loop (m : ℕ) : ∀ (N : ℕ) (S : K → Word), (∀ u, S (B u) = []) → (∀ v, S (w v) = []) →
      (∀ i < N, test (F^[i] (S ∘ A) u₀).head? = true) →
      test (F^[N] (S ∘ A) u₀).head? = false →
      (∀ i ≤ N, ∀ u, (F^[i] (S ∘ A) u).length ≤ m) →
      ∃ t ≤ N * (L * q.eval m + L * (6 * m + 4) + 4) + 1, ∃ r' S',
        Ev (.while (fun s => test s.2) (.seq body peek)) (S (A u₀)).head? S t r' S' ∧
          S' ∘ A = F^[N] (S ∘ A) ∧ ∀ k, (∀ u, A u ≠ k) → S' k = S k := by
    intro N
    induction N with
    | zero =>
      intro S _ _ _ hs _
      exact ⟨1, by simp, _, S, .while_false hs, rfl, fun _ _ => rfl⟩
    | succ N ih =>
      intro S hb hv ht hs hm
      obtain ⟨t₁, ht₁, r₁, T, e₁, p₁, o₁⟩ := hbody m S (S (A u₀)).head? hb hv
        (fun u => hm 0 (by omega) u) (fun u => hm 1 (by omega) u)
      obtain ⟨t₂, ht₂, r₂, S', e₂, p₂, o₂⟩ := ih T
        (fun u => by rw [o₁ _ fun v => hAB _ _]; exact hb u)
        (fun v => by rw [o₁ _ fun u => hAw _ _]; exact hv v)
        (fun i hi => by rw [p₁]; exact ht (i + 1) (by omega))
        (by rw [p₁]; exact hs)
        (fun i hi => by rw [p₁]; exact hm (i + 1) (by omega))
      refine ⟨t₂ + ((1 + t₁) + 1), ?_, r₂, S',
        .while_true (ht 0 (by omega)) (.seq e₁ (hpeek T r₁)) e₂, ?_, ?_⟩
      · rw [add_mul, one_mul]; omega
      · rw [p₂, p₁]; rfl
      · intro k hk
        rw [o₂ k hk, o₁ k hk]
  intro N m S r hb hv ht hs hm
  obtain ⟨t, ht', r', S', e, p, o⟩ := loop m N S hb hv ht hs hm
  refine ⟨t + 1, ?_, r', S', .seq (hpeek S r) e, p, o⟩
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_ofNat]
  nlinarith

/-- A whole computation: print the first state, run the loop, print a word from the last state
and clear the stacks. The time is at most the number of passes times a polynomial in `m`, where
`m` bounds the arguments and the words of every state. -/
lemma loopRun [Finite U] {init : (V → Word) → U → Word} (hi : ∀ u, IsPoly fun X => init X u)
    {F : (U → Word) → U → Word} (hF : ∀ u, IsPoly fun Y => F Y u)
    (u₀ : U) (test : Option Bool → Bool) {g : (U → Word) → Word} (hg : IsPoly g) :
    ∃ W : Type, Finite W ∧ ∃ q : Polynomial ℕ, ∀ (K : Type) [DecidableEq K]
      (l : Layout V W K), ∃ c : Code K, ∀ (S : K → Word) (r : Option Bool) (N m : ℕ),
        (∀ v, (S (l.arg v)).length ≤ m) → (∀ x, S (l.work x) = []) →
        (∀ i < N, test (F^[i] (init (S ∘ l.arg)) u₀).head? = true) →
        test (F^[N] (init (S ∘ l.arg)) u₀).head? = false →
        (∀ i ≤ N, ∀ u, (F^[i] (init (S ∘ l.arg)) u).length ≤ m) →
        (g (F^[N] (init (S ∘ l.arg)))).length ≤ q.eval m ∧
        ∃ t ≤ (N + 1) * q.eval m, ∃ r', Ev c r S t r'
          (update S l.out ((g (F^[N] (init (S ∘ l.arg)))).reverse ++ S l.out)) := by
  have := Fintype.ofFinite U
  obtain ⟨W₁, hW₁, q₁, h₁⟩ := family (g := fun u X => init X u) hi
  obtain ⟨W₂, hW₂, q₂, h₂⟩ := whileLoop hF u₀ test
  obtain ⟨W₃, hW₃, q₃, h₃⟩ := isPoly_iff.mp hg
  let us := (Finset.univ : Finset U).toList
  have hus : us.Nodup := Finset.nodup_toList _
  have mem : ∀ u, u ∈ us := by simp [us]
  let L := us.length
  refine ⟨(U ⊕ U) ⊕ (Σ u, W₁ u) ⊕ W₂ ⊕ W₃, inferInstance,
    q₂ + C L * q₁ + q₃ + C 2 * (C L * (6 * X + 4)) + 3, ?_⟩
  intro K _ l
  let A (u : U) : K := l.work (.inl (.inl u))
  let B (u : U) : K := l.work (.inl (.inr u))
  let w₁ (x : Σ u, W₁ u) : K := l.work (.inr (.inl x))
  let w₂ (x : W₂) : K := l.work (.inr (.inr (.inl x)))
  let w₃ (x : W₃) : K := l.work (.inr (.inr (.inr x)))
  have ne {a b} (h : a ≠ b) : l.work a ≠ l.work b := l.work.injective.ne h
  have hA : Injective A := fun x y h => by simpa using l.work.injective h
  have hB : Injective B := fun x y h => by simpa using l.work.injective h
  let lay₁ (u : U) : Layout V (W₁ u) K :=
    { arg := l.arg, out := B u,
      work := ⟨fun x => w₁ ⟨u, x⟩, fun x y h => by simpa using l.work.injective h⟩,
      arg_ne_out := fun v => l.arg_ne_work _ _, work_ne_out := fun x => ne (by simp),
      arg_ne_work := fun _ _ => l.arg_ne_work _ _ }
  let lay₃ : Layout U W₃ K :=
    { arg := A, out := l.out,
      work := ⟨w₃, fun x y h => by simpa using l.work.injective h⟩,
      arg_ne_out := fun v => l.work_ne_out _, work_ne_out := fun x => l.work_ne_out _,
      arg_ne_work := fun _ _ => ne (by simp) }
  choose c₁ hc₁ using fun u => h₁ u K (lay₁ u)
  obtain ⟨c₂, hc₂⟩ := h₂ K A B w₂ hA hB (fun x y h => by simpa using l.work.injective h)
    (fun _ _ => ne (by simp)) (fun _ _ => ne (by simp)) (fun _ _ => ne (by simp))
  obtain ⟨c₃, hc₃⟩ := h₃ K lay₃
  let mv : Code K := seqs (us.map fun u =>
    .seq (Program.clear (A u)) (Program.transfer (B u) (A u) false))
  refine ⟨.seq (seqs (us.map c₁)) (.seq mv (.seq c₂ (.seq c₃ mv))), ?_⟩
  intro S r N m hn hw ht hs hm
  obtain ⟨t₁, ht₁, r₁, S₁, e₁, p₁, o₁⟩ := printAll l.arg B hB (fun _ _ => l.arg_ne_work _ _)
    (fun k => ∃ v, w₁ v = k) (by rintro _ ⟨v, rfl⟩ u; exact ne (by simp)) (fun u X => init X u) c₁
    (q₁.eval m) m (fun u S r hn hE => (hc₁ u S r m hn (fun x => hE _ ⟨_, rfl⟩)).2) us hus S r hn
    (by rintro _ ⟨v, rfl⟩; exact hw _) (fun u _ => hw _)
  have hSA u : S₁ (A u) = [] := (o₁ _ fun v _ => ne (by simp)).trans (hw _)
  obtain ⟨t₂, ht₂, r₂, S₂, e₂, p₂, o₂⟩ := moveAll A B hA hB (fun _ _ => ne (by simp)) m us hus S₁ r₁
    (fun u => by rw [hSA]; simp)
    (fun u => by rw [p₁ u (mem u), List.length_reverse]; exact hm 0 (by omega) u)
  have start : S₂ ∘ A = init (S ∘ l.arg) := by
    funext u
    simp only [comp_apply, (p₂ u (mem u)).1, p₁ u (mem u), List.reverse_reverse]
  have hS₂ k (h : ∀ u, A u ≠ k ∧ B u ≠ k) : S₂ k = S k := by
    rw [o₂ k (fun u _ => h u), o₁ k (fun u _ => (h u).2)]
  obtain ⟨t₃, ht₃, r₃, S₃, e₃, p₃, o₃⟩ := hc₂ N m S₂ r₂ (fun u => (p₂ u (mem u)).2)
    (fun v => (hS₂ _ fun u => ⟨ne (by simp), ne (by simp)⟩).trans (hw _))
    (by rw [start]; exact ht) (by rw [start]; exact hs) (by rw [start]; exact hm)
  rw [start] at p₃
  have hS₃ k (h : ∀ u, A u ≠ k ∧ B u ≠ k) : S₃ k = S k := by
    rw [o₃ k (fun u => (h u).1), hS₂ k h]
  have hB₃ u : S₃ (B u) = [] := (o₃ _ fun v => ne (by simp)).trans (p₂ u (mem u)).2
  obtain ⟨hlen, t₄, ht₄, r₄, e₄⟩ := realizes_iff.mp hc₃ S₃ r₃ m
    (fun u => by
      have : S₃ (A u) = F^[N] (init (S ∘ l.arg)) u := congrFun p₃ u
      change (S₃ (A u)).length ≤ m
      rw [this]
      exact hm N le_rfl u)
    (fun v => (hS₃ _ fun u => ⟨ne (by simp), ne (by simp)⟩).trans (hw _))
  have p₃' : S₃ ∘ lay₃.arg = F^[N] (init (S ∘ l.arg)) := p₃
  rw [p₃'] at hlen e₄
  have hout : S₃ l.out = S l.out :=
    hS₃ _ fun u => ⟨l.work_ne_out _, l.work_ne_out _⟩
  change Ev c₃ r₃ S₃ t₄ r₄ (update S₃ l.out (_ ++ S₃ l.out)) at e₄
  rw [hout] at e₄
  set y := (g (F^[N] (init (S ∘ l.arg)))).reverse ++ S l.out with hy
  have ha₄ u : update S₃ l.out y (A u) = S₃ (A u) := update_of_ne (l.work_ne_out _) _ _
  have hb₄ u : update S₃ l.out y (B u) = [] :=
    (update_of_ne (l.work_ne_out _) _ _).trans (hB₃ u)
  obtain ⟨t₅, ht₅, r₅, S₅, e₅, p₅, o₅⟩ := moveAll A B hA hB (fun _ _ => ne (by simp)) m us hus
    (update S₃ l.out y) r₄
    (fun u => by
      rw [ha₄]
      have : S₃ (A u) = F^[N] (init (S ∘ l.arg)) u := congrFun p₃ u
      rw [this]; exact hm N le_rfl u)
    (fun u => by rw [hb₄]; simp)
  have final : S₅ = update S l.out y := by
    funext k
    by_cases h : ∀ u, A u ≠ k ∧ B u ≠ k
    · rw [o₅ k (fun u _ => h u)]
      by_cases hk : k = l.out
      · subst hk; simp
      · rw [update_of_ne hk, update_of_ne hk, hS₃ k h]
    · push Not at h
      obtain ⟨u, hu⟩ := h
      by_cases hk : A u = k
      · subst hk
        rw [(p₅ u (mem u)).1, hb₄, update_of_ne (l.work_ne_out _), hw]; rfl
      · obtain rfl := hu hk
        rw [(p₅ u (mem u)).2, update_of_ne (l.work_ne_out _), hw]
  rw [final] at e₅
  refine ⟨?_, _, ?_, r₅, .seq e₁ (.seq e₂ (.seq e₃ (.seq e₄ e₅)))⟩
  · simp only [eval_add, eval_mul, eval_C, eval_X, eval_ofNat]
    exact hlen.trans (by omega)
  · simp only [eval_add, eval_mul, eval_C, eval_X, eval_ofNat]
    have : us.length = L := rfl
    rw [this] at ht₁ ht₂ ht₅
    generalize L * eval m q₁ = a at *
    generalize L * (6 * m + 4) = b at *
    nlinarith [Nat.zero_le (N * (a + eval m q₃ + 2 * b + 3))]

/-- A loop with polynomially many passes through words of polynomial length. -/
theorem isPoly_loop [Finite U] {init : (V → Word) → U → Word} (hi : ∀ u, IsPoly fun X => init X u)
    {F : (U → Word) → U → Word} (hF : ∀ u, IsPoly fun Y => F Y u)
    (u₀ : U) (test : Option Bool → Bool) {g : (U → Word) → Word} (hg : IsPoly g)
    (N : (V → Word) → ℕ) (p : Polynomial ℕ)
    (hN : ∀ X n, (∀ v, (X v).length ≤ n) → N X ≤ p.eval n)
    (ht : ∀ X, ∀ i < N X, test (F^[i] (init X) u₀).head? = true)
    (hs : ∀ X, test (F^[N X] (init X) u₀).head? = false)
    (hm : ∀ X n, (∀ v, (X v).length ≤ n) → ∀ i ≤ N X, ∀ u, (F^[i] (init X) u).length ≤ p.eval n) :
    IsPoly fun X => g (F^[N X] (init X)) := by
  obtain ⟨W, hW, q, h⟩ := loopRun hi hF u₀ test hg
  refine isPoly_iff.mpr ⟨W, hW, (p + 1) * q.comp (p + X), fun K _ l => ?_⟩
  obtain ⟨c, hc⟩ := h K l
  refine ⟨c, realizes_iff.mpr fun S r n hn hw => ?_⟩
  obtain ⟨h₁, t, h₂, r', h₃⟩ := hc S r (N (S ∘ l.arg)) (p.eval n + n)
    (fun v => (hn v).trans (Nat.le_add_left _ _)) hw (ht _) (hs _)
    (fun i hi u => (hm _ n hn i hi u).trans (Nat.le_add_right _ _))
  simp only [eval_mul, eval_add, eval_comp, eval_X, eval_one]
  exact ⟨h₁.trans (Nat.le_mul_of_pos_left _ (by omega)), t,
    h₂.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (hN _ n hn))), r', h₃⟩

end Arche.Lessons.Complexity.Loops
