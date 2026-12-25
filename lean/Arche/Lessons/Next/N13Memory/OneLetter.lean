import Mathlib.Computability.MyhillNerode
import Mathlib.Data.Set.Card
import Mathlib.Tactic

namespace Arche.Lessons.Next.N13Memory.OneLetter

/-- The language `L_S = {a^n : n ∈ S}` over an alphabet with one letter. -/
def lang (S : Set ℕ) : Language Unit := {w | ∃ n ∈ S, w = List.replicate n ()}

/-- Eventually periodic with the bound `N` and the period `d`. -/
def PeriodicFrom (S : Set ℕ) (N d : ℕ) : Prop := ∀ n ≥ N, (n ∈ S ↔ n + d ∈ S)

/-- Every word over one letter is a power of it. -/
lemma word (w : List Unit) : w = List.replicate w.length () :=
  List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩

lemma mem_lang (S : Set ℕ) (n : ℕ) : List.replicate n () ∈ lang S ↔ n ∈ S := by
  constructor
  · rintro ⟨m, hm, e⟩
    have := congrArg List.length e
    simp only [List.length_replicate] at this
    exact this ▸ hm
  · exact fun h => ⟨n, h, rfl⟩

/-- Step 1. The states `q_n = i · a^n` repeat, and from then on they go round. -/
lemma periodic_of_automaton {Q : Type*} [Finite Q] (M : DFA Unit Q) (S : Set ℕ)
    (h : M.accepts = lang S) : ∃ N d, 1 ≤ d ∧ PeriodicFrom S N d := by
  let q : ℕ → Q := fun n => M.eval (List.replicate n ())
  have next (n : ℕ) : q (n + 1) = M.step (q n) () := by
    simp only [q, List.replicate_succ', DFA.eval_append_singleton]
  have accept (n : ℕ) : n ∈ S ↔ q n ∈ M.accept := by
    rw [← mem_lang, ← h]; rfl
  obtain ⟨N, d, hd, e⟩ : ∃ N d, 1 ≤ d ∧ q N = q (N + d) := by
    obtain ⟨x, y, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite q
    rcases Nat.lt_or_gt_of_ne ne with l | l
    · exact ⟨x, y - x, by omega, by rw [Nat.add_sub_cancel' l.le]; exact e⟩
    · exact ⟨y, x - y, by omega, by rw [Nat.add_sub_cancel' l.le]; exact e.symm⟩
  have round (n : ℕ) (hn : N ≤ n) : q n = q (n + d) := by
    induction n, hn using Nat.le_induction with
    | base => exact e
    | succ n _ ih => rw [next, ih, ← next, Nat.add_right_comm]
  exact ⟨N, d, hd, fun n hn => by rw [accept, accept, round n hn]⟩

/-- Step 2. The tail `0, …, N-1` and the ring `N, …, N+d-1`. -/
def machine (S : Set ℕ) (N d : ℕ) (hd : 1 ≤ d) : DFA Unit (Fin (N + d)) where
  start := ⟨0, by omega⟩
  step j _ := if h : j.val + 1 < N + d then ⟨j.val + 1, h⟩ else ⟨N, by omega⟩
  accept := {j | j.val ∈ S}

/-- Where `a^n` leads: to `n` in front of the end of the first round, and otherwise
to the `j` in the ring for which `n - j` is a multiple of `d`. -/
lemma leads (S : Set ℕ) (N d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
    ∃ k, n = ((machine S N d hd).eval (List.replicate n ())).val + k * d ∧
      (n < N + d → k = 0) ∧
      (N + d ≤ n → N ≤ ((machine S N d hd).eval (List.replicate n ())).val) := by
  induction n with
  | zero => exact ⟨0, by simp [machine], fun _ => rfl, fun h => by omega⟩
  | succ n ih =>
    obtain ⟨k, e, small, large⟩ := ih
    rw [List.replicate_succ', DFA.eval_append_singleton]
    generalize (machine S N d hd).eval (List.replicate n ()) = j at *
    have hj := j.isLt
    by_cases h : j.val + 1 < N + d
    · have s : ((machine S N d hd).step j ()).val = j.val + 1 := by simp [machine, h]
      rw [s]
      refine ⟨k, by omega, fun l => small (by omega), fun l => ?_⟩
      by_cases g : N + d ≤ n
      · have := large g; omega
      · have := small (by omega); subst this; omega
    · have s : ((machine S N d hd).step j ()).val = N := by simp [machine, h]
      rw [s]
      refine ⟨k + 1, by rw [Nat.succ_mul]; omega, fun l => ?_, fun _ => le_rfl⟩
      have := small (by omega); subst this; omega

lemma machine_accepts (S : Set ℕ) (N d : ℕ) (hd : 1 ≤ d) (p : PeriodicFrom S N d) :
    (machine S N d hd).accepts = lang S := by
  have rounds (j k : ℕ) (hj : N ≤ j) : j ∈ S ↔ j + k * d ∈ S := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih, p _ (hj.trans (Nat.le_add_right _ _)), Nat.succ_mul, Nat.add_assoc]
  apply Language.ext
  intro w
  rw [word w, mem_lang, DFA.mem_accepts]
  generalize w.length = n
  obtain ⟨k, e, small, large⟩ := leads S N d hd n
  change ((machine S N d hd).eval (List.replicate n ())).val ∈ S ↔ n ∈ S
  generalize ((machine S N d hd).eval (List.replicate n ())).val = j at *
  by_cases h : n < N + d
  · have := small h; subst this; simp at e; rw [e]
  · rw [rounds j k (large (by omega)), ← e]

/-- The set of part (b). -/
def coins : Set ℕ := {n | ∃ x y z : ℕ, n = 6 * x + 10 * y + 15 * z}

lemma coins_large (n : ℕ) (h : 30 ≤ n) : n ∈ coins := by
  have : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases this with r | r | r | r | r | r
  · exact ⟨n / 6, 0, 0, by omega⟩
  · exact ⟨(n - 25) / 6, 1, 1, by omega⟩
  · exact ⟨(n - 20) / 6, 2, 0, by omega⟩
  · exact ⟨(n - 15) / 6, 0, 1, by omega⟩
  · exact ⟨(n - 10) / 6, 1, 0, by omega⟩
  · exact ⟨(n - 35) / 6, 2, 1, by omega⟩

/-- Subtract `0` or `15` from `29`: neither `29` nor `14` is of the form `6x + 10y`. -/
lemma coins_gap : 29 ∉ coins := by
  rintro ⟨x, y, z, e⟩
  have : z = 0 ∨ z = 1 := by omega
  rcases this with rfl | rfl
  · omega
  · have : y = 0 ∨ y = 1 := by omega
    rcases this with rfl | rfl <;> omega

/-- Step 3. There are exactly `31` languages `(a^n)⁻¹ L_S`. -/
lemma futures : (Set.range (lang coins).leftQuotient).ncard = 31 := by
  let F : ℕ → Language Unit := fun n => (lang coins).leftQuotient (List.replicate n ())
  have test (n k : ℕ) : List.replicate k () ∈ F n ↔ n + k ∈ coins := by
    rw [Language.mem_leftQuotient, List.replicate_append_replicate, mem_lang]
  have all (n : ℕ) (h : 30 ≤ n) : F n = F 30 := by
    apply Language.ext
    intro w
    rw [word w, test, test]
    exact iff_of_true (coins_large _ (by omega)) (coins_large _ (by omega))
  have differ (n m : ℕ) (l : n < m) (h : m ≤ 30) : F n ≠ F m := by
    intro e
    have : List.replicate (29 - n) () ∈ F n := by
      rw [e, test]; exact coins_large _ (by omega)
    rw [test, show n + (29 - n) = 29 by omega] at this
    exact coins_gap this
  have range : Set.range (lang coins).leftQuotient = F '' (Finset.range 31 : Set ℕ) := by
    ext K
    constructor
    · rintro ⟨w, rfl⟩
      by_cases h : w.length ≤ 30
      · exact ⟨w.length, by simp; omega, by simp only [F]; rw [← word w]⟩
      · refine ⟨30, by simp, ?_⟩
        rw [← all w.length (by omega)]
        simp only [F]; rw [← word w]
    · rintro ⟨n, -, rfl⟩
      exact ⟨_, rfl⟩
  rw [range, Set.InjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range]
  intro n hn m hm e
  simp only [Finset.coe_range, Set.mem_Iio] at hn hm
  rcases Nat.lt_trichotomy n m with l | l | l
  · exact (differ n m l (by omega) e).elim
  · exact l
  · exact (differ m n l (by omega) e.symm).elim

/-- x.logic.finite.one-letter.solution. (a) `L_S` is regular if and only if `S` is
eventually periodic, with an automaton of `N + d` states for the way back.
(b) There are `31` futures; `31` states suffice, and no automaton has fewer. -/
theorem solution :
    (∀ S : Set ℕ, (lang S).IsRegular ↔
      ∃ N d, 1 ≤ d ∧ ∀ n ≥ N, (n ∈ S ↔ n + d ∈ S)) ∧
    (∀ (S : Set ℕ) (N d : ℕ), 1 ≤ d → (∀ n ≥ N, (n ∈ S ↔ n + d ∈ S)) →
      ∃ M : DFA Unit (Fin (N + d)), M.accepts = lang S) ∧
    (Set.range (lang coins).leftQuotient).ncard = 31 ∧
    IsLeast {k | ∃ M : DFA Unit (Fin k), M.accepts = lang coins} 31 := by
  refine ⟨fun S => ⟨?_, ?_⟩, fun S N d hd p => ⟨_, machine_accepts S N d hd p⟩, futures, ?_, ?_⟩
  · rintro ⟨Q, _, M, h⟩
    exact periodic_of_automaton M S h
  · rintro ⟨N, d, hd, p⟩
    exact ⟨_, inferInstance, _, machine_accepts S N d hd p⟩
  · exact ⟨_, machine_accepts coins 30 1 le_rfl fun n hn =>
      iff_of_true (coins_large _ hn) (coins_large _ (by omega))⟩
  · rintro k ⟨M, h⟩
    have sub : Set.range (lang coins).leftQuotient ⊆ Set.range M.acceptsFrom := by
      rintro _ ⟨w, rfl⟩
      exact ⟨M.eval w, by rw [← h, Language.leftQuotient_accepts_apply]⟩
    calc 31 = _ := futures.symm
      _ ≤ (Set.range M.acceptsFrom).ncard := Set.ncard_le_ncard sub (Set.finite_range _)
      _ ≤ k := by
        rw [← Set.image_univ]
        exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])

end Arche.Lessons.Next.N13Memory.OneLetter
