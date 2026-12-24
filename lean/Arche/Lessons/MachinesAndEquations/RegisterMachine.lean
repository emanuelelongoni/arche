import Arche.Lessons.MachinesAndEquations.Shared
import Arche.Lessons.Undecidable.Listable

/-! Large register machines are built from small ones. -/
namespace Arche.Lessons.MachinesAndEquations.RegisterMachine
open Shared Function

/-! ### Step 1: joining programs -/

/-- Programs built by joining (`seq`) and by repeating: `loop j P` subtracts `1` from `R_j` and
runs `P` as long as `R_j > 0`. -/
inductive Build
  | skip
  | inc (j : ℕ)
  | seq (P Q : Build)
  | loop (j : ℕ) (P : Build)
open Build

/-- The program with the first line `p`. The jump back at the end of a loop adds `1` to a register
and subtracts it again. -/
def code : Build → ℕ → Prog
  | skip, _ => []
  | inc j, p => [.inc j (p + 1)]
  | seq P Q, p => code P p ++ code Q (p + (code P p).length)
  | loop j P, p => .dec j (p + 1) (p + (code P (p + 1)).length + 3) :: (code P (p + 1) ++
      [.inc j (p + (code P (p + 1)).length + 2), .dec j p (p + (code P (p + 1)).length + 3)])

/-- `Ends P s s'`: the program `P`, started with the contents `s`, ends with `s'`. -/
inductive Ends : Build → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  | skip s : Ends skip s s
  | inc j s : Ends (inc j) s (update s j (s j + 1))
  | seq {P Q s m s'} : Ends P s m → Ends Q m s' → Ends (seq P Q) s s'
  | stop {j P s} : s j = 0 → Ends (loop j P) s s
  | again {j P s m s'} : s j ≠ 0 → Ends P (update s j (s j - 1)) m → Ends (loop j P) m s' →
      Ends (loop j P) s s'

/-- The lines `d` stand in the program from the line `p` on. -/
def At (prog d : Prog) (p : ℕ) : Prop := ∀ i < d.length, prog[p + i]? = d[i]?

lemma At.left {prog c d : Prog} {p : ℕ} (h : At prog (c ++ d) p) : At prog c p := by
  intro i hi
  rw [h i (by simp; omega), List.getElem?_append_left hi]

lemma At.right {prog c d : Prog} {p : ℕ} (h : At prog (c ++ d) p) : At prog d (p + c.length) := by
  intro i hi
  rw [add_assoc, h _ (by simp; omega), List.getElem?_append_right (by omega)]
  simp

lemma At.head {prog c : Prog} {l : Line} {p : ℕ} (h : At prog (l :: c) p) :
    prog[p]? = some l ∧ At prog c (p + 1) := by
  refine ⟨by simpa using h 0 (by simp), fun i hi => ?_⟩
  have := h (i + 1) (by simpa using hi)
  rw [show p + (i + 1) = p + 1 + i by omega] at this
  simpa using this

lemma iter_add (prog : Prog) (t u : ℕ) (c : ℕ × (ℕ → ℕ)) :
    (next prog)^[t + u] c = (next prog)^[u] ((next prog)^[t] c) := by
  rw [add_comm, iterate_add_apply]

section
variable {prog : Prog}

lemma jump {j p q e : ℕ} (h : At prog [.inc j (q + 1), .dec j p e] q) (s : ℕ → ℕ) :
    (next prog)^[2] (q, s) = (p, s) := by
  have h1 := h.head.1
  have h2 := h.head.2.head.1
  simp [next, h1, h2]

/-- What the building ends with, the machine ends with. -/
lemma sound {P : Build} {s s' : ℕ → ℕ} (h : Ends P s s') : ∀ p, At prog (code P p) p →
    ∃ t, (next prog)^[t] (p, s) = (p + (code P p).length, s') := by
  induction h with
  | skip s => exact fun p _ => ⟨0, rfl⟩
  | inc j s => exact fun p hp => ⟨1, by simp [next, hp.head.1, code]⟩
  | seq _ _ ihP ihQ =>
    intro p hp
    obtain ⟨t, ht⟩ := ihP p hp.left
    obtain ⟨u, hu⟩ := ihQ _ hp.right
    exact ⟨t + u, by rw [iter_add, ht, hu]; simp [code, add_assoc]⟩
  | @stop j P s hs =>
    intro p hp
    exact ⟨1, by simp [next, hp.head.1, code, hs, add_assoc]⟩
  | @again j P s m s' hs _ _ ihP ihL =>
    intro p hp
    obtain ⟨t, ht⟩ := ihP (p + 1) hp.head.2.left
    obtain ⟨u, hu⟩ := ihL p hp
    refine ⟨1 + (t + (2 + u)), ?_⟩
    have h1 : (next prog)^[1] (p, s) = (p + 1, update s j (s j - 1)) := by
      simp [next, hp.head.1, hs]
    have hj := hp.head.2.right
    rw [show p + (code P (p + 1)).length + 2 = p + 1 + (code P (p + 1)).length + 1 by omega] at hj
    have h2 := jump hj m
    rw [iter_add, h1, iter_add, ht, iter_add, h2, hu]

/-- If the machine leaves the lines of a building, then the building ends. -/
lemma complete (P : Build) : ∀ t p s, At prog (code P p) p →
    ¬ (p ≤ ((next prog)^[t] (p, s)).1 ∧ ((next prog)^[t] (p, s)).1 < p + (code P p).length) →
    ∃ u ≤ t, ∃ s', Ends P s s' ∧ (next prog)^[u] (p, s) = (p + (code P p).length, s') := by
  induction P with
  | skip => exact fun t p s _ _ => ⟨0, by omega, s, .skip s, rfl⟩
  | inc j =>
    intro t p s hp ht
    cases t with
    | zero => simp [code] at ht
    | succ t => exact ⟨1, by omega, _, .inc j s, by simp [next, hp.head.1, code]⟩
  | seq P Q ihP ihQ =>
    intro t p s hp ht
    have e : (code (seq P Q) p).length =
        (code P p).length + (code Q (p + (code P p).length)).length := by simp [code]
    rw [e] at ht ⊢
    obtain ⟨u, hu, m, h1, h2⟩ := ihP t p s hp.left (by omega)
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hu
    rw [iter_add, h2] at ht
    obtain ⟨w, hw, s', h3, h4⟩ := ihQ v _ m hp.right (by omega)
    exact ⟨u + w, by omega, s', .seq h1 h3, by rw [iter_add, h2, h4, add_assoc]⟩
  | loop j P ihP =>
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
    intro p s hp ht
    have e : (code (loop j P) p).length = (code P (p + 1)).length + 3 := by simp [code]
    rw [e] at ht ⊢
    cases t with
    | zero => simp at ht
    | succ t =>
    by_cases hs : s j = 0
    · exact ⟨1, by omega, s, .stop hs, by simp [next, hp.head.1, hs, add_assoc]⟩
    have h1 : (next prog)^[1] (p, s) = (p + 1, update s j (s j - 1)) := by
      simp [next, hp.head.1, hs]
    rw [add_comm t 1, iter_add, h1] at ht
    obtain ⟨u, hu, m, h2, h3⟩ := ihP t _ (update s j (s j - 1)) hp.head.2.left (by omega)
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hu
    rw [iter_add, h3] at ht
    have hj := hp.head.2.right
    have hj' := hj
    rw [show p + (code P (p + 1)).length + 2 = p + 1 + (code P (p + 1)).length + 1 by omega] at hj'
    have h4 := jump hj' m
    obtain ⟨w, rfl⟩ : ∃ w, v = 2 + w := by
      apply Nat.exists_eq_add_of_le
      by_contra hv
      obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
      · simp at ht; omega
      · simp [next, hj.head.1] at ht; omega
    rw [iter_add, h4] at ht
    obtain ⟨x, hx, s', h5, h6⟩ := ih w (by omega) p m hp (by rw [e]; omega)
    refine ⟨1 + (u + (2 + x)), by omega, s', .again hs h2 h5, ?_⟩
    rw [iter_add, h1, iter_add, h3, iter_add, h4, h6, e]

end

lemma code_target (P : Build) (p : ℕ) : ∀ i ∈ code P p, match i with
    | .inc _ a => a ≤ p + (code P p).length
    | .dec _ a b => a ≤ p + (code P p).length ∧ b ≤ p + (code P p).length ∧ a ≠ b := by
  induction P generalizing p with
  | skip => simp [code]
  | inc j => simp [code]
  | seq P Q ihP ihQ =>
    intro i hi
    have e : (code (seq P Q) p).length =
        (code P p).length + (code Q (p + (code P p).length)).length := by simp [code]
    rw [e]
    rcases List.mem_append.mp hi with hi | hi
    · have := ihP p i hi
      cases i <;> simp only at this ⊢ <;> omega
    · have := ihQ _ i hi
      cases i <;> simp only at this ⊢ <;> omega
  | loop j P ih =>
    intro i hi
    have e : (code (loop j P) p).length = (code P (p + 1)).length + 3 := by simp [code]
    rw [e]
    simp only [code, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | hi | rfl | rfl
    · simp only; omega
    · have := ih _ i hi
      cases i <;> simp only at this ⊢ <;> omega
    · simp only; omega
    · simp only; omega

/-- A building is a register machine. It stops exactly if the building ends, and with the same
contents. -/
lemma machine (P : Build) (n : ℕ) : ∃ k, n ≤ k ∧ Machine k (code P 0) ∧
    ∀ s, (Stops (code P 0) s ↔ ∃ s', Ends P s s') ∧
      ∀ t, (run (code P 0) s t).1 = (code P 0).length → Ends P s (run (code P 0) s t).2 := by
  obtain ⟨m, hm⟩ : ∃ m, ∀ i ∈ code P 0, (match i with | .inc j _ => j | .dec j _ _ => j) ≤ m := by
    obtain ⟨m, hm⟩ := (((code P 0).map fun i => match i with
      | .inc j _ => j | .dec j _ _ => j).toFinset : Finset ℕ).bddAbove
    exact ⟨m, fun i hi => hm (by simpa using ⟨i, hi, rfl⟩)⟩
  have here : At (code P 0) (code P 0) 0 := fun i _ => by simp
  refine ⟨max n (m + 1), le_max_left _ _, ?_, fun s => ?_⟩
  · intro i hi
    have a := hm i hi
    have b := code_target P 0 i hi
    cases i <;> simp only at a b ⊢ <;> omega
  have key : ∀ t, (run (code P 0) s t).1 = (code P 0).length →
      Ends P s (run (code P 0) s t).2 := by
    intro t ht
    obtain ⟨u, hu, s', h1, h2⟩ := complete P t 0 s here (by
      change ¬ (0 ≤ (run (code P 0) s t).1 ∧ (run (code P 0) s t).1 < _); omega)
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hu
    have fix : ∀ v, (next (code P 0))^[v] (0 + (code P 0).length, s') =
        (0 + (code P 0).length, s') := by
      intro v
      induction v with
      | zero => rfl
      | succ v ih => rw [iterate_succ_apply', ih]; simp [next]
    rw [run, iter_add, h2, fix]
    exact h1
  refine ⟨⟨fun ⟨t, ht⟩ => ⟨_, key t ht⟩, ?_⟩, key⟩
  rintro ⟨s', h⟩
  obtain ⟨t, ht⟩ := sound h 0 here
  exact ⟨t, by rw [run, ht]; simp⟩

/-! ### Step 1: clearing and copying -/

lemma ends_skip {s s' : ℕ → ℕ} : Ends skip s s' ↔ s' = s :=
  ⟨by rintro ⟨⟩; rfl, by rintro rfl; exact .skip _⟩
lemma ends_inc {j : ℕ} {s s' : ℕ → ℕ} : Ends (inc j) s s' ↔ s' = update s j (s j + 1) :=
  ⟨by rintro ⟨⟩; rfl, by rintro rfl; exact .inc _ _⟩
lemma ends_seq {P Q : Build} {s s' : ℕ → ℕ} :
    Ends (seq P Q) s s' ↔ ∃ m, Ends P s m ∧ Ends Q m s' :=
  ⟨by rintro ⟨⟩; exact ⟨_, by assumption, by assumption⟩, fun ⟨_, h, k⟩ => .seq h k⟩
lemma ends_loop {j : ℕ} {P : Build} {s s' : ℕ → ℕ} : Ends (loop j P) s s' ↔
    (s j = 0 ∧ s' = s) ∨
      (s j ≠ 0 ∧ ∃ m, Ends P (update s j (s j - 1)) m ∧ Ends (loop j P) m s') := by
  constructor
  · intro h
    cases h with
    | stop h => exact .inl ⟨h, rfl⟩
    | again h k l => exact .inr ⟨h, _, k, l⟩
  · rintro (⟨h, rfl⟩ | ⟨h, m, k, l⟩)
    exacts [.stop h, .again h k l]

def clear (j : ℕ) : Build := loop j skip

lemma ends_clear {j : ℕ} {s s' : ℕ → ℕ} : Ends (clear j) s s' ↔ s' = update s j 0 := by
  induction hn : s j generalizing s with
  | zero =>
    have : update s j 0 = s := by rw [← hn, update_eq_self]
    rw [clear, ends_loop]; simp [hn, this]
  | succ n ih =>
    rw [clear, ends_loop]
    simp only [hn, ends_skip, Nat.succ_ne_zero, false_and, false_or, ne_eq, not_false_eq_true,
      true_and, exists_eq_left, Nat.add_sub_cancel]
    exact (ih (s := update s j n) (by simp)).trans (by simp)

/-- Copy `R_i` to `R_j` with the help of the empty register `H`. -/
def copy (i j H : ℕ) : Build :=
  if i = j then skip else
    seq (clear j) (seq (loop i (seq (inc j) (inc H))) (loop H (inc i)))

lemma ends_copy {i j H : ℕ} (hi : H ≠ i) (hj : H ≠ j) {s s' : ℕ → ℕ} (h : s H = 0) :
    Ends (copy i j H) s s' ↔ s' = update s j (s i) := by
  unfold copy
  split
  · next e => subst e; rw [ends_skip, update_eq_self]
  next ne =>
  have l1 : ∀ n (s s' : ℕ → ℕ), s i = n → (Ends (loop i (seq (inc j) (inc H))) s s' ↔
      s' = update (update (update s i 0) j (s j + n)) H (s H + n)) := by
    intro n
    induction n with
    | zero =>
      intro s s' hs
      have : update s i 0 = s := by rw [← hs, update_eq_self]
      rw [ends_loop]; simp [hs, this]
    | succ n ih =>
      intro s s' hs
      rw [ends_loop]
      simp only [hs, ends_seq, ends_inc, Nat.succ_ne_zero, false_and, false_or, ne_eq,
        not_false_eq_true, true_and, exists_eq_left, Nat.add_sub_cancel]
      rw [ih _ _ (by simp [ne, hi.symm])]
      apply Eq.congr_right
      funext r
      simp only [update_apply]
      split_ifs <;> omega
  have l2 : ∀ n (s s' : ℕ → ℕ), s H = n → (Ends (loop H (inc i)) s s' ↔
      s' = update (update s H 0) i (s i + n)) := by
    intro n
    induction n with
    | zero =>
      intro s s' hs
      have : update s H 0 = s := by rw [← hs, update_eq_self]
      rw [ends_loop]; simp [hs, this]
    | succ n ih =>
      intro s s' hs
      rw [ends_loop]
      simp only [hs, ends_inc, Nat.succ_ne_zero, false_and, false_or, ne_eq,
        not_false_eq_true, true_and, exists_eq_left, Nat.add_sub_cancel]
      rw [ih _ _ (by simp [hi])]
      apply Eq.congr_right
      funext r
      simp only [update_apply]
      split_ifs <;> omega
  simp only [ends_seq, ends_clear, exists_eq_left]
  simp only [l1 _ _ _ rfl, exists_eq_left]
  rw [l2 _ _ _ rfl]
  apply Eq.congr_right
  funext r
  simp only [update_apply]
  split_ifs <;> simp_all

/-! ### Steps 2 and 3: the constructions of computable functions -/

/-- logic.diagonal.computable. The computable partial functions. In a primitive recursion and in a
search the running number is the first argument. -/
inductive Comp : ∀ {n : ℕ}, ((Fin n → ℕ) →. ℕ) → Prop
  | zero {n} : Comp fun _ : Fin n → ℕ => Part.some 0
  | succ : Comp fun x : Fin 1 → ℕ => Part.some (x 0 + 1)
  | proj {n} (i : Fin n) : Comp fun x : Fin n → ℕ => Part.some (x i)
  | comp {m n} {g : (Fin m → ℕ) →. ℕ} {h : Fin m → (Fin n → ℕ) →. ℕ} : Comp g →
      (∀ i, Comp (h i)) → Comp fun x => ⟨∃ d : ∀ i, (h i x).Dom, (g fun i => (h i x).get (d i)).Dom,
        fun d => (g fun i => (h i x).get (d.1 i)).get d.2⟩
  | prec {n} {g : (Fin n → ℕ) →. ℕ} {h : (Fin (n + 2) → ℕ) →. ℕ} : Comp g → Comp h →
      Comp fun x : Fin (n + 1) → ℕ => Nat.rec (motive := fun _ => Part ℕ) (g (Fin.tail x))
        (fun i u => u.bind fun u => h (Fin.cons i (Fin.cons u (Fin.tail x)))) (x 0)
  | search {n} {g : (Fin (n + 1) → ℕ) →. ℕ} : Comp g →
      Comp fun x : Fin n → ℕ => Nat.rfind fun i => (g (Fin.cons i x)).map fun y => decide (y = 0)

/-- A clean program for `f`: it reads its arguments in any given registers, writes the result
into any given register, and leaves all others as they were. The registers from `N` on are
empty and may be used on the way. -/
def Clean {n : ℕ} (f : (Fin n → ℕ) →. ℕ) : Prop :=
  ∀ (arg : Fin n → ℕ) (out N : ℕ), (∀ i, arg i < N) → out < N →
    ∃ P, ∀ s : ℕ → ℕ, (∀ r ≥ N, s r = 0) →
      ∀ s', Ends P s s' ↔ ∃ y ∈ f fun i => s (arg i), s' = update s out y

lemma clean_zero {n : ℕ} : Clean fun _ : Fin n → ℕ => Part.some 0 := fun _ out _ _ _ =>
  ⟨clear out, fun s _ s' => by simp [ends_clear]⟩

lemma clean_proj {n : ℕ} (i : Fin n) : Clean fun x : Fin n → ℕ => Part.some (x i) :=
  fun arg out N ha ho => ⟨copy (arg i) out N, fun s hs s' => by
    rw [ends_copy (ha i).ne' ho.ne' (hs N le_rfl)]; simp⟩

lemma clean_succ : Clean fun x : Fin 1 → ℕ => Part.some (x 0 + 1) :=
  fun arg out N ha ho => ⟨seq (copy (arg 0) out N) (inc out), fun s hs s' => by
    simp [ends_seq, ends_inc, ends_copy (ha 0).ne' ho.ne' (hs N le_rfl)]⟩

/-- Compute the values one after the other into the registers `N, …, N + m - 1`. -/
lemma several {m n : ℕ} {h : Fin m → (Fin n → ℕ) →. ℕ} (hh : ∀ i, Clean (h i))
    (arg : Fin n → ℕ) (N : ℕ) (ha : ∀ i, arg i < N) (l : ℕ) (hl : l ≤ m) :
    ∃ P, ∀ s : ℕ → ℕ, (∀ r ≥ N, s r = 0) → ∀ s', Ends P s s' ↔
      ∃ y : Fin m → ℕ, (∀ i, i.val < l → y i ∈ h i fun i => s (arg i)) ∧
        s' = fun r => if hr : N ≤ r ∧ r < N + l then y ⟨r - N, by omega⟩ else s r := by
  induction l with
  | zero =>
    refine ⟨skip, fun s _ s' => ?_⟩
    rw [ends_skip]
    constructor
    · rintro rfl
      exact ⟨0, by simp, by funext r; rw [dite_eq_right (by omega)]⟩
    · rintro ⟨y, -, rfl⟩
      funext r; rw [dite_eq_right (by omega)]
  | succ l ih =>
    obtain ⟨P, hP⟩ := ih (by omega)
    obtain ⟨Q, hQ⟩ := hh ⟨l, by omega⟩ arg (N + l) (N + m)
      (fun i => (ha i).trans_le (by omega)) (by omega)
    refine ⟨seq P Q, fun s hs s' => ?_⟩
    rw [ends_seq]
    have read : ∀ y : Fin m → ℕ, (fun i => (fun r => if hr : N ≤ r ∧ r < N + l then
        y ⟨r - N, by omega⟩ else s r) (arg i)) = fun i => s (arg i) := by
      intro y; funext i
      have := ha i
      exact dite_eq_right (by omega)
    have low : ∀ y : Fin m → ℕ, ∀ r ≥ N + m, (fun r => if hr : N ≤ r ∧ r < N + l then
        y ⟨r - N, by omega⟩ else s r) r = 0 := by
      intro y r hr
      exact (dite_eq_right (by omega)).trans (hs r (by omega))
    constructor
    · rintro ⟨_, h1, h2⟩
      obtain ⟨y, hy, rfl⟩ := (hP s hs _).mp h1
      obtain ⟨z, hz, rfl⟩ := (hQ _ (low y) _).mp h2
      rw [read] at hz
      refine ⟨update y ⟨l, by omega⟩ z, fun i hi => ?_, ?_⟩
      · by_cases e : i = ⟨l, by omega⟩
        · rw [e]; simpa using hz
        · rw [update_of_ne e]
          exact hy i (by have : i.val ≠ l := fun h => e (Fin.ext h); omega)
      · funext r
        simp only [update_apply]
        by_cases e : r = N + l
        · subst e
          rw [ite_eq_left rfl, dite_eq_left (by omega), ite_eq_left (Fin.ext (by simp))]
        · rw [ite_eq_right e]
          by_cases e' : N ≤ r ∧ r < N + l
          · rw [dite_eq_left e', dite_eq_left (by omega), ite_eq_right]
            simp only [Fin.mk.injEq]; omega
          · rw [dite_eq_right e', dite_eq_right (by omega)]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨_, (hP s hs _).mpr ⟨y, fun i hi => hy i (by omega), rfl⟩,
        (hQ _ (low y) _).mpr ⟨y ⟨l, by omega⟩, ?_, ?_⟩⟩
      · rw [read]; exact hy _ (by simp)
      · funext r
        simp only [update_apply]
        by_cases e : r = N + l
        · subst e; rw [ite_eq_left rfl, dite_eq_left (by omega)]; simp
        · rw [ite_eq_right e]
          by_cases e' : N ≤ r ∧ r < N + l
          · rw [dite_eq_left e', dite_eq_left (by omega)]
          · rw [dite_eq_right e', dite_eq_right (by omega)]

lemma clear_block (N m : ℕ) : ∃ P, ∀ s s' : ℕ → ℕ, Ends P s s' ↔
    s' = fun r => if N ≤ r ∧ r < N + m then 0 else s r := by
  induction m with
  | zero =>
    refine ⟨skip, fun s s' => ?_⟩
    rw [ends_skip]
    apply Eq.congr_right
    funext r; rw [ite_eq_right (by omega)]
  | succ m ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨seq P (clear (N + m)), fun s s' => ?_⟩
    simp only [ends_seq, hP, exists_eq_left, ends_clear]
    apply Eq.congr_right
    funext r
    simp only [update_apply]
    split_ifs <;> first | rfl | omega

/-- Step 2, composition. -/
lemma clean_comp {m n : ℕ} {g : (Fin m → ℕ) →. ℕ} {h : Fin m → (Fin n → ℕ) →. ℕ} (hg : Clean g)
    (hh : ∀ i, Clean (h i)) : Clean fun x =>
      ⟨∃ d : ∀ i, (h i x).Dom, (g fun i => (h i x).get (d i)).Dom,
        fun d => (g fun i => (h i x).get (d.1 i)).get d.2⟩ := by
  intro arg out N ha ho
  obtain ⟨P, hP⟩ := several hh arg N ha m le_rfl
  obtain ⟨Q, hQ⟩ := hg (fun i => N + i) out (N + m) (by simp) (by omega)
  obtain ⟨C, hC⟩ := clear_block N m
  refine ⟨seq P (seq Q C), fun s hs s' => ?_⟩
  have read : ∀ y : Fin m → ℕ, (fun i : Fin m => (fun r => if hr : N ≤ r ∧ r < N + m then
      y ⟨r - N, by omega⟩ else s r) (N + i)) = y := by
    intro y; funext i
    exact (dite_eq_left (by omega)).trans (by simp)
  have low : ∀ y : Fin m → ℕ, ∀ r ≥ N + m, (fun r => if hr : N ≤ r ∧ r < N + m then
      y ⟨r - N, by omega⟩ else s r) r = 0 := by
    intro y r hr
    exact (dite_eq_right (by omega)).trans (hs r (by omega))
  have fin : ∀ (y : Fin m → ℕ) z, (fun r => if N ≤ r ∧ r < N + m then 0 else
      update (fun r => if hr : N ≤ r ∧ r < N + m then y ⟨r - N, by omega⟩ else s r) out z r) =
        update s out z := by
    intro y z; funext r
    simp only [update_apply]
    by_cases e : N ≤ r ∧ r < N + m
    · rw [ite_eq_left e, ite_eq_right (by omega), hs r e.1]
    · rw [ite_eq_right e, dite_eq_right e]
  simp only [ends_seq, hC]
  constructor
  · rintro ⟨_, h1, _, h2, rfl⟩
    obtain ⟨y, hy, rfl⟩ := (hP s hs _).mp h1
    obtain ⟨z, hz, rfl⟩ := (hQ _ (low y) _).mp h2
    rw [read] at hz
    have d : ∀ i, (h i fun i => s (arg i)).Dom := fun i => (hy i i.2).1
    have e : (fun i => (h i fun i => s (arg i)).get (d i)) = y := funext fun i => (hy i i.2).2
    refine ⟨z, ?_, fin y z⟩
    obtain ⟨dz, rfl⟩ := hz
    subst e
    exact ⟨⟨d, dz⟩, rfl⟩
  · rintro ⟨z, ⟨⟨d, dz⟩, rfl⟩, rfl⟩
    let y : Fin m → ℕ := fun i => (h i fun i => s (arg i)).get (d i)
    refine ⟨_, (hP s hs _).mpr ⟨y, fun i _ => Part.get_mem _, rfl⟩, _,
      (hQ _ (low y) _).mpr ⟨(g y).get dz, ?_, rfl⟩, (fin y _).symm⟩
    rw [read]
    exact Part.get_mem dz

/-- Step 3, primitive recursion: `U` holds the value, `I` the number of rounds, `C` the
number of rounds that are left. -/
lemma clean_prec {n : ℕ} {g : (Fin n → ℕ) →. ℕ} {h : (Fin (n + 2) → ℕ) →. ℕ} (hg : Clean g)
    (hh : Clean h) : Clean fun x : Fin (n + 1) → ℕ =>
      Nat.rec (motive := fun _ => Part ℕ) (g (Fin.tail x))
        (fun i u => u.bind fun u => h (Fin.cons i (Fin.cons u (Fin.tail x)))) (x 0) := by
  intro arg out N ha ho
  obtain ⟨G, hG⟩ := hg (Fin.tail arg) N (N + 3) (fun i => (ha _).trans (by omega)) (by omega)
  obtain ⟨H, hH⟩ := hh (Fin.cons (N + 1) (Fin.cons N (Fin.tail arg))) N (N + 3) (by
    intro i
    refine Fin.cases (by simp) (fun i => Fin.cases (by simp) (fun i => ?_) i) i
    simp only [Fin.cons_succ]
    exact (ha i.succ).trans (by omega)) (by omega)
  refine ⟨seq G (seq (copy (arg 0) (N + 2) (N + 3)) (seq (loop (N + 2) (seq H (inc (N + 1))))
    (seq (copy N out (N + 3)) (seq (clear N) (clear (N + 1)))))), fun s hs s' => ?_⟩
  let σ (i u c : ℕ) : ℕ → ℕ := update (update (update s N u) (N + 1) i) (N + 2) c
  have hσ : ∀ i u c, ∀ r ≥ N + 3, σ i u c r = 0 := by
    intro i u c r hr
    simp only [σ, update_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hs r (by omega)]
  have σa : ∀ i u c j, σ i u c (arg j) = s (arg j) := by
    intro i u c j
    have := ha j
    simp only [σ, update_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  let F (c : ℕ) : Part ℕ := Nat.rec (motive := fun _ => Part ℕ)
    (g (Fin.tail fun i => s (arg i))) (fun i u => u.bind fun u =>
      h (Fin.cons i (Fin.cons u (Fin.tail fun i => s (arg i))))) c
  have F_succ (i u : ℕ) (hu : u ∈ F i) :
      F (i + 1) = h (Fin.cons i (Fin.cons u (Fin.tail fun i => s (arg i)))) := by
    change (F i).bind _ = _
    rw [Part.eq_some_iff.mpr hu, Part.bind_some]
  have rounds : ∀ c i u, u ∈ F i → ∀ s', Ends (loop (N + 2) (seq H (inc (N + 1)))) (σ i u c) s' ↔
      ∃ y ∈ F (i + c), s' = σ (i + c) y 0 := by
    intro c
    induction c with
    | zero =>
      intro i u hu s'
      rw [ends_loop]
      simp only [show σ i u 0 (N + 2) = 0 by simp [σ], true_and, ne_eq, not_true_eq_false,
        false_and, or_false, add_zero]
      exact ⟨fun e => ⟨u, hu, e⟩, fun ⟨y, hy, e⟩ => by rw [e, Part.mem_unique hy hu]⟩
    | succ c ih =>
      intro i u hu s'
      rw [ends_loop]
      have e1 : σ i u (c + 1) (N + 2) = c + 1 := by simp [σ]
      have e2 : update (σ i u (c + 1)) (N + 2) (c + 1 - 1) = σ i u c := by simp [σ]
      have e3 : (fun k => σ i u c (Fin.cons (α := fun _ => ℕ) (N + 1)
          (Fin.cons (α := fun _ => ℕ) N (Fin.tail arg)) k)) =
          Fin.cons i (Fin.cons u (Fin.tail fun i => s (arg i))) := by
        funext k
        refine Fin.cases (by simp [σ]) (fun k => Fin.cases (by simp [σ]) (fun k => ?_) k) k
        simp only [Fin.cons_succ]; exact σa i u c k.succ
      have e4 : ∀ y, update (update (σ i u c) N y) (N + 1) (update (σ i u c) N y (N + 1) + 1) =
          σ (i + 1) y c := by
        intro y; funext r
        simp only [σ, update_apply]
        split_ifs <;> omega
      rw [e1, e2]
      simp only [Nat.succ_ne_zero, false_and, false_or, ne_eq, not_false_eq_true, true_and,
        ends_seq, ends_inc, hH _ (hσ i u c), e3, ← F_succ i u hu]
      rw [show i + (c + 1) = i + 1 + c by omega]
      constructor
      · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, h⟩
        rw [e4] at h
        exact (ih (i + 1) y hy s').mp h
      · rintro ⟨z, hz, rfl⟩
        have dz : ∀ c, (F (i + 1 + c)).Dom → (F (i + 1)).Dom := by
          intro c
          induction c with
          | zero => exact id
          | succ c ih => exact fun h => ih h.1
        obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp (dz c hz.1)
        refine ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
        rw [e4]
        exact (ih (i + 1) y hy _).mpr ⟨z, hz, rfl⟩
  have start : ∀ u, update (update s N u) (N + 2) (update s N u (arg 0)) = σ 0 u (s (arg 0)) := by
    intro u; funext r
    have := ha 0
    have := hs (N + 1) (by omega)
    simp only [σ, update_apply]
    split_ifs <;> first | rfl | omega | simp_all
  have finish : ∀ i y, update (update (update (σ i y 0) out (σ i y 0 N)) N 0) (N + 1) 0 =
      update s out y := by
    intro i y; funext r
    have := hs N (by omega)
    have := hs (N + 1) (by omega)
    have := hs (N + 2) (by omega)
    simp only [σ, update_apply]
    split_ifs <;> first | rfl | omega | simp_all
  have z3 : ∀ u, update s N u (N + 3) = 0 := fun u => by
    rw [update_of_ne (by omega), hs _ (by omega)]
  have hG' := hG s fun r hr => hs r (by omega)
  have c1 : ∀ u s', Ends (copy (arg 0) (N + 2) (N + 3)) (update s N u) s' ↔
      s' = σ 0 u (s (arg 0)) := by
    intro u s'
    rw [ends_copy (by have := ha 0; omega) (by omega) (z3 u), start]
  have c2 : ∀ i y s', Ends (copy N out (N + 3)) (σ i y 0) s' ↔
      s' = update (σ i y 0) out (σ i y 0 N) := fun i y s' =>
    ends_copy (by omega) (by omega) (hσ i y 0 _ le_rfl)
  change _ ↔ ∃ y ∈ F (s (arg 0)), _
  simp only [ends_seq, ends_clear, hG']
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, h1, _, h2, _, h3, _, rfl, rfl⟩
    rw [c1] at h1; subst h1
    obtain ⟨y, hy, rfl⟩ := (rounds _ 0 u hu _).mp h2
    rw [c2] at h3; subst h3
    rw [zero_add] at hy
    exact ⟨y, hy, finish _ _⟩
  · rintro ⟨y, hy, rfl⟩
    have dz : ∀ c, (F c).Dom → (F 0).Dom := by
      intro c
      induction c with
      | zero => exact id
      | succ c ih => exact fun h => ih h.1
    obtain ⟨u, hu⟩ := Part.dom_iff_mem.mp (dz _ hy.1)
    exact ⟨_, ⟨u, hu, rfl⟩, _, (c1 u _).mpr rfl, _,
      (rounds _ 0 u hu _).mpr ⟨y, by rwa [zero_add], rfl⟩, _, (c2 _ _ _).mpr rfl, _, rfl,
      (finish _ _).symm⟩

/-- Step 3, search: `I` holds the number that is tried, and `F` is `1` as long as the search
goes on. -/
lemma clean_search {n : ℕ} {g : (Fin (n + 1) → ℕ) →. ℕ} (hg : Clean g) :
    Clean fun x : Fin n → ℕ =>
      Nat.rfind fun i => (g (Fin.cons i x)).map fun y => decide (y = 0) := by
  intro arg out N ha ho
  obtain ⟨G, hG⟩ := hg (Fin.cons N arg) (N + 1) (N + 3) (by
    intro i
    refine Fin.cases (by simp) (fun i => ?_) i
    simpa using (ha i).trans (by omega)) (by omega)
  let body := seq G (loop (N + 1) (seq (clear (N + 1)) (seq (inc N) (inc (N + 2)))))
  refine ⟨seq (inc (N + 2)) (seq (loop (N + 2) body) (seq (copy N out (N + 3)) (clear N))),
    fun s hs s' => ?_⟩
  let σ (i c : ℕ) : ℕ → ℕ := update (update s N i) (N + 2) c
  have hσ : ∀ i c, ∀ r ≥ N + 3, σ i c r = 0 := by
    intro i c r hr
    simp only [σ, update_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), hs r (by omega)]
  have e3 : ∀ i c, (fun k => σ i c (Fin.cons (α := fun _ => ℕ) N arg k)) =
      Fin.cons i fun i => s (arg i) := by
    intro i c; funext k
    refine Fin.cases (by simp [σ]) (fun k => ?_) k
    have := ha k
    simp only [Fin.cons_succ, σ, update_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  -- one round
  have round : ∀ i m, Ends body (σ i 0) m ↔ ∃ y ∈ g (Fin.cons i fun i => s (arg i)),
      m = if y = 0 then σ i 0 else σ (i + 1) 1 := by
    intro i m
    simp only [body, ends_seq, hG _ (hσ i 0), e3]
    have inner : ∀ y m, Ends (loop (N + 1) (seq (clear (N + 1)) (seq (inc N) (inc (N + 2)))))
        (update (σ i 0) (N + 1) y) m ↔ m = if y = 0 then σ i 0 else σ (i + 1) 1 := by
      intro y m
      have h1 := hs (N + 1) (by omega)
      rw [ends_loop]
      by_cases hy : y = 0
      · simp only [hy, update_self, true_and, ne_eq, not_true_eq_false, false_and, or_false,
          ite_true]
        apply Eq.congr_right
        funext r
        simp only [σ, update_apply]
        split_ifs <;> simp_all
      · simp only [update_self, hy, false_and, false_or, ne_eq, not_false_eq_true, true_and,
          ends_seq, ends_clear, ends_inc, exists_eq_left, ite_false]
        rw [ends_loop]
        have z : ∀ a b : ℕ, a ≠ N + 1 → b ≠ N + 1 → ∀ (f : ℕ → ℕ) u v,
            update (update (update f (N + 1) 0) a u) b v (N + 1) = 0 := by
          intro a b h h' f u v
          rw [update_of_ne h'.symm, update_of_ne h.symm, update_self]
        rw [z _ _ (by omega) (by omega)]
        simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
        apply Eq.congr_right
        funext r
        simp only [σ, update_apply]
        split_ifs <;> first | omega | simp_all
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, h⟩
      exact ⟨y, hy, (inner y m).mp h⟩
    · rintro ⟨y, hy, h⟩
      exact ⟨_, ⟨y, hy, rfl⟩, (inner y m).mpr h⟩
  have dec1 : ∀ i, update (σ i 1) (N + 2) (σ i 1 (N + 2) - 1) = σ i 0 := by
    intro i; simp [σ]
  have one : ∀ i, σ i 1 (N + 2) ≠ 0 := by intro i; simp [σ]
  have nul : ∀ i, σ i 0 (N + 2) = 0 := by intro i; simp [σ]
  -- all rounds, from the machine to the function
  have only : ∀ P a b, Ends P a b → P = loop (N + 2) body → ∀ i,
      (a = σ i 0 → b = σ i 0) ∧ (a = σ i 1 → ∃ k ≥ i, b = σ k 0 ∧
        0 ∈ g (Fin.cons k fun i => s (arg i)) ∧
        ∀ l, i ≤ l → l < k → ∃ y ∈ g (Fin.cons l fun i => s (arg i)), y ≠ 0) := by
    intro P a b hab
    induction hab with
    | skip s => simp
    | inc j s => simp
    | seq _ _ _ _ => simp
    | @stop j P a h =>
      intro e i
      obtain ⟨rfl, rfl⟩ := Build.loop.inj e
      exact ⟨id, fun h' => absurd (h' ▸ h) (one i)⟩
    | @again j P a m b h k _ _ ih =>
      intro e i
      obtain ⟨rfl, rfl⟩ := Build.loop.inj e
      refine ⟨fun h' => absurd (h' ▸ nul i) h, ?_⟩
      rintro rfl
      rw [dec1, round] at k
      obtain ⟨y, hy, rfl⟩ := k
      by_cases h0 : y = 0
      · subst h0
        exact ⟨i, le_rfl, (ih rfl i).1 (by simp), hy, fun l _ _ => by omega⟩
      · obtain ⟨k, hk, h1, h2, h3⟩ := (ih rfl (i + 1)).2 (by simp [h0])
        refine ⟨k, by omega, h1, h2, fun l hl hk => ?_⟩
        obtain rfl | hl := hl.eq_or_lt
        exacts [⟨y, hy, h0⟩, h3 l hl hk]
  have all : ∀ d i, (0 ∈ g (Fin.cons (i + d) fun i => s (arg i))) →
      (∀ l, i ≤ l → l < i + d → ∃ y ∈ g (Fin.cons l fun i => s (arg i)), y ≠ 0) →
      Ends (loop (N + 2) body) (σ i 1) (σ (i + d) 0) := by
    intro d
    induction d with
    | zero =>
      intro i h _
      refine .again (one i) ?_ (.stop (nul i))
      rw [dec1, round]
      exact ⟨0, h, by simp⟩
    | succ d ih =>
      intro i h h'
      obtain ⟨y, hy, h0⟩ := h' i le_rfl (by omega)
      refine .again (one i) (m := σ (i + 1) 1) ?_ ?_
      · rw [dec1, round]
        exact ⟨y, hy, by simp [h0]⟩
      · have e : i + (d + 1) = i + 1 + d := by omega
        rw [e] at h h' ⊢
        exact ih (i + 1) h fun l hl hd => h' l (by omega) hd
  have start : update s (N + 2) (s (N + 2) + 1) = σ 0 1 := by
    have := hs N le_rfl
    have := hs (N + 2) (by omega)
    funext r
    simp only [σ, update_apply]
    split_ifs <;> simp_all
  have finish : ∀ i, update (update (σ i 0) out (σ i 0 N)) N 0 = update s out i := by
    intro i; funext r
    have := hs N (by omega)
    have := hs (N + 2) (by omega)
    simp only [σ, update_apply]
    split_ifs <;> first | rfl | omega | simp_all
  have c2 : ∀ i s', Ends (copy N out (N + 3)) (σ i 0) s' ↔
      s' = update (σ i 0) out (σ i 0 N) := fun i s' =>
    ends_copy (by omega) (by omega) (hσ i 0 _ le_rfl)
  have mem : ∀ k, (k ∈ Nat.rfind fun i => (g (Fin.cons i fun i => s (arg i))).map
      fun y => decide (y = 0)) ↔ 0 ∈ g (Fin.cons k fun i => s (arg i)) ∧
        ∀ l < k, ∃ y ∈ g (Fin.cons l fun i => s (arg i)), y ≠ 0 := by
    intro k
    refine Nat.mem_rfind.trans ?_
    refine and_congr ((Part.mem_map_iff _).trans (by simp)) (forall_congr' fun l => ?_)
    exact forall_congr' fun _ => (Part.mem_map_iff _).trans (by simp)
  change _ ↔ ∃ y ∈ Nat.rfind fun i => (g (Fin.cons i fun i => s (arg i))).map
      fun y => decide (y = 0), _
  simp only [ends_seq, ends_inc, ends_clear, exists_eq_left, start, mem]
  constructor
  · rintro ⟨_, h1, _, h2, rfl⟩
    obtain ⟨k, -, rfl, h3, h4⟩ := (only _ _ _ h1 rfl 0).2 rfl
    rw [c2] at h2; subst h2
    exact ⟨k, ⟨h3, fun l hl => h4 l (Nat.zero_le _) hl⟩, finish k⟩
  · rintro ⟨k, ⟨h3, h4⟩, rfl⟩
    refine ⟨σ k 0, ?_, _, (c2 k _).mpr rfl, (finish k).symm⟩
    have := all k 0 (by simpa using h3) fun l _ hl => h4 l (by simpa using hl)
    simpa using this

theorem clean {n : ℕ} {f : (Fin n → ℕ) →. ℕ} (h : Comp f) : Clean f := by
  induction h with
  | zero => exact clean_zero
  | succ => exact clean_succ
  | proj i => exact clean_proj i
  | comp _ _ hg hh => exact clean_comp hg hh
  | prec _ _ hg hh => exact clean_prec hg hh
  | search _ hg => exact clean_search hg

/-- Every function of the class is computed by a register machine. -/
theorem computed {n : ℕ} {f : (Fin n → ℕ) →. ℕ} (h : Comp f) : ∃ k prog, Computes k prog f := by
  obtain ⟨P, hP⟩ := clean h Fin.val n (n + 1) (fun i => by omega) (by omega)
  obtain ⟨k, hk, hM, hs⟩ := machine P (n + 1)
  refine ⟨k, code P 0, hM, hk, fun x => ?_⟩
  have e := hP (init x) fun r hr => dite_eq_right (by omega)
  have a : (fun i : Fin n => init x i) = x := funext fun i => dite_eq_left i.2
  rw [a] at e
  refine ⟨(hs _).1.trans ⟨?_, ?_⟩, fun t ht => ?_⟩
  · rintro ⟨s', h⟩
    obtain ⟨y, hy, -⟩ := (e s').mp h
    exact hy.1
  · intro d
    exact ⟨_, (e _).mpr ⟨_, Part.get_mem d, rfl⟩⟩
  · obtain ⟨y, hy, h⟩ := (e _).mp ((hs _).2 t ht)
    rw [h, update_self]; exact hy

/-! ### The class contains every partial recursive function -/

lemma Comp.of_eq {n : ℕ} {f g : (Fin n → ℕ) →. ℕ} (h : Comp f) (e : ∀ x, f x = g x) : Comp g :=
  (funext e : f = g) ▸ h

lemma comp_prim {n : ℕ} {f : List.Vector ℕ n → ℕ} (h : Nat.Primrec' f) :
    Comp fun x : Fin n → ℕ => Part.some (f (List.Vector.ofFn x)) := by
  induction h with
  | zero => exact .zero
  | succ => exact .succ
  | get i => simpa using Comp.proj i
  | comp g _ _ ihf ihg =>
    refine (Comp.comp ihf ihg).of_eq fun x => Part.ext' ?_ fun _ _ => rfl
    exact ⟨fun _ => trivial, fun _ => ⟨fun _ => trivial, trivial⟩⟩
  | @prec n f g _ _ ihf ihg =>
    refine (Comp.prec ihf ihg).of_eq fun x => ?_
    have e : List.Vector.ofFn x = x 0 ::ᵥ List.Vector.ofFn (Fin.tail x) := rfl
    rw [e]
    simp only [List.Vector.head_cons, List.Vector.tail_cons]
    induction x 0 with
    | zero => rfl
    | succ i ih => simp only [ih, Part.bind_some]; rfl

lemma mem_mOfFn {α : Type} {m : ℕ} (p : Fin m → Part α) (y : List.Vector α m) :
    y ∈ List.Vector.mOfFn p ↔ ∀ i, y.get i ∈ p i := by
  induction m with
  | zero =>
    obtain rfl := y.eq_nil
    simp [List.Vector.mOfFn, pure]
  | succ m ih =>
    simp only [List.Vector.mOfFn, Part.bind_eq_bind, Part.mem_bind_iff, ih, pure,
      Part.mem_some_iff]
    constructor
    · rintro ⟨a, ha, v, hv, rfl⟩ i
      exact Fin.cases (by simpa using ha) (fun i => by simpa using hv i) i
    · intro h
      exact ⟨y.head, by simpa using h 0, y.tail, fun i => by simpa using h i.succ, by simp⟩

lemma comp_partrec {n : ℕ} {f : List.Vector ℕ n →. ℕ} (h : Nat.Partrec' f) :
    Comp fun x : Fin n → ℕ => f (List.Vector.ofFn x) := by
  induction h with
  | prim h => exact comp_prim h
  | @comp m n f g _ _ ihf ihg =>
    refine (Comp.comp ihf ihg).of_eq fun x => ?_
    ext z
    refine Iff.symm ⟨fun h => ?_, ?_⟩
    · obtain ⟨y, hy, hz⟩ := Part.mem_bind_iff.mp h
      clear h
      replace hy := (mem_mOfFn _ _).mp hy
      obtain ⟨hz, ez⟩ := hz
      obtain ⟨d, rfl⟩ : ∃ d : ∀ i, (g i (List.Vector.ofFn x)).Dom,
          List.Vector.ofFn (fun i => (g i (List.Vector.ofFn x)).get (d i)) = y :=
        ⟨fun i => (hy i).1, by ext i; simpa using (hy i).2⟩
      exact ⟨⟨d, hz⟩, ez⟩
    · rintro ⟨⟨d, hz⟩, rfl⟩
      exact Part.mem_bind_iff.mpr ⟨_, (mem_mOfFn _ _).mpr fun i => by
        simp, hz, rfl⟩
  | @rfind n f _ ih =>
    refine (Comp.search ih).of_eq fun x => ?_
    change Nat.rfind _ = Nat.rfind _
    congr 1

/-- logic.diagonal.register-machine.proof. Every computable partial function is computed by a
register machine, and every listable set is the set of the inputs for which some machine stops. -/
theorem cert : (∀ (n : ℕ) (f : (Fin n → ℕ) →. ℕ), Partrec f → ∃ k prog, Computes k prog f) ∧
    ∀ S : ℕ → Prop, Undecidable.Listable.Listed S →
      ∃ k prog, Machine k prog ∧ 1 ≤ k ∧ ∀ x, Stops prog (init fun _ : Fin 1 => x) ↔ S x := by
  have main (n : ℕ) (f : (Fin n → ℕ) →. ℕ) (h : Partrec f) : ∃ k prog, Computes k prog f := by
    have h' : Partrec fun v : List.Vector ℕ n => f v.get := h.comp Primrec.vector_get'.to_comp
    have := comp_partrec (Nat.Partrec'.of_part h')
    refine computed (this.of_eq fun x => ?_)
    exact congrArg f (funext fun i => List.Vector.get_ofFn _ _)
  refine ⟨main, fun S hS => ?_⟩
  -- Step 4: the set is the domain of a computable partial function
  obtain ⟨g, hg, H⟩ := Undecidable.Listable.searchDomain hS
  obtain ⟨k, prog, hM, hk, hc⟩ := main 1 (fun x => g (x 0))
    (hg.comp (Primrec.fin_app.comp Primrec.id (Primrec.const 0)).to_comp)
  exact ⟨k, prog, hM, by omega, fun x => ((hc fun _ => x).1).trans (H x).symm⟩

end Arche.Lessons.MachinesAndEquations.RegisterMachine
