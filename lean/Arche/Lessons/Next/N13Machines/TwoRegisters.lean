import Arche.Lessons.Next.N13Machines.TwoRegistersBlocks

/-! Part (a) of logic.machines.two-registers: a list of fractions runs on two registers. -/
namespace Arche.Lessons.Next.N13Machines.TwoRegisters
open Shared FracShared TwoRegistersBlocks
open Arche.Lessons.MachinesAndEquations.Shared (Prog Line Machine)
open Arche.Lessons.MachinesAndEquations.RegisterMachine (At At.left At.right)

/-! ### Lowest terms -/

/-- The fraction in lowest terms. -/
def low (q : Frac) : Frac := (q.1 / q.1.gcd q.2, q.2 / q.1.gcd q.2)

lemma low_spec {q : Frac} (h : 0 < q.1 ∧ 0 < q.2) :
    0 < (low q).1 ∧ 0 < (low q).2 ∧ (low q).1.Coprime (low q).2 ∧
      ∀ n, ((low q).2 ∣ (low q).1 * n ↔ q.2 ∣ q.1 * n) ∧
        (low q).1 * n / (low q).2 = q.1 * n / q.2 := by
  obtain ⟨a, b⟩ := q
  obtain ⟨ha, hb⟩ := h
  simp only at ha hb
  obtain ⟨g, a', b', hg, hc, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b ha)
  have e : (a' * g).gcd (b' * g) = g := by rw [Nat.gcd_mul_right, hc.gcd_eq_one, one_mul]
  simp only [low, e, Nat.mul_div_cancel _ hg]
  refine ⟨Nat.pos_of_mul_pos_right ha, Nat.pos_of_mul_pos_right hb, hc, fun n => ?_⟩
  rw [mul_right_comm]
  exact ⟨(Nat.mul_dvd_mul_iff_right hg).symm, (Nat.mul_div_mul_right _ _ hg).symm⟩

/-! ### Step 2: the pieces one after the other -/

/-- The pieces for the fractions of the list, from the line `p` on. -/
def pieces : List Frac → ℕ → Prog
  | [], _ => []
  | q :: L, p => piece (low q).1 (low q).2 p ++ pieces L (p + len (low q).1 (low q).2)

lemma pieces_machine {L : List Frac} (hL : Positive L) (p l : ℕ)
    (hl : p + (pieces L p).length ≤ l) : ∀ i ∈ pieces L p, match i with
      | .inc j a => j < 2 ∧ a ≤ l
      | .dec j a b => j < 2 ∧ a ≤ l ∧ b ≤ l ∧ a ≠ b := by
  induction L generalizing p with
  | nil => simp [pieces]
  | cons q L ih =>
    obtain ⟨ha, hb, -⟩ := low_spec (hL q (by simp))
    simp only [pieces, List.length_append, piece_length] at hl
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact piece_machine ha hb (by omega) i hi
    · exact ih (fun q hq => hL q (by simp [hq])) _ (by omega) i hi

lemma step_cons (q : Frac) (L : List Frac) (n : ℕ) : fracStep (q :: L) n =
    if q.2 ∣ q.1 * n then some (q.1 * n / q.2) else fracStep L n := by
  unfold fracStep
  rw [List.find?_cons]
  split_ifs with h <;> simp [h]

/-- One step of the list is a stretch of at least one step of the machine, which begins in the line
`0` again. If no fraction can be used, all pieces give back `n`. -/
lemma pieces_run {prog : Prog} {L : List Frac} (hL : Positive L) (p : ℕ)
    (h : At prog (pieces L p) p) (n : ℕ) :
    (∀ m, fracStep L n = some m → Go1 (reg prog) (p, two n 0) (0, two m 0)) ∧
    (fracStep L n = none →
      Go (reg prog) (p, two n 0) (p + (pieces L p).length, two n 0)) := by
  induction L generalizing p with
  | nil => exact ⟨by simp [fracStep], fun _ => .refl _⟩
  | cons q L ih =>
    obtain ⟨ha, hb, hc, hq⟩ := low_spec (hL q (by simp))
    have h1 := h.left
    have h2 := h.right
    rw [piece_length] at h2
    obtain ⟨i1, i2⟩ := ih (fun q hq => hL q (by simp [hq])) _ h2
    rw [step_cons, ← (hq n).2]
    simp only [← (hq n).1, hc.symm.dvd_mul_left]
    by_cases d : (low q).2 ∣ n
    · obtain ⟨k, rfl⟩ := d
      have := piece_yes h1 ha hb k
      have e : (low q).1 * ((low q).2 * k) / (low q).2 = k * (low q).1 := by
        rw [mul_left_comm, Nat.mul_div_cancel_left _ hb, mul_comm]
      simp only [dvd_mul_right, ite_true, e, Option.some.injEq, reduceCtorEq, false_imp_iff,
        and_true]
      rintro m rfl
      rwa [mul_comm (low q).2 k]
    · have no := piece_no h1 ha (Nat.pos_of_ne_zero fun h => d (Nat.dvd_of_mod_eq_zero h))
        (Nat.mod_lt n hb) (n / (low q).2)
      rw [Nat.mod_add_div'] at no
      simp only [d, ite_false]
      refine ⟨fun m hm => no.trans1 (i1 m hm), fun hn => (no.trans (i2 hn)).trans (.of_eq ?_)⟩
      simp [pieces, add_assoc]

/-! ### The simulation (logic.machines.simulation) for this case -/

section
variable {C D : Type*} {s : Sys C} {s' : Sys D}

lemma Steps.before {t u : ℕ} {c d e : C} (h : Steps s t c d) (hd : s d = none)
    (k : Steps s u c e) : u ≤ t := by
  induction k with
  | zero => omega
  | @succ u c d' e k hs ih =>
    have := ih h
    rcases this.lt_or_eq with h' | rfl
    · exact h'
    · rw [h.unique k, hs] at hd; cases hd

lemma simulate (r f : C → D) (h1 : ∀ c c', s c = some c' → Go1 s' (r c) (r c'))
    (h2 : ∀ c, s c = none → StopsAt s' (r c) (f c)) (c : C) :
    (Halts s c ↔ Halts s' (r c)) ∧ ∀ d, StopsAt s c d → StopsAt s' (r c) (f d) := by
  have key : ∀ {t d}, Steps s t c d → ∃ u ≥ t, Steps s' u (r c) (r d) := by
    intro t d h
    induction h with
    | zero => exact ⟨0, le_rfl, .zero _⟩
    | succ _ hs ih =>
      obtain ⟨u, hu, k⟩ := ih
      obtain ⟨v, l⟩ := h1 _ _ hs
      exact ⟨u + (v + 1), by omega, k.trans l⟩
  have stop : ∀ d, StopsAt s c d → StopsAt s' (r c) (f d) := by
    rintro d ⟨t, h, hd⟩
    obtain ⟨u, -, k⟩ := key h
    obtain ⟨v, l, hl⟩ := h2 d hd
    exact ⟨u + v, k.trans l, hl⟩
  refine ⟨⟨fun ⟨d, h⟩ => ⟨_, stop d h⟩, fun ⟨e, T, h, he⟩ => ?_⟩, stop⟩
  by_contra hn
  have all : ∀ t, ∃ d, Steps s t c d := by
    intro t
    induction t with
    | zero => exact ⟨c, .zero c⟩
    | succ t ih =>
      obtain ⟨d, hd⟩ := ih
      cases e : s d with
      | none => exact (hn ⟨d, t, hd, e⟩).elim
      | some d' => exact ⟨d', hd.succ e⟩
  obtain ⟨d, hd⟩ := all (T + 1)
  obtain ⟨u, hu, k⟩ := key hd
  have := Steps.before h he k
  omega
end

/-- Part (a) of logic.machines.two-registers. The machine with two registers for a list of
fractions, started in the first line with `n` and `0`, stops if and only if the run of the list from
`n` stops; if this run stops at `m`, the machine stops in its last line with `m` and `0`. -/
theorem list_on_two_registers (L : List Frac) (hL : Positive L) :
    ∃ prog : Prog, Machine 2 prog ∧ ∀ n, 1 ≤ n →
      (Halts (reg prog) (0, two n 0) ↔ Halts (fracStep L) n) ∧
      ∀ m, StopsAt (fracStep L) n m → StopsAt (reg prog) (0, two n 0) (prog.length, two m 0) := by
  refine ⟨pieces L 0, pieces_machine hL 0 _ (by simp), fun n _ => ?_⟩
  have run := pieces_run hL 0 (prog := pieces L 0) (fun i _ => by simp)
  obtain ⟨h1, h2⟩ := simulate (s := fracStep L) (s' := reg (pieces L 0)) (fun n => (0, two n 0))
    (fun n => ((pieces L 0).length, two n 0)) (fun n m h => (run n).1 m h) (fun n h => by
      obtain ⟨t, ht⟩ := (run n).2 h
      rw [zero_add] at ht
      exact ⟨t, ht, by simp [reg]⟩) n
  exact ⟨h1.symm, h2⟩

end Arche.Lessons.Next.N13Machines.TwoRegisters
