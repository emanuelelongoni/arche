import Arche.Lessons.Next.N13Machines.Shared
import Mathlib.Data.Fintype.EquivFin

/-! What a machine with one register can recognise. -/
namespace Arche.Lessons.Next.N13Machines.OneRegister
open Shared
open Arche.Lessons.MachinesAndEquations.Shared (Prog Line Machine)

/-- logic.machines.one-register. The eventually periodic sets of natural numbers. -/
def EventuallyPeriodic (S : Set ℕ) : Prop := ∃ N d, 1 ≤ d ∧ ∀ x ≥ N, x ∈ S ↔ x + d ∈ S

/-- The number `x` in the first register, and `0` in the others. -/
def one (x : ℕ) : ℕ → ℕ := fun i => if i = 0 then x else 0

/-- The numbers `x` such that the machine stops if it is started in its first line with `x` in the
first register. -/
def Accepted (prog : Prog) : Set ℕ := {x | Halts (reg prog) (0, one x)}

lemma update_one (x y : ℕ) : Function.update (one x) 0 y = one y := by
  funext i; by_cases h : i = 0 <;> simp [one, h]

/-! ### Runs that stop -/
section
variable {C : Type*} {s : Sys C}

lemma Steps.head {t : ℕ} {c d f : C} (h : Steps s t c f) (hd : s c = some d) :
    f = c ∨ ∃ u, Steps s u d f := by
  induction h with
  | zero => exact .inl rfl
  | succ _ hs ih =>
    rcases ih hd with rfl | ⟨u, hu⟩
    · rw [hd] at hs; cases hs; exact .inr ⟨0, .zero _⟩
    · exact .inr ⟨u + 1, hu.succ hs⟩

/-- A run stops exactly if its continuation from a later configuration stops. -/
lemma halts_iff {t : ℕ} {c d : C} (h : Steps s t c d) : Halts s c ↔ Halts s d := by
  constructor
  · intro hc
    induction h with
    | zero => exact hc
    | succ _ hs ih =>
      obtain ⟨f, n, hf, hn⟩ := ih hc
      rcases Steps.head hf hs with rfl | ⟨u, hu⟩
      · rw [hs] at hn; cases hn
      · exact ⟨f, u, hu, hn⟩
  · rintro ⟨f, u, hf, hn⟩
    exact ⟨f, _, h.trans hf, hn⟩

lemma not_halts {c : C} (c' : ℕ → C) (h : ∀ t, Steps s t c (c' t)) : ¬ Halts s c := by
  rintro ⟨d, n, hd, hn⟩
  cases h (n + 1) with
  | succ k hs => rw [← hd.unique k, hn] at hs; cases hs
end

/-! ### Step 1: the blind run -/

/-- The next line, if a subtraction does not find the register empty. -/
def follow (prog : Prog) (i : ℕ) : ℕ :=
  match prog[i]? with
  | none => i
  | some (.inc _ a) => a
  | some (.dec _ a _) => a

/-- The change of the content in a line. -/
def change (prog : Prog) (i : ℕ) : ℤ :=
  match prog[i]? with
  | none => 0
  | some (.inc _ _) => 1
  | some (.dec _ _ _) => -1

/-- The line `a_t` of the blind run, and the change `h_t` of the content up to then. -/
def line (prog : Prog) : ℕ → ℕ
  | 0 => 0
  | t + 1 => follow prog (line prog t)

def height (prog : Prog) : ℕ → ℤ
  | 0 => 0
  | t + 1 => height prog t + change prog (line prog t)

/-- At the time `t` a line that subtracts meets the content `0`. The first such `t` is the moment
of truth for `x`. -/
def Truth (prog : Prog) (x t : ℕ) : Prop :=
  change prog (line prog t) = -1 ∧ (x : ℤ) + height prog t = 0

variable {prog : Prog}

lemma change_cases (i : ℕ) : change prog i = 0 ∨ change prog i = 1 ∨ change prog i = -1 := by
  unfold change; split <;> simp

lemma height_ge (t : ℕ) : -(t : ℤ) ≤ height prog t := by
  induction t with
  | zero => simp [height]
  | succ t ih =>
    have := change_cases (prog := prog) (line prog t)
    simp only [height]; push_cast; omega

/-- The moment of truth for `x` is not smaller than `x`. -/
lemma Truth.le {x t : ℕ} (h : Truth prog x t) : x ≤ t := by
  have := height_ge (prog := prog) t
  have := h.2
  omega

/-- Step 1: up to the moment of truth the machine follows the blind run. -/
lemma blind (hM : Machine 1 prog) (x t : ℕ)
    (h : ∀ u < t, line prog u < prog.length ∧ ¬ Truth prog x u) :
    ∃ y : ℕ, (y : ℤ) = x + height prog t ∧ Steps (reg prog) t (0, one x) (line prog t, one y) := by
  induction t with
  | zero => exact ⟨x, by simp [height], .zero _⟩
  | succ t ih =>
    obtain ⟨y, hy, hs⟩ := ih fun u hu => h u (by omega)
    obtain ⟨hl, hT⟩ := h t (by omega)
    have e : prog[line prog t]? = some prog[line prog t] := List.getElem?_eq_getElem hl
    have hm := hM _ (List.getElem_mem hl)
    simp only [Truth, height, line, change, follow] at hT ⊢
    rw [e] at hT ⊢
    revert hT hm e
    generalize prog[line prog t] = l
    intro hT e hm
    cases l with
    | inc j a =>
      obtain rfl : j = 0 := by have := hm.1; omega
      refine ⟨y + 1, by push_cast; omega, hs.succ ?_⟩
      simp [reg, e, update_one, show one y 0 = y from rfl]
    | dec j a b =>
      obtain rfl : j = 0 := by have := hm.1; omega
      have h0 : y ≠ 0 := by
        rintro rfl; exact hT ⟨rfl, by simpa using hy.symm⟩
      refine ⟨y - 1, by simp only; omega, hs.succ ?_⟩
      simp [reg, e, update_one, show one y 0 = y from rfl, h0]

/-! ### Step 2: two easy cases -/

/-- The blind run reaches the last line at the time `T`. -/
lemma reaches_end (hM : Machine 1 prog) {T : ℕ} (hT : prog.length ≤ line prog T)
    (h : ∀ u < T, line prog u < prog.length) (x : ℕ) (hx : T < x) : x ∈ Accepted prog := by
  obtain ⟨y, -, hs⟩ := blind hM x T fun u hu => ⟨h u hu, fun k => by have := k.le; omega⟩
  exact ⟨_, T, hs, by simp [reg, List.getElem?_eq_none hT]⟩

/-- The lines of an infinite blind run repeat, as in logic.machines.bounded-run, and then the
content changes by a fixed `δ` in each period. -/
lemma periodic (h : ∀ t, line prog t < prog.length) : ∃ t₀ p : ℕ, 1 ≤ p ∧ ∃ δ : ℤ, ∀ t ≥ t₀,
    line prog (t + p) = line prog t ∧ height prog (t + p) = height prog t + δ := by
  obtain ⟨u, v, huv, e⟩ := Finite.exists_ne_map_eq_of_infinite
    fun t => (⟨line prog t, h t⟩ : Fin prog.length)
  replace e : line prog u = line prog v := congrArg Fin.val e
  wlog hlt : u < v generalizing u v
  · exact this v u huv.symm e.symm (by omega)
  refine ⟨u, v - u, by omega, height prog v - height prog u, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => rw [show u + (v - u) = v by omega]; exact ⟨e.symm, by ring⟩
  | succ t _ ih =>
    rw [show t + 1 + (v - u) = t + (v - u) + 1 by omega]
    simp only [line, height, ih.1, ih.2, true_and]
    ring

/-- The content does not go down in the long run: no large `x` is accepted. -/
lemma not_down (hM : Machine 1 prog) (h : ∀ t, line prog t < prog.length) {t₀ p : ℕ} {δ : ℤ}
    (hp : 1 ≤ p) (hδ : 0 ≤ δ) (per : ∀ t ≥ t₀, height prog (t + p) = height prog t + δ)
    (x : ℕ) (hx : t₀ + p < x) : x ∉ Accepted prog := by
  have low : ∀ t, -((t₀ + p : ℕ) : ℤ) ≤ height prog t := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      by_cases ht : t < t₀ + p
      · have := height_ge (prog := prog) t; omega
      · have h1 := ih (t - p) (by omega)
        have h2 := per (t - p) (by omega)
        rw [show t - p + p = t by omega] at h2
        omega
  have none : ∀ u, ¬ Truth prog x u := fun u k => by have := low u; have := k.2; omega
  choose y _ hs using fun t => blind hM x t fun u _ => ⟨h u, none u⟩
  exact not_halts _ hs

/-! ### Step 3: a cycle that goes down -/

/-- If the content goes down in the long run, each start has a moment of truth. -/
lemma exists_truth {t₀ p : ℕ} {δ : ℤ} (hδ : δ < 0)
    (per : ∀ t ≥ t₀, height prog (t + p) = height prog t + δ) (x : ℕ) : ∃ t, Truth prog x t := by
  classical
  have down : ∀ n : ℕ, height prog (t₀ + n * p) = height prog t₀ + n * δ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show t₀ + (n + 1) * p = t₀ + n * p + p by ring, per _ (by omega), ih]
      push_cast; ring
  have neg : ∃ t, (x : ℤ) + height prog t < 0 := by
    refine ⟨t₀ + (x + (height prog t₀).toNat + 1) * p, ?_⟩
    have h1 := Int.self_le_toNat (height prog t₀)
    rw [down]
    push_cast
    nlinarith
  obtain ⟨t, ht⟩ : ∃ t, Nat.find neg = t + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    have := Nat.find_spec neg
    rw [h0] at this
    simp only [height] at this; omega
  have h1 := Nat.find_spec neg
  have h2 := Nat.find_min neg (m := t) (by omega)
  rw [ht] at h1
  simp only [height] at h1
  have := change_cases (prog := prog) (line prog t)
  exact ⟨t, by omega, by omega⟩

lemma down (hM : Machine 1 prog) (h : ∀ t, line prog t < prog.length) {t₀ p : ℕ} {δ : ℤ}
    (hδ : δ < 0) (per : ∀ t ≥ t₀, line prog (t + p) = line prog t ∧
      height prog (t + p) = height prog t + δ) (x : ℕ) (hx : t₀ + p < x) :
    x ∈ Accepted prog ↔ x + δ.natAbs ∈ Accepted prog := by
  classical
  -- the moments of the same kind for the two starts
  have shift : ∀ t ≥ t₀, Truth prog x t ↔ Truth prog (x + δ.natAbs) (t + p) := by
    intro t ht
    obtain ⟨e1, e2⟩ := per t ht
    have e3 : ((x + δ.natAbs : ℕ) : ℤ) = x - δ := by omega
    simp only [Truth, e1, e2, e3]
    constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩
  have ex := exists_truth hδ (fun t ht => (per t ht).2) x
  obtain ⟨τ, hτ, first⟩ : ∃ τ, Truth prog x τ ∧ ∀ u < τ, ¬ Truth prog x u :=
    ⟨Nat.find ex, Nat.find_spec ex, fun u hu => Nat.find_min ex hu⟩
  have large := hτ.le
  -- `τ(x + |δ|) = τ(x) + p`
  have hτ' := (shift τ (by omega)).mp hτ
  have first' : ∀ u < τ + p, ¬ Truth prog (x + δ.natAbs) u := by
    intro u hu k
    have := k.le
    refine first (u - p) (by omega) ((shift (u - p) (by omega)).mpr ?_)
    rwa [show u - p + p = u by omega]
  -- the two runs are then in the same configuration
  obtain ⟨y, hy, hs⟩ := blind hM x τ fun u hu => ⟨h u, first u hu⟩
  obtain ⟨z, hz, hs'⟩ := blind hM (x + δ.natAbs) (τ + p) fun u hu => ⟨h u, first' u hu⟩
  obtain rfl : y = 0 := by have := hτ.2; omega
  obtain rfl : z = 0 := by have := hτ'.2; omega
  rw [(per τ (by omega)).1] at hs'
  exact (halts_iff hs).trans (halts_iff hs').symm

/-- Steps 1 to 3: a machine with one register accepts an eventually periodic set. -/
theorem accepted_periodic (hM : Machine 1 prog) : EventuallyPeriodic (Accepted prog) := by
  classical
  by_cases h : ∃ T, prog.length ≤ line prog T
  · have hr := reaches_end hM (Nat.find_spec h) fun u hu => not_le.mp (Nat.find_min h hu)
    exact ⟨Nat.find h + 1, 1, le_rfl, fun x hx =>
      iff_of_true (hr x (by omega)) (hr (x + 1) (by omega))⟩
  · push Not at h
    obtain ⟨t₀, p, hp, δ, per⟩ := periodic h
    by_cases hδ : 0 ≤ δ
    · have hr := not_down hM h hp hδ fun t ht => (per t ht).2
      exact ⟨t₀ + p + 1, 1, le_rfl, fun x hx =>
        iff_of_false (hr x (by omega)) (hr (x + 1) (by omega))⟩
    · exact ⟨t₀ + p + 1, δ.natAbs, by omega, fun x hx =>
        down hM h (by omega) per x (by omega)⟩

/-! ### Step 4: a machine for a given set -/

open Classical in
/-- The line `q_i`. The line `w` has the number `N + d`, and the last line `e` has `N + d + 1`. -/
noncomputable def q (S : Set ℕ) (N d i : ℕ) : Line :=
  .dec 0 (if i + 1 = N + d then N else i + 1) (if i ∈ S then N + d + 1 else N + d)

noncomputable def machine (S : Set ℕ) (N d : ℕ) : Prog :=
  (List.range (N + d)).map (q S N d) ++ [.inc 0 (N + d)]

section
variable {S : Set ℕ} {N d : ℕ}

lemma machine_length : (machine S N d).length = N + d + 1 := by simp [machine]

lemma machine_q {i : ℕ} (hi : i < N + d) : (machine S N d)[i]? = some (q S N d i) := by
  rw [machine, List.getElem?_append_left (by simpa using hi)]
  simp [hi]

lemma machine_w : (machine S N d)[N + d]? = some (.inc 0 (N + d)) := by
  rw [machine, List.getElem?_append_right (by simp)]
  simp

lemma machine_ok (hd : 1 ≤ d) : Machine 1 (machine S N d) := by
  intro l hl
  rw [machine_length]
  simp only [machine, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hl
  rcases hl with ⟨i, hi, rfl⟩ | rfl
  · simp only [q]
    split_ifs <;> omega
  · simp only; omega

/-- The machine subtracts until the register is empty. It is then in a line `q_j` such that the
start is `j`, or `j ≥ N` and the difference is a multiple of `d`. -/
lemma arrive (hd : 1 ≤ d) (c : ℕ) : ∀ i < N + d, ∃ t j k, j < N + d ∧ i + c = j + k * d ∧
    (k = 0 ∨ N ≤ j) ∧ Steps (reg (machine S N d)) t (i, one c) (j, one 0) := by
  induction c with
  | zero => exact fun i hi => ⟨0, i, 0, hi, by simp, .inl rfl, .zero _⟩
  | succ c ih =>
    intro i hi
    have hs : reg (machine S N d) (i, one (c + 1)) =
        some (if i + 1 = N + d then N else i + 1, one c) := by
      simp [reg, machine_q hi, q, update_one, show one (c + 1) 0 = c + 1 from rfl]
    by_cases e : i + 1 = N + d
    · rw [ite_eq_left e] at hs
      obtain ⟨t, j, k, hj, h1, h2, h3⟩ := ih N (by omega)
      refine ⟨_, j, k + 1, hj, by rw [add_mul]; omega, .inr ?_, (Steps.one hs).trans h3⟩
      rcases h2 with rfl | h2 <;> omega
    · rw [ite_eq_right e] at hs
      obtain ⟨t, j, k, hj, h1, h2, h3⟩ := ih (i + 1) (by omega)
      exact ⟨_, j, k, hj, by omega, h2, (Steps.one hs).trans h3⟩

/-- From `q_i` with the empty register it stops exactly if `i ∈ S`. -/
lemma decide_line {i : ℕ} (hi : i < N + d) :
    Halts (reg (machine S N d)) (i, one 0) ↔ i ∈ S := by
  by_cases h : i ∈ S
  · have hs : reg (machine S N d) (i, one 0) = some (N + d + 1, one 0) := by
      simp [reg, machine_q hi, q, h, show one 0 0 = 0 from rfl]
    refine iff_of_true ⟨_, 1, Steps.one hs, ?_⟩ h
    simp [reg, List.getElem?_eq_none machine_length.le]
  · have hs : reg (machine S N d) (i, one 0) = some (N + d, one 0) := by
      simp [reg, machine_q hi, q, h, show one 0 0 = 0 from rfl]
    refine iff_of_false ?_ h
    rw [halts_iff (Steps.one hs)]
    refine not_halts (fun t => (N + d, one t)) fun t => ?_
    induction t with
    | zero => exact .zero _
    | succ t ih =>
      exact ih.succ (by simp [reg, machine_w, update_one, show one t 0 = t from rfl])

/-- Step 4: every eventually periodic set belongs to a machine with one register. -/
theorem machine_accepts (hd : 1 ≤ d) (h : ∀ x ≥ N, x ∈ S ↔ x + d ∈ S) :
    Accepted (machine S N d) = S := by
  ext x
  obtain ⟨t, j, k, hj, e, hk, hs⟩ := arrive (S := S) (N := N) hd x 0 (by omega)
  refine (halts_iff hs).trans ((decide_line hj).trans ?_)
  rw [show x = j + k * d by omega]
  rcases hk with rfl | hN
  · simp
  clear e
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, h _ (by omega), show j + k * d + d = j + (k + 1) * d by ring]
end

/-- logic.machines.one-register.proof. The sets of the starts from which a machine with one
register stops are exactly the eventually periodic sets. -/
theorem one_register (S : Set ℕ) :
    (∃ prog, Machine 1 prog ∧ Accepted prog = S) ↔ EventuallyPeriodic S := by
  constructor
  · rintro ⟨prog, hM, rfl⟩
    exact accepted_periodic hM
  · rintro ⟨N, d, hd, h⟩
    exact ⟨machine S N d, machine_ok hd, machine_accepts hd h⟩

end Arche.Lessons.Next.N13Machines.OneRegister
