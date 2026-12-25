import Arche.Lessons.Next.N13Machines.Shared
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic

/-! Runs with bounded memory, the machine that only counts, and the runs of Collatz
(logic.machines.bounded-run, logic.machines.false-no-repeat, logic.machines.eg-collatz). -/
namespace Arche.Lessons.Next.N13Machines.Runs
open Arche.Lessons.MachinesAndEquations.Shared (Prog Line Machine)
open Arche.Lessons.Next.N13Machines.Shared

variable {C : Type*} {s : Sys C}

/-! ### Runs in general -/

/-- A run of `t + u` steps passes through the configuration that it has after `t` steps. -/
lemma split {t u : ℕ} {c e : C} (h : Steps s (t + u) c e) :
    ∃ d, Steps s t c d ∧ Steps s u d e := by
  induction u generalizing e with
  | zero => exact ⟨e, h, .zero e⟩
  | succ u ih =>
    cases h with
    | succ h hs =>
      obtain ⟨d, h1, h2⟩ := ih h
      exact ⟨d, h1, h2.succ hs⟩

lemma before {t u : ℕ} {c e : C} (h : Steps s t c e) (hu : u ≤ t) : ∃ d, Steps s u c d := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨d, h1, -⟩ := split h
  exact ⟨d, h1⟩

/-- What follows in the run after a configuration that is met at the time `t`. -/
lemma after {t u : ℕ} {c d e : C} (h : Steps s t c d) (k : Steps s (t + u) c e) :
    Steps s u d e := by
  obtain ⟨d', h1, h2⟩ := split k
  exact h.unique h1 ▸ h2

/-- A configuration that is not the last one of the run has a successor in the run. -/
lemma successor {t u : ℕ} {c d e : C} (h : Steps s t c d) (k : Steps s u c e) (l : t < u) :
    ∃ d', s d = some d' ∧ Steps s (t + 1) c d' := by
  obtain ⟨d', hd'⟩ := before k l
  cases after (u := 1) h hd' with
  | succ h0 hs => cases h0; exact ⟨d', hs, hd'⟩

/-- After the final configuration there are no more steps. -/
lemma le_of_stops {t u : ℕ} {c d e : C} (h : StopsIn s t c d) (k : Steps s u c e) : u ≤ t := by
  by_contra l
  obtain ⟨d', hd', -⟩ := successor h.1 k (not_le.mp l)
  rw [h.2] at hd'; cases hd'

/-- A run never stops if and only if it makes `t` steps for every `t`. -/
lemma endless {c : C} : ¬ Halts s c ↔ ∀ t, ∃ d, Steps s t c d := by
  constructor
  · intro h t
    induction t with
    | zero => exact ⟨c, .zero c⟩
    | succ t ih =>
      obtain ⟨d, hd⟩ := ih
      cases e : s d with
      | none => exact (h ⟨d, t, hd, e⟩).elim
      | some d' => exact ⟨d', hd.succ e⟩
  · rintro h ⟨d, t, hd⟩
    obtain ⟨e, he⟩ := h (t + 1)
    have := le_of_stops hd he
    omega

/-! ### logic.machines.bounded-run -/

/-- Step 1, that is (a). If the configuration `d` occurs at the times `i < j`, then the run never
stops, and from `i` on it repeats itself with the period `j - i`. -/
theorem repeated {c d : C} {i j : ℕ} (hi : Steps s i c d) (hj : Steps s j c d) (l : i < j) :
    ¬ Halts s c ∧ ∀ n, i ≤ n → ∀ e, Steps s n c e → Steps s (n + (j - i)) c e := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt l
  -- from `d` the run goes on for `p + 1` steps and is in `d` again
  have loop : Steps s (p + 1) d d := after hi hj
  -- by induction this never ends
  have loops : ∀ m, Steps s (m * (p + 1)) d d := by
    intro m
    induction m with
    | zero => simpa using Steps.zero d
    | succ m ih => simpa [Nat.succ_mul] using ih.trans loop
  refine ⟨endless.mpr fun t => ?_, fun n hn e he => ?_⟩
  · exact before (hi.trans (loops t)) (by nlinarith [Nat.zero_le (t * p)])
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have := hj.trans (after hi he)
    convert this using 1
    omega

/-- The configurations that occur in the run from `c`. -/
def occurring (s : Sys C) (c : C) : Set C := {d | ∃ t, Steps s t c d}

/-- Step 2, that is (b). -/
theorem finitelyMany {c : C} {N : ℕ} (hN : (occurring s c).encard = N) :
    (∃ d, StopsIn s (N - 1) c d) ∨
      (¬ Halts s c ∧ ∃ i j d, i < j ∧ j ≤ N ∧ Steps s i c d ∧ Steps s j c d) := by
  classical
  have fin : (occurring s c).Finite := Set.finite_of_encard_eq_coe hN
  by_cases h : Halts s c
  · left
    obtain ⟨d, t, hd⟩ := h
    have : Nonempty C := ⟨c⟩
    choose! g hg using fun u (hu : u ≤ t) => before hd.1 hu
    -- `c_0, …, c_t` are different by Step 1
    have inj : Set.InjOn g (Finset.range (t + 1)) := by
      have key : ∀ i j, i < j → j ≤ t → g i ≠ g j := fun i j l hj e =>
        (repeated (hg i (by omega)) (e ▸ hg j hj) l).1 ⟨d, t, hd⟩
      intro i hi j hj e
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      rcases lt_trichotomy i j with l | l | l
      · exact (key i j l (by omega) e).elim
      · exact l
      · exact (key j i l (by omega) e.symm).elim
    -- they are all configurations of the run
    have all : occurring s c = ((Finset.range (t + 1)).image g : Finset C) := by
      ext e
      simp only [occurring, Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_range, Set.mem_image,
        Set.mem_Iio]
      constructor
      · rintro ⟨u, hu⟩
        have := le_of_stops hd hu
        exact ⟨u, by omega, (hg u this).unique hu⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, hg u (by omega)⟩
    rw [all, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn inj,
      Finset.card_range] at hN
    have : t + 1 = N := by exact_mod_cast hN
    exact ⟨d, by rwa [← this]⟩
  · right
    refine ⟨h, ?_⟩
    choose g hg using endless.mp h
    -- `N + 1` entries with at most `N` values
    have card : fin.toFinset.card < (Finset.range (N + 1)).card := by
      rw [fin.encard_eq_coe_toFinset_card] at hN
      have : fin.toFinset.card = N := by exact_mod_cast hN
      simp [this]
    obtain ⟨i, hi, j, hj, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to card
      (f := g) (fun u _ => fin.mem_toFinset.mpr ⟨u, hg u⟩)
    simp only [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne ne with l | l
    · exact ⟨i, j, g i, l, by omega, hg i, e ▸ hg j⟩
    · exact ⟨j, i, g j, l, by omega, hg j, e ▸ hg i⟩

/-- The final configurations of a register machine are those out of the lines `0, …, l - 2`. -/
lemma reg_final {prog : Prog} {c : ℕ × (ℕ → ℕ)} : reg prog c = none ↔ prog.length ≤ c.1 := by
  unfold reg
  rcases h : prog[c.1]? with _ | (⟨j, a⟩ | ⟨j, a, b⟩)
  · simpa using h
  · have := (List.getElem?_eq_some_iff.mp h).1
    simpa using this
  · have := (List.getElem?_eq_some_iff.mp h).1
    dsimp only
    split <;> simpa using this

/-- One step of a machine with `k` registers goes to an existing line and does not touch the other
registers. -/
lemma reg_step {k : ℕ} {prog : Prog} (hp : Machine k prog) {c d : ℕ × (ℕ → ℕ)}
    (h : reg prog c = some d) : d.1 ≤ prog.length ∧ ∀ j, k ≤ j → d.2 j = c.2 j := by
  unfold reg at h
  rcases e : prog[c.1]? with _ | (⟨i, a⟩ | ⟨i, a, b⟩) <;> rw [e] at h
  · cases h
  · have := hp _ (List.mem_of_getElem? e)
    cases h
    exact ⟨this.2, fun j hj => Function.update_of_ne (by have := this.1; omega) _ _⟩
  · have := hp _ (List.mem_of_getElem? e)
    dsimp only at h this
    split at h <;> cases h
    · exact ⟨this.2.2.1, fun _ _ => rfl⟩
    · exact ⟨this.2.1, fun j hj => Function.update_of_ne (by have := this.1; omega) _ _⟩

/-- A run that begins in an existing line stays there, so it stops exactly in the last line. -/
lemma reg_line {k : ℕ} {prog : Prog} (hp : Machine k prog) {t : ℕ} {c d : ℕ × (ℕ → ℕ)}
    (hc : c.1 ≤ prog.length) (h : Steps (reg prog) t c d) :
    d.1 ≤ prog.length ∧ (reg prog d = none ↔ d.1 = prog.length) := by
  have : d.1 ≤ prog.length := by
    cases h with
    | zero => exact hc
    | succ _ hs => exact (reg_step hp hs).1
  exact ⟨this, by rw [reg_final]; omega⟩

lemma reg_outside {k : ℕ} {prog : Prog} (hp : Machine k prog) {t : ℕ} {c d : ℕ × (ℕ → ℕ)}
    (h : Steps (reg prog) t c d) : ∀ j, k ≤ j → d.2 j = c.2 j := by
  induction h with
  | zero => exact fun _ _ => rfl
  | succ _ hs ih => exact fun j hj => ((reg_step hp hs).2 j hj).trans (ih j hj)

/-- Step 3. With contents smaller than `B`, a run with more than `(l - 1) B ^ k` steps never stops.
The machine has `l = prog.length + 1` lines. -/
theorem tooLong {k B : ℕ} {prog : Prog} (hp : Machine k prog) {c : ℕ × (ℕ → ℕ)}
    (hB : ∀ t d, Steps (reg prog) t c d → ∀ j < k, d.2 j < B)
    {t : ℕ} {e : ℕ × (ℕ → ℕ)} (he : Steps (reg prog) t c e) (ht : prog.length * B ^ k < t) :
    ¬ Halts (reg prog) c := by
  have ex : ∀ u : Fin t, ∃ d, Steps (reg prog) u c d ∧ d.1 < prog.length := fun u => by
    obtain ⟨d, hd⟩ := before he u.2.le
    obtain ⟨d', hd', -⟩ := successor hd he u.2
    refine ⟨d, hd, not_le.mp fun l => ?_⟩
    rw [reg_final.mpr l] at hd'; cases hd'
  choose g hg hl using ex
  -- the configurations from which a step is made: a line and `k` contents
  let f : Fin t → Fin prog.length × (Fin k → Fin B) := fun u =>
    (⟨(g u).1, hl u⟩, fun j => ⟨(g u).2 j, hB _ _ (hg u) j j.2⟩)
  obtain ⟨i, j, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using ht)
  have eq : g i = g j := by
    refine Prod.ext (congrArg (fun p => (p.1 : ℕ)) e) (funext fun m => ?_)
    by_cases hm : m < k
    · exact congrArg (fun p => ((p.2 ⟨m, hm⟩ : Fin B) : ℕ)) e
    · rw [reg_outside hp (hg i) m (by omega), reg_outside hp (hg j) m (by omega)]
  rcases lt_or_gt_of_ne ne with l | l
  · exact (repeated (hg i) (eq ▸ hg j) l).1
  · exact (repeated (hg j) (eq ▸ hg i) l).1

/-- logic.machines.bounded-run.proof. (a) A repeated configuration means running for ever, with the
period `j - i`. (b) With `N` configurations the run stops after `N - 1` steps, or it never stops
and repeats itself among `c_0, …, c_N`. (c) A register machine with `l = prog.length + 1` lines and
`k` registers whose contents stay smaller than `B` stops after at most `(l - 1) B ^ k` steps or
never. -/
theorem boundedRun :
    (∀ (C : Type*) (s : Sys C) (c : C),
      (∀ i j d, i < j → Steps s i c d → Steps s j c d →
        ¬ Halts s c ∧ ∀ n, i ≤ n → ∀ e, Steps s n c e → Steps s (n + (j - i)) c e) ∧
      (∀ N : ℕ, (occurring s c).encard = N →
        (∃ d, StopsIn s (N - 1) c d) ∨
          (¬ Halts s c ∧ ∃ i j d, i < j ∧ j ≤ N ∧ Steps s i c d ∧ Steps s j c d))) ∧
    (∀ (k B : ℕ) (prog : Prog), Machine k prog → ∀ c : ℕ × (ℕ → ℕ),
      (∀ t d, Steps (reg prog) t c d → ∀ j < k, d.2 j < B) →
        (∃ t ≤ prog.length * B ^ k, ∃ d, StopsIn (reg prog) t c d) ∨ ¬ Halts (reg prog) c) := by
  refine ⟨fun C s c => ⟨fun i j d l hi hj => repeated hi hj l, fun N hN => finitelyMany hN⟩,
    fun k B prog hp c hB => ?_⟩
  by_cases h : Halts (reg prog) c
  · obtain ⟨d, t, hd⟩ := h
    refine .inl ⟨t, not_lt.mp fun l => ?_, d, hd⟩
    exact tooLong hp hB hd.1 l ⟨d, t, hd⟩
  · exact .inr h

/-! ### logic.machines.false-no-repeat -/

/-- The line `R_1 + 1 → 1`, followed by the last line. -/
def counting : Prog := [.inc 0 0]

/-- After `t` steps the machine is in the first line with the content `t`. -/
lemma counting_run (t : ℕ) :
    Steps (reg counting) t (0, fun _ => 0) (0, Function.update (fun _ => 0) 0 t) := by
  induction t with
  | zero => simpa using Steps.zero (s := reg counting) (0, fun _ => 0)
  | succ t ih => exact ih.succ (by simp [reg, counting])

/-- logic.machines.false-no-repeat.witness. The machine has one register and two lines, it is in
the first line with the content `t` at the time `t`, it never stops and never repeats a
configuration. So the claim is false. -/
theorem noRepeat :
    (Machine 1 counting ∧
      (∀ t, Steps (reg counting) t (0, fun _ => 0) (0, Function.update (fun _ => 0) 0 t)) ∧
      ¬ Halts (reg counting) (0, fun _ => 0) ∧
      ∀ i j d, Steps (reg counting) i (0, fun _ => 0) d →
        Steps (reg counting) j (0, fun _ => 0) d → i = j) ∧
    ¬ ∀ (k : ℕ) (prog : Prog), Machine k prog → ∀ x : ℕ → ℕ,
      (∀ i j d, Steps (reg prog) i (0, x) d → Steps (reg prog) j (0, x) d → i = j) →
        Halts (reg prog) (0, x) := by
  have m : Machine 1 counting := by simp [Machine, counting]
  have never : ¬ Halts (reg counting) (0, fun _ => 0) := endless.mpr fun t => ⟨_, counting_run t⟩
  have once : ∀ i j d, Steps (reg counting) i (0, fun _ => 0) d →
      Steps (reg counting) j (0, fun _ => 0) d → i = j := by
    intro i j d hi hj
    have e := ((counting_run i).unique hi).trans ((counting_run j).unique hj).symm
    simpa using congrFun (congrArg Prod.snd e) 0
  exact ⟨⟨m, counting_run, never, once⟩, fun h => never (h 1 counting m _ once)⟩

/-- logic.machines.false-no-repeat.witness, what is true: if only finitely many configurations occur
and none of them twice, then the run stops. -/
theorem noRepeat_true {c : C} (fin : (occurring s c).Finite)
    (once : ∀ i j d, Steps s i c d → Steps s j c d → i = j) : Halts s c := by
  rcases finitelyMany fin.encard_eq_coe_toFinset_card with ⟨d, hd⟩ | ⟨-, i, j, d, l, -, hi, hj⟩
  · exact ⟨d, _, hd⟩
  · exact (l.ne (once i j d hi hj)).elim

/-! ### logic.machines.eg-collatz -/

/-- The run as a computation. -/
def iter (s : Sys C) : ℕ → C → Option C
  | 0, c => some c
  | t + 1, c => (iter s t c).bind s

lemma steps_iff {t : ℕ} {c d : C} : Steps s t c d ↔ iter s t c = some d := by
  constructor
  · intro h
    induction h with
    | zero => rfl
    | succ _ hs ih => simp [iter, ih, hs]
  · intro h
    induction t generalizing d with
    | zero => cases h; exact .zero c
    | succ t ih =>
      obtain ⟨e, he, hs⟩ := Option.bind_eq_some_iff.mp h
      exact (ih he).succ hs

/-- An even `n` goes to `n / 2`, an odd `n > 1` to `3 n + 1`, and `1` is final. -/
def collatz : Sys ℕ+ := fun n =>
  if h : 2 ∣ (n : ℕ) then some ⟨n / 2, Nat.div_pos (Nat.le_of_dvd n.2 h) two_pos⟩
  else if 1 < (n : ℕ) then some ⟨3 * n + 1, Nat.succ_pos _⟩ else none

/-- logic.machines.eg-collatz. The run from `6` is `6, 3, 10, 5, 16, 8, 4, 2, 1` and stops after
`8` steps. The run from `27` stops after `111` steps in `1`, and `9232` is its greatest number. -/
theorem collatzRuns :
    ((List.range 9).map (fun t => iter collatz t 6) =
        [6, 3, 10, 5, 16, 8, 4, 2, 1].map (some : ℕ+ → Option ℕ+) ∧
      StopsIn collatz 8 6 1) ∧
    StopsIn collatz 111 27 1 ∧ (∃ t, Steps collatz t 27 9232) ∧
      ∀ t d, Steps collatz t 27 d → d ≤ 9232 := by
  have stop : StopsIn collatz 111 27 1 := ⟨steps_iff.mpr (by decide +kernel), by decide +kernel⟩
  refine ⟨⟨by decide +kernel, steps_iff.mpr (by decide +kernel), by decide +kernel⟩, stop,
    ⟨77, steps_iff.mpr (by decide +kernel)⟩, fun t d h => ?_⟩
  have small : ∀ t < 112, (iter collatz t 27).all (fun d => decide (d ≤ 9232)) = true := by
    decide +kernel
  have := small t (Nat.lt_succ_of_le (le_of_stops stop h))
  rw [steps_iff.mp h] at this
  simpa using this

end Arche.Lessons.Next.N13Machines.Runs
