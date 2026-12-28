import Arche.Lessons.Next.N13Machines.FracShared
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-!
# Lists of fractions imitate register machines (logic.machines.fractions.proof)

The theorem `fractions` at the end of the file says: for every register machine `prog` with `k`
registers there are a list `L` of positive fractions, a prime `p` and different primes
`r 0, …, r (k - 1)`, all different from `p`, such that for all contents `x`

* the machine started in its first line with `x` halts if and only if `L` halts on
  `p * ∏ i, r i ^ x i`, and
* if the machine stops with the contents `y`, then `L` stops at `∏ i, r i ^ y i`.
-/
namespace Arche.Lessons.Next.N13Machines.Fractions
open Shared FracShared
open Arche.Lessons.MachinesAndEquations.Shared (Prog Line Machine)

/-! ### Step 1. The code -/

/-- Different primes. -/
noncomputable def pr (i : ℕ) : ℕ := Nat.nth Nat.Prime i

lemma pr_prime (i : ℕ) : (pr i).Prime := Nat.prime_nth_prime i

lemma pr_inj {i j : ℕ} (h : pr i = pr j) : i = j :=
  Nat.nth_injective Nat.infinite_setOfPred_prime h

lemma pr_dvd {i j : ℕ} : pr i ∣ pr j ↔ i = j :=
  ⟨fun h => pr_inj ((Nat.prime_dvd_prime_iff_eq (pr_prime i) (pr_prime j)).mp h),
    fun h => h ▸ dvd_rfl⟩

/-- The two primes `p_a` (`e = false`) and `p_a'` (`e = true`) of the line `a`. The primes
`pr 0, …, pr (k - 1)` belong to the registers. -/
noncomputable def mark (k a : ℕ) (e : Bool) : ℕ := pr (k + 2 * a + e.toNat)

lemma mark_prime (k a : ℕ) (e : Bool) : (mark k a e).Prime := pr_prime _

lemma mark_dvd_mark {k a b : ℕ} {e f : Bool} : mark k a e ∣ mark k b f ↔ a = b ∧ e = f := by
  unfold mark
  rw [pr_dvd]
  cases e <;> cases f <;> simp <;> omega

lemma mark_dvd_pr {k a j : ℕ} {e : Bool} (hj : j < k) : ¬ mark k a e ∣ pr j := by
  unfold mark
  rw [pr_dvd]
  omega

lemma pr_dvd_mark {k a j : ℕ} {e : Bool} (hj : j < k) : ¬ pr j ∣ mark k a e := by
  unfold mark
  rw [pr_dvd]
  omega

/-- The contents `x` of the registers as one number. -/
noncomputable def contents (k : ℕ) (x : ℕ → ℕ) : ℕ := ∏ i ∈ Finset.range k, pr i ^ x i

lemma pr_dvd_contents {k i : ℕ} {x : ℕ → ℕ} (h : pr i ∣ contents k x) : i < k ∧ x i ≠ 0 := by
  obtain ⟨j, hj, hd⟩ := (Prime.dvd_finsetProd_iff (pr_prime i).prime _).mp h
  obtain rfl := pr_dvd.mp ((pr_prime i).dvd_of_dvd_pow hd)
  refine ⟨Finset.mem_range.mp hj, fun h0 => (pr_prime i).one_lt.ne' ?_⟩
  simpa [h0] using hd

lemma mark_dvd_contents {k a : ℕ} {e : Bool} {x : ℕ → ℕ} : ¬ mark k a e ∣ contents k x := by
  intro h
  have := (pr_dvd_contents h).1
  omega

/-- Multiplying by `r_j` adds `1` to the register `j`. -/
lemma contents_inc {k j : ℕ} (hj : j < k) (x : ℕ → ℕ) :
    contents k (Function.update x j (x j + 1)) = pr j * contents k x := by
  unfold contents
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hj),
    ← Finset.mul_prod_erase _ (fun i => pr i ^ x i) (Finset.mem_range.mpr hj)]
  rw [Finset.prod_congr rfl (g := fun i => pr i ^ x i) fun i hi => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
  simp only [Function.update_self, pow_succ]
  ring

/-- Dividing by `r_j` subtracts `1`, if the register is not empty. -/
lemma contents_dec {k j : ℕ} (hj : j < k) {x : ℕ → ℕ} (h : x j ≠ 0) :
    contents k x = pr j * contents k (Function.update x j (x j - 1)) := by
  rw [← contents_inc hj]
  congr 1
  simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]

/-! ### Step 2. The fractions -/

/-- The fractions of the line `a`. -/
noncomputable def lineFracs (k : ℕ) (prog : Prog) (a : ℕ) : List Frac :=
  match prog[a]? with
  | some (.inc j b) =>
    [(mark k b true * pr j, mark k a false), (mark k b false * pr j, mark k a true)]
  | some (.dec j b c) =>
    [(mark k b true, mark k a false * pr j), (mark k c true, mark k a false),
      (mark k b false, mark k a true * pr j), (mark k c false, mark k a true)]
  | none => [(1, mark k a false), (1, mark k a true)]

/-- The fractions of all lines, line after line; the last line has the number `prog.length`. -/
noncomputable def fracs (k : ℕ) (prog : Prog) : List Frac :=
  (List.range (prog.length + 1)).flatMap (lineFracs k prog)

lemma fracs_positive (k : ℕ) (prog : Prog) : Positive (fracs k prog) := by
  intro q hq
  obtain ⟨a, -, hq⟩ := List.mem_flatMap.mp hq
  have m := fun a e => (mark_prime k a e).pos
  have r := fun j => (pr_prime j).pos
  unfold lineFracs at hq
  split at hq <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hq <;>
    rcases hq with rfl | rfl | rfl | rfl <;> simp [m, r]

/-- Each denominator contains a prime of its line, and this prime is not in the numerator. This is
where the two primes for each line are needed. -/
lemma marked {k : ℕ} {prog : Prog} (hM : Machine k prog) {a : ℕ} {q : Frac}
    (hq : q ∈ lineFracs k prog a) : ∃ e, mark k a e ∣ q.2 ∧ ¬ mark k a e ∣ q.1 := by
  unfold lineFracs at hq
  split at hq
  next j b hl =>
    have hj : j < k := (hM _ (List.mem_of_getElem? hl)).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨false, dvd_rfl, by simp [(mark_prime k a _).dvd_mul, mark_dvd_mark, mark_dvd_pr hj]⟩
    · exact ⟨true, dvd_rfl, by simp [(mark_prime k a _).dvd_mul, mark_dvd_mark, mark_dvd_pr hj]⟩
  next j b c hl =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨false, dvd_mul_right _ _, by simp [mark_dvd_mark]⟩
    · exact ⟨false, dvd_rfl, by simp [mark_dvd_mark]⟩
    · exact ⟨true, dvd_mul_right _ _, by simp [mark_dvd_mark]⟩
    · exact ⟨true, dvd_rfl, by simp [mark_dvd_mark]⟩
  next =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨false, dvd_rfl, by simpa using (mark_prime k a _).one_lt.ne'⟩
    · exact ⟨true, dvd_rfl, by simpa using (mark_prime k a _).one_lt.ne'⟩

/-- A fraction of the line `a` can only be used if a prime of this line divides the number. -/
lemma usable {k : ℕ} {prog : Prog} (hM : Machine k prog) {a n : ℕ} {q : Frac}
    (hq : q ∈ lineFracs k prog a) (h : q.2 ∣ q.1 * n) : ∃ e, mark k a e ∣ n := by
  obtain ⟨e, h2, h1⟩ := marked hM hq
  exact ⟨e, (((mark_prime k a e).dvd_mul).mp (h2.trans h)).resolve_left h1⟩

/-! ### Step 3. One step for one step -/

/-- If only the part `f a` contains usable elements, the search in the list is a search in `f a`. -/
lemma find_flatMap {A B : Type*} [DecidableEq A] (f : A → List B) (P : B → Bool) (l : List A)
    (a : A) (ha : a ∈ l) (h : ∀ b ≠ a, ∀ q ∈ f b, ¬ P q) {v : B} (hv : (f a).find? P = some v) :
    (l.flatMap f).find? P = some v := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.flatMap_cons, List.find?_append]
    by_cases hb : b = a
    · subst hb; simp [hv]
    · rw [List.find?_eq_none.mpr (h b hb), Option.none_or]
      exact ih ((List.mem_cons.mp ha).resolve_left (Ne.symm hb))

/-- Only the fractions of the line `a` matter for a number that is marked with this line. -/
lemma fracStep_line {k : ℕ} {prog : Prog} (hM : Machine k prog) {a : ℕ} (ha : a ≤ prog.length)
    (e : Bool) (x : ℕ → ℕ) {m : ℕ}
    (h : fracStep (lineFracs k prog a) (mark k a e * contents k x) = some m) :
    fracStep (fracs k prog) (mark k a e * contents k x) = some m := by
  unfold fracStep at h ⊢
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [fracs, find_flatMap _ _ _ a (List.mem_range.mpr (by omega)) ?_ hv, Option.map_some]
  intro b hb q hq hd
  obtain ⟨f, hf⟩ := usable hM hq (of_decide_eq_true hd)
  rcases ((mark_prime k b f).dvd_mul).mp hf with h | h
  · exact hb (mark_dvd_mark.mp h).1
  · exact mark_dvd_contents h

/-- The first fraction is used. -/
lemma fracStep_use {L : List Frac} {a b n m n' : ℕ} (hb : 0 < b) (h : a * n = b * m)
    (h' : m = n') : fracStep ((a, b) :: L) n = some n' := by
  subst h'
  simp [fracStep, h, Nat.mul_div_cancel_left _ hb]

/-- The first fraction cannot be used. -/
lemma fracStep_skip {L : List Frac} {a b n : ℕ} (h : ¬ b ∣ a * n) :
    fracStep ((a, b) :: L) n = fracStep L n := by
  simp [fracStep, h]

lemma step {k : ℕ} {prog : Prog} (hM : Machine k prog) {a b : ℕ} {x y : ℕ → ℕ} (e : Bool)
    (h : reg prog (a, x) = some (b, y)) :
    b ≤ prog.length ∧ fracStep (fracs k prog) (mark k a e * contents k x) =
      some (mark k b (!e) * contents k y) := by
  have pos := fun a e => (mark_prime k a e).pos
  have other : ∀ c, ¬ mark k a (!e) ∣ mark k c e * (mark k a e * contents k x) := fun c => by
    simp [(mark_prime k a _).dvd_mul, mark_dvd_mark, mark_dvd_contents]
  cases hl : prog[a]? with
  | none => simp [reg, hl] at h
  | some i =>
    have ha : a < prog.length := (List.getElem?_eq_some_iff.mp hl).1
    have hi := hM _ (List.mem_of_getElem? hl)
    cases i with
    | inc j c =>
      obtain ⟨hj, hc⟩ := hi
      simp only [reg, hl, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hc, fracStep_line hM ha.le e x ?_⟩
      rw [contents_inc hj]
      simp only [lineFracs, hl]
      cases e
      · exact fracStep_use (m := mark k c true * (pr j * contents k x)) (pos _ _) (by ring) rfl
      · rw [fracStep_skip ?_]
        · exact fracStep_use (m := mark k c false * (pr j * contents k x)) (pos _ _) (by ring) rfl
        · simp [(mark_prime k a _).dvd_mul, mark_dvd_mark, mark_dvd_contents, mark_dvd_pr hj]
    | dec j c d =>
      obtain ⟨hj, hc, hd, -⟩ := hi
      simp only [reg, hl] at h
      by_cases h0 : x j = 0
      · -- the register is empty: the second fraction is used
        simp only [h0, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨hd, fracStep_line hM ha.le e x ?_⟩
        have zero : ∀ f, ¬ mark k a e * pr j ∣ mark k c f * (mark k a e * contents k x) := by
          intro f hdv
          have := (dvd_mul_left _ _).trans hdv
          rw [(pr_prime j).dvd_mul, (pr_prime j).dvd_mul] at this
          rcases this with h | h | h
          · exact pr_dvd_mark hj h
          · exact pr_dvd_mark hj h
          · exact (pr_dvd_contents h).2 h0
        simp only [lineFracs, hl]
        cases e <;> simp only [Bool.not_true, Bool.not_false]
        · rw [fracStep_skip (zero _)]
          exact fracStep_use (pos _ _) (by ring) rfl
        · rw [fracStep_skip fun h => ?_, fracStep_skip fun h => ?_, fracStep_skip (zero _)]
          · exact fracStep_use (pos _ _) (by ring) rfl
          · exact other _ h
          · exact other _ ((dvd_mul_right _ _).trans h)
      · -- the register is not empty: the first fraction is used
        simp only [h0, ite_false, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨hc, fracStep_line hM ha.le e x ?_⟩
        have hx := contents_dec hj h0
        simp only [lineFracs, hl]
        cases e <;> simp only [Bool.not_true, Bool.not_false]
        · exact fracStep_use (Nat.mul_pos (pos _ _) (pr_prime j).pos) (by rw [hx]; ring) rfl
        · rw [fracStep_skip fun h => ?_, fracStep_skip fun h => ?_]
          · exact fracStep_use (Nat.mul_pos (pos _ _) (pr_prime j).pos) (by rw [hx]; ring) rfl
          · exact other _ h
          · exact other _ ((dvd_mul_right _ _).trans h)

/-! ### Step 4. The end -/

/-- The list follows the machine step by step. -/
lemma follow {k : ℕ} {prog : Prog} (hM : Machine k prog) {t : ℕ} {c d : ℕ × (ℕ → ℕ)}
    (h : Steps (reg prog) t c d) (hc : c.1 ≤ prog.length) : d.1 ≤ prog.length ∧
      ∃ e, Steps (fracStep (fracs k prog)) t (mark k c.1 false * contents k c.2)
        (mark k d.1 e * contents k d.2) := by
  induction h with
  | zero => exact ⟨hc, false, .zero _⟩
  | succ _ hs ih =>
    obtain ⟨-, e, he⟩ := ih hc
    obtain ⟨hb, hf⟩ := step hM e hs
    exact ⟨hb, !e, he.succ hf⟩

/-- In the last line the mark is removed. -/
lemma last_step {k : ℕ} {prog : Prog} (hM : Machine k prog) (e : Bool) (x : ℕ → ℕ) :
    fracStep (fracs k prog) (mark k prog.length e * contents k x) = some (contents k x) := by
  apply fracStep_line hM le_rfl
  have hl : prog[prog.length]? = none := by simp
  simp only [lineFracs, hl]
  cases e
  · exact fracStep_use (mark_prime _ _ _).pos (by ring) rfl
  · rw [fracStep_skip ?_]
    · exact fracStep_use (mark_prime _ _ _).pos (by ring) rfl
    · simp [(mark_prime k _ _).dvd_mul, mark_dvd_mark, mark_dvd_contents]

/-- Without a mark no fraction can be used. -/
lemma unmarked {k : ℕ} {prog : Prog} (hM : Machine k prog) (x : ℕ → ℕ) :
    fracStep (fracs k prog) (contents k x) = none := by
  rw [fracStep, Option.map_eq_none_iff, List.find?_eq_none]
  intro q hq hd
  obtain ⟨a, -, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨e, he⟩ := usable hM hq (of_decide_eq_true hd)
  exact mark_dvd_contents he

/-- A machine only stops in its last line. -/
lemma final_line {k : ℕ} {prog : Prog} (hM : Machine k prog) {x : ℕ → ℕ} {c : ℕ × (ℕ → ℕ)}
    (h : StopsAt (reg prog) (0, x) c) : c.1 = prog.length := by
  obtain ⟨t, hs, hf⟩ := h
  refine le_antisymm (follow hM hs (Nat.zero_le _)).1 (not_lt.mp fun hlt => ?_)
  unfold reg at hf
  rw [List.getElem?_eq_getElem hlt] at hf
  cases hi : prog[c.1] with
  | inc j a => simp [hi] at hf
  | dec j a b => by_cases h0 : c.2 j = 0 <;> simp [hi, h0] at hf

/-- A run that does not stop goes on for every number of steps. -/
lemma endless {C : Type*} {s : Sys C} {c : C} (h : ¬ Halts s c) (t : ℕ) : ∃ d, Steps s t c d := by
  induction t with
  | zero => exact ⟨c, .zero c⟩
  | succ t ih =>
    obtain ⟨d, hd⟩ := ih
    cases hs : s d with
    | none => exact absurd ⟨d, t, hd, hs⟩ h
    | some e => exact ⟨e, hd.succ hs⟩

/-- If the machine stops with `y`, the list stops at the number of `y`. -/
lemma stops {k : ℕ} {prog : Prog} (hM : Machine k prog) {x : ℕ → ℕ} {c : ℕ × (ℕ → ℕ)}
    (h : StopsAt (reg prog) (0, x) c) :
    StopsAt (fracStep (fracs k prog)) (mark k 0 false * contents k x) (contents k c.2) := by
  have hl := final_line hM h
  obtain ⟨t, hs, -⟩ := h
  obtain ⟨-, e, he⟩ := follow hM hs (Nat.zero_le _)
  rw [hl] at he
  exact ⟨t + 1, he.succ (last_step hM e c.2), unmarked hM _⟩

/-- **logic.machines.fractions.proof.** For every register machine with `k` registers there are a
list of positive fractions and different primes `p, r 0, …, r (k - 1)` such that the list, started
with `p * ∏ r i ^ x i`, halts exactly if the machine, started with `x`, halts; and if the machine
stops with `y`, the list stops at `∏ r i ^ y i`. -/
theorem fractions (k : ℕ) (prog : Prog) (hM : Machine k prog) :
    ∃ (L : List Frac) (p : ℕ) (r : Fin k → ℕ), Positive L ∧ p.Prime ∧ (∀ i, (r i).Prime) ∧
      Function.Injective r ∧ (∀ i, r i ≠ p) ∧ ∀ x : ℕ → ℕ,
        (Halts (reg prog) (0, x) ↔ Halts (fracStep L) (p * ∏ i, r i ^ x i)) ∧
        ∀ c, StopsAt (reg prog) (0, x) c →
          c.1 = prog.length ∧ StopsAt (fracStep L) (p * ∏ i, r i ^ x i) (∏ i, r i ^ c.2 i) := by
  refine ⟨fracs k prog, mark k 0 false, fun i => pr i, fracs_positive k prog, mark_prime _ _ _,
    fun i => pr_prime i, fun i j h => Fin.ext (pr_inj h),
    fun i h => pr_dvd_mark i.2 (dvd_of_eq h), fun x => ?_⟩
  have code : ∀ y : ℕ → ℕ, ∏ i : Fin k, pr i ^ y i = contents k y := fun y =>
    (Finset.prod_range fun i => pr i ^ y i).symm
  simp only [code]
  refine ⟨⟨fun ⟨c, hc⟩ => ⟨_, stops hM hc⟩, fun ⟨d, t, hd, hf⟩ => ?_⟩,
    fun c hc => ⟨final_line hM hc, stops hM hc⟩⟩
  -- If the machine never stops, neither does the list.
  by_contra hn
  obtain ⟨c, hc⟩ := endless hn (t + 1)
  obtain ⟨-, e, he⟩ := follow hM hc (Nat.zero_le _)
  cases he with
  | succ h1 h2 => rw [← hd.unique h1, hf] at h2; cases h2

end Arche.Lessons.Next.N13Machines.Fractions
