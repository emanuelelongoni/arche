import Arche.Lessons.Next.N12Chains.DiceRow
import Arche.Lessons.Next.N12Chains.Forgets

/-!
# The die that is read

The distance from a place `n` to the next die that a walker reads is a chain on `0, …, 5`. It forgets
its start, and its equilibrium gives the chance that a far die is read. The row of dice and the
walkers are those of `DiceRow.lean`; the row may begin at any integer `a`.
-/

set_option autoImplicit false

open Matrix hiding row
open Finset Filter Topology MeasureTheory ProbabilityTheory
open Arche.Lessons.Positive.Stationary Arche.Lessons.Positive.Convergence
open Arche.Lessons.Mixing.Shared (event)
open Arche.Lessons.Next.N12Chains.DiceRow Arche.Lessons.Next.N12Chains.Forgets
noncomputable section
namespace Arche.Lessons.Next.N12Chains.DieIsRead

/-- The distance from `n` to the first place `≥ n` at which the walker from `i` reads a die. -/
def ahead (z : Row) (i n : ℤ) : ℕ := sInf {r : ℕ | n + r ∈ visits z i}

/-- `X_n`, as an element of `{0, …, 5}`; see `state_val`. -/
def state (z : Row) (i n : ℤ) : Fin 6 := Fin.ofNat 6 (ahead z i n)

/-- The matrix: `p_{r,r-1} = 1` for `r ≥ 1`, and `p_{0,s} = 1/6`. -/
def P : Matrix (Fin 6) (Fin 6) ℝ := fun r s =>
  if r = 0 then 1 / 6 else if (s : ℕ) + 1 = r then 1 else 0

/-- From the state `r` one goes to `r - 1`, and from `0` to the number on the die minus one. -/
def go (r v : Fin 6) : Fin 6 := if r = 0 then v else r - 1

/-! ### The states along a fixed row -/

/-- Nobody jumps over six places in a row: a walker who begins at a place `≤ n + 5` visits one of
the places `n, …, n + 5`. The first visited place `≥ n` is one, since the place before it was
at most `n - 1`. -/
lemma window (z : Row) {i n : ℤ} (h : i ≤ n + 5) : ∃ p ∈ visits z i, n ≤ p ∧ p ≤ n + 5 := by
  classical
  have far (k : ℕ) : i + k ≤ (next z)^[k] i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', next]
      have := die_bounds z ((next z)^[k] i)
      push_cast; omega
  have ex : ∃ k : ℕ, n ≤ (next z)^[k] i := ⟨(n - i).toNat, by have := far (n - i).toNat; omega⟩
  refine ⟨_, ⟨Nat.find ex, rfl⟩, Nat.find_spec ex, ?_⟩
  rcases e : Nat.find ex with _ | k
  · exact h
  have before := Nat.find_min ex (m := k) (by omega)
  have := die_bounds z ((next z)^[k] i)
  rw [Function.iterate_succ_apply', next]; omega

lemma ahead_mem (z : Row) {i n : ℤ} (h : i ≤ n + 5) : n + ahead z i n ∈ visits z i := by
  obtain ⟨p, hp, h1, -⟩ := window z h
  exact Nat.sInf_mem (s := {r : ℕ | n + r ∈ visits z i})
    ⟨(p - n).toNat, by simpa [Int.toNat_of_nonneg (sub_nonneg.2 h1)] using hp⟩

lemma ahead_le {z : Row} {i n p : ℤ} (hp : p ∈ visits z i) (h : n ≤ p) :
    (ahead z i n : ℤ) ≤ p - n := by
  have := Nat.sInf_le (s := {r : ℕ | n + r ∈ visits z i}) (m := (p - n).toNat)
    (by simpa [Int.toNat_of_nonneg (sub_nonneg.2 h)] using hp)
  change ahead z i n ≤ _ at this
  omega

lemma ahead_lt (z : Row) {i n : ℤ} (h : i ≤ n + 5) : ahead z i n < 6 := by
  obtain ⟨p, hp, h1, h2⟩ := window z h
  have := ahead_le hp h1; omega

lemma state_val (z : Row) {i n : ℤ} (h : i ≤ n + 5) : (state z i n : ℕ) = ahead z i n :=
  Nat.mod_eq_of_lt (ahead_lt z h)

lemma ahead_eq {z : Row} {i n : ℤ} {r : ℕ} (h : n + r ∈ visits z i)
    (least : ∀ q ∈ visits z i, n ≤ q → n + r ≤ q) : ahead z i n = r := by
  have h1 := ahead_le h (le_add_of_nonneg_right (Int.natCast_nonneg _))
  have h2 := least _ (Nat.sInf_mem (s := {r : ℕ | n + r ∈ visits z i}) ⟨r, h⟩)
    (le_add_of_nonneg_right (Int.natCast_nonneg _))
  change _ ≤ n + (ahead z i n : ℤ) at h2
  omega

/-- The die at `n` is read exactly if `X_n = 0`. -/
lemma state_zero_iff (z : Row) {i n : ℤ} (h : i ≤ n + 5) : state z i n = 0 ↔ n ∈ visits z i := by
  rw [Fin.ext_iff, state_val z h]
  constructor
  · intro e; have := ahead_mem z h; rw [e] at this; simpa using this
  · intro m
    have := ahead_le m le_rfl
    change ahead z i n = 0; omega

/-- The chain begins at `i - a`. -/
lemma state_start (z : Row) {i a : ℤ} (h1 : a ≤ i) (h2 : i ≤ a + 5) :
    ((state z i a : ℕ) : ℤ) = i - a := by
  rw [state_val z h2, ahead_eq (r := (i - a).toNat)]
  · omega
  · rw [show a + ((i - a).toNat : ℤ) = i by omega]; exact self_mem z i
  · intro q hq _; have := le_of_mem hq; omega

/-- Step 1: the next state. -/
lemma state_succ (z : Row) {i n : ℤ} (h : i ≤ n + 5) :
    state z i (n + 1) = go (state z i n) (z n) := by
  have h' : i ≤ n + 1 + 5 := by omega
  have v := state_val z h
  have m := ahead_mem z h
  rw [Fin.ext_iff, state_val z h', go]
  split_ifs with c
  · -- the die at `n` is read, and the next place is `n + Z_n`
    have hn := (state_zero_iff z h).1 c
    apply ahead_eq
    · have := next_mem hn
      rwa [next, die, show n + ((z n : ℤ) + 1) = n + 1 + ((z n : ℕ) : ℤ) by ring] at this
    · intro q hq le
      obtain ⟨k, rfl⟩ := (mem_iff hn (by omega)).1 hq
      cases k with
      | zero => simp at le
      | succ k =>
        rw [Function.iterate_succ_apply]
        have := le_iterate z (next z n) k
        rw [next, die] at this ⊢; omega
  · have dec : ∀ r : Fin 6, r ≠ 0 → ((r - 1 : Fin 6) : ℕ) + 1 = r := by decide
    have d := dec _ c
    rw [v] at d
    apply ahead_eq
    · rwa [show n + 1 + (((state z i n - 1 : Fin 6) : ℕ) : ℤ) = n + ahead z i n by omega]
    · intro q hq le; have := ahead_le hq (n := n) (by omega); omega

/-- `X_n` depends only on the start and on the dice before `n`. -/
lemma state_congr {i a : ℤ} (h1 : a ≤ i) (h2 : i ≤ a + 5) {x y : Row} (k : ℕ)
    (h : ∀ m, a ≤ m → m < a + k → x m = y m) : state x i (a + k) = state y i (a + k) := by
  induction k with
  | zero =>
    have hx := state_start x h1 h2
    have hy := state_start y h1 h2
    simp only [Nat.cast_zero, add_zero]
    exact Fin.ext (by omega)
  | succ k ih =>
    push_cast at h ⊢
    rw [← add_assoc, state_succ x (by omega), state_succ y (by omega),
      ih fun m a1 a2 => h m a1 (by omega), h (a + k) (by omega) (by omega)]

/-! ### The chances -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {D : ℤ → Ω → Fin 6}

/-- Step 1: `Z_n` is independent of all that depends on the dice before `n`. So, whatever happened
before, the chain goes from `r` to `s` with the chance `p_{rs}`. -/
lemma one_step {i a : ℤ} (h : FairOn μ (Set.Ici a) D) (h1 : a ≤ i) (h2 : i ≤ a + 5) (k : ℕ)
    {E : Set Row} (hE : Settled a (a + k) E) (r s : Fin 6) :
    μ.real {ω | row D ω ∈ E ∧ state (row D ω) i (a + k) = r ∧ state (row D ω) i (a + k + 1) = s} =
      μ.real {ω | row D ω ∈ E ∧ state (row D ω) i (a + k) = r} * P r s := by
  have hE' : Settled a (a + k) {z | z ∈ E ∧ state z i (a + k) = r} := fun x y xy =>
    and_congr (hE x y xy) (by rw [state_congr h1 h2 k xy])
  let B : Finset (Fin 6) := {v | go r v = s}
  have e : {ω | row D ω ∈ E ∧ state (row D ω) i (a + k) = r ∧ state (row D ω) i (a + k + 1) = s} =
      {ω | row D ω ∈ {z | z ∈ E ∧ state z i (a + k) = r}} ∩
        {ω | D (a + k) ω ∈ (B : Set (Fin 6))} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, B, coe_filter, mem_univ, true_and, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun q => ?_
    rw [state_succ _ (by omega), q]; rfl
  have card : ∀ r s : Fin 6, #{v | go r v = s} =
      if r = 0 then 1 else if (s : ℕ) + 1 = r then 6 else 0 := by decide
  rw [e, measureReal_def, fresh h hE' (by omega), ENNReal.toReal_mul]
  refine congrArg _ ((die_chance h (Set.mem_Ici.2 (by omega)) B).trans ?_)
  rw [card, P]
  split_ifs <;> norm_num

/-- Part (a) for a row that begins anywhere: a sequence of states has the weight of the chain. -/
theorem law {i a : ℤ} (h : FairOn μ (Set.Ici a) D) (h1 : a ≤ i) (h2 : i ≤ a + 5) (k : ℕ)
    (ρ : ℕ → Fin 6) :
    μ.real {ω | ∀ t ≤ k, state (row D ω) i (a + t) = ρ t} =
      if ((ρ 0 : ℕ) : ℤ) = i - a then ∏ t ∈ range k, P (ρ t) (ρ (t + 1)) else 0 := by
  have := h.indep.isProbabilityMeasure
  induction k with
  | zero =>
    have e (ω : Ω) : state (row D ω) i a = ρ 0 ↔ ((ρ 0 : ℕ) : ℤ) = i - a := by
      have := state_start (row D ω) h1 h2
      rw [Fin.ext_iff]; omega
    by_cases c : ((ρ 0 : ℕ) : ℤ) = i - a <;> simp [e, c]
  | succ k ih =>
    have hE : Settled a (a + k) {z | ∀ t ≤ k, state z i (a + t) = ρ t} := fun x y xy =>
      forall₂_congr fun t ht => by
        rw [state_congr h1 h2 t fun m m1 m2 => xy m m1 (by omega)]
    have s := one_step h h1 h2 k hE (ρ k) (ρ (k + 1))
    have e1 : {ω | row D ω ∈ {z | ∀ t ≤ k, state z i (a + t) = ρ t} ∧
        state (row D ω) i (a + k) = ρ k} = {ω | ∀ t ≤ k, state (row D ω) i (a + t) = ρ t} := by
      ext ω; exact ⟨fun q => q.1, fun q => ⟨q, q k le_rfl⟩⟩
    have e2 : {ω | row D ω ∈ {z | ∀ t ≤ k, state z i (a + t) = ρ t} ∧
        state (row D ω) i (a + k) = ρ k ∧ state (row D ω) i (a + k + 1) = ρ (k + 1)} =
        {ω | ∀ t ≤ k + 1, state (row D ω) i (a + t) = ρ t} := by
      ext ω
      constructor
      · rintro ⟨q, -, l⟩ t ht
        rcases Nat.le_succ_iff.1 ht with ht | rfl
        · exact q t ht
        · push_cast; rw [← add_assoc]; exact l
      · intro q
        refine ⟨fun t ht => q t (by omega), q k (by omega), ?_⟩
        have := q (k + 1) le_rfl
        push_cast at this; rwa [← add_assoc] at this
    rw [e1, e2, ih] at s
    rw [s, prod_range_succ, ite_mul, zero_mul]

/-- The chances at a later time are the entries of the powers of the matrix. -/
theorem power {i a : ℤ} (h : FairOn μ (Set.Ici a) D) (h1 : a ≤ i) (h2 : i ≤ a + 5) {x : Fin 6}
    (hx : ((x : ℕ) : ℤ) = i - a) (k : ℕ) (s : Fin 6) :
    μ.real {ω | state (row D ω) i (a + k) = s} = (P ^ k) x s := by
  have := h.indep.isProbabilityMeasure
  induction k generalizing s with
  | zero =>
    have e (ω : Ω) : state (row D ω) i a = s ↔ x = s := by
      have := state_start (row D ω) h1 h2
      rw [Fin.ext_iff, Fin.ext_iff]; omega
    by_cases c : x = s <;> simp [e, c]
  | succ k ih =>
    have e : {ω | state (row D ω) i (a + (k + 1 : ℕ)) = s} = ⋃ r ∈ (univ : Finset (Fin 6)),
        {ω | row D ω ∈ Set.univ ∧ state (row D ω) i (a + k) = r ∧
          state (row D ω) i (a + k + 1) = s} := by
      ext ω; simp [add_assoc]
    rw [e, measureReal_biUnion_finset, pow_succ, Matrix.mul_apply]
    · refine sum_congr rfl fun r _ => ?_
      rw [one_step h h1 h2 k (fun _ _ _ => Iff.rfl), ← ih]
      simp
    · intro r _ r' _ ne
      exact Set.disjoint_left.mpr fun ω q q' => ne (q.2.1.symm.trans q'.2.1)
    · intro r _
      refine settled_meas (m := a + (k + 1 : ℕ)) (E := {z | z ∈ Set.univ ∧
        state z i (a + k) = r ∧ state z i (a + k + 1) = s}) h fun x y xy => ?_
      have b := state_congr h1 h2 (k + 1) xy
      push_cast at b
      rw [← add_assoc] at b
      simp only [Set.mem_ofPred_eq, b, Set.mem_univ,
        state_congr h1 h2 k fun m m1 m2 => xy m m1 (by push_cast; omega)]

/-- The chance that the die at the place `a + k` is read. -/
lemma read_chance {i a : ℤ} (h : FairOn μ (Set.Ici a) D) (h1 : a ≤ i) (h2 : i ≤ a + 5) {x : Fin 6}
    (hx : ((x : ℕ) : ℤ) = i - a) (k : ℕ) :
    μ.real {ω | a + k ∈ visits (row D ω) i} = (P ^ k) x 0 := by
  rw [← power h h1 h2 hx k 0]
  congr 1; ext ω
  exact (state_zero_iff _ (by omega)).symm

/-! ### The equilibrium and the limit -/

lemma chain : Chain P := by
  refine ⟨fun r s => ?_, fun r => ?_⟩
  · rw [P]; split_ifs <;> norm_num
  · rw [Fin.sum_univ_six]
    simp only [P]
    fin_cases r <;> norm_num [Fin.ext_iff]

/-- Part (b). The equations `π_s = π_{s+1} + π_0 / 6` and `π_5 = π_0 / 6` are solved from the end. -/
theorem stationary (π : Fin 6 → ℝ) :
    (π ∈ simplex (Fin 6) ∧ π ᵥ* P = π) ↔ ∀ r, π r = (6 - (r : ℕ)) / 21 := by
  have eqs : π ᵥ* P = π ↔ (π 0 = π 1 + 1 / 6 * π 0 ∧ π 1 = π 2 + 1 / 6 * π 0 ∧
      π 2 = π 3 + 1 / 6 * π 0 ∧ π 3 = π 4 + 1 / 6 * π 0 ∧ π 4 = π 5 + 1 / 6 * π 0 ∧
      π 5 = 1 / 6 * π 0) := by
    rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
      Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp only [vecMul, dotProduct, Fin.sum_univ_six, P]
    simp [Fin.ext_iff]
    constructor
    · rintro ⟨a, b, c, d, e, f⟩; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨a, b, c, d, e, f⟩; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  rw [eqs]
  constructor
  · rintro ⟨⟨-, tot⟩, e0, e1, e2, e3, e4, e5⟩ r
    rw [Fin.sum_univ_six] at tot
    have p0 : π 0 = 6 / 21 := by linarith
    fin_cases r <;> simp <;> linarith
  · intro h
    refine ⟨⟨fun r => ?_, ?_⟩, ?_⟩
    · have : ((r : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (by omega : (r : ℕ) ≤ 5)
      rw [h]; exact div_nonneg (by linarith) (by norm_num)
    · rw [Fin.sum_univ_six]; simp only [h]; norm_num
    · simp only [h]; norm_num

lemma power_nonneg (m : ℕ) (x y : Fin 6) : 0 ≤ (P ^ m) x y := by
  induction m generalizing x with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact sum_nonneg fun z _ => mul_nonneg (chain.1 x z) (ih z)

/-- Step 3: from `r` the chain can be at `0` after `r` steps, and it can stay there. -/
lemma to_zero (m : ℕ) (r : Fin 6) (h : (r : ℕ) ≤ m) : 0 < (P ^ m) r 0 := by
  induction m generalizing r with
  | zero => rw [show r = 0 from Fin.ext (by simpa using h)]; simp
  | succ m ih =>
    have nn := power_nonneg m
    have via (s : Fin 6) (p : 0 < P r s) (q : (s : ℕ) ≤ m) : 0 < (P ^ (m + 1)) r 0 := by
      rw [pow_succ', Matrix.mul_apply]
      exact sum_pos' (fun t _ => mul_nonneg (chain.1 r t) (nn t 0)) ⟨s, mem_univ _, mul_pos p (ih s q)⟩
    by_cases c : r = 0
    · exact via 0 (by simp [P, c]) (by simp)
    · have dec : ∀ r : Fin 6, r ≠ 0 → ((r - 1 : Fin 6) : ℕ) + 1 = r := by decide
      have d := dec r c
      exact via (r - 1) (by rw [P, ite_eq_right c, ite_eq_left d]; norm_num) (by omega)

/-- Step 3: any two walkers can both be at `0` after five steps, so the chain forgets its start. -/
lemma limit (x : Fin 6) : Tendsto (fun k => (P ^ k) x 0) atTop (𝓝 (2 / 7)) := by
  have meets : Meets P := fun x y => ⟨5, 0, to_zero 5 x (by omega), to_zero 5 y (by omega)⟩
  obtain ⟨π, hπ, st, -, c, θ, -, h0, h1, near⟩ := (forgets chain).2 (Or.inr meets)
  have p0 : π 0 = 2 / 7 := by rw [(stationary π).1 ⟨hπ, st⟩ 0]; norm_num
  have lim : Tendsto (fun t => c * θ ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul c
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) lim)
  have := near x {0} t
  rw [inSet_eq] at this
  simpa [event, p0] using this

/-- A die shows `7/2` on average. -/
lemma mean {A : Set ℤ} (h : FairOn μ A D) {n : ℤ} (hn : n ∈ A) :
    ∫ ω, (die (row D ω) n : ℝ) ∂μ = 7 / 2 := by
  have := h.indep.isProbabilityMeasure
  have m := h.meas n hn
  have e := integral_map (μ := μ) m.aemeasurable (f := fun v : Fin 6 => ((v : ℕ) : ℝ) + 1)
    (Measurable.of_discrete.aestronglyMeasurable)
  have f (v : Fin 6) : (μ.map (D n)).real {v} = 1 / 6 := by
    rw [map_measureReal_apply m (measurableSet_singleton v)]; exact h.fair n hn v
  rw [integral_fintype .of_finite] at e
  simp only [f, smul_eq_mul, Fin.sum_univ_six] at e
  simp only [die, row]
  push_cast
  rw [← e]; norm_num

/-- x.prob.mixing.die-is-read.solution. The dice at the places `1, 2, …` are independent and fair,
and `X_n = state (row D ω) i n` for the walker who begins at `i`. -/
theorem die_is_read (h : FairOn μ {n | 1 ≤ n} D) :
    -- (a)
    (∀ i ∈ Set.Icc (1 : ℤ) 6,
      (∀ n ≥ (1 : ℤ), ∀ ω, ∃ m, IsLeast {p | p ∈ visits (row D ω) i ∧ n ≤ p} m ∧
        ((state (row D ω) i n : ℕ) : ℤ) = m - n) ∧
      ∀ (k : ℕ) (ρ : ℕ → Fin 6), μ.real {ω | ∀ t ≤ k, state (row D ω) i (1 + t) = ρ t} =
        if ((ρ 0 : ℕ) : ℤ) = i - 1 then ∏ t ∈ range k, P (ρ t) (ρ (t + 1)) else 0) ∧
    Chain P ∧
    -- (b)
    (∀ π : Fin 6 → ℝ, (π ∈ simplex (Fin 6) ∧ π ᵥ* P = π) ↔ ∀ r, π r = (6 - (r : ℕ)) / 21) ∧
    -- (c)
    (∀ i ∈ Set.Icc (1 : ℤ) 6,
      Tendsto (fun n : ℕ => μ.real {ω | (n : ℤ) ∈ visits (row D ω) i}) atTop (𝓝 (2 / 7))) ∧
    ∀ n ≥ (1 : ℤ), (2 / 7 : ℝ) = 1 / ∫ ω, (die (row D ω) n : ℝ) ∂μ := by
  have h' : FairOn μ (Set.Ici 1) D := h
  refine ⟨fun i hi => ⟨fun n hn ω => ?_, fun k ρ => law h' hi.1 (by linarith [hi.2]) k ρ⟩, chain,
    stationary, fun i hi => ?_, fun n hn => by rw [mean h hn]; norm_num⟩
  · have b : i ≤ n + 5 := by linarith [hi.2]
    refine ⟨n + ahead (row D ω) i n, ⟨⟨ahead_mem _ b, by omega⟩, fun q hq => ?_⟩, ?_⟩
    · have := ahead_le hq.1 hq.2; omega
    · rw [state_val _ b]; ring
  · obtain ⟨h1, h2⟩ := hi
    rw [← tendsto_add_atTop_iff_nat 1]
    refine (limit ⟨(i - 1).toNat, by omega⟩).congr fun k => ?_
    rw [← read_chance h' h1 (by omega) (by simp only; omega) k]
    simp [add_comm]

end Arche.Lessons.Next.N12Chains.DieIsRead
