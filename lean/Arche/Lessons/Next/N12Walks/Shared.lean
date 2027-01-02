import Arche.Lessons.Next.N12Averages.Lead
import Mathlib.Probability.Independence.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

/-!
# The fair walk on the line

The walk is made from independent fair tosses `X 0, X 1, …` on any probability space
(`FairTosses` of the file `N12Averages/Lead.lean`): heads is a step `1` and tails a step `-1`.
A path is the whole sequence of results. An event that is settled by the first `m` results has the
same chance for every such sequence of tosses, namely the share of the `2 ^ m` equally likely
beginnings. Events about different blocks of tosses are independent.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Walks.Shared
open MeasureTheory ProbabilityTheory Finset
open Arche.Lessons.Next.N12Averages.Lead (FairTosses lead heads lead_eq heads_law tail)

/-- `a_n = (2n choose n) / 4^n`. -/
def a (n : ℕ) : ℝ := ((2 * n).choose n : ℝ) / 4 ^ n

/-- The position after `t` steps: a step is `1` for heads and `-1` for tails. -/
def pos (x : ℕ → Bool) (t : ℕ) : ℤ := ∑ i ∈ range t, if x i then 1 else -1

@[simp] lemma pos_zero (x : ℕ → Bool) : pos x 0 = 0 := by simp [pos]

lemma pos_succ (x : ℕ → Bool) (t : ℕ) : pos x (t + 1) = pos x t + if x t then 1 else -1 := by
  simp [pos, sum_range_succ]

/-- The path without its first `m` steps. -/
def later (m : ℕ) (x : ℕ → Bool) : ℕ → Bool := fun i => x (m + i)

lemma pos_add (x : ℕ → Bool) (m t : ℕ) : pos x (m + t) = pos x m + pos (later m x) t := by
  rw [pos, sum_range_add]; rfl

lemma pos_congr {x y : ℕ → Bool} {m t : ℕ} (h : ∀ i < m, x i = y i) (ht : t ≤ m) :
    pos x t = pos y t :=
  sum_congr rfl fun i hi => by rw [h i ((mem_range.1 hi).trans_le ht)]

lemma pos_parity (x : ℕ → Bool) (t : ℕ) : ∃ k : ℤ, pos x t = t + 2 * k := by
  induction t with
  | zero => exact ⟨0, by simp⟩
  | succ t ih =>
    obtain ⟨k, hk⟩ := ih
    rw [pos_succ, hk]
    split
    · exact ⟨k, by push_cast; ring⟩
    · exact ⟨k - 1, by push_cast; ring⟩

/-- The walk can be at `0` only after an even number of steps. -/
lemma even_of_home {x : ℕ → Bool} {t : ℕ} (h : pos x t = 0) : Even t := by
  obtain ⟨k, hk⟩ := pos_parity x t
  rw [Nat.even_iff]; omega

/-- The set `E` of paths is settled by the first `m` steps. -/
def Upto (m : ℕ) (E : Set (ℕ → Bool)) : Prop :=
  ∀ x y : ℕ → Bool, (∀ i < m, x i = y i) → (x ∈ E ↔ y ∈ E)

lemma Upto.mono {m n : ℕ} {E : Set (ℕ → Bool)} (h : Upto m E) (mn : m ≤ n) : Upto n E :=
  fun x y k => h x y fun i hi => k i (hi.trans_le mn)

/-- A finite beginning, continued by tails. -/
def ext {m : ℕ} (w : Fin m → Bool) : ℕ → Bool := fun i => if h : i < m then w ⟨i, h⟩ else false

open Classical in
/-- The number of the beginnings of length `m` in `E`. -/
def count (m : ℕ) (E : Set (ℕ → Bool)) : ℕ := #{w : Fin m → Bool | ext w ∈ E}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Bool}

/-- The event that the path of the tosses `X` lies in `E`. -/
def ev (X : ℕ → Ω → Bool) (E : Set (ℕ → Bool)) : Set Ω := {ω | (fun i => X i ω) ∈ E}

omit [MeasurableSpace Ω] in
lemma ev_finset {m : ℕ} {E : Set (ℕ → Bool)} (hE : Upto m E) (X : ℕ → Ω → Bool) :
    ev X E = (fun ω (i : Fin m) => X i ω) ⁻¹' {w | ext w ∈ E} := by
  ext ω
  exact hE _ _ fun i hi => by simp [ext, hi]

lemma begin_meas (h : FairTosses μ X) (m : ℕ) : Measurable fun ω (i : Fin m) => X i ω :=
  Measurable.of_eval fun i => h.meas i

lemma ev_meas (h : FairTosses μ X) {m : ℕ} {E : Set (ℕ → Bool)} (hE : Upto m E) :
    MeasurableSet (ev X E) := by
  rw [ev_finset hE]
  exact begin_meas h m (Set.toFinite _).measurableSet

variable [IsProbabilityMeasure μ]

/-- Each beginning of length `m` has the chance `1 / 2^m`. -/
lemma word (h : FairTosses μ X) {m : ℕ} (w : Fin m → Bool) :
    μ.real ((fun ω (i : Fin m) => X i ω) ⁻¹' {w}) = 1 / 2 ^ m := by
  have e : (fun ω (i : Fin m) => X i ω) ⁻¹' {w} = ⋂ i ∈ range m, {ω | X i ω = ext w i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_iInter, mem_range,
      Set.mem_ofPred_eq]
    exact ⟨fun k i hi => by simpa [ext, hi] using k ⟨i, hi⟩,
      fun k i => by simpa [ext, i.2] using k i i.2⟩
  have k := h.indep.meas_biInter (S := range m) (s := fun i => {ω | X i ω = ext w i})
    fun _ _ => ⟨{ext w _}, measurableSet_singleton _, rfl⟩
  rw [e, measureReal_def, k, ENNReal.toReal_prod]
  rw [prod_congr rfl (g := fun _ => (1 / 2 : ℝ)) fun i _ => ?_]
  · simp
  · cases c : ext w i
    · simpa [measureReal_def] using tail i h
    · simpa [measureReal_def] using h.heads i

/-- The chance of an event that is settled by `m` steps is the share of the beginnings. -/
theorem chance (h : FairTosses μ X) {m : ℕ} {E : Set (ℕ → Bool)} (hE : Upto m E) :
    μ.real (ev X E) = count m E / 2 ^ m := by
  classical
  have e : ev X E = ⋃ w ∈ ({w | ext w ∈ E} : Finset (Fin m → Bool)),
      (fun ω (i : Fin m) => X i ω) ⁻¹' {w} := by
    rw [ev_finset hE]; ext ω; simp
  rw [e, measureReal_biUnion_finset]
  · simp_rw [word h]
    simp [count, div_eq_mul_inv]
  · intro w _ w' _ ne
    exact Disjoint.preimage _ (Set.disjoint_singleton.2 ne)
  · intro w _
    exact begin_meas h m (measurableSet_singleton _)

omit [IsProbabilityMeasure μ] in
/-- The later steps are a walk of their own. -/
lemma later_fair (h : FairTosses μ X) (m : ℕ) : FairTosses μ fun i => X (m + i) where
  meas _ := h.meas _
  indep := h.indep.precomp (add_right_injective m)
  heads _ := h.heads _

/-- The cut after `m` steps: an event about the first `m` steps and one about the later steps,
taken as a walk of their own, are independent, and the second has the chance that it has for the
walk itself. -/
theorem cut (h : FairTosses μ X) {m n : ℕ} {A B : Set (ℕ → Bool)} (hA : Upto m A)
    (hB : Upto n B) :
    μ.real (ev X {x | x ∈ A ∧ later m x ∈ B}) = μ.real (ev X A) * μ.real (ev X B) := by
  have same : μ.real (ev (fun i => X (m + i)) B) = μ.real (ev X B) := by
    rw [chance (later_fair h m) hB, chance h hB]
  have e : ev X {x | x ∈ A ∧ later m x ∈ B} = ev X A ∩ ev (fun i => X (m + i)) B := rfl
  have ind : IndepFun (fun ω (i : Fin m) => X i ω) (fun ω (i : Fin n) => X (m + i) ω) μ := by
    have k := h.indep.indepFun_finset (range m) (Ico m (m + n))
      (disjoint_left.2 fun i a b => by simp at a b; omega) h.meas
    exact k.comp (φ := fun u (i : Fin m) => u ⟨i, by simp⟩)
      (ψ := fun u (i : Fin n) => u ⟨m + i, by simp⟩)
      (Measurable.of_eval fun _ => measurable_pi_apply _)
      (Measurable.of_eval fun _ => measurable_pi_apply _)
  rw [e, ← same, ev_finset hA, ev_finset hB, measureReal_def,
    ind.measure_inter_preimage_eq_mul _ _ (Set.toFinite _).measurableSet
      (Set.toFinite _).measurableSet, ENNReal.toReal_mul]
  rfl

/-- Heads and tails exchanged. -/
def swap (x : ℕ → Bool) : ℕ → Bool := fun i => !x i

lemma pos_swap (x : ℕ → Bool) (t : ℕ) : pos (swap x) t = -pos x t := by
  rw [pos, pos, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by cases h : x i <;> simp [swap, h]

/-- An event keeps its chance if heads and tails are exchanged. -/
theorem symmetric (h : FairTosses μ X) {m : ℕ} {E : Set (ℕ → Bool)} (hE : Upto m E) :
    μ.real (ev X {x | swap x ∈ E}) = μ.real (ev X E) := by
  have k : FairTosses μ fun i ω => !X i ω :=
    ⟨fun i => (measurable_of_finite Bool.not).comp (h.meas i),
      h.indep.comp (fun _ => Bool.not) fun _ => measurable_of_finite _,
      fun i => by simpa using tail i h⟩
  rw [chance h hE, ← chance k hE]
  rfl

omit [MeasurableSpace Ω] in
lemma pos_lead (X : ℕ → Ω → Bool) (t : ℕ) (ω : Ω) :
    pos (fun i => X i ω) t = lead X (range t) ω := by
  have k (i) : (if X i ω then 1 else -1 : ℤ) =
      (if X i ω = true then 1 else 0) - (if X i ω = false then 1 else 0) := by
    cases X i ω <;> simp
  simp_rw [pos, k, sum_sub_distrib, sum_boole]
  simp [lead, heads, N12Averages.Lead.tails]

/-- After `2n` steps the walk is at `0` with the chance `a_n`. -/
theorem home (h : FairTosses μ X) (n : ℕ) : μ.real {ω | pos (fun i => X i ω) (2 * n) = 0} = a n := by
  have e : {ω | pos (fun i => X i ω) (2 * n) = 0} = {ω | heads X (range (2 * n)) ω = n} := by
    ext ω
    simp only [Set.mem_ofPred_eq, pos_lead, lead_eq, card_range]
    push_cast
    omega
  rw [e, heads_law _ h, card_range, a, pow_mul]
  norm_num

end Arche.Lessons.Next.N12Walks.Shared
