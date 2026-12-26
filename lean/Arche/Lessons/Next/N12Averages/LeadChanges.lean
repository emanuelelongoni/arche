import Arche.Lessons.LimitTheorems.ZeroOne
import Arche.Lessons.Next.N12Averages.Lead
import Arche.Lessons.Next.N12Averages.ManyFromOne

/-!
# The lead changes for ever

The space `C` of endless tossing comes from `Arche.Lessons.Next.N12Chance.Endless`, the lead of a
finite set of tosses from `Arche.Lessons.Next.N12Averages.Lead`. The tosses are numbered from `0`,
and `true` is heads. `D n` is the lead after the first `n` tosses.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Averages.LeadChanges
open _root_.MeasureTheory ProbabilityTheory Set Filter
open Arche.Lessons.Next.N12Chance
open Arche.Lessons.Next.N12Chance.Endless
open Arche.Lessons.Next.N12Chance.EveryWord (OccursAt nowhere toss_nowhere)
open Arche.Lessons.Next.N12Averages.Lead (lead heads tails)
open Arche.Lessons.Next.N12Averages.ManyFromOne (measurable_toss tosses_indep)

/-- The number of heads minus the number of tails among the first `n` tosses. -/
def D (n : ℕ) (x : C) : ℤ := lead (fun i (x : C) => x i) (Finset.range n) x

/-- `1` for heads and `-1` for tails. -/
def s (b : Bool) : ℤ := if b then 1 else -1

lemma D_zero (x : C) : D 0 x = 0 := by simp [D, lead, heads, tails]

/-- The sequence changes by `1` or `-1` in each step. -/
lemma D_succ (n : ℕ) (x : C) : D (n + 1) x = D n x + s (x n) := by
  unfold D lead heads tails
  rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
  cases h : x n <;> simp [s, h] <;> ring

lemma s_abs (b : Bool) : s b = 1 ∨ s b = -1 := by cases b <;> simp [s]

lemma D_le (n : ℕ) (x : C) : |D n x| ≤ n := by
  induction n with
  | zero => simp [D_zero]
  | succ n ih =>
    rw [D_succ]
    rw [abs_le] at ih ⊢
    rcases s_abs (x n) with h | h <;> rw [h] <;> push_cast <;> omega

/-! ## Step 1: the lead is unbounded -/

/-- After a word of `r` heads the lead has grown by `r`. -/
lemma after_heads {k : ℕ} {x : C} {j : ℕ} (h : OccursAt (fun _ : Fin k => true) x j) :
    ∀ r ≤ k, D (j + r) x = D j x + r := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    intro hr
    have t : x (j + r) = true := h ⟨r, hr⟩
    rw [← add_assoc, D_succ, ih (by omega), t]
    simp [s, add_assoc]

/-- Step 1. Almost surely the numbers `|D_n|` are unbounded. -/
lemma unbounded : ∀ᵐ x ∂toss, ∀ K : ℕ, ∃ n, (K : ℤ) < |D n x| := by
  refine ae_all_iff.2 fun K => ?_
  -- the word of `2 K + 1` heads occurs somewhere
  have h := measure_eq_zero_iff_ae_notMem.1 (toss_nowhere fun _ : Fin (2 * K + 1) => true)
  filter_upwards [h] with x hx
  simp only [nowhere, mem_ofPred_eq, not_forall, not_not] at hx
  obtain ⟨j, hj⟩ := hx
  by_cases c : (K : ℤ) < |D j x|
  · exact ⟨j, c⟩
  · refine ⟨j + (2 * K + 1), ?_⟩
    rw [after_heads hj _ le_rfl]
    have := (abs_le.1 (not_lt.1 c)).1
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    push_cast
    omega

/-! ## Step 2: both sides have the same chance -/

/-- The event that the numbers `D_n` have no upper bound. -/
def A : Set C := {x | ∀ z : ℤ, ∃ n, z < D n x}

/-- The event that the numbers `D_n` have no lower bound. -/
def B : Set C := {x | ∀ z : ℤ, ∃ n, D n x < z}

lemma measurable_D (n : ℕ) : Measurable (D n) := by
  induction n with
  | zero => rw [funext D_zero]; exact measurable_const
  | succ n ih =>
    rw [funext (D_succ n)]
    exact ih.add ((measurable_of_finite s).comp (measurable_toss n))

lemma measurableSet_A : MeasurableSet A := by
  have : A = ⋂ z : ℤ, ⋃ n, {x | z < D n x} := by ext; simp [A]
  rw [this]
  exact .iInter fun z => .iUnion fun n => measurable_D n measurableSet_Ioi

/-- `P(A ∪ B) = 1`. -/
lemma union : toss (A ∪ B) = 1 := by
  have h : ∀ᵐ x ∂toss, x ∈ A ∪ B := by
    filter_upwards [unbounded] with x hx
    by_contra c
    simp only [A, B, mem_union, mem_ofPred_eq, not_or, not_forall, not_exists, not_lt] at c
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := c
    obtain ⟨n, hn⟩ := hx (u.natAbs + v.natAbs)
    have h1 := hu n
    have h2 := hv n
    rcases lt_abs.1 hn with k | k <;> omega
  rw [← measure_univ (μ := toss)]
  exact measure_congr (eventuallyEqSet_univ.2 h)

/-- The map `σ` that exchanges heads and tails at all places. -/
def σ (x : C) : C := fun i => !(x i)

lemma measurable_σ : Measurable σ := by
  refine measurable_generateFrom ?_
  rintro _ ⟨n, w, rfl⟩
  have : σ ⁻¹' cyl w = cyl fun i => !(w i) := by
    ext x
    refine forall_congr' fun i => ?_
    change (!(x i)) = w i ↔ x i = !(w i)
    cases x i <;> cases w i <;> simp
  rw [this]
  exact measurableSet_cyl _

/-- `σ` commutes with the turning over of a single toss. -/
lemma σ_flip (k : ℕ) (x : C) : σ (Endless.flip k x) = Endless.flip k (σ x) := by
  funext i
  by_cases h : i = k <;> simp [σ, Endless.flip, h]

/-- The probability `Q(E) = P(σ⁻¹(E))` does not change if a single toss is turned over. So it
is `P`, the only such probability. -/
lemma map_σ : toss.map σ = toss := by
  obtain ⟨P, ⟨_, only⟩, _⟩ := endless
  have inv : Invariant (toss.map σ) := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_σ.aemeasurable).2 inferInstance,
      fun k E hE => ?_⟩
    have mE : MeasurableSet (Endless.flip k '' E) := by rw [image_flip]; exact measurable_flip k hE
    rw [Measure.map_apply measurable_σ mE, Measure.map_apply measurable_σ hE,
      ← toss_invariant.2 k _ (measurable_σ hE)]
    congr 1
    rw [image_flip, image_flip]
    ext x
    simp only [mem_preimage, σ_flip]
  rw [only _ inv, ← only _ toss_invariant]

lemma D_σ (n : ℕ) (x : C) : D n (σ x) = -D n x := by
  induction n with
  | zero => simp [D_zero]
  | succ n ih =>
    rw [D_succ, D_succ, ih]
    have : s (σ x n) = -s (x n) := by
      change s (!(x n)) = _
      cases x n <;> simp [s]
    rw [this]; ring

/-- `σ` exchanges `A` and `B`. -/
lemma preimage_A : σ ⁻¹' A = B := by
  ext x
  simp only [A, B, mem_preimage, mem_ofPred_eq, D_σ]
  constructor
  · intro h z
    obtain ⟨n, hn⟩ := h (-z)
    exact ⟨n, by omega⟩
  · intro h z
    obtain ⟨n, hn⟩ := h (-z)
    exact ⟨n, by omega⟩

/-- `P(A) = P(B)`. -/
lemma same : toss A = toss B := by
  conv_lhs => rw [← map_σ]
  rw [Measure.map_apply measurable_σ measurableSet_A, preimage_A]

/-- `P(A) ≥ 1/2`; here only `P(A) ≠ 0` is used. -/
lemma half : 2⁻¹ ≤ toss A := by
  have h : 1 ≤ toss A + toss A := by
    calc 1 = toss (A ∪ B) := union.symm
      _ ≤ toss A + toss B := measure_union_le _ _
      _ = toss A + toss A := by rw [same]
  rw [← two_mul] at h
  rw [ENNReal.inv_le_iff_le_mul (by simp) (by simp)]
  simpa using h

/-! ## Step 3: the chance is one -/

/-- The tosses after the first `n`. -/
def later (n : ℕ) (x : C) : C := fun i => x (n + i)

/-- The first `n` tosses change all later values by the same number. -/
lemma D_add (n k : ℕ) (x : C) : D (n + k) x = D n x + D k (later n x) := by
  induction k with
  | zero => simp [D_zero]
  | succ k ih =>
    rw [← add_assoc, D_succ, D_succ, ih, add_assoc]
    rfl

/-- Whether `A` happens is determined by the tosses after the first `n`. -/
lemma A_later (n : ℕ) : A = {x : C | ∀ z : ℤ, ∃ k, z < D k (later n x)} := by
  ext x
  simp only [A, mem_ofPred_eq]
  constructor
  · intro h z
    obtain ⟨l, hl⟩ := h (max (z + D n x) n)
    -- the values up to the time `n` are at most `n`
    have hn : n < l := by
      by_contra c
      have := (abs_le.1 (D_le l x)).2
      omega
    refine ⟨l - n, ?_⟩
    have := D_add n (l - n) x
    rw [Nat.add_sub_cancel' hn.le] at this
    omega
  · intro h z
    obtain ⟨k, hk⟩ := h (z - D n x)
    exact ⟨n + k, by rw [D_add]; omega⟩

/-- The events that are determined by the toss `i`. -/
@[instance_reducible]
def field (i : ℕ) : MeasurableSpace C := MeasurableSpace.comap (fun x : C => x i) inferInstance

lemma A_tail (n : ℕ) : MeasurableSet[⨆ i ∈ Ici n, field i] A := by
  have one (i : ℕ) : Measurable[⨆ i ∈ Ici n, field i] fun x : C => x (n + i) :=
    (comap_measurable (fun x : C => x (n + i))).mono
      (le_iSup₂ (f := fun i (_ : i ∈ Ici n) => field i) (n + i) (Nat.le_add_right n i)) le_rfl
  have all (k : ℕ) : Measurable[⨆ i ∈ Ici n, field i] fun x : C => D k (later n x) := by
    induction k with
    | zero => simp only [D_zero]; exact measurable_const
    | succ k ih =>
      simp only [D_succ]
      exact ih.add ((measurable_of_finite s).comp (one k))
  have e : A = ⋂ z : ℤ, ⋃ k, {x : C | z < D k (later n x)} := by
    rw [A_later n]; ext; simp
  rw [e]
  exact MeasurableSet.iInter fun z => MeasurableSet.iUnion fun k => all k measurableSet_Ioi

/-- Step 3. `P(A) = P(B) = 1`, by the zero-one law. -/
lemma one : toss A = 1 ∧ toss B = 1 := by
  have zo := Arche.Lessons.LimitTheorems.ZeroOne.tailEvent (μ := toss) (m := field)
    (fun i => (measurable_toss i).comap_le) (tosses_indep toss_invariant) A_tail
  have a : toss A = 1 := zo.resolve_left fun z => by
    have := half
    rw [z] at this
    simp at this
  exact ⟨a, same ▸ a⟩

/-! ## Step 4: every integer -/

/-- A sequence that changes by `1` or `-1` in each step takes each value in between. -/
lemma between (x : C) (z : ℤ) {a b : ℕ} (ab : a ≤ b) (ha : z < D a x) (hb : D b x < z) :
    ∃ n, a ≤ n ∧ D n x = z := by
  induction b, ab using Nat.le_induction with
  | base => omega
  | succ b ab ih =>
    rcases lt_trichotomy (D b x) z with h | h | h
    · exact ih h
    · exact ⟨b, ab, h⟩
    · rw [D_succ] at hb
      rcases s_abs (x b) with k | k <;> omega

/-- Step 4. -/
lemma every {x : C} (hA : x ∈ A) (hB : x ∈ B) (z : ℤ) : {n | 1 ≤ n ∧ D n x = z}.Infinite := by
  refine infinite_of_not_bddAbove ?_
  rintro ⟨N, hN⟩
  -- the values up to the time `t` lie between `-t` and `t`
  obtain ⟨a, ha⟩ := hA (max z (N + 1))
  have Na : N + 1 < a := by
    by_contra c
    have := (abs_le.1 (D_le a x)).2
    omega
  obtain ⟨b, hb⟩ := hB (min z (-a))
  have ab : a < b := by
    by_contra c
    have := (abs_le.1 (D_le b x)).1
    omega
  obtain ⟨n, hn, e⟩ := between x z ab.le (by omega) (by omega)
  have := hN ⟨by omega, e⟩
  omega

/-- Certifies `prob.averages.lead-changes.proof`. Let `P` be the probability of endless fair
tosses, that is, the one that no turning over of a toss changes. Almost surely the sequence
`D_1, D_2, …` takes each integer as a value infinitely often. In particular almost surely `D_n = 0`
for infinitely many `n`. -/
theorem lead_changes (P : Measure C) (hP : Invariant P) :
    (∀ᵐ x ∂P, ∀ z : ℤ, {n | 1 ≤ n ∧ D n x = z}.Infinite) ∧
    ∀ᵐ x ∂P, {n | 1 ≤ n ∧ D n x = 0}.Infinite := by
  have e : P = toss := by
    obtain ⟨Q, ⟨_, only⟩, _⟩ := endless
    rw [only P hP, only toss toss_invariant]
  have all : ∀ᵐ x ∂P, ∀ z : ℤ, {n | 1 ≤ n ∧ D n x = z}.Infinite := by
    rw [e]
    have mB : MeasurableSet B := preimage_A ▸ measurable_σ measurableSet_A
    filter_upwards [(mem_ae_iff_prob_eq_one measurableSet_A).2 one.1,
      (mem_ae_iff_prob_eq_one mB).2 one.2] with x hA hB using every hA hB
  exact ⟨all, all.mono fun x h => h 0⟩

end Arche.Lessons.Next.N12Averages.LeadChanges
