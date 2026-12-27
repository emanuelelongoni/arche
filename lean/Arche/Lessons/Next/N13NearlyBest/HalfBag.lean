import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
# Greed with a second look

Packing a bag in the order of the ratios of value and weight.
-/

namespace Arche.Lessons.Next.N13NearlyBest.HalfBag

open Finset

variable {n : ℕ}

/-- The largest value of a set of things that fits into the bag. -/
def IsOpt (w v : Fin n → ℕ) (W opt : ℕ) : Prop :=
  IsGreatest {x | ∃ I : Finset (Fin n), ∑ i ∈ I, w i ≤ W ∧ ∑ i ∈ I, v i = x} opt

/-- The first `j` things. -/
def first (n j : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < j

/-- The things `0, …, j - 1` are packed: they fit, and either all things are packed or the thing
`j` does not fit any more. -/
def Packed (w : Fin n → ℕ) (W j : ℕ) : Prop :=
  j ≤ n ∧ ∑ i ∈ first n j, w i ≤ W ∧ ∀ h : j < n, W < ∑ i ∈ first n j, w i + w ⟨j, h⟩

/-- The input: positive weights and values, each thing fits, and the ratios do not increase. -/
structure Input (w v : Fin n → ℕ) (W : ℕ) : Prop where
  one : 1 ≤ n
  wpos : ∀ i, 0 < w i
  vpos : ∀ i, 0 < v i
  fits : ∀ i, w i ≤ W
  sorted : ∀ i j, i ≤ j → (v j : ℝ) / w j ≤ (v i : ℝ) / w i

lemma first_succ (j : Fin n) : first n (j + 1) = insert j (first n j) := by
  ext i; simp only [first, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega

lemma sum_first (f : Fin n → ℕ) (j : Fin n) :
    ∑ i ∈ first n (j + 1), f i = ∑ i ∈ first n j, f i + f j := by
  rw [first_succ, sum_insert (by simp [first]), add_comm]

/-- Exactly one number of things is packed. -/
lemma packed_unique (w : Fin n → ℕ) (W : ℕ) : ∃! j, Packed w W j := by
  classical
  have mono {i j : ℕ} (h : i ≤ j) : ∑ x ∈ first n i, w x ≤ ∑ x ∈ first n j, w x :=
    sum_le_sum_of_subset fun x hx => by
      simp only [first, mem_filter, mem_univ, true_and] at hx ⊢; omega
  let p (j : ℕ) : Prop := ∀ h : j < n, W < ∑ i ∈ first n j, w i + w ⟨j, h⟩
  have ex : ∃ j, p j := ⟨n, fun h => absurd h (lt_irrefl n)⟩
  have fits : ∑ i ∈ first n (Nat.find ex), w i ≤ W := by
    rcases h : Nat.find ex with _ | m
    · simp [first]
    · have := Nat.find_min ex (m := m) (by omega)
      simp only [p, not_forall, not_lt] at this
      obtain ⟨hm, h⟩ := this
      rw [show m + 1 = (⟨m, hm⟩ : Fin n) + 1 from rfl, sum_first]
      exact h
  refine ⟨Nat.find ex, ⟨Nat.find_min' ex fun h => absurd h (lt_irrefl n), fits,
    Nat.find_spec ex⟩, fun j hj => ?_⟩
  refine le_antisymm ?_ (Nat.find_min' ex hj.2.2)
  by_contra h
  push Not at h
  have h1 : Nat.find ex < n := h.trans_le hj.1
  have h2 := Nat.find_spec ex h1
  have h3 := sum_first w ⟨_, h1⟩
  have h4 := mono (show Nat.find ex + 1 ≤ j from h)
  have := hj.2.1
  dsimp only at h3
  omega

/-- Step 2: with the thing that does not fit, the value is larger than that of every bag. -/
theorem one_too_many {w v : Fin n → ℕ} {W : ℕ} (h : Input w v W) {j : ℕ} (hj : j < n)
    (big : W < ∑ i ∈ first n j, w i + w ⟨j, hj⟩) {O : Finset (Fin n)} (hO : ∑ i ∈ O, w i ≤ W) :
    ∑ i ∈ O, v i < ∑ i ∈ first n j, v i + v ⟨j, hj⟩ := by
  set J : Fin n := ⟨j, hj⟩
  set Q := first n (j + 1)
  rw [show ∑ i ∈ first n j, w i + w J = ∑ i ∈ Q, w i from (sum_first w J).symm] at big
  rw [show ∑ i ∈ first n j, v i + v J = ∑ i ∈ Q, v i from (sum_first v J).symm]
  let ρ : ℝ := (v J : ℝ) / w J
  have w0 (i) : (0 : ℝ) < w i := by exact_mod_cast h.wpos i
  have ρ0 : 0 < ρ := div_pos (by exact_mod_cast h.vpos J) (w0 J)
  have inQ : ∀ i ∈ Q \ O, ρ * w i ≤ v i := fun i hi => by
    have : i ≤ J := by
      simp only [Q, first, mem_sdiff, mem_filter] at hi
      exact Fin.le_def.mpr (Nat.lt_succ_iff.mp hi.1.2)
    exact (le_div_iff₀ (w0 i)).mp (h.sorted _ _ this)
  have offQ : ∀ i ∈ O \ Q, (v i : ℝ) ≤ ρ * w i := fun i hi => by
    have : J ≤ i := by
      simp only [Q, first, mem_sdiff, mem_filter, mem_univ, true_and] at hi
      exact Fin.le_def.mpr (by change j ≤ _; omega)
    exact (div_le_iff₀ (w0 i)).mp (h.sorted _ _ this)
  have s1 := sum_le_sum inQ
  have s2 := sum_le_sum offQ
  rw [← mul_sum] at s1 s2
  -- the common things cancel
  have cancel (f : Fin n → ℝ) :
      ∑ i ∈ Q, f i - ∑ i ∈ O, f i = ∑ i ∈ Q \ O, f i - ∑ i ∈ O \ Q, f i := by
    rw [← sum_sdiff_sub_sum_sdiff]
  have c1 := cancel fun i => (v i : ℝ)
  have c2 := cancel fun i => (w i : ℝ)
  have big' : (0 : ℝ) < ∑ i ∈ Q, (w i : ℝ) - ∑ i ∈ O, (w i : ℝ) := by
    have : ∑ i ∈ O, w i < ∑ i ∈ Q, w i := hO.trans_lt big
    exact sub_pos.mpr (by exact_mod_cast this)
  have key := mul_pos ρ0 big'
  rw [c2, mul_sub] at key
  have : (0 : ℝ) < ∑ i ∈ Q, (v i : ℝ) - ∑ i ∈ O, (v i : ℝ) := by rw [c1]; linarith
  exact_mod_cast sub_pos.mp this

/-- x.comb.approx.half-bag.solution. (a) For each `c > 0` an input with two things for which the
packed bag has less than `c` times the best value. (b) If the thing `j` did not fit, the better one
of the packed bag and of this thing, which fits alone, has more than half of the best value; if
everything fits, the packed bag has the best value. The packed bag always exists. -/
theorem half_bag :
    (∀ c : ℝ, 0 < c → ∃ (w v : Fin 2 → ℕ) (W opt j : ℕ), Input w v W ∧ IsOpt w v W opt ∧
      Packed w W j ∧ ((∑ i ∈ first 2 j, v i : ℕ) : ℝ) < c * opt) ∧
    ∀ (n : ℕ) (w v : Fin n → ℕ) (W opt : ℕ), Input w v W → IsOpt w v W opt →
      (∃! j, Packed w W j) ∧ ∀ j, Packed w W j →
        (∀ h : j < n, opt < ∑ i ∈ first n j, v i + v ⟨j, h⟩ ∧ w ⟨j, h⟩ ≤ W ∧
          (1 / 2 : ℝ) * opt < max (∑ i ∈ first n j, v i : ℕ) (v ⟨j, h⟩)) ∧
        (j = n → ∑ i ∈ first n j, v i = opt) := by
  constructor
  · intro c hc
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / c)
    let W := m + 2
    have hW : 2 / c < (W : ℝ) := hm.trans_le (by simp [W])
    refine ⟨![1, W], ![2, W], W, W, 1, ⟨by omega, ?_, ?_, ?_, ?_⟩, ⟨⟨{1}, by simp, by simp⟩, ?_⟩,
      ⟨by omega, ?_, fun h => ?_⟩, ?_⟩
    · intro i; fin_cases i <;> simp [W]
    · intro i; fin_cases i <;> simp [W]
    · intro i; fin_cases i <;> simp [W]
    · have : (W : ℝ) ≠ 0 := by positivity
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    · -- the two things do not fit together
      rintro _ ⟨I, hI, rfl⟩
      by_cases h1 : (1 : Fin 2) ∈ I
      · have h0 : (0 : Fin 2) ∉ I := fun h0 => by
          rw [show I = univ from eq_univ_iff_forall.mpr fun i => by fin_cases i <;> assumption] at hI
          simp at hI
        rw [show I = {1} by ext i; fin_cases i <;> simp [h0, h1]]; simp
      · refine (sum_le_sum_of_subset (s := I) (t := {0}) fun i hi => ?_).trans ?_
        · fin_cases i
          · simp
          · exact absurd hi h1
        · simp [W]
    · rw [show first 2 1 = {0} by decide]; simp [W]
    · rw [show first 2 1 = {0} by decide]; simp
    · rw [show first 2 1 = {0} by decide]
      rw [div_lt_iff₀ hc] at hW
      simp only [sum_singleton]
      norm_num; linarith
  · intro n w v W opt h hopt
    refine ⟨packed_unique w W, fun j hj => ⟨fun hjn => ?_, ?_⟩⟩
    · obtain ⟨O, hO, e⟩ := hopt.1
      have lt := one_too_many h hjn (hj.2.2 hjn) hO
      rw [e] at lt
      refine ⟨lt, h.fits _, ?_⟩
      push_cast
      have : (opt : ℝ) < (∑ i ∈ first n j, v i : ℕ) + v ⟨j, hjn⟩ := by exact_mod_cast lt
      push_cast at this
      have m1 := le_max_left (∑ i ∈ first n j, (v i : ℝ)) (v ⟨j, hjn⟩)
      have m2 := le_max_right (∑ i ∈ first n j, (v i : ℝ)) (v ⟨j, hjn⟩)
      linarith
    · rintro rfl
      have e : first j j = univ := by ext i; simp [first]
      refine le_antisymm (hopt.2 ⟨_, hj.2.1, rfl⟩) ?_
      obtain ⟨O, -, rfl⟩ := hopt.1
      exact sum_le_sum_of_subset (e ▸ subset_univ O)

end Arche.Lessons.Next.N13NearlyBest.HalfBag
