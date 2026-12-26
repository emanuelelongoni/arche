import Arche.Lessons.Next.N12Walks.AtHome
import Arche.Lessons.Next.N12Walks.Avoid

/-!
# The last time at `0`

The path is cut at the last tie. The part before it is a walk that ends at `0`, and the part after it
is a walk of its own that does not come back.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Walks.LastZero
open MeasureTheory ProbabilityTheory Finset
open Arche.Lessons.Next.N12Averages.Lead (FairTosses)
open Shared AtHome Avoid

/-- `s` is the last one of the times `0, …, 2n` at which the walk is at `0`. -/
def last (n s : ℕ) : Set (ℕ → Bool) := {x | IsGreatest {t | t ≤ 2 * n ∧ pos x t = 0} s}

lemma last_upto (n s : ℕ) : Upto (2 * n) (last n s) :=
  upto_pos fun _ _ h i => ⟨⟨i.1.1, h _ i.1.1 ▸ i.1.2⟩, fun t ht => i.2 ⟨ht.1, (h t ht.1).symm ▸ ht.2⟩⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → Bool}

/-! ## Step 1 -/

lemma home_upto (k : ℕ) : Upto (2 * k) {x | pos x (2 * k) = 0} :=
  upto_pos fun _ _ h i => (h (2 * k) le_rfl).symm.trans i

lemma last_cut {n k : ℕ} (hk : k ≤ n) (x : ℕ → Bool) :
    x ∈ last n (2 * k) ↔ x ∈ {x | pos x (2 * k) = 0} ∧ later (2 * k) x ∈ away (n - k) := by
  constructor
  · rintro ⟨⟨_, u⟩, v⟩
    refine ⟨u, fun t h1 h2 z => ?_⟩
    have := v (a := 2 * k + t) ⟨by omega, by rw [pos_add, u, z, add_zero]⟩
    omega
  · rintro ⟨u, v⟩
    refine ⟨⟨by omega, u⟩, fun t ⟨h1, h2⟩ => ?_⟩
    by_contra c
    rw [show t = 2 * k + (t - 2 * k) by omega, pos_add, u, zero_add] at h2
    exact v (t - 2 * k) (by omega) (by omega) h2

/-- Part (a): `p_k = a_k a_{n-k}`. -/
lemma last_chance (h : FairTosses μ X) {n k : ℕ} (hk : k ≤ n) :
    μ.real (ev X (last n (2 * k))) = a k * a (n - k) := by
  rw [show last n (2 * k) = {x | x ∈ {x | pos x (2 * k) = 0} ∧ later (2 * k) x ∈ away (n - k)}
    from Set.ext (last_cut hk), cut h (home_upto k) (away_upto (n - k)), away_chance h, ← home h k]
  rfl

/-! ## Step 2 -/

/-- The quotient `p_{k+1} / p_k`, with `m = n - k`, is less than `1` exactly if `k + 1 < m`. -/
lemma quotient (k m : ℕ) (hm : 1 ≤ m) :
    (a (k + 1) * a (m - 1)) / (a k * a m) = (2 * k + 1) / (2 * k + 2) * (2 * m / (2 * m - 1)) ∧
    ((2 * (k : ℝ) + 1) / (2 * k + 2) * (2 * m / (2 * m - 1)) < 1 ↔ k + 1 < m) := by
  obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have pk := a_pos k
  have pm := a_pos m
  have e : 2 * ((m + 1 : ℕ) : ℝ) - 1 = 2 * m + 1 := by push_cast; ring
  rw [e, Nat.add_sub_cancel]
  constructor
  · rw [a_succ, a_succ]; push_cast; field_simp
  · rw [div_mul_div_comm, div_lt_one (by positivity), ← Nat.cast_lt (α := ℝ)]
    push_cast
    constructor <;> intro u <;> nlinarith

/-- `p_{k+1} < p_k` for `2k + 1 < n`, and only for these `k < n`. -/
lemma drop {n k : ℕ} (hk : k < n) :
    a (k + 1) * a (n - (k + 1)) < a k * a (n - k) ↔ 2 * k + 1 < n := by
  have q := quotient k (n - k) (by omega)
  have := a_pos k
  have := a_pos (n - k)
  rw [show n - (k + 1) = n - k - 1 by omega, ← div_lt_one (by positivity), q.1, q.2]
  omega

/-- In the first half the values become smaller and smaller. -/
lemma first_half {n j k : ℕ} (jk : j < k) (kn : 2 * k ≤ n) :
    a k * a (n - k) < a j * a (n - j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have d := (drop (n := n) (k := k) (by omega)).2 (by omega)
    rcases (show j < k ∨ j = k by omega) with c | rfl
    exacts [d.trans (ih c (by omega)), d]

/-- The two ends are the largest values, and all others are smaller. -/
lemma ends {n k : ℕ} (h0 : 0 < k) (hk : k < n) : a k * a (n - k) < a 0 * a n := by
  rcases le_total (2 * k) n with c | c
  · simpa using first_half h0 c
  · have := first_half (n := n) (j := 0) (k := n - k) (by omega) (by omega)
    rw [show n - (n - k) = k by omega] at this
    simpa [mul_comm (a k)] using this

/-- The values in the middle are the smallest ones. -/
lemma middle {n k : ℕ} (hk : k ≤ n) : a (n / 2) * a (n - n / 2) ≤ a k * a (n - k) := by
  have key {k : ℕ} (c : k ≤ n / 2) : a (n / 2) * a (n - n / 2) ≤ a k * a (n - k) := by
    rcases c.lt_or_eq with c | rfl
    exacts [(first_half c (by omega)).le, le_rfl]
  rcases le_or_gt k (n / 2) with c | c
  · exact key c
  · have := key (show n - k ≤ n / 2 by omega)
    rwa [show n - (n - k) = k by omega, mul_comm (a (n - k))] at this

/-! ## Step 3 -/

/-- There is a last time at `0`, and it is even. So the chances have the sum `1`. -/
lemma total (h : FairTosses μ X) (n : ℕ) :
    ∑ k ∈ range (n + 1), a k * a (n - k) = 1 := by
  have all : μ.real (ev X Set.univ) = 1 := by simp [ev]
  rw [← all, cases_sum h (range (n + 1)) (fun k => last n (2 * k)) fun _ _ => last_upto _ _]
  · exact sum_congr rfl fun k hk => (last_chance h (by simp at hk; omega)).symm
  · intro x
    have ne : {t | t ≤ 2 * n ∧ pos x t = 0}.Nonempty := ⟨0, by simp⟩
    have bd : BddAbove {t | t ≤ 2 * n ∧ pos x t = 0} := ⟨2 * n, fun _ ht => ht.1⟩
    have g : IsGreatest {t | t ≤ 2 * n ∧ pos x t = 0} (sSup {t | t ≤ 2 * n ∧ pos x t = 0}) :=
      ⟨Nat.sSup_mem ne bd, fun _ ht => le_csSup bd ht⟩
    obtain ⟨k, hk⟩ := even_of_home g.1.2
    have := g.1.1
    simp only [Set.mem_univ, true_iff]
    exact ⟨k, mem_range.2 (by omega), by
      rw [show 2 * k = k + k by ring, ← hk]; exact g⟩
  · intro i _ j _ x u v
    have := u.unique v
    omega

/-- Part (c): multiply by `4^n`. -/
lemma binomials (h : FairTosses μ X) (n : ℕ) :
    ∑ k ∈ range (n + 1), (2 * k).choose k * (2 * n - 2 * k).choose (n - k) = 4 ^ n := by
  have t := total h n
  have e : ∀ k ∈ range (n + 1), a k * a (n - k) =
      (((2 * k).choose k * (2 * n - 2 * k).choose (n - k) : ℕ) : ℝ) / 4 ^ n := fun k hk => by
    have : k ≤ n := by simp at hk; omega
    rw [a, a, div_mul_div_comm, ← pow_add, show k + (n - k) = n by omega,
      show 2 * (n - k) = 2 * n - 2 * k by omega]
    push_cast; rfl
  rw [sum_congr rfl e, ← sum_div, div_eq_one_iff_eq (by positivity)] at t
  exact_mod_cast t

/-- `prob.walks.last-zero.proof`. The chances `p_k` are those of the event that `2k` is the last
one of the times `0, …, 2n` at which the walk is at `0`. -/
theorem last_zero (h : FairTosses μ X) (n : ℕ) :
    let p := fun k => μ.real (ev X (last n (2 * k)))
    (∀ k ≤ n, p k = a k * a (n - k)) ∧
    ((∀ k ≤ n, p k = p (n - k)) ∧
      (∀ k : ℕ, (k : ℝ) < ((n : ℝ) - 1) / 2 → p (k + 1) < p k) ∧
      (∀ k, 0 < k → k < n → p k < p 0 ∧ p k < p n) ∧
      ∀ k ≤ n, p (n / 2) ≤ p k) ∧
    ∑ k ∈ range (n + 1), (2 * k).choose k * (2 * n - 2 * k).choose (n - k) = 4 ^ n := by
  intro p
  have e (k) (hk : k ≤ n) : p k = a k * a (n - k) := last_chance h hk
  have sym (k) (hk : k ≤ n) : p k = p (n - k) := by
    rw [e k hk, e _ (by omega), show n - (n - k) = k by omega, mul_comm]
  refine ⟨e, ⟨sym, fun k hk => ?_, fun k h0 hk => ?_, fun k hk => ?_⟩, binomials h n⟩
  · have c : 2 * k + 1 < n := by
      have : (2 * k + 1 : ℝ) < n := by linarith
      exact_mod_cast this
    rw [e _ (by omega), e _ (by omega)]
    exact (drop (by omega)).2 c
  · have u : p k < p 0 := by rw [e _ hk.le, e _ (Nat.zero_le _)]; simpa using ends h0 hk
    exact ⟨u, by have := sym 0 (Nat.zero_le _); rwa [this] at u⟩
  · rw [e _ (by omega), e _ hk]; exact middle hk

end Arche.Lessons.Next.N12Walks.LastZero
