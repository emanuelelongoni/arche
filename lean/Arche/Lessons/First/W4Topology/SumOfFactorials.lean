import Arche.Lessons.First.W4Topology.Entourages
import Arche.Lessons.First.W4Topology.Progressions

set_option autoImplicit false

/-! The integers with closeness by divisibility, and the sums `1! + 2! + … + n!`. -/

namespace Arche.Lessons.First.W4Topology.SumOfFactorials

open Set Topology Bases Uniformities Entourages Progressions

/-- `E_n`: the pairs of integers whose difference is divisible by `n`. -/
def E (n : ℤ) : Set (ℤ × ℤ) := {p | n ∣ p.2 - p.1}

theorem E_mul_subset (n m : ℤ) : E (n * m) ⊆ E n ∩ E m := fun _ h =>
  ⟨(dvd_mul_right n m).trans h, (dvd_mul_left m n).trans h⟩

theorem E_refl (n a : ℤ) : (a, a) ∈ E n := by
  change n ∣ a - a
  rw [sub_self]
  exact dvd_zero n

theorem inv_E (n : ℤ) : inv (E n) = E n := by
  ext ⟨a, b⟩
  exact dvd_sub_comm

theorem comp_E (n : ℤ) : comp (E n) (E n) = E n := by
  ext ⟨a, c⟩
  constructor
  · rintro ⟨b, h1, h2⟩
    have := dvd_add h1 h2
    rwa [show b - a + (c - b) = c - a by ring] at this
  · exact fun h => ⟨a, E_refl n a, h⟩

/-- Step 1: the sets `E_n` with `n ≥ 1` form a filter base. -/
theorem isFilterBase : IsFilterBase {B : Set (ℤ × ℤ) | ∃ n : ℤ, 1 ≤ n ∧ B = E n} where
  nonempty := ⟨_, 1, le_rfl, rfl⟩
  sets := by
    rintro _ ⟨n, _, rfl⟩
    exact ⟨(0, 0), E_refl n 0⟩
  inter := by
    rintro _ ⟨n, hn, rfl⟩ _ ⟨m, hm, rfl⟩
    exact ⟨_, ⟨n * m, one_le_mul_of_one_le_of_one_le hn hm, rfl⟩, E_mul_subset n m⟩

/-- Step 1: the sets that contain some `E_n` with `n ≥ 1` are a uniformity. -/
def divisibility : Uniformity ℤ := by
  refine ofBase {B | ∃ n : ℤ, 1 ≤ n ∧ B = E n} isFilterBase ?_ ?_ ?_
  · rintro _ ⟨n, _, rfl⟩ a
    exact E_refl n a
  · rintro _ ⟨n, hn, rfl⟩
    exact ⟨_, ⟨n, hn, rfl⟩, (inv_E n).ge⟩
  · rintro _ ⟨n, hn, rfl⟩
    exact ⟨_, ⟨n, hn, rfl⟩, (comp_E n).le⟩

theorem mem_divisibility (F : Set (ℤ × ℤ)) :
    F ∈ divisibility.ent ↔ ∃ n : ℤ, 1 ≤ n ∧ E n ⊆ F := by
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, h⟩
    exact ⟨n, hn, h⟩
  · rintro ⟨n, hn, h⟩
    exact ⟨_, ⟨n, hn, rfl⟩, h⟩

/-- Step 1: `E_n[a]` is the progression `P(a,n)`. -/
theorem at_E (n a : ℤ) : at' (E n) a = P a n := by
  ext x
  exact mem_P.symm

/-- Step 1: the progressions are a base of the topology of this uniformity. -/
theorem isBase : IsBase divisibility.top progs := by
  constructor
  · rintro _ ⟨a, n, hn, rfl⟩ x hx
    refine ⟨E n, (mem_divisibility _).2 ⟨n, hn, Subset.rfl⟩, ?_⟩
    rw [at_E, P_eq hx]
  · intro U hU x hx
    obtain ⟨F, hF, h⟩ := hU x hx
    obtain ⟨n, hn, hnF⟩ := (mem_divisibility F).1 hF
    refine ⟨P x n, ⟨x, n, hn, rfl⟩, self_mem x n, ?_⟩
    rw [← at_E]
    exact fun y hy => h (hnF hy)

/-- `s_n = 1! + 2! + … + n!`. -/
def s (n : ℕ) : ℤ := ∑ i ∈ Finset.Icc 1 n, (i.factorial : ℤ)

theorem s_succ (n : ℕ) : s (n + 1) = s n + ((n + 1).factorial : ℤ) :=
  Finset.sum_Icc_succ_top (by omega) _

/-- If `k` divides `(n+1)!, (n+2)!, …`, it divides `s_m - s_n` for `m ≥ n`. -/
theorem dvd_diff {k : ℤ} {n : ℕ} (hk : ∀ i, n < i → k ∣ (i.factorial : ℤ)) {m : ℕ} (h : n ≤ m) :
    k ∣ s m - s n := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [s_succ, add_sub_right_comm]
    exact dvd_add ih (hk _ (by omega))

/-- Step 2: for `m, n ≥ k` the number `s_m - s_n` is divisible by `k`. -/
theorem cauchy : CauchySequence divisibility s := by
  intro F hF
  obtain ⟨k, hk, hkF⟩ := (mem_divisibility F).1 hF
  have key : ∀ n m : ℕ, k.toNat ≤ n → n ≤ m → k ∣ s m - s n := fun n m hn h =>
    dvd_diff (fun i hi => dvd_fact hk (by omega)) h
  refine ⟨k.toNat, fun m hm n hn => hkF ?_⟩
  rcases le_total m n with h | h
  · exact key m n hm h
  · exact dvd_sub_comm.1 (key n m hn h)

/-- Step 3: `0 < s_{k-1}`, here with `k - 1 = j + 1`. -/
theorem s_pos (j : ℕ) : 0 < s (j + 1) := by
  induction j with
  | zero => simp [s]
  | succ j ih =>
    rw [s_succ]
    positivity

/-- Step 3: `s_j ≤ j · j!`. -/
theorem s_le (j : ℕ) : s j ≤ j * (j.factorial : ℤ) := by
  have h : ∀ i ∈ Finset.Icc 1 j, (i.factorial : ℤ) ≤ (j.factorial : ℤ) := fun i hi =>
    Int.ofNat_le.2 (Nat.factorial_le (Finset.mem_Icc.1 hi).2)
  simpa [s] using Finset.sum_le_card_nsmul _ _ _ h

/-- Step 3: `j · j! = (j+1)! - j!`. -/
theorem mul_fact (j : ℕ) : (j : ℤ) * j.factorial = ((j + 1).factorial : ℤ) - j.factorial := by
  rw [Nat.factorial_succ]
  push_cast
  ring

theorem le_fact (j : ℕ) : (j : ℤ) ≤ j.factorial := Int.ofNat_le.2 (Nat.self_le_factorial j)

/-- Step 3: the limit `L` differs from `s_{k-1}` by a multiple of `k!`, here with `k = j + 1`. -/
theorem dvd_of_limit {L : ℤ} (h : SeqTo divisibility.top s L) (j : ℕ) :
    ((j + 1).factorial : ℤ) ∣ L - s j := by
  have h1 : (1 : ℤ) ≤ ((j + 1).factorial : ℤ) := by exact_mod_cast Nat.factorial_pos (j + 1)
  obtain ⟨N, hN⟩ := h _ (isBase.1 _ ⟨L, _, h1, rfl⟩) (self_mem L _)
  have h2 := mem_P.1 (hN (max N j) (le_max_left _ _))
  have h3 : ((j + 1).factorial : ℤ) ∣ s (max N j) - s j :=
    dvd_diff (fun i hi => Int.natCast_dvd_natCast.2 (Nat.factorial_dvd_factorial hi))
      (le_max_right _ _)
  have := dvd_sub h3 h2
  rwa [show s (max N j) - s j - (s (max N j) - L) = L - s j by ring] at this

/-- Step 3: the sequence has no limit in the integers. -/
theorem no_limit (L : ℤ) : ¬ SeqTo divisibility.top s L := by
  intro h
  rcases le_or_gt 0 L with hL | hL
  · -- both `L` and `s_{k-1}` lie between `0` and `k! - 1`
    have key : ∀ j : ℕ, L < j → s (j + 1) = L := by
      intro j hj
      have h1 := dvd_of_limit h (j + 1)
      have h2 := s_pos j
      have h3 := s_le (j + 1)
      rw [mul_fact] at h3
      have h4 := le_fact (j + 1)
      have h5 := le_fact (j + 1 + 1)
      push_cast at h4 h5
      have := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; constructor <;> omega)
      omega
    have h1 := key (L.toNat + 1) (by omega)
    have h2 : s (L.toNat + 1 + 1 + 1) = L := key (L.toNat + 1 + 1) (by omega)
    rw [s_succ, h1] at h2
    have : (0 : ℤ) < ((L.toNat + 1 + 1 + 1).factorial : ℤ) := by positivity
    linarith
  · -- `0 < s_{k-1} - L < k!`
    obtain ⟨j, hj⟩ : ∃ j : ℕ, -L < j := ⟨(-L).toNat + 1, by omega⟩
    have h1 := dvd_sub_comm.1 (dvd_of_limit h (j + 1))
    have h2 := s_pos j
    have h3 := s_le (j + 1)
    rw [mul_fact] at h3
    have h4 := le_fact (j + 1)
    push_cast at h4
    have := Int.le_of_dvd (by omega) h1
    omega

/-- Certifies `x.top.filters.factorials.solution`. (a) The sets that contain some `E_n` with
`n ≥ 1` are the entourages of a uniformity on `ℤ`; `E_n[a]` is the progression `P(a,n)`; and the
topology of the uniformity is the only one with the progressions as a base. (b) `(s_n)` is a Cauchy
sequence. (c) It converges to no integer. -/
theorem factorials :
    ((∀ F, F ∈ divisibility.ent ↔ ∃ n : ℤ, 1 ≤ n ∧ {p : ℤ × ℤ | n ∣ p.2 - p.1} ⊆ F) ∧
      (∀ n a, at' (E n) a = P a n) ∧
      ∀ T : TopologicalSpace ℤ, IsBase T progs ↔ T = divisibility.top) ∧
    CauchySequence divisibility s ∧
    ¬ ∃ L, SeqTo divisibility.top s L :=
  ⟨⟨mem_divisibility, at_E, fun T =>
      ⟨fun hT => (base_criterion progs).2.1 T _ hT isBase, fun h => h ▸ isBase⟩⟩,
    cauchy, fun ⟨L, h⟩ => no_limit L h⟩

end Arche.Lessons.First.W4Topology.SumOfFactorials
