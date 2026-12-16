import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.NormNum

/-! Roman III 7.5(2). The chains and generation are both two-sided. -/
namespace Arche.IdealChains
open TwoSidedIdeal

variable {R : Type*} [Ring R]

def ACC (R : Type*) [Ring R] : Prop :=
  ∀ c : ℕ → TwoSidedIdeal R, Monotone c → ∃ n, ∀ m ≥ n, c m = c n

def Generated (I : TwoSidedIdeal R) : Prop :=
  ∃ s : Finset R, span (s : Set R) = I

/-- Choose a reply for every position and iterate it from the given start. -/
theorem climb {A : Type*} (value : A → TwoSidedIdeal R) (start : A)
    (step : ∀ a, ∃ b, value a < value b) (h : ACC R) : False := by
  choose reply larger using step
  let play : ℕ → A := Nat.rec start (fun _ a => reply a)
  have strict : StrictMono (fun n => value (play n)) :=
    strictMono_nat_of_lt_succ fun n => larger (play n)
  obtain ⟨n, stop⟩ := h _ strict.monotone
  exact (strict (Nat.lt_succ_self n)).ne' (stop _ (Nat.le_succ n))

theorem enlarge (I : TwoSidedIdeal R) (bad : ¬ Generated I)
    (s : Finset R) (inside : (s : Set R) ⊆ I) :
    ∃ t : Finset R, (t : Set R) ⊆ I ∧ span (s : Set R) < span (t : Set R) := by
  classical
  have short : ¬ (I : Set R) ⊆ span (s : Set R) :=
    fun h => bad ⟨s, le_antisymm (span_le.mpr inside) h⟩
  obtain ⟨x, hx, miss⟩ := Set.not_subset.mp short
  refine ⟨insert x s, ?_, ?_⟩
  · rw [Finset.coe_insert]
    exact Set.insert_subset hx inside
  · rw [Finset.coe_insert]
    exact lt_of_le_not_ge (span_mono (Set.subset_insert x _))
      (fun back => miss (back (subset_span (Set.mem_insert x _))))

theorem finish (h : ACC R) (I : TwoSidedIdeal R) : Generated I := by
  by_contra bad
  let A := {s : Finset R // (s : Set R) ⊆ I}
  have start : (({0} : Finset R) : Set R) ⊆ I := by simp [I.zero_mem]
  apply climb (A := A) (fun s => span (s.val : Set R)) ⟨{0}, start⟩ _ h
  intro s
  obtain ⟨t, inside, strict⟩ := enlarge I bad s.val s.property
  exact ⟨⟨t, inside⟩, strict⟩

def gather (c : ℕ → TwoSidedIdeal R) (hc : Monotone c) : TwoSidedIdeal R :=
  mk' {x | ∃ n, x ∈ c n} ⟨0, (c 0).zero_mem⟩
    (by
      rintro x y ⟨i, hi⟩ ⟨j, hj⟩
      exact ⟨max i j, (c _).add_mem (hc (le_max_left i j) hi) (hc (le_max_right i j) hj)⟩)
    (by rintro x ⟨i, hi⟩; exact ⟨i, (c i).neg_mem hi⟩)
    (by rintro x y ⟨i, hi⟩; exact ⟨i, (c i).mul_mem_left x y hi⟩)
    (by rintro x y ⟨i, hi⟩; exact ⟨i, (c i).mul_mem_right x y hi⟩)

theorem gathered {c : ℕ → TwoSidedIdeal R} (hc : Monotone c) (x : R) :
    x ∈ gather c hc ↔ ∃ n, x ∈ c n := by
  rw [gather, mem_mk']
  rfl

theorem commonStage {c : ℕ → TwoSidedIdeal R} (hc : Monotone c) (s : Finset R)
    (inside : (s : Set R) ⊆ gather c hc) : ∃ n, (s : Set R) ⊆ c n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x s _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at inside
    obtain ⟨i, hi⟩ := ih inside.2
    obtain ⟨j, hj⟩ := (gathered hc x).mp inside.1
    refine ⟨max i j, ?_⟩
    rw [Finset.coe_insert]
    exact Set.insert_subset (hc (le_max_right i j) hj)
      (fun _ h => hc (le_max_left i j) (hi h))

theorem settle {c : ℕ → TwoSidedIdeal R} (hc : Monotone c)
    (fg : Generated (gather c hc)) : ∃ n, ∀ m ≥ n, c m = c n := by
  obtain ⟨s, hs⟩ := fg
  obtain ⟨n, hn⟩ := commonStage hc s (span_le.mp hs.le)
  have allIn : gather c hc ≤ c n := hs.ge.trans (span_le.mpr hn)
  refine ⟨n, fun m hm => le_antisymm ?_ (hc hm)⟩
  exact fun x hx => allIn ((gathered hc x).mpr ⟨m, hx⟩)

theorem reverseChain (fg : ∀ I : TwoSidedIdeal R, Generated I) : ACC R :=
  fun _ hc => settle hc (fg _)

theorem finiteCriterion : ACC R ↔ ∀ I : TwoSidedIdeal R, Generated I :=
  ⟨finish, reverseChain⟩

def HasMax (F : Set (TwoSidedIdeal R)) (I : TwoSidedIdeal R) : Prop :=
  I ∈ F ∧ ∀ J ∈ F, I ≤ J → J = I

theorem maximalCriterion : ACC R ↔ ∀ F : Set (TwoSidedIdeal R), F.Nonempty →
    ∃ I ∈ F, ∀ J ∈ F, I ≤ J → J = I := by
  constructor
  · rintro h F ⟨I, hi⟩
    by_contra none
    apply climb (A := F) Subtype.val ⟨I, hi⟩ _ h
    intro a
    by_contra blocked
    apply none
    refine ⟨a.val, a.property, fun J hJ hle => ?_⟩
    by_contra ne
    exact blocked ⟨⟨J, hJ⟩, lt_of_le_of_ne hle (Ne.symm ne)⟩
  · intro hm c hc
    obtain ⟨_, ⟨i, rfl⟩, top⟩ := hm (Set.range c) ⟨c 0, 0, rfl⟩
    exact ⟨i, fun j hij => top (c j) ⟨j, rfl⟩ (hc hij)⟩

/-- Translating principal ideals of ℤ to two-sided spans preserves the carrier. -/
theorem multiples (a x : ℤ) : x ∈ span ({a} : Set ℤ) ↔ a ∣ x := by
  constructor
  · have le : span ({a} : Set ℤ) ≤ (Ideal.span {a}).toTwoSided := by
      rw [span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_toTwoSided]
      exact Ideal.mem_span_singleton_self a
    exact fun h => Ideal.mem_span_singleton.mp (Ideal.mem_toTwoSided.mp (le h))
  · rintro ⟨k, rfl⟩
    exact (span ({a} : Set ℤ)).mul_mem_right a k (subset_span (Set.mem_singleton a))

def pair : Set (TwoSidedIdeal ℤ) := {span {2}, span {3}}

theorem incomparable : ¬ (span ({2} : Set ℤ) ≤ span {3}) ∧
    ¬ (span ({3} : Set ℤ) ≤ span {2}) := by
  rw [span_le, span_le, Set.singleton_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe, SetLike.mem_coe, multiples, multiples]
  norm_num

theorem twoMaxima : HasMax pair (span {2}) ∧ HasMax pair (span {3}) ∧
    ¬ ∃ I ∈ pair, ∀ J ∈ pair, J ≤ I := by
  obtain ⟨left, right⟩ := incomparable
  have two : span {2} ∈ pair := by simp [pair]
  have three : span {3} ∈ pair := by simp [pair]
  refine ⟨⟨two, ?_⟩, ⟨three, ?_⟩, ?_⟩
  · rintro _ (rfl | h) le
    · rfl
    · rw [Set.mem_singleton_iff] at h
      exact False.elim (left (h ▸ le))
  · rintro _ (rfl | h) le
    · exact False.elim (right le)
    · exact h
  · rintro ⟨I, hi, all⟩
    rcases hi with h|h
    · exact right (h ▸ all _ three)
    · rw [Set.mem_singleton_iff] at h
      exact left (h ▸ all _ two)

theorem integers : ACC ℤ := by
  apply reverseChain
  intro I
  let a := Submodule.IsPrincipal.generator I.asIdeal
  have ha : Ideal.span {a} = I.asIdeal := I.asIdeal.span_singleton_generator
  refine ⟨{a}, ?_⟩
  rw [Finset.coe_singleton]
  apply TwoSidedIdeal.ext
  intro x
  rw [multiples, ← Ideal.mem_span_singleton, ha, mem_asIdeal]

theorem powers {i j : ℕ} (h : i < j) : span ({(2:ℤ)^j} : Set ℤ) < span {2^i} := by
  have pos : 0 < (2:ℤ)^i := pow_pos (by decide) i
  have smaller := pow_lt_pow_right₀ (by decide : (1:ℤ) < 2) h
  apply lt_of_le_not_ge
  · rw [span_le, Set.singleton_subset_iff, SetLike.mem_coe, multiples]
    exact pow_dvd_pow _ h.le
  · rw [span_le, Set.singleton_subset_iff, SetLike.mem_coe, multiples]
    exact fun dvd => smaller.not_ge (Int.le_of_dvd pos dvd)

theorem noBound : ACC ℤ ∧ ∀ L : ℕ, ∃ c : ℕ → TwoSidedIdeal ℤ, Monotone c ∧
    (∀ n < L, c n < c (n+1)) ∧ ∀ n ≥ L, c n = span {1} := by
  refine ⟨integers, fun L => ⟨fun n => span {2^(L-n)}, ?_, ?_, ?_⟩⟩
  · intro i j hij
    rcases (Nat.sub_le_sub_left hij L).eq_or_lt with he|hl
    · dsimp only
      rw [he]
    · exact (powers hl).le
  · intro n hn
    exact powers (by omega : L - (n+1) < L - n)
  · intro n hn
    dsimp only
    rw [Nat.sub_eq_zero_of_le hn, pow_zero]

theorem count : (ACC R ↔ ∀ F : Set (TwoSidedIdeal R), F.Nonempty →
    ∃ I ∈ F, ∀ J ∈ F, I ≤ J → J = I) ∧
    (HasMax pair (span {2}) ∧ HasMax pair (span {3}) ∧ ¬ ∃ I ∈ pair, ∀ J ∈ pair, J ≤ I) ∧
    (ACC ℤ ∧ ∀ L : ℕ, ∃ c : ℕ → TwoSidedIdeal ℤ, Monotone c ∧
      (∀ n < L, c n < c (n+1)) ∧ ∀ n ≥ L, c n = span {1}) :=
  ⟨maximalCriterion, twoMaxima, noBound⟩

/-! Exercise 7.3. Indices start at zero. -/
variable (K : Type*) [Field K]
open MvPolynomial

def DCC (R : Type*) [Ring R] : Prop :=
  ∀ c : ℕ → TwoSidedIdeal R, Antitone c → ∃ n, ∀ m ≥ n, c m = c n

noncomputable def selected (s : Set ℕ) : TwoSidedIdeal (MvPolynomial ℕ K) :=
  span (X '' s)

noncomputable def initial (n : ℕ) := selected K {i | i ≤ n}
noncomputable def tail (n : ℕ) := selected K {i | n ≤ i}

/-- One evaluation works even when infinitely many generators must disappear. -/
theorem separate (s : Set ℕ) (j : ℕ) (out : j ∉ s) :
    X j ∉ selected K s := by
  let f := eval (fun i => if i = j then (1:K) else 0)
  have killed : selected K s ≤ ker f := by
    apply span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    have ne : i ≠ j := by rintro rfl; exact out hi
    exact (mem_ker f).mpr (by simp [f, eval_X, ne])
  intro inside
  have eq := (mem_ker f).mp (killed inside)
  simp [f, eval_X] at eq

theorem change {s t : Set ℕ} (st : s ⊆ t) (j : ℕ) (out : j ∉ s) (add : j ∈ t) :
    selected K s < selected K t := by
  have member : X j ∈ selected K t := subset_span (Set.mem_image_of_mem X add)
  exact lt_of_le_not_ge (span_mono (Set.image_mono st))
    (fun back => separate K s j out (back member))

theorem initialStrict : StrictMono (initial K) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact change K (fun _ hi => Nat.le.step hi) (n+1) (Nat.not_succ_le_self n) (Nat.le_refl _)

theorem tailStrict : StrictAnti (tail K) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  exact change K (fun _ hi => Nat.le_trans (Nat.le_succ n) hi) n (Nat.not_succ_le_self n) (Nat.le_refl _)

theorem chainFailures : ¬ ACC (MvPolynomial ℕ K) ∧ ¬ DCC (MvPolynomial ℕ K) := by
  constructor
  · intro acc
    obtain ⟨n, stop⟩ := acc _ (initialStrict K).monotone
    exact ((initialStrict K) (Nat.lt_succ_self n)).ne' (stop _ (Nat.le_succ n))
  · intro dcc
    obtain ⟨n, stop⟩ := dcc _ (tailStrict K).antitone
    exact ((tailStrict K) (Nat.lt_succ_self n)).ne (stop _ (Nat.le_succ n))

theorem unfinished : ¬ Generated (gather (initial K) (initialStrict K).monotone) := by
  intro fg
  obtain ⟨n, stop⟩ := settle (initialStrict K).monotone fg
  exact ((initialStrict K) (Nat.lt_succ_self n)).ne' (stop _ (Nat.le_succ n))

theorem bothFailures : (∀ n, initial K n < initial K (n+1)) ∧ (∀ n, tail K (n+1) < tail K n) ∧
    ¬ ACC (MvPolynomial ℕ K) ∧ ¬ DCC (MvPolynomial ℕ K) ∧
    ¬ Generated (gather (initial K) (initialStrict K).monotone) :=
  ⟨fun n => initialStrict K (Nat.lt_succ_self n), fun n => tailStrict K (Nat.lt_succ_self n),
    (chainFailures K).1, (chainFailures K).2, unfinished K⟩

end Arche.IdealChains
