import Arche.Lessons.First.W4Topology.NumberNets
import Arche.Lessons.RiemannIntegral.Defs

/-! The Riemann integral, defined by lower and upper sums, is the limit of the net of all Riemann sums.
The greatest lower bound `lo` and the least upper bound `hi` of a function on an interval, and bounded
functions, are those of `Arche.Lessons.RiemannIntegral.Defs`. Partitions are given here by their points,
because the relation between tagged partitions speaks of the points. -/

namespace Arche.Lessons.First.W4Topology.RiemannSums

open Set Arche.FilterNet NumberNets
open Arche.Lessons.RiemannIntegral.Defs (lo hi le_lo hi_le)

/-- A partition `a = x₀ < x₁ < ⋯ < xₙ = b`. Only the values `x 0, …, x n` matter. -/
structure Partition (a b : ℝ) where
  n : ℕ
  x : ℕ → ℝ
  first : x 0 = a
  last : x n = b
  step : ∀ k < n, x k < x (k + 1)

/-- A tagged partition: the point `t k` lies in the interval from `x k` to `x (k+1)`. -/
structure Tagged (a b : ℝ) extends Partition a b where
  t : ℕ → ℝ
  tag : ∀ k < n, t k ∈ Icc (x k) (x (k + 1))

variable {a b : ℝ} {f : ℝ → ℝ}

/-- The set of the points of a partition. -/
def Partition.points (P : Partition a b) : Set ℝ := {y | ∃ k ≤ P.n, P.x k = y}

/-- The sum of `c k * (x (k+1) - x k)` over the intervals of the partition. -/
def Partition.sum (P : Partition a b) (c : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range P.n, c k * (P.x (k + 1) - P.x k)

/-- The lower sum. -/
noncomputable def lower (f : ℝ → ℝ) (P : Partition a b) : ℝ :=
  P.sum fun k => lo f (P.x k) (P.x (k + 1))

/-- The upper sum. -/
noncomputable def upper (f : ℝ → ℝ) (P : Partition a b) : ℝ :=
  P.sum fun k => hi f (P.x k) (P.x (k + 1))

/-- The Riemann sum. -/
def riemann (f : ℝ → ℝ) (T : Tagged a b) : ℝ := T.sum fun k => f (T.t k)

/-- `f` is integrable on `[a,b]` with the integral `J`: the least upper bound of all lower sums and the
greatest lower bound of all upper sums are both `J`. -/
def HasIntegral (f : ℝ → ℝ) (a b J : ℝ) : Prop :=
  IsLUB (range fun P : Partition a b => lower f P) J ∧
    IsGLB (range fun P : Partition a b => upper f P) J

/-- `(P,t) ≤ (Q,u)` if every point of `P` is a point of `Q`. -/
instance : Preorder (Tagged a b) where
  le T T' := T.points ⊆ T'.points
  le_refl _ := Subset.rfl
  le_trans _ _ _ := Subset.trans

theorem le_iff (T T' : Tagged a b) : T ≤ T' ↔ T.points ⊆ T'.points := Iff.rfl

/-! ### Partitions -/

theorem Partition.lt (P : Partition a b) {i j : ℕ} (h : i < j) (hj : j ≤ P.n) : P.x i < P.x j := by
  induction j, h using Nat.le_induction with
  | base => exact P.step i hj
  | succ j _ ih => exact (ih (by omega)).trans (P.step j hj)

theorem Partition.le (P : Partition a b) {i j : ℕ} (h : i ≤ j) (hj : j ≤ P.n) : P.x i ≤ P.x j := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (P.lt h hj).le

theorem Partition.cell_subset (P : Partition a b) {k : ℕ} (hk : k < P.n) :
    Icc (P.x k) (P.x (k + 1)) ⊆ Icc a b :=
  Icc_subset_Icc (P.first.ge.trans (P.le (Nat.zero_le k) hk.le))
    ((P.le (Nat.succ_le_of_lt hk) le_rfl).trans P.last.le)

/-- Weights on the same partition may be compared interval by interval. -/
theorem Partition.sum_le (P : Partition a b) {c d : ℕ → ℝ} (h : ∀ k < P.n, c k ≤ d k) :
    P.sum c ≤ P.sum d :=
  Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (h k (Finset.mem_range.1 hk))
    (sub_nonneg.2 (P.step k (Finset.mem_range.1 hk)).le)

/-- A constant added to all weights adds its product with `b - a`. -/
theorem Partition.sum_add_const (P : Partition a b) (c : ℕ → ℝ) (δ : ℝ) :
    P.sum (fun k => c k + δ) = P.sum c + δ * (b - a) := by
  simp only [Partition.sum, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_range_sub, P.first, P.last]

/-- A finite set of points of `[a,b]` that contains `a` and `b` is the set of points of a partition. -/
theorem exists_partition (S : Finset ℝ) (ha : a ∈ S) (hb : b ∈ S) (hS : ∀ y ∈ S, y ∈ Icc a b) :
    ∃ P : Partition a b, P.points = S := by
  have hc : 0 < S.card := Finset.card_pos.2 ⟨a, ha⟩
  let e := S.orderEmbOfFin rfl
  have hmem : ∀ i, e i ∈ S := fun i => S.orderEmbOfFin_mem rfl i
  have hsurj : ∀ y ∈ S, ∃ i, e i = y := fun y hy => by
    have : y ∈ range e := by rw [Finset.range_orderEmbOfFin]; exact hy
    exact this
  let x : ℕ → ℝ := fun k => if h : k < S.card then e ⟨k, h⟩ else b
  have hx : ∀ k (h : k < S.card), x k = e ⟨k, h⟩ := fun k h => dite_eq_left h
  refine ⟨⟨S.card - 1, x, ?_, ?_, fun k hk => ?_⟩, ?_⟩
  · rw [hx 0 hc]
    obtain ⟨i, hi⟩ := hsurj a ha
    refine le_antisymm ?_ (hS _ (hmem _)).1
    rw [← hi]
    exact e.monotone (Fin.mk_le_of_le_val (Nat.zero_le _))
  · rw [hx _ (by omega)]
    obtain ⟨i, hi⟩ := hsurj b hb
    refine le_antisymm (hS _ (hmem _)).2 ?_
    rw [← hi]
    exact e.monotone (Fin.le_def.2 (by have := i.2; simp only; omega))
  · rw [hx k (by omega), hx (k + 1) (by omega)]
    exact e.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))
  · ext y
    constructor
    · rintro ⟨k, hk, rfl⟩
      simp only at hk ⊢
      rw [hx k (by omega)]
      exact hmem _
    · intro hy
      obtain ⟨i, hi⟩ := hsurj y hy
      exact ⟨i, by have := i.2; simp only; omega, (hx i i.2).trans hi⟩

theorem Partition.points_finite (P : Partition a b) : P.points.Finite :=
  ((Set.finite_Iic P.n).image P.x).subset fun _ ⟨k, hk, h⟩ => ⟨k, hk, h⟩

theorem Partition.points_subset (P : Partition a b) : P.points ⊆ Icc a b := by
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨P.first.ge.trans (P.le (Nat.zero_le k) hk), (P.le hk le_rfl).trans P.last.le⟩

/-- The partition whose points are those of `P` and those of `Q`. -/
theorem common (P Q : Partition a b) : ∃ R : Partition a b, R.points = P.points ∪ Q.points := by
  have hf := P.points_finite.union Q.points_finite
  obtain ⟨R, hR⟩ := exists_partition (a := a) (b := b) hf.toFinset
    (hf.mem_toFinset.2 (Or.inl ⟨0, Nat.zero_le _, P.first⟩))
    (hf.mem_toFinset.2 (Or.inl ⟨P.n, le_rfl, P.last⟩))
    (fun y hy => (union_subset P.points_subset Q.points_subset) (hf.mem_toFinset.1 hy))
  exact ⟨R, hR.trans hf.coe_toFinset⟩

/-- Every partition has tags, for instance the left ends of its intervals. -/
def leftTags (P : Partition a b) : Tagged a b :=
  ⟨P, P.x, fun k hk => left_mem_Icc.2 (P.step k hk).le⟩

/-- Step 1: the tagged partitions form a directed set. -/
theorem directed (hab : a < b) : Stages (Tagged a b) := by
  refine ⟨?_, fun T T' => ?_⟩
  · obtain ⟨P, -⟩ := exists_partition (a := a) (b := b) {a, b} (by simp) (by simp) (by
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact left_mem_Icc.2 hab.le
      · rw [Finset.mem_singleton.1 hy]; exact right_mem_Icc.2 hab.le)
    exact ⟨leftTags P⟩
  · obtain ⟨R, hR⟩ := common T.toPartition T'.toPartition
    exact ⟨leftTags R, subset_union_left.trans hR.ge, subset_union_right.trans hR.ge⟩

/-! ### A finer partition has a larger lower and a smaller upper sum -/

/-- If all points of `P` are points of `Q`, then each interval of `P` is cut by `Q` into intervals.
Weights `c` on `P` and `d` on `Q` with `c ≤ d` whenever the interval of `Q` lies in that of `P` give
sums in the same order. -/
theorem sum_le_of_refines {P Q : Partition a b} (h : P.points ⊆ Q.points) {c d : ℕ → ℝ}
    (hcd : ∀ k < P.n, ∀ j < Q.n, P.x k ≤ Q.x j → Q.x (j + 1) ≤ P.x (k + 1) → c k ≤ d j) :
    P.sum c ≤ Q.sum d := by
  have hφ : ∀ k, ∃ j, k ≤ P.n → j ≤ Q.n ∧ Q.x j = P.x k := by
    intro k
    by_cases hk : k ≤ P.n
    · obtain ⟨j, hj, e⟩ := h ⟨k, hk, rfl⟩
      exact ⟨j, fun _ => ⟨hj, e⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose φ hφ using hφ
  have h0 : φ 0 = 0 := by
    by_contra hne
    have := Q.lt (Nat.pos_of_ne_zero hne) (hφ 0 (Nat.zero_le _)).1
    rw [(hφ 0 (Nat.zero_le _)).2, Q.first, P.first] at this
    exact lt_irrefl _ this
  have hn : φ P.n = Q.n := by
    by_contra hne
    have := Q.lt (lt_of_le_of_ne (hφ P.n le_rfl).1 hne) le_rfl
    rw [(hφ P.n le_rfl).2, Q.last, P.last] at this
    exact lt_irrefl _ this
  have key : ∀ k ≤ P.n, ∑ i ∈ Finset.range k, c i * (P.x (i + 1) - P.x i) ≤
      ∑ j ∈ Finset.range (φ k), d j * (Q.x (j + 1) - Q.x j) := by
    intro k
    induction k with
    | zero => intro _; simp [h0]
    | succ k ih =>
      intro hk
      obtain ⟨h1, e1⟩ := hφ k (by omega)
      obtain ⟨h2, e2⟩ := hφ (k + 1) hk
      have hlt : φ k ≤ φ (k + 1) := by
        by_contra hcon
        have := Q.lt (not_le.1 hcon) h1
        rw [e1, e2] at this
        exact lt_asymm this (P.step k hk)
      rw [Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico _ hlt]
      refine add_le_add (ih (by omega)) ?_
      rw [← e1, ← e2, ← Finset.sum_Ico_sub Q.x hlt, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
      exact mul_le_mul_of_nonneg_right (hcd k hk j (by omega) (e1 ▸ Q.le hj1 (by omega))
        (e2 ▸ Q.le hj2 h2)) (sub_nonneg.2 (Q.step j (by omega)).le)
  have := key P.n le_rfl
  rwa [hn] at this

/-- `f` is bounded on `[a,b]`. -/
abbrev Bounded (f : ℝ → ℝ) (a b : ℝ) : Prop := RiemannIntegral.Defs.Bounded f a b

theorem Partition.bounds (hf : Bounded f a b) (P : Partition a b) {k : ℕ} (hk : k < P.n) {y : ℝ}
    (hy : y ∈ Icc (P.x k) (P.x (k + 1))) :
    lo f (P.x k) (P.x (k + 1)) ≤ f y ∧ f y ≤ hi f (P.x k) (P.x (k + 1)) := by
  obtain ⟨M, hM⟩ := hf
  have hb : RiemannIntegral.Defs.Bounded f (P.x k) (P.x (k + 1)) :=
    ⟨M, fun t ht => hM t (P.cell_subset hk ht)⟩
  exact hb.bounds hy

theorem lower_mono (hf : Bounded f a b) {P Q : Partition a b} (h : P.points ⊆ Q.points) :
    lower f P ≤ lower f Q :=
  sum_le_of_refines h fun _ hk j hj h1 h2 => le_lo (Q.step j hj).le fun _ ht =>
    (P.bounds hf hk ⟨h1.trans ht.1, ht.2.trans h2⟩).1

theorem upper_anti (hf : Bounded f a b) {P Q : Partition a b} (h : P.points ⊆ Q.points) :
    upper f Q ≤ upper f P := by
  have key := sum_le_of_refines h (c := fun k => -hi f (P.x k) (P.x (k + 1)))
    (d := fun j => -hi f (Q.x j) (Q.x (j + 1))) fun _ hk j hj h1 h2 => neg_le_neg <|
      hi_le (Q.step j hj).le fun _ ht => (P.bounds hf hk ⟨h1.trans ht.1, ht.2.trans h2⟩).2
  simp only [Partition.sum, neg_mul, Finset.sum_neg_distrib] at key
  exact neg_le_neg_iff.1 key

/-- A Riemann sum lies between the lower and the upper sum of its partition. -/
theorem between (hf : Bounded f a b) (T : Tagged a b) :
    lower f T.toPartition ≤ riemann f T ∧ riemann f T ≤ upper f T.toPartition :=
  ⟨T.sum_le fun k hk => (T.bounds hf hk (T.tag k hk)).1,
    T.sum_le fun k hk => (T.bounds hf hk (T.tag k hk)).2⟩

/-- Every lower sum is at most every upper sum. -/
theorem lower_le_upper (hf : Bounded f a b) (P Q : Partition a b) : lower f P ≤ upper f Q := by
  obtain ⟨R, hR⟩ := common P Q
  have h := between hf (leftTags R)
  exact (lower_mono hf (subset_union_left.trans hR.ge)).trans
    ((h.1.trans h.2).trans (upper_anti hf (subset_union_right.trans hR.ge)))

/-- An integrable function has a partition with `U(f,P) - L(f,P) < ε`. -/
theorem exists_small_gap (hf : Bounded f a b) {J : ℝ} (hJ : HasIntegral f a b J) {ε : ℝ}
    (hε : 0 < ε) : ∃ P : Partition a b, upper f P - lower f P < ε := by
  obtain ⟨_, ⟨P, rfl⟩, hP, -⟩ := hJ.1.exists_between (sub_lt_self J (half_pos hε))
  obtain ⟨_, ⟨Q, rfl⟩, -, hQ⟩ := hJ.2.exists_between (lt_add_of_pos_right J (half_pos hε))
  obtain ⟨R, hR⟩ := common P Q
  have h1 := lower_mono hf (subset_union_left.trans hR.ge)
  have h2 := upper_anti hf (subset_union_right.trans hR.ge)
  simp only at hP hQ
  exact ⟨R, by linarith⟩

/-! ### Steps 2 and 3 -/

/-- Step 2: if `f` is integrable with the integral `J`, the net converges to `J`. -/
theorem converges_of_hasIntegral (hf : Bounded f a b) {J : ℝ} (hJ : HasIntegral f a b J) :
    Converges (riemann f : Tagged a b → ℝ) J := by
  rw [converges_iff]
  intro ε hε
  obtain ⟨P, hP⟩ := exists_small_gap hf hJ hε
  refine ⟨leftTags P, fun T hT => ?_⟩
  have h1 : lower f P ≤ lower f T.toPartition := lower_mono hf hT
  have h2 : upper f T.toPartition ≤ upper f P := upper_anti hf hT
  obtain ⟨h3, h4⟩ := between hf T
  have h5 : lower f P ≤ J := hJ.1.1 (mem_range_self P)
  have h6 : J ≤ upper f P := hJ.2.1 (mem_range_self P)
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- Step 3: tags with values close to the least upper bounds. -/
theorem exists_high_tags (P : Partition a b) {δ : ℝ} (hδ : 0 < δ) : ∃ T : Tagged a b,
    T.toPartition = P ∧ ∀ k < P.n, hi f (P.x k) (P.x (k + 1)) - δ < f (T.t k) := by
  have : ∀ k, ∃ t, k < P.n →
      t ∈ Icc (P.x k) (P.x (k + 1)) ∧ hi f (P.x k) (P.x (k + 1)) - δ < f t := by
    intro k
    by_cases hk : k < P.n
    · obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ := exists_lt_of_lt_csSup
        ((nonempty_Icc.2 (P.step k hk).le).image f) (sub_lt_self (hi f (P.x k) (P.x (k + 1))) hδ)
      exact ⟨t, fun _ => ⟨ht, h⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose t ht using this
  exact ⟨⟨P, t, fun k hk => (ht k hk).1⟩, rfl, fun k hk => (ht k hk).2⟩

/-- Step 3: tags with values close to the greatest lower bounds. -/
theorem exists_low_tags (P : Partition a b) {δ : ℝ} (hδ : 0 < δ) : ∃ T : Tagged a b,
    T.toPartition = P ∧ ∀ k < P.n, f (T.t k) < lo f (P.x k) (P.x (k + 1)) + δ := by
  have : ∀ k, ∃ t, k < P.n →
      t ∈ Icc (P.x k) (P.x (k + 1)) ∧ f t < lo f (P.x k) (P.x (k + 1)) + δ := by
    intro k
    by_cases hk : k < P.n
    · obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ := exists_lt_of_csInf_lt
        ((nonempty_Icc.2 (P.step k hk).le).image f)
        (lt_add_of_pos_right (lo f (P.x k) (P.x (k + 1))) hδ)
      exact ⟨t, fun _ => ⟨ht, h⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose t ht using this
  exact ⟨⟨P, t, fun k hk => (ht k hk).1⟩, rfl, fun k hk => (ht k hk).2⟩

/-- Step 3: some partition has its lower and its upper sum within `2ε` of the limit. -/
theorem exists_close (hab : a < b) {J : ℝ} (h : Converges (riemann f : Tagged a b → ℝ) J)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Partition a b, J - 2 * ε < lower f P ∧ upper f P < J + 2 * ε := by
  obtain ⟨T, hT⟩ := (converges_iff _ _).1 h ε hε
  have hba : 0 < b - a := sub_pos.2 hab
  have hδ : 0 < ε / (b - a) := div_pos hε hba
  have hmul : ε / (b - a) * (b - a) = ε := div_mul_cancel₀ ε hba.ne'
  refine ⟨T.toPartition, ?_, ?_⟩
  · obtain ⟨T', e, h'⟩ := exists_low_tags (f := f) T.toPartition hδ
    have h1 := (abs_lt.1 (hT T' (by rw [le_iff, e]))).1
    have h2 : riemann f T' ≤ lower f T.toPartition + ε := by
      rw [riemann, e, lower, ← hmul, ← Partition.sum_add_const]
      exact T.sum_le fun k hk => (h' k hk).le
    linarith
  · obtain ⟨T', e, h'⟩ := exists_high_tags (f := f) T.toPartition hδ
    have h1 := (abs_lt.1 (hT T' (by rw [le_iff, e]))).2
    have h2 : upper f T.toPartition ≤ riemann f T' + ε := by
      rw [riemann, e, upper, ← hmul, ← Partition.sum_add_const]
      exact T.sum_le fun k hk => by linarith [h' k hk]
    linarith

/-- Step 3: if the net converges to `J`, then `f` is integrable with the integral `J`. -/
theorem hasIntegral_of_converges (hab : a < b) (hf : Bounded f a b) {J : ℝ}
    (h : Converges (riemann f : Tagged a b → ℝ) J) : HasIntegral f a b J := by
  refine ⟨⟨?_, fun c hc => ?_⟩, ⟨?_, fun c hc => ?_⟩⟩
  · rintro _ ⟨Q, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨P, -, hP⟩ := exists_close hab h (half_pos hε)
    have := lower_le_upper hf Q P
    simp only
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨P, hP, -⟩ := exists_close hab h (half_pos hε)
    have : lower f P ≤ c := hc (mem_range_self P)
    linarith
  · rintro _ ⟨Q, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨P, hP, -⟩ := exists_close hab h (half_pos hε)
    have := lower_le_upper hf P Q
    simp only
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨P, -, hP⟩ := exists_close hab h (half_pos hε)
    have : c ≤ upper f P := hc (mem_range_self P)
    linarith

/-- top.filters.riemann-sums.proof. The tagged partitions of `[a,b]` form a directed set, and a bounded
function is integrable with the integral `J` if and only if the net of its Riemann sums converges to
`J`. -/
theorem riemann_sums (hab : a < b) : Stages (Tagged a b) ∧
    ∀ f : ℝ → ℝ, (∃ M, ∀ y ∈ Icc a b, |f y| ≤ M) → ∀ J : ℝ,
      HasIntegral f a b J ↔ Converges (riemann f : Tagged a b → ℝ) J :=
  ⟨directed hab, fun _ hf _ => ⟨converges_of_hasIntegral hf, hasIntegral_of_converges hab hf⟩⟩

end Arche.Lessons.First.W4Topology.RiemannSums
