import Arche.Lessons.Next.N12Walks.Visits

/-!
# A walker who comes home again and again takes every way

The walk of `N12Walks/Visits.lean` on a countable group: the steps are independent and have the same
law. A way of the length `m` from home is given by its places `v 1, …, v m`. If the walk comes home
infinitely often and takes the way with a positive chance, then almost surely it takes the way
immediately after one of its visits home.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Fair.OwnWay
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical
open N12Walks.Visits

variable {G Ω : Type*} [Group G]

/-- In the `m` steps after the time `j` the walk goes through `v 1, …, v m`. -/
def Takes (v : ℕ → G) (m : ℕ) (y : ℕ → G) : Prop := ∀ i ∈ Icc 1 m, y i = v i

/-- The walk was looked at `k` times, always at home, and each time it did not take the way in the
next `m` steps; the next time to look, `n`, is the first visit home after these `m` steps. -/
def Miss (v : ℕ → G) (m : ℕ) : ℕ → (ℕ → G) → ℕ → Prop
  | 0, _, n => n = 0
  | k + 1, x, n => pos x n = 1 ∧ ∃ j, j + m ≤ n ∧ Miss v m k x j ∧
      ¬ Takes v m (fun i => pos x (j + i)) ∧ ∀ i, j + m ≤ i → i < n → pos x i ≠ 1

variable {v : ℕ → G} {m : ℕ}

lemma miss_home {k n : ℕ} {x : ℕ → G} (h : Miss v m k x n) : pos x n = 1 := by
  cases k with
  | zero => obtain rfl : n = 0 := h; rfl
  | succ k => exact h.1

lemma miss_unique (k : ℕ) (x : ℕ → G) : ∀ {a b}, Miss v m k x a → Miss v m k x b → a = b := by
  induction k with
  | zero => exact fun ha hb => Eq.trans ha (Eq.symm hb)
  | succ k ih =>
    rintro a b ⟨ha, i, hi, mi, -, fi⟩ ⟨hb, j, hj, mj, -, fj⟩
    obtain rfl := ih mi mj
    rcases lt_trichotomy a b with l | l | l
    · exact absurd ha (fj a hi l)
    · exact l
    · exact absurd hb (fi b hj l)

/-- Whether `n` is the time number `k` is known after `n` steps. -/
lemma miss_congr (k : ℕ) : ∀ {n : ℕ} {x y : ℕ → G}, (∀ i < n, x i = y i) →
    Miss v m k x n → Miss v m k y n := by
  induction k with
  | zero => exact fun _ h => h
  | succ k ih =>
    rintro n x y e ⟨home, j, hj, mj, no, first⟩
    have p (i : ℕ) (hi : i ≤ n) : pos y i = pos x i :=
      pos_congr fun a ha => (e a (ha.trans_le hi)).symm
    refine ⟨by rwa [p n le_rfl], j, hj, ih (fun i hi => e i (by omega)) mj, fun t => no ?_,
      fun i hi hn => by rw [p i hn.le]; exact first i hi hn⟩
    intro i hi
    exact (p (j + i) (by have := hi.2; omega)).symm.trans (t i hi)

lemma miss_dep (k n : ℕ) : DependsOn (fun x : ℕ → G => Miss v m k x n) (Iio n) := fun _ _ e =>
  propext ⟨miss_congr k e, miss_congr k fun i hi => (e i hi).symm⟩

/-- A walk that comes home infinitely often and never takes the way after a visit is looked at again
and again. -/
lemma miss_all {x : ℕ → G} (inf : {n | IsReturn x n}.Infinite)
    (never : ∀ j, pos x j = 1 → ¬ Takes v m fun i => pos x (j + i)) (k : ℕ) :
    ∃ n, Miss v m k x n := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih
    have next : ∃ n, j + m ≤ n ∧ pos x n = 1 := by
      obtain ⟨n, hn, l⟩ := inf.exists_gt (j + m)
      exact ⟨n, l.le, hn.2⟩
    exact ⟨Nat.find next, (Nat.find_spec next).2, j, (Nat.find_spec next).1, hj,
      never j (miss_home hj), fun i hi hn e => Nat.find_min next hn ⟨hi, e⟩⟩

variable [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]
  {P : Measure Ω} {s : ℕ → Ω → G}

/-- The chance to miss the way `k + 1` times is at most the chance to miss it `k` times, multiplied
by the chance to miss it once: whatever happened before the visit, the next steps are new. -/
lemma miss_succ (h : Steps P s) (k : ℕ) :
    P {ω | ∃ n, Miss v m (k + 1) (fun i => s i ω) n} ≤
      P {ω | ∃ n, Miss v m k (fun i => s i ω) n} *
        P {ω | ¬ Takes v m fun i => pos (fun i => s i ω) i} := by
  have dep : DependsOn (fun y : ℕ → G => ¬ Takes v m y) (Icc 1 m) := fun x y e => by
    simp only [Takes]
    exact propext (not_congr (forall₂_congr fun i hi => by rw [e i hi]))
  calc _ ≤ P (⋃ j, {ω | Miss v m k (fun i => s i ω) j ∧
          ¬ Takes v m fun i => pos (fun i => s i ω) (j + i)}) := by
        refine measure_mono fun ω ⟨n, _, j, _, mj, no, _⟩ => mem_iUnion.2 ⟨j, mj, no⟩
    _ ≤ ∑' j, P {ω | Miss v m k (fun i => s i ω) j ∧
          ¬ Takes v m fun i => pos (fun i => s i ω) (j + i)} := measure_iUnion_le _
    _ = ∑' j, P {ω | Miss v m k (fun i => s i ω) j} *
          P {ω | ¬ Takes v m fun i => pos (fun i => s i ω) i} :=
        tsum_congr fun j => cut h j m (miss_dep k j) (fun _ => miss_home) dep
    _ = _ := by
        rw [ENNReal.tsum_mul_right, ofPred_exists, measure_iUnion]
        · exact fun i j ij => disjoint_left.2 fun ω a b => ij (miss_unique k _ a b)
        · exact fun j => measurable_event h.meas (miss_dep k j)

lemma miss_pow (h : Steps P s) (k : ℕ) : P {ω | ∃ n, Miss v m k (fun i => s i ω) n} ≤
    P {ω | ¬ Takes v m fun i => pos (fun i => s i ω) i} ^ k := by
  have : IsProbabilityMeasure P := h.indep.isProbabilityMeasure
  induction k with
  | zero => simpa using prob_le_one
  | succ k ih => rw [pow_succ]; exact (miss_succ h k).trans (mul_le_mul_left ih _)

/-- Almost surely the walk takes the way after one of its visits home. -/
theorem takes (h : Steps P s) (inf : ∀ᵐ ω ∂P, {n | IsReturn (fun i => s i ω) n}.Infinite)
    (chance : P {ω | ¬ Takes v m fun i => pos (fun i => s i ω) i} < 1) :
    ∀ᵐ ω ∂P, ∃ j, pos (fun i => s i ω) j = 1 ∧ Takes v m fun i => pos (fun i => s i ω) (j + i) := by
  have none : P {ω | ∀ k, ∃ n, Miss v m k (fun i => s i ω) n} = 0 := by
    refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one chance)
      fun k => le_trans (measure_mono ?_) (miss_pow h k)) bot_le
    exact fun ω hω => hω k
  filter_upwards [inf, measure_eq_zero_iff_ae_notMem.1 none] with ω a b
  by_contra! c
  exact b fun k => miss_all a c k

end Arche.Lessons.Next.N12Fair.OwnWay
