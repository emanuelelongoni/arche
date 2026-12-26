import Arche.Lessons.Approximation.Kronecker
import Mathlib.Topology.Instances.AddCircle.Real

/-! Sums of good times. -/

open Filter Topology Finset
namespace Arche.Lessons.Next.N14Return.Sums

/-- The sums of different numbers from a finite list, among them the empty sum `0`. -/
def sums (F : Finset ℕ) : Finset ℕ := F.powerset.image fun G => ∑ i ∈ G, i

variable {X : Type*} [MetricSpace X] {T : X → X} {x : X} {ε : ℝ}

/-- All sums of different numbers from `F` carry `x` near itself. -/
def Serves (T : X → X) (x : X) (ε : ℝ) (F : Finset ℕ) : Prop :=
  ∀ s ∈ sums F, dist (T^[s] x) x < ε

/-- Step 1, one choice. A list that serves is continued by a larger time that still serves. -/
lemma next (hT : Continuous T) {k : ℕ → ℕ} (hk : StrictMono k)
    (lim : Tendsto (fun i => T^[k i] x) atTop (𝓝 x)) {F : Finset ℕ} (hF : Serves T x ε F) :
    ∃ n, 1 ≤ n ∧ (∀ m ∈ F, m < n) ∧ Serves T x ε (insert n F) := by
  -- each `T^s` is continuous at `x`, so all of them serve a small ball
  have near : ∀ᶠ z in 𝓝 x, ∀ s ∈ sums F, dist (T^[s] z) x < ε := by
    rw [Filter.eventually_all_finset]
    intro s hs
    exact ((hT.iterate s).continuousAt.eventually (Metric.isOpen_ball.mem_nhds (hF s hs)))
  obtain ⟨δ, hδ, ball⟩ := Metric.eventually_nhds_iff.mp near
  obtain ⟨i, hi, late⟩ := ((lim.eventually (Metric.ball_mem_nhds x hδ)).and
    (hk.tendsto_atTop.eventually_gt_atTop (F.sup id))).exists
  have above (m) (hm : m ∈ F) : m < k i := (le_sup (f := id) hm).trans_lt late
  refine ⟨k i, by omega, above, fun s hs => ?_⟩
  obtain ⟨G, hG, rfl⟩ := mem_image.mp hs
  rw [mem_powerset] at hG
  by_cases h : k i ∈ G
  · -- a new sum is `s + n` with an old sum `s`
    have old : ∑ j ∈ G.erase (k i), j ∈ sums F :=
      mem_image_of_mem _ (mem_powerset.mpr (subset_insert_iff.mp hG))
    rw [← sum_erase_add _ _ h, Function.iterate_add_apply]
    exact ball hi _ old
  · exact hF _ (mem_image_of_mem _ (mem_powerset.mpr ((subset_insert_iff_of_notMem h).mp hG)))

/-- Part (a). The times are chosen one after another. -/
lemma partA (hT : Continuous T) {k : ℕ → ℕ} (hk : StrictMono k)
    (lim : Tendsto (fun i => T^[k i] x) atTop (𝓝 x)) (hε : 0 < ε) :
    ∃ n : ℕ → ℕ, 1 ≤ n 0 ∧ StrictMono n ∧
      ∀ G : Finset ℕ, dist (T^[∑ i ∈ G, n i] x) x < ε := by
  let L := {F : Finset ℕ // Serves T x ε F}
  choose pick big above serve using fun F : L => next hT hk lim F.2
  let lists : ℕ → L := Nat.rec ⟨∅, by simpa [Serves, sums] using hε⟩
    fun _ F => ⟨insert (pick F) F.1, serve F⟩
  let n (j : ℕ) := pick (lists j)
  have list_succ (j) : (lists (j+1)).1 = insert (n j) (lists j).1 := rfl
  have list_eq (j) : (lists j).1 = (range j).image n := by
    induction j with
    | zero => rfl
    | succ j ih => rw [list_succ, ih, range_add_one, image_insert]
  have mono : StrictMono n := strictMono_nat_of_lt_succ fun j =>
    above (lists (j+1)) _ (by rw [list_succ]; exact mem_insert_self _ _)
  refine ⟨n, big _, mono, fun G => ?_⟩
  have h := (lists (G.sup id+1)).2
  refine h _ (mem_image.mpr ⟨G.image n, mem_powerset.mpr ?_, sum_image mono.injective.injOn⟩)
  have e := list_eq (G.sup id+1)
  rw [e]
  exact image_subset_image fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))

/-- The distance of a point of the circle `ℝ/ℤ` from the point moved by `t`, if `|t| ≤ 1/2`. -/
lemma moved (x : UnitAddCircle) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1/2) :
    dist (x+(t:UnitAddCircle)) x = t := by
  rw [dist_eq_norm, add_sub_cancel_left, (AddCircle.norm_coe_eq_abs_iff (1:ℝ) one_ne_zero).mpr
    (by rw [abs_of_nonneg h0]; simpa using h1), abs_of_nonneg h0]

/-- Part (b). Two good times that move `x` by almost `ε` in the same direction. -/
lemma partB {α ε : ℝ} (hα : Irrational α) (h0 : 0 < ε) (h1 : ε < 1/4) (x : UnitAddCircle) :
    ∃ n n' : ℕ, 1 ≤ n ∧ 1 ≤ n' ∧ n ≠ n' ∧
      dist ((fun y => y+(α:UnitAddCircle))^[n] x) x < ε ∧
      dist ((fun y => y+(α:UnitAddCircle))^[n'] x) x < ε ∧
      ε < dist ((fun y => y+(α:UnitAddCircle))^[n+n'] x) x := by
  -- different times, because the fractional parts lie in different intervals
  obtain ⟨n, m, hn, l1, u1⟩ := Approximation.Kronecker.smallSteps hα (show ε/2 < 3*ε/4 by linarith)
  obtain ⟨n', m', hn', l2, u2⟩ := Approximation.Kronecker.smallSteps hα (show 3*ε/4 < ε by linarith)
  lift n to ℕ using by omega
  lift n' to ℕ using by omega
  have ne : n ≠ n' := by
    rintro rfl
    have h3 : (m':ℝ) < m := by linarith
    have h4 : (m:ℝ)-m' < 1 := by linarith
    have h3 : m' < m := by exact_mod_cast h3
    have h4 : m-m' < 1 := by exact_mod_cast h4
    omega
  have it (n : ℕ) (m : ℤ) : (fun y => y+(α:UnitAddCircle))^[n] x
      = x+((n*α-m : ℝ):UnitAddCircle) := by
    have : ((n*α-m : ℝ):UnitAddCircle) = n • (α:UnitAddCircle) := by
      rw [AddCircle.coe_sub, ← nsmul_eq_mul, AddCircle.coe_nsmul]
      have : ((m:ℝ):UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨m, by simp⟩
      rw [this, sub_zero]
    rw [this, add_right_iterate]
  push_cast at l1 u1 l2 u2
  refine ⟨n, n', by omega, by omega, ne, ?_, ?_, ?_⟩
  · rw [it n m, moved x (by linarith) (by linarith)]; linarith
  · rw [it n' m', moved x (by linarith) (by linarith)]; linarith
  · rw [it (n+n') (m+m'), moved x (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; linarith

/-- `x.ana.recurrence.sums.solution`. (a) If `T^{k_i}(x) → x` for times `k_1 < k_2 < ⋯`, then there are
`1 ≤ n_1 < n_2 < ⋯` such that every sum of finitely many different ones of them carries `x` to a
distance less than `ε` from `x`. (b) For an irrational rotation of the circle `ℝ/ℤ` and `ε < 1/4` there
are two different times with this property whose sum does not have it. So the sequence of all `n` with
`d(T^n(x), x) < ε` does not serve in (a). -/
theorem sumsOfTimes :
    (∀ {X : Type*} [MetricSpace X] {T : X → X} {x : X} {k : ℕ → ℕ} {ε : ℝ}, Continuous T →
      StrictMono k → Tendsto (fun i => T^[k i] x) atTop (𝓝 x) → 0 < ε →
      ∃ n : ℕ → ℕ, 1 ≤ n 0 ∧ StrictMono n ∧
        ∀ G : Finset ℕ, G.Nonempty → dist (T^[∑ i ∈ G, n i] x) x < ε) ∧
    ∀ {α ε : ℝ} (x : UnitAddCircle), Irrational α → 0 < ε → ε < 1/4 →
      ∃ n n' : ℕ, 1 ≤ n ∧ 1 ≤ n' ∧ n ≠ n' ∧
        dist ((fun y => y+(α:UnitAddCircle))^[n] x) x < ε ∧
        dist ((fun y => y+(α:UnitAddCircle))^[n'] x) x < ε ∧
        ε < dist ((fun y => y+(α:UnitAddCircle))^[n+n'] x) x := by
  refine ⟨fun hT hk lim hε => ?_, fun x hα h0 h1 => partB hα h0 h1 x⟩
  obtain ⟨n, h1, h2, h3⟩ := partA hT hk lim hε
  exact ⟨n, h1, h2, fun G _ => h3 G⟩

end Arche.Lessons.Next.N14Return.Sums
