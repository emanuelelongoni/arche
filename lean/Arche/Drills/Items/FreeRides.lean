import Arche.Lessons.First.W5Operators.NullSequences
import Mathlib.LinearAlgebra.Quotient.Basic

set_option autoImplicit false

namespace Arche.Drills.Items.FreeRides

/-!
Certificates for the drills of `library/drills/dev.ana.operators.quotient.free-rides.yaml`.

In the drills of the pile "What remains of a list?" a list is a function `x : ℕ → ℝ` of which only the
entries `x n` with `1 ≤ n` count, so the places have the numbers of the drill. In the last two drills
the places are numbered from `0`, so the place `n` there is the place `n + 1` of the text.
-/

open Filter Topology Set

/-! ### Other trams -/

/-- The sum of the sizes. -/
def sumLength (v : ℝ × ℝ) : ℝ := |v.1| + |v.2|

/-- The larger of the two sizes. -/
def maxLength (v : ℝ × ℝ) : ℝ := max |v.1| |v.2|

/-- Drill `dev.ana.operators.quotient.free-rides/other-trams`. Among the vectors `(5,1) - t(1,1)` the
least length is `4` for the sum of the sizes and `2` for the larger of the two. The vectors are
`(5 - t, 1 - t)`. The sum is `4` for `t` between `1` and `5` and larger for all others. The larger of
the two is `2` for `t = 3` only, where the two sizes are equal, and the vector is then `(2,-2)`. -/
theorem other_trams :
    (IsLeast (range fun t : ℝ => sumLength ((5, 1) - t • (1, 1))) 4 ∧
      IsLeast (range fun t : ℝ => maxLength ((5, 1) - t • (1, 1))) 2) ∧
    (∀ t : ℝ, ((5, 1) - t • (1, 1) : ℝ × ℝ) = (5 - t, 1 - t)) ∧
    (∀ t : ℝ, (t ∈ Icc (1 : ℝ) 5 → sumLength (5 - t, 1 - t) = 4) ∧
      (t ∉ Icc (1 : ℝ) 5 → 4 < sumLength (5 - t, 1 - t))) ∧
    (∀ t : ℝ, (|5 - t| = |1 - t| ↔ t = 3) ∧ (t ≠ 3 → 2 < maxLength (5 - t, 1 - t))) ∧
    (((5, 1) - (3 : ℝ) • (1, 1) : ℝ × ℝ) = (2, -2) ∧ maxLength (2, -2) = 2) := by
  have e : ∀ t : ℝ, ((5, 1) - t • (1, 1) : ℝ × ℝ) = (5 - t, 1 - t) := fun t => by simp
  have s1 : ∀ t : ℝ, t ∈ Icc (1 : ℝ) 5 → sumLength (5 - t, 1 - t) = 4 := fun t ht => by
    simp only [sumLength]
    rw [abs_of_nonneg (by linarith [ht.2]), abs_of_nonpos (by linarith [ht.1])]
    ring
  have s2 : ∀ t : ℝ, t ∉ Icc (1 : ℝ) 5 → 4 < sumLength (5 - t, 1 - t) := fun t ht => by
    simp only [sumLength]
    by_cases h : 1 ≤ t
    · have : 5 < t := not_le.1 fun h' => ht ⟨h, h'⟩
      linarith [neg_le_abs (5 - t), neg_le_abs (1 - t)]
    · linarith [le_abs_self (5 - t), le_abs_self (1 - t)]
  have m1 : ∀ t : ℝ, t ≠ 3 → 2 < maxLength (5 - t, 1 - t) := fun t ht => by
    rcases lt_or_gt_of_ne ht with h | h
    · exact lt_max_of_lt_left (by linarith [le_abs_self (5 - t)])
    · exact lt_max_of_lt_right (by linarith [neg_le_abs (1 - t)])
  have m0 : maxLength (2, -2) = 2 := by norm_num [maxLength]
  have e3 : ((5, 1) - (3 : ℝ) • (1, 1) : ℝ × ℝ) = (2, -2) := by rw [e]; norm_num
  refine ⟨⟨⟨⟨1, ?_⟩, ?_⟩, ⟨3, ?_⟩, ?_⟩, e, fun t => ⟨s1 t, s2 t⟩, fun t => ⟨⟨fun h => ?_, ?_⟩, m1 t⟩,
    e3, m0⟩
  · dsimp only
    rw [e, s1 1 (by norm_num)]
  · rintro _ ⟨t, rfl⟩
    dsimp only
    rw [e]
    by_cases ht : t ∈ Icc (1 : ℝ) 5
    · exact (s1 t ht).ge
    · exact (s2 t ht).le
  · dsimp only
    rw [e3, m0]
  · rintro _ ⟨t, rfl⟩
    dsimp only
    by_cases ht : t = 3
    · rw [ht, e3, m0]
    · rw [e]
      exact (m1 t ht).le
  · rcases abs_eq_abs.1 h with h | h <;> linarith
  · rintro rfl
    norm_num

/-- The free steps: the multiples of `(1, 1)`. -/
def free : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {(1, 1)}

/-- The place `Q` can be reached from `P` by free steps only. -/
def Reach (P Q : ℝ × ℝ) : Prop := ∃ t : ℝ, Q = P + t • (1, 1)

/-- Drill `dev.ana.operators.quotient.free-rides/same-class`. From `(5,1)` one reaches `(7,3)` and
`(4,0)` by free steps, but not `(1,5)` and `(0,0)`. For any two places the following say the same: one
is reached from the other, their difference is a multiple of `(1,1)`, they are in the same class, and
`a - b` is the same at both. The differences and the values of `a - b` are those of the
explanation. -/
theorem same_class :
    (Reach (5, 1) (7, 3) ∧ Reach (5, 1) (4, 0) ∧ ¬ Reach (5, 1) (1, 5) ∧ ¬ Reach (5, 1) (0, 0)) ∧
    (∀ P Q : ℝ × ℝ, (Reach P Q ↔ Q - P ∈ free) ∧
      (Reach P Q ↔ (Submodule.Quotient.mk P : (ℝ × ℝ) ⧸ free) = Submodule.Quotient.mk Q) ∧
      (Reach P Q ↔ P.1 - P.2 = Q.1 - Q.2)) ∧
    (((7, 3) - (5, 1) : ℝ × ℝ) = (2, 2) ∧ ((4, 0) - (5, 1) : ℝ × ℝ) = (-1, -1) ∧
      ((1, 5) - (5, 1) : ℝ × ℝ) = (-4, 4) ∧ ((0, 0) - (5, 1) : ℝ × ℝ) = (-5, -1)) ∧
    ((5 - 1 : ℝ) = 4 ∧ (7 - 3 : ℝ) = 4 ∧ (4 - 0 : ℝ) = 4 ∧ (1 - 5 : ℝ) = -4 ∧ (0 - 0 : ℝ) = 0) := by
  have h1 : ∀ P Q : ℝ × ℝ, Reach P Q ↔ P.1 - P.2 = Q.1 - Q.2 := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    simp only [Reach, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, mul_one]
    exact ⟨fun ⟨t, h, h'⟩ => by linarith, fun h => ⟨c - a, by ring, by linarith⟩⟩
  have h2 : ∀ P Q : ℝ × ℝ, Reach P Q ↔ Q - P ∈ free := fun P Q => by
    rw [free, Submodule.mem_span_singleton]
    exact exists_congr fun t => by rw [eq_sub_iff_add_eq', eq_comm]
  refine ⟨?_, fun P Q => ⟨h2 P Q, ?_, h1 P Q⟩, ?_, by norm_num⟩
  · simp only [h1]
    norm_num
  · rw [h2, eq_comm (a := (Submodule.Quotient.mk P : (ℝ × ℝ) ⧸ free)), Submodule.Quotient.eq]
  · norm_num

/-! ### What remains of a list? -/

/-- The length of the list `x₁, x₂, x₃, …` is `r`: the least upper bound of the `|xₙ|`. -/
def Length (x : ℕ → ℝ) (r : ℝ) : Prop := IsLUB ((fun n => |x n|) '' Ici 1) r

/-- The list is bounded. -/
def IsBounded (x : ℕ → ℝ) : Prop := ∃ M, ∀ n ≥ 1, |x n| ≤ M

/-- The list goes to `0`. -/
def Fades (u : ℕ → ℝ) : Prop := Tendsto u atTop (𝓝 0)

/-- The list has only `0` from some place on. -/
def IsFinite (u : ℕ → ℝ) : Prop := ∃ N, ∀ n ≥ N, u n = 0

/-- `L` is the greatest lower bound of the lengths of all `x - u`, where `u` has the property `P`: the
distance of `x` from the lists with this property. -/
def Distance (P : (ℕ → ℝ) → Prop) (x : ℕ → ℝ) (L : ℝ) : Prop :=
  IsGLB {r | ∃ u, P u ∧ Length (fun n => x n - u n) r} L

theorem IsFinite.fades {u : ℕ → ℝ} (h : IsFinite u) : Fades u := by
  obtain ⟨N, hN⟩ := h
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn => (hN n hn).symm)

/-- Entries that come back again and again to the height `L` cannot be removed. -/
theorem le_length {x u : ℕ → ℝ} {L r : ℝ} (hx : ∀ ε > 0, ∃ᶠ n in atTop, L - ε ≤ |x n|)
    (hu : Fades u) (hr : Length (fun n => x n - u n) r) : L ≤ r := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 : ∀ᶠ n in atTop, |u n| < ε / 2 := by
    simpa using (Metric.tendsto_nhds.1 hu) (ε / 2) (half_pos hε)
  obtain ⟨n, hn, h2, h3⟩ :=
    ((hx (ε / 2) (half_pos hε)).and_eventually (h1.and (eventually_ge_atTop 1))).exists
  have h4 : |x n - u n| ≤ r := hr.1 ⟨n, h3, rfl⟩
  linarith [abs_sub_abs_le_abs_sub (x n) (u n)]

/-- The length of a bounded list after division by the lists that go to `0`, or its distance from the
finite lists, is `L` if the late entries are at most `L + ε` in size and come back to `L - ε` again
and again, for every `ε > 0`. -/
theorem distance {P : (ℕ → ℝ) → Prop} (hP : ∀ u, IsFinite u → P u) (hP' : ∀ u, P u → Fades u)
    {x : ℕ → ℝ} (hb : IsBounded x) {L : ℝ} (h1 : ∀ ε > 0, ∀ᶠ n in atTop, |x n| ≤ L + ε)
    (h2 : ∀ ε > 0, ∃ᶠ n in atTop, L - ε ≤ |x n|) : Distance P x L := by
  refine ⟨fun r ⟨u, hu, hr⟩ => le_length h2 (hP' u hu) hr, fun b hb' => ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨M, hM⟩ := hb
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1 ε hε)
  have h0 : 0 ≤ L + ε := (abs_nonneg _).trans (hN N le_rfl)
  let u : ℕ → ℝ := fun n => if n < N then x n else 0
  have hle : ∀ n, |x n - u n| ≤ L + ε := fun n => by
    by_cases h : n < N
    · simpa [u, h] using h0
    · simpa [u, h] using hN n (not_lt.1 h)
  obtain ⟨r, hr⟩ := Real.exists_isLUB (s := (fun n => |x n - u n|) '' Ici 1)
    ⟨_, 1, Set.mem_Ici.2 le_rfl, rfl⟩ ⟨L + ε, by rintro _ ⟨n, -, rfl⟩; exact hle n⟩
  have hu : IsFinite u := ⟨N, fun n hn => by simp [u, not_lt.2 hn]⟩
  exact (hb' ⟨u, hP u hu, hr⟩).trans (hr.2 (by rintro _ ⟨n, -, rfl⟩; exact hle n))

/-- The case where the sizes `|xₙ|` converge. -/
theorem distance_of_tendsto {P : (ℕ → ℝ) → Prop} (hP : ∀ u, IsFinite u → P u)
    (hP' : ∀ u, P u → Fades u) {x : ℕ → ℝ} (hb : IsBounded x) {L : ℝ}
    (h : Tendsto (fun n => |x n|) atTop (𝓝 L)) : Distance P x L :=
  distance hP hP' hb (fun _ hε => (h.eventually (gt_mem_nhds (by linarith))).mono fun _ => le_of_lt)
    fun _ hε => ((h.eventually (lt_mem_nhds (by linarith))).mono fun _ => le_of_lt).frequently

/-- The places `10, 100, 1000, …`. -/
def Rare (n : ℕ) : Prop := ∃ k ≥ 1, n = 10 ^ k

theorem frequently_rare : ∃ᶠ n in atTop, Rare n :=
  frequently_atTop.2 fun N => ⟨10 ^ (N + 1),
    (Nat.lt_pow_self (by norm_num : 1 < 10)).le.trans (Nat.pow_le_pow_right (by norm_num) N.le_succ),
    N + 1, by omega, rfl⟩

open Classical in
/-- The entry `a` in the places `10, 100, 1000, …`, and `b` in all others. -/
noncomputable def rarely (a b : ℝ) (n : ℕ) : ℝ := if Rare n then a else b

theorem rarely_of {a b : ℝ} {n : ℕ} (h : Rare n) : rarely a b n = a := by simp [rarely, h]

theorem rarely_le {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (n : ℕ) : |rarely a b n| ≤ a := by
  unfold rarely
  split_ifs
  · rw [abs_of_nonneg (hb.trans hab)]
  · rwa [abs_of_nonneg hb]

theorem rarely_distance {P : (ℕ → ℝ) → Prop} (hP : ∀ u, IsFinite u → P u)
    (hP' : ∀ u, P u → Fades u) {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    Distance P (rarely a b) a :=
  distance hP hP' ⟨a, fun n _ => rarely_le hb hab n⟩
    (fun ε hε => Eventually.of_forall fun n => by linarith [rarely_le hb hab n])
    fun ε hε => frequently_rare.mono fun n hn => by
      rw [rarely_of hn, abs_of_nonneg (hb.trans hab)]
      linarith

theorem inv_le_one' {n : ℕ} (hn : 1 ≤ n) : 0 ≤ 1 / (n : ℝ) ∧ 1 / (n : ℝ) ≤ 1 :=
  ⟨by positivity, by rw [div_le_one (by positivity)]; exact_mod_cast hn⟩

/-- Drill `dev.ana.operators.quotient.free-rides/what-remains`. The four lists are bounded, and the
greatest lower bounds of the lengths of all `x - u` with `uₙ → 0` are `2`, `0`, `3`, `5`. The first list
converges to `2`, the second goes to `0`, and the sizes in the third go to `3`. In the fourth the entry
`5` comes again and again, and whatever list that goes to `0` is subtracted, from some place on every
entry changes by less than any given `ε > 0`, and what remains of the entries `5` is larger than
`5 - ε`. -/
theorem what_remains :
    (Distance Fades (fun n => 2 + 1 / (n : ℝ)) 2 ∧
      Distance Fades (fun n => if n ≤ 1000 then 1000 else 0) 0 ∧
      Distance Fades (fun n => (-1) ^ n * (3 - 1 / (n : ℝ))) 3 ∧
      Distance Fades (rarely 5 1) 5) ∧
    (IsBounded (fun n => 2 + 1 / (n : ℝ)) ∧ IsBounded (fun n => if n ≤ 1000 then 1000 else 0) ∧
      IsBounded (fun n => (-1) ^ n * (3 - 1 / (n : ℝ))) ∧ IsBounded (rarely 5 1)) ∧
    (Tendsto (fun n : ℕ => 2 + 1 / (n : ℝ)) atTop (𝓝 2) ∧
      Fades (fun n => if n ≤ 1000 then 1000 else 0) ∧
      Tendsto (fun n : ℕ => |(-1) ^ n * (3 - 1 / (n : ℝ))|) atTop (𝓝 3)) ∧
    (∃ᶠ n in atTop, rarely 5 1 n = 5) ∧
    ∀ u, Fades u → ∀ ε > 0, ∀ᶠ n in atTop,
      |u n| < ε ∧ (rarely 5 1 n = 5 → 5 - ε < |rarely 5 1 n - u n|) := by
  have t0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have t1 : Tendsto (fun n : ℕ => 2 + 1 / (n : ℝ)) atTop (𝓝 2) := by
    simpa using t0.const_add (2 : ℝ)
  have t2 : Fades (fun n => if n ≤ 1000 then 1000 else 0) :=
    IsFinite.fades ⟨1001, fun n hn => ite_eq_right (by omega)⟩
  have t3 : Tendsto (fun n : ℕ => |(-1) ^ n * (3 - 1 / (n : ℝ))|) atTop (𝓝 3) := by
    simpa [abs_mul] using (t0.const_sub (3 : ℝ)).abs
  have b1 : IsBounded (fun n => 2 + 1 / (n : ℝ)) := ⟨3, fun n hn => by
    obtain ⟨h, h'⟩ := inv_le_one' hn
    rw [abs_of_nonneg (by linarith)]
    linarith⟩
  have b2 : IsBounded (fun n => if n ≤ 1000 then 1000 else 0) := ⟨1000, fun n _ => by
    dsimp only
    split_ifs <;> norm_num⟩
  have b3 : IsBounded (fun n => (-1) ^ n * (3 - 1 / (n : ℝ))) := ⟨3, fun n hn => by
    obtain ⟨h, h'⟩ := inv_le_one' hn
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by linarith)]
    linarith⟩
  have f : ∀ u, IsFinite u → Fades u := fun u => IsFinite.fades
  have g : ∀ u, Fades u → Fades u := fun _ => id
  refine ⟨⟨distance_of_tendsto f g b1 (by simpa using t1.abs),
    distance_of_tendsto f g b2 (by simpa using Tendsto.abs t2), distance_of_tendsto f g b3 t3,
    rarely_distance f g zero_le_one (by norm_num)⟩,
    ⟨b1, b2, b3, 5, fun n _ => rarely_le zero_le_one (by norm_num) n⟩, ⟨t1, t2, t3⟩,
    frequently_rare.mono fun n => rarely_of, fun u hu ε hε => ?_⟩
  refine (Metric.tendsto_nhds.1 hu ε hε).mono fun n hn => ?_
  rw [Real.dist_0_eq_abs] at hn
  refine ⟨hn, fun h => ?_⟩
  rw [h]
  linarith [le_abs_self (5 - u n), le_abs_self (u n)]

/-- A list has the distance `0` from the finite lists if and only if it goes to `0`. -/
theorem distance_finite_iff (x : ℕ → ℝ) : Distance IsFinite x 0 ↔ Fades x := by
  constructor
  · refine fun h => Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨r, ⟨u, ⟨N, hN⟩, hr⟩, -, hlt⟩ := h.exists_between hε
    refine ⟨max N 1, fun n hn => ?_⟩
    have : |x n - u n| ≤ r := hr.1 ⟨n, le_of_max_le_right hn, rfl⟩
    rw [hN n (le_of_max_le_left hn)] at this
    rw [Real.dist_eq]
    exact this.trans_lt hlt
  · intro h
    obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto x h).exists_norm_le
    exact distance_of_tendsto (fun _ => id) (fun _ => IsFinite.fades)
      ⟨M, fun n _ => hM _ (mem_range_self n)⟩ (by simpa using Tendsto.abs h)

/-- Drill `dev.ana.operators.quotient.free-rides/close-to-finite`. The first two lists have the distance
`0` from the finite lists. The third and the fourth have the distance `1`, so not `0`. A list has the
distance `0` if and only if it goes to `0`. The first list is finite, the second is not. In the third
and the fourth the entry `1` comes again and again, and for every finite list `u` there is a place where
the entry is `1` and that of `u` is `0`. All four are bounded. -/
theorem close_to_finite :
    (Distance IsFinite (fun n => if n ≤ 3 then 7 else 0) 0 ∧
      Distance IsFinite (fun n => 1 / √(n : ℝ)) 0 ∧
      ¬ Distance IsFinite (fun _ => 1) 0 ∧ ¬ Distance IsFinite (rarely 1 0) 0) ∧
    (Distance IsFinite (fun _ => 1) 1 ∧ Distance IsFinite (rarely 1 0) 1) ∧
    (∀ x, Distance IsFinite x 0 ↔ Fades x) ∧
    (IsFinite (fun n => if n ≤ 3 then 7 else 0) ∧ ¬ IsFinite (fun n => 1 / √(n : ℝ))) ∧
    (∀ u, IsFinite u → (∃ n ≥ 1, u n = 0) ∧ ∃ n ≥ 1, rarely 1 0 n = 1 ∧ u n = 0) ∧
    (IsBounded (fun n => if n ≤ 3 then 7 else 0) ∧ IsBounded (fun n => 1 / √(n : ℝ)) ∧
      IsBounded (fun _ => 1) ∧ IsBounded (rarely 1 0)) := by
  have a1 : IsFinite (fun n => if n ≤ 3 then 7 else 0) := ⟨4, fun n hn => ite_eq_right (by omega)⟩
  have a2 : Fades (fun n => 1 / √(n : ℝ)) := by
    simpa only [Fades, one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have b3 : IsBounded (fun _ => 1) := ⟨1, fun _ _ => by simp⟩
  have a3 : Distance IsFinite (fun _ => 1) 1 :=
    distance_of_tendsto (fun _ => id) (fun _ => IsFinite.fades) b3 (by simp)
  have a4 : Distance IsFinite (rarely 1 0) 1 :=
    rarely_distance (fun _ => id) (fun _ => IsFinite.fades) le_rfl zero_le_one
  refine ⟨⟨(distance_finite_iff _).2 a1.fades, (distance_finite_iff _).2 a2,
    fun h => zero_ne_one (h.unique a3), fun h => zero_ne_one (h.unique a4)⟩, ⟨a3, a4⟩,
    distance_finite_iff, ⟨a1, ?_⟩, ?_, ⟨7, fun n _ => ?_⟩, ⟨1, fun n hn => ?_⟩, b3,
    1, fun n _ => rarely_le le_rfl zero_le_one n⟩
  · rintro ⟨N, hN⟩
    have := hN (N + 1) (by omega)
    have pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    exact (one_div_pos.2 (Real.sqrt_pos.2 pos)).ne' this
  · rintro u ⟨N, hN⟩
    obtain ⟨n, h1, h2⟩ := (frequently_rare.and_eventually (eventually_ge_atTop (max N 1))).exists
    exact ⟨⟨n, le_of_max_le_right h2, hN n (le_of_max_le_left h2)⟩,
      n, le_of_max_le_right h2, rarely_of h1, hN n (le_of_max_le_left h2)⟩
  · dsimp only
    split_ifs <;> norm_num
  · have : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn)
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ this (by positivity)

/-! ### Seen from the classes -/

/-- All lists that converge. -/
def Conv : Submodule ℝ (ℕ → ℝ) where
  carrier := {x | ∃ a, Tendsto x atTop (𝓝 a)}
  add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, ha.add hb⟩
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  smul_mem' t _ := fun ⟨a, ha⟩ => ⟨t • a, ha.const_smul t⟩

/-- The lists that go to `0`, as a subspace. -/
def Null : Submodule ℝ Conv where
  carrier := {x | Tendsto x.1 atTop (𝓝 0)}
  add_mem' {x y} hx hy := by
    have := Tendsto.add hx hy
    rwa [add_zero] at this
  zero_mem' := tendsto_const_nhds
  smul_mem' t x hx := by
    have := Tendsto.const_smul hx t
    rwa [smul_zero] at this

/-- The linear map `x ↦ lim xₙ`. -/
noncomputable def lim : Conv →ₗ[ℝ] ℝ where
  toFun x := x.2.choose
  map_add' x y := tendsto_nhds_unique (x + y).2.choose_spec (x.2.choose_spec.add y.2.choose_spec)
  map_smul' t x := tendsto_nhds_unique (t • x).2.choose_spec (x.2.choose_spec.const_smul t)

theorem lim_spec (x : Conv) : Tendsto x.1 atTop (𝓝 (lim x)) := x.2.choose_spec

/-- The linear map `x ↦ x₁`, the first entry. -/
def first : Conv →ₗ[ℝ] ℝ := (LinearMap.proj 0).comp Conv.subtype

theorem tendsto_places : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
  tendsto_atTop_mono (fun n => show n ≤ 2 * n + 1 by omega) tendsto_id

/-- The linear map that sends a list to the list `x₂, x₄, x₆, …` of its entries in even places. In Lean
these are the places `1, 3, 5, …`. -/
def even : Conv →ₗ[ℝ] Conv where
  toFun x := ⟨fun n => x.1 (2 * n + 1), x.2.imp fun _ h =>
    h.comp tendsto_places⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `f` is a map on the classes: there is a map on `Conv/Null` whose value at the class of `x` is
`f x`. -/
def Passes (f : Conv →ₗ[ℝ] ℝ) : Prop := ∃ g : Conv ⧸ Null → ℝ, ∀ x, g (Submodule.Quotient.mk x) = f x

/-- A linear map is a map on the classes exactly if it is `0` on what counts as zero. -/
theorem passes_iff (f : Conv →ₗ[ℝ] ℝ) : Passes f ↔ ∀ u ∈ Null, f u = 0 := by
  constructor
  · rintro ⟨g, hg⟩ u hu
    rw [← hg, (Submodule.Quotient.mk_eq_zero Null).2 hu, ← Submodule.Quotient.mk_zero, hg, map_zero]
  · exact fun h => ⟨Null.liftQ f h, fun x => rfl⟩

/-- The list `1, 0, 0, 0, …`. -/
def one0 : Conv := ⟨fun n => if n = 0 then 1 else 0, 0,
  tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn => (ite_eq_right (by omega)).symm)⟩

theorem one0_mem : one0 ∈ Null :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn => (ite_eq_right (by omega)).symm)

/-- Drill `dev.ana.operators.quotient.free-rides/which-pass`. The maps `lim xₙ` and `lim x₂ₙ` are maps on
the classes, and `x₁` and `lim xₙ - x₁` are not. The first and the last are the same map, and the limit
does not change if one adds a list that goes to `0`. The list `1, 0, 0, 0, …` goes to `0`, and the second
map gives `1` for it and the third `-1`. A linear map is a map on the classes exactly if it is `0` on all
lists that go to `0`. -/
theorem which_pass :
    (Passes lim ∧ ¬ Passes first ∧ ¬ Passes (lim - first) ∧ Passes (lim ∘ₗ even)) ∧
    (∀ x : Conv, Tendsto x.1 atTop (𝓝 (lim x)) ∧ first x = x.1 0 ∧
      ∀ n, (even x).1 n = x.1 (2 * n + 1)) ∧
    (lim ∘ₗ even = lim ∧ ∀ x, ∀ u ∈ Null, lim (x + u) = lim x) ∧
    (one0 ∈ Null ∧ (one0.1 0 = 1 ∧ ∀ n ≥ 1, one0.1 n = 0) ∧
      first one0 = 1 ∧ (lim - first) one0 = -1) ∧
    ∀ f : Conv →ₗ[ℝ] ℝ, Passes f ↔ ∀ u ∈ Null, f u = 0 := by
  have h0 : ∀ u ∈ Null, lim u = 0 := fun u hu => tendsto_nhds_unique (lim_spec u) hu
  have he : lim ∘ₗ even = lim := LinearMap.ext fun x =>
    tendsto_nhds_unique (lim_spec (even x))
      ((lim_spec x).comp tendsto_places)
  have f0 : one0.1 0 = 1 := by simp [one0]
  have f1 : first one0 = 1 := f0
  have f2 : (lim - first) one0 = -1 := by
    rw [LinearMap.sub_apply, h0 _ one0_mem, f1, zero_sub]
  refine ⟨⟨(passes_iff _).2 h0, fun h => ?_, fun h => ?_, by rw [he]; exact (passes_iff _).2 h0⟩,
    fun x => ⟨lim_spec x, rfl, fun n => rfl⟩, ⟨he, fun x u hu => by rw [map_add, h0 u hu, add_zero]⟩,
    ⟨one0_mem, ⟨f0, fun n hn => ite_eq_right (by omega)⟩, f1, f2⟩, passes_iff⟩
  · have := (passes_iff _).1 h _ one0_mem
    rw [f1] at this
    exact one_ne_zero this
  · have := (passes_iff _).1 h _ one0_mem
    rw [f2] at this
    norm_num at this

open Arche.Lessons.First.W5Operators.NullSequences

/-- The finite lists, as a subspace of the lists that go to `0`. -/
noncomputable def finiteLists : Submodule ℝ (c0 ℝ) := (c00 ℝ).comap (c0 ℝ).subtype

/-- Every class `x + U` has the length `0`. -/
def AllZero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Submodule ℝ V) : Prop :=
  ∀ x : V, IsGLB ((fun u => ‖x - u‖) '' (U : Set V)) 0

/-- All classes have the length `0` exactly if `U` comes as close as one likes to every vector. -/
theorem allZero_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Submodule ℝ V) :
    AllZero U ↔ ∀ x : V, ∀ ε > 0, ∃ u ∈ U, ‖x - u‖ < ε := by
  refine ⟨fun h x ε hε => ?_, fun h x => ⟨?_, fun b hb => ?_⟩⟩
  · obtain ⟨_, ⟨u, hu, rfl⟩, -, hlt⟩ := (h x).exists_between hε
    exact ⟨u, hu, hlt⟩
  · rintro _ ⟨u, -, rfl⟩
    exact norm_nonneg _
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨u, hu, hlt⟩ := h x ε hε
    rw [zero_add]
    exact (hb ⟨u, hu, rfl⟩).trans hlt.le

/-- Drill `dev.ana.operators.quotient.free-rides/all-lengths-zero`. The answer is no. The example is that
of the explanation: `V` consists of the real lists that go to `0`, with the largest `|xₙ|` as length,
and `U` of the finite lists. All classes have the length `0`, and `U` is not all of `V`. In every normed
space all classes have the length `0` exactly if `U` comes as close as one likes to every vector, and if
`U` is closed besides, then `U` is all of `V`. -/
theorem all_lengths_zero :
    (¬ ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Submodule ℝ V),
      AllZero U → U = ⊤) ∧
    (AllZero finiteLists ∧ finiteLists ≠ ⊤) ∧
    ((∀ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) → ∃ x : c0 ℝ, ∀ n, x.1 n = f n) ∧
      (∀ x : c0 ℝ, Tendsto (fun n => x.1 n) atTop (𝓝 0) ∧ IsGreatest (range fun n => |x.1 n|) ‖x‖) ∧
      ∀ x : c0 ℝ, x ∈ finiteLists ↔ ∃ N, ∀ n ≥ N, x.1 n = 0) ∧
    (∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Submodule ℝ V),
      (AllZero U ↔ ∀ x : V, ∀ ε > 0, ∃ u ∈ U, ‖x - u‖ < ε) ∧
      (IsClosed (U : Set V) → AllZero U → U = ⊤)) := by
  have h1 : AllZero finiteLists := (allZero_iff _).2 fun x ε hε => by
    obtain ⟨N, hN⟩ := ((tailSup_tendsto x.2).eventually (gt_mem_nhds hε)).exists
    refine ⟨incl ⟨cut x.1 N, cut_mem x.1 N⟩, cut_mem x.1 N, ?_⟩
    rw [← norm_sub_cut] at hN
    exact hN
  have h2 : finiteLists ≠ ⊤ := fun h =>
    harmonic_notMem (𝕜 := ℝ) (show (⟨harmonic ℝ, harmonic_mem⟩ : c0 ℝ) ∈ finiteLists from
      h ▸ Submodule.mem_top)
  refine ⟨fun h => h2 (h _ _ h1), ⟨h1, h2⟩, ⟨fun f hf => ?_, fun x => ⟨x.2, ?_⟩, fun x => Iff.rfl⟩,
    fun V _ _ U => ⟨allZero_iff U, fun hc h => ?_⟩⟩
  · obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto f hf).exists_norm_le
    exact ⟨⟨⟨f, memℓp_infty ⟨M, by rintro _ ⟨n, rfl⟩; exact hM _ (mem_range_self n)⟩⟩, hf⟩,
      fun n => rfl⟩
  · -- the least upper bound is one of the `|xₙ|`
    have lub : IsLUB (range fun n => |x.1 n|) ‖x‖ := lp.isLUB_norm x.1
    refine ⟨?_, lub.1⟩
    by_contra hne
    have lt : ∀ n, |x.1 n| < ‖x‖ := fun n =>
      lt_of_le_of_ne (lub.1 (mem_range_self n)) fun e => hne ⟨n, e⟩
    have pos : 0 < ‖x‖ := (abs_nonneg _).trans_lt (lt 0)
    have hx : Tendsto (fun n => |x.1 n|) atTop (𝓝 0) := by
      simpa using Tendsto.abs (show Tendsto (fun n => x.1 n) atTop (𝓝 0) from x.2)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.eventually (gt_mem_nhds (half_pos pos)))
    obtain ⟨m, -, hm⟩ := (Finset.range (N + 1)).exists_max_image (fun n => |x.1 n|) ⟨0, by simp⟩
    have : ‖x‖ ≤ max (‖x‖ / 2) |x.1 m| := lub.2 <| by
      rintro _ ⟨n, rfl⟩
      rcases lt_or_ge n N with h | h
      · exact le_max_of_le_right (hm n (Finset.mem_range.2 (by omega)))
      · exact le_max_of_le_left (hN n h).le
    exact absurd this (not_le.2 (max_lt (by linarith) (lt m)))
  · refine Submodule.eq_top_iff'.2 fun x => hc.closure_subset (Metric.mem_closure_iff.2 ?_)
    intro ε hε
    obtain ⟨u, hu, hlt⟩ := (allZero_iff U).1 h x ε hε
    exact ⟨u, hu, by rwa [dist_eq_norm]⟩

end Arche.Drills.Items.FreeRides
