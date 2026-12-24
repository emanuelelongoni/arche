import Arche.Lessons.HyperbolicGroups.InfiniteOrder
import Mathlib.Analysis.SpecificLimits.Normed

namespace Arche.Lessons.HyperbolicGroups.BaumslagSolitar

open Arche.Lessons.HyperbolicGroups Arche.Lessons.HyperbolicGroups.Shared Filter Topology

/-- Step 1: repeated conjugation. -/
lemma repeated {G : Type*} [Group G] {g x : G} {i j : ℤ} (h : x * g ^ i * x⁻¹ = g ^ j) (k : ℕ) :
    x ^ k * g ^ i ^ k * (x ^ k)⁻¹ = g ^ j ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have p := congrArg (· ^ i) ih
    simp only [conj_zpow, ← zpow_mul] at p
    calc x ^ (k + 1) * g ^ i ^ (k + 1) * (x ^ (k + 1))⁻¹
        = x * (x ^ k * g ^ (i ^ k * i) * (x ^ k)⁻¹) * x⁻¹ := by
          rw [pow_succ' x, pow_succ i]; group
      _ = (x * g ^ i * x⁻¹) ^ j ^ k := by rw [p, conj_zpow, ← zpow_mul, mul_comm i]
      _ = _ := by rw [h, ← zpow_mul, pow_succ' j]

/-- Step 2, the comparison of lengths: `|j| > |i|` is impossible. -/
lemma not_larger {G : Type*} [Group G] [MetricSpace G] (W : WordLike G) {δ : ℝ} (hG : Hyp G δ)
    {g x : G} (hg : ¬IsOfFinOrder g) {i j : ℤ} (hi : i ≠ 0) (h : x * g ^ i * x⁻¹ = g ^ j) :
    ¬|i| < |j| := by
  intro lt
  obtain ⟨l, c, hl, _, len⟩ := InfiniteOrder.powers W hG hg
  have l0 : 0 < l := by linarith
  have J1 : (1 : ℝ) < |(j : ℝ)| := by
    have : 1 < |j| := lt_of_le_of_lt (Int.one_le_abs hi) lt
    exact_mod_cast this
  have J0 : 0 < |(j : ℝ)| := by linarith
  have IJ : |(i : ℝ)| / |(j : ℝ)| < 1 := by
    rw [div_lt_one J0]; exact_mod_cast lt
  have ineq (k : ℕ) : 1 / l * |(j : ℝ)| ^ k - c ≤ 2 * k * dist 1 x + l * |(i : ℝ)| ^ k := by
    have a := (len (j ^ k)).1
    have b := (len (i ^ k)).2
    push_cast at a b
    rw [abs_pow] at a b
    rw [← repeated h k] at a
    have t1 := dist_one_mul W (x ^ k * g ^ i ^ k) (x ^ k)⁻¹
    have t2 := dist_one_mul W (x ^ k) (g ^ i ^ k)
    rw [dist_one_inv W] at t1
    linarith [dist_one_pow W x k]
  -- divide by `|j| ^ k`
  have divided (k : ℕ) : 1 / l ≤ c * (1 / |(j : ℝ)|) ^ k +
      2 * dist 1 x * ((k : ℝ) ^ 1 / |(j : ℝ)| ^ k) + l * (|(i : ℝ)| / |(j : ℝ)|) ^ k := by
    have p : 0 < |(j : ℝ)| ^ k := by positivity
    have e : c * (1 / |(j : ℝ)|) ^ k + 2 * dist 1 x * ((k : ℝ) ^ 1 / |(j : ℝ)| ^ k) +
        l * (|(i : ℝ)| / |(j : ℝ)|) ^ k =
        (c + 2 * k * dist 1 x + l * |(i : ℝ)| ^ k) / |(j : ℝ)| ^ k := by
      rw [div_pow, div_pow, one_pow]; ring
    rw [e, le_div_iff₀ p]
    linarith [ineq k]
  have lim : Tendsto (fun k : ℕ => c * (1 / |(j : ℝ)|) ^ k +
      2 * dist 1 x * ((k : ℝ) ^ 1 / |(j : ℝ)| ^ k) + l * (|(i : ℝ)| / |(j : ℝ)|) ^ k)
      atTop (𝓝 (c * 0 + 2 * dist 1 x * 0 + l * 0)) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one J0).mpr J1)).const_mul c).add
      ((tendsto_pow_const_div_const_pow_of_one_lt 1 J1).const_mul _)).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) IJ).const_mul l)
  have := ge_of_tendsto' lim divided
  have : 0 < 1 / l := by positivity
  linarith

/-- Step 2: the exponents have the same absolute value. -/
theorem same_exponent {G : Type*} [Group G] (hyp : HypGroup G) {g x : G} (hg : ¬IsOfFinOrder g)
    {i j : ℤ} (h : x * g ^ i * x⁻¹ = g ^ j) : |i| = |j| := by
  obtain ⟨n, S, δ, hG⟩ := hyp
  have inj := injective_zpow_iff_not_isOfFinOrder.mpr hg
  let := wordMetric S
  have W := onGroup S
  have hG : Hyp G δ := hG
  by_cases hi : i = 0
  · subst hi
    have : g ^ j = g ^ (0 : ℤ) := by rw [← h]; simp
    rw [inj this]
  by_cases hj : j = 0
  · subst hj
    rw [zpow_zero, mul_inv_eq_one, mul_eq_left] at h
    exact absurd (inj (by simpa using h)) hi
  have h' : x⁻¹ * g ^ j * x⁻¹⁻¹ = g ^ i := by rw [← h]; group
  exact le_antisymm (not_lt.mp (not_larger W hG hg hj h'))
    (not_lt.mp (not_larger W hG hg hi h))

/-- The map `t ↦ t + 1`. -/
def a : Equiv.Perm ℝ := Equiv.addRight 1

/-- The map `t ↦ 2t`. -/
noncomputable def x : Equiv.Perm ℝ := Equiv.mulLeft₀ 2 two_ne_zero

lemma a_zpow (m : ℤ) (t : ℝ) : (a ^ m) t = t + m := by
  induction m using Int.induction_on generalizing t with
  | zero => simp
  | succ m ih => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]; simp [a]; ring
  | pred m ih =>
    have : a⁻¹ t = t - 1 := by
      rw [Equiv.Perm.inv_eq_iff_eq]; simp [a]
    rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply, ih, this]
    push_cast; ring

lemma x_zpow (k : ℤ) (t : ℝ) : (x ^ k) t = 2 ^ k * t := by
  induction k using Int.induction_on generalizing t with
  | zero => simp
  | succ k ih =>
    rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, zpow_add₀ two_ne_zero]
    simp [x]; ring
  | pred k ih =>
    rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply, ih, zpow_sub₀ two_ne_zero]
    have : x⁻¹ t = 2⁻¹ * t := by
      rw [Equiv.Perm.inv_eq_iff_eq]; simp [x]
    rw [this]; ring

/-- The ring `ℤ[1/2]`. -/
noncomputable def Dyadic : Subring ℝ := Subring.closure {1 / 2}

lemma two_zpow_mem (k : ℤ) : (2 : ℝ) ^ k ∈ Dyadic := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast]
    exact pow_mem (by simp) n
  · rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
    exact pow_mem (Subring.subset_closure rfl) n

lemma dyadic_form {r : ℝ} (h : r ∈ Dyadic) : ∃ (m : ℤ) (n : ℕ), r = m / 2 ^ n := by
  induction h using Subring.closure_induction with
  | mem r h => exact ⟨1, 1, by rw [Set.mem_singleton_iff.mp h]; norm_num⟩
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨1, 0, by simp⟩
  | add r s _ _ hr hs =>
    obtain ⟨m, n, rfl⟩ := hr
    obtain ⟨m', n', rfl⟩ := hs
    exact ⟨m * 2 ^ n' + m' * 2 ^ n, n + n', by push_cast; rw [pow_add]; field_simp⟩
  | neg r _ hr =>
    obtain ⟨m, n, rfl⟩ := hr
    exact ⟨-m, n, by push_cast; ring⟩
  | mul r s _ _ hr hs =>
    obtain ⟨m, n, rfl⟩ := hr
    obtain ⟨m', n', rfl⟩ := hs
    exact ⟨m * m', n + n', by push_cast; rw [pow_add]; field_simp⟩

/-- The group of the maps `t ↦ 2 ^ k * t + r` with `r` in `ℤ[1/2]`. -/
def Maps : Subgroup (Equiv.Perm ℝ) where
  carrier := {f | ∃ (k : ℤ), ∃ r ∈ Dyadic, ∀ t, f t = 2 ^ k * t + r}
  one_mem' := ⟨0, 0, Subring.zero_mem _, fun t => by simp⟩
  mul_mem' := by
    rintro f g ⟨k, r, hr, hf⟩ ⟨l, s, hs, hg⟩
    exact ⟨k + l, 2 ^ k * s + r, add_mem (mul_mem (two_zpow_mem k) hs) hr, fun t => by
      rw [Equiv.Perm.mul_apply, hg, hf, zpow_add₀ two_ne_zero]; ring⟩
  inv_mem' := by
    rintro f ⟨k, r, hr, hf⟩
    refine ⟨-k, -(2 ^ (-k) * r), neg_mem (mul_mem (two_zpow_mem _) hr), fun t => ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq, hf, zpow_neg]
    field_simp
    ring

/-- It is generated by `t ↦ t + 1` and `t ↦ 2t`. -/
lemma maps_eq : Maps = Subgroup.closure {a, x} := by
  have ha : a ∈ Subgroup.closure {a, x} := Subgroup.subset_closure (by simp)
  have hx : x ∈ Subgroup.closure {a, x} := Subgroup.subset_closure (by simp)
  apply le_antisymm
  · rintro f ⟨k, r, hr, hf⟩
    obtain ⟨m, n, rfl⟩ := dyadic_form hr
    have : f = x ^ (-(n : ℤ)) * a ^ m * x ^ (n : ℤ) * x ^ k := by
      ext t
      simp only [Equiv.Perm.mul_apply, a_zpow, x_zpow, hf]
      rw [zpow_neg, zpow_natCast]
      field_simp
    rw [this]
    exact mul_mem (mul_mem (mul_mem (zpow_mem hx _) (zpow_mem ha _)) (zpow_mem hx _))
      (zpow_mem hx _)
  · rw [Subgroup.closure_le]
    rintro f (rfl | rfl)
    · exact ⟨0, 1, Dyadic.one_mem, fun t => by simp [a]⟩
    · exact ⟨1, 0, Dyadic.zero_mem, fun t => by simp [x]⟩

/-- Step 3: the group of maps is not hyperbolic. -/
theorem maps_not_hyperbolic : ¬HypGroup Maps := by
  intro hyp
  have mem : a ∈ Maps ∧ x ∈ Maps := by
    rw [maps_eq]
    exact ⟨Subgroup.subset_closure (by simp), Subgroup.subset_closure (by simp)⟩
  have inf : ¬IsOfFinOrder (⟨a, mem.1⟩ : Maps) := by
    rw [← injective_zpow_iff_not_isOfFinOrder]
    intro m n h
    have := congrArg (fun f : Maps => (f : Equiv.Perm ℝ) 0) h
    simpa [a_zpow] using this
  have rel : (⟨x, mem.2⟩ : Maps) * ⟨a, mem.1⟩ ^ (1 : ℤ) * (⟨x, mem.2⟩ : Maps)⁻¹ =
      ⟨a, mem.1⟩ ^ (2 : ℤ) := by
    rw [mul_inv_eq_iff_eq_mul]
    ext t
    change x ((a ^ (1 : ℤ)) t) = (a ^ (2 : ℤ)) (x t)
    rw [a_zpow, a_zpow]
    simp [x]; ring
  have := same_exponent hyp inf rel
  norm_num at this

/-- `x.grp.hyperbolic.baumslag-solitar.solution` -/
theorem certificate :
    (∀ (G : Type*) [Group G], HypGroup G → ∀ (g x : G) (i j : ℤ), x * g ^ i * x⁻¹ = g ^ j →
      ¬IsOfFinOrder g → |i| = |j|) ∧
    ∃ M : Subgroup (Equiv.Perm ℝ),
      (∀ f, f ∈ M ↔ ∃ k : ℤ, ∃ r ∈ Subring.closure ({1 / 2} : Set ℝ), ∀ t, f t = 2 ^ k * t + r) ∧
      M = Subgroup.closure {Equiv.addRight 1, Equiv.mulLeft₀ 2 two_ne_zero} ∧ ¬HypGroup M :=
  ⟨fun _ _ hyp _ _ _ _ h hg => same_exponent hyp hg h,
    Maps, fun _ => Iff.rfl, maps_eq, maps_not_hyperbolic⟩

end Arche.Lessons.HyperbolicGroups.BaumslagSolitar
