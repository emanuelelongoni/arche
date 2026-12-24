import Arche.Lessons.HyperbolicGroups.Chains
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Arche.Lessons.HyperbolicGroups.QuasiGeodesics

open Arche.Lessons.HyperbolicGroups Arche.Lessons.HyperbolicGroups.Chains

variable {X : Type*} [MetricSpace X]

/-- `q 0, …, q n` is a `(l,c)`-quasi-geodesic. -/
def QuasiGeodesic (l c : ℝ) (n : ℕ) (q : ℕ → X) : Prop :=
  ∀ i ≤ n, ∀ j ≤ n, 1 / l * |(i : ℝ) - j| - c ≤ dist (q i) (q j) ∧
    dist (q i) (q j) ≤ l * |(i : ℝ) - j| + c

/-- The logarithm grows more slowly than the identity. -/
lemma slow (A δ B E : ℝ) (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hE : 1 ≤ E) :
    ∃ R, 0 ≤ R ∧ ∀ D, 0 ≤ D → D ≤ A + δ * (1 + Real.logb 2 (B * D + E)) → D ≤ R := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K := δ / Real.log 2 with hK
  have K0 : 0 ≤ K := by positivity
  set a := 2 * K * B + 1 with ha
  have a1 : 1 ≤ a := by linarith [mul_nonneg (mul_nonneg zero_le_two K0) hB]
  have a0 : 0 < a := by linarith
  refine ⟨max 0 (2 * (A + δ + K * E + K * Real.log a)), le_max_left _ _, fun D hD h => ?_⟩
  refine le_max_of_le_right ?_
  have pos : 0 < B * D + E := by nlinarith [mul_nonneg hB hD]
  have log : Real.log (B * D + E) ≤ (B * D + E) / a + Real.log a := by
    have := Real.log_le_sub_one_of_pos (div_pos pos a0)
    rw [Real.log_div pos.ne' a0.ne'] at this
    linarith
  have e : δ * Real.logb 2 (B * D + E) = K * Real.log (B * D + E) := by
    rw [hK, Real.logb]; ring
  have m := mul_le_mul_of_nonneg_left log K0
  have half : K * ((B * D + E) / a) ≤ D / 2 + K * E := by
    rw [mul_div_assoc', div_le_iff₀ a0]
    nlinarith [mul_nonneg K0 (by linarith : 0 ≤ E), mul_nonneg (mul_nonneg K0 (by linarith : 0 ≤ E))
      (by linarith : 0 ≤ a - 1)]
  rw [mul_add, e, mul_one] at h
  linarith

/-- The products at a far point `p` along the sequence, closed up by `y` and `z`. -/
lemma around {δ : ℝ} (hX : Hyp X δ) {n : ℕ} {q : ℕ → X} {p y z : X} {m : ℝ}
    (link : ∀ i < n, m ≤ gp (q i) (q (i + 1)) p) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (hy : m ≤ gp y (q i) p) (hz : m ≤ gp z (q j) p) {k : ℕ}
    (hk : |(i : ℝ) - j| + 2 ≤ 2 ^ k) : m - k * δ ≤ gp y z p := by
  wlog le : i ≤ j generalizing i j y z
  · rw [gp_comm]
    exact this hj hi hz hy (by rwa [abs_sub_comm]) (le_of_not_ge le)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le le
  have hr : r + 2 ≤ 2 ^ k := by
    have : |(i : ℝ) - (i + r : ℕ)| = r := by push_cast; simp
    rw [this] at hk
    exact_mod_cast hk
  have := chain hX p m k (r + 2)
    (fun s => if s = 0 then y else if s ≤ r + 1 then q (i + (s - 1)) else z) (by omega) hr (by
      intro s hs
      rcases s with _ | s
      · simpa using hy
      · rcases Nat.lt_or_ge s r with lt | ge
        · have := link (i + s) (by omega)
          simpa [show s + 1 ≤ r by omega, show s ≤ r by omega, Nat.add_assoc] using this
        · obtain rfl : s = r := by omega
          rw [gp_comm] at hz
          simpa using hz)
  simpa using this

/-- Step 1: every point of the geodesic is near the sequence. -/
lemma step1 (δ l c : ℝ) (hδ : 0 ≤ δ) (hl : 1 ≤ l) (hc : 0 ≤ c) : ∃ R, 0 ≤ R ∧
    ∀ {X : Type*} [MetricSpace X], Hyp X δ → ∀ (n : ℕ) (q : ℕ → X), QuasiGeodesic l c n q →
      ∀ T γ, Geodesic T γ (q 0) (q n) → ∀ t ∈ T, ∃ i ≤ n, dist (γ t) (q i) ≤ R := by
  obtain ⟨R, hR, slow⟩ := slow (1 + l + c) δ (6 * l) (l * (2 + c) + 2) hδ (by linarith)
    (by nlinarith)
  refine ⟨R, hR, ?_⟩
  intro X _ hX n q hq T γ g
  have ne : (Finset.range (n + 1)).Nonempty := ⟨0, by simp⟩
  -- the least distance of a point of the geodesic from the sequence
  let D (t : ℝ) : ℝ := (Finset.range (n + 1)).inf' ne fun i => dist (γ t) (q i)
  have Dle (t : ℝ) (i : ℕ) (hi : i ≤ n) : D t ≤ dist (γ t) (q i) :=
    Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
  have Dat (t : ℝ) : ∃ i ≤ n, dist (γ t) (q i) = D t := by
    obtain ⟨i, hi, e⟩ := Finset.exists_mem_eq_inf' ne fun i => dist (γ t) (q i)
    exact ⟨i, by have := Finset.mem_range.mp hi; omega, e.symm⟩
  have bdd : BddAbove (D '' T) := by
    refine ⟨dist (q 0) (q n), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    refine (Dle t 0 (Nat.zero_le _)).trans ?_
    rw [dist_comm, dist_start g ht]
    exact (g.par.sub ht).2
  set D₀ := sSup (D '' T) with hD
  have top (t : ℝ) (ht : t ∈ T) : D t ≤ D₀ := le_csSup bdd ⟨t, ht, rfl⟩
  have D0 : 0 ≤ D₀ := by
    obtain ⟨i, _, e⟩ := Dat 0
    exact (e ▸ dist_nonneg).trans (top 0 g.par.zero)
  obtain ⟨_, ⟨t₀, m₀, rfl⟩, big⟩ :=
    exists_lt_of_lt_csSup (Set.Nonempty.image D ⟨0, g.par.zero⟩) (sub_lt_self D₀ one_pos)
  have in0 := g.par.sub m₀
  -- a point `y` of the geodesic far from `p`, with a near point `y'` of the sequence
  have product {y y' : X} (far : 2 * D₀ ≤ dist (γ t₀) y) (near : dist y y' ≤ D₀)
      (out : D t₀ ≤ dist (γ t₀) y') : D t₀ ≤ gp y y' (γ t₀) := by
    unfold gp
    linarith [top t₀ m₀, dist_comm y (γ t₀), dist_comm y' (γ t₀)]
  have left : ∃ t ∈ T, ∃ i ≤ n, t ≤ t₀ ∧ t₀ - t ≤ 2 * D₀ + 1 ∧ dist (γ t) (q i) ≤ D₀ ∧
      D t₀ ≤ gp (γ t) (q i) (γ t₀) := by
    by_cases h : 2 * D₀ + 1 ≤ t₀
    · obtain ⟨t, ht, a, b⟩ := g.par.meets (t₀ - (2 * D₀ + 1)) (by linarith) (by linarith [in0.2])
      obtain ⟨i, hi, e⟩ := Dat t
      have near : dist (γ t) (q i) ≤ D₀ := e.trans_le (top t ht)
      refine ⟨t, ht, i, hi, by linarith, by linarith, near, product ?_ near (Dle _ i hi)⟩
      rw [g.iso _ m₀ _ ht]
      exact le_trans (by linarith) (le_abs_self _)
    · refine ⟨0, g.par.zero, 0, Nat.zero_le _, in0.1, by linarith, by simpa [g.start], ?_⟩
      have := Dle t₀ 0 (Nat.zero_le _)
      simpa [gp, g.start, dist_comm (q 0)] using this
  have right : ∃ t ∈ T, ∃ i ≤ n, t₀ ≤ t ∧ t - t₀ ≤ 2 * D₀ + 1 ∧ dist (γ t) (q i) ≤ D₀ ∧
      D t₀ ≤ gp (γ t) (q i) (γ t₀) := by
    by_cases h : t₀ + (2 * D₀ + 1) ≤ dist (q 0) (q n)
    · obtain ⟨t, ht, a, b⟩ := g.par.meets (t₀ + 2 * D₀) (by linarith [in0.1]) (by linarith)
      obtain ⟨i, hi, e⟩ := Dat t
      have near : dist (γ t) (q i) ≤ D₀ := e.trans_le (top t ht)
      refine ⟨t, ht, i, hi, by linarith, by linarith, near, product ?_ near (Dle _ i hi)⟩
      rw [g.iso _ m₀ _ ht, abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · refine ⟨_, g.par.last, n, le_rfl, in0.2, by linarith, by simpa [g.finish], ?_⟩
      have := Dle t₀ n le_rfl
      simpa [gp, g.finish, dist_comm (q n)] using this
  obtain ⟨s, hs, i, hi, s0, s1, ni, pi⟩ := left
  obtain ⟨u, hu, j, hj, u0, u1, nj, pj⟩ := right
  -- the number of links between `y'` and `z'`
  have short : dist (q i) (q j) ≤ 6 * D₀ + 2 := by
    have := dist_triangle4 (q i) (γ s) (γ u) (q j)
    rw [g.iso _ hs _ hu, abs_sub_comm, abs_of_nonneg (by linarith)] at this
    linarith [dist_comm (q i) (γ s)]
  have links : |(i : ℝ) - j| ≤ l * (6 * D₀ + 2 + c) := by
    have := (hq i hi j hj).1
    rw [one_div, inv_mul_eq_div, sub_le_iff_le_add, div_le_iff₀ (by linarith)] at this
    nlinarith
  have link (i : ℕ) (hi : i < n) : D t₀ - l - c ≤ gp (q i) (q (i + 1)) (γ t₀) := by
    have a := (hq i hi.le (i + 1) hi).2
    rw [show |(i : ℝ) - (i + 1 : ℕ)| = 1 by push_cast; simp] at a
    have b := Dle t₀ i hi.le
    have t := dist_triangle_left (γ t₀) (q (i + 1)) (q i)
    have t' := dist_triangle (γ t₀) (q (i + 1)) (q i)
    unfold gp
    linarith [dist_comm (γ t₀) (q i), dist_comm (γ t₀) (q (i + 1)),
      dist_comm (q i) (q (i + 1))]
  -- `p` lies between `y` and `z`
  have zero : gp (γ s) (γ u) (γ t₀) = 0 := by
    unfold gp
    rw [g.iso _ hs _ m₀, g.iso _ hu _ m₀, g.iso _ hs _ hu, abs_sub_comm s, abs_sub_comm s,
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring
  have M1 : 1 ≤ |(i : ℝ) - j| + 2 := by linarith [abs_nonneg ((i : ℝ) - j)]
  let k := ⌈Real.logb 2 (|(i : ℝ) - j| + 2)⌉₊
  have hk : |(i : ℝ) - j| + 2 ≤ 2 ^ k := by
    have := Nat.le_ceil (Real.logb 2 (|(i : ℝ) - j| + 2))
    rwa [Real.logb_le_iff_le_rpow (by norm_num) (by linarith), Real.rpow_natCast] at this
  have k1 : (k : ℝ) ≤ 1 + Real.logb 2 (6 * l * D₀ + (l * (2 + c) + 2)) := by
    have := Nat.ceil_lt_add_one (Real.logb_nonneg (b := 2) (by norm_num) M1)
    have mono := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith)
      (show |(i : ℝ) - j| + 2 ≤ 6 * l * D₀ + (l * (2 + c) + 2) by linarith)
    linarith
  have go := around hX link hi hj (by linarith) (by linarith) hk
  rw [zero] at go
  have bound : D₀ ≤ R := slow D₀ D0 (by
    linarith [mul_le_mul_of_nonneg_left k1 hδ, mul_comm (k : ℝ) δ])
  intro t ht
  obtain ⟨i, hi, e⟩ := Dat t
  exact ⟨i, hi, e.trans_le ((top t ht).trans bound)⟩

/-- `grp.hyperbolic.quasi-geodesics.proof` -/
theorem certificate (δ l c : ℝ) (hl : 1 ≤ l) (hc : 0 ≤ c) : ∃ R : ℝ, 0 ≤ R ∧
    ∀ {X : Type*} [MetricSpace X], Hyp X δ → ∀ (n : ℕ) (q : ℕ → X), QuasiGeodesic l c n q →
      ∀ T γ, Geodesic T γ (q 0) (q n) →
        (∀ t ∈ T, ∃ i ≤ n, dist (γ t) (q i) ≤ R) ∧
        ∀ i ≤ n, ∃ t ∈ T, dist (q i) (γ t) ≤ R := by
  by_cases hδ : 0 ≤ δ
  swap
  · exact ⟨0, le_rfl, fun h => absurd h.1 hδ⟩
  obtain ⟨R₁, h0, near⟩ := step1 δ l c hδ hl hc
  have extra : 0 ≤ l * (l * (2 * R₁ + 2 + c)) := by positivity
  refine ⟨2 * R₁ + l * (l * (2 * R₁ + 2 + c)) + c, by linarith, ?_⟩
  intro X _ hX n q hq T γ g
  refine ⟨fun t ht => ?_, fun i hi => ?_⟩
  · obtain ⟨i, hi, h⟩ := near hX n q hq T γ g t ht
    exact ⟨i, hi, by linarith⟩
  -- Step 2
  let T₁ := {t ∈ T | ∃ a ≤ i, dist (γ t) (q a) ≤ R₁}
  let T₂ := {t ∈ T | ∃ b ≤ n, i ≤ b ∧ dist (γ t) (q b) ≤ R₁}
  have hT : T = T₁ ∪ T₂ := by
    ext t
    constructor
    · intro ht
      obtain ⟨a, ha, h⟩ := near hX n q hq T γ g t ht
      rcases le_total a i with le | le
      · exact Or.inl ⟨ht, a, le, h⟩
      · exact Or.inr ⟨ht, a, ha, le, h⟩
    · rintro (h | h) <;> exact h.1
  obtain ⟨t₁, ⟨m₁, a, ha, da⟩, t₂, ⟨m₂, b, hb, ib, db⟩, close⟩ := cover g.par hT
    ⟨g.par.zero, 0, Nat.zero_le _, by rwa [g.start, dist_self]⟩
    ⟨g.par.last, n, le_rfl, hi, by rwa [g.finish, dist_self]⟩
  refine ⟨t₁, m₁, ?_⟩
  rw [← g.iso _ m₁ _ m₂] at close
  have ab : dist (q a) (q b) ≤ 2 * R₁ + 2 := by
    linarith [dist_triangle4 (q a) (γ t₁) (γ t₂) (q b), dist_comm (q a) (γ t₁)]
  have few : (b : ℝ) - a ≤ l * (2 * R₁ + 2 + c) := by
    have := (hq a (ha.trans hi) b hb).1
    rw [one_div, inv_mul_eq_div, sub_le_iff_le_add, div_le_iff₀ (by linarith),
      abs_sub_comm] at this
    nlinarith [le_abs_self ((b : ℝ) - a)]
  have ia := (hq i hi a (ha.trans hi)).2
  have ha' : (a : ℝ) ≤ i := by exact_mod_cast ha
  have ib' : (i : ℝ) ≤ b := by exact_mod_cast ib
  rw [abs_of_nonneg (by linarith)] at ia
  have := mul_le_mul_of_nonneg_left (show (i : ℝ) - a ≤ l * (2 * R₁ + 2 + c) by linarith)
    (by linarith : 0 ≤ l)
  linarith [dist_triangle (q i) (q a) (γ t₁), dist_comm (q a) (γ t₁)]

end Arche.Lessons.HyperbolicGroups.QuasiGeodesics
