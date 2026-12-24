import Arche.Lessons.HyperbolicGroups.BoundaryTopology
import Arche.Lessons.HyperbolicGroups.Centralisers

/-! `grp.hyperbolic.north-south`: the powers of an element of infinite order on the boundary. The
points `g⁺` and `g⁻` are the points `p`, `q` with `Rep p (g ^ ·)` and `Rep q (g⁻¹ ^ ·)`. -/

namespace Arche.Lessons.HyperbolicGroups.NorthSouth

open Arche.Lessons.HyperbolicGroups Shared Boundary BoundaryTopology Filter Topology

instance {G I : Type*} [Group G] (S : Group.Generators G I) :
    IsIsometricSMul (WordSpace S) (WordSpace S) :=
  ⟨fun a => Isometry.of_dist_eq fun g h => dist_mul S a g h⟩

section
variable {G : Type*} [Group G] [MetricSpace G] {δ : ℝ}

/-- `R` bounds the products of the powers of `g`. -/
structure Axis (g : G) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  same : ∀ m n : ℤ, m ∈ Set.uIcc 0 n → dist 1 (g ^ m) - 2 * R ≤ gp (g ^ m) (g ^ n) 1
  opposite : ∀ m n : ℤ, 0 ∈ Set.uIcc m n → gp (g ^ m) (g ^ n) 1 ≤ R

/-- Step 1: the inequalities, from points of geodesics between powers. -/
lemma axis (W : WordLike G) (hG : Hyp G δ) {g : G} (hg : ¬IsOfFinOrder g) : ∃ R, Axis g R := by
  obtain ⟨R, hR, near⟩ := Centralisers.morse W hG hg
  refine ⟨R, hR, fun m n hm => ?_, fun m n h0 => ?_⟩
  · obtain ⟨T, γ, geo⟩ := geodesic W (g ^ (0 : ℤ)) (g ^ n)
    obtain ⟨t, ht, d⟩ := (near 0 n T γ geo).2 m hm
    have a := Chains.dist_start geo ht
    have b := Chains.dist_finish geo ht
    rw [zpow_zero] at a b
    unfold gp
    linarith [dist_triangle 1 (γ t) (g ^ m), dist_triangle 1 (g ^ m) (γ t),
      dist_triangle (g ^ m) (γ t) (g ^ n), dist_comm (γ t) (g ^ m), dist_comm (g ^ m) 1,
      dist_comm (g ^ n) 1]
  · obtain ⟨T, γ, geo⟩ := geodesic W (g ^ m) (g ^ n)
    obtain ⟨t, ht, d⟩ := (near m n T γ geo).2 0 h0
    rw [zpow_zero] at d
    exact (Chains.gp_le_dist geo ht 1).trans d

lemma Axis.inv {g : G} {R : ℝ} (A : Axis g R) : Axis g⁻¹ R := by
  refine ⟨A.nonneg, fun m n hm => ?_, fun m n h0 => ?_⟩
  · rw [inv_zpow', inv_zpow']
    refine A.same _ _ ?_
    rw [Set.mem_uIcc] at hm ⊢; omega
  · rw [inv_zpow', inv_zpow']
    refine A.opposite _ _ ?_
    rw [Set.mem_uIcc] at h0 ⊢; omega

lemma Axis.nat {g : G} {R : ℝ} (A : Axis g R) {m n : ℕ} (le : m ≤ n) :
    dist 1 (g ^ m) - 2 * R ≤ gp (g ^ m) (g ^ n) 1 := by
  have := A.same m n (by rw [Set.mem_uIcc]; omega)
  simpa only [zpow_natCast] using this

lemma Axis.ends {g : G} {R : ℝ} (A : Axis g R) (m n : ℕ) : gp (g⁻¹ ^ m) (g ^ n) 1 ≤ R := by
  have := A.opposite (-m) n (by rw [Set.mem_uIcc]; omega)
  simpa only [zpow_natCast, zpow_neg, ← inv_pow] using this

/-- The lengths of the powers tend to infinity. -/
lemma lengths (W : WordLike G) {g : G} (hg : ¬IsOfFinOrder g) (r : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, r ≤ dist 1 (g ^ n) := by
  obtain ⟨b, hb⟩ := (finite_powers W hg r).bddAbove
  refine ⟨b.toNat + 1, fun n hn => ?_⟩
  by_contra! lt
  have : (n : ℤ) ≤ b := hb (show dist 1 (g ^ (n : ℤ)) ≤ r by rw [zpow_natCast]; exact lt.le)
  omega

omit [MetricSpace G] in
lemma infinite_inv {g : G} (hg : ¬IsOfFinOrder g) : ¬IsOfFinOrder g⁻¹ := by
  rwa [isOfFinOrder_inv_iff]

/-- Step 1: the powers converge to infinity. -/
lemma toInfinity (W : WordLike G) (hG : Hyp G δ) {g : G} (hg : ¬IsOfFinOrder g) :
    ToInfinity 1 fun n : ℕ => g ^ n := fun r => by
  obtain ⟨R, A⟩ := axis W hG hg
  obtain ⟨N, hN⟩ := lengths W hg (r + 2 * R)
  refine ⟨N, fun i hi j hj => ?_⟩
  rcases le_total i j with le | le
  · linarith [hN i hi, A.nat le]
  · rw [gp_comm]; linarith [hN j hj, A.nat le]

variable {hG : Hyp G δ}

/-- Step 1: `g⁺ ≠ g⁻`. -/
lemma poles_ne (W : WordLike G) {g : G} (hg : ¬IsOfFinOrder g) {p q : Bdry hG (1 : G)}
    (hp : Rep p fun n : ℕ => g ^ n) (hq : Rep q fun n : ℕ => g⁻¹ ^ n) : p ≠ q := by
  rintro rfl
  obtain ⟨R, A⟩ := axis W hG hg
  obtain ⟨n, hn⟩ := rep_far hq hp 1 (R + 1)
  linarith [hn n le_rfl n le_rfl, A.ends n n]

/-- A subsequence belongs to the same point. -/
lemma rep_sub {ξ : Bdry hG (1 : G)} {x : ℕ → G} (k : Rep ξ x) {f : ℕ → ℕ} (hf : StrictMono f) :
    Rep ξ (x ∘ f) := by
  obtain ⟨t, rfl⟩ := k
  obtain ⟨u, s⟩ := same_subsequence 1 t hf
  exact ⟨u, (point_eq hG 1 u t).mpr s⟩

variable [IsIsometricSMul G G]

/-- Step 1: `g g⁺ = g⁺`. -/
lemma fixes {g : G} {p : Bdry hG (1 : G)} (hp : Rep p fun n : ℕ => g ^ n) : g • p = p := by
  have a := rep_smul g hp
  have e : (fun n : ℕ => g • g ^ n) = (fun n : ℕ => g ^ n) ∘ (· + 1) :=
    funext fun n => (pow_succ' g n).symm
  rw [e] at a
  exact rep_unique a (rep_sub hp fun _ _ k => Nat.succ_lt_succ k)

omit [IsIsometricSMul G G] in
/-- Step 2: the product of a moved point with the power. -/
lemma moved (W : WordLike G) (g x : G) (n : ℕ) :
    gp (g ^ n * x) (g ^ n) 1 = dist 1 (g ^ n) - gp x (g⁻¹ ^ n) 1 := by
  have back : dist 1 (g⁻¹ ^ n) = dist 1 (g ^ n) := by rw [inv_pow, dist_one_inv W]
  have e1 : dist (g ^ n * x) 1 = dist x (g⁻¹ ^ n) := by
    rw [← W.inv (g ^ n) x, inv_pow, mul_inv_cancel]
  have e2 : dist (g ^ n * x) (g ^ n) = dist x 1 := by simpa using W.inv (g ^ n) x 1
  unfold gp
  rw [e1, e2, dist_comm (g⁻¹ ^ n) 1, back, dist_comm (g ^ n) 1]
  ring

/-- Step 2: the condition on `n` is explicit. -/
lemma moves (W : WordLike G) {g : G} {R : ℝ} (A : Axis g R) {p q ξ : Bdry hG (1 : G)}
    (hp : Rep p fun n : ℕ => g ^ n) (hq : Rep q fun n : ℕ => g⁻¹ ^ n) {r : ℝ} (hr : 0 ≤ r)
    {n : ℕ} (big : 2 * r + 6 * δ + 2 * R + 2 ≤ dist 1 (g ^ n)) (le : gpInf 1 ξ q ≤ r) :
    (r : EReal) ≤ gpInf 1 (g ^ n • ξ) p := by
  have δ0 := hG.1
  have R0 := A.nonneg
  obtain ⟨x, hx⟩ := rep_exists ξ
  obtain ⟨N, hN⟩ : ∃ N, ∀ i ≥ N, ∀ k ≥ N, gp (x i) (g⁻¹ ^ k) 1 < r + 2 * δ + 1 := by
    by_contra! all
    have := (le_gpInf hx hq all).trans le
    linarith [EReal.coe_le_coe_iff.mp this]
  have back : dist 1 (g⁻¹ ^ n) = dist 1 (g ^ n) := by rw [inv_pow, dist_one_inv W]
  have bound (i : ℕ) (hi : i ≥ N) : gp (x i) (g⁻¹ ^ n) 1 ≤ r + 3 * δ + 1 := by
    have a := hN i hi (max N n) (le_max_left _ _)
    have b := A.inv.nat (le_max_right N n)
    have c := hG.2 (x i) (g⁻¹ ^ max N n) (g⁻¹ ^ n) 1
    rcases min_le_iff.mp (show min (gp (x i) (g⁻¹ ^ n) 1)
      (gp (g⁻¹ ^ n) (g⁻¹ ^ max N n) 1) ≤ r + 3 * δ + 1 by linarith) with k | k
    · exact k
    · linarith
  have shifted (i : ℕ) (hi : i ≥ N) :
      dist 1 (g ^ n) - r - 3 * δ - 1 ≤ gp (g ^ n * x i) (g ^ n) 1 := by
    rw [moved W]; linarith [bound i hi]
  have key := le_gpInf (rep_smul (g ^ n) hx) hp (v := 1)
    (r := dist 1 (g ^ n) - r - 4 * δ - 1 - 2 * R) fun m => by
      refine ⟨max m N, le_max_left _ _, max m n, le_max_left _ _, ?_⟩
      have a := shifted _ (le_max_right m N)
      have b := A.nat (le_max_right m n)
      have c := hG.2 (g ^ n * x (max m N)) (g ^ max m n) (g ^ n) 1
      have d : dist 1 (g ^ n) - r - 3 * δ - 1 - 2 * R ≤
          min (gp (g ^ n * x (max m N)) (g ^ n) 1) (gp (g ^ n) (g ^ max m n) 1) :=
        le_min (by linarith) (b.trans' (by linarith))
      rw [smul_eq_mul]
      linarith
  exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans key

/-- Part (b). -/
lemma uniform (W : WordLike G) {g : G} (hg : ¬IsOfFinOrder g) {p q : Bdry hG (1 : G)}
    (hp : Rep p fun n : ℕ => g ^ n) (hq : Rep q fun n : ℕ => g⁻¹ ^ n) {r : ℝ} (hr : 0 ≤ r) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ ξ : Bdry hG (1 : G), gpInf 1 ξ q ≤ r →
      (r : EReal) ≤ gpInf 1 (g ^ n • ξ) p := by
  obtain ⟨R, A⟩ := axis W hG hg
  obtain ⟨N, hN⟩ := lengths W hg (2 * r + 6 * δ + 2 * R + 2)
  exact ⟨N, fun n hn ξ => moves W A hp hq hr (hN n hn)⟩

/-- Step 3, part (c). -/
lemma sets (W : WordLike G) {g : G} (hg : ¬IsOfFinOrder g) {p q : Bdry hG (1 : G)}
    (hp : Rep p fun n : ℕ => g ^ n) (hq : Rep q fun n : ℕ => g⁻¹ ^ n)
    {U V : Set (Bdry hG (1 : G))} (hU : U ∈ 𝓝 p) (hV : V ∈ 𝓝 q) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ ξ ∉ V, g ^ n • ξ ∈ U := by
  obtain ⟨a, a0, ha⟩ := nhds_basis 1 p hU
  obtain ⟨b, b0, hb⟩ := nhds_basis 1 q hV
  obtain ⟨N, hN⟩ := uniform W hg hp hq (r := max (a + 1) b) (by positivity)
  refine ⟨N, fun n hn ξ hξ => ha ?_⟩
  have le : gpInf 1 ξ q ≤ (max (a + 1) b : ℝ) := by
    refine le_trans (not_lt.mp fun k => hξ (hb ?_)) (EReal.coe_le_coe_iff.mpr (le_max_right _ _))
    change _ < gpInf 1 q ξ
    rwa [gpInf_comm]
  change (a : EReal) < gpInf 1 p (g ^ n • ξ)
  rw [gpInf_comm]
  exact (EReal.coe_lt_coe_iff.mpr ((lt_add_one a).trans_le (le_max_left _ _))).trans_le
    (hN n hn ξ le)

/-- Step 3: `g ^ n ξ → g⁺` for `ξ ≠ g⁻`. -/
lemma tendsto (W : WordLike G) {g : G} (hg : ¬IsOfFinOrder g) {p q : Bdry hG (1 : G)}
    (hp : Rep p fun n : ℕ => g ^ n) (hq : Rep q fun n : ℕ => g⁻¹ ^ n) {ξ : Bdry hG (1 : G)}
    (ne : ξ ≠ q) : Tendsto (fun n : ℕ => g ^ n • ξ) atTop (𝓝 p) := by
  intro U hU
  obtain ⟨N, hN⟩ := sets W hg hp hq hU (compl_singleton_mem_nhds ne.symm)
  exact mem_map.mpr (mem_atTop_sets.mpr ⟨N, fun n hn => hN n hn ξ (by simp)⟩)
end

/-- `grp.hyperbolic.north-south.proof` -/
theorem certificate {G I : Type*} [Group G] [Finite I] (S : Group.Generators G I) {δ : ℝ}
    (hG : Hyp (WordSpace S) δ) (g : WordSpace S) (hg : ¬IsOfFinOrder g) :
    ToInfinity 1 (fun n : ℕ => g ^ n) ∧ ToInfinity 1 (fun n : ℕ => g⁻¹ ^ n) ∧
    ∀ p q : Bdry hG (1 : WordSpace S), Rep p (fun n : ℕ => g ^ n) → Rep q (fun n : ℕ => g⁻¹ ^ n) →
      -- (a)
      (p ≠ q ∧ g • p = p ∧ g • q = q) ∧
      -- (b)
      (∀ r : ℝ, 0 ≤ r → ∃ N : ℕ, ∀ n ≥ N, ∀ ξ : Bdry hG (1 : WordSpace S),
        gpInf 1 ξ q ≤ r → (r : EReal) ≤ gpInf 1 (g ^ n • ξ) p) ∧
      -- (c)
      (∀ U ∈ 𝓝 p, ∀ V ∈ 𝓝 q, ∃ N : ℕ, ∀ n ≥ N, (g ^ n • ·) '' Vᶜ ⊆ U) ∧
      (∀ ξ ≠ q, Tendsto (fun n : ℕ => g ^ n • ξ) atTop (𝓝 p)) ∧
      -- for `g⁻¹` the two points exchange their roles
      Rep q (fun n : ℕ => g⁻¹ ^ n) ∧ Rep p (fun n : ℕ => g⁻¹⁻¹ ^ n) := by
  have W := wordLike S
  refine ⟨toInfinity W hG hg, toInfinity W hG (infinite_inv hg), fun p q hp hq =>
    ⟨⟨poles_ne W hg hp hq, fixes hp, ?_⟩, fun r hr => uniform W hg hp hq hr, fun U hU V hV => ?_,
      fun ξ ne => tendsto W hg hp hq ne, hq, by simpa only [inv_inv] using hp⟩⟩
  · rw [← eq_inv_smul_iff]; exact (fixes hq).symm
  · obtain ⟨N, hN⟩ := sets W hg hp hq hU hV
    refine ⟨N, fun n hn => ?_⟩
    rintro _ ⟨ξ, hξ, rfl⟩
    exact hN n hn ξ hξ

end Arche.Lessons.HyperbolicGroups.NorthSouth
