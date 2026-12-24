import Arche.Lessons.HyperbolicGroups.NorthSouth

/-! `grp.hyperbolic.fixed-points`: the fixed points of an element of infinite order, elements with
common limits, and the group `E g` as a stabiliser. As in `NorthSouth.lean`, `g⁺` and `g⁻` are
the points `p`, `q` with `Rep p (g ^ ·)` and `Rep q (g⁻¹ ^ ·)`. -/

namespace Arche.Lessons.HyperbolicGroups.FixedPoints

open Arche.Lessons.HyperbolicGroups Shared Boundary BoundaryTopology NorthSouth Filter Topology

section
variable {G : Type*} [Group G] [MetricSpace G] {δ : ℝ} {hG : Hyp G δ}

lemma rep_pow {g : G} {p : Bdry hG (1 : G)} (hp : Rep p fun n : ℕ => g ^ n) {k : ℕ} (hk : 0 < k) :
    Rep p fun n : ℕ => (g ^ k) ^ n := by
  simpa only [Function.comp_def, pow_mul] using
    rep_sub hp (f := (k * ·)) fun _ _ l => Nat.mul_lt_mul_of_pos_left l hk

/-- The remark at the beginning: `g ^ k` has the same two limits as `g`. -/
lemma limits_zpow {g : G} {p q : Bdry hG (1 : G)} (hp : Rep p fun n : ℕ => g ^ n)
    (hq : Rep q fun n : ℕ => g⁻¹ ^ n) {k : ℤ} (hk : k ≠ 0) :
    ∃ a b : Bdry hG (1 : G), Rep a (fun n : ℕ => (g ^ k) ^ n) ∧
      Rep b (fun n : ℕ => (g ^ k)⁻¹ ^ n) ∧ ({p, q} : Set (Bdry hG (1 : G))) = {a, b} := by
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · have m0 : 0 < m := by omega
    refine ⟨p, q, ?_, ?_, rfl⟩
    · simpa only [zpow_natCast] using rep_pow hp m0
    · simpa only [zpow_natCast, inv_pow] using rep_pow hq m0
  · have m0 : 0 < m := by omega
    refine ⟨q, p, ?_, ?_, Set.pair_comm _ _⟩
    · simpa only [zpow_neg, zpow_natCast, inv_pow] using rep_pow hq m0
    · simpa only [zpow_neg, zpow_natCast, inv_inv] using rep_pow hp m0

omit [MetricSpace G] in
lemma infinite_zpow {g : G} (hg : ¬IsOfFinOrder g) {k : ℤ} (hk : k ≠ 0) :
    ¬IsOfFinOrder (g ^ k) := by
  rw [← injective_zpow_iff_not_isOfFinOrder] at hg ⊢
  intro a b e
  simp only [← zpow_mul] at e
  exact mul_left_cancel₀ hk (hg e)

/-- Step 2: two elements with the same limit have a common power. -/
lemma common_power (W : WordLike G) {g h : G} (hg : ¬IsOfFinOrder g) (hh : ¬IsOfFinOrder h)
    {p : Bdry hG (1 : G)} (rg : Rep p fun n : ℕ => g ^ n) (rh : Rep p fun n : ℕ => h ^ n) :
    ∃ i j : ℤ, i ≠ 0 ∧ j ≠ 0 ∧ g ^ i = h ^ j := by
  obtain ⟨R₁, -, mg⟩ := Centralisers.morse W hG hg
  obtain ⟨R₂, -, mh⟩ := Centralisers.morse W hG hh
  set R := max R₁ R₂
  have hR₁ : R₁ ≤ R := le_max_left _ _
  have hR₂ : R₂ ≤ R := le_max_right _ _
  have close (i : ℕ) : ∃ j : ℤ, dist 1 ((g ^ i)⁻¹ * h ^ j) ≤ 2 * R + 4 * δ := by
    obtain ⟨N, hN⟩ := rep_far rg rh 1 (dist 1 (g ^ i) + R)
    obtain ⟨n, hn, le⟩ : ∃ n, i ≤ n ∧ dist 1 (g ^ i) + R ≤ gp (g ^ n) (h ^ n) 1 :=
      ⟨max N i, le_max_right _ _, hN _ (le_max_left _ _) _ (le_max_left _ _)⟩
    obtain ⟨K, a, hK, a0, aK, isoa⟩ := W.geo 1 (g ^ n)
    obtain ⟨L, b, hL, b0, bL, isob⟩ := W.geo 1 (h ^ n)
    have geoa := geodesic_of_nat hK a0 aK isoa
    have geob := geodesic_of_nat hL b0 bL isob
    -- the point `a s` of the first geodesic near `g ^ i`
    obtain ⟨_, ⟨s, hs, rfl⟩, near⟩ := (mg 0 n _ _ (by simpa using geoa)).2 i (by
      rw [Set.mem_uIcc]; omega)
    simp only [Nat.floor_natCast, zpow_natCast] at near
    have as : dist 1 (a s) = s := by
      simpa using Chains.dist_start geoa ⟨s, hs, rfl⟩
    have ae : dist (a s) (g ^ n) = dist 1 (g ^ n) - s := by
      simpa using Chains.dist_finish geoa ⟨s, hs, rfl⟩
    have small : (s : ℝ) ≤ gp (g ^ n) (h ^ n) 1 := by
      linarith [dist_triangle 1 (g ^ i) (a s)]
    -- the point `b s` of the second geodesic at the same distance from `1`
    have sL : s ≤ L := by
      have := small.trans (gp_le_right _ _ _)
      rw [dist_comm, hL] at this
      exact_mod_cast this
    have bs : dist 1 (b s) = s := by
      simpa using Chains.dist_start geob ⟨s, sL, rfl⟩
    have be : dist (b s) (h ^ n) = dist 1 (h ^ n) - s := by
      simpa using Chains.dist_finish geob ⟨s, sL, rfl⟩
    have links := Chains.three hG (m := s) (a := a s) (b := g ^ n) (c := h ^ n) (d := b s) (w := 1)
      (by unfold gp; linarith [dist_comm (a s) 1, dist_comm (g ^ n) 1]) small
      (by unfold gp; linarith [dist_comm (b s) 1, dist_comm (h ^ n) 1, dist_comm (h ^ n) (b s)])
    have ab : dist (a s) (b s) ≤ 4 * δ := by
      unfold gp at links; linarith [dist_comm (b s) 1, dist_comm (a s) 1]
    obtain ⟨j, hj⟩ := (mh 0 n _ _ (by simpa using geob)).1 s
      (show (s : ℝ) ∈ steps L from ⟨s, sL, rfl⟩)
    simp only [Nat.floor_natCast] at hj
    refine ⟨j, ?_⟩
    rw [← dist_eq_one W]
    linarith [dist_triangle4 (g ^ i) (a s) (b s) (h ^ j)]
  -- infinitely many exponents, finitely many elements
  choose j hj using close
  obtain ⟨i, -, i', -, ne, same⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
    (f := fun i : ℕ => (g ^ i)⁻¹ * h ^ j i) (fun i _ => hj i) (W.ball 1 (2 * R + 4 * δ))
  have e : g ^ ((i' : ℤ) - i) = h ^ (j i' - j i) := by
    have same : (g ^ i)⁻¹ * h ^ j i = (g ^ i')⁻¹ * h ^ j i' := same
    rw [zpow_sub, zpow_sub, zpow_natCast, zpow_natCast, eq_mul_inv_iff_mul_eq, mul_assoc, same,
      mul_inv_cancel_left]
  have ne' : (i' : ℤ) - i ≠ 0 := by omega
  refine ⟨_, _, ne', fun z => ne' ?_, e⟩
  rw [z, zpow_zero, ← zpow_zero g] at e
  exact injective_zpow_iff_not_isOfFinOrder.mpr hg e

/-- Step 3: (1) implies (3). -/
lemma of_common (W : WordLike G) {g h : G} (hg : ¬IsOfFinOrder g) (hh : ¬IsOfFinOrder h)
    {p q p' q' : Bdry hG (1 : G)} (hp : Rep p fun n : ℕ => g ^ n)
    (hq : Rep q fun n : ℕ => g⁻¹ ^ n) (hp' : Rep p' fun n : ℕ => h ^ n)
    (hq' : Rep q' fun n : ℕ => h⁻¹ ^ n)
    (k : (({p, q} : Set (Bdry hG (1 : G))) ∩ {p', q'}).Nonempty) :
    ∃ i j : ℤ, i ≠ 0 ∧ j ≠ 0 ∧ g ^ i = h ^ j := by
  obtain ⟨ξ, a, b⟩ := k
  -- replace `g` and `h` by their inverses, if necessary
  have hg' := infinite_inv hg
  have hh' := infinite_inv hh
  rcases a with rfl | rfl <;> rcases b with e | e
  · exact common_power W hg hh hp (e ▸ hp')
  · obtain ⟨i, j, hi, hj, k⟩ := common_power W hg hh' hp (e ▸ hq')
    exact ⟨i, -j, hi, neg_ne_zero.mpr hj, by rw [k, inv_zpow']⟩
  · obtain ⟨i, j, hi, hj, k⟩ := common_power W hg' hh hq (e ▸ hp')
    exact ⟨-i, j, neg_ne_zero.mpr hi, hj, by rw [← k, inv_zpow']⟩
  · obtain ⟨i, j, hi, hj, k⟩ := common_power W hg' hh' hq (e ▸ hq')
    exact ⟨-i, -j, neg_ne_zero.mpr hi, neg_ne_zero.mpr hj, by rw [← inv_zpow', k, inv_zpow']⟩

/-- Step 3: (3) implies (2). -/
lemma sets_eq {g h : G} {p q p' q' : Bdry hG (1 : G)} (hp : Rep p fun n : ℕ => g ^ n)
    (hq : Rep q fun n : ℕ => g⁻¹ ^ n) (hp' : Rep p' fun n : ℕ => h ^ n)
    (hq' : Rep q' fun n : ℕ => h⁻¹ ^ n) {i j : ℤ} (hi : i ≠ 0) (hj : j ≠ 0) (e : g ^ i = h ^ j) :
    ({p, q} : Set (Bdry hG (1 : G))) = {p', q'} := by
  obtain ⟨a, b, ha, hb, k⟩ := limits_zpow hp hq hi
  obtain ⟨a', b', ha', hb', k'⟩ := limits_zpow hp' hq' hj
  rw [← e] at ha' hb'
  rw [k, k', rep_unique ha ha', rep_unique hb hb']

/-- A sequence at a bounded distance belongs to the same point. -/
lemma rep_near {ξ : Bdry hG (1 : G)} {x y : ℕ → G} (hx : Rep ξ x) {C : ℝ}
    (near : ∀ n, dist (x n) (y n) ≤ C) : Rep ξ y := by
  have move (a b c : G) : gp a c 1 - dist a b ≤ gp b c 1 := by
    unfold gp; linarith [dist_triangle a b 1, dist_triangle_left b c a]
  have hx' := hx
  obtain ⟨t, -⟩ := hx'
  refine rep_of_same hx (fun r => ?_) fun r => ?_
  · obtain ⟨n, hn⟩ := t (r + 2 * C)
    refine ⟨n, fun i hi j hj => ?_⟩
    have a := move (x i) (y i) (x j)
    have b := move (x j) (y j) (y i)
    rw [gp_comm (x j), gp_comm (y j)] at b
    linarith [hn i hi j hj, near i, near j]
  · obtain ⟨n, hn⟩ := t (r + C)
    refine ⟨n, fun i hi => ?_⟩
    have a := move (x i) (y i) (x i)
    rw [gp_comm (y i)] at a
    linarith [hn i hi i hi, near i]

variable [IsIsometricSMul G G]

/-- Step 1 for `k = 1`. -/
lemma fixed (W : WordLike G) {g : G} (hg : ¬IsOfFinOrder g) {p q ξ : Bdry hG (1 : G)}
    (hp : Rep p fun n : ℕ => g ^ n) (hq : Rep q fun n : ℕ => g⁻¹ ^ n) :
    g • ξ = ξ ↔ ξ = p ∨ ξ = q := by
  constructor
  · intro e
    refine or_iff_not_imp_right.mpr fun ne => ?_
    have stay (n : ℕ) : g ^ n • ξ = ξ := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, mul_smul, e, ih]
    have := tendsto W hg hp hq ne
    simp only [stay] at this
    exact tendsto_nhds_unique tendsto_const_nhds this
  · rintro (rfl | rfl)
    · exact fixes hp
    · rw [← eq_inv_smul_iff]; exact (fixes hq).symm

/-- Step 1, part (a). -/
lemma fixed_zpow (W : WordLike G) {g : G} (hg : ¬IsOfFinOrder g) {p q ξ : Bdry hG (1 : G)}
    (hp : Rep p fun n : ℕ => g ^ n) (hq : Rep q fun n : ℕ => g⁻¹ ^ n) {k : ℤ} (hk : k ≠ 0) :
    g ^ k • ξ = ξ ↔ ξ = p ∨ ξ = q := by
  obtain ⟨a, b, ha, hb, e⟩ := limits_zpow hp hq hk
  rw [fixed W (infinite_zpow hg hk) ha hb]
  exact (Set.ext_iff.mp e ξ).symm

/-- Step 4: the limits of a conjugate. -/
lemma conj_limit (W : WordLike G) {g : G} {p : Bdry hG (1 : G)} (hp : Rep p fun n : ℕ => g ^ n)
    (x : G) : Rep (x • p) fun n : ℕ => (x * g * x⁻¹) ^ n := by
  refine rep_near (rep_smul x hp) (C := dist 1 x) fun n => ?_
  rw [smul_eq_mul, conj_pow, dist_eq_one W, inv_mul_cancel_left, dist_one_inv W]

/-- Step 4: both limits of a conjugate. -/
lemma conj_limits (W : WordLike G) {g : G} (hg : ¬IsOfFinOrder g) {p q : Bdry hG (1 : G)}
    (hp : Rep p fun n : ℕ => g ^ n) (hq : Rep q fun n : ℕ => g⁻¹ ^ n) (x : G) :
    ¬IsOfFinOrder (x * g * x⁻¹) ∧ Rep (x • p) (fun n : ℕ => (x * g * x⁻¹) ^ n) ∧
      Rep (x • q) fun n : ℕ => (x * g * x⁻¹)⁻¹ ^ n := by
  refine ⟨?_, conj_limit W hp x, ?_⟩
  · rw [← injective_zpow_iff_not_isOfFinOrder] at hg ⊢
    intro a b e
    simp only [conj_zpow] at e
    exact hg (mul_left_cancel (mul_right_cancel e))
  · rw [show (x * g * x⁻¹)⁻¹ = x * g⁻¹ * x⁻¹ by group]
    exact conj_limit W hq x

/-- Step 4, part (c). -/
lemma stabiliser (W : WordLike G) {g : G} (hg : ¬IsOfFinOrder g) {p q : Bdry hG (1 : G)}
    (hp : Rep p fun n : ℕ => g ^ n) (hq : Rep q fun n : ℕ => g⁻¹ ^ n) (x : G) :
    (x ∈ Centralisers.E g ↔ x • p ∈ ({p, q} : Set (Bdry hG (1 : G)))) ∧
      (x ∈ Centralisers.E g → (x • ·) '' ({p, q} : Set (Bdry hG (1 : G))) = {p, q}) := by
  obtain ⟨hh, hp', hq'⟩ := conj_limits W hg hp hq x
  have image : x ∈ Centralisers.E g → (x • ·) '' ({p, q} : Set (Bdry hG (1 : G))) = {p, q} := by
    rintro ⟨i, j, hi, hj, e⟩
    rw [Set.image_pair]
    exact sets_eq hp' hq' hp hq hi hj (by rw [conj_zpow, e])
  refine ⟨⟨fun hx => image hx ▸ ⟨p, Or.inl rfl, rfl⟩, fun k => ?_⟩, image⟩
  obtain ⟨i, j, hi, hj, e⟩ := of_common W hh hg hp' hq' hp hq ⟨x • p, Or.inl rfl, k⟩
  exact ⟨i, j, hi, hj, by rw [← conj_zpow, e]⟩
end

/-- `grp.hyperbolic.fixed-points.proof` -/
theorem certificate {G I : Type*} [Group G] [Finite I] (S : Group.Generators G I) {δ : ℝ}
    (hG : Hyp (WordSpace S) δ) (g : WordSpace S) (hg : ¬IsOfFinOrder g)
    (p q : Bdry hG (1 : WordSpace S)) (hp : Rep p fun n : ℕ => g ^ n)
    (hq : Rep q fun n : ℕ => g⁻¹ ^ n) :
    -- (a)
    (∀ k : ℤ, k ≠ 0 → ∀ ξ : Bdry hG (1 : WordSpace S), g ^ k • ξ = ξ ↔ ξ = p ∨ ξ = q) ∧
    -- (b)
    (∀ h : WordSpace S, ¬IsOfFinOrder h → ∀ p' q' : Bdry hG (1 : WordSpace S),
      Rep p' (fun n : ℕ => h ^ n) → Rep q' (fun n : ℕ => h⁻¹ ^ n) →
      [(({p, q} : Set (Bdry hG (1 : WordSpace S))) ∩ {p', q'}).Nonempty,
        ({p, q} : Set (Bdry hG (1 : WordSpace S))) = {p', q'},
        ∃ i j : ℤ, i ≠ 0 ∧ j ≠ 0 ∧ g ^ i = h ^ j].TFAE) ∧
    -- (c)
    ∀ x : WordSpace S,
      (x ∈ Centralisers.E g ↔ x • p ∈ ({p, q} : Set (Bdry hG (1 : WordSpace S)))) ∧
      (x ∈ Centralisers.E g →
        (x • ·) '' ({p, q} : Set (Bdry hG (1 : WordSpace S))) = {p, q}) := by
  have W := wordLike S
  refine ⟨fun k hk ξ => fixed_zpow W hg hp hq hk, fun h hh p' q' hp' hq' => ?_,
    stabiliser W hg hp hq⟩
  tfae_have 1 → 3 := of_common W hg hh hp hq hp' hq'
  tfae_have 3 → 2 := fun ⟨i, j, hi, hj, e⟩ => sets_eq hp hq hp' hq' hi hj e
  tfae_have 2 → 1 := fun e => ⟨p, Or.inl rfl, e ▸ Or.inl rfl⟩
  tfae_finish

end Arche.Lessons.HyperbolicGroups.FixedPoints
