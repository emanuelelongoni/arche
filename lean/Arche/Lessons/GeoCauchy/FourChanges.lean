import Arche.Lessons.GeoCauchy.Arm

/-! At least four changes of sign: cut the polygon between plus and minus. -/

open InnerProductGeometry Real
open scoped RealInnerProductSpace
namespace Arche.Lessons.GeoCauchy.FourChanges
open Shared Polygon ArmRemove

noncomputable section

/-! ### Changes of the marks around a circle -/

/-- The index `i` has a mark, and the next index with a mark, going around the circle of `n`
indices, has the other mark. -/
def Change (n : ℕ) (s : ℕ → SignType) (i : ℕ) : Prop := s i ≠ 0 ∧
  ∃ k, 0 < k ∧ s ((i + k) % n) = -s i ∧ ∀ j, 0 < j → j < k → s ((i + j) % n) = 0

open Classical in
/-- How often a mark is followed by a different mark. -/
def changes (n : ℕ) (s : ℕ → SignType) : ℕ := ((Finset.range n).filter (Change n s)).card

lemma two : ∀ σ u : SignType, σ ≠ 0 → u ≠ -σ → u ≠ 0 → u = σ := by decide

/-- Between two different marks there is a change that starts with the first of them. -/
lemma segment {t : ℕ → SignType} {σ : SignType} (σ0 : σ ≠ 0) {a b : ℕ} (ab : a < b) (ha : t a = σ)
    (hb : t b = -σ) : ∃ c, a ≤ c ∧ c < b ∧ t c = σ ∧
      ∃ k, 0 < k ∧ c + k ≤ b ∧ t (c + k) = -σ ∧ ∀ j, 0 < j → j < k → t (c + j) = 0 := by
  classical
  have ex : ∃ i, a < i ∧ t i = -σ := ⟨b, ab, hb⟩
  let e := Nat.find ex
  have he : a < e ∧ t e = -σ := Nat.find_spec ex
  have le : e ≤ b := Nat.find_min' ex ⟨ab, hb⟩
  have least (i : ℕ) (h1 : a < i) (h2 : i < e) : t i ≠ -σ := fun h => Nat.find_min ex h2 ⟨h1, h⟩
  let P := fun i => t i ≠ 0 ∧ a ≤ i
  let c := Nat.findGreatest P (e - 1)
  have hP : P c := Nat.findGreatest_spec (P := P) (show a ≤ e - 1 by omega) ⟨by rwa [ha], le_rfl⟩
  have ce : c ≤ e - 1 := Nat.findGreatest_le _
  have zero (i : ℕ) (h1 : c < i) (h2 : i < e) : t i = 0 := by
    by_contra n
    exact Nat.findGreatest_is_greatest (P := P) h1 (by omega) ⟨n, hP.2.trans h1.le⟩
  have tc : t c = σ := by
    rcases hP.2.eq_or_lt with h | h
    · rw [← h, ha]
    · have := least c h (by omega)
      exact two σ (t c) σ0 this hP.1
  refine ⟨c, hP.2, by omega, tc, e - c, by omega, by omega, ?_, fun j j0 hj => zero _ (by omega) (by omega)⟩
  rw [show c + (e - c) = e by omega]; exact he.2

/-- If there are fewer than four changes, all marks are of one kind, or after a rotation the
marks `+` come first and the marks `-` afterwards. -/
lemma few {n : ℕ} (hn : 0 < n) (s : ℕ → SignType) (h : changes n s < 4) :
    (∀ i < n, 0 ≤ s i) ∨ (∀ i < n, s i ≤ 0) ∨ ∃ r k, 0 < k ∧ k < n ∧
      (∀ i < k, 0 ≤ s ((i + r) % n)) ∧ (∃ i < k, 0 < s ((i + r) % n)) ∧
      (∀ i, k ≤ i → i < n → s ((i + r) % n) ≤ 0) ∧ ∃ i, k ≤ i ∧ i < n ∧ s ((i + r) % n) < 0 := by
  classical
  by_contra! H
  obtain ⟨⟨b, hb, sb⟩, ⟨a, ha, sa⟩, H⟩ := H
  let t := fun i => s (i % n)
  have per (i : ℕ) : t (i + n) = t i := by simp [t]
  have pos {u : SignType} : 0 < u → u = 1 := by revert u; decide
  have neg {u : SignType} : u < 0 → u = -1 := by revert u; decide
  obtain ⟨c, -, -, tc, k, k0, -, te, z⟩ := segment (t := t) (σ := -1) (by decide)
    (show b < a + n by omega) (neg (by simpa [t, Nat.mod_eq_of_lt hb] using sb))
    (by rw [per]; exact pos (by simpa [t, Nat.mod_eq_of_lt ha] using sa))
  rw [neg_neg] at te
  have kn : k < n := by
    by_contra! kn
    rcases kn.eq_or_lt with h | h
    · rw [← h, per, tc] at te; exact absurd te (by decide)
    · have := z n hn h; rw [per, tc] at this; exact absurd this (by decide)
  -- start at `e = c + k`
  set e := c + k
  have wr (i : ℕ) : s ((i + e) % n) = t (e + i) := by simp only [t, add_comm]
  have wL : t (e + (n - k)) = -1 := by rw [show e + (n - k) = c + n by omega, per, tc]
  have ex : ∃ i, t (e + i) = -1 := ⟨_, wL⟩
  let l := Nat.find ex
  have hl : t (e + l) = -1 := Nat.find_spec ex
  have lL : l ≤ n - k := Nat.find_min' ex wL
  have l0 : 0 < l := by
    rw [Nat.pos_iff_ne_zero]; intro h; rw [h, add_zero, te] at hl; exact absurd hl (by decide)
  have before (i : ℕ) (hi : i < l) : 0 ≤ t (e + i) := by
    by_contra! n; exact Nat.find_min ex hi (neg n)
  have H' : ∃ i, l ≤ i ∧ i < n ∧ 0 < t (e + i) := by
    by_contra! N
    have := H e l l0 (by omega) (fun i hi => by rw [wr]; exact before i hi)
      ⟨0, l0, by rw [wr, add_zero, te]; decide⟩ (fun i h1 h2 => by rw [wr]; exact N i h1 h2) l le_rfl
      (by omega)
    rw [wr, hl] at this; exact absurd this (by decide)
  obtain ⟨m, lm, mn, tm⟩ := H'
  have tm := pos tm
  have lm : l < m := lm.lt_of_ne (by rintro rfl; rw [hl] at tm; exact absurd tm (by decide))
  have mL : m < n - k := by
    by_contra! h
    rcases h.eq_or_lt with h | h
    · rw [← h, wL] at tm; exact absurd tm (by decide)
    · have := z (m + k - n) (by omega) (by omega)
      rw [← per, show c + (m + k - n) + n = e + m by omega, tm] at this
      exact absurd this (by decide)
  obtain ⟨c1, a1, b1, t1, k1, h1⟩ := segment (t := t) (σ := 1) (by decide) (show e < e + l by omega) te hl
  obtain ⟨c2, a2, b2, t2, k2, h2⟩ := segment (t := t) (σ := -1) (by decide)
    (show e + l < e + m by omega) hl (by rw [neg_neg, tm])
  obtain ⟨c3, a3, b3, t3, k3, h3⟩ := segment (t := t) (σ := 1) (by decide)
    (show e + m < e + (n - k) by omega) tm wL
  obtain ⟨c4, a4, b4, t4, k4, h4⟩ := segment (t := t) (σ := -1) (by decide)
    (show e + (n - k) < e + n by omega) wL (by rw [per, neg_neg, te])
  have mk {c k : ℕ} {σ : SignType} (σ0 : σ ≠ 0) (tc : t c = σ) (k0 : 0 < k) (x : t (c + k) = -σ)
      (y : ∀ j, 0 < j → j < k → t (c + j) = 0) : c % n ∈ (Finset.range n).filter (Change n s) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn), by
      change t c ≠ 0; rwa [tc], k, k0, ?_, fun j j0 hj => ?_⟩
    · rw [Nat.mod_add_mod]; change t (c + k) = -t c; rw [x, tc]
    · rw [Nat.mod_add_mod]; exact y j j0 hj
  have m1 := mk (by decide) t1 h1.1 h1.2.2.1 h1.2.2.2
  have m2 := mk (by decide) t2 h2.1 h2.2.2.1 h2.2.2.2
  have m3 := mk (by decide) t3 h3.1 h3.2.2.1 h3.2.2.2
  have m4 := mk (by decide) t4 h4.1 h4.2.2.1 h4.2.2.2
  have ne {x y : ℕ} (xy : x < y) (d : y < x + n) : x % n ≠ y % n := by
    intro h
    have := (Nat.modEq_iff_dvd' xy.le).mp h
    exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
  have : ({c1 % n, c2 % n, c3 % n, c4 % n} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simpa using ne (by omega) (by omega)
    · simpa using ⟨ne (by omega) (by omega), ne (by omega) (by omega)⟩
    · simpa using ⟨ne (by omega) (by omega), ne (by omega) (by omega), ne (by omega) (by omega)⟩
  have sub : ({c1 % n, c2 % n, c3 % n, c4 % n} : Finset ℕ) ⊆ (Finset.range n).filter (Change n s) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card sub
  unfold changes at h
  omega

/-! ### Rotations and midpoints -/

variable {n : ℕ} {p p' : ℕ → E}

def rot (n r : ℕ) (p : ℕ → E) (i : ℕ) : E := p ((i + r) % n)

lemma mod_nxt (hn : 0 < n) (r i : ℕ) : (nxt n i + r) % n = nxt n ((i + r) % n) := by
  have h1 : (nxt n i + r) % n = ((i + r) % n + 1) % n := by
    rw [Nat.mod_add_mod]
    unfold nxt; split_ifs with h
    · rw [show i + r + 1 = 0 + r + n by omega, Nat.add_mod_right]
    · congr 1; ring
  have := Nat.mod_lt (i + r) hn
  rw [h1]; unfold nxt; split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

lemma mod_prv (hn : 0 < n) (r i : ℕ) (hi : i < n) : (prv n i + r) % n = prv n ((i + r) % n) := by
  have h2 : nxt n (prv n i) = i := by grind [nxt, prv]
  have h3 (j : ℕ) (hj : j < n) : prv n (nxt n j) = j := by grind [nxt, prv]
  have := mod_nxt hn r (prv n i)
  rw [h2] at this
  rw [this, h3 _ (Nat.mod_lt _ hn)]

lemma corner_rot (hn : 0 < n) (r i : ℕ) (hi : i < n) :
    corner n (rot n r p) i = corner n p ((i + r) % n) := by
  simp only [corner, rot, mod_nxt hn r i, mod_prv hn r i hi]

/-- All sides are equally long in both polygons. -/
def Sides (n : ℕ) (p p' : ℕ → E) : Prop :=
  ∀ i < n, dist' (p i) (p (nxt n i)) = dist' (p' i) (p' (nxt n i))

lemma sides_rot (hn : 0 < n) (r : ℕ) (h : Sides n p p') : Sides n (rot n r p) (rot n r p') := by
  intro i hi
  simp only [rot, mod_nxt hn r i]
  exact h _ (Nat.mod_lt _ hn)

/-- Step 1: the marks are not all of one kind. -/
lemma oneKind (c : Convex n p) (c' : Convex n p') (s : Sides n p p')
    (a : ∀ i < n, corner n p i ≤ corner n p' i) : ∀ i < n, corner n p i = corner n p' i := by
  intro i hi
  have n3 := c.three
  -- rotate the list so that `i` stands at the second place
  let r := i + n - 1
  have e1 : (1 + r) % n = i := by
    rw [show 1 + r = i + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have sr := sides_rot (by omega) r s
  have R := Arm.arm n _ _ (rotate c r) (rotate c' r)
    (fun j hj => by
      have := sr j (by omega)
      rwa [show nxt n j = j + 1 by unfold nxt; split_ifs; omega; rfl] at this)
    (fun j _ hj => by
      have := a ((j + r) % n) (Nat.mod_lt _ (by omega))
      rwa [← corner_rot (by omega) r j (by omega), ← corner_rot (by omega) r j (by omega)] at this)
  have last := sr (n - 1) (by omega)
  rw [show nxt n (n - 1) = 0 by unfold nxt; split_ifs; rfl; omega, dist_comm',
    dist_comm' (rot n r p' _)] at last
  have := R.2 last 1 one_pos (by omega)
  change corner n (rot n r p) 1 = corner n (rot n r p') 1 at this
  rwa [corner_rot (by omega) r 1 (by omega), corner_rot (by omega) r 1 (by omega), e1] at this

/-- The midpoint of the arc from `a` to `b`. -/
def mid (a b : E) : E := ‖a + b‖⁻¹ • (a + b)

lemma mid_comm (a b : E) : mid a b = mid b a := by unfold mid; rw [add_comm]

lemma mid_unit {a b : E} (h : a + b ≠ 0) : ‖mid a b‖ = 1 := by
  rw [mid, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

lemma mid_dist {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : a + b ≠ 0) :
    dist' (mid a b) b = dist' a b / 2 := by
  have pos : 0 < ‖a + b‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr h)
  have b0 : b ≠ 0 := by rintro rfl; simp at hb
  have sum := angle_eq_angle_add_add_angle_add a b0
  have same : angle a (a + b) = angle b (a + b) := by
    unfold angle
    rw [inner_add_right, inner_add_right, real_inner_comm a b, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, ha, hb, add_comm]
  unfold dist' mid
  rw [angle_smul_left_of_pos _ _ pos, angle_comm]
  linarith

lemma mid_ang {a b : E} (ha : ‖a‖ = 1) (h : a + b ≠ 0) (w : E) :
    ang a (mid a b) w = ang a b w := by
  have pos : 0 < ‖a + b‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr h)
  have e : proj a (mid a b) = ‖a + b‖⁻¹ • proj a b := by
    have : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
    simp only [proj, mid, real_inner_smul_right, inner_add_right, this, smul_sub, smul_add, smul_smul, mul_one, add_smul]
    abel
  unfold ang; rw [e, angle_smul_left_of_pos _ _ pos]

lemma mid_det (a b v w : E) : det (mid a b) v w = ‖a + b‖⁻¹ * (det a v w + det b v w) := by
  simp only [mid, det_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma mid_det' (a b v w : E) : det v w (mid a b) = ‖a + b‖⁻¹ * (det v w a + det v w b) := by
  rw [← det_cycle, mid_det, det_cycle, det_cycle b]

lemma sum_ne {a b w : E} (d : 0 < det a b w) : a + b ≠ 0 := by
  intro h
  have : a = -b := eq_neg_of_add_eq_zero_left h
  rw [this] at d; simp only [det_eq, PiLp.neg_apply] at d
  exact absurd d (by ring_nf; exact lt_irrefl _)

/-- The list `x, p₁, …, p_k, y`, where `x`, `y` are the midpoints of `p_n p₁` and `p_k p_{k+1}`. -/
def cut (n k : ℕ) (p : ℕ → E) (i : ℕ) : E :=
  if i = 0 then mid (p (n - 1)) (p 0) else if i ≤ k then p (i - 1) else mid (p (k - 1)) (p k)

lemma sums (c : Convex n p) {i : ℕ} (hi : i < n) : p i + p (nxt n i) ≠ 0 := by
  have := c.three
  refine sum_ne (w := p (nxt n (nxt n i))) (c.cyc ?_ ?_ ?_ ?_) <;> grind [nxt]

lemma cut_convex (c : Convex n p) {k : ℕ} (k0 : 0 < k) (kn : k < n) :
    Convex (k + 2) (cut n k p) := by
  have n3 := c.three
  have s0 : p (n - 1) + p 0 ≠ 0 := by
    have := sums c (show n - 1 < n by omega)
    rwa [show nxt n (n - 1) = 0 by unfold nxt; split_ifs; rfl; omega] at this
  have sk : p (k - 1) + p k ≠ 0 := by
    have := sums c (show k - 1 < n by omega)
    rwa [show nxt n (k - 1) = k by unfold nxt; split_ifs <;> omega] at this
  have i0 := inv_pos.mpr (norm_pos_iff.mpr s0)
  have ik := inv_pos.mpr (norm_pos_iff.mpr sk)
  -- determinants of corners are nonnegative, also if two of them are equal
  have nn (i j l : ℕ) (ij : i ≤ j) (jl : j ≤ l) (hl : l < n) : 0 ≤ det (p i) (p j) (p l) := by
    rcases ij.eq_or_lt with rfl | ij
    · apply le_of_eq; simp only [det_eq]; ring
    rcases jl.eq_or_lt with rfl | jl
    · apply le_of_eq; simp only [det_eq]; ring
    · exact (c.pos _ _ _ ij jl hl).le
  refine ⟨by omega, fun i hi => ?_, fun i j l ij jl hl => ?_⟩
  · unfold cut; split_ifs
    exacts [mid_unit s0, c.unit _ (by omega), mid_unit sk]
  have ej : cut n k p j = p (j - 1) := by
    unfold cut; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  rw [ej]
  by_cases hi0 : i = 0
  · have ei : cut n k p i = mid (p (n - 1)) (p 0) := by unfold cut; rw [ite_eq_left hi0]
    rw [ei]
    by_cases hlk : l ≤ k
    · -- the triple `x, p_i, p_j`
      rw [show cut n k p l = p (l - 1) by unfold cut; rw [ite_eq_right (by omega), ite_eq_left hlk],
        mid_det]
      refine mul_pos i0 (add_pos_of_pos_of_nonneg ?_ (nn _ _ _ (by omega) (by omega) (by omega)))
      rw [det_cycle]; exact c.pos _ _ _ (by omega) (by omega) (by omega)
    · -- the triple `x, p_i, y`
      rw [show cut n k p l = mid (p (k - 1)) (p k) by
        unfold cut; rw [ite_eq_right (by omega), ite_eq_right hlk], mid_det', mid_det, mid_det]
      have a1 : 0 ≤ det (p (n - 1)) (p (j - 1)) (p (k - 1)) := by
        rw [det_cycle]; exact nn _ _ _ (by omega) (by omega) (by omega)
      have a2 : 0 ≤ det (p (n - 1)) (p (j - 1)) (p k) := by
        rw [det_cycle]; exact nn _ _ _ (by omega) (by omega) (by omega)
      have a3 := nn 0 (j - 1) (k - 1) (by omega) (by omega) (by omega)
      have a4 := nn 0 (j - 1) k (by omega) (by omega) (by omega)
      suffices 0 < det (p (n - 1)) (p (j - 1)) (p k) ∨ 0 < det (p 0) (p (j - 1)) (p k) ∨
          0 < det (p (n - 1)) (p (j - 1)) (p (k - 1)) by
        refine mul_pos ik ?_
        rw [← mul_add]
        refine mul_pos i0 ?_
        rcases this with h | h | h <;> linarith
      by_cases h1 : k + 1 < n
      · left; rw [det_cycle]; exact c.pos _ _ _ (by omega) (by omega) (by omega)
      · by_cases h2 : 1 < j
        · right; left; exact c.pos _ _ _ (by omega) (by omega) (by omega)
        · right; right
          rw [det_cycle]; exact c.pos _ _ _ (by omega) (by omega) (by omega)
  · rw [show cut n k p i = p (i - 1) by unfold cut; rw [ite_eq_right hi0, ite_eq_left (by omega)]]
    by_cases hlk : l ≤ k
    · rw [show cut n k p l = p (l - 1) by unfold cut; rw [ite_eq_right (by omega), ite_eq_left hlk]]
      exact c.pos _ _ _ (by omega) (by omega) (by omega)
    · -- the triple `p_i, p_j, y`
      rw [show cut n k p l = mid (p (k - 1)) (p k) by
        unfold cut; rw [ite_eq_right (by omega), ite_eq_right hlk], mid_det']
      refine mul_pos ik (add_pos_of_nonneg_of_pos ?_ ?_)
      · exact nn _ _ _ (by omega) (by omega) (by omega)
      · exact c.pos _ _ _ (by omega) (by omega) (by omega)

lemma cut_corner (c : Convex n p) {k : ℕ} (kn : k < n) {i : ℕ} (i0 : 0 < i)
    (hi : i + 1 < k + 2) : corner (k + 2) (cut n k p) i = corner n p (i - 1) := by
  have n3 := c.three
  rw [corner_mid _ i0 hi, corner]
  have e0 : cut n k p i = p (i - 1) := by
    unfold cut; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  have nx : nxt n (i - 1) = i := by unfold nxt; split_ifs <;> omega
  have right (w : E) : ang (p (i - 1)) (cut n k p (i + 1)) w = ang (p (i - 1)) (p i) w := by
    unfold cut
    rw [ite_eq_right (by omega)]
    split_ifs with h
    · rfl
    · obtain rfl : k = i := by omega
      exact mid_ang (c.unit _ (by omega)) (by have := sums c (show k - 1 < n by omega); rwa [nx] at this) w
  have left (w : E) : ang (p (i - 1)) (cut n k p (i - 1)) w =
      ang (p (i - 1)) (p (prv n (i - 1))) w := by
    unfold cut prv
    by_cases h : i - 1 = 0
    · rw [ite_eq_left h, ite_eq_left h, h, mid_comm]
      refine mid_ang (c.unit _ (by omega)) ?_ w
      have := sums c (show n - 1 < n by omega)
      rwa [show nxt n (n - 1) = 0 by unfold nxt; split_ifs; rfl; omega, add_comm] at this
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_left (by omega)]
  rw [e0, right, ang_comm, left, ang_comm, nx]

/-- The arm lemma for the part of the polygon between the two midpoints. -/
lemma half (c : Convex n p) (c' : Convex n p') (s : Sides n p p') {k : ℕ} (k0 : 0 < k) (kn : k < n)
    (a : ∀ i < k, corner n p i ≤ corner n p' i) (b : ∃ i < k, corner n p i < corner n p' i) :
    dist' (mid (p (n - 1)) (p 0)) (mid (p (k - 1)) (p k)) <
      dist' (mid (p' (n - 1)) (p' 0)) (mid (p' (k - 1)) (p' k)) := by
  have n3 := c.three
  have R := Arm.arm (k + 2) _ _ (cut_convex c k0 kn) (cut_convex c' k0 kn) (fun i hi => by
      have sN := s (n - 1) (by omega)
      have sn := sums c (show n - 1 < n by omega)
      have sn' := sums c' (show n - 1 < n by omega)
      rw [show nxt n (n - 1) = 0 by unfold nxt; split_ifs; rfl; omega] at sN sn sn'
      by_cases h0 : i = 0
      · subst h0
        simp only [cut, ite_true, zero_add, one_ne_zero, ite_false, show 1 ≤ k from k0, Nat.sub_self]
        rw [mid_dist (c.unit _ (by omega)) (c.unit _ (by omega)) sn,
          mid_dist (c'.unit _ (by omega)) (c'.unit _ (by omega)) sn', sN]
      have sI := s (i - 1) (by omega)
      have si := sums c (show i - 1 < n by omega)
      have si' := sums c' (show i - 1 < n by omega)
      rw [show nxt n (i - 1) = i by unfold nxt; split_ifs <;> omega] at sI si si'
      have hik : i ≤ k := by omega
      simp only [cut, h0, ite_false, hik, ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        add_tsub_cancel_right]
      split_ifs with h
      · exact sI
      · obtain rfl : k = i := by omega
        rw [mid_comm, mid_comm (p' _), dist_comm', dist_comm' (p' _),
          mid_dist (c.unit _ kn) (c.unit _ (by omega)) (by rwa [add_comm]),
          mid_dist (c'.unit _ kn) (c'.unit _ (by omega)) (by rwa [add_comm]), dist_comm', sI, dist_comm'])
    (fun i i0 hi => by
      rw [cut_corner c kn i0 hi, cut_corner c' kn i0 hi]; exact a _ (by omega))
  have e0 (q : ℕ → E) : cut n k q 0 = mid (q (n - 1)) (q 0) := rfl
  have e1 (q : ℕ → E) : cut n k q (k + 2 - 1) = mid (q (k - 1)) (q k) := by
    unfold cut; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [e0, e0, e1, e1] at R
  refine R.1.lt_of_ne fun e => ?_
  obtain ⟨i, ik, h⟩ := b
  have := R.2 e (i + 1) (by omega) (by omega)
  rw [cut_corner c kn (by omega) (by omega), cut_corner c' kn (by omega) (by omega),
    add_tsub_cancel_right] at this
  exact h.ne this

/-- Step 2: it is impossible that the marks `+` stand at the first `k` places and the marks `-` at
the others. -/
lemma twoKinds (c : Convex n p) (c' : Convex n p') (s : Sides n p p') {k : ℕ} (k0 : 0 < k)
    (kn : k < n) (a : ∀ i < k, corner n p i ≤ corner n p' i)
    (b : ∃ i < k, corner n p i < corner n p' i)
    (a' : ∀ i, k ≤ i → i < n → corner n p' i ≤ corner n p i)
    (b' : ∃ i, k ≤ i ∧ i < n ∧ corner n p' i < corner n p i) : False := by
  have n0 : 0 < n := by omega
  have H := half c c' s k0 kn a b
  have m (i : ℕ) (hi : i < n - k) : (i + k) % n = i + k := Nat.mod_eq_of_lt (by omega)
  have K := half (rotate c' k) (rotate c k) (sides_rot n0 k fun i hi => (s i hi).symm)
    (show 0 < n - k by omega) (show n - k < n by omega)
    (fun i hi => by
      have := a' (i + k) (by omega) (by omega)
      rw [← m i hi, ← corner_rot n0 k i (by omega), ← corner_rot n0 k i (by omega)] at this
      exact this)
    (by
      obtain ⟨i, ki, hi, h⟩ := b'
      refine ⟨i - k, by omega, ?_⟩
      have e : (i - k + k) % n = i := by rw [m _ (by omega)]; omega
      rw [← e, ← corner_rot n0 k (i - k) (by omega), ← corner_rot n0 k (i - k) (by omega)] at h
      exact h)
  have e1 : (n - 1 + k) % n = k - 1 := by
    rw [show n - 1 + k = k - 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have e2 : (0 + k) % n = k := by rw [zero_add, Nat.mod_eq_of_lt kn]
  have e3 : (n - k - 1 + k) % n = n - 1 := by rw [m _ (by omega)]; omega
  have e4 : (n - k + k) % n = 0 := by rw [Nat.sub_add_cancel kn.le, Nat.mod_self]
  simp only [e1, e2, e3, e4] at K
  rw [dist_comm', dist_comm' (mid (p (k - 1)) _)] at K
  exact lt_asymm H K

/-- The mark of the corner `i`: `1` if the angle in `p'` is larger, `-1` if it is smaller, `0` if
both are equal. -/
def mark (n : ℕ) (p p' : ℕ → E) (i : ℕ) : SignType := SignType.sign (corner n p' i - corner n p i)

/-- geo.cauchy.four-changes.proof. If there were fewer than four changes, then after a rotation the
marks would be of one kind (Step 1), or first `+` and then `-` (Step 2). -/
theorem four_changes (n : ℕ) (p p' : ℕ → E) (c : Convex n p) (c' : Convex n p')
    (s : ∀ i < n, dist' (p i) (p (nxt n i)) = dist' (p' i) (p' (nxt n i)))
    (ex : ∃ i < n, mark n p p' i ≠ 0) : 4 ≤ changes n (mark n p p') := by
  have n0 : 0 < n := by have := c.three; omega
  obtain ⟨i, hi, m⟩ := ex
  have ge (i : ℕ) : 0 ≤ mark n p p' i ↔ corner n p i ≤ corner n p' i := by
    simp [mark, sign_nonneg_iff]
  have le (i : ℕ) : mark n p p' i ≤ 0 ↔ corner n p' i ≤ corner n p i := by
    simp [mark, sign_nonpos_iff]
  have gt (i : ℕ) : 0 < mark n p p' i ↔ corner n p i < corner n p' i :=
    not_le.symm.trans ((not_congr (le i)).trans not_le)
  have lt (i : ℕ) : mark n p p' i < 0 ↔ corner n p' i < corner n p i :=
    not_le.symm.trans ((not_congr (ge i)).trans not_le)
  by_contra! h
  rcases few n0 _ h with h | h | ⟨r, k, k0, kn, h1, h2, h3, h4⟩
  · exact m (by rw [mark, oneKind c c' s (fun i hi => (ge i).mp (h i hi)) i hi, sub_self, sign_zero])
  · exact m (by rw [mark, oneKind c' c (fun i hi => (s i hi).symm) (fun i hi => (le i).mp (h i hi)) i hi,
      sub_self, sign_zero])
  · refine twoKinds (rotate c r) (rotate c' r) (sides_rot n0 r s) k0 kn ?_ ?_ ?_ ?_
    · intro i hi
      have := (ge _).mp (h1 i hi)
      rwa [← corner_rot n0 r i (by omega), ← corner_rot n0 r i (by omega)] at this
    · obtain ⟨i, hi, h⟩ := h2
      have := (gt _).mp h
      rw [← corner_rot n0 r i (by omega), ← corner_rot n0 r i (by omega)] at this
      exact ⟨i, hi, this⟩
    · intro i ki hi
      have := (le _).mp (h3 i ki hi)
      rwa [← corner_rot n0 r i hi, ← corner_rot n0 r i hi] at this
    · obtain ⟨i, ki, hi, h⟩ := h4
      have := (lt _).mp h
      rw [← corner_rot n0 r i hi, ← corner_rot n0 r i hi] at this
      exact ⟨i, ki, hi, this⟩
end
end Arche.Lessons.GeoCauchy.FourChanges
