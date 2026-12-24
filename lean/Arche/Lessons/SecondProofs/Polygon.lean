import Arche.Lessons.SecondProofs.PolygonBasics

/-! The theorem of Jordan for simple polygons, by the parity of the number of sides above a point
and by small discs around the points of the polygon. -/

namespace Arche.Lessons.SecondProofs.Polygon
open Set Topology Filter Bornology PolygonBasics

variable {n : ℕ}

/-! ### Step 1. The parity of the number of sides above a point -/

/-- The first coordinate after a shear; for a suitable `t` no side is vertical in it. -/
def lev (t : ℝ) (z : Pt) : ℝ := z.1 + t * z.2

@[fun_prop] lemma lev_cont (t : ℝ) : Continuous (lev t) := by unfold lev; fun_prop

lemma lev_comb (t : ℝ) (p q : Pt) (x y : ℝ) :
    lev t (x • p + y • q) = x * lev t p + y * lev t q := by simp [lev]; ring

/-- The side from `p` to `q` counts for `z`: with `α < β` the first coordinates of its ends,
`α ≤ lev z < β`, and its point with the first coordinate of `z` lies above `z`. -/
def Over (t : ℝ) (p q z : Pt) : Prop :=
  min (lev t p) (lev t q) ≤ lev t z ∧ lev t z < max (lev t p) (lev t q) ∧
    ∃ w ∈ segment ℝ p q, lev t w = lev t z ∧ z.2 < w.2

open Classical in
/-- The number of sides above `z`. -/
noncomputable def N [NeZero n] (t : ℝ) (v : ZMod n → Pt) (z : Pt) : ℕ :=
  (Finset.univ.filter fun i => Over t (v i) (v (i + 1)) z).card

open Classical in
noncomputable def ind (P : Prop) : ZMod 2 := if P then 1 else 0

lemma ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by rw [propext h]
lemma ind_false {P : Prop} (h : ¬ P) : ind P = 0 := by simp [ind, h]
lemma ind_true {P : Prop} (h : P) : ind P = 1 := by simp [ind, h]

lemma N_cast [NeZero n] (t : ℝ) (v : ZMod n → Pt) (z : Pt) :
    (N t v z : ZMod 2) = ∑ i, ind (Over t (v i) (v (i + 1)) z) := by
  classical
  simp only [N, ind, Finset.sum_boole]

lemma exists_shear {v : ZMod n → Pt} (h : IsSimple v) :
    ∃ t : ℝ, ∀ i, lev t (v i) ≠ lev t (v (i + 1)) := by
  have := h.neZero
  have fin : (⋃ i, {t : ℝ | lev t (v i) = lev t (v (i + 1))}).Finite := by
    refine finite_iUnion fun i => Set.Subsingleton.finite ?_
    intro s hs t ht
    simp only [lev, mem_ofPred_eq] at hs ht
    by_contra hst
    have h2 : (s - t) * ((v i).2 - (v (i + 1)).2) = 0 := by linear_combination hs - ht
    have h3 := (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hst)
    have h4 : (v i).1 = (v (i + 1)).1 := by linear_combination hs - s * h3
    exact succ_ne h.three_le i (h.inj (Prod.ext h4 (by linarith))).symm
  obtain ⟨t, ht⟩ := fin.exists_notMem
  exact ⟨t, fun i hi => ht (mem_iUnion.2 ⟨i, hi⟩)⟩

lemma over_symm (t : ℝ) (p q z : Pt) : Over t p q z ↔ Over t q p z := by
  simp only [Over, segment_symm ℝ p q, min_comm (lev t p), max_comm (lev t p)]

/-- The height of the side from `p` to `q` at the first coordinate of `z`. -/
noncomputable def ht (t : ℝ) (p q z : Pt) : ℝ :=
  p.2 + (lev t z - lev t p) / (lev t q - lev t p) * (q.2 - p.2)

@[fun_prop] lemma ht_cont (t : ℝ) (p q : Pt) : Continuous (ht t p q) := by unfold ht; fun_prop

lemma ht_of_mem {t : ℝ} {p q w z : Pt} (h : lev t p < lev t q) (hw : w ∈ segment ℝ p q)
    (e : lev t w = lev t z) : w.2 = ht t p q z := by
  obtain ⟨x, y, hx, hy, hxy, rfl⟩ := hw
  obtain rfl : x = 1 - y := by linarith
  have : lev t q - lev t p ≠ 0 := by linarith
  rw [ht, ← e, lev_comb]
  have e2 : ((1 - y) * lev t p + y * lev t q - lev t p) / (lev t q - lev t p) = y := by
    field_simp; ring
  rw [e2]; simp; ring

lemma mem_of_ht {t : ℝ} {p q z : Pt} (h : lev t p < lev t q) (h1 : lev t p ≤ lev t z)
    (h2 : lev t z ≤ lev t q) : ∃ w ∈ segment ℝ p q, lev t w = lev t z ∧ w.2 = ht t p q z := by
  have hpos : 0 < lev t q - lev t p := by linarith
  set y := (lev t z - lev t p) / (lev t q - lev t p) with hy
  have y0 : 0 ≤ y := div_nonneg (by linarith) hpos.le
  have y1 : y ≤ 1 := by rw [hy, div_le_one hpos]; linarith
  have e : lev t ((1 - y) • p + y • q) = lev t z := by
    rw [lev_comb]
    have : y * (lev t q - lev t p) = lev t z - lev t p := div_mul_cancel₀ _ hpos.ne'
    linarith
  have m : (1 - y) • p + y • q ∈ segment ℝ p q := ⟨1 - y, y, by linarith, y0, by ring, rfl⟩
  exact ⟨_, m, e, ht_of_mem h m e⟩

lemma ext_lev {t : ℝ} {w z : Pt} (h : lev t w = lev t z) (h2 : w.2 = z.2) : w = z := by
  refine Prod.ext ?_ h2
  simp only [lev, h2] at h; linarith

lemma over_iff {t : ℝ} {p q z : Pt} (h : lev t p < lev t q) :
    Over t p q z ↔ lev t p ≤ lev t z ∧ lev t z < lev t q ∧ z.2 < ht t p q z := by
  rw [Over, min_eq_left h.le, max_eq_right h.le]
  refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
  constructor
  · rintro ⟨w, hw, e, h3⟩
    rwa [← ht_of_mem h hw e]
  · intro h3
    obtain ⟨w, hw, e, h4⟩ := mem_of_ht h h1 h2.le
    exact ⟨w, hw, e, by rwa [h4]⟩

/-- What one side contributes near a point `z` off it: a value `r` to the right (or on the vertical
line) and a value `l` to the left, whose sum counts the ends of the side that lie above `z`. -/
lemma local_side {t : ℝ} {p q z : Pt} (hpq : lev t p ≠ lev t q) (hz : z ∉ segment ℝ p q) :
    ∃ r l : ZMod 2, r + l = ind (lev t p = lev t z ∧ z.2 < p.2) + ind (lev t q = lev t z ∧ z.2 < q.2) ∧
      ∀ᶠ z' in 𝓝 z, (lev t z ≤ lev t z' → ind (Over t p q z') = r) ∧
        (lev t z' < lev t z → ind (Over t p q z') = l) := by
  wlog h : lev t p < lev t q generalizing p q
  · obtain ⟨r, l, h1, h2⟩ := this hpq.symm (by rwa [segment_symm]) (lt_of_le_of_ne (not_lt.1 h) hpq.symm)
    refine ⟨r, l, by rw [h1, add_comm], ?_⟩
    simpa only [over_symm t p q] using h2
  have cl : Continuous (lev t) := lev_cont t
  have ch : Continuous (ht t p q) := ht_cont t p q
  have off : lev t p ≤ lev t z → lev t z ≤ lev t q → z.2 ≠ ht t p q z := by
    intro h1 h2 e
    obtain ⟨w, hw, e1, e2⟩ := mem_of_ht h h1 h2
    exact hz (ext_lev e1 (e2.trans e.symm) ▸ hw)
  have near : lev t p ≤ lev t z → lev t z ≤ lev t q →
      ∀ᶠ z' in 𝓝 z, (z'.2 < ht t p q z' ↔ z.2 < ht t p q z) := by
    intro h1 h2
    rcases lt_or_gt_of_ne (off h1 h2) with h3 | h3
    · filter_upwards [continuous_snd.continuousAt.eventually_lt ch.continuousAt h3] with z' h4
      exact ⟨fun _ => h3, fun _ => h4⟩
    · filter_upwards [ch.continuousAt.eventually_lt continuous_snd.continuousAt h3] with z' h4
      exact ⟨fun h => absurd h (not_lt.2 h4.le), fun h => absurd h (not_lt.2 h3.le)⟩
  have htp : lev t p = lev t z → ht t p q z = p.2 := fun e =>
    (ht_of_mem h (left_mem_segment ℝ p q) e).symm
  have htq : lev t q = lev t z → ht t p q z = q.2 := fun e =>
    (ht_of_mem h (right_mem_segment ℝ p q) e).symm
  have lt_ev : ∀ s, lev t z < s → ∀ᶠ z' in 𝓝 z, lev t z' < s := fun s hs =>
    cl.continuousAt.eventually_lt continuousAt_const hs
  have gt_ev : ∀ s, s < lev t z → ∀ᶠ z' in 𝓝 z, s < lev t z' := fun s hs =>
    continuousAt_const.eventually_lt cl.continuousAt hs
  rcases lt_trichotomy (lev t z) (lev t p) with h1 | h1 | h1
  · refine ⟨0, 0, ?_, ?_⟩
    · rw [ind_false (P := lev t p = lev t z ∧ _) (fun e => h1.ne' e.1),
        ind_false (P := lev t q = lev t z ∧ _) (fun e => (h1.trans h).ne' e.1)]
    · filter_upwards [lt_ev _ h1] with z' h2
      have : ¬ Over t p q z' := by rw [over_iff h]; exact fun e => absurd e.1 (not_le.2 h2)
      exact ⟨fun _ => ind_false this, fun _ => ind_false this⟩
  · refine ⟨ind (z.2 < p.2), 0, ?_, ?_⟩
    · rw [ind_false (P := lev t q = lev t z ∧ _) (fun e => (h1.trans_lt h).ne' e.1),
        ind_congr (show (lev t p = lev t z ∧ z.2 < p.2) ↔ z.2 < p.2 from ⟨fun e => e.2, fun e => ⟨h1.symm, e⟩⟩)]
    · filter_upwards [lt_ev _ (h1.trans_lt h), near h1.ge (h1.trans_lt h).le] with z' h2 h3
      rw [htp h1.symm] at h3
      refine ⟨fun h4 => ind_congr ?_, fun h4 => ind_false ?_⟩
      · rw [over_iff h, h3]
        exact ⟨fun e => e.2.2, fun e => ⟨h1 ▸ h4, h2, e⟩⟩
      · rw [over_iff h]; exact fun e => absurd e.1 (not_le.2 (h1 ▸ h4))
  rcases lt_trichotomy (lev t z) (lev t q) with h2 | h2 | h2
  · refine ⟨ind (z.2 < ht t p q z), ind (z.2 < ht t p q z), ?_, ?_⟩
    · rw [ind_false (P := lev t p = lev t z ∧ _) (fun e => h1.ne e.1),
        ind_false (P := lev t q = lev t z ∧ _) (fun e => h2.ne' e.1)]
      generalize ind _ = x; revert x; decide
    · filter_upwards [lt_ev _ h2, gt_ev _ h1, near h1.le h2.le] with z' h3 h4 h5
      have : Over t p q z' ↔ z.2 < ht t p q z := by
        rw [over_iff h, h5]; exact ⟨fun e => e.2.2, fun e => ⟨h4.le, h3, e⟩⟩
      exact ⟨fun _ => ind_congr this, fun _ => ind_congr this⟩
  · refine ⟨0, ind (z.2 < q.2), ?_, ?_⟩
    · rw [ind_false (P := lev t p = lev t z ∧ _) (fun e => h1.ne e.1),
        ind_congr (show (lev t q = lev t z ∧ z.2 < q.2) ↔ z.2 < q.2 from ⟨fun e => e.2, fun e => ⟨h2.symm, e⟩⟩)]
    · filter_upwards [gt_ev _ h1, near h1.le h2.le] with z' h3 h4
      rw [htq h2.symm] at h4
      refine ⟨fun h5 => ind_false ?_, fun h5 => ind_congr ?_⟩
      · rw [over_iff h]; exact fun e => absurd e.2.1 (not_lt.2 (h2 ▸ h5))
      · rw [over_iff h, h4]
        exact ⟨fun e => e.2.2, fun e => ⟨h3.le, h2 ▸ h5, e⟩⟩
  · refine ⟨0, 0, ?_, ?_⟩
    · rw [ind_false (P := lev t p = lev t z ∧ _) (fun e => h1.ne e.1),
        ind_false (P := lev t q = lev t z ∧ _) (fun e => h2.ne e.1)]
    · filter_upwards [gt_ev _ h2] with z' h3
      have : ¬ Over t p q z' := by rw [over_iff h]; exact fun e => absurd e.2.1 (not_lt.2 h3.le)
      exact ⟨fun _ => ind_false this, fun _ => ind_false this⟩

/-- Step 1: every point off the polygon has a neighbourhood in which `N` has a constant parity. -/
theorem parity_locally_constant [NeZero n] {t : ℝ} {v : ZMod n → Pt}
    (ht : ∀ i, lev t (v i) ≠ lev t (v (i + 1))) {z : Pt} (hz : z ∉ poly v) :
    ∀ᶠ z' in 𝓝 z, (N t v z' : ZMod 2) = N t v z := by
  choose r l hrl hev using fun i => local_side (ht i) (fun hi => hz (side_sub v i hi))
  -- every corner above `z` belongs to exactly two sides
  have sum0 : ∑ i, r i + ∑ i, l i = 0 := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hrl i, Finset.sum_add_distrib]
    have := Equiv.sum_comp (Equiv.addRight (1 : ZMod n))
      (fun i => ind (lev t (v i) = lev t z ∧ z.2 < (v i).2))
    simp only [Equiv.coe_addRight] at this
    rw [this]
    exact (by decide : ∀ x : ZMod 2, x + x = 0) _
  have rl : ∑ i, r i = ∑ i, l i := by
    revert sum0; generalize ∑ i, r i = x; generalize ∑ i, l i = y; revert x y; decide
  have all := eventually_all.2 hev
  have key : ∀ z', (∀ i, (lev t z ≤ lev t z' → ind (Over t (v i) (v (i + 1)) z') = r i) ∧
      (lev t z' < lev t z → ind (Over t (v i) (v (i + 1)) z') = l i)) →
      (N t v z' : ZMod 2) = ∑ i, r i := by
    intro z' h
    rw [N_cast]
    rcases le_or_gt (lev t z) (lev t z') with h1 | h1
    · exact Finset.sum_congr rfl fun i _ => (h i).1 h1
    · rw [rl]; exact Finset.sum_congr rfl fun i _ => (h i).2 h1
  filter_upwards [all] with z' hz'
  rw [key z' hz', key z all.self_of_nhds]

/-- The parity of `N` is constant on a connected set that misses the polygon. -/
lemma parity_const [NeZero n] {t : ℝ} {v : ZMod n → Pt}
    (ht : ∀ i, lev t (v i) ≠ lev t (v (i + 1))) {S : Set Pt} (hS : IsPreconnected S)
    (hd : S ⊆ (poly v)ᶜ) {x y : Pt} (hx : x ∈ S) (hy : y ∈ S) :
    (N t v x : ZMod 2) = N t v y := by
  refine hS.induction₂ (fun a b => (N t v a : ZMod 2) = N t v b) ?_ ?_ ?_ hx hy
  · intro a ha
    exact (parity_locally_constant ht (hd ha)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h => h.symm
  · exact fun a b c _ _ _ h1 h2 => h1.trans h2
  · exact fun a b _ _ h => h.symm

/-! ### Step 2. At least two components -/

lemma unique_on_side {t : ℝ} {p q c w : Pt} (hpq : lev t p ≠ lev t q) (hc : c ∈ segment ℝ p q)
    (hw : w ∈ segment ℝ p q) (e : lev t w = lev t c) : w = c := by
  obtain ⟨x, y, -, -, hxy, rfl⟩ := hc
  obtain ⟨x', y', -, -, hxy', rfl⟩ := hw
  obtain rfl : x = 1 - y := by linarith
  obtain rfl : x' = 1 - y' := by linarith
  rw [lev_comb, lev_comb] at e
  have : (y' - y) * (lev t q - lev t p) = 0 := by linarith
  have : y' = y := by
    have := (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hpq.symm); linarith
  rw [this]

/-- Step 2: slightly above and slightly below a point `c` of a side that is no corner, `N` has
different parities. -/
theorem two_parities {t : ℝ} {v : ZMod n → Pt} (h : IsSimple v) [NeZero n]
    (ht : ∀ i, lev t (v i) ≠ lev t (v (i + 1))) :
    ∃ x y, x ∉ poly v ∧ y ∉ poly v ∧ (N t v x : ZMod 2) ≠ N t v y := by
  obtain ⟨k⟩ : Nonempty (ZMod n) := ⟨0⟩
  set c : Pt := (1 / 2 : ℝ) • v k + (1 / 2 : ℝ) • v (k + 1) with hc
  have hcs : c ∈ side v k := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have lc : lev t c = 1 / 2 * lev t (v k) + 1 / 2 * lev t (v (k + 1)) := lev_comb _ _ _ _ _
  have ncor : ∀ j, c ≠ v j := by
    intro j e
    rcases corner_side h (e ▸ hcs) with e1 | e1 <;>
      · rw [e, e1] at lc; exact ht k (by linarith)
  have hoff : ∀ i, i ≠ k → c ∉ side v i := by
    intro i hi hci
    rcases h.meet k i c hi.symm hcs hci with ⟨-, e⟩ | ⟨-, e⟩ <;> exact ncor _ e
  let e : Pt := (-t, 1)
  have le : ∀ s : ℝ, lev t (c + s • e) = lev t c := by intro s; simp [lev, e]; ring
  -- the other sides count the same on both sides of `c`
  have other : ∀ i, ∀ᶠ z in 𝓝 c, i ≠ k → z ∉ side v i ∧ (lev t z = lev t c →
      ind (Over t (v i) (v (i + 1)) z) = ind (Over t (v i) (v (i + 1)) c)) := by
    intro i
    by_cases hi : i = k
    · exact Eventually.of_forall fun _ h => absurd hi h
    · obtain ⟨r, l, -, hev⟩ := local_side (ht i) (hoff i hi)
      filter_upwards [hev, (closed_side v i).isOpen_compl.mem_nhds (hoff i hi)] with z h1 h2 _
      exact ⟨h2, fun h3 => by rw [h1.1 h3.ge, hev.self_of_nhds.1 le_rfl]⟩
  have all := eventually_all.2 other
  obtain ⟨s, ⟨hs1, hs2⟩, hs0⟩ := ((dir_mem isOpen_interior (mem_interior_iff_mem_nhds.2 all) e).and
    (dir_mem isOpen_interior (mem_interior_iff_mem_nhds.2 all) (-e)) |>.and self_mem_nhdsWithin).exists
  have hs0 : 0 < s := hs0
  have hs1 := interior_subset hs1
  have hs2 := interior_subset hs2
  rw [smul_neg, ← neg_smul] at hs2
  have off : ∀ u : ℝ, u ≠ 0 → c + u • e ∉ side v k := by
    intro u hu hm
    have := congrArg Prod.snd (unique_on_side (ht k) hcs hm (le u))
    simp [e] at this; exact hu this
  have offP : ∀ u : ℝ, u ≠ 0 → (∀ i, i ≠ k → c + u • e ∉ side v i) → c + u • e ∉ poly v := by
    intro u hu h1 h2
    obtain ⟨i, hi⟩ := mem_iUnion.1 h2
    by_cases h0 : i = k
    · subst h0; exact off u hu hi
    · exact h1 i h0 hi
  have up : ¬ Over t (v k) (v (k + 1)) (c + s • e) := by
    rintro ⟨-, -, w, hw, e1, e2⟩
    rw [unique_on_side (ht k) hcs hw (e1.trans (le s))] at e2
    simp [e] at e2; linarith
  have down : Over t (v k) (v (k + 1)) (c + (-s) • e) := by
    refine ⟨?_, ?_, c, hcs, (le _).symm, ?_⟩
    · rw [le, lc]
      linarith [min_le_left (lev t (v k)) (lev t (v (k + 1))), min_le_right (lev t (v k)) (lev t (v (k + 1)))]
    · rw [le, lc]
      rcases lt_or_gt_of_ne (ht k) with h1 | h1
      · rw [max_eq_right h1.le]; linarith
      · rw [max_eq_left h1.le]; linarith
    · simp [e, hs0]
  refine ⟨c + s • e, c + (-s) • e, offP s hs0.ne' fun i hi => (hs1 i hi).1,
    offP (-s) (by linarith) fun i hi => (hs2 i hi).1, ?_⟩
  rw [N_cast, N_cast, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k), ind_false up, ind_true down]
  have : ∑ i ∈ Finset.univ.erase k, ind (Over t (v i) (v (i + 1)) (c + s • e)) =
      ∑ i ∈ Finset.univ.erase k, ind (Over t (v i) (v (i + 1)) (c + (-s) • e)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.ne_of_mem_erase hi
    rw [(hs1 i hi).2 (le _), (hs2 i hi).2 (le _)]
  rw [this]
  exact (by decide : ∀ x : ZMod 2, 0 + x ≠ 1 + x) _

/-! ### Step 3. The same components along the polygon -/

lemma comp_eq {Q : Set Pt} {x : Pt} {S : Set Pt} (hS : IsPreconnected S) (hd : S ⊆ Qᶜ)
    (hm : (S ∩ connectedComponentIn Qᶜ x).Nonempty) : S ⊆ connectedComponentIn Qᶜ x := by
  obtain ⟨y, hy, hy'⟩ := hm
  rw [connectedComponentIn_eq hy']
  exact hS.subset_connectedComponentIn hy hd

lemma comp_open {Q : Set Pt} (hQ : IsClosed Q) (x : Pt) : IsOpen (connectedComponentIn Qᶜ x) :=
  hQ.isOpen_compl.connectedComponentIn

/-- The boundary of a component lies in the closed set. -/
lemma frontier_comp {Q : Set Pt} (hQ : IsClosed Q) (x : Pt) :
    frontier (connectedComponentIn Qᶜ x) ⊆ Q := by
  intro y hy
  by_contra hyQ
  rw [(comp_open hQ x).frontier_eq] at hy
  obtain ⟨z, h1, h2⟩ := mem_closure_iff.1 hy.1 _ (comp_open hQ y) (mem_connectedComponentIn hyQ)
  apply hy.2
  rw [connectedComponentIn_eq h2, ← connectedComponentIn_eq h1]
  exact mem_connectedComponentIn hyQ

/-- The components of the plane without the polygon. -/
def comps (v : ZMod n → Pt) : Set (Set Pt) := {C | ∃ x ∈ (poly v)ᶜ, C = connectedComponentIn (poly v)ᶜ x}

/-- The components that have `c` as a boundary point. -/
def K (v : ZMod n → Pt) (c : Pt) : Set (Set Pt) := {C ∈ comps v | c ∈ frontier C}

lemma K_local {v : ZMod n → Pt} (h : IsSimple v) {c : Pt} (hc : c ∈ poly v) :
    ∃ D, IsOpen D ∧ c ∈ D ∧ ∃ S₁ S₂ : Set Pt, S₁.Nonempty ∧ S₂.Nonempty ∧
      ∀ c' ∈ D ∩ poly v, K v c' = {C ∈ comps v | S₁ ⊆ C ∨ S₂ ⊆ C} := by
  obtain ⟨D, -, hD, hcD, S₁, S₂, h1, h2, h3, h4⟩ := twoSided_poly h hc univ univ_mem
  have s1 : S₁ ⊆ (poly v)ᶜ := fun z hz => (h3.symm ▸ Or.inl hz : z ∈ D \ poly v).2
  have s2 : S₂ ⊆ (poly v)ᶜ := fun z hz => (h3.symm ▸ Or.inr hz : z ∈ D \ poly v).2
  refine ⟨D, hD, hcD, S₁, S₂, closure_nonempty_iff.1 ⟨c, (h4 c ⟨hcD, hc⟩).1⟩,
    closure_nonempty_iff.1 ⟨c, (h4 c ⟨hcD, hc⟩).2⟩, ?_⟩
  rintro c' ⟨hc'D, hc'⟩
  ext C
  refine and_congr_right ?_
  rintro ⟨x, hx, rfl⟩
  rw [(comp_open (closed_poly h) x).frontier_eq]
  constructor
  · rintro ⟨hcl, -⟩
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hcl D hD hc'D
    have : z ∈ S₁ ∪ S₂ := h3 ▸ ⟨hz, connectedComponentIn_subset _ _ hz'⟩
    rcases this with hzS | hzS
    · exact Or.inl (comp_eq h1 s1 ⟨z, hzS, hz'⟩)
    · exact Or.inr (comp_eq h2 s2 ⟨z, hzS, hz'⟩)
  · intro hs
    refine ⟨?_, fun hm => connectedComponentIn_subset _ _ hm hc'⟩
    rcases hs with hs | hs
    · exact closure_mono hs (h4 c' ⟨hc'D, hc'⟩).1
    · exact closure_mono hs (h4 c' ⟨hc'D, hc'⟩).2

/-- Step 3, first part: at most two components have `c` as a boundary point. -/
theorem K_le_two {v : ZMod n → Pt} (h : IsSimple v) {c : Pt} (hc : c ∈ poly v) :
    ∃ C₁ C₂, K v c ⊆ {C₁, C₂} := by
  obtain ⟨D, hD, hcD, S₁, S₂, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, hK⟩ := K_local h hc
  refine ⟨connectedComponentIn (poly v)ᶜ x₁, connectedComponentIn (poly v)ᶜ x₂, ?_⟩
  rw [hK c ⟨hcD, hc⟩]
  rintro C ⟨⟨x, hx, rfl⟩, hs | hs⟩
  · exact Or.inl (connectedComponentIn_eq (hs hx₁))
  · exact Or.inr (connectedComponentIn_eq (hs hx₂))

/-- Step 3, second part: `K` is the same for all points of the polygon. -/
theorem K_const {v : ZMod n → Pt} (h : IsSimple v) {c c' : Pt} (hc : c ∈ poly v)
    (hc' : c' ∈ poly v) : K v c = K v c' := by
  refine (poly_preconnected h).induction₂ (fun a b => K v a = K v b) ?_ ?_ ?_ hc hc'
  · intro a ha
    obtain ⟨D, hD, haD, S₁, S₂, -, -, hK⟩ := K_local h ha
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hD.mem_nhds haD), self_mem_nhdsWithin] with b hb hb'
    rw [hK a ⟨haD, ha⟩, hK b ⟨hb, hb'⟩]
  · exact fun a b c _ _ _ h1 h2 => h1.trans h2
  · exact fun a b _ _ h => h.symm

/-! ### Step 4. Every component has the whole polygon as its boundary -/

theorem frontier_eq {v : ZMod n → Pt} (h : IsSimple v) {C : Set Pt} (hC : C ∈ comps v) :
    frontier C = poly v := by
  have hC' := hC
  obtain ⟨x, hx, rfl⟩ := hC
  have hsub := frontier_comp (closed_poly h) x
  refine subset_antisymm hsub fun c hc => ?_
  have ne : (frontier (connectedComponentIn (poly v)ᶜ x)).Nonempty := by
    refine nonempty_frontier_iff.2 ⟨⟨x, mem_connectedComponentIn hx⟩, fun e => ?_⟩
    exact absurd (corner_mem v 0) ((mem_compl_iff _ _).1 (connectedComponentIn_subset _ x (e ▸ mem_univ (v 0))))
  obtain ⟨c₀, hc₀⟩ := ne
  have : connectedComponentIn (poly v)ᶜ x ∈ K v c₀ := ⟨hC', hc₀⟩
  rw [K_const h (hsub hc₀) hc] at this
  exact this.2

theorem comps_le_two {v : ZMod n → Pt} (h : IsSimple v) : ∃ C₁ C₂, comps v ⊆ {C₁, C₂} := by
  obtain ⟨C₁, C₂, hK⟩ := K_le_two h (corner_mem v 0)
  exact ⟨C₁, C₂, fun C hC => hK ⟨hC, by rw [frontier_eq h hC]; exact corner_mem v 0⟩⟩

/-! ### Step 5. Exactly one component is bounded -/

/-- The points outside a large disc form a connected set. -/
lemma far_preconnected (R : ℝ) : IsPreconnected {z : Pt | R < ‖z‖} := by
  have e : {z : Pt | R < ‖z‖} = (({z : Pt | R < z.1} ∪ {z | R < z.2}) ∪ {z | z.1 < -R}) ∪ {z | z.2 < -R} := by
    ext z
    simp only [mem_ofPred_eq, mem_union, Prod.norm_def, lt_max_iff, Real.norm_eq_abs, lt_abs]
    constructor
    · rintro ((h | h) | (h | h))
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr (by linarith))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr (by linarith)
    · rintro (((h | h) | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr (by linarith))
      · exact Or.inr (Or.inr (by linarith))
  have c1 : Convex ℝ {z : Pt | R < z.1} := convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear R
  have c2 : Convex ℝ {z : Pt | R < z.2} := convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear R
  have c3 : Convex ℝ {z : Pt | z.1 < -R} := convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear (-R)
  have c4 : Convex ℝ {z : Pt | z.2 < -R} := convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear (-R)
  rw [e]
  have a : R < R + 1 := by linarith
  have b : -(R + 1) < -R := by linarith
  refine IsPreconnected.union (-(R + 1), -(R + 1)) (Or.inr b) b
    (IsPreconnected.union (-(R + 1), R + 1) (Or.inr a) b
      (IsPreconnected.union (R + 1, R + 1) a a c1.isPreconnected c2.isPreconnected)
      c3.isPreconnected) c4.isPreconnected

lemma not_bounded_far (R : ℝ) : ¬ IsBounded {z : Pt | R < ‖z‖} := by
  intro hb
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  have h0 : ‖((|R| + |M| + 1, 0) : Pt)‖ = |R| + |M| + 1 := by
    simp only [Prod.norm_def, norm_zero, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity), max_eq_left (by positivity)]
  have := hM ((|R| + |M| + 1, 0) : Pt) (by
    simp only [mem_ofPred_eq]; rw [h0]; linarith [le_abs_self R, abs_nonneg M])
  rw [h0] at this; linarith [abs_nonneg R, le_abs_self M]

/-- A connected unbounded set off the polygon lies in every unbounded component. -/
lemma exists_far {v : ZMod n → Pt} (h : IsSimple v) :
    ∃ F : Set Pt, IsPreconnected F ∧ ¬ IsBounded F ∧ F ⊆ (poly v)ᶜ ∧
      ∀ S : Set Pt, ¬ IsBounded S → (F ∩ S).Nonempty := by
  obtain ⟨M, hM⟩ := (compact_poly h).isBounded.exists_norm_le
  refine ⟨{z | |M| < ‖z‖}, far_preconnected |M|, not_bounded_far _,
    fun z hz hz' => ?_, fun S hS => ?_⟩
  · have := hM z hz'
    simp only [mem_ofPred_eq] at hz
    linarith [le_abs_self M]
  · by_contra hne
    apply hS
    refine (Metric.isBounded_closedBall (x := (0 : Pt)) (r := |M|)).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    by_contra! hlt
    exact hne ⟨z, hlt, hz⟩

/-- **top.second-proofs.polygon.proof**: the complement of a simple polygon has exactly two
components, `inside v` and `outside v`; the first is bounded, the second is not, and the polygon is
the boundary of each. -/
theorem polygon {v : ZMod n → Pt} (h : IsSimple v) :
    {C | ∃ x ∈ (poly v)ᶜ, C = connectedComponentIn (poly v)ᶜ x} = {inside v, outside v} ∧
      inside v ≠ outside v ∧ IsBounded (inside v) ∧ ¬ IsBounded (outside v) ∧
      frontier (inside v) = poly v ∧ frontier (outside v) = poly v := by
  have := h.neZero
  -- at least two components
  obtain ⟨t, ht⟩ := exists_shear h
  obtain ⟨x, y, hx, hy, hxy⟩ := two_parities h ht
  have hne : connectedComponentIn (poly v)ᶜ x ≠ connectedComponentIn (poly v)ᶜ y := by
    intro e
    exact hxy (parity_const ht isPreconnected_connectedComponentIn (connectedComponentIn_subset _ x)
      (mem_connectedComponentIn hx) (e ▸ mem_connectedComponentIn hy))
  -- at most two
  obtain ⟨C₁, C₂, hC⟩ := comps_le_two h
  have hxC := hC ⟨x, hx, rfl⟩
  have hyC := hC ⟨y, hy, rfl⟩
  have two : ∀ z ∉ poly v, connectedComponentIn (poly v)ᶜ z = connectedComponentIn (poly v)ᶜ x ∨
      connectedComponentIn (poly v)ᶜ z = connectedComponentIn (poly v)ᶜ y := by
    intro z hz
    have hzC := hC ⟨z, hz, rfl⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hxC hyC hzC
    rcases hxC with e1 | e1 <;> rcases hyC with e2 | e2 <;> rcases hzC with e3 | e3 <;>
      simp_all
  -- exactly one of them is unbounded
  obtain ⟨F, hF, hFu, hFd, hFm⟩ := exists_far h
  have uniq : ∀ z w, ¬ IsBounded (connectedComponentIn (poly v)ᶜ z) →
      ¬ IsBounded (connectedComponentIn (poly v)ᶜ w) →
      connectedComponentIn (poly v)ᶜ z = connectedComponentIn (poly v)ᶜ w := by
    intro z w hz hw
    have hz' := comp_eq hF hFd (hFm _ hz)
    obtain ⟨a, haF, haw⟩ := hFm _ hw
    rw [connectedComponentIn_eq (hz' haF), connectedComponentIn_eq haw]
  obtain ⟨a, haF⟩ : F.Nonempty := by
    by_contra hn; rw [not_nonempty_iff_eq_empty] at hn; exact hFu (hn ▸ isBounded_empty)
  have hau : ¬ IsBounded (connectedComponentIn (poly v)ᶜ a) := fun hb =>
    hFu (hb.subset (hF.subset_connectedComponentIn haF hFd))
  obtain ⟨p, q, hp, hq, hpq, hpb, hqu, hall⟩ : ∃ p q, p ∉ poly v ∧ q ∉ poly v ∧
      connectedComponentIn (poly v)ᶜ p ≠ connectedComponentIn (poly v)ᶜ q ∧
      IsBounded (connectedComponentIn (poly v)ᶜ p) ∧ ¬ IsBounded (connectedComponentIn (poly v)ᶜ q) ∧
      ∀ z ∉ poly v, connectedComponentIn (poly v)ᶜ z = connectedComponentIn (poly v)ᶜ p ∨
        connectedComponentIn (poly v)ᶜ z = connectedComponentIn (poly v)ᶜ q := by
    rcases two a (hFd haF) with e | e
    · refine ⟨y, x, hy, hx, hne.symm, ?_, e ▸ hau, fun z hz => (two z hz).symm⟩
      by_contra hb; exact hne (uniq x y (e ▸ hau) hb)
    · refine ⟨x, y, hx, hy, hne, ?_, e ▸ hau, two⟩
      by_contra hb; exact hne (uniq x y hb (e ▸ hau))
  have hin : inside v = connectedComponentIn (poly v)ᶜ p := by
    ext z
    constructor
    · rintro ⟨hz, hb⟩
      rcases hall z hz with e | e
      · exact e ▸ mem_connectedComponentIn hz
      · exact absurd (e ▸ hb) hqu
    · intro hz
      exact ⟨connectedComponentIn_subset _ _ hz, connectedComponentIn_eq hz ▸ hpb⟩
  have hout : outside v = connectedComponentIn (poly v)ᶜ q := by
    ext z
    constructor
    · rintro ⟨hz, hb⟩
      rcases hall z hz with e | e
      · exact absurd (e ▸ hpb) hb
      · exact e ▸ mem_connectedComponentIn hz
    · intro hz
      exact ⟨connectedComponentIn_subset _ _ hz, connectedComponentIn_eq hz ▸ hqu⟩
  rw [hin, hout]
  refine ⟨?_, hpq, hpb, hqu, frontier_eq h ⟨p, hp, rfl⟩, frontier_eq h ⟨q, hq, rfl⟩⟩
  ext C
  constructor
  · rintro ⟨z, hz, rfl⟩; exact hall z hz
  · rintro (rfl | rfl)
    · exact ⟨p, hp, rfl⟩
    · exact ⟨q, hq, rfl⟩

end Arche.Lessons.SecondProofs.Polygon
