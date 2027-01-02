import Arche.Lessons.Next.N10Incidence.TrianglesBoundary

/-! Steps 4 and 5 of `geo.incidence.triangles.proof`: which triangles share a side, and the number
of the sides. A side is taken with a direction, so that its triangle lies on the left; a side of
two triangles then occurs in both directions. -/

namespace Arche.Lessons.Next.N10Incidence.TrianglesSides

open Set Filter Topology SharedA TrianglesBoundary

variable {S : Finset ℂ} {D : Finset (Finset ℂ)}

open scoped Classical in
/-- The three sides of a triangle, each directed with the triangle on its left. -/
noncomputable def edg (T : Finset ℂ) : Finset (ℂ × ℂ) :=
  (T ×ˢ T).filter fun e => ∃ c ∈ T, 0 < ori e.1 e.2 c

lemma mem_edg {T : Finset ℂ} {a b : ℂ} :
    (a, b) ∈ edg T ↔ a ∈ T ∧ b ∈ T ∧ ∃ c ∈ T, 0 < ori a b c := by
  simp [edg, and_assoc]

lemma edg_eq {a b c : ℂ} (h : 0 < ori a b c) : edg {a, b, c} = {(a, b), (b, c), (c, a)} := by
  have h1 := ori_cyc a b c
  have h2 := ori_cyc' a b c
  have h3 : ori b a c = - ori a b c := ori_swap _ _ _
  have h4 : ori c b a = - ori a b c := by coords; ring
  have h5 : ori a c b = - ori a b c := by coords; ring
  ext ⟨x, y⟩
  rw [mem_edg]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hx, hy, z, hz, hp⟩
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
        | exact Or.inl ⟨rfl, rfl⟩
        | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        | exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        | (exfalso; rcases hz with rfl | rfl | rfl <;>
            first | linarith | simp at hp)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by simp, by simp, c, by simp, h⟩
    · exact ⟨by simp, by simp, a, by simp, by linarith⟩
    · exact ⟨by simp, by simp, b, by simp, by linarith⟩

lemma edg_card {T : Finset ℂ} (hT : IsTri T) : (edg T).card = 3 := by
  obtain ⟨a, b, c, rfl, h⟩ := hT.orient
  obtain ⟨n1, n2, n3⟩ := ne_of_ori h
  rw [edg_eq h, Finset.card_eq_three]
  exact ⟨_, _, _, by simp [n1], by simp [n3.symm], by simp [n2], rfl⟩

lemma edg_orient {T : Finset ℂ} (hT : IsTri T) {a b : ℂ} (h : (a, b) ∈ edg T) :
    ∃ c, T = {a, b, c} ∧ 0 < ori a b c := by
  obtain ⟨x, y, z, rfl, h0⟩ := hT.orient
  rw [edg_eq h0] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨z, rfl, h0⟩
  · exact ⟨x, rot _ _ _, by rwa [ori_cyc]⟩
  · exact ⟨y, (rot _ _ _).symm, by rwa [ori_cyc']⟩

/-- No side contains a point of `S` apart from its ends. -/
lemma gap (hD : IsDivision S D) {a b c : ℂ} (hT : {a, b, c} ∈ D) (h : 0 < ori a b c) (t : ℝ)
    (ht : 0 < t) (ht1 : t < 1) : a + t • (b - a) ∉ S := by
  intro hS
  have hmem : a + t • (b - a) ∈ hull {a, b, c} := by
    have := convex_convexHull ℝ (({a, b, c} : Finset ℂ) : Set ℂ) (mem_hull (x := a) (by simp))
      (mem_hull (x := b) (by simp)) (sub_nonneg.2 ht1.le) ht.le (by ring)
    convert this using 1; module
  have h1 := hD.empty _ hT _ hS hmem
  have hab := sub_ne_zero.2 (ne_of_ori h).1.symm
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1
  rcases h1 with h1 | h1 | h1
  · have : t • (b - a) = 0 := by simpa using h1
    rcases smul_eq_zero.1 this with h2 | h2
    · exact ht.ne' h2
    · exact hab h2
  · have : (t - 1) • (b - a) = 0 := by
      have h2 : a + t • (b - a) - b = 0 := sub_eq_zero.2 h1
      rw [← h2]; module
    rcases smul_eq_zero.1 this with h2 | h2
    · linarith
    · exact hab h2
  · rw [← h1] at h
    have : ori a b (a + t • (b - a)) = 0 := by coords; ring
    linarith

/-- A point of a triangle that is no corner and no inner point lies inside a side. -/
lemma side_of {T : Finset ℂ} (hT : IsTri T) {M : ℂ} (hM : M ∈ hull T) (h1 : M ∉ T)
    (h2 : M ∉ interior (hull T)) : ∃ a b c, T = {a, b, c} ∧ 0 < ori a b c ∧
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ M = a + r • (b - a) := by
  have key : ∀ {a b c : ℂ}, 0 < ori a b c → 0 ≤ ori b c M → 0 ≤ ori c a M → ori a b M = 0 →
      M ≠ a → M ≠ b → ∃ r : ℝ, 0 < r ∧ r < 1 ∧ M = a + r • (b - a) := by
    intro a b c h m2 m3 h0 na nb
    have hs := ori_sum a b c M
    have hw := weights h.ne' M
    have e1 : ori b c M / ori a b c = 1 - ori c a M / ori a b c := by field_simp; linarith
    rw [e1, h0, zero_div, zero_smul, add_zero] at hw
    have hr0 : 0 ≤ ori c a M / ori a b c := by positivity
    have hr1 : 0 ≤ ori b c M / ori a b c := by positivity
    rw [e1] at hr1
    refine ⟨ori c a M / ori a b c, lt_of_le_of_ne hr0 fun h => ?_, ?_, ?_⟩
    · rw [← h] at hw; exact na (by simpa using hw)
    · refine lt_of_le_of_ne (by linarith) fun h => ?_
      rw [h] at hw; exact nb (by simpa using hw)
    · conv_lhs => rw [hw]
      module
  obtain ⟨a, b, c, rfl, h⟩ := hT.orient
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1
  simp only [hull, coe3] at hM h2
  obtain ⟨m1, m2, m3⟩ := (mem_tri h M).1 hM
  have e1 := ori_cyc a b c
  have e2 := ori_cyc' a b c
  rcases m1.eq_or_lt with z1 | p1
  · exact ⟨a, b, c, rfl, h, key h m2 m3 z1.symm h1.1 h1.2.1⟩
  rcases m2.eq_or_lt with z2 | p2
  · exact ⟨b, c, a, rot _ _ _, by rwa [e1],
      key (by rwa [e1]) m3 m1 z2.symm h1.2.1 h1.2.2⟩
  rcases m3.eq_or_lt with z3 | p3
  · exact ⟨c, a, b, (rot _ _ _).symm, by rwa [e2],
      key (by rwa [e2]) m1 m2 z3.symm h1.2.2 h1.1⟩
  · exact absurd (mem_int p1 p2 p3) h2

/-- Near a point inside a side a triangle is a half disc. -/
lemma half_disc {a b c v : ℂ} (h : 0 < ori a b c) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hv : 0 < cr (b - a) v) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, a + r • (b - a) + t • v ∈ interior (hull {a, b, c}) := by
  have e1 : ori a b (a + r • (b - a)) = 0 := by coords; ring
  have e2 : ori b c (a + r • (b - a)) = (1 - r) * ori a b c := by coords; ring
  have e3 : ori c a (a + r • (b - a)) = r * ori a b c := by coords; ring
  filter_upwards [pos_step (Or.inr ⟨e1, hv⟩),
    pos_step (v := v) (Or.inl (e2 ▸ mul_pos (sub_pos.2 hr1) h)),
    pos_step (v := v) (Or.inl (e3 ▸ mul_pos hr h))] with t h1 h2 h3
  simp only [hull, coe3]
  exact mem_int h1 h2 h3

/-- A directed side belongs to one triangle. -/
lemma edg_unique (hD : IsDivision S D) {T T' : Finset ℂ} (hT : T ∈ D) (hT' : T' ∈ D) {a b : ℂ}
    (h : (a, b) ∈ edg T) (h' : (a, b) ∈ edg T') : T = T' := by
  by_contra hne
  obtain ⟨c, rfl, h0⟩ := edg_orient (hD.corners T hT).2 h
  obtain ⟨c', rfl, h0'⟩ := edg_orient (hD.corners T' hT').2 h'
  have hv := cr_I_pos (sub_ne_zero.2 (ne_of_ori h0).1.symm)
  obtain ⟨t, h1, h2⟩ := ((half_disc h0 one_half_pos one_half_lt_one hv).and
    (half_disc h0' one_half_pos one_half_lt_one hv)).exists
  exact Set.disjoint_left.1 (hD.disj _ hT _ hT' hne) h1 h2

/-- Two directions without a common left side are opposite. -/
lemma opposite_dir {u u' : ℂ} (hu : u ≠ 0) (hu' : u' ≠ 0)
    (h : ∀ v, ¬ (0 < cr u v ∧ 0 < cr u' v)) : ∃ s : ℝ, 0 < s ∧ u' = -s • u := by
  have h0 : cr u u' = 0 := by
    by_contra hne
    refine h (-cr u u' • u + cr u u' • u') ⟨?_, ?_⟩
    · have : cr u (-cr u u' • u + cr u u' • u') = cr u u' ^ 2 := by coords; ring
      rw [this]; positivity
    · have : cr u' (-cr u u' • u + cr u u' • u') = cr u u' ^ 2 := by coords; ring
      rw [this]; positivity
  obtain ⟨t, ht⟩ := exists_smul hu h0
  refine ⟨-t, ?_, by rw [ht, neg_neg]⟩
  by_contra hc
  rcases (show 0 ≤ t by linarith).eq_or_lt with h1 | h1
  · rw [← h1, zero_smul] at ht; exact hu' ht
  · refine h (Complex.I * u) ⟨cr_I_pos hu, ?_⟩
    have : cr u' (Complex.I * u) = t * cr u (Complex.I * u) := by rw [ht]; simp [cr]; ring
    rw [this]; exact mul_pos h1 (cr_I_pos hu)

/-- If `S` has points on both sides of a side, there is a triangle on the other side too, and it
has the same side. -/
lemma opposite (hD : IsDivision S D) {a b c : ℂ} (hT : {a, b, c} ∈ D) (h : 0 < ori a b c)
    {x : ℂ} (hx : x ∈ S) (hx0 : ori a b x < 0) : ∃ T' ∈ D, (b, a) ∈ edg T' := by
  have hTS := (hD.corners _ hT).1
  have ha : a ∈ S := hTS (by simp)
  have hb : b ∈ S := hTS (by simp)
  have hab := sub_ne_zero.2 (ne_of_ori h).1.symm
  set M := a + (1 / 2 : ℝ) • (b - a) with hM
  have hMS : M ∉ S := gap hD hT h _ one_half_pos one_half_lt_one
  have hMh : M ∈ hull S := by
    have := convex_convexHull ℝ (S : Set ℂ) (mem_hull ha) (mem_hull hb)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    convert this using 1; rw [hM]; module
  obtain ⟨T', hT', hMT', t, ht, htT'⟩ := hD.enter (y := x - M) hMh one_pos
    (by rw [one_smul, add_sub_cancel]; exact mem_hull hx)
  have hne : ({a, b, c} : Finset ℂ) ≠ T' := by
    rintro rfl
    simp only [hull, coe3] at htT'
    have h1 := ((mem_tri h _).1 htT').1
    have h2 : ori a b (M + t • (x - M)) = t * ori a b x := by rw [hM]; coords; ring
    rw [h2] at h1
    nlinarith [mul_pos_of_neg_of_neg hx0 (neg_lt_zero.2 ht)]
  have hdis := Set.disjoint_left.1 (hD.disj _ hT _ hT' hne)
  have hMi : M ∉ interior (hull T') := by
    intro hi
    rw [← interior_interior] at hi
    obtain ⟨s, h1, h2⟩ := ((half_disc h one_half_pos one_half_lt_one (cr_I_pos hab)).and
      (int_step hi _)).exists
    exact hdis h1 h2
  have hT'S := (hD.corners _ hT').1
  obtain ⟨a', b', c', rfl, h', r, hr, hr1, hMr⟩ :=
    side_of (hD.corners _ hT').2 hMT' (fun h => hMS (hT'S h)) hMi
  have hab' := sub_ne_zero.2 (ne_of_ori h').1.symm
  obtain ⟨s, hs, hop⟩ := opposite_dir hab hab' (by
    rintro v ⟨h1, h2⟩
    have k1 := half_disc h one_half_pos one_half_lt_one h1
    have k2 := half_disc h' hr hr1 h2
    rw [← hM] at k1
    rw [← hMr] at k2
    obtain ⟨t, h3, h4⟩ := (k1.and k2).exists
    exact hdis h3 h4)
  have e1 : a' = a + (1 / 2 + r * s) • (b - a) := by
    have : a' = M - r • (b' - a') := by rw [hMr]; ring
    rw [this, hop, hM]; module
  have e2 : b' = a + (1 / 2 - (1 - r) * s) • (b - a) := by
    have : b' = a' + (b' - a') := by ring
    rw [this, hop, e1]; module
  have hg := gap hD hT' h'
  obtain ⟨q1, q2⟩ := seg_eq ha hb (hT'S (by simp)) (hT'S (by simp)) e2 e1
    one_half_pos one_half_lt_one (by nlinarith [mul_pos (sub_pos.2 hr1) hs])
    (by nlinarith [mul_pos hr hs]) (gap hD hT h) (by
      intro t ht ht1
      have := hg (1 - t) (by linarith) (by linarith)
      convert this using 2; module)
  subst q1 q2
  exact ⟨_, hT', by rw [edg_eq h']; simp⟩

/-- The directed sides on the boundary are the segments between neighbours. -/
lemma bdry_iff (hS : ¬ Collinear ℝ (S : Set ℂ)) (hD : IsDivision S D) (p q : ℂ) :
    (∃ T ∈ D, (p, q) ∈ edg T) ∧ (∀ x ∈ S, 0 ≤ ori p q x) ↔ IsNext S p q := by
  constructor
  · rintro ⟨⟨T, hT, he⟩, hl⟩
    obtain ⟨c, rfl, h⟩ := edg_orient (hD.corners T hT).2 he
    exact ⟨(hD.corners _ hT).1 (by simp), (hD.corners _ hT).1 (by simp), (ne_of_ori h).1, hl,
      gap hD hT h⟩
  · intro hn
    refine ⟨?_, hn.left⟩
    set M := p + (1 / 2 : ℝ) • (q - p) with hM
    have hMh : M ∈ hull S := by
      have := convex_convexHull ℝ (S : Set ℂ) (mem_hull hn.fst) (mem_hull hn.snd)
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      convert this using 1; rw [hM]; module
    obtain ⟨T, hT, hMT, -⟩ := hD.enter (y := 0) hMh one_pos (by simpa using hMh)
    have hTS := (hD.corners _ hT).1
    have h0 : ori p q M = 0 := by rw [hM]; coords; ring
    have hMi : M ∉ interior (hull T) := fun hi => by
      have := int_left hn.ne (fun x hx => hull_left hn.left x (hD.sub hT hx)) hi
      linarith
    have hMS : M ∉ S := hn.gap _ one_half_pos one_half_lt_one
    obtain ⟨a, b, c, rfl, h, r, hr, hr1, hMr⟩ :=
      side_of (hD.corners _ hT).2 hMT (fun h => hMS (hTS h)) hMi
    have ha : a ∈ S := hTS (by simp)
    have hb : b ∈ S := hTS (by simp)
    have hc : c ∈ S := hTS (by simp)
    have hz : (1 - r) * ori p q a + r * ori p q b = 0 := by
      rw [← h0, hMr]; coords; ring
    have a1 := hn.left a ha
    have a2 := hn.left b hb
    have b1 : ori p q a = 0 := by nlinarith [mul_nonneg hr.le a2]
    have b2 : ori p q b = 0 := by nlinarith [mul_nonneg (sub_nonneg.2 hr1.le) a1]
    have hU := sub_ne_zero.2 hn.ne.symm
    obtain ⟨α, hα⟩ := exists_smul hU b1
    obtain ⟨β, hβ⟩ := exists_smul hU b2
    have hl : ∀ x, ori a b x = (β - α) * ori p q x := by
      intro x
      have hα' : a = p + α • (q - p) := by rw [← hα]; ring
      have hβ' : b = p + β • (q - p) := by rw [← hβ]; ring
      rw [hα', hβ']; coords; ring
    have hαβ : 0 < β - α := by
      have := hn.left c hc
      rw [hl] at h
      by_contra hc; nlinarith [not_lt.1 hc]
    have hn' : IsNext S a b := ⟨ha, hb, (ne_of_ori h).1,
      fun x hx => by rw [hl]; exact mul_nonneg hαβ.le (hn.left x hx), gap hD hT h⟩
    obtain ⟨rfl, rfl⟩ := next_eq hS hn hn' one_half_pos one_half_lt_one hr hr1 hMr
    exact ⟨_, hT, by rw [edg_eq h]; simp⟩

/-- The sides of the triangles, as segments. -/
def sides (D : Finset (Finset ℂ)) : Set (Set ℂ) :=
  {s | ∃ T ∈ D, ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ s = segment ℝ a b}

/-- A segment has two ends. -/
lemma segment_inj {a b c d : ℂ} (hab : a ≠ b) (h : segment ℝ a b = segment ℝ c d) :
    (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  have hU := sub_ne_zero.2 hab.symm
  have hc : c ∈ segment ℝ a b := h ▸ left_mem_segment ℝ c d
  have hd : d ∈ segment ℝ a b := h ▸ right_mem_segment ℝ c d
  have ha : a ∈ segment ℝ c d := h ▸ left_mem_segment ℝ a b
  have hb : b ∈ segment ℝ c d := h ▸ right_mem_segment ℝ a b
  rw [segment_eq_image'] at hc hd ha hb
  obtain ⟨s, ⟨s0, s1⟩, rfl⟩ := hc
  obtain ⟨t, ⟨t0, t1⟩, rfl⟩ := hd
  obtain ⟨σ, ⟨σ0, σ1⟩, hσ⟩ := ha
  obtain ⟨τ, ⟨τ0, τ1⟩, hτ⟩ := hb
  have e1 : (1 - σ) * s + σ * t = 0 := by
    have : ((1 - σ) * s + σ * t) • (b - a) = 0 := by
      rw [← sub_eq_zero.2 hσ]; module
    exact (smul_eq_zero.1 this).resolve_right hU
  have e2 : (1 - τ) * s + τ * t = 1 := by
    have : ((1 - τ) * s + τ * t - 1) • (b - a) = 0 := by
      rw [← sub_eq_zero.2 hτ]; module
    linarith [(smul_eq_zero.1 this).resolve_right hU]
  rcases le_total s t with hst | hst
  · have h1 : s = 0 := by nlinarith [mul_nonneg σ0 (sub_nonneg.2 hst)]
    have h2 : t = 1 := by nlinarith [mul_nonneg (sub_nonneg.2 τ1) (sub_nonneg.2 hst)]
    left; rw [h1, h2]; simp
  · have h1 : t = 0 := by nlinarith [mul_nonneg (sub_nonneg.2 σ1) (sub_nonneg.2 hst)]
    have h2 : s = 1 := by nlinarith [mul_nonneg τ0 (sub_nonneg.2 hst)]
    right; rw [h1, h2]; simp

open scoped Classical in
/-- Pairs of a triangle and a side: each side counts twice, except the `h` on the boundary. -/
theorem count_pairs (hS : ¬ Collinear ℝ (S : Set ℂ)) (hD : IsDivision S D) :
    2 * (sides D).ncard = 3 * D.card + (S.filter (· ∈ frontier (hull S))).card := by
  set E := D.biUnion edg with hE
  have memE : ∀ a b, (a, b) ∈ E ↔ ∃ T ∈ D, (a, b) ∈ edg T := by
    intro a b; simp [hE]
  have hEc : E.card = 3 * D.card := by
    rw [hE, Finset.card_biUnion, Finset.sum_congr rfl fun T hT => edg_card (hD.corners T hT).2]
    · simp [mul_comm]
    · intro T hT T' hT' hne
      refine Finset.disjoint_left.2 ?_
      rintro ⟨a, b⟩ h h'
      exact hne (edg_unique hD hT hT' h h')
  -- the sides that occur in one direction only
  set B := E.filter fun e => e.swap ∉ E with hB
  have memB : ∀ a b, (a, b) ∈ B ↔ IsNext S a b := by
    intro a b
    rw [← bdry_iff hS hD, hB, Finset.mem_filter, memE, Prod.swap_prod_mk, memE]
    refine and_congr_right ?_
    rintro ⟨T, hT, he⟩
    obtain ⟨c, rfl, h⟩ := edg_orient (hD.corners T hT).2 he
    constructor
    · intro hno x hx
      by_contra hc
      exact hno (opposite hD hT h hx (not_le.1 hc))
    · rintro hl ⟨T', hT', he'⟩
      obtain ⟨c', rfl, h'⟩ := edg_orient (hD.corners T' hT').2 he'
      have := hl c' ((hD.corners _ hT').1 (by simp))
      rw [ori_swap] at h'
      linarith
  have hBc : B.card = (S.filter (· ∈ frontier (hull S))).card := by
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      have hn := (memB a b).1 h
      rw [Finset.mem_filter, (hull_closed S).frontier_eq]
      exact ⟨hn.fst, mem_hull hn.fst, notMem_int hn⟩
    · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' e
      simp only at e
      subst e
      rw [next_unique hS ((memB _ _).1 h) ((memB _ _).1 h')]
    · intro p hp
      rw [Finset.mem_filter, (hull_closed S).frontier_eq] at hp
      obtain ⟨q, hq⟩ := exists_next hS hp.1 hp.2.2
      exact ⟨(p, q), (memB p q).2 hq, rfl⟩
  -- all sides in both directions
  set A := E ∪ B.image Prod.swap with hA
  have hAc : A.card = 3 * D.card + (S.filter (· ∈ frontier (hull S))).card := by
    rw [hA, Finset.card_union_of_disjoint, hEc, Finset.card_image_of_injective _ Prod.swap_injective,
      hBc]
    rw [Finset.disjoint_left]
    rintro e he h
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h
    exact (Finset.mem_filter.1 hf).2 he
  have memA : ∀ a b, (a, b) ∈ A ↔ (a, b) ∈ E ∨ (b, a) ∈ E := by
    intro a b
    simp only [hA, Finset.mem_union, Finset.mem_image, hB, Finset.mem_filter, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro (h | ⟨x, y, ⟨h, -⟩, rfl, rfl⟩)
      exacts [Or.inl h, Or.inr h]
    · rintro (h | h)
      · exact Or.inl h
      · by_cases h' : (a, b) ∈ E
        · exact Or.inl h'
        · exact Or.inr ⟨b, a, ⟨h, h'⟩, rfl, rfl⟩
  have neA : ∀ a b, (a, b) ∈ A → a ≠ b := by
    intro a b h
    rcases (memA a b).1 h with h | h <;> obtain ⟨T, hT, he⟩ := (memE _ _).1 h <;>
      obtain ⟨-, -, c, -, h0⟩ := mem_edg.1 he
    exacts [(ne_of_ori h0).1, (ne_of_ori h0).1.symm]
  let f : ℂ × ℂ → Set ℂ := fun e => segment ℝ e.1 e.2
  have hsides : sides D = (A.image f : Finset (Set ℂ)) := by
    ext s
    simp only [sides, mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, Prod.exists]
    constructor
    · rintro ⟨T, hT, a, ha, b, hb, hab, rfl⟩
      refine ⟨a, b, (memA a b).2 ?_, rfl⟩
      rw [memE, memE]
      obtain ⟨c, hc, h0⟩ : ∃ c ∈ T, ori a b c ≠ 0 := exists_off (hD.corners T hT).2.2 hab
      rcases lt_or_gt_of_ne h0 with h | h
      · exact Or.inr ⟨T, hT, mem_edg.2 ⟨hb, ha, c, hc, by rw [ori_swap]; linarith⟩⟩
      · exact Or.inl ⟨T, hT, mem_edg.2 ⟨ha, hb, c, hc, h⟩⟩
    · rintro ⟨a, b, h, rfl⟩
      have hne := neA a b h
      rcases (memA a b).1 h with h | h <;> obtain ⟨T, hT, he⟩ := (memE _ _).1 h <;>
        obtain ⟨h1, h2, -⟩ := mem_edg.1 he
      exacts [⟨T, hT, a, h1, b, h2, hne, rfl⟩, ⟨T, hT, a, h2, b, h1, hne, rfl⟩]
  have hfib : ∀ s ∈ A.image f, (A.filter fun e => f e = s).card = 2 := by
    intro s hs
    obtain ⟨⟨a, b⟩, h, rfl⟩ := Finset.mem_image.1 hs
    have hne := neA a b h
    have : (A.filter fun e => f e = f (a, b)) = {(a, b), (b, a)} := by
      ext ⟨c, d⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨-, h1⟩
        exact segment_inj hne h1.symm
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨h, rfl⟩
        · exact ⟨(memA _ _).2 ((memA _ _).1 h).symm, segment_symm ℝ _ _⟩
    rw [this, Finset.card_pair]
    simp [hne]
  rw [hsides, Set.ncard_coe_finset, ← hAc, Finset.card_eq_sum_card_image f A,
    Finset.sum_congr rfl hfib]
  simp [mul_comm]

end Arche.Lessons.Next.N10Incidence.TrianglesSides
