import Arche.Lessons.Rigidity.ConvexPolygon

/-! The changes of sign around the section polygon `Q`, for step 1 of geo.rigidity.convex.proof.
Instead of going round `Q` we use that each corner lies on two sides, that each side has two
corners, and that `Q` is connected. -/

open scoped Classical

noncomputable section
namespace Arche.Lessons.Rigidity.ConvexVertex
open ConvexPolygon

variable {I : Finset E} {r : E → E} {u : D}

/-- Each side has exactly two corners, and lies between them. -/
lemma two_corners (h : Section I r u) {s : Finset E} (hs : IsSide I r s) :
    ∃ x y, x ≠ y ∧ IsCorner I r x ∧ IsCorner I r y ∧ x ∈ s ∧ y ∈ s ∧
      (∀ i ∈ s, IsCorner I r i → i = x ∨ i = y) ∧ ∀ i ∈ s, r i ∈ segment ℝ (r x) (r y) := by
  obtain ⟨c, hc, hle, rfl, hcard⟩ := hs
  have hne : (I.filter fun i => c (r i) = 0).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨z, hz⟩ := id hne
  rw [Finset.mem_filter] at hz
  obtain ⟨b, -, -, -, -, h3⟩ := third hc hz.2 (h.one z hz.1)
  -- `b` is a coordinate on the line `c = 0` of `H`
  have inj : ∀ i ∈ I, ∀ j ∈ I, c (r i) = 0 → c (r j) = 0 → b (r i) = b (r j) → i = j := by
    intro i hi j hj h1 h2 h4
    exact h.inj i hi j hj (sub_eq_zero.1 (h3 _ (by simp [*]) (by simp [h.one, *]) (by simp [*])))
  -- an end of the side is a corner: turn the line a little around it
  have corner : ∀ (b : D) (x : E), x ∈ I → c (r x) = 0 →
      (∀ i ∈ I, c (r i) = 0 → i ≠ x → b (r i) < b (r x)) → IsCorner I r x := by
    intro b x hx hx0 hb
    obtain ⟨ε, hε, hp⟩ := perturb (I.erase x) (fun i => c (r i))
      (fun i => b (r i) - b (r x)) (fun i hi => by
        rw [Finset.mem_erase] at hi
        rcases (hle i hi.2).lt_or_eq with h1 | h1
        · exact .inl h1
        · exact .inr ⟨h1, sub_neg.2 (hb i hi.2 h1 hi.1)⟩)
    refine ⟨hx, c + ε • (b - b (r x) • u), by simp [hx0, h.one x hx], fun j hj hjx => ?_⟩
    have := hp j (Finset.mem_erase.2 ⟨hjx, hj⟩)
    simpa [h.one j hj] using this
  obtain ⟨x, hx, hxm⟩ := Finset.exists_max_image _ (fun i => b (r i)) hne
  obtain ⟨y, hy, hym⟩ := Finset.exists_min_image _ (fun i => b (r i)) hne
  simp only [Finset.mem_filter] at hx hy hxm hym
  have hxy : x ≠ y := by
    rintro rfl
    obtain ⟨w, hw, hwx⟩ := Finset.exists_mem_ne hcard x
    rw [Finset.mem_filter] at hw
    exact hwx (inj w hw.1 x hx.1 hw.2 hx.2 (le_antisymm (hxm w hw) (hym w hw)))
  have seg : ∀ i ∈ I, c (r i) = 0 → r i ∈ segment ℝ (r x) (r y) := by
    intro i hi hi0
    have : b (r i) ∈ segment ℝ (b (r x)) (b (r y)) := by
      rw [segment_symm, segment_eq_Icc (hym x hx)]
      exact ⟨hym i ⟨hi, hi0⟩, hxm i ⟨hi, hi0⟩⟩
    obtain ⟨p, q, hp, hq, hpq, e⟩ := this
    refine ⟨p, q, hp, hq, hpq, sub_eq_zero.1 ?_⟩
    simp only [smul_eq_mul] at e
    apply h3 <;> simp [h.one, *]
  refine ⟨x, y, hxy, corner b x hx.1 hx.2 (fun i hi h1 h2 => ?_),
    corner (-b) y hy.1 hy.2 (fun i hi h1 h2 => ?_), by simp [hx], by simp [hy], ?_, ?_⟩
  · exact lt_of_le_of_ne (hxm i ⟨hi, h1⟩) fun e => h2 (inj i hi x hx.1 h1 hx.2 e)
  · exact neg_lt_neg (lt_of_le_of_ne (hym i ⟨hi, h1⟩) fun e => h2 (inj i hi y hy.1 h1 hy.2 e.symm))
  · -- a point between two others is no corner
    rintro i hi ⟨-, a, ha, ha'⟩
    rw [Finset.mem_filter] at hi
    by_contra hn
    push Not at hn
    obtain ⟨p, q, hp, hq, hpq, e⟩ := seg i hi.1 hi.2
    have h1 := ha' x hx.1 hn.1.symm
    have h2 := ha' y hy.1 hn.2.symm
    rw [← e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at ha
    exact (mean_neg hp hq hpq h1 h2).ne ha
  · intro i hi
    rw [Finset.mem_filter] at hi
    exact seg i hi.1 hi.2

/-- Two sides with two common points, one of them a corner, are equal. -/
lemma side_unique (h : Section I r u) {s s' : Finset E} (hs : IsSide I r s) (hs' : IsSide I r s')
    {x y : E} (hx : IsCorner I r x) (hxy : x ≠ y) (h1 : x ∈ s) (h2 : y ∈ s) (h3 : x ∈ s')
    (h4 : y ∈ s') : s = s' := by
  obtain ⟨s₁, s₂, -, -, -, -, -, h5, h6, -⟩ := two_sides h hx
  rcases h5 s hs h1 with rfl | rfl <;> rcases h5 s' hs' h3 with rfl | rfl
  · rfl
  · exact absurd (h6 y h2 h4).symm hxy
  · exact absurd (h6 y h4 h2).symm hxy
  · rfl

/-- The polygon is connected: what passes along each side passes from each corner to all. -/
lemma connected (h : Section I r u) (C : E → Prop)
    (hC : ∀ s, IsSide I r s → ∀ x ∈ s, ∀ y ∈ s, IsCorner I r x → IsCorner I r y → C x → C y)
    {x y : E} (hx : IsCorner I r x) (hy : IsCorner I r y) (hCx : C x) : C y := by
  obtain ⟨hyI, c, hc0, hc⟩ := id hy
  -- the point with `C` that is highest in the direction of `y`
  obtain ⟨t, ht, htm⟩ := Finset.exists_max_image (I.filter fun i => IsCorner I r i ∧ C i)
    (fun i => c (r i)) ⟨x, by simp [hx, hx.1, hCx]⟩
  simp only [Finset.mem_filter] at ht htm
  by_cases hty : t = y
  · exact hty ▸ ht.2.2
  exfalso
  obtain ⟨s₁, s₂, h1, h2, t1, t2, -, -, -, cone⟩ := two_sides h ht.2.1
  have next : ∀ s, IsSide I r s → t ∈ s → ∃ p ∈ s, p ≠ t ∧ c (r p) ≤ c (r t) := by
    intro s hs hts
    obtain ⟨a, b, hab, ha, hb, has, hbs, -, -⟩ := two_corners h hs
    by_cases hat : a = t
    · exact ⟨b, hbs, fun k => hab (hat.trans k.symm),
        htm b ⟨hb.1, hb, hC s hs t hts b hbs ht.2.1 hb ht.2.2⟩⟩
    · exact ⟨a, has, hat, htm a ⟨ha.1, ha, hC s hs t hts a has ht.2.1 ha ht.2.2⟩⟩
  obtain ⟨p, hp, hpt, lp⟩ := next s₁ h1 t1
  obtain ⟨q, hq, hqt, lq⟩ := next s₂ h2 t2
  have sub : ∀ s, IsSide I r s → ∀ i ∈ s, i ∈ I := by
    rintro s ⟨_, -, -, rfl, -⟩ i hi; exact (Finset.mem_filter.1 hi).1
  have := cone (c - c (r t) • u) (by simp [h.one t ht.1]) p hp hpt q hq hqt
    (by simpa [h.one p (sub _ h1 p hp)] using lp) (by simpa [h.one q (sub _ h2 q hq)] using lq)
    y hyI
  have h4 := hc t ht.1 hty
  simp [h.one y hyI, hc0] at this
  linarith

/-! Points inside a side. -/

/-- `z` lies on the side `s`, strictly between its corners. -/
def Inside (I : Finset E) (r : E → E) (s : Finset E) (z : E) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ IsCorner I r x ∧ IsCorner I r y ∧
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ a • r x + b • r y = z

lemma Inside.one (h : Section I r u) {s : Finset E} {z : E} (hz : Inside I r s z) : u z = 1 := by
  obtain ⟨x, -, y, -, -, hx, hy, a, b, -, -, hab, rfl⟩ := hz
  simp [h.one x hx.1, h.one y hy.1, hab]

/-- A supporting line that contains an inner point of a side contains the side. -/
lemma Inside.unique (h : Section I r u) {s s' : Finset E} {z : E} (hz : Inside I r s z)
    (hs : IsSide I r s) {c : D} (hc : c ≠ 0) (hle : ∀ i ∈ I, c (r i) ≤ 0)
    (hs' : s' = I.filter fun i => c (r i) = 0) (h0 : 0 ≤ c z) : s = s' := by
  obtain ⟨x, hxs, y, hys, hxy, hx, hy, a, b, ha, hb, hab, rfl⟩ := hz
  have h1 := hle x hx.1
  have h2 := hle y hy.1
  simp only [map_add, map_smul, smul_eq_mul] at h0
  have h3 : c (r x) = 0 := by nlinarith [mul_nonneg hb.le (neg_nonneg.2 h2)]
  have h4 : c (r y) = 0 := by nlinarith [mul_nonneg ha.le (neg_nonneg.2 h1)]
  have m1 : x ∈ s' := by simp [hs', hx.1, h3]
  have m2 : y ∈ s' := by simp [hs', hy.1, h4]
  exact side_unique h hs ⟨c, hc, hle, hs', Finset.one_lt_card.2 ⟨x, m1, y, m2, hxy⟩⟩
    hx hxy hxs hys m1 m2

/-- An inner point of a side is not between points of two other sides. -/
lemma Inside.not_between (h : Section I r u) {s s₁ s₂ : Finset E} {z z₁ z₂ : E}
    (hz : Inside I r s z) (h1 : Inside I r s₁ z₁) (h2 : Inside I r s₂ z₂) (hs : IsSide I r s)
    (hs₁ : IsSide I r s₁) (hs₂ : IsSide I r s₂) (n1 : s₁ ≠ s) (n2 : s₂ ≠ s) :
    z ∉ segment ℝ z₁ z₂ := by
  rintro ⟨a, b, ha, hb, hab, e⟩
  obtain ⟨c, hc, hle, hs', -⟩ := id hs
  have k1 : c z₁ < 0 := not_le.1 fun k => n1 (h1.unique h hs₁ hc hle hs' k)
  have k2 : c z₂ < 0 := not_le.1 fun k => n2 (h2.unique h hs₂ hc hle hs' k)
  obtain ⟨x, hxs, y, hys, -, -, -, p, q, -, -, -, rfl⟩ := hz
  rw [hs', Finset.mem_filter] at hxs hys
  have := congrArg c e
  simp only [map_add, map_smul, smul_eq_mul, hxs.2, hys.2, mul_zero, add_zero] at this
  exact (mean_neg ha hb hab k1 k2).ne this

/-- A line of `H` meets at most two sides in inner points. -/
lemma not_three (h : Section I r u) {l : D} (hl : l ≠ 0) {s₁ s₂ s₃ : Finset E} {z₁ z₂ z₃ : E}
    (h1 : Inside I r s₁ z₁) (h2 : Inside I r s₂ z₂) (h3 : Inside I r s₃ z₃) (hs₁ : IsSide I r s₁)
    (hs₂ : IsSide I r s₂) (hs₃ : IsSide I r s₃) (n12 : s₁ ≠ s₂) (n13 : s₁ ≠ s₃) (n23 : s₂ ≠ s₃)
    (l1 : l z₁ = 0) (l2 : l z₂ = 0) (l3 : l z₃ = 0) : False := by
  rcases between hl l1 l2 l3 (h1.one h) (h2.one h) (h3.one h) with k | k | k
  · exact h1.not_between h h2 h3 hs₁ hs₂ hs₃ n12.symm n13.symm k
  · exact h2.not_between h h1 h3 hs₂ hs₁ hs₃ n12 n23.symm k
  · exact h3.not_between h h1 h2 hs₃ hs₁ hs₂ n13 n23 k

/-- A corner is not between other points of the polygon. -/
lemma corner_not_between {x : E} (hx : IsCorner I r x) {z w : E}
    (hz : ∀ c : D, (∀ j ∈ I, j ≠ x → c (r j) < 0) → c (r x) = 0 → c z < 0)
    (hw : ∀ c : D, (∀ j ∈ I, j ≠ x → c (r j) < 0) → c (r x) = 0 → c w < 0) :
    r x ∉ segment ℝ z w := by
  rintro ⟨a, b, ha, hb, hab, e⟩
  obtain ⟨-, c, hc0, hc⟩ := hx
  have := congrArg c e
  have k1 := hz c hc hc0
  have k2 := hw c hc hc0
  simp only [map_add, map_smul, smul_eq_mul, hc0] at this
  exact (mean_neg ha hb hab k1 k2).ne this

lemma Inside.neg {s : Finset E} {z x : E} (hz : Inside I r s z) (c : D)
    (hc : ∀ j ∈ I, j ≠ x → c (r j) < 0) (hx : c (r x) = 0) : c z < 0 := by
  obtain ⟨p, -, q, -, hpq, hp, hq, a, b, ha, hb, -, rfl⟩ := hz
  have le : ∀ i, IsCorner I r i → c (r i) ≤ 0 := fun i hi => by
    by_cases k : i = x
    · rw [k, hx]
    · exact (hc i hi.1 k).le
  simp only [map_add, map_smul, smul_eq_mul]
  by_cases k : p = x
  · have := hc q hq.1 fun k' => hpq (k.trans k'.symm)
    nlinarith [mul_pos hb (neg_pos.2 this), mul_nonneg ha.le (neg_nonneg.2 (le p hp))]
  · have := hc p hp.1 k
    nlinarith [mul_pos ha (neg_pos.2 this), mul_nonneg hb.le (neg_nonneg.2 (le q hq))]

/-- Three different corners are not on a line. -/
lemma not_three_corners (h : Section I r u) {x y z : E} (hx : IsCorner I r x)
    (hy : IsCorner I r y) (hz : IsCorner I r z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {l : D}
    (l1 : l (r x) = 0) (l2 : l (r y) = 0) (l3 : l (r z) = 0) : l = 0 := by
  by_contra hl
  rcases between hl l1 l2 l3 (h.one x hx.1) (h.one y hy.1) (h.one z hz.1) with k | k | k
  · exact corner_not_between hx (fun c hc _ => hc y hy.1 hxy.symm)
      (fun c hc _ => hc z hz.1 hxz.symm) k
  · exact corner_not_between hy (fun c hc _ => hc x hx.1 hxy) (fun c hc _ => hc z hz.1 hyz.symm) k
  · exact corner_not_between hz (fun c hc _ => hc x hx.1 hxz) (fun c hc _ => hc y hy.1 hyz) k

/-- A line through inner points of two sides contains no corner. -/
lemma no_corner (h : Section I r u) {l : D} (hl : l ≠ 0) {s₁ s₂ : Finset E} {z₁ z₂ x : E}
    (h1 : Inside I r s₁ z₁) (h2 : Inside I r s₂ z₂) (hs₁ : IsSide I r s₁) (hs₂ : IsSide I r s₂)
    (n12 : s₁ ≠ s₂) (l1 : l z₁ = 0) (l2 : l z₂ = 0) (hx : IsCorner I r x) : l (r x) ≠ 0 := by
  intro l0
  -- the case of an inner point between a corner and the other inner point
  have mid : ∀ {s s' : Finset E} {z z' : E}, Inside I r s z → Inside I r s' z' → IsSide I r s →
      IsSide I r s' → s' ≠ s → l z = 0 → l z' = 0 → z ∉ segment ℝ (r x) z' := by
    rintro s s' z z' hz hz' hs hs' n lz lz' ⟨a, b, ha, hb, hab, e⟩
    obtain ⟨c, hc, hle, e', -⟩ := id hs
    have k : c z' < 0 := not_le.1 fun k => n (hz'.unique h hs' hc hle e' k)
    obtain ⟨p, hps, q, hqs, hpq, hp, hq, α, β, hα, hβ, hαβ, rfl⟩ := id hz
    have hps' := hps; have hqs' := hqs
    rw [e', Finset.mem_filter] at hps' hqs'
    have e2 := congrArg c e
    simp only [map_add, map_smul, smul_eq_mul, hps'.2, hqs'.2, mul_zero, add_zero] at e2
    have hcx : c (r x) = 0 := by
      have h5 := hle x hx.1
      have hb0 : b = 0 := by
        nlinarith [mul_nonneg ha (neg_nonneg.2 h5), mul_nonneg hb (neg_nonneg.2 k.le)]
      have ha1 : a = 1 := by linarith
      simpa [hb0, ha1] using e2
    -- so `x` is a corner of `s`, and the line contains both corners of `s`
    have hxs : x ∈ s := by simp [e', hx.1, hcx]
    obtain ⟨p', q', -, -, -, -, -, only, -⟩ := two_corners h hs
    have hxpq : x = p ∨ x = q := by
      rcases only x hxs hx with rfl | rfl <;> rcases only p hps hp with rfl | rfl <;>
        rcases only q hqs hq with rfl | rfl <;> simp_all
    simp only [map_add, map_smul, smul_eq_mul] at lz
    have hlp : l (r p) = 0 ∧ l (r q) = 0 := by
      rcases hxpq with rfl | rfl
      · exact ⟨l0, by simpa [l0, hβ.ne'] using lz⟩
      · exact ⟨by simpa [l0, hα.ne'] using lz, l0⟩
    rcases between hl hlp.1 hlp.2 lz' (h.one p hp.1) (h.one q hq.1) (hz'.one h) with m | m | m
    · exact corner_not_between hp (fun c hc _ => hc q hq.1 hpq.symm) (fun c => hz'.neg c) m
    · exact corner_not_between hq (fun c hc _ => hc p hp.1 hpq) (fun c => hz'.neg c) m
    · obtain ⟨a', b', -, -, -, rfl⟩ := m
      simp [hps'.2, hqs'.2] at k
  rcases between hl l0 l1 l2 (h.one x hx.1) (h1.one h) (h2.one h) with k | k | k
  · exact corner_not_between hx (fun c => h1.neg c) (fun c => h2.neg c) k
  · exact mid h1 h2 hs₁ hs₂ n12.symm l1 l2 k
  · exact mid h2 h1 hs₂ hs₁ n12 l2 l1 k

end Arche.Lessons.Rigidity.ConvexVertex
