import Arche.Lessons.Rigidity.ConvexVertex

/-! Step 1 of geo.rigidity.convex.proof in the plane `H`: the number of changes of sign around
the polygon `Q` is even, and if it is `0` or `2` a line separates the two signs. -/

open scoped Classical

noncomputable section
namespace Arche.Lessons.Rigidity.ConvexSigns
open ConvexPolygon ConvexVertex

/-- Numbers `0`, `1`, `2` are added by counting the ones and the twos. -/
lemma sum_le_two {α : Type*} (A : Finset α) (g : α → ℕ) (hg : ∀ a ∈ A, g a ≤ 2) :
    ∑ a ∈ A, g a = (A.filter fun a => g a = 1).card + 2 * (A.filter fun a => g a = 2).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  have := hg a ha
  interval_cases g a <;> rfl

/-- The corners, the sides, and the corners of a side with the sign `+`. -/
def corners (I : Finset E) (r : E → E) : Finset E := I.filter (IsCorner I r)
def sides (I : Finset E) (r : E → E) : Finset (Finset E) := I.powerset.filter (IsSide I r)
def plus (I : Finset E) (r : E → E) (σ : E → Prop) (s : Finset E) : Finset E :=
  s.filter fun i => IsCorner I r i ∧ σ i

/-- The sides whose two ends have different signs. -/
def changes (I : Finset E) (r : E → E) (σ : E → Prop) : Finset (Finset E) :=
  (sides I r).filter fun s => (plus I r σ s).card = 1

variable {I : Finset E} {r : E → E} {u : D}

lemma mem_corners {i : E} : i ∈ corners I r ↔ IsCorner I r i := by
  simp only [corners, Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => h.1

lemma mem_sides {s : Finset E} : s ∈ sides I r ↔ IsSide I r s := by
  simp only [sides, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  rintro ⟨_, -, -, rfl, -⟩
  exact Finset.filter_subset _ _

/-- The corners of a side, with their signs. -/
lemma plus_eq (h : Section I r u) {s : Finset E} (hs : IsSide I r s) (σ : E → Prop) :
    ∃ x y, x ≠ y ∧ IsCorner I r x ∧ IsCorner I r y ∧ x ∈ s ∧ y ∈ s ∧
      (∀ i ∈ s, IsCorner I r i → i = x ∨ i = y) ∧ (∀ i ∈ s, r i ∈ segment ℝ (r x) (r y)) ∧
      plus I r σ s = ({x, y} : Finset E).filter σ := by
  obtain ⟨x, y, hxy, hx, hy, hxs, hys, h1, h2⟩ := two_corners h hs
  refine ⟨x, y, hxy, hx, hy, hxs, hys, h1, h2, ?_⟩
  ext i
  simp only [plus, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨k1, k2, k3⟩; exact ⟨h1 i k1 k2, k3⟩
  · rintro ⟨rfl | rfl, k⟩ <;> exact ⟨by assumption, by assumption, k⟩

lemma plus_le (h : Section I r u) (σ : E → Prop) : ∀ s ∈ sides I r, (plus I r σ s).card ≤ 2 := by
  intro s hs
  obtain ⟨x, y, -, -, -, -, -, -, -, e⟩ := plus_eq h (mem_sides.1 hs) σ
  rw [e]
  exact (Finset.card_filter_le _ _).trans Finset.card_le_two

/-- Two corners of a side with a change have different signs, and those of another side have not. -/
lemma change_iff (h : Section I r u) {σ : E → Prop} {s : Finset E} (hs : IsSide I r s)
    {x y : E} (hx : IsCorner I r x) (hy : IsCorner I r y) (hxs : x ∈ s) (hys : y ∈ s)
    (hxy : x ≠ y) : s ∈ changes I r σ ↔ ¬ (σ x ↔ σ y) := by
  obtain ⟨a, b, hab, ha, hb, -, -, only, -, e⟩ := plus_eq h hs σ
  rw [changes, Finset.mem_filter, mem_sides, e, Finset.filter_insert, Finset.filter_singleton]
  have : ¬ (σ a ↔ σ b) ↔ ¬ (σ x ↔ σ y) := by
    rcases only x hxs hx with rfl | rfl <;> rcases only y hys hy with rfl | rfl
    · exact absurd rfl hxy
    · rfl
    · exact not_congr iff_comm
    · exact absurd rfl hxy
  rw [← this]
  by_cases h1 : σ a <;> by_cases h2 : σ b <;> simp [hs, h1, h2, hab]

/-- Each corner lies on two sides. -/
lemma card_sides_at (h : Section I r u) {t : E} (ht : IsCorner I r t) :
    ((sides I r).filter fun s => t ∈ s).card = 2 := by
  obtain ⟨s₁, s₂, h1, h2, t1, t2, hne, only, -⟩ := two_sides h ht
  rw [Finset.card_eq_two]
  refine ⟨s₁, s₂, hne, ?_⟩
  ext s
  simp only [Finset.mem_filter, mem_sides, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨k1, k2⟩; exact only s k1 k2
  · rintro (rfl | rfl) <;> exact ⟨by assumption, by assumption⟩

/-- So the numbers of `+` at the ends of all sides add up to twice the number of `+`. -/
lemma sum_plus (h : Section I r u) (σ : E → Prop) :
    ∑ s ∈ sides I r, (plus I r σ s).card = 2 * ((corners I r).filter σ).card := by
  have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := sides I r)
    (t := (corners I r).filter σ) (fun s i => i ∈ s)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
  rw [Finset.sum_congr rfl (fun i hi => card_sides_at h
    (mem_corners.1 (Finset.mem_filter.1 hi).1))] at this
  rw [Finset.sum_const, smul_eq_mul, mul_comm] at this
  rw [← this]
  refine Finset.sum_congr rfl fun s hs => congrArg _ ?_
  ext i
  simp only [plus, Finset.mem_filter, mem_corners]
  tauto

/-- The number of changes is even. -/
lemma even_changes (h : Section I r u) (σ : E → Prop) : Even (changes I r σ).card := by
  have h1 := sum_plus h σ
  rw [sum_le_two _ _ (plus_le h σ)] at h1
  change (changes I r σ).card + _ = _ at h1
  rw [Nat.even_iff]; omega

/-- If the ends of a side are strictly on different sides of a line, the line meets the side. -/
lemma meets {l : D} {s : Finset E} {x y : E} (hx : IsCorner I r x) (hy : IsCorner I r y)
    (hxs : x ∈ s) (hys : y ∈ s) (hxy : x ≠ y) (h1 : l (r x) < 0) (h2 : 0 < l (r y)) :
    ∃ z, Inside I r s z ∧ l z = 0 := by
  have h3 : 0 < l (r y) - l (r x) := by linarith
  refine ⟨_, ⟨x, hxs, y, hys, hxy, hx, hy, l (r y) / (l (r y) - l (r x)),
    - l (r x) / (l (r y) - l (r x)), by positivity, div_pos (by linarith) h3, ?_, rfl⟩, ?_⟩
  · field_simp; ring
  · simp only [map_add, map_smul, smul_eq_mul]; field_simp; ring

/-- Any two points of the plane `H` lie on a line. -/
lemma exists_line (z w : E) : ∃ l : D, l ≠ 0 ∧ l z = 0 ∧ l w = 0 := by
  have hlt : Submodule.span ℝ {z, w} < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    have h1 := finrank_span_finset_le_card (R := ℝ) ({z, w} : Finset E)
    rw [Set.finrank, Finset.coe_insert, Finset.coe_singleton, h, finrank_top,
      Module.finrank_fin_fun] at h1
    have := Finset.card_le_two (a := z) (b := w)
    omega
  obtain ⟨l, hl, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  exact ⟨l, hl, hle (Submodule.subset_span (by simp)), hle (Submodule.subset_span (by simp))⟩

/-- With fewer than four changes a line of `H` has the corners with `+` strictly on one side and
those with `-` strictly on the other side. -/
theorem separate (h : Section I r u) (σ : E → Prop) (hσ : (changes I r σ).card < 4) :
    ∃ l : D, ∀ x, IsCorner I r x → (σ x → 0 < l (r x)) ∧ (¬ σ x → l (r x) < 0) := by
  have hcase : (changes I r σ).card = 0 ∨ (changes I r σ).card = 2 := by
    obtain ⟨k, hk⟩ := even_changes h σ; omega
  rcases hcase with h0 | h2
  · -- only one sign occurs: a line that does not meet `Q`
    have same : ∀ s, IsSide I r s → ∀ x ∈ s, ∀ y ∈ s, IsCorner I r x → IsCorner I r y →
        (σ x ↔ σ y) := by
      intro s hs x hxs y hys hx hy
      by_cases hxy : x = y
      · rw [hxy]
      have := (change_iff h (σ := σ) hs hx hy hxs hys hxy).not
      rw [not_not, Finset.card_eq_zero.1 h0] at this
      exact this.1 (Finset.notMem_empty _)
    by_cases hex : ∃ x, IsCorner I r x ∧ σ x
    · obtain ⟨x, hx, hσx⟩ := hex
      refine ⟨u, fun y hy => ⟨fun _ => by simp [h.one y hy.1], fun hn => absurd ?_ hn⟩⟩
      exact connected h σ (fun s hs a ha b hb ca cb => (same s hs a ha b hb ca cb).1) hx hy hσx
    · push Not at hex
      exact ⟨-u, fun y hy => ⟨fun k => absurd k (hex y hy), fun _ => by simp [h.one y hy.1]⟩⟩
  · -- two changes: the line through inner points of the two sides
    obtain ⟨s₁, s₂, hne, hs⟩ := Finset.card_eq_two.1 h2
    have m1 : s₁ ∈ changes I r σ := by simp [hs]
    have m2 : s₂ ∈ changes I r σ := by simp [hs]
    have i1 := mem_sides.1 (Finset.mem_filter.1 m1).1
    have i2 := mem_sides.1 (Finset.mem_filter.1 m2).1
    obtain ⟨x₁, y₁, n1, hx1, hy1, xs1, ys1, only1, -, -⟩ := plus_eq h i1 σ
    obtain ⟨x₂, y₂, n2, hx2, hy2, xs2, ys2, only2, -, -⟩ := plus_eq h i2 σ
    have mid : ∀ {s : Finset E} {x y : E}, x ≠ y → IsCorner I r x → IsCorner I r y → x ∈ s →
        y ∈ s → Inside I r s ((1 / 2 : ℝ) • r x + (1 / 2 : ℝ) • r y) := fun a b c d e =>
      ⟨_, d, _, e, a, b, c, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have in1 := mid n1 hx1 hy1 xs1 ys1
    have in2 := mid n2 hx2 hy2 xs2 ys2
    obtain ⟨l, hl, l1, l2⟩ := exists_line ((1 / 2 : ℝ) • r x₁ + (1 / 2 : ℝ) • r y₁)
      ((1 / 2 : ℝ) • r x₂ + (1 / 2 : ℝ) • r y₂)
    have l0 : ∀ x, IsCorner I r x → l (r x) ≠ 0 := fun x hx =>
      no_corner h hl in1 in2 i1 i2 hne l1 l2 hx
    -- along each side the signs of `σ` and of `l` change together
    have agree : ∀ s, IsSide I r s → ∀ x ∈ s, ∀ y ∈ s, IsCorner I r x → IsCorner I r y →
        ((σ x ↔ 0 < l (r x)) ↔ (σ y ↔ 0 < l (r y))) := by
      intro s hs' x hxs y hys hx hy
      by_cases hxy : x = y
      · rw [hxy]
      have hc := change_iff h (σ := σ) hs' hx hy hxs hys hxy
      have two : ∀ {x' y' : E}, (∀ i ∈ s, IsCorner I r i → i = x' ∨ i = y') →
          l ((1 / 2 : ℝ) • r x' + (1 / 2 : ℝ) • r y') = 0 →
          ¬ (σ x ↔ σ y) → ((σ x ↔ 0 < l (r x)) ↔ (σ y ↔ 0 < l (r y))) := by
        intro x' y' only e hn
        simp only [map_add, map_smul, smul_eq_mul] at e
        have e' : l (r x) = - l (r y) := by
          rcases only x hxs hx with rfl | rfl <;> rcases only y hys hy with rfl | rfl <;>
            first | exact absurd rfl hxy | linarith
        have := l0 y hy
        have : 0 < l (r x) ↔ ¬ 0 < l (r y) := by
          rw [e', not_lt]
          exact ⟨fun k => by linarith, fun k => by linarith [lt_of_le_of_ne k this]⟩
        tauto
      by_cases k1 : s = s₁
      · subst k1; exact two only1 l1 (hc.1 m1)
      by_cases k2 : s = s₂
      · subst k2; exact two only2 l2 (hc.1 m2)
      have hσ' : σ x ↔ σ y := by
        by_contra k; have := hc.2 k; simp [hs, k1, k2] at this
      have no : ∀ {z}, Inside I r s z → l z ≠ 0 := fun hz e =>
        not_three h hl in1 in2 hz i1 i2 hs' hne (Ne.symm k1) (Ne.symm k2) l1 l2 e
      have hl' : 0 < l (r x) ↔ 0 < l (r y) := by
        constructor <;> intro k <;> by_contra k'
        · obtain ⟨z, hz, e⟩ := meets hy hx hys hxs (Ne.symm hxy)
            (lt_of_le_of_ne (not_lt.1 k') (l0 y hy)) k
          exact no hz e
        · obtain ⟨z, hz, e⟩ := meets hx hy hxs hys hxy
            (lt_of_le_of_ne (not_lt.1 k') (l0 x hx)) k
          exact no hz e
      rw [hσ', hl']
    by_cases k : σ x₁ ↔ 0 < l (r x₁)
    · refine ⟨l, fun y hy => ?_⟩
      have := connected h (fun x => σ x ↔ 0 < l (r x))
        (fun s hs a ha b hb ca cb => (agree s hs a ha b hb ca cb).1) hx1 hy k
      exact ⟨this.1, fun n => lt_of_le_of_ne (not_lt.1 fun p => n (this.2 p)) (l0 y hy)⟩
    · refine ⟨-l, fun y hy => ?_⟩
      have := connected h (fun x => ¬ (σ x ↔ 0 < l (r x)))
        (fun s hs a ha b hb ca cb => (not_congr (agree s hs a ha b hb ca cb)).1) hx1 hy k
      have h0 := l0 y hy
      simp only [LinearMap.neg_apply, neg_pos, neg_lt_zero]
      exact ⟨fun p => lt_of_le_of_ne (not_lt.1 fun q => this ⟨fun _ => q, fun _ => p⟩) h0,
        fun p => by_contra fun q => this ⟨fun a => absurd a p, fun a => absurd a q⟩⟩

/-- A line without corners that has corners on both sides meets exactly two sides of `Q`. -/
theorem crossed (h : Section I r u) {l : D} (l0 : ∀ x, IsCorner I r x → l (r x) ≠ 0)
    {x y : E} (hx : IsCorner I r x) (hy : IsCorner I r y) (lx : l (r x) < 0) (ly : 0 < l (r y)) :
    (changes I r fun i => l (r i) < 0).card = 2 := by
  have hl : l ≠ 0 := by rintro rfl; simp at lx
  have point : ∀ s ∈ changes I r (fun i => l (r i) < 0), IsSide I r s ∧
      ∃ z, Inside I r s z ∧ l z = 0 := by
    intro s hs
    have hs' := mem_sides.1 (Finset.mem_filter.1 hs).1
    obtain ⟨a, b, hab, ha, hb, has, hbs, -⟩ := two_corners h hs'
    have := (change_iff h hs' ha hb has hbs hab).1 hs
    refine ⟨hs', ?_⟩
    rcases (l0 a ha).lt_or_gt with k1 | k1 <;> rcases (l0 b hb).lt_or_gt with k2 | k2
    · exact absurd ⟨fun _ => k2, fun _ => k1⟩ this
    · exact meets ha hb has hbs hab k1 k2
    · exact meets hb ha hbs has hab.symm k2 k1
    · exact absurd ⟨fun k => absurd k k1.not_gt, fun k => absurd k k2.not_gt⟩ this
  have hle : (changes I r fun i => l (r i) < 0).card ≤ 2 := by
    by_contra hgt
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 (not_le.1 hgt)
    obtain ⟨sa, za, ia, la⟩ := point a ha
    obtain ⟨sb, zb, ib, lb⟩ := point b hb
    obtain ⟨sc, zc, ic, lc⟩ := point c hc
    exact not_three h hl ia ib ic sa sb sc hab hac hbc la lb lc
  have hne : (changes I r fun i => l (r i) < 0).card ≠ 0 := by
    intro h0
    refine absurd (connected h (fun i => l (r i) < 0) ?_ hx hy lx) ly.not_gt
    intro s hs a ha b hb ca cb k
    by_cases hab : a = b
    · exact hab ▸ k
    by_contra k'
    have := (change_iff h (σ := fun i => l (r i) < 0) hs ca cb ha hb hab).2 fun e => k' (e.1 k)
    rw [Finset.card_eq_zero.1 h0] at this
    exact Finset.notMem_empty _ this
  obtain ⟨k, hk⟩ := even_changes h fun i => l (r i) < 0
  omega

end Arche.Lessons.Rigidity.ConvexSigns
