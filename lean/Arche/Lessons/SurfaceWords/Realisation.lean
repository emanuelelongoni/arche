import Arche.Lessons.SurfaceWords.Discs

/-! The space `|K|` of a complex (top.simplicial.complex), and a disc for each triangle.

`Real K` are the functions `y : V → [0,1]` with the sum 1 whose support is a simplex. `lin p q t` is the point
`(1 - t)p + tq` of the edge from `p` to `q`. `exists_triangle`: the triangle `abc` is a disc with three sides. -/

open Set Topology unitInterval
open Arche.Lessons.SurfaceWords.Discs
namespace Arche.Lessons.SurfaceWords.Realisation
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The support. -/
def supp (y : V → ℝ) : Finset V := Finset.univ.filter fun v => 0 < y v

omit [DecidableEq V] in
lemma mem_supp {y : V → ℝ} {v : V} : v ∈ supp y ↔ 0 < y v := by simp [supp]

/-- The space of the complex `K`. -/
def Real (K : Finset (Finset V)) : Set (V → ℝ) := {y | (∀ v, y v ∈ I) ∧ ∑ v, y v = 1 ∧ supp y ∈ K}

/-- The points of the simplex `s`. -/
def Simplex (s : Finset V) : Set (V → ℝ) := {y | (∀ v, 0 ≤ y v) ∧ ∑ v, y v = 1 ∧ supp y ⊆ s}

omit [DecidableEq V] in
lemma simplex_le {s : Finset V} {y : V → ℝ} (h : y ∈ Simplex s) (v : V) : y v ≤ 1 := by
  rw [← h.2.1]; exact Finset.single_le_sum (fun i _ => h.1 i) (Finset.mem_univ v)

omit [DecidableEq V] in
lemma supp_nonempty {y : V → ℝ} (h1 : ∑ v, y v = 1) : (supp y).Nonempty := by
  by_contra h
  have h : ∀ v, y v ≤ 0 := fun v => not_lt.mp fun k => h ⟨v, mem_supp.mpr k⟩
  have := Finset.sum_nonpos (s := Finset.univ) fun v _ => h v
  linarith

/-- The point `(1 - t)p + tq`. -/
def lin (p q : V) (t : ℝ) : V → ℝ := fun v => (if v = p then 1 - t else 0) + if v = q then t else 0

omit [Fintype V] in
lemma lin_symm (p q : V) (t : ℝ) : lin q p (1 - t) = lin p q t := by
  funext v; unfold lin; rw [sub_sub_cancel, add_comm]

omit [Fintype V] in
lemma continuous_lin (p q : V) : Continuous (lin p q) := by
  refine continuous_pi fun v => ?_
  unfold lin
  split_ifs <;> fun_prop

lemma lin_mem (p q : V) {t : ℝ} (ht : t ∈ I) : lin p q t ∈ Simplex {p, q} := by
  refine ⟨fun v => ?_, ?_, fun v hv => ?_⟩
  · unfold lin
    have := ht.1; have := ht.2
    split_ifs <;> linarith
  · simp [lin, Finset.sum_add_distrib]
  · rw [mem_supp] at hv
    by_contra h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    simp [lin, h.1, h.2] at hv

lemma supp_lin {p q : V} (pq : p ≠ q) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : supp (lin p q t) = {p, q} := by
  refine Finset.Subset.antisymm (lin_mem p q ⟨ht.1.le, ht.2.le⟩).2.2 fun v hv => mem_supp.mpr ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · simpa [lin, pq] using ht.2
  · simpa [lin, pq.symm] using ht.1

omit [Fintype V] in
lemma lin_snd {p q : V} (pq : p ≠ q) (t : ℝ) : lin p q t q = t := by simp [lin, pq.symm]
omit [Fintype V] in
lemma lin_fst {p q : V} (pq : p ≠ q) (t : ℝ) : lin p q t p = 1 - t := by simp [lin, pq]
omit [Fintype V] in
lemma lin_zero (p q : V) : lin p q 0 = Pi.single p 1 := by
  funext v; simp [lin, Pi.single_apply]
omit [Fintype V] in
lemma lin_one (p q : V) : lin p q 1 = Pi.single q 1 := by
  funext v; simp [lin, Pi.single_apply]

lemma supp_single (p : V) : supp (Pi.single p 1 : V → ℝ) = {p} := by
  ext v; rw [mem_supp, Pi.single_apply, Finset.mem_singleton]; split_ifs with h <;> simp [h]

/-! ### A triangle in the plane -/

/-- The triangle with the vertices `0, 1, i`. -/
def Tr : Set ℂ := {z | 0 ≤ z.re} ∩ {z | 0 ≤ z.im} ∩ {z | z.re + z.im ≤ 1}

lemma tr_interior : interior Tr = {z | 0 < z.re} ∩ {z | 0 < z.im} ∩ {z | z.re + z.im < 1} := by
  have h : interior {z : ℂ | z.re + z.im ≤ 1} = {z | z.re + z.im < 1} := by
    have := (Complex.reCLM + Complex.imCLM).interior_preimage
      (fun a => ⟨(a : ℂ), by simp⟩) (Iic (1 : ℝ))
    rw [interior_Iic] at this
    exact this
  rw [Tr, interior_inter, interior_inter, h, Complex.interior_setOfPred_le_re, Complex.interior_setOfPred_le_im]

lemma tr_convex : Convex ℝ Tr := by
  refine ((convex_halfSpace_re_ge 0).inter (convex_halfSpace_im_ge 0)).inter ?_
  exact convex_halfSpace_le (f := fun z : ℂ => z.re + z.im) ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩ 1

lemma tr_closed : IsClosed Tr :=
  ((isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_le continuous_const Complex.continuous_im)).inter (isClosed_le (by fun_prop) continuous_const)

lemma tr_compact : IsCompact Tr := by
  refine Metric.isCompact_of_isClosed_isBounded tr_closed (Metric.isBounded_closedBall (x := 0) (r := 2) |>.subset ?_)
  rintro z ⟨⟨h1, h2⟩, h3⟩
  have h1 : 0 ≤ z.re := h1
  have h2 : 0 ≤ z.im := h2
  have h3 : z.re + z.im ≤ 1 := h3
  rw [mem_closedBall_zero_iff]
  have := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg h1, abs_of_nonneg h2] at this
  linarith

lemma mem_frontier_tr {z : ℂ} : z ∈ frontier Tr ↔ z ∈ Tr ∧ (z.re = 0 ∨ z.im = 0 ∨ z.re + z.im = 1) := by
  rw [tr_closed.frontier_eq, mem_sdiff, tr_interior]
  refine and_congr_right fun h => ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h1 : 0 ≤ z.re := h1
  have h2 : 0 ≤ z.im := h2
  have h3 : z.re + z.im ≤ 1 := h3
  constructor
  · intro h
    by_contra k
    push Not at k
    exact h ⟨⟨lt_of_le_of_ne h1 (Ne.symm k.1), lt_of_le_of_ne h2 (Ne.symm k.2.1)⟩, lt_of_le_of_ne h3 k.2.2⟩
  · rintro k ⟨⟨h4, h5⟩, h6⟩
    have h4 : 0 < z.re := h4
    have h5 : 0 < z.im := h5
    have h6 : z.re + z.im < 1 := h6
    rcases k with k | k | k <;> linarith

/-- The border of the triangle, passed in the time 3. -/
def side3 (x : ℝ) : ℂ := ⟨max 0 (min x (2 - x)), max 0 (min (x - 1) (3 - x))⟩

lemma continuous_side3 : Continuous side3 := by
  have : side3 = fun x => ((max 0 (min x (2 - x)) : ℝ) : ℂ) + ((max 0 (min (x - 1) (3 - x)) : ℝ) : ℂ) * Complex.I := by
    funext x; exact Complex.mk_eq_add_mul_I _ _
  rw [this]; fun_prop

lemma side3_a {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : side3 x = ⟨x, 0⟩ := by
  unfold side3
  rw [min_eq_left (by linarith [h.2]), max_eq_right h.1, min_eq_left (by linarith [h.2]),
    max_eq_left (by linarith [h.2])]
lemma side3_b {x : ℝ} (h : x ∈ Icc (1 : ℝ) 2) : side3 x = ⟨2 - x, x - 1⟩ := by
  unfold side3
  rw [min_eq_right (by linarith [h.1]), max_eq_right (by linarith [h.2]), min_eq_left (by linarith [h.2]),
    max_eq_right (by linarith [h.1])]
lemma side3_c {x : ℝ} (h : x ∈ Icc (2 : ℝ) 3) : side3 x = ⟨0, 3 - x⟩ := by
  unfold side3
  rw [min_eq_right (by linarith [h.1]), max_eq_left (by linarith [h.1]), min_eq_right (by linarith [h.1]),
    max_eq_right (by linarith [h.2])]

lemma side3_cases {x : ℝ} (h : x ∈ Icc (0 : ℝ) 3) : (x ∈ Icc (0 : ℝ) 1 ∧ side3 x = ⟨x, 0⟩) ∨
    (x ∈ Icc (1 : ℝ) 2 ∧ side3 x = ⟨2 - x, x - 1⟩) ∨ (x ∈ Icc (2 : ℝ) 3 ∧ side3 x = ⟨0, 3 - x⟩) := by
  rcases le_total x 1 with a | a
  · exact Or.inl ⟨⟨h.1, a⟩, side3_a ⟨h.1, a⟩⟩
  · rcases le_total x 2 with b | b
    · exact Or.inr (Or.inl ⟨⟨a, b⟩, side3_b ⟨a, b⟩⟩)
    · exact Or.inr (Or.inr ⟨⟨b, h.2⟩, side3_c ⟨b, h.2⟩⟩)

lemma exists_tr : ∃ e : Disc ≃ₜ Tr, ∀ x ∈ Icc (0 : ℝ) 3, (e (circ 3 x) : ℂ) = side3 x := by
  have := exists_homeo tr_convex tr_compact (c := ⟨1 / 4, 1 / 4⟩) (by rw [tr_interior]; norm_num) (k := 3)
    (by norm_num) continuous_side3 ?_ ?_ ?_ ?_
  · simpa using this
  · intro x hx
    rw [mem_frontier_tr]
    rcases side3_cases (by simpa using hx) with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e] <;>
      have h1 := h.1 <;> have h2 := h.2
    · exact ⟨⟨⟨h1, le_refl (0 : ℝ)⟩, by change x + 0 ≤ 1; linarith⟩, Or.inr (Or.inl rfl)⟩
    · refine ⟨⟨⟨?_, ?_⟩, ?_⟩, Or.inr (Or.inr ?_)⟩
      · change 0 ≤ 2 - x; linarith
      · change 0 ≤ x - 1; linarith
      · change 2 - x + (x - 1) ≤ 1; linarith
      · change 2 - x + (x - 1) = 1; ring
    · refine ⟨⟨⟨le_refl (0 : ℝ), ?_⟩, ?_⟩, Or.inl rfl⟩
      · change 0 ≤ 3 - x; linarith
      · change 0 + (3 - x) ≤ 1; linarith
  · rintro ⟨u, v⟩ hb
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h⟩ := mem_frontier_tr.mp hb
    have h1 : 0 ≤ u := h1
    have h2 : 0 ≤ v := h2
    have h3 : u + v ≤ 1 := h3
    rcases h with h | h | h
    · replace h : u = 0 := h
      subst h
      exact ⟨3 - v, ⟨by linarith, by push_cast; linarith⟩, by rw [side3_c ⟨by linarith, by linarith⟩, sub_sub_cancel]⟩
    · replace h : v = 0 := h
      subst h
      exact ⟨u, ⟨h1, by push_cast; linarith⟩, side3_a ⟨h1, by linarith⟩⟩
    · replace h : u + v = 1 := h
      refine ⟨1 + v, ⟨by linarith, by push_cast; linarith⟩, ?_⟩
      rw [side3_b ⟨by linarith, by linarith⟩]
      apply Complex.ext
      · change 2 - (1 + v) = u; linarith
      · change 1 + v - 1 = v; ring
  · intro x hx y hy e
    have hx : x ∈ Ico (0 : ℝ) 3 := by simpa using hx
    have hy : y ∈ Ico (0 : ℝ) 3 := by simpa using hy
    rcases side3_cases ⟨hx.1, hx.2.le⟩ with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ <;>
    rcases side3_cases ⟨hy.1, hy.2.le⟩ with ⟨h', k'⟩ | ⟨h', k'⟩ | ⟨h', k'⟩ <;>
    · have e1 := congrArg Complex.re (k.symm.trans (e.trans k'))
      have e2 := congrArg Complex.im (k.symm.trans (e.trans k'))
      dsimp only at e1 e2
      linarith [h.1, h.2, h'.1, h'.2, hx.1, hx.2, hy.1, hy.2]
  · rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, side3_c (by norm_num), side3_a (by norm_num)]; norm_num

/-- The triangle `abc` of a complex is a disc with three sides. -/
theorem exists_triangle {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ Δ : Disc → V → ℝ, Continuous Δ ∧ Function.Injective Δ ∧
      (∀ t ∈ I, Δ (circ 3 t) = lin a b t ∧ Δ (circ 3 (1 + t)) = lin b c t ∧ Δ (circ 3 (2 + t)) = lin c a t) ∧
      (∀ y, y ∈ range Δ ↔ y ∈ Simplex {a, b, c}) ∧ ∀ z : Disc, ‖(z : ℂ)‖ < 1 → supp (Δ z) = {a, b, c} := by
  obtain ⟨e, he⟩ := exists_tr
  -- the barycentric coordinates
  let B : ℂ → V → ℝ := fun z v =>
    (if v = a then 1 - z.re - z.im else 0) + (if v = b then z.re else 0) + if v = c then z.im else 0
  have cB : Continuous B := by
    refine continuous_pi fun v => ?_
    simp only [B]
    split_ifs <;> fun_prop
  have Ba (z) : B z a = 1 - z.re - z.im := by simp [B, ab, ac]
  have Bb (z) : B z b = z.re := by simp [B, ab.symm, bc]
  have Bc (z) : B z c = z.im := by simp [B, ac.symm, bc.symm]
  have Bo (z) (v) (h : v ∉ ({a, b, c} : Finset V)) : B z v = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    simp [B, h.1, h.2.1, h.2.2]
  refine ⟨fun z => B (e z), cB.comp (continuous_subtypeVal.comp e.continuous), fun z z' h => ?_,
    fun t ht => ⟨?_, ?_, ?_⟩, fun y => ⟨?_, fun h => ?_⟩, fun z hz => ?_⟩
  · refine e.injective (Subtype.ext (Complex.ext ?_ ?_))
    · rw [← Bb, ← Bb]; exact congrFun h b
    · rw [← Bc, ← Bc]; exact congrFun h c
  · have := ht.1; have := ht.2
    dsimp only
    rw [he _ ⟨by linarith, by linarith⟩, side3_a ht]
    funext v; simp [B, lin]
  · have := ht.1; have := ht.2
    dsimp only
    rw [he _ ⟨by linarith, by linarith⟩, side3_b ⟨by linarith, by linarith⟩]
    funext v
    have e1 : (2 - (1 + t) : ℝ) = 1 - t := by ring
    have e2 : (1 + t - 1 : ℝ) = t := by ring
    simp [B, lin, e1, e2]
  · have := ht.1; have := ht.2
    dsimp only
    rw [he _ ⟨by linarith, by linarith⟩, side3_c ⟨by linarith, by linarith⟩]
    funext v
    have e1 : (3 - (2 + t) : ℝ) = 1 - t := by ring
    simp only [B, lin, e1]
    split_ifs <;> ring
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := (e z).2
    have h1 : 0 ≤ (e z : ℂ).re := h1
    have h2 : 0 ≤ (e z : ℂ).im := h2
    have h3 : (e z : ℂ).re + (e z : ℂ).im ≤ 1 := h3
    refine ⟨fun v => ?_, ?_, fun v hv => ?_⟩
    · simp only [B]
      split_ifs <;> linarith
    · simp only [B, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
    · by_contra h
      have hv : 0 < B (e z) v := mem_supp.mp hv
      rw [Bo _ _ h] at hv
      exact lt_irrefl _ hv
  · obtain ⟨h0, h1, h2⟩ := h
    have out (v) (hv : v ∉ ({a, b, c} : Finset V)) : y v = 0 :=
      le_antisymm (not_lt.mp fun k => hv (h2 (mem_supp.mpr k))) (h0 v)
    have sum : y a + y b + y c = 1 := by
      rw [← h1, ← Finset.sum_subset (Finset.subset_univ {a, b, c}) fun v _ hv => out v hv,
        Finset.sum_insert (by simp [ab, ac]), Finset.sum_insert (by simp [bc]), Finset.sum_singleton, add_assoc]
    refine ⟨e.symm ⟨⟨y b, y c⟩, ⟨⟨h0 b, h0 c⟩, ?_⟩⟩, ?_⟩
    · change y b + y c ≤ 1; linarith [h0 a]
    · dsimp only
      rw [e.apply_symm_apply]
      funext v
      by_cases hv : v ∈ ({a, b, c} : Finset V)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · rw [Ba]; dsimp only; linarith
        · rw [Bb]
        · rw [Bc]
      · rw [Bo _ _ hv, out v hv]
  · -- an inner point of the disc is an inner point of the triangle
    have nf : (e z : ℂ) ∉ frontier Tr := by
      intro h
      obtain ⟨x, hx, hz'⟩ : ∃ x ∈ Icc (0 : ℝ) 3, side3 x = e z := by
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h⟩ := mem_frontier_tr.mp h
        have h1 : 0 ≤ (e z : ℂ).re := h1
        have h2 : 0 ≤ (e z : ℂ).im := h2
        have h3 : (e z : ℂ).re + (e z : ℂ).im ≤ 1 := h3
        rcases h with h | h | h
        · refine ⟨3 - (e z : ℂ).im, ⟨by linarith, by linarith⟩, ?_⟩
          rw [side3_c ⟨by linarith, by linarith⟩]
          exact Complex.ext h.symm (sub_sub_cancel _ _)
        · exact ⟨(e z : ℂ).re, ⟨h1, by linarith⟩, by rw [side3_a ⟨h1, by linarith⟩]; exact Complex.ext rfl h.symm⟩
        · refine ⟨1 + (e z : ℂ).im, ⟨by linarith, by linarith⟩, ?_⟩
          rw [side3_b ⟨by linarith, by linarith⟩]
          refine Complex.ext ?_ ?_
          · change 2 - (1 + (e z : ℂ).im) = _; linarith
          · change 1 + (e z : ℂ).im - 1 = _; ring
      have := e.injective (Subtype.ext ((he x hx).trans hz'))
      rw [← this, norm_circ] at hz
      exact lt_irrefl _ hz
    have : (e z : ℂ) ∈ interior Tr := by
      by_contra h
      exact nf (tr_closed.frontier_eq ▸ ⟨(e z).2, h⟩)
    rw [tr_interior] at this
    obtain ⟨⟨h1, h2⟩, h3⟩ := this
    have h1 : 0 < (e z : ℂ).re := h1
    have h2 : 0 < (e z : ℂ).im := h2
    have h3 : (e z : ℂ).re + (e z : ℂ).im < 1 := h3
    ext v
    rw [mem_supp]
    change 0 < B (e z) v ↔ _
    constructor
    · intro hv
      by_contra h
      rw [Bo _ _ h] at hv; exact lt_irrefl _ hv
    · intro hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · rw [Ba]; linarith
      · rw [Bb]; exact h1
      · rw [Bc]; exact h2

end
end Arche.Lessons.SurfaceWords.Realisation
