import Arche.Lessons.TropicalGeometry.PlaneCurve
import Arche.Lessons.Convex.Elimination

open MeasureTheory Set Matrix
namespace Arche.Lessons.TropicalGeometry.Newton
open PlaneCurve

/-- Step 1, the lifted points: the smallest value `μ` over `p`, and by Farkas's lemma an affine
function under the lifted points that touches them over `p`. -/
lemma cover (f : Poly) {p : ℝ × ℝ} (hp : p ∈ hull f.A) : ∃ w, p ∈ f.cell w := by
  classical
  -- the compact set of the families that represent `p`
  let K : Set (↥f.A → ℝ) := {l | (∀ u, 0 ≤ l u) ∧ ∑ u, l u = 1} ∩ {l | ∑ u, l u • pt u = p}
  have Kc : IsCompact K := by
    refine (isCompact_univ_pi fun _ : ↥f.A => isCompact_Icc (a := (0 : ℝ)) (b := 1)
      ).of_isClosed_subset ?_ ?_
    · have c1 : IsClosed {l : ↥f.A → ℝ | ∀ u, 0 ≤ l u} := by
        simp only [ofPred_forall]
        exact isClosed_iInter fun u => isClosed_le continuous_const (continuous_apply u)
      have c2 : IsClosed {l : ↥f.A → ℝ | ∑ u, l u = 1} :=
        isClosed_eq (by fun_prop) continuous_const
      have c3 : IsClosed {l : ↥f.A → ℝ | ∑ u, l u • pt u = p} :=
        isClosed_eq (by fun_prop) continuous_const
      exact (c1.inter c2).inter c3
    · rintro l ⟨⟨h0, h1⟩, -⟩ u -
      exact ⟨h0 u, h1 ▸ Finset.single_le_sum (fun v _ => h0 v) (Finset.mem_univ u)⟩
  have Kn : K.Nonempty := by
    obtain ⟨l, h0, -, h1, e⟩ := (mem_hull (Finset.Subset.refl _)).1 hp
    refine ⟨fun u => l u, ⟨fun u => h0 u, ?_⟩, ?_⟩
    · rw [← h1]; exact Finset.sum_coe_sort f.A l
    · rw [← e]; exact Finset.sum_coe_sort f.A fun u => l u • pt u
  obtain ⟨l, ⟨⟨l0, l1⟩, lp⟩, mn⟩ := Kc.exists_isMinOn Kn
    (f := fun l => ∑ u, l u * f.a u) (by fun_prop)
  have lp : ∑ u, l u • pt u = p := lp
  set μ := ∑ u, l u * f.a u with hμ
  -- the system without a solution
  let M : Matrix (Fin 3) ↥f.A ℝ := fun i u =>
    ![(pt u).1 - p.1, (pt u).2 - p.2, f.a u - μ] i
  have no : ¬ ∃ y, 0 ≤ y ∧ M *ᵥ y = ![0, 0, -1] := by
    rintro ⟨y, y0, e⟩
    have e1 := congrFun e 0
    have e2 := congrFun e 1
    have e3 := congrFun e 2
    simp only [mulVec, dotProduct, M, cons_val_zero, cons_val_one, cons_val, sub_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum] at e1 e2 e3
    set s := ∑ u, y u with hs
    have s0 : 0 ≤ s := Finset.sum_nonneg fun u _ => y0 u
    have sp : 0 < s := by
      refine lt_of_le_of_ne s0 fun h => ?_
      have z : ∀ u, y u = 0 := fun u =>
        (Finset.sum_eq_zero_iff_of_nonneg fun u _ => y0 u).1 (hs ▸ h.symm) u (Finset.mem_univ u)
      simp [z, ← h] at e3
    have m : (fun u => y u / s) ∈ K := by
      refine ⟨⟨fun u => div_nonneg (y0 u) s0, ?_⟩, ?_⟩
      · rw [← Finset.sum_div, ← hs, div_self sp.ne']
      · change ∑ u, (y u / s) • pt u = p
        ext
        · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, div_mul_eq_mul_div]
          rw [← Finset.sum_div, div_eq_iff sp.ne']
          simp only [mul_comm (y _)]; linarith
        · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, div_mul_eq_mul_div]
          rw [← Finset.sum_div, div_eq_iff sp.ne']
          simp only [mul_comm (y _)]; linarith
    have b : μ ≤ ∑ u, y u / s * f.a u := mn m
    have v : ∑ u, y u / s * f.a u = μ - 1 / s := by
      simp only [div_mul_eq_mul_div]
      rw [← Finset.sum_div, div_eq_iff sp.ne', sub_mul, one_div, inv_mul_cancel₀ sp.ne']
      simp only [mul_comm (y _)]; linarith
    have := one_div_pos.2 sp
    linarith
  obtain ⟨z, z0, zb⟩ := (Convex.Elimination.farkas M _).1 no
  have τ : 0 < z 2 := by simpa [dotProduct, Fin.sum_univ_three] using zb
  have zu : ∀ u : ↥f.A, 0 ≤ ((pt u).1 - p.1) * z 0 + ((pt u).2 - p.2) * z 1 +
      (f.a u - μ) * z 2 := fun u => by
    have h : 0 ≤ ∑ i, M i u * z i := z0 u
    simpa [Fin.sum_univ_three, M] using h
  let w : ℝ × ℝ := (z 0 / z 2, z 1 / z 2)
  have low : ∀ u : ↥f.A, μ + dot p w ≤ f.val u w := by
    intro u
    have h := div_nonneg (zu u) τ.le
    have : (((pt u).1 - p.1) * z 0 + ((pt u).2 - p.2) * z 1 + (f.a u - μ) * z 2) / z 2 =
        f.val u w - (μ + dot p w) := by
      simp only [Poly.val, dot, w]; field_simp; ring
    linarith
  -- the mean of the left sides is the right side
  have mean : ∑ u : ↥f.A, l u * (f.val u w - (μ + dot p w)) = 0 := by
    have a : ∑ u : ↥f.A, l u * dot (pt u) w = dot p w := by rw [← sum_dot, lp]
    simp only [Poly.val, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, l1, a, ← hμ]
    ring
  have eq : ∀ u : ↥f.A, l u ≠ 0 → f.val u w = μ + dot p w := by
    intro u h
    have := (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
      mul_nonneg (l0 u) (sub_nonneg.2 (low u))).1 mean u (Finset.mem_univ u)
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h)
  refine ⟨w, ?_⟩
  rw [← lp]
  have : ∑ u, l u • pt u = ∑ u : ↥f.A with l u ≠ 0, l u • pt u := by
    rw [Finset.sum_filter_of_ne]; intro u _ h k; simp [k] at h
  rw [this]
  refine (convex_convexHull ℝ _).sum_mem (fun u _ => l0 u) ?_ fun u hu => pt_mem_hull ?_
  · rw [Finset.sum_filter_of_ne (fun u _ h => h)]; exact l1
  · have h := eq u (Finset.mem_filter.1 hu).2
    exact f.mem_minSet.2 ⟨u.2, fun v hv => h.trans_le (low ⟨v, hv⟩)⟩

lemma cell_subset (f : Poly) (w : ℝ × ℝ) : f.cell w ⊆ hull f.A := hull_mono (f.minSet_subset w)

/-- Step 1: part (a). -/
lemma partA (f : Poly) : (⋃ w, f.cell w) = hull f.A ∧ (range f.cell).Finite := by
  refine ⟨Subset.antisymm (iUnion_subset (cell_subset f)) fun p hp => mem_iUnion.2 (cover f hp), ?_⟩
  refine ((f.A.powerset.finite_toSet).image hull).subset ?_
  rintro _ ⟨w, rfl⟩
  exact ⟨f.minSet w, by simpa using f.minSet_subset w, rfl⟩

/-- Step 2, the inequality between the heights of two representations. -/
lemma heights (f : Poly) {w : ℝ × ℝ} {l l' : ℤ × ℤ → ℝ} {p : ℝ × ℝ}
    (hl : ∀ u ∉ f.minSet w, l u = 0) (l1 : ∑ u ∈ f.A, l u = 1) (lp : ∑ u ∈ f.A, l u • pt u = p)
    (h0 : ∀ u, 0 ≤ l' u) (h1 : ∑ u ∈ f.A, l' u = 1) (hp : ∑ u ∈ f.A, l' u • pt u = p) :
    ∑ u ∈ f.A, l u * f.a u ≤ ∑ u ∈ f.A, l' u * f.a u ∧
    (∑ u ∈ f.A, l' u * f.a u ≤ ∑ u ∈ f.A, l u * f.a u → ∀ u ∈ f.A, l' u ≠ 0 → u ∈ f.minSet w) := by
  -- the numbers `ℓ(u) = a_u + u · w - f(w)`
  have ex : ∀ m : ℤ × ℤ → ℝ, ∑ u ∈ f.A, m u = 1 → ∑ u ∈ f.A, m u • pt u = p →
      ∑ u ∈ f.A, m u * (f.val u w - f.eval w) =
        ∑ u ∈ f.A, m u * f.a u + dot p w - f.eval w := by
    intro m m1 mp
    have a : ∑ u ∈ f.A, m u * dot (pt u) w = dot p w := by rw [← sum_dot, mp]
    simp only [Poly.val, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, m1, a, one_mul]
  have z : ∑ u ∈ f.A, l u * (f.val u w - f.eval w) = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases h : u ∈ f.minSet w
    · rw [f.val_eq h, sub_self, mul_zero]
    · rw [hl u h, zero_mul]
  have nn : ∀ u ∈ f.A, 0 ≤ l' u * (f.val u w - f.eval w) := fun u hu =>
    mul_nonneg (h0 u) (sub_nonneg.2 (f.eval_le hu w))
  have e := ex l l1 lp
  have e' := ex l' h1 hp
  have n := Finset.sum_nonneg nn
  refine ⟨by linarith, fun h u hu k => ?_⟩
  have := (Finset.sum_eq_zero_iff_of_nonneg nn).1 (le_antisymm (by linarith) n) u hu
  by_contra c
  exact (sub_pos.2 (f.lt_val hu c)).ne' ((mul_eq_zero.1 this).resolve_left k)

/-- Step 2: the intersection of two cells. -/
lemma inter (f : Poly) (w w' : ℝ × ℝ) :
    f.cell w ∩ f.cell w' = hull (f.minSet w ∩ f.minSet w') := by
  refine Subset.antisymm ?_ (subset_inter (hull_mono Finset.inter_subset_left)
    (hull_mono Finset.inter_subset_right))
  rintro p ⟨hp, hp'⟩
  obtain ⟨l, l0, lS, l1, lp⟩ := (mem_hull (f.minSet_subset w)).1 hp
  obtain ⟨m, m0, mS, m1, mp⟩ := (mem_hull (f.minSet_subset w')).1 hp'
  have a := heights f lS l1 lp m0 m1 mp
  have b := heights f mS m1 mp l0 l1 lp
  refine (mem_hull (Finset.inter_subset_left.trans (f.minSet_subset w))).2
    ⟨l, l0, fun u hu => ?_, l1, lp⟩
  by_contra k
  have hw : u ∈ f.minSet w := by by_contra c; exact k (lS u c)
  exact hu (Finset.mem_inter.2 ⟨hw, b.2 a.1 u (f.minSet_subset w hw) k⟩)

/-- Step 2: the linear function `· h` on `Δ_w`. -/
lemma face (f : Poly) (w w' : ℝ × ℝ) :
    (∀ p ∈ f.cell w, f.eval w' - f.eval w ≤ dot p (w' - w)) ∧
    ∀ p ∈ f.cell w, dot p (w' - w) = f.eval w' - f.eval w ↔ p ∈ f.cell w ∩ f.cell w' := by
  have ge : ∀ u ∈ f.minSet w, f.eval w' - f.eval w ≤ dot (pt u) (w' - w) := by
    intro u hu
    have a := f.eval_le (f.minSet_subset w hu) w'
    rw [f.val_move u w, f.val_eq hu] at a; linarith
  refine ⟨convexHull_min (t := {p | f.eval w' - f.eval w ≤ dot p (w' - w)})
    (by rintro _ ⟨u, hu, rfl⟩; exact ge u hu) (convex_dot_ge _ _), fun p hp => ⟨fun e => ?_, ?_⟩⟩
  · rw [inter]
    obtain ⟨l, l0, lS, l1, lp⟩ := (mem_hull (Finset.Subset.refl _)).1 hp
    have z : ∑ u ∈ f.minSet w, l u * (dot (pt u) (w' - w) - (f.eval w' - f.eval w)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, l1, ← sum_dot, lp, e]; ring
    have z := (Finset.sum_eq_zero_iff_of_nonneg fun u hu =>
      mul_nonneg (l0 u) (sub_nonneg.2 (ge u hu))).1 z
    refine (mem_hull Finset.inter_subset_left).2 ⟨l, l0, fun u hu => ?_, l1, lp⟩
    by_contra k
    have hw : u ∈ f.minSet w := by by_contra c; exact k (lS u c)
    refine hu (Finset.mem_inter.2 ⟨hw, ?_⟩)
    have q := (mul_eq_zero.1 (z u hw)).resolve_left k
    by_contra c
    have lt := f.lt_val (f.minSet_subset w hw) c
    rw [f.val_move u w, f.val_eq hw] at lt; linarith
  · intro h
    rw [inter] at h
    refine dot_hull (fun u hu => ?_) p h
    obtain ⟨a, b⟩ := Finset.mem_inter.1 hu
    have := f.val_move u w w'
    rw [f.val_eq a, f.val_eq b] at this; linarith

/-- The functional `· h`. -/
def functional (h : ℝ × ℝ) : StrongDual ℝ (ℝ × ℝ) :=
  h.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + h.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma functional_apply (h p : ℝ × ℝ) : functional h p = dot p h := by
  simp [functional, dot, mul_comm]

/-- Step 2: the intersection is empty or a face. -/
lemma exposed (f : Poly) (w w' : ℝ × ℝ) : IsExposed ℝ (f.cell w) (f.cell w ∩ f.cell w') := by
  rintro ⟨q, hq⟩
  obtain ⟨a, b⟩ := face f w w'
  refine ⟨functional (-(w' - w)), ?_⟩
  have neg : ∀ p, functional (-(w' - w)) p = -dot p (w' - w) := fun p => by
    rw [functional_apply]; simp [dot]; ring
  ext p
  simp only [neg, neg_le_neg_iff, mem_ofPred_eq]
  constructor
  · intro hp
    exact ⟨hp.1, fun y hy => ((b p hp.1).2 hp).trans_le (a y hy)⟩
  · rintro ⟨hp, m⟩
    exact (b p hp).1 (le_antisymm ((m q hq.1).trans ((b q hq.1).2 hq).le) (a p hp))

/-- The affine space of all `w'` for which `w' - w` is perpendicular to the differences of
elements of `S`. -/
def perp (S : Finset (ℤ × ℤ)) (w : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {w' | ∀ u ∈ S, ∀ u' ∈ S, dot (pt u - pt u') (w' - w) = 0}

/-- Step 3: equations and finitely many strict inequalities. -/
lemma dualPoints (f : Poly) (w : ℝ × ℝ) : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Convex ℝ U ∧
    {w' | f.minSet w' = f.minSet w} = U ∩ perp (f.minSet w) w := by
  obtain ⟨u₀, h₀⟩ := f.minSet_nonempty w
  refine ⟨⋂ u ∈ f.A \ f.minSet w, {w' | f.val u₀ w' < f.val u w'}, ?_, ?_, ?_⟩
  · exact isOpen_biInter_finset fun u _ => isOpen_lt (f.continuous_val _) (f.continuous_val _)
  · refine convex_iInter₂ fun u _ x hx y hy a b ha hb ab => ?_
    simp only [mem_ofPred_eq] at *
    have e : ∀ v, f.val v (a • x + b • y) = a * f.val v x + b * f.val v y := by
      intro v; simp only [Poly.val, dot_add, dot_smul]; linear_combination -(f.a v) * ab
    rw [e, e]
    rcases ha.lt_or_eq with k | k
    · have := mul_lt_mul_of_pos_left hx k
      have := mul_le_mul_of_nonneg_left hy.le hb
      linarith
    · have : b = 1 := by linarith
      rw [← k, this]; linarith
  · ext w'
    rw [mem_ofPred_eq, f.minSet_eq_iff (f.minSet_subset w) h₀, and_comm]
    refine and_congr ?_ ?_
    · simp [Finset.mem_sdiff]
    · have k : ∀ u ∈ f.minSet w, (f.val u w' = f.val u₀ w' ↔ dot (pt u - pt u₀) (w' - w) = 0) := by
        intro u hu
        rw [f.val_move u w, f.val_move u₀ w, f.val_eq hu, f.val_eq h₀, sub_dot, sub_eq_zero,
          add_right_inj]
      refine ⟨fun h u hu u' hu' => ?_, fun h u hu => (k u hu).2 (h u hu u₀ h₀)⟩
      have a := (k u hu).1 (h u hu)
      have b := (k u' hu').1 (h u' hu')
      rw [sub_dot] at *; linarith

lemma self_mem_perp (S : Finset (ℤ × ℤ)) (w : ℝ × ℝ) : w ∈ perp S w := by
  intro u _ u' _; simp [dot]

/-- `perp S w` as an affine subspace. -/
def perpSpace (S : Finset (ℤ × ℤ)) (w : ℝ × ℝ) : AffineSubspace ℝ (ℝ × ℝ) where
  carrier := perp S w
  smul_vsub_vadd_mem' := by
    intro c x y z hx hy hz u hu u' hu'
    have a := hx u hu u' hu'
    have b := hy u hu u' hu'
    have d := hz u hu u' hu'
    simp only [vsub_eq_sub, vadd_eq_add, dot_sub, dot_add, dot_smul] at *
    linear_combination c * a - c * b + d

/-- Step 3: a cell that is not contained in a line has only the dual point `w`. -/
lemma dual_vertex (f : Poly) {w : ℝ × ℝ} (h : ¬ Collinear ℝ (f.cell w)) :
    {w' | f.minSet w' = f.minSet w} = {w} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨rfl, fun w' hw' => ?_⟩
  obtain ⟨U, -, -, e⟩ := dualPoints f w
  have m : w' ∈ perp (f.minSet w) w := (e ▸ hw' : w' ∈ U ∩ _).2
  by_contra n
  obtain ⟨u₀, h₀⟩ := f.minSet_nonempty w
  refine h (collinear_iff.2 ⟨w' - w, sub_ne_zero.2 n, dot (pt u₀) (w' - w),
    dot_hull fun u hu => ?_⟩)
  have := m u hu u₀ h₀
  rw [sub_dot] at this; linarith

/-- Step 3: a segment has an open piece of a perpendicular line as the set of its dual points. -/
lemma dual_edge (f : Poly) {w : ℝ × ℝ} {u u' : ℤ × ℤ} (h : Ends (f.minSet w) u u') :
    ∃ δ : ℝ × ℝ, δ ≠ 0 ∧ dot (pt u - pt u') δ = 0 ∧ ∃ I : Set ℝ, IsOpen I ∧ Convex ℝ I ∧ 0 ∈ I ∧
      {w' | f.minSet w' = f.minSet w} = (fun t : ℝ => w + t • δ) '' I := by
  obtain ⟨U, Uo, Uc, e⟩ := dualPoints f w
  set n := pt u - pt u' with hn
  have n0 : n ≠ 0 := sub_ne_zero.2 fun e => h.2.2.1 (pt_inj e)
  have wU : w ∈ U := by
    have : w ∈ {w' | f.minSet w' = f.minSet w} := rfl
    rw [e] at this; exact this.1
  refine ⟨(-n.2, n.1), fun e => n0 ?_, by simp [dot]; ring, (fun t : ℝ => w + t • (-n.2, n.1)) ⁻¹' U,
    Uo.preimage (by fun_prop), ?_, by rw [mem_preimage, zero_smul, add_zero]; exact wU, ?_⟩
  · simp only [Prod.mk_eq_zero, neg_eq_zero] at e; exact Prod.ext e.2 e.1
  · intro x hx y hy a b ha hb ab
    have := Uc hx hy ha hb ab
    simp only [mem_preimage] at *
    convert this using 1
    have : w = (a + b) • w := by rw [ab, one_smul]
    conv_lhs => rw [this]
    simp only [smul_eq_mul]; module
  · rw [e]
    ext w'
    constructor
    · rintro ⟨a, b⟩
      have o : dot (w' - w) n = 0 := by
        have := b u h.1 u' h.2.1
        simp only [dot] at *; linarith
      obtain ⟨r, hr⟩ := exists_perp n0 o
      have : w + r • (-n.2, n.1) = w' := by rw [← hr]; abel
      exact ⟨r, by rw [mem_preimage, this]; exact a, this⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨ht, fun v hv v' hv' => ?_⟩
      obtain ⟨s, -, es⟩ := h.param (pt_mem_hull hv)
      obtain ⟨s', -, es'⟩ := h.param (pt_mem_hull hv')
      have : pt v - pt v' = (s' - s) • n := by rw [es, es', hn]; module
      rw [this, add_sub_cancel_left, smul_dot, dot_smul]
      simp only [dot]; ring

lemma dual_point (f : Poly) {w p : ℝ × ℝ} (h : f.cell w = {p}) :
    IsOpen {w' | f.minSet w' = f.minSet w} := by
  obtain ⟨U, Uo, -, e⟩ := dualPoints f w
  have : perp (f.minSet w) w = univ := by
    refine eq_univ_of_forall fun w' u hu u' hu' => ?_
    have a : pt u ∈ f.cell w := pt_mem_hull hu
    have b : pt u' ∈ f.cell w := pt_mem_hull hu'
    rw [h] at a b
    rw [show pt u = p from a, show pt u' = p from b]; simp [dot]
  rw [e, this, inter_univ]; exact Uo

/-- Step 4: there are finitely many vertices. -/
lemma vertices_finite (f : Poly) : {w | f.IsVertex w}.Finite := by
  refine Set.Finite.of_injOn (f := f.minSet) (t := (f.A.powerset : Set (Finset (ℤ × ℤ))))
    (fun w _ => by simpa using f.minSet_subset w) (fun w _ w' h' e => ?_) (Finset.finite_toSet _)
  have := dual_vertex f h'.2
  exact (this ▸ e : w ∈ ({w'} : Set (ℝ × ℝ)))

/-- Step 4: two cells of different points have an intersection of area `0`. -/
lemma inter_null (f : Poly) {w w' : ℝ × ℝ} (n : w ≠ w') :
    volume (f.cell w ∩ f.cell w') = 0 :=
  volume_collinear (collinear_iff.2 ⟨w' - w, sub_ne_zero.2 n.symm, _,
    fun p hp => ((face f w w').2 p hp.1).2 hp⟩)

/-- Step 4: part (d), the areas. -/
lemma areas (f : Poly) :
    volume (hull f.A) = ∑ w ∈ (vertices_finite f).toFinset, volume (f.cell w) := by
  classical
  obtain ⟨cov, fin⟩ := partA f
  let N : Set (ℝ × ℝ) := ⋃₀ {s | s ∈ range f.cell ∧ Collinear ℝ s}
  have N0 : volume N = 0 := by
    have c : {s | s ∈ range f.cell ∧ Collinear ℝ s}.Countable :=
      (fin.subset (by rintro s ⟨a, -⟩; exact a)).countable
    exact (measure_sUnion_null_iff c).2 fun s hs => volume_collinear hs.2
  have split : hull f.A = (⋃ w ∈ (vertices_finite f).toFinset, f.cell w) ∪ N := by
    rw [← cov]
    refine Subset.antisymm (iUnion_subset fun w p hp => ?_) (union_subset
      (iUnion₂_subset fun w _ => subset_iUnion f.cell w) (sUnion_subset ?_))
    · by_cases c : Collinear ℝ (f.cell w)
      · exact Or.inr ⟨_, ⟨⟨w, rfl⟩, c⟩, hp⟩
      · refine Or.inl (mem_iUnion₂.2 ⟨w, (vertices_finite f).mem_toFinset.2 ⟨?_, c⟩, hp⟩)
        by_contra k
        obtain ⟨u, e⟩ := f.not_mem_curve k
        apply c
        rw [Poly.cell, e, hull]
        simpa using collinear_singleton ℝ (pt u)
    · rintro _ ⟨⟨w, rfl⟩, -⟩
      exact subset_iUnion f.cell w
  have drop : volume ((⋃ w ∈ (vertices_finite f).toFinset, f.cell w) ∪ N) =
      volume (⋃ w ∈ (vertices_finite f).toFinset, f.cell w) :=
    le_antisymm ((measure_union_le _ _).trans (by rw [N0, add_zero]))
      (measure_mono subset_union_left)
  rw [split, drop]
  exact measure_biUnion_finset₀ (fun w _ w' _ n => inter_null f n)
    fun w _ => (hull_compact _).measurableSet.nullMeasurableSet

/-- geo.tropical.newton.proof -/
theorem newton (f : Poly) :
    -- (a)
    ((⋃ w, f.cell w) = hull f.A ∧ (range f.cell).Finite) ∧
    -- (b)
    (∀ w w' : ℝ × ℝ, f.cell w ∩ f.cell w' = hull (f.minSet w ∩ f.minSet w') ∧
      (∃ c : ℝ, (∀ p ∈ f.cell w, c ≤ dot p (w' - w)) ∧
        ∀ p ∈ f.cell w, dot p (w' - w) = c ↔ p ∈ f.cell w ∩ f.cell w') ∧
      IsExposed ℝ (f.cell w) (f.cell w ∩ f.cell w') ∧
      IsExposed ℝ (f.cell w') (f.cell w ∩ f.cell w')) ∧
    -- (c)
    (∀ w : ℝ × ℝ, Convex ℝ {w' | f.minSet w' = f.minSet w} ∧
      (∃ U, IsOpen U ∧ {w' | f.minSet w' = f.minSet w} =
        U ∩ (perpSpace (f.minSet w) w : Set (ℝ × ℝ))) ∧
      (∀ w', w' ∈ perpSpace (f.minSet w) w ↔
        ∀ u ∈ f.minSet w, ∀ u' ∈ f.minSet w, dot (pt u - pt u') (w' - w) = 0) ∧
      ((∃ p, f.cell w = {p}) → IsOpen {w' | f.minSet w' = f.minSet w}) ∧
      (∀ u u', Ends (f.minSet w) u u' → ∃ δ : ℝ × ℝ, δ ≠ 0 ∧ dot (pt u - pt u') δ = 0 ∧
        ∃ I : Set ℝ, IsOpen I ∧ Convex ℝ I ∧ 0 ∈ I ∧
          {w' | f.minSet w' = f.minSet w} = (fun t : ℝ => w + t • δ) '' I) ∧
      (¬ Collinear ℝ (f.cell w) → {w' | f.minSet w' = f.minSet w} = {w}) ∧
      ((∃ p, f.cell w = {p}) ∨ (∃ u u', Ends (f.minSet w) u u') ∨ ¬ Collinear ℝ (f.cell w))) ∧
    -- (d)
    ∃ h : {w | f.IsVertex w}.Finite, volume (hull f.A) = ∑ w ∈ h.toFinset, volume (f.cell w) := by
  refine ⟨partA f, fun w w' => ⟨inter f w w', ⟨_, face f w w'⟩, exposed f w w', ?_⟩, fun w => ?_,
    vertices_finite f, areas f⟩
  · rw [inter_comm]; exact exposed f w' w
  · obtain ⟨U, Uo, Uc, e⟩ := dualPoints f w
    refine ⟨?_, ⟨U, Uo, e⟩, fun _ => Iff.rfl, fun ⟨p, hp⟩ => dual_point f hp,
      fun u u' h => dual_edge f h, dual_vertex f, ?_⟩
    · rw [e]; exact Uc.inter (perpSpace (f.minSet w) w).convex
    · by_cases c : Collinear ℝ (f.cell w)
      · by_cases k : w ∈ f.curve
        · exact Or.inr (Or.inl (exists_ends k c))
        · obtain ⟨u, e⟩ := f.not_mem_curve k
          exact Or.inl ⟨pt u, by rw [Poly.cell, e, hull]; simp⟩
      · exact Or.inr (Or.inr c)

end Arche.Lessons.TropicalGeometry.Newton
