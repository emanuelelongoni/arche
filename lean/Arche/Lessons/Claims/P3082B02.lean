import Mathlib

/-!
Certificates for claims of the inquiry on bases (`library/inquiries/basis`):
Dehn's theorem on rectangles made of squares, bases of grids in the plane,
the path components of the set of bases, and tables that are the same in every basis.
-/

namespace Arche.Lessons.Claims.P3082B02

open Set Matrix Module

/-! ### Dehn -/

/-- The smallest member of `X` above `p`. -/
noncomputable def nxt (X : Finset ℝ) (p : ℝ) : ℝ :=
  if h : (X.filter (p < ·)).Nonempty then (X.filter (p < ·)).min' h else p

lemma nxt_spec {X : Finset ℝ} {p q : ℝ} (hq : q ∈ X) (hpq : p < q) :
    nxt X p ∈ X ∧ p < nxt X p ∧ nxt X p ≤ q := by
  have hne : (X.filter (p < ·)).Nonempty := ⟨q, Finset.mem_filter.2 ⟨hq, hpq⟩⟩
  have hm := (X.filter (p < ·)).min'_mem hne
  rw [Finset.mem_filter] at hm
  unfold nxt
  rw [dite_eq_left hne]
  exact ⟨hm.1, hm.2, Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hq, hpq⟩)⟩

lemma tele (X : Finset ℝ) (f : ℝ →ₗ[ℚ] ℝ) {d : ℝ} (hd : d ∈ X) :
    ∀ c ∈ X, c ≤ d →
      ∑ p ∈ X.filter (fun p => c ≤ p ∧ p < d), f (nxt X p - p) = f (d - c) := by
  suffices H : ∀ k, ∀ c ∈ X, c ≤ d → (X.filter (fun p => c ≤ p ∧ p < d)).card = k →
      ∑ p ∈ X.filter (fun p => c ≤ p ∧ p < d), f (nxt X p - p) = f (d - c) from
    fun c hc hcd => H _ c hc hcd rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro c hc hcd hk
    rcases hcd.eq_or_lt with h | h
    · have : X.filter (fun p => c ≤ p ∧ p < d) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro p - ⟨h1, h2⟩
        linarith
      rw [this, h]; simp
    · obtain ⟨hn, hcn, hnd⟩ := nxt_spec hd h
      have hset : X.filter (fun p => c ≤ p ∧ p < d)
          = insert c (X.filter (fun p => nxt X c ≤ p ∧ p < d)) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hp, h1, h2⟩
          rcases h1.eq_or_lt with h1 | h1
          · exact Or.inl h1.symm
          · exact Or.inr ⟨hp, (nxt_spec hp h1).2.2, h2⟩
        · rintro (rfl | ⟨hp, h1, h2⟩)
          · exact ⟨hc, le_rfl, h⟩
          · exact ⟨hp, by linarith, h2⟩
      have hnot : c ∉ X.filter (fun p => nxt X c ≤ p ∧ p < d) := by
        rw [Finset.mem_filter]
        rintro ⟨-, h1, -⟩
        linarith
      have hlt : (X.filter (fun p => nxt X c ≤ p ∧ p < d)).card < k := by
        rw [← hk, hset, Finset.card_insert_of_notMem hnot]
        exact Nat.lt_succ_self _
      rw [hset, Finset.sum_insert hnot, ih _ hlt _ hn hnd rfl, ← map_add]
      congr 1; ring

/-- The sum of the "mad areas" of the squares is the mad area of the rectangle. -/
lemma area_sum {ι : Type*} [Fintype ι] (x y s : ι → ℝ) (u v a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i)
    (hunion : (⋃ i, Icc (x i) (x i + s i) ×ˢ Icc (y i) (y i + s i))
      = Icc u (u + a) ×ˢ Icc v (v + b))
    (hdisj : Pairwise fun i j => Disjoint (Ioo (x i) (x i + s i) ×ˢ Ioo (y i) (y i + s i))
      (Ioo (x j) (x j + s j) ×ˢ Ioo (y j) (y j + s j)))
    (f : ℝ →ₗ[ℚ] ℝ) : f a * f b = ∑ i, f (s i) * f (s i) := by
  classical
  have hsub : ∀ i, u ≤ x i ∧ x i + s i ≤ u + a ∧ v ≤ y i ∧ y i + s i ≤ v + b := by
    intro i
    have h : Icc (x i) (x i + s i) ×ˢ Icc (y i) (y i + s i) ⊆ Icc u (u + a) ×ˢ Icc v (v + b) := by
      rw [← hunion]
      exact subset_iUnion (fun i => Icc (x i) (x i + s i) ×ˢ Icc (y i) (y i + s i)) i
    have hsi := hs i
    have h1 := h (show (x i, y i) ∈ _ from ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩)
    have h2 := h (show (x i + s i, y i + s i) ∈ _ from
      ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩)
    exact ⟨h1.1.1, h2.1.2, h1.2.1, h2.2.2⟩
  set X : Finset ℝ :=
    insert u (insert (u + a) (Finset.univ.image x ∪ Finset.univ.image fun i => x i + s i))
    with hX
  set Y : Finset ℝ :=
    insert v (insert (v + b) (Finset.univ.image y ∪ Finset.univ.image fun i => y i + s i))
    with hY
  have huX : u ∈ X := by simp [hX]
  have huaX : u + a ∈ X := by simp [hX]
  have hxX : ∀ i, x i ∈ X := fun i => by simp [hX]
  have hxsX : ∀ i, x i + s i ∈ X := fun i => by simp [hX]
  have hvY : v ∈ Y := by simp [hY]
  have hvbY : v + b ∈ Y := by simp [hY]
  have hyY : ∀ i, y i ∈ Y := fun i => by simp [hY]
  have hysY : ∀ i, y i + s i ∈ Y := fun i => by simp [hY]
  set PX := X.filter (fun p => u ≤ p ∧ p < u + a) with hPX
  set PY := Y.filter (fun q => v ≤ q ∧ q < v + b) with hPY
  let inside : ι → ℝ × ℝ → Prop := fun i c =>
    (x i ≤ c.1 ∧ c.1 < x i + s i) ∧ (y i ≤ c.2 ∧ c.2 < y i + s i)
  have hcell : ∀ c ∈ PX ×ˢ PY, ∃! i, inside i c := by
    rintro ⟨p, q⟩ hc
    rw [Finset.mem_product, hPX, hPY, Finset.mem_filter, Finset.mem_filter] at hc
    obtain ⟨⟨hpX, hup, hpa⟩, ⟨hqY, hvq, hqb⟩⟩ := hc
    obtain ⟨-, hpn, hna⟩ := nxt_spec huaX hpa
    obtain ⟨-, hqn, hnb⟩ := nxt_spec hvbY hqb
    set m := (p + nxt X p) / 2 with hm
    set n := (q + nxt Y q) / 2 with hn
    have hmn : (m, n) ∈ Icc u (u + a) ×ˢ Icc v (v + b) :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rw [← hunion, mem_iUnion] at hmn
    obtain ⟨i, ⟨hi1, hi2⟩, ⟨hi3, hi4⟩⟩ := hmn
    dsimp only at hi1 hi2 hi3 hi4
    have key : ∀ (Z : Finset ℝ) (p c : ℝ), c ∈ Z → p < c → nxt Z p ≤ c :=
      fun Z p c hc h => (nxt_spec hc h).2.2
    have h1 : x i ≤ p := by
      by_contra h
      have := key X p _ (hxX i) (not_le.1 h)
      linarith
    have h2 : nxt X p ≤ x i + s i := key X p _ (hxsX i) (by linarith)
    have h3 : y i ≤ q := by
      by_contra h
      have := key Y q _ (hyY i) (not_le.1 h)
      linarith
    have h4 : nxt Y q ≤ y i + s i := key Y q _ (hysY i) (by linarith)
    refine ⟨i, ⟨⟨h1, show p < x i + s i by linarith⟩, ⟨h3, show q < y i + s i by linarith⟩⟩, ?_⟩
    rintro j ⟨⟨j1, j2⟩, ⟨j3, j4⟩⟩
    dsimp only at j1 j2 j3 j4
    by_contra hne
    have j2' := key X p _ (hxsX j) j2
    have j4' := key Y q _ (hysY j) j4
    refine Set.not_disjoint_iff.2 ⟨(m, n), ?_, ?_⟩ (hdisj hne)
    · exact ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩,
        ⟨by dsimp only; linarith, by dsimp only; linarith⟩⟩
    · exact ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩,
        ⟨by dsimp only; linarith, by dsimp only; linarith⟩⟩
  let w : ℝ × ℝ → ℝ := fun c => f (nxt X c.1 - c.1) * f (nxt Y c.2 - c.2)
  have htot : ∑ c ∈ PX ×ˢ PY, w c = f a * f b := by
    rw [Finset.sum_product]
    dsimp only [w]
    rw [← Finset.sum_mul_sum, hPX, hPY,
      tele X f huaX u huX (by linarith), tele Y f hvbY v hvY (by linarith),
      add_sub_cancel_left, add_sub_cancel_left]
  have hsq : ∀ i, ∑ c ∈ PX ×ˢ PY, (if inside i c then w c else 0) = f (s i) * f (s i) := by
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := hsub i
    have hset : (PX ×ˢ PY).filter (inside i)
        = (X.filter fun p => x i ≤ p ∧ p < x i + s i)
          ×ˢ (Y.filter fun q => y i ≤ q ∧ q < y i + s i) := by
      ext ⟨p, q⟩
      simp only [hPX, hPY, inside, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hp, -⟩, ⟨hq, -⟩⟩, hx, hy⟩
        exact ⟨⟨hp, hx⟩, ⟨hq, hy⟩⟩
      · rintro ⟨⟨hp, hx⟩, ⟨hq, hy⟩⟩
        exact ⟨⟨⟨hp, by linarith [hx.1], by linarith [hx.2]⟩,
          ⟨hq, by linarith [hy.1], by linarith [hy.2]⟩⟩, hx, hy⟩
    rw [← Finset.sum_filter, hset, Finset.sum_product]
    dsimp only [w]
    rw [← Finset.sum_mul_sum,
      tele X f (hxsX i) _ (hxX i) (by linarith [hs i]),
      tele Y f (hysY i) _ (hyY i) (by linarith [hs i]),
      add_sub_cancel_left, add_sub_cancel_left]
  calc f a * f b = ∑ c ∈ PX ×ˢ PY, w c := htot.symm
    _ = ∑ c ∈ PX ×ˢ PY, ∑ i, (if inside i c then w c else 0) := by
        refine Finset.sum_congr rfl fun c hc => ?_
        obtain ⟨i, hi, huniq⟩ := hcell c hc
        rw [Finset.sum_eq_single i]
        · rw [ite_eq_left hi]
        · exact fun j _ hj => ite_eq_right fun h => hj (huniq j h)
        · exact fun h => absurd (Finset.mem_univ _) h
    _ = ∑ i, f (s i) * f (s i) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => hsq i

/-- `dehn`: if finitely many squares with sides parallel to the axes and disjoint interiors have
the rectangle as their union, the ratio of its sides is rational. -/
theorem dehn {ι : Type*} [Finite ι] (x y s : ι → ℝ) (u v a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hs : ∀ i, 0 < s i)
    (hunion : (⋃ i, Icc (x i) (x i + s i) ×ˢ Icc (y i) (y i + s i))
      = Icc u (u + a) ×ˢ Icc v (v + b))
    (hdisj : Pairwise fun i j => Disjoint (Ioo (x i) (x i + s i) ×ˢ Ioo (y i) (y i + s i))
      (Ioo (x j) (x j + s j) ×ˢ Ioo (y j) (y j + s j))) :
    ∃ r : ℚ, a / b = r := by
  cases nonempty_fintype ι
  by_contra hirr
  have hli : LinearIndependent ℚ ![b, a] := by
    rw [LinearIndependent.pair_iff' hb.ne']
    intro r hr
    apply hirr
    refine ⟨r, ?_⟩
    rw [← hr, Rat.smul_def]
    field_simp
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Basis.span hli).constr ℚ ![(-1 : ℝ), 1])
  have hval : ∀ k : Fin 2, g (![b, a] k) = ![(-1 : ℝ), 1] k := by
    intro k
    have := LinearMap.congr_fun hg (Basis.span hli k)
    rw [LinearMap.comp_apply, Basis.constr_basis, Submodule.subtype_apply,
      Basis.span_apply] at this
    exact this
  have hgb : g b = -1 := by simpa using hval 0
  have hga : g a = 1 := by simpa using hval 1
  have h := area_sum x y s u v a b ha hb hs hunion hdisj g
  rw [hga, hgb] at h
  have : 0 ≤ ∑ i, g (s i) * g (s i) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  linarith

/-! ### Grids -/

/-- `same-grid`: for independent `v`, `w` the two combinations with whole coefficients generate the
same grid exactly if the determinant is `1` or `-1`. -/
theorem same_grid {V : Type*} [AddCommGroup V] [Module ℝ V] (v w : V)
    (h : LinearIndependent ℝ ![v, w]) (a b c d : ℤ) :
    Submodule.span ℤ {a • v + b • w, c • v + d • w} = Submodule.span ℤ {v, w}
      ↔ a * d - b * c = 1 ∨ a * d - b * c = -1 := by
  set v' := a • v + b • w with hv'
  set w' := c • v + d • w with hw'
  constructor
  · intro heq
    have hv : v ∈ Submodule.span ℤ {v', w'} := heq ▸ Submodule.subset_span (by simp)
    have hw : w ∈ Submodule.span ℤ {v', w'} := heq ▸ Submodule.subset_span (by simp)
    obtain ⟨m, n, hmn⟩ := Submodule.mem_span_pair.1 hv
    obtain ⟨k, l, hkl⟩ := Submodule.mem_span_pair.1 hw
    have uniq : ∀ p q : ℤ, p • v + q • w = 0 → p = 0 ∧ q = 0 := by
      intro p q hpq
      have := LinearIndependent.pair_iff.1 h (p : ℝ) (q : ℝ)
        (by rwa [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul])
      exact_mod_cast this
    obtain ⟨e1, e2⟩ := uniq (m * a + n * c - 1) (m * b + n * d) (by
      have : (m * a + n * c - 1) • v + (m * b + n * d) • w = (m • v' + n • w') - v := by
        rw [hv', hw']; module
      rw [this, hmn, sub_self])
    obtain ⟨e3, e4⟩ := uniq (k * a + l * c) (k * b + l * d - 1) (by
      have : (k * a + l * c) • v + (k * b + l * d - 1) • w = (k • v' + l • w') - w := by
        rw [hv', hw']; module
      rw [this, hkl, sub_self])
    have hprod : (a * d - b * c) * (m * l - n * k) = 1 := by
      have h1 : m * a + n * c = 1 := by omega
      have h4 : k * b + l * d = 1 := by omega
      calc (a * d - b * c) * (m * l - n * k)
          = (m * a + n * c) * (k * b + l * d) - (m * b + n * d) * (k * a + l * c) := by ring
        _ = 1 := by rw [h1, h4, e2, e3]; ring
    exact Int.eq_one_or_neg_one_of_mul_eq_one hprod
  · intro hdet
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro z (rfl | rfl)
      · exact Submodule.mem_span_pair.2 ⟨a, b, rfl⟩
      · exact Submodule.mem_span_pair.2 ⟨c, d, rfl⟩
    · have e1 : d • v' - b • w' = (a * d - b * c) • v := by rw [hv', hw']; module
      have e2 : a • w' - c • v' = (a * d - b * c) • w := by rw [hv', hw']; module
      have m1 : d • v' - b • w' ∈ Submodule.span ℤ {v', w'} :=
        sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have m2 : a • w' - c • v' ∈ Submodule.span ℤ {v', w'} :=
        sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      rw [e1] at m1
      rw [e2] at m2
      rw [Submodule.span_le]
      rintro z (rfl | rfl)
      · rcases hdet with h1 | h1 <;> rw [h1] at m1
        · simpa using m1
        · simpa using neg_mem m1
      · rcases hdet with h1 | h1 <;> rw [h1] at m2
        · simpa using m2
        · simpa using neg_mem m2

/-- `rounding`: for perpendicular arrows rounding the coordinates gives a nearest place. -/
theorem rounding {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v w : E)
    (_hv : v ≠ 0) (_hw : w ≠ 0) (hvw : inner ℝ v w = (0 : ℝ)) (x y : ℝ) (m n : ℤ)
    (hm : ∀ k : ℤ, |x - m| ≤ |x - k|) (hn : ∀ k : ℤ, |y - n| ≤ |y - k|) (m' n' : ℤ) :
    ‖x • v + y • w - (m : ℝ) • v - (n : ℝ) • w‖
      ≤ ‖x • v + y • w - (m' : ℝ) • v - (n' : ℝ) • w‖ := by
  have key : ∀ p q : ℝ, ‖x • v + y • w - p • v - q • w‖ ^ 2
      = (x - p) ^ 2 * ‖v‖ ^ 2 + (y - q) ^ 2 * ‖w‖ ^ 2 := by
    intro p q
    have : x • v + y • w - p • v - q • w = (x - p) • v + (y - q) • w := by module
    rw [this, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hvw, norm_smul,
      norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), key, key]
  have h1 := sq_le_sq.2 (hm m')
  have h2 := sq_le_sq.2 (hn n')
  gcongr

lemma reduced_short {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v w : E)
    (hle : ‖v‖ ≤ ‖w‖) (hred : 2 * |inner ℝ v w| ≤ ‖v‖ ^ 2) (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    ‖v‖ ≤ ‖(a : ℝ) • v + (b : ℝ) • w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, real_inner_smul_left,
    real_inner_smul_right, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  have hN : (1 : ℤ) ≤ a ^ 2 - |a * b| + b ^ 2 := by
    have h1 : a ^ 2 - |a * b| + b ^ 2 = (|a| - |b|) ^ 2 + |a * b| := by
      rw [abs_mul, ← sq_abs a, ← sq_abs b]; ring
    rw [h1]
    by_cases h : a * b = 0
    · rcases mul_eq_zero.1 h with h0 | h0
      · have hb : b ≠ 0 := by tauto
        have := pow_pos (abs_pos.2 hb) 2
        simp only [h0, abs_zero, zero_sub, zero_mul, add_zero, neg_sq]
        omega
      · have ha : a ≠ 0 := by tauto
        have := pow_pos (abs_pos.2 ha) 2
        simp only [h0, abs_zero, sub_zero, mul_zero, add_zero]
        omega
    · have := abs_pos.2 h
      nlinarith [sq_nonneg (|a| - |b|)]
  have hN' : (1 : ℝ) ≤ (a : ℝ) ^ 2 - |(a : ℝ) * b| + (b : ℝ) ^ 2 := by exact_mod_cast hN
  have hw2 : ‖v‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hcross : -(|(a : ℝ) * b| * ‖v‖ ^ 2) ≤ 2 * ((a : ℝ) * (b * inner ℝ v w)) := by
    have h1 : |2 * ((a : ℝ) * (b * inner ℝ v w))| ≤ |(a : ℝ) * b| * ‖v‖ ^ 2 := by
      have : 2 * ((a : ℝ) * (b * inner ℝ v w)) = ((a : ℝ) * b) * (2 * inner ℝ v w) := by ring
      rw [this, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_mul, abs_two]
      exact hred
    exact (abs_le.1 h1).1
  nlinarith [mul_le_mul_of_nonneg_left hw2 (sq_nonneg (b : ℝ)),
    mul_le_mul_of_nonneg_right hN' (sq_nonneg ‖v‖)]

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

lemma reduced_exists (v w : Plane) (h : LinearIndependent ℝ ![v, w]) :
    ∃ v' w' : Plane, LinearIndependent ℝ ![v', w'] ∧
      Submodule.span ℤ {v', w'} = Submodule.span ℤ {v, w} ∧
      ‖v'‖ ≤ ‖w'‖ ∧ 2 * |inner ℝ v' w'| ≤ ‖v'‖ ^ 2 := by
  set L := Submodule.span ℤ {v, w} with hL
  have hfr : Fintype.card (Fin 2) = finrank ℝ Plane := by simp
  set B := basisOfLinearIndependentOfCardEqFinrank h hfr with hB
  have hrange : Set.range B = {v, w} := by
    rw [hB, coe_basisOfLinearIndependentOfCardEqFinrank]
    simp [Matrix.range_cons, Matrix.range_empty, Set.pair_comm]
  set R := ‖v‖ + ‖w‖ with hR
  have hfin : (Metric.closedBall (0 : Plane) R ∩ (L : Set Plane)).Finite := by
    have := ZSpan.setFinite_inter B (Metric.isBounded_closedBall (x := (0 : Plane)) (r := R))
    rwa [hrange] at this
  set K := Metric.closedBall (0 : Plane) R ∩ (L : Set Plane)
  set S : Set (Plane × Plane) := {c | c ∈ K ×ˢ K ∧ Submodule.span ℤ {c.1, c.2} = L} with hS
  have hSfin : S.Finite := (hfin.prod hfin).subset fun c hc => hc.1
  have hmem : ∀ p q : Plane, Submodule.span ℤ {p, q} = L → ‖p‖ ≤ R → ‖q‖ ≤ R → (p, q) ∈ S := by
    intro p q hpq hp hq
    refine ⟨⟨⟨by simpa using hp, ?_⟩, ⟨by simpa using hq, ?_⟩⟩, hpq⟩
    · show p ∈ L
      rw [← hpq]; exact Submodule.subset_span (by simp)
    · show q ∈ L
      rw [← hpq]; exact Submodule.subset_span (by simp)
  have hSne : S.Nonempty :=
    ⟨(v, w), hmem v w rfl (by have := norm_nonneg w; linarith)
      (by have := norm_nonneg v; linarith)⟩
  obtain ⟨c, hc, hmin⟩ := Set.exists_min_image S (fun c => ‖c.1‖ ^ 2 + ‖c.2‖ ^ 2) hSfin hSne
  obtain ⟨p, q, hpq, hle, hpR, hqR, hmin'⟩ : ∃ p q : Plane, Submodule.span ℤ {p, q} = L ∧
      ‖p‖ ≤ ‖q‖ ∧ ‖p‖ ≤ R ∧ ‖q‖ ≤ R ∧ ∀ d ∈ S, ‖p‖ ^ 2 + ‖q‖ ^ 2 ≤ ‖d.1‖ ^ 2 + ‖d.2‖ ^ 2 := by
    have h1 : ‖c.1‖ ≤ R := by simpa using hc.1.1.1
    have h2 : ‖c.2‖ ≤ R := by simpa using hc.1.2.1
    rcases le_total ‖c.1‖ ‖c.2‖ with hh | hh
    · exact ⟨c.1, c.2, hc.2, hh, h1, h2, hmin⟩
    · refine ⟨c.2, c.1, by rw [Set.pair_comm]; exact hc.2, hh, h2, h1, fun d hd => ?_⟩
      rw [add_comm]; exact hmin d hd
  have hspanle : ∀ t : ℤ, Submodule.span ℤ {p, q + t • p} = L := by
    intro t
    rw [← hpq]
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro z (rfl | rfl)
    · exact Submodule.subset_span (by simp)
    · exact add_mem (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · exact Submodule.subset_span (by simp)
    · have h1 : z + t • p ∈ Submodule.span ℤ {p, z + t • p} := Submodule.subset_span (by simp)
      have h2 : t • p ∈ Submodule.span ℤ {p, z + t • p} :=
        Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      simpa using sub_mem h1 h2
  have hshort : ∀ t : ℤ, ‖q‖ ≤ ‖q + t • p‖ := by
    intro t
    by_contra hlt
    rw [not_le] at hlt
    have := hmin' _ (hmem p (q + t • p) (hspanle t) hpR (hlt.le.trans hqR))
    have := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
    dsimp only at *
    linarith
  have hred : 2 * |inner ℝ p q| ≤ ‖p‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hshort 1) 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hshort (-1)) 2
    rw [one_zsmul, norm_add_sq_real] at h1
    rw [neg_one_zsmul, ← sub_eq_add_neg, norm_sub_sq_real] at h2
    rw [real_inner_comm] at h1 h2
    have : |inner ℝ p q| ≤ ‖p‖ ^ 2 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  refine ⟨p, q, ?_, hpq, hle, hred⟩
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ hfr
  have hsub : (L : Set Plane) ⊆ Submodule.span ℝ (Set.range ![p, q]) := by
    intro z hz
    rw [← hpq] at hz
    have : Set.range ![p, q] = {p, q} := by
      simp [Matrix.range_cons, Matrix.range_empty, Set.pair_comm]
    rw [this]
    exact Submodule.span_subset_span ℤ ℝ _ hz
  rw [← B.span_eq, Submodule.span_le, hrange]
  rintro z (rfl | rfl)
  · exact hsub (Submodule.subset_span (by simp))
  · exact hsub (Submodule.subset_span (by simp))

/-- `shortest-arrow`: in a reduced basis the first arrow is a shortest one, and every grid of the
plane has a reduced basis. -/
theorem shortest_arrow :
    (∀ v w : Plane, LinearIndependent ℝ ![v, w] → ‖v‖ ≤ ‖w‖ → 2 * |inner ℝ v w| ≤ ‖v‖ ^ 2 →
      ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → ‖v‖ ≤ ‖(a : ℝ) • v + (b : ℝ) • w‖) ∧
    (∀ v w : Plane, LinearIndependent ℝ ![v, w] →
      ∃ v' w' : Plane, LinearIndependent ℝ ![v', w'] ∧
        Submodule.span ℤ {v', w'} = Submodule.span ℤ {v, w} ∧
        ‖v'‖ ≤ ‖w'‖ ∧ 2 * |inner ℝ v' w'| ≤ ‖v'‖ ^ 2) :=
  ⟨fun v w _ hle hred a b hab => reduced_short v w hle hred a b hab, reduced_exists⟩

/-! ### Path components of the set of bases -/

section Paths

variable {𝕜 : Type*} [NormedField 𝕜] {n : ℕ}

/-- The invertible tables. -/
def Inv (𝕜 : Type*) [NormedField 𝕜] (n : ℕ) : Set (Matrix (Fin n) (Fin n) 𝕜) := {A | A.det ≠ 0}

lemma joined_mul {A B C D : Matrix (Fin n) (Fin n) 𝕜} (h : JoinedIn (Inv 𝕜 n) A B)
    (h' : JoinedIn (Inv 𝕜 n) C D) : JoinedIn (Inv 𝕜 n) (A * C) (B * D) := by
  obtain ⟨γ, hγ⟩ := h
  obtain ⟨δ, hδ⟩ := h'
  refine ⟨⟨⟨fun t => γ t * δ t, γ.continuous.matrix_mul δ.continuous⟩, by simp, by simp⟩,
    fun t => ?_⟩
  show (γ t * δ t).det ≠ 0
  rw [det_mul]
  exact mul_ne_zero (hγ t) (hδ t)

lemma joined_of_fun (γ : ℝ → Matrix (Fin n) (Fin n) 𝕜) (hc : Continuous γ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).det ≠ 0) : JoinedIn (Inv 𝕜 n) (γ 0) (γ 1) :=
  JoinedIn.ofLine (f := γ) hc.continuousOn rfl rfl (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)

lemma joined_transvec [NormedSpace ℝ 𝕜] (t : TransvectionStruct (Fin n) 𝕜) :
    JoinedIn (Inv 𝕜 n) 1 t.toMatrix := by
  have h := joined_of_fun (fun s : ℝ => transvection t.i t.j (s • t.c))
    (by
      unfold transvection
      refine continuous_const.add (continuous_matrix fun a b => ?_)
      simp only [single_apply]
      split_ifs
      · exact continuous_id.smul continuous_const
      · exact continuous_const)
    (fun s _ => by
      show det (transvection t.i t.j (s • t.c)) ≠ 0
      rw [det_transvection_of_ne _ _ t.hij]
      exact one_ne_zero)
  simpa [TransvectionStruct.toMatrix] using h

end Paths

lemma joined_diag_complex {n : ℕ} (D : Fin n → ℂ) (hD : ∀ i, D i ≠ 0) :
    JoinedIn (Inv ℂ n) 1 (diagonal D) := by
  have h := joined_of_fun (𝕜 := ℂ) (n := n)
    (fun s : ℝ => diagonal fun i => Complex.exp ((s : ℂ) * Complex.log (D i)))
    (Continuous.matrix_diagonal (continuous_pi fun i => by fun_prop))
    (fun s _ => by
      rw [det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => Complex.exp_ne_zero _)
  simpa [Complex.exp_log (hD _)] using h

lemma joined_complex {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0) :
    JoinedIn (Inv ℂ n) 1 M := by
  refine diagonal_transvection_induction_of_det_ne_zero (fun M => JoinedIn (Inv ℂ n) 1 M) M hM
    (fun D hD => joined_diag_complex D fun i => ?_) joined_transvec
    (fun A B _ _ hA hB => by simpa using joined_mul hA hB)
  rw [det_diagonal, Finset.prod_ne_zero_iff] at hD
  exact hD i (Finset.mem_univ _)

lemma indep_iff_det {K : Type*} [Field K] {n : ℕ} (b : Fin n → Fin n → K) :
    LinearIndependent K b ↔ (Matrix.of b).det ≠ 0 := by
  have h := Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of b)
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at h
  exact h

lemma set_indep (K : Type*) [NormedField K] (n : ℕ) :
    {b : Fin n → Fin n → K | LinearIndependent K b} = Inv K n := by
  ext b
  exact indep_iff_det b

/-- `one-sort`: the set of ordered bases of `ℂⁿ` is path connected. -/
theorem one_sort (n : ℕ) (_hn : 1 ≤ n) :
    IsPathConnected {b : Fin n → Fin n → ℂ | LinearIndependent ℂ b} := by
  rw [set_indep]
  refine ⟨(1 : Matrix (Fin n) (Fin n) ℂ), ?_, fun {M} hM => joined_complex M hM⟩
  show det (1 : Matrix (Fin n) (Fin n) ℂ) ≠ 0
  simp

section Real

variable {n : ℕ}

lemma same_sign {A B : Matrix (Fin n) (Fin n) ℝ} (h : JoinedIn (Inv ℝ n) A B) :
    0 < A.det * B.det := by
  obtain ⟨γ, hγ⟩ := h
  have hc : Continuous fun t => (γ t).det := γ.continuous.matrix_det
  have h0 : A.det ≠ 0 := by have := hγ 0; rwa [γ.source] at this
  have h1 : B.det ≠ 0 := by have := hγ 1; rwa [γ.target] at this
  rcases lt_or_gt_of_ne (mul_ne_zero h0 h1) with hlt | hgt
  swap
  · exact hgt
  exfalso
  have : (0 : ℝ) ∈ Set.range fun t => (γ t).det := by
    rcases mul_neg_iff.1 hlt with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact mem_range_of_exists_le_of_exists_ge hc
        ⟨1, by simpa using hb.le⟩ ⟨0, by simpa using ha.le⟩
    · exact mem_range_of_exists_le_of_exists_ge hc
        ⟨0, by simpa using ha.le⟩ ⟨1, by simpa using hb.le⟩
  obtain ⟨t, ht⟩ := this
  exact hγ t ht

lemma joined_flip (i j : Fin n) (hij : i ≠ j) :
    JoinedIn (Inv ℝ n) 1 (diagonal fun k => if k = i ∨ k = j then (-1 : ℝ) else 1) := by
  set T := transvection i j (1 : ℝ) * transvection j i (-1) * transvection i j 1 with hT
  have hTj : JoinedIn (Inv ℝ n) 1 T := by
    have h1 := joined_transvec (𝕜 := ℝ) (n := n) ⟨i, j, hij, 1⟩
    have h2 := joined_transvec (𝕜 := ℝ) (n := n) ⟨j, i, hij.symm, -1⟩
    simpa [TransvectionStruct.toMatrix, hT] using joined_mul (joined_mul h1 h2) h1
  have hTT : T * T = diagonal fun k => if k = i ∨ k = j then (-1 : ℝ) else 1 := by
    have hTeq : T = 1 - single i i 1 - single j j 1 + single i j 1 - single j i 1 := by
      simp only [hT, transvection, mul_add, add_mul, one_mul, mul_one,
        single_mul_single_same,
        single_mul_single_of_ne _ _ _ _ hij.symm, add_zero]
      simp only [← Matrix.single_neg]
      abel
    have hd : (diagonal fun k => if k = i ∨ k = j then (-1 : ℝ) else 1)
        = 1 - single i i 1 - single i i 1 - single j j 1 - single j j 1 := by
      ext a b
      simp only [Matrix.sub_apply, Matrix.one_apply, single_apply, diagonal_apply]
      by_cases hab : a = b
      · subst hab
        by_cases h1 : a = i
        · subst h1; simp [hij.symm]
        · by_cases h2 : a = j
          · subst h2; simp [hij, hij.symm]
          · simp [h1, h2, Ne.symm h1, Ne.symm h2]
      · have e1 : ¬(i = a ∧ i = b) := fun h => hab (h.1.symm.trans h.2)
        have e2 : ¬(j = a ∧ j = b) := fun h => hab (h.1.symm.trans h.2)
        simp [hab, e1, e2]
    rw [hTeq, hd]
    simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one,
      single_mul_single_same, single_mul_single_of_ne _ _ _ _ hij,
      single_mul_single_of_ne _ _ _ _ hij.symm, mul_one, sub_zero, add_zero]
    abel
  rw [← hTT]
  simpa using joined_mul hTj hTj

lemma joined_signs (s : Finset (Fin n)) (hs : Even s.card) :
    JoinedIn (Inv ℝ n) 1 (diagonal fun k => if k ∈ s then (-1 : ℝ) else 1) := by
  induction hk : s.card using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.notMem_empty, ite_false, diagonal_one]
      refine JoinedIn.refl ?_
      show det (1 : Matrix (Fin n) (Fin n) ℝ) ≠ 0
      simp
    have h2 : 1 < s.card := by
      have := Finset.card_pos.2 hne
      obtain ⟨r, hr⟩ := hs
      omega
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 h2
    set s' := (s.erase i).erase j with hs'
    have hj' : j ∈ s.erase i := Finset.mem_erase.2 ⟨hij.symm, hj⟩
    have hcard : s'.card + 2 = s.card := by
      have h1 := Finset.card_erase_add_one hi
      have h3 := Finset.card_erase_add_one hj'
      rw [hs']; omega
    have heven : Even s'.card := by
      obtain ⟨r, hr⟩ := hs
      exact ⟨r - 1, by omega⟩
    have h := joined_mul (ih s'.card (by omega) s' heven rfl) (joined_flip i j hij)
    rw [one_mul, diagonal_mul_diagonal] at h
    convert h using 2
    funext k
    by_cases h1 : k = i
    · subst h1; simp [hs', hi]
    by_cases h3 : k = j
    · subst h3; simp [hs', hj]
    simp [hs', h1, h3]

lemma joined_signs' (ε : Fin n → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hp : 0 < ∏ i, ε i) :
    JoinedIn (Inv ℝ n) 1 (diagonal ε) := by
  classical
  set s := Finset.univ.filter fun i => ε i = -1 with hs
  have he : ε = fun k => if k ∈ s then (-1 : ℝ) else 1 := by
    funext k
    rcases hε k with h | h
    · have : k ∉ s := by simp [hs, h]; norm_num
      rw [ite_eq_right this, h]
    · have : k ∈ s := by simp [hs, h]
      rw [ite_eq_left this, h]
  have heven : Even s.card := by
    rw [he, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const] at hp
    rcases Nat.even_or_odd s.card with h | h
    · exact h
    · rw [h.neg_one_pow] at hp
      norm_num at hp
  rw [he]
  exact joined_signs s heven

lemma joined_pos_diag (D : Fin n → ℝ) (hD : ∀ i, 0 < D i) :
    JoinedIn (Inv ℝ n) 1 (diagonal D) := by
  have h := joined_of_fun (𝕜 := ℝ) (n := n)
    (fun t : ℝ => diagonal fun i => (1 - t) + t * D i)
    (Continuous.matrix_diagonal (continuous_pi fun i => by fun_prop))
    (fun t ht => by
      rw [det_diagonal]
      refine Finset.prod_ne_zero_iff.2 fun i _ => ne_of_gt ?_
      rcases ht.1.eq_or_lt with h0 | h0
      · rw [← h0]; norm_num
      · have := mul_pos h0 (hD i)
        have := ht.2
        linarith)
  simpa using h

lemma joined_to_signs (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0) :
    ∃ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ JoinedIn (Inv ℝ n) (diagonal ε) M := by
  refine diagonal_transvection_induction_of_det_ne_zero
    (fun M => ∃ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ JoinedIn (Inv ℝ n) (diagonal ε) M)
    M hM ?_ ?_ ?_
  · intro D hD
    rw [det_diagonal, Finset.prod_ne_zero_iff] at hD
    have hD' : ∀ i, D i ≠ 0 := fun i => hD i (Finset.mem_univ _)
    refine ⟨fun i => if 0 < D i then 1 else -1, fun i => ?_, ?_⟩
    · dsimp only; split_ifs <;> simp
    have hs : JoinedIn (Inv ℝ n) (diagonal fun i => if 0 < D i then (1 : ℝ) else -1)
        (diagonal fun i => if 0 < D i then (1 : ℝ) else -1) := by
      refine JoinedIn.refl ?_
      show det _ ≠ 0
      rw [det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => by split_ifs <;> norm_num
    have h := joined_mul hs (joined_pos_diag (fun i => |D i|) fun i => abs_pos.2 (hD' i))
    rw [mul_one, diagonal_mul_diagonal] at h
    convert h using 2
    funext i
    split_ifs with hi
    · rw [abs_of_pos hi, one_mul]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 hi) (hD' i))]; ring
  · intro t
    exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simpa using joined_transvec t⟩
  · rintro A B - - ⟨ε, hε, hA⟩ ⟨δ, hδ, hB⟩
    refine ⟨fun i => ε i * δ i, fun i => ?_, by simpa using joined_mul hA hB⟩
    rcases hε i with h1 | h1 <;> rcases hδ i with h2 | h2 <;> simp [h1, h2]

lemma joined_real (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) (_hB : B.det ≠ 0)
    (h : 0 < A.det * B.det) : JoinedIn (Inv ℝ n) A B := by
  have pos : ∀ M : Matrix (Fin n) (Fin n) ℝ, 0 < M.det → JoinedIn (Inv ℝ n) 1 M := by
    intro M hM
    obtain ⟨ε, hε, hj⟩ := joined_to_signs M hM.ne'
    have hp : 0 < ∏ i, ε i := by
      have := same_sign hj
      rw [det_diagonal] at this
      exact pos_of_mul_pos_left this hM.le
    exact (joined_signs' ε hε hp).trans hj
  rcases lt_or_gt_of_ne hA with hAn | hAp
  · have hBn : B.det < 0 := by
      rcases mul_pos_iff.1 h with h' | h'
      · exact absurd h'.1 (not_lt.2 hAn.le)
      · exact h'.2
    have key : ∀ M : Matrix (Fin n) (Fin n) ℝ, M.det < 0 → JoinedIn (Inv ℝ n) (A * A) (A * M) := by
      intro M hM
      have h1 : JoinedIn (Inv ℝ n) 1 (A * A) := pos _ (by rw [det_mul]; exact mul_pos_of_neg_of_neg hAn hAn)
      have h2 : JoinedIn (Inv ℝ n) 1 (A * M) := pos _ (by rw [det_mul]; exact mul_pos_of_neg_of_neg hAn hM)
      exact h1.symm.trans h2
    have hinv : A⁻¹ * A = 1 := nonsing_inv_mul A (isUnit_iff_ne_zero.2 hA)
    have hi : JoinedIn (Inv ℝ n) A⁻¹ A⁻¹ := by
      refine JoinedIn.refl ?_
      exact (A.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.2 hA)).ne_zero
    have := joined_mul hi (key B hBn)
    rwa [← mul_assoc, ← mul_assoc, hinv, one_mul, one_mul] at this
  · have hBp : 0 < B.det := pos_of_mul_pos_right h hAp.le
    exact (pos A hAp).symm.trans (pos B hBp)

end Real

/-- `two-sorts`: the ordered bases of `ℝⁿ` have exactly two path components, told apart by the sign
of the determinant. -/
theorem two_sorts (n : ℕ) (hn : 1 ≤ n) :
    (∀ b c : Fin n → Fin n → ℝ, LinearIndependent ℝ b → LinearIndependent ℝ c →
      (JoinedIn {b : Fin n → Fin n → ℝ | LinearIndependent ℝ b} b c
        ↔ 0 < (Matrix.of b).det * (Matrix.of c).det)) ∧
    (∃ b c : Fin n → Fin n → ℝ, LinearIndependent ℝ b ∧ LinearIndependent ℝ c ∧
      ¬ JoinedIn {b : Fin n → Fin n → ℝ | LinearIndependent ℝ b} b c ∧
      ∀ d : Fin n → Fin n → ℝ, LinearIndependent ℝ d →
        JoinedIn {b : Fin n → Fin n → ℝ | LinearIndependent ℝ b} b d ∨
        JoinedIn {b : Fin n → Fin n → ℝ | LinearIndependent ℝ b} c d) := by
  have H : ∀ b c : Fin n → Fin n → ℝ, LinearIndependent ℝ b → LinearIndependent ℝ c →
      (JoinedIn {b : Fin n → Fin n → ℝ | LinearIndependent ℝ b} b c
        ↔ 0 < (Matrix.of b).det * (Matrix.of c).det) := by
    intro b c hb hc
    rw [set_indep]
    exact ⟨fun h => same_sign h,
      fun h => joined_real _ _ ((indep_iff_det b).1 hb) ((indep_iff_det c).1 hc) h⟩
  refine ⟨H, ?_⟩
  set P : Matrix (Fin n) (Fin n) ℝ := 1 with hP
  set N : Matrix (Fin n) (Fin n) ℝ :=
    diagonal fun k => if k = (⟨0, hn⟩ : Fin n) then -1 else 1 with hN
  have hPd : P.det = 1 := det_one
  have hNd : N.det = -1 := by
    rw [hN, det_diagonal, Finset.prod_ite_eq' Finset.univ]
    simp
  have iP : LinearIndependent ℝ (P : Fin n → Fin n → ℝ) :=
    (indep_iff_det _).2 (show P.det ≠ 0 by rw [hPd]; norm_num)
  have iN : LinearIndependent ℝ (N : Fin n → Fin n → ℝ) :=
    (indep_iff_det _).2 (show N.det ≠ 0 by rw [hNd]; norm_num)
  refine ⟨P, N, iP, iN, ?_, fun d hd => ?_⟩
  · rw [H _ _ iP iN]
    show ¬ 0 < P.det * N.det
    rw [hPd, hNd]; norm_num
  · rw [H _ _ iP hd, H _ _ iN hd]
    show 0 < P.det * (Matrix.of d).det ∨ 0 < N.det * (Matrix.of d).det
    rw [hPd, hNd]
    rcases lt_or_gt_of_ne ((indep_iff_det d).1 hd) with h | h
    · right; linarith
    · left; linarith

/-! ### Lines and tables -/

/-- `no-arrow-for-all-lines`: there is no continuous `r` without zeros with
`a (φ + π) = a φ`, where `a φ = r φ • (cos φ, sin φ)`. -/
theorem no_arrow_for_all_lines :
    ¬ ∃ r : ℝ → ℝ, Continuous r ∧ (∀ φ, r φ ≠ 0) ∧
      ∀ φ, (r (φ + Real.pi) * Real.cos (φ + Real.pi), r (φ + Real.pi) * Real.sin (φ + Real.pi))
        = (r φ * Real.cos φ, r φ * Real.sin φ) := by
  rintro ⟨r, hc, hz, h⟩
  have h0 := congrArg Prod.fst (h 0)
  simp at h0
  have : (0 : ℝ) ∈ Set.range r := by
    rcases lt_or_gt_of_ne (hz 0) with h1 | h1
    · exact mem_range_of_exists_le_of_exists_ge hc ⟨0, h1.le⟩ ⟨Real.pi, by linarith⟩
    · exact mem_range_of_exists_le_of_exists_ge hc ⟨Real.pi, by linarith⟩ ⟨0, h1.le⟩
  obtain ⟨t, ht⟩ := this
  exact hz t ht

/-- `same-table`: a real matrix that is the same in every basis is a multiple of the identity. -/
theorem same_table (n : ℕ) (_hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P → P⁻¹ * A * P = A) :
    ∃ c : ℝ, A = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hcomm : ∀ t : TransvectionStruct (Fin n) ℝ, Commute t.toMatrix A := by
    intro t
    have hdet : IsUnit t.toMatrix.det := by rw [t.det]; exact isUnit_one
    have h1 := h t.toMatrix ((isUnit_iff_isUnit_det _).2 hdet)
    have h2 := congrArg (fun M => t.toMatrix * M) h1
    simp only [← mul_assoc, mul_nonsing_inv _ hdet, one_mul] at h2
    exact h2.symm
  obtain ⟨c, hc⟩ := mem_range_scalar_of_commute_transvectionStruct hcomm
  exact ⟨c, by rw [← hc, scalar_apply, smul_one_eq_diagonal]⟩

end Arche.Lessons.Claims.P3082B02
