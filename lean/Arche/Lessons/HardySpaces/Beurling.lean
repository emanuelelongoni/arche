import Arche.Lessons.HardySpaces.InnerMul

/-! # Beurling's theorem on the subspaces that the shift preserves -/

open MeasureTheory Filter Topology Set Metric Complex ComplexConjugate
open scoped ENNReal NNReal Real

namespace Arche.Lessons.HardySpaces.Beurling
noncomputable section
open Boundary Blaschke BlaschkeProduct HTwo Approach InnerMul Series

variable {θ f : ℂ → ℂ} {x y : L} {M : Submodule ℂ L}

/-- The functions `θ h` with `h ∈ H²`. -/
abbrev Mult (θ : ℂ → ℂ) (f : ℂ → ℂ) : Prop := ∃ h, MemH 2 h ∧ ∀ z ∈ D, f z = θ z * h z

lemma mult_iff (h : Inner θ) : Mult θ (fn x) ↔ x ∈ LinearMap.range (mul θ h).toLinearMap := by
  constructor
  · rintro ⟨g, hg, e⟩
    refine ⟨toL g hg, ext_fn fun z hz => ?_⟩
    change fn (mul θ h (toL g hg)) z = _
    rw [fn_mul h _ hz, fn_toL hg hz, e z hz]
  · rintro ⟨y, rfl⟩
    exact ⟨fn y, memH_fn y, fun z hz => fn_mul h y hz⟩

/-! ### Step 1 -/

lemma ratio {θ₁ : ℂ → ℂ} (h : Inner θ) (h₁ : Inner θ₁) (k : ℂ → ℂ) (hk : MemH 2 k)
    (e : ∀ z ∈ D, θ z = θ₁ z * k z) : ∀ z ∈ D, ‖k z‖ ≤ 1 := by
  obtain ⟨t, b, n⟩ := inner_bdry h
  obtain ⟨t₁, b₁, n₁⟩ := inner_bdry h₁
  obtain ⟨s, bk⟩ := exists_bdry two_ne_zero hk
  refine (inner_of hk bk ?_).2
  filter_upwards [b, b₁, bk, n, n₁] with ζ a1 a2 a3 a4 a5
  have := tendsto_nhds_unique a1 ((a2.mul a3).congr' (near.mono fun r hr => (e _ (rcirc hr ζ)).symm))
  rw [this, norm_mul, a5, one_mul] at a4
  exact a4

lemma inner_nz (h : Inner θ) : ∃ z ∈ D, θ z ≠ 0 := by
  by_contra c
  push Not at c
  obtain ⟨t, b, n⟩ := inner_bdry h
  obtain ⟨ζ, h1, h2⟩ := (b.and n).exists
  have := tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (near.mono fun r hr =>
    (c _ (rcirc hr ζ)).symm))
  rw [this, norm_zero] at h2
  exact zero_ne_one h2

/-- Uniqueness of the inner function. -/
lemma unique {θ₁ : ℂ → ℂ} (h : Inner θ) (h₁ : Inner θ₁) (e : ∀ f, Mult θ f ↔ Mult θ₁ f) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ D, θ z = c * θ₁ z := by
  have one : MemH 2 fun _ => (1 : ℂ) := memH_mono le_top inner_one.1
  obtain ⟨k, hk, ek⟩ := (e θ).mp ⟨fun _ => 1, one, fun z _ => (mul_one _).symm⟩
  obtain ⟨k₁, hk₁, ek₁⟩ := (e θ₁).mpr ⟨fun _ => 1, one, fun z _ => (mul_one _).symm⟩
  have l := ratio h h₁ k hk ek
  have l₁ := ratio h₁ h k₁ hk₁ ek₁
  obtain ⟨w, hw, nw⟩ := inner_nz h
  have p : k₁ w * k w = 1 := by
    have := ek w hw
    rw [ek₁ w hw, mul_assoc] at this
    exact mul_left_cancel₀ nw (by rw [← this, mul_one])
  have big : 1 ≤ ‖k w‖ := by
    have : ‖k₁ w‖ * ‖k w‖ = 1 := by rw [← norm_mul, p, norm_one]
    nlinarith [l w hw, l₁ w hw, norm_nonneg (k w), norm_nonneg (k₁ w)]
  obtain ⟨c1, c2⟩ := const_of_max hk.1 l hw big
  exact ⟨k w, c1, fun z hz => by rw [ek z hz, c2 z hz, mul_comm]⟩

/-! ### Step 2 -/

/-- `z M` is not `M`: look at the smallest order of a zero at `0`. -/
lemma smaller (hM : M ≠ ⊥) : ∃ x ∈ M, x ∉ M.map S.toLinearMap := by
  classical
  have ex : ∃ j : ℕ, ∃ x ∈ M, x j ≠ 0 := by
    obtain ⟨x, hx, h0⟩ := (Submodule.ne_bot_iff M).mp hM
    by_contra c
    push Not at c
    exact h0 (by ext j; exact c j x hx)
  obtain ⟨x, hx, h⟩ := Nat.find_spec ex
  refine ⟨x, hx, ?_⟩
  rintro ⟨y, hy, rfl⟩
  change S y _ ≠ 0 at h
  rcases hj : Nat.find ex with _ | j
  · rw [hj] at h; exact h (S_zero y)
  · rw [hj, S_succ] at h
    exact Nat.find_min ex (m := j) (by omega) ⟨y, hy, h⟩

lemma Sn_mem (hS : ∀ x ∈ M, S x ∈ M) (hx : x ∈ M) (n : ℕ) : Sn n x ∈ M := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Sn_succ]; exact hS _ ih

lemma Sn_map (hS : ∀ x ∈ M, S x ∈ M) (hx : x ∈ M) (n : ℕ) : Sn (n + 1) x ∈ M.map S.toLinearMap := by
  rw [Sn_succ]; exact ⟨_, Sn_mem hS hx n, rfl⟩

lemma prod_int (x y : L) : Integrable (fun ζ => bs y ζ * conj (bs x ζ)) m := by
  have := (bs_mem y).integrable_mul (bs_mem x).star
  exact this

/-- `⟨z^n x, y⟩` is a coefficient of `y^* conj(x^*)`. -/
lemma coeff_left (n : ℕ) (x y : L) :
    inner ℂ (Sn n x) y = coeff (fun ζ => bs y ζ * conj (bs x ζ)) n := by
  rw [inner_bs, coeff]
  refine integral_congr_ae ?_
  filter_upwards [bs_Sn n x] with ζ h
  have : conj (ζ : ℂ) = (ζ : ℂ)⁻¹ := (Circle.coe_inv_eq_conj ζ).symm.trans (Circle.coe_inv ζ)
  simp only [h, map_mul, map_pow, this, zpow_neg, zpow_natCast, inv_pow]
  ring

lemma coeff_right (n : ℕ) (x y : L) :
    inner ℂ x (Sn n y) = coeff (fun ζ => bs y ζ * conj (bs x ζ)) (-n) := by
  rw [inner_bs, coeff]
  refine integral_congr_ae ?_
  filter_upwards [bs_Sn n y] with ζ h
  simp only [h, neg_neg, zpow_natCast]
  ring

/-- Step 2. An inner function in `M`, orthogonal to `z M`. -/
lemma step_two (cM : IsClosed (M : Set L)) (hM : M ≠ ⊥) (hS : ∀ x ∈ M, S x ∈ M) :
    ∃ t ∈ M, Inner (fn t) ∧ ∀ y ∈ M.map S.toLinearMap, inner ℂ t y = 0 := by
  let N := M.map S.toLinearMap
  have cN : IsClosed (N : Set L) := by
    have := S.isometry.isClosedEmbedding.isClosedMap _ cM
    have e : (N : Set L) = S '' (M : Set L) := by ext; simp [N]
    rw [e]; exact this
  have : CompleteSpace N := cN.completeSpace_coe
  obtain ⟨x, hx, hN⟩ := smaller hM
  let v := x - N.starProjection x
  have NM : N ≤ M := by rintro _ ⟨y, hy, rfl⟩; exact hS y hy
  have pN : N.starProjection x ∈ N := Submodule.starProjection_apply_mem _ _
  have vM : v ∈ M := M.sub_mem hx (NM pN)
  have v0 : v ≠ 0 := fun h => hN (by rw [sub_eq_zero.mp h]; exact pN)
  have orth : ∀ y ∈ N, inner ℂ v y = 0 := fun y hy =>
    (Submodule.mem_orthogonal' _ _).mp (Submodule.sub_starProjection_mem_orthogonal x) y hy
  let t : L := ((‖v‖ : ℂ)⁻¹) • v
  have t1 : ‖t‖ = 1 := by
    have : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr v0
    simp [t, norm_smul, this]
  have tM : t ∈ M := M.smul_mem _ vM
  have ot : ∀ y ∈ N, inner ℂ t y = 0 := fun y hy => by simp [t, inner_smul_left, orth y hy]
  refine ⟨t, tM, ?_, ot⟩
  let w : Circle → ℂ := fun ζ => bs t ζ * conj (bs t ζ)
  have iw : Integrable w m := prod_int t t
  have wn : ∀ n : ℕ, 1 ≤ n → coeff w (-n) = 0 := fun n hn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [← coeff_right]; exact ot _ (Sn_map hS tM k)
  have wp : ∀ n : ℕ, 1 ≤ n → coeff w n = 0 := fun n hn => by
    rw [← coeff_left, ← inner_conj_symm, coeff_right]
    rw [show coeff _ (-(n : ℤ)) = 0 from wn n hn, map_zero]
  have w0 : coeff w 0 = 1 := by
    have := coeff_left 0 t t
    simp only [Sn, Function.iterate_zero, id_eq] at this
    rw [inner_self_eq_norm_sq_to_K, t1] at this
    simpa using this.symm
  have z : ∀ᵐ ζ ∂m, w ζ - 1 = 0 := by
    refine Poisson.zero_of_coeff (iw.sub (integrable_const 1)) fun n => ?_
    have i1 : Integrable (fun ζ => w ζ * (ζ : ℂ) ^ (-n)) m :=
      iw.mul_bdd (c := 1) (cont_zpow _).aestronglyMeasurable
        (ae_of_all _ fun ζ => (norm_zpow ζ _).le)
    have : coeff (fun ζ => w ζ - 1) n = coeff w n - if n = 0 then 1 else 0 := by
      simp only [coeff, sub_mul, one_mul]
      rw [integral_sub i1 (cont_int (cont_zpow _)), Series.mono]
      simp
    rw [this]
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · rcases k with _ | k
      · simp [w0]
      · rw [wp _ (by omega)]; simp; omega
    · rcases k with _ | k
      · simp [w0]
      · rw [wn _ (by omega)]; simp; omega
  refine (inner_of (memH_fn t) (bs_bdry t) (z.mono fun ζ h => ?_)).1
  have h1 : bs t ζ * conj (bs t ζ) = 1 := sub_eq_zero.mp h
  rw [mul_conj, normSq_eq_norm_sq] at h1
  have h2 : ‖bs t ζ‖ ^ 2 = 1 := by exact_mod_cast h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2

/-! ### Step 3 -/

/-- The polynomials are dense in `H²`, so `θ H² ⊆ M` if `z^n θ ∈ M` for all `n`. -/
lemma range_le (cM : IsClosed (M : Set L)) (h : Inner θ) {t : L} (e : ∀ z ∈ D, fn t z = θ z)
    (hn : ∀ n, Sn n t ∈ M) : LinearMap.range (mul θ h).toLinearMap ≤ M := by
  rintro _ ⟨x, rfl⟩
  have s := (lp.hasSum_single (p := 2) (by simp) x).mapL (mul θ h).toContinuousLinearMap
  refine cM.mem_of_tendsto s (Eventually.of_forall fun F => M.sum_mem fun n _ => ?_)
  have : mul θ h (lp.single 2 n (x n)) = x n • Sn n t := ext_fn fun z hz => by
    rw [fn_mul h _ hz, fn_smul _ _ hz, fn_Sn _ _ hz, fn_single, e z hz]; ring
  exact this ▸ M.smul_mem _ (hn n)

/-- Part (a), existence. -/
lemma exists_inner (cM : IsClosed (M : Set L)) (hM : M ≠ ⊥) (hS : ∀ x ∈ M, S x ∈ M) :
    ∃ θ, ∃ h : Inner θ, M = LinearMap.range (mul θ h).toLinearMap := by
  obtain ⟨t, tM, it, orth⟩ := step_two cM hM hS
  let R := LinearMap.range (mul (fn t) it).toLinearMap
  have sub : R ≤ M := range_le cM it (fun _ _ => rfl) (Sn_mem hS tM)
  refine ⟨fn t, it, le_antisymm (fun x hx => ?_) sub⟩
  have cR : IsClosed (R : Set L) := closed_range it
  have : CompleteSpace R := cR.completeSpace_coe
  have pR : R.starProjection x ∈ R := Submodule.starProjection_apply_mem _ _
  let h := x - R.starProjection x
  have hM' : h ∈ M := M.sub_mem hx (sub pR)
  have ho : ∀ y ∈ R, inner ℂ y h = 0 := fun y hy =>
    (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal x) y hy
  have SR : ∀ n, Sn n t ∈ R := fun n => by
    refine ⟨lp.single 2 n 1, ext_fn fun z hz => ?_⟩
    change fn (mul (fn t) it (lp.single 2 n 1)) z = _
    rw [fn_mul it _ hz, fn_single, fn_Sn _ _ hz]; ring
  have z : ∀ᵐ ζ ∂m, bs h ζ * conj (bs t ζ) = 0 := by
    refine Poisson.zero_of_coeff (prod_int t h) fun n => ?_
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [← coeff_left]; exact ho _ (SR k)
    · rcases k with _ | k
      · have := ho _ (SR 0)
        rw [coeff_left] at this; simpa using this
      · rw [← coeff_right]; exact orth _ (Sn_map hS hM' k)
  obtain ⟨s, bt, nt⟩ := inner_bdry it
  have h0 : h = 0 := eq_zero_of_bs (by
    filter_upwards [z, bdry_unique (bs_bdry t) bt, nt] with ζ a1 a2 a3
    refine (mul_eq_zero.mp a1).resolve_right fun a4 => ?_
    rw [map_eq_zero, a2] at a4
    rw [a4, norm_zero] at a3
    exact zero_ne_one a3)
  rw [sub_eq_zero.mp h0]; exact pR

/-! ### Step 4 -/

/-- The multiples `p f` with polynomials `p`. -/
def Pol (x : L) : Submodule ℂ L := Submodule.span ℂ (range fun n => Sn n x)

lemma pol_ex (x : L) (p : Polynomial ℂ) : ∃ y ∈ Pol x, ∀ z ∈ D, fn y z = p.eval z * fn x z := by
  refine ⟨p.sum fun n c => c • Sn n x, Submodule.sum_mem _ fun n _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩), fun z hz => ?_⟩
  have key : ∀ F : Finset ℕ, fn (∑ n ∈ F, p.coeff n • Sn n x : L) z =
      (∑ n ∈ F, p.coeff n * z ^ n) * fn x z := fun F => by
    induction F using Finset.induction_on with
    | empty => simp [fn]
    | insert n F hn ih =>
      rw [Finset.sum_insert hn, Finset.sum_insert hn, fn_add _ _ hz, ih, fn_smul _ _ hz,
        fn_Sn _ _ hz]; ring
  rw [Polynomial.eval_eq_sum, Polynomial.sum, Polynomial.sum, key]

lemma pol_iff : y ∈ Pol x ↔ ∃ p : Polynomial ℂ, ∀ z ∈ D, fn y z = p.eval z * fn x z := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n, rfl⟩ := hy
      exact ⟨Polynomial.X ^ n, fun z hz => by simp [fn_Sn n x hz]⟩
    | zero => exact ⟨0, fun z hz => by simp [fn]⟩
    | add u v _ _ hu hv =>
      obtain ⟨p, hp⟩ := hu
      obtain ⟨q, hq⟩ := hv
      exact ⟨p + q, fun z hz => by rw [fn_add _ _ hz, hp z hz, hq z hz, Polynomial.eval_add, add_mul]⟩
    | smul c u _ hu =>
      obtain ⟨p, hp⟩ := hu
      exact ⟨Polynomial.C c * p, fun z hz => by
        rw [fn_smul _ _ hz, hp z hz, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc]⟩
  · rintro ⟨p, hp⟩
    obtain ⟨w, hw, e⟩ := pol_ex x p
    rwa [ext_fn fun z hz => (hp z hz).trans (e z hz).symm]

/-- The multiples `p f` are dense in `H²`. -/
def Dense (f : ℂ → ℂ) : Prop := ∀ g, MemH 2 g → ∀ ε : ℝ≥0∞, 0 < ε →
  ∃ p : Polynomial ℂ, hnorm 2 (fun z => g z - p.eval z * f z) < ε

lemma hnorm_congr {f g : ℂ → ℂ} (h : EqOn f g D) (p : ℝ≥0∞) : hnorm p f = hnorm p g :=
  iSup_congr fun r => iSup_congr fun hr => by rw [show dil f r = dil g r from funext fun ζ => h (rcirc hr ζ)]

lemma fn_sub (x y : L) {z : ℂ} (hz : z ∈ D) : fn (x - y : L) z = fn x z - fn y z := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ y, fn_add _ _ hz, fn_smul _ _ hz]; ring

lemma dense_iff : Dense (fn x) ↔ (Pol x).topologicalClosure = ⊤ := by
  have key : ∀ (y w : L), hnorm 2 (fun z => fn y z - fn w z) = edist y w := fun y w => by
    rw [hnorm_congr (g := fn (y - w : L)) (fun z hz => (fn_sub y w hz).symm), hnorm_fn,
      eDist_eq_eNorm_sub]
  rw [Submodule.eq_top_iff']
  constructor
  · intro h y
    refine EMetric.mem_closure_iff.mpr fun ε he => ?_
    obtain ⟨p, hp⟩ := h _ (memH_fn y) ε he
    obtain ⟨w, hw, e⟩ := pol_ex x p
    refine ⟨w, hw, ?_⟩
    rw [← key]
    refine lt_of_le_of_lt (le_of_eq (hnorm_congr (fun z hz => ?_) 2)) hp
    simp only [e z hz]
  · intro h g hg ε he
    obtain ⟨w, hw, lt⟩ := EMetric.mem_closure_iff.mp (h (toL g hg)) ε he
    obtain ⟨p, hp⟩ := pol_iff.mp hw
    refine ⟨p, lt_of_le_of_lt (le_of_eq (hnorm_congr (fun z hz => ?_) 2)) ((key _ _).trans_lt lt)⟩
    simp only [fn_toL hg hz, hp z hz]

lemma pol_shift : ∀ y ∈ Pol x, S y ∈ Pol x := by
  intro y hy
  obtain ⟨p, hp⟩ := pol_iff.mp hy
  exact pol_iff.mpr ⟨Polynomial.X * p, fun z hz => by
    rw [fn_S _ hz, hp z hz, Polynomial.eval_mul, Polynomial.eval_X, mul_assoc]⟩

lemma closure_shift : ∀ y ∈ (Pol x).topologicalClosure, S y ∈ (Pol x).topologicalClosure :=
  fun _ hy => map_mem_closure S.continuous hy fun _ h => pol_shift _ h

lemma P0 (k : Circle → ℝ) : PI k 0 = ∫ ζ, k ζ ∂m := by simp [PI, P]

/-- The boundary functions of `f = θ g`. -/
lemma same_abs (h : Inner θ) {g : ℂ → ℂ} {fs gs : Circle → ℂ} (e : ∀ z ∈ D, f z = θ z * g z)
    (bf : IsBdry f fs) (bg : IsBdry g gs) : ∀ᵐ ζ ∂m, ‖fs ζ‖ = ‖gs ζ‖ := by
  obtain ⟨t, b, n⟩ := inner_bdry h
  filter_upwards [b, bf, bg, n] with ζ a1 a2 a3 a4
  have := tendsto_nhds_unique a2 ((a1.mul a3).congr' (near.mono fun r hr => (e _ (rcirc hr ζ)).symm))
  rw [this, norm_mul, a4, one_mul]

/-- Step 4, for an outer function. -/
lemma dense_of_outer (o : Outer (fn x)) (x0 : x ≠ 0) : (Pol x).topologicalClosure = ⊤ := by
  let M := (Pol x).topologicalClosure
  have xM : x ∈ M := (Pol x).le_topologicalClosure (Submodule.subset_span ⟨0, rfl⟩)
  obtain ⟨θ, h, e⟩ := exists_inner (M := M) (Pol x).isClosed_topologicalClosure
    (fun h => x0 (by simpa [h] using xM)) closure_shift
  obtain ⟨g, hg, eg⟩ := (mult_iff h).mpr (e ▸ xM)
  obtain ⟨k, ok⟩ := o
  obtain ⟨fs, bf, nf⟩ := (Outer.outer.2.1 k _ ok).1
  obtain ⟨gs, bg⟩ := exists_bdry two_ne_zero hg
  have ab := same_abs h eg bf bg
  obtain ⟨hk, c, hc, eF⟩ := ok
  have D0 : (0 : ℂ) ∈ D := by simp [D]
  have f0 : ‖fn x 0‖ = Real.exp (∫ ζ, k ζ ∂m) := by
    rw [eF D0, Outer.norm_outer hk D0, hc, one_mul, P0]
  have fne : fn x 0 ≠ 0 := norm_ne_zero_iff.mp (f0 ▸ (Real.exp_pos _).ne')
  have gne : g 0 ≠ 0 := fun h => fne (by rw [eg 0 D0, h, mul_zero])
  have le : ‖g 0‖ ≤ ‖fn x 0‖ := by
    have := (Outer.part_a two_ne_zero hg ⟨0, D0, gne⟩ bg).2.2 0 D0
    rw [P0] at this
    rw [f0]
    refine this.trans (le_of_eq ?_)
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [nf, ab] with ζ h1 h2
    rw [← h2, h1, Real.log_exp]
  have big : 1 ≤ ‖θ 0‖ := by
    rw [eg 0 D0, norm_mul] at le
    exact le_of_mul_le_mul_right (by rwa [one_mul]) (norm_pos_iff.mpr gne)
  obtain ⟨c1, c2⟩ := const_of_max h.1.1 (inner_le h) D0 big
  have cne : θ 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [c1]; exact one_ne_zero)
  refine (Submodule.eq_top_iff' ).mpr fun y => ?_
  change y ∈ M
  rw [e]
  refine ⟨(θ 0)⁻¹ • y, ext_fn fun z hz => ?_⟩
  change fn (mul θ h _) z = _
  rw [fn_mul h _ hz, fn_smul _ _ hz, c2 z hz, mul_inv_cancel_left₀ cne]

/-- Step 4, the converse. -/
lemma outer_of_dense (x0 : ∃ z ∈ D, fn x z ≠ 0) (de : (Pol x).topologicalClosure = ⊤) :
    Outer (fn x) := by
  obtain ⟨θ, F, iθ, ⟨ik, d, hd, eF⟩, HF, -, -, eθ⟩ :=
    divide_outer two_ne_zero (memH_fn x) x0 (bs_bdry x)
  have xR : x ∈ LinearMap.range (mul θ iθ).toLinearMap := (mult_iff iθ).mp ⟨F, HF, eθ⟩
  have RS : ∀ y ∈ LinearMap.range (mul θ iθ).toLinearMap, S y ∈ LinearMap.range (mul θ iθ).toLinearMap := by
    rintro _ ⟨y, rfl⟩
    refine ⟨S y, ext_fn fun z hz => ?_⟩
    change fn (mul θ iθ (S y)) z = fn (S (mul θ iθ y)) z
    rw [fn_mul iθ _ hz, fn_S _ hz, fn_S _ hz, fn_mul iθ _ hz]; ring
  have top : LinearMap.range (mul θ iθ).toLinearMap = ⊤ := by
    rw [eq_top_iff, ← de]
    refine Submodule.topologicalClosure_minimal _ ?_ (closed_range iθ)
    exact Submodule.span_le.mpr (by rintro _ ⟨n, rfl⟩; exact Sn_mem RS xR n)
  obtain ⟨c, hc, ec⟩ := unique iθ inner_one fun f => ⟨fun ⟨g, hg, e⟩ =>
      ⟨fun z => θ z * g z, mul_mem iθ hg, fun z hz => by rw [e z hz, one_mul]⟩, fun ⟨g, hg, e⟩ => by
    obtain ⟨u, hu, eu⟩ := (mult_iff iθ (x := toL g hg)).mpr (top ▸ Submodule.mem_top)
    exact ⟨u, hu, fun z hz => by rw [e z hz, one_mul, ← eu z hz, fn_toL hg hz]⟩⟩
  refine ⟨_, ik, c * d, by rw [norm_mul, hc, hd, one_mul], fun z hz => ?_⟩
  rw [eθ z hz, ec z hz, mul_one, eF hz]
  simp only [HardySpaces.outer, mul_assoc]

/-- `ana.hardy.beurling.proof`. The Hilbert space `H²` is `HTwo.L`, with `fn x` the function that
belongs to `x`. Part (a): a closed subspace `M ≠ 0` of `H²` that the shift preserves is `θ H²` with
an inner function `θ`, which is unique up to a constant factor of absolute value `1`; conversely
`θ H²` is a closed subspace that the shift preserves. Part (b): for `f ∈ H²`, not `0`, the functions
`p f` with polynomials `p` are dense in `H²` if and only if `f` is an outer function. -/
theorem beurling :
    (∀ M : Submodule ℂ L, IsClosed (M : Set L) → M ≠ ⊥ →
      (∀ x ∈ M, ∀ y : L, (∀ z ∈ D, fn y z = z * fn x z) → y ∈ M) →
      ∃ θ, Inner θ ∧ ∀ x : L, x ∈ M ↔ ∃ h, MemH 2 h ∧ ∀ z ∈ D, fn x z = θ z * h z) ∧
    (∀ θ θ₁, Inner θ → Inner θ₁ → (∀ f : ℂ → ℂ, (∃ h, MemH 2 h ∧ ∀ z ∈ D, f z = θ z * h z) ↔
        ∃ h, MemH 2 h ∧ ∀ z ∈ D, f z = θ₁ z * h z) →
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ D, θ z = c * θ₁ z) ∧
    (∀ θ, Inner θ → ∃ M : Submodule ℂ L, IsClosed (M : Set L) ∧
      (∀ x : L, x ∈ M ↔ ∃ h, MemH 2 h ∧ ∀ z ∈ D, fn x z = θ z * h z) ∧
      ∀ x ∈ M, ∀ y : L, (∀ z ∈ D, fn y z = z * fn x z) → y ∈ M) ∧
    ∀ f, MemH 2 f → (∃ z ∈ D, f z ≠ 0) →
      ((∀ g, MemH 2 g → ∀ ε : ℝ≥0∞, 0 < ε →
        ∃ p : Polynomial ℂ, hnorm 2 (fun z => g z - p.eval z * f z) < ε) ↔ Outer f) := by
  refine ⟨fun M cM hM hS => ?_, fun θ θ₁ h h₁ e => unique h h₁ e, fun θ h => ?_, fun f hf nz => ?_⟩
  · obtain ⟨θ, h, e⟩ := exists_inner cM hM fun x hx => hS x hx _ fun z hz => fn_S x hz
    exact ⟨θ, h, fun x => by rw [e]; exact (mult_iff h).symm⟩
  · refine ⟨LinearMap.range (mul θ h).toLinearMap, closed_range h, fun x => (mult_iff h).symm,
      fun x hx y e => (mult_iff h).mp ?_⟩
    obtain ⟨g, hg, eg⟩ := (mult_iff h).mpr hx
    exact ⟨fun z => z * g z, mul_mem inner_id hg, fun z hz => by rw [e z hz, eg z hz]; ring⟩
  · have ef : EqOn (fn (toL f hf)) f D := fun z hz => fn_toL hf hz
    have nz' : ∃ z ∈ D, fn (toL f hf) z ≠ 0 := by
      obtain ⟨z, hz, h⟩ := nz; exact ⟨z, hz, by rwa [ef hz]⟩
    have x0 : toL f hf ≠ 0 := by
      rintro h; obtain ⟨z, hz, h1⟩ := nz'; rw [h] at h1; exact h1 (by simp [fn])
    have oi : Outer (fn (toL f hf)) ↔ Outer f :=
      ⟨fun ⟨k, hk, c, hc, e⟩ => ⟨k, hk, c, hc, ef.symm.trans e⟩,
        fun ⟨k, hk, c, hc, e⟩ => ⟨k, hk, c, hc, ef.trans e⟩⟩
    have di : Dense f ↔ Dense (fn (toL f hf)) := by
      refine forall₂_congr fun g hg => forall₂_congr fun ε he => exists_congr fun p => ?_
      have : EqOn (fun z => g z - p.eval z * fn (toL f hf) z) (fun z => g z - p.eval z * f z) D :=
        fun z hz => by simp only [ef hz]
      rw [hnorm_congr this]
    rw [← oi]
    refine di.trans (dense_iff.trans ⟨outer_of_dense nz', fun o => dense_of_outer o x0⟩)

end
end Arche.Lessons.HardySpaces.Beurling
