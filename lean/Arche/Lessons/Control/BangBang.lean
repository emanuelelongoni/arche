import Arche.Lessons.Control.Reachable
import Arche.Lessons.Control.ExpPoly
import Arche.Lessons.Control.Kalman
/-! # Time-optimal controls (`ana.control.bang-bang.proof`) -/
open Matrix NormedSpace MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
namespace Arche.Lessons.Control.BangBang
open Shared Reachable
variable {n m : ℕ} {T : ℝ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)

/-- The column `bᵢ` as a matrix with one column. -/
def column (i : Fin m) : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun j _ => B j i

/-- The function `ηᵀe^{-tA}bᵢ`. -/
def switch (η : V n) (i : Fin m) (t : ℝ) : ℝ := η ⬝ᵥ exp (t • -A) *ᵥ B.col i

/-- The times in which an admissible control steers `x₀` to `0`. -/
def Times (x₀ : V n) : Set ℝ := {T | 0 ≤ T ∧ ∃ u, Admissible T u ∧ Steers A B T u x₀ 0}

/-- `f` is almost everywhere constant, with the value `1` or `-1`, on each interval in `[0,T]`
that contains no point of `S`. -/
def Pieces (T : ℝ) (S : Finset ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ a b, 0 ≤ a → a < b → b ≤ T → (∀ s ∈ S, s ∉ Ioo a b) →
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ᵐ t ∂volume.restrict (Ioo a b), f t = ε

/-- The formula in (b). -/
def Law (T : ℝ) (η : V n) (u : ℝ → V m) : Prop :=
  ∀ i, ∀ᵐ t ∂mu T, (0 < switch A B η i t → u t i = 1) ∧ (switch A B η i t < 0 → u t i = -1)

variable {A B}

lemma times_iff {x₀ : V n} (hT : 0 ≤ T) : T ∈ Times A B x₀ ↔ -x₀ ∈ K A B T :=
  ⟨fun h => ((reachable A B).1 T hT x₀).2.mp h.2, fun h => ⟨hT, ((reachable A B).1 T hT x₀).2.mpr h⟩⟩

/-! ### Step 1 -/

lemma leastTime {x₀ : V n} (h0 : x₀ ≠ 0) (h : (Times A B x₀).Nonempty) :
    ∃ T, 0 < T ∧ IsLeast (Times A B x₀) T := by
  have bdd : BddBelow (Times A B x₀) := ⟨0, fun t ht => ht.1⟩
  have pos : 0 ≤ sInf (Times A B x₀) := le_csInf h fun t ht => ht.1
  obtain ⟨t, -, lim, ht⟩ := exists_seq_tendsto_sInf h bdd
  have mem : -x₀ ∈ K A B (sInf (Times A B x₀)) :=
    (reachable A B).2.2.1 _ pos t (fun _ => -x₀) _ (fun k => (ht k).1) lim
      (fun k => (times_iff (ht k).1).mp (ht k)) tendsto_const_nhds
  refine ⟨_, lt_of_le_of_ne pos fun e => ?_, (times_iff pos).mpr mem, fun t ht => csInf_le bdd ht⟩
  rw [← e] at mem
  obtain ⟨u, -, hu⟩ := mem
  rw [reach, intervalIntegral.integral_same] at hu
  exact h0 (neg_eq_zero.mp hu.symm)

/-! ### Step 2 -/

variable (A B) in
lemma switchContinuous (η : V n) (i : Fin m) : Continuous (switch A B η i) :=
  continuousOn_univ.mp (ExpPoly.orbitAnalytic (-A) η (B.col i)).continuousOn

lemma integrand (η : V n) (v : V m) (t : ℝ) :
    η ⬝ᵥ exp (t • -A) *ᵥ (B *ᵥ v) = ∑ i, switch A B η i t * v i := by
  rw [mulVec_mulVec _ (exp (t • -A)), dotProduct_mulVec, dotProduct]
  rfl

lemma dot_reach (hT : 0 ≤ T) (η : V n) {v : ℝ → V m} (hv : Admissible T v) :
    η ⬝ᵥ reach A B T v = ∫ t, ∑ i, switch A B η i t * v t i ∂mu T := by
  let L : V n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun y => η ⬝ᵥ y
      map_add' := dotProduct_add η
      map_smul' := fun c y => dotProduct_smul c η y }
  rw [mu, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  have := L.intervalIntegral_comp_comm (hv.int A B hT)
  refine this.symm.trans (intervalIntegral.integral_congr fun t _ => ?_)
  exact integrand η (v t) t

lemma productInt (η : V n) {v : ℝ → V m} (hv : Admissible T v) (i : Fin m) :
    Integrable (fun t => switch A B η i t * v t i) (mu T) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    (switchContinuous A B η i).continuousOn
  have h : MemLp (switch A B η i) 2 (mu T) :=
    MemLp.of_bound (switchContinuous A B η i).aestronglyMeasurable C
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hC))
  exact h.integrable_mul (hv.isControl.entry i)

/-- `-x₀` is a boundary point of `K(T⋆)`, so there is a supporting vector `η ≠ 0`. -/
lemma support {x₀ : V n} (hT : 0 < T) (h : IsLeast (Times A B x₀) T) :
    ∃ η : V n, η ≠ 0 ∧ ∀ y ∈ K A B T, η ⬝ᵥ y ≤ η ⬝ᵥ -x₀ := by
  have bd : -x₀ ∉ interior (K A B T) := by
    intro hi
    obtain ⟨S, S0, ST, hS⟩ := (reachable A B).2.2.2 T hT _ hi
    exact absurd (h.2 ((times_iff S0).mpr hS)) (not_le.mpr ST)
  rw [← mem_compl_iff, ← closure_compl, mem_closure_iff_seq_limit] at bd
  obtain ⟨z, hz, lz⟩ := bd
  obtain ⟨η, ne, sep⟩ := normals (C := fun _ => K A B T) (fun _ => convex A B hT.le)
    (fun _ => closed A B hT.le) (fun _ => ⟨0, zero_mem A B⟩) hz lz
  exact ⟨η, ne, fun y hy => sep (fun _ => y) y (fun _ => hy) tendsto_const_nhds⟩

/-- Compare `u` with the control `vᵢ(t) = sign ηᵀe^{-tA}bᵢ`. -/
lemma law {x₀ : V n} (hT : 0 < T) {η : V n} (sup : ∀ y ∈ K A B T, η ⬝ᵥ y ≤ η ⬝ᵥ -x₀)
    {u : ℝ → V m} (hu : Admissible T u) (st : Steers A B T u x₀ 0) : Law A B T η u := by
  let v : ℝ → V m := fun t i =>
    if 0 < switch A B η i t then 1 else if switch A B η i t < 0 then -1 else 0
  have vabs (t i) : switch A B η i t * v t i = |switch A B η i t| := by
    simp only [v]
    rcases lt_trichotomy (switch A B η i t) 0 with h | h | h
    · simp [h, h.not_gt, abs_of_neg h]
    · simp [h]
    · simp [h, abs_of_pos h]
  have hv : Admissible T v := by
    refine ⟨(Measurable.of_eval fun i => ?_).aestronglyMeasurable, fun t _ i => ?_⟩
    · have c := (switchContinuous A B η i).measurable
      exact Measurable.ite (measurableSet_lt measurable_const c) measurable_const
        (Measurable.ite (measurableSet_lt c measurable_const) measurable_const measurable_const)
    · simp only [v]; split_ifs <;> simp
  have ineq := sup _ ⟨v, hv, rfl⟩
  rw [← (((reachable A B).1 T hT.le x₀).1 u hu).mp st, dot_reach hT.le η hu,
    dot_reach hT.le η hv] at ineq
  let g : ℝ → ℝ := fun t => ∑ i, (|switch A B η i t| - switch A B η i t * u t i)
  have term : ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ |switch A B η i t| - switch A B η i t * u t i := by
    intro t ht i
    have := (le_abs_self (switch A B η i t * u t i)).trans_eq (abs_mul _ _)
    have := mul_le_of_le_one_right (abs_nonneg (switch A B η i t)) (hu.2 t ht i)
    linarith
  have g0 : 0 ≤ᵐ[mu T] g := (ae_restrict_iff' measurableSet_Icc).mpr
    (Eventually.of_forall fun t ht => Finset.sum_nonneg fun i _ => term t ht i)
  have iu := integrable_finsetSum Finset.univ fun i _ => productInt (A := A) (B := B) η hu i
  have iv := integrable_finsetSum Finset.univ fun i _ => productInt (A := A) (B := B) η hv i
  have ge : g = fun t => ∑ i, switch A B η i t * v t i - ∑ i, switch A B η i t * u t i := by
    funext t; simp only [g, vabs, Finset.sum_sub_distrib]
  have gint : Integrable g (mu T) := by rw [ge]; exact iv.sub iu
  have gz : ∫ t, g t ∂mu T = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae g0)
    rw [ge, integral_sub iv iu]; linarith
  have z := (integral_eq_zero_iff_of_nonneg_ae g0 gint).mp gz
  intro i
  filter_upwards [z, ae_restrict_mem measurableSet_Icc] with t h1 h2
  have e := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => term t h2 i).mp h1 i (Finset.mem_univ i)
  constructor
  · intro p
    rw [abs_of_pos p] at e
    exact (mul_left_cancel₀ p.ne' (by linarith : switch A B η i t * u t i = switch A B η i t * 1))
  · intro p
    rw [abs_of_neg p] at e
    exact (mul_left_cancel₀ p.ne (by linarith : switch A B η i t * u t i = switch A B η i t * -1))

/-! ### Step 3 -/

/-- The function `ηᵀe^{-tA}bᵢ` is not zero for all `t`, by Kalman's condition. -/
lemma nonzero {η : V n} (ne : η ≠ 0) {i : Fin m} (hc : Kalman.Controllable A (column B i)) :
    ∃ t, switch A B η i t ≠ 0 := by
  by_contra! z
  refine ne ((Kalman.controllable_iff_rows A (column B i)).mp hc η fun k _ => ?_)
  have h := Kalman.derivatives (-A) (column B i) (T := 1) one_pos (y := η) (fun s _ => by
    funext j
    rw [← vecMul_vecMul]
    change (η ᵥ* exp (s • -A)) ⬝ᵥ B.col i = 0
    rw [← dotProduct_mulVec]; exact z s) k
  rw [neg_pow, Matrix.mul_assoc] at h
  rcases neg_one_pow_eq_or (Matrix (Fin n) (Fin n) ℝ) k with e | e
  · rwa [e, Matrix.one_mul] at h
  · rwa [e, Matrix.neg_mul, Matrix.one_mul, vecMul_neg, neg_eq_zero] at h

/-- An analytic function that is not zero has finitely many zeros in `[0,T]`. -/
lemma finiteZeros {η : V n} {i : Fin m} (h : ∃ t, switch A B η i t ≠ 0) (T : ℝ) :
    {t ∈ Icc 0 T | switch A B η i t = 0}.Finite := by
  by_contra inf
  obtain ⟨c, -, hc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact inf isCompact_Icc
    (sep_subset _ _)
  obtain ⟨t, ht⟩ := h
  refine ht ?_
  have fr : ∃ᶠ z in 𝓝[≠] c, switch A B η i z = (fun _ => (0:ℝ)) z :=
    (accPt_iff_frequently_nhdsNE.mp hc).mono fun z hz => hz.2
  exact congrFun ((ExpPoly.orbitAnalytic (-A) η (B.col i)).eq_of_frequently_eq
    (g := fun _ => 0) (fun _ _ => analyticAt_const) fr) t

/-- Between the zeros the control is almost everywhere constant. -/
lemma pieces {η : V n} {u : ℝ → V m} (hl : Law A B T η u) (i : Fin m) {S : Finset ℝ}
    (hS : ∀ t ∈ Ioo 0 T, switch A B η i t = 0 → t ∈ S) : Pieces T S fun t => u t i := by
  intro a b ha ab hb free
  have nz : ∀ t ∈ Ioo a b, switch A B η i t ≠ 0 := fun t ht z =>
    free t (hS t ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩ z) ht
  have law' := ae_mono (Measure.restrict_mono (μ := volume) (ν := volume)
    (show Ioo a b ⊆ Icc 0 T from fun t ht => ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩) le_rfl) (hl i)
  have c := (switchContinuous A B η i).continuousOn (s := Ioo a b)
  by_cases h : ∃ s ∈ Ioo a b, 0 < switch A B η i s
  · obtain ⟨s, hs, ps⟩ := h
    refine ⟨1, Or.inl rfl, ?_⟩
    filter_upwards [law', ae_restrict_mem measurableSet_Ioo] with t h1 h2
    refine h1.1 ?_
    by_contra! no
    obtain ⟨r, hr, zr⟩ := isPreconnected_Ioo.intermediate_value h2 hs c ⟨no, ps.le⟩
    exact nz r hr zr
  · push Not at h
    refine ⟨-1, Or.inr rfl, ?_⟩
    filter_upwards [law', ae_restrict_mem measurableSet_Ioo] with t h1 h2
    exact h1.2 (lt_of_le_of_ne (h t h2) (nz t h2))

/-- Almost everywhere `uᵢ` has the value `1` or `-1`. -/
lemma values {η : V n} {u : ℝ → V m} (hl : Law A B T η u) {i : Fin m}
    (h : ∃ t, switch A B η i t ≠ 0) : ∀ᵐ t ∂mu T, u t i = 1 ∨ u t i = -1 := by
  have nz : ∀ᵐ t ∂mu T, t ∉ {t ∈ Icc 0 T | switch A B η i t = 0} :=
    measure_eq_zero_iff_ae_notMem.mp ((finiteZeros h T).measure_zero _)
  filter_upwards [hl i, nz, ae_restrict_mem measurableSet_Icc] with t h1 h2 h3
  rcases lt_trichotomy (switch A B η i t) 0 with h | h | h
  · exact Or.inr (h1.2 h)
  · exact absurd ⟨h3, h⟩ h2
  · exact Or.inl (h1.1 h)

/-- The mean of two optimal controls is an optimal control. -/
lemma unique {x₀ : V n} (hT : 0 < T) (h : IsLeast (Times A B x₀) T)
    (hc : ∀ i, Kalman.Controllable A (column B i)) {u v : ℝ → V m} (hu : Admissible T u)
    (su : Steers A B T u x₀ 0) (hv : Admissible T v) (sv : Steers A B T v x₀ 0) :
    ∀ᵐ t ∂mu T, u t = v t := by
  obtain ⟨η, ne, sup⟩ := support hT h
  have val {w : ℝ → V m} (hw : Admissible T w) (sw : Steers A B T w x₀ 0) (i) :=
    values (law hT sup hw sw) (nonzero ne (hc i))
  let w : ℝ → V m := fun t => (1/2:ℝ) • u t + (1/2:ℝ) • v t
  have hw : Admissible T w := by
    refine ⟨(hu.1.const_smul (1/2:ℝ)).add (hv.1.const_smul (1/2:ℝ)), fun t ht i => ?_⟩
    have h1 := abs_le.mp (hu.2 t ht i)
    have h2 := abs_le.mp (hv.2 t ht i)
    change |(1/2:ℝ) * u t i + (1/2:ℝ) * v t i| ≤ 1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have re {w : ℝ → V m} (hw : Admissible T w) := ((reachable A B).1 T hT.le x₀).1 w hw
  have sw : Steers A B T w x₀ 0 := by
    rw [re hw]
    have e : reach A B T w = (1/2:ℝ) • reach A B T u + (1/2:ℝ) • reach A B T v := by
      simp only [reach, w, mulVec_add, mulVec_smul]
      rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_add ((hu.int A B hT.le).smul (1/2:ℝ))
        ((hv.int A B hT.le).smul (1/2:ℝ))
    rw [e, (re hu).mp su, (re hv).mp sv, ← add_smul]; norm_num
  filter_upwards [ae_all_iff.mpr (val hu su), ae_all_iff.mpr (val hv sv),
    ae_all_iff.mpr (val hw sw)] with t h1 h2 h3
  funext i
  have e : w t i = 1/2 * u t i + 1/2 * v t i := rfl
  have h3 := h3 i
  rw [e] at h3
  rcases h1 i with a | a <;> rcases h2 i with b | b <;> rw [a, b] at h3 ⊢ <;> norm_num at h3

/-! ### Step 4 -/

/-- The eigenvalues of `-A` are those of `A` with the other sign. -/
lemma realNeg (real : ∀ z : ℂ, (A.map Complex.ofReal).charpoly.IsRoot z → z.im = 0) (z : ℂ)
    (hz : ((-A).map Complex.ofReal).charpoly.IsRoot z) : z.im = 0 := by
  have := real (-z) (by
    rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hz ⊢
    have e : Matrix.scalar (Fin n) (-z) - A.map Complex.ofReal =
        -(Matrix.scalar (Fin n) z - (-A).map Complex.ofReal) := by
      ext i j
      by_cases h : i = j <;> simp [h]; ring
    rw [e, det_neg, hz, mul_zero])
  simpa using this

/-- ana.control.bang-bang.proof. The least time, the maximum condition, uniqueness, and the number
of changes. In (c) and (d) the points lie in `(0,T⋆)`, and `uᵢ` is almost everywhere constant with
the value `1` or `-1` between them. -/
theorem bangBang {x₀ : V n} (h0 : x₀ ≠ 0) :
    ((Times A B x₀).Nonempty → ∃ T, 0 < T ∧ IsLeast (Times A B x₀) T) ∧
    ∀ T, IsLeast (Times A B x₀) T → ∀ u, Admissible T u → Steers A B T u x₀ 0 →
      (∃ η : V n, η ≠ 0 ∧ ∀ i, ∀ᵐ t ∂volume.restrict (Icc 0 T),
        (0 < η ⬝ᵥ exp (t • -A) *ᵥ B.col i → u t i = 1) ∧
        (η ⬝ᵥ exp (t • -A) *ᵥ B.col i < 0 → u t i = -1)) ∧
      ((∀ i, ∃ S : ℝ, 0 < S ∧ ControllableIn A (column B i) S) →
        (∀ v, Admissible T v → Steers A B T v x₀ 0 →
          ∀ᵐ t ∂volume.restrict (Icc 0 T), u t = v t) ∧
        (∃ S : Finset ℝ, ↑S ⊆ Ioo 0 T ∧ ∀ i, Pieces T S fun t => u t i) ∧
        ((∀ z : ℂ, (A.map Complex.ofReal).charpoly.IsRoot z → z.im = 0) →
          ∀ i, ∃ S : Finset ℝ, ↑S ⊆ Ioo 0 T ∧ S.card ≤ n - 1 ∧ Pieces T S fun t => u t i)) := by
  classical
  refine ⟨leastTime h0, fun T h u hu st => ?_⟩
  have hT : 0 < T := by
    obtain ⟨S, S0, hS⟩ := leastTime h0 ⟨T, h.1⟩
    rwa [h.unique hS]
  obtain ⟨η, ne, sup⟩ := support hT h
  have hl := law hT sup hu st
  refine ⟨⟨η, ne, hl⟩, fun hc' => ?_⟩
  have hc : ∀ i, Kalman.Controllable A (column B i) := fun i =>
    ((Kalman.kalman A (column B i)).2.out 1 3).mp (hc' i)
  refine ⟨fun v hv sv => unique hT h hc hu st hv sv, ?_, fun real i => ?_⟩
  · let Z (i : Fin m) := (finiteZeros (nonzero ne (hc i)) T).toFinset
    refine ⟨(Finset.univ.biUnion Z).filter (· ∈ Ioo 0 T), fun t ht => ?_, fun i => ?_⟩
    · exact (Finset.mem_filter.mp ht).2
    · refine pieces hl i fun t ht z => Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩, ht⟩
      exact (Set.Finite.mem_toFinset _).mpr ⟨Ioo_subset_Icc_self ht, z⟩
  · let S := (finiteZeros (nonzero ne (hc i)) T).toFinset.filter (· ∈ Ioo 0 T)
    refine ⟨S, fun t ht => (Finset.mem_filter.mp ht).2, ?_, pieces hl i fun t ht z =>
      Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨Ioo_subset_Icc_self ht, z⟩, ht⟩⟩
    have := ExpPoly.zeros (-A) η (B.col i) (realNeg real) (nonzero ne (hc i)) S fun t ht =>
      ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp ht).1).2
    omega

end Arche.Lessons.Control.BangBang
