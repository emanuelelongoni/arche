import Arche.Lessons.ManifoldForms.Lower
import Arche.Lessons.Cells.Complex

/-! Deforming the lower set to the smaller lower set with one cell for each critical point:
Step 4 of `top.morse.handle.proof`. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function IsManifold
open scoped Manifold ContDiff Topology
namespace Arche.Lessons.ManifoldForms.Join
open Arche.Lessons.Manifolds.ChartFields Descend Lower

/-! ### The deformation in the coordinates -/
section coords
variable {k l : ℕ} {ε : ℝ}

/-- The factor `√((ξ - ε)/η)`, cut off at `0` and `1`. -/
def w (ε : ℝ) (z : P k l) : ℝ := min 1 √(max (‖z.1‖ ^ 2 - ε) 0 / ‖z.2‖ ^ 2)

lemma w_nonneg (z : P k l) : 0 ≤ w ε z := le_min zero_le_one (Real.sqrt_nonneg _)
lemma w_le (z : P k l) : w ε z ≤ 1 := min_le_left _ _

/-- The three rules of the prose in one formula; the time runs from `0` to `1`. -/
def s (ε t : ℝ) (z : P k l) : P k l := (z.1, ((1 - t) + t * w ε z) • z.2)

lemma wy_cont : Continuous fun z : P k l => w ε z • z.2 := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases h : z.2 = 0
  · have h1 : Tendsto (fun z : P k l => ‖z.2‖) (𝓝 z) (𝓝 0) := by
      have := (continuous_snd (X := V k) (Y := V l)).norm.tendsto z
      simpa [h] using this
    change Tendsto _ _ (𝓝 (w ε z • z.2))
    rw [h, smul_zero]
    refine squeeze_zero_norm (fun z => ?_) h1
    rw [norm_smul, Real.norm_of_nonneg (w_nonneg z)]
    exact mul_le_of_le_one_left (norm_nonneg _) (w_le z)
  · have h1 : ContinuousAt (fun z : P k l => w ε z) z := by
      have a1 : Continuous fun z : P k l => max (‖z.1‖ ^ 2 - ε) 0 := by fun_prop
      have a2 : Continuous fun z : P k l => ‖z.2‖ ^ 2 := by fun_prop
      have a3 : ContinuousAt (fun z : P k l => max (‖z.1‖ ^ 2 - ε) 0 / ‖z.2‖ ^ 2) z :=
        a1.continuousAt.div a2.continuousAt (pow_ne_zero 2 (norm_ne_zero_iff.2 h))
      exact continuousAt_const.min (Real.continuous_sqrt.continuousAt.comp a3)
    exact h1.smul continuousAt_snd

lemma s_cont : Continuous fun a : ℝ × P k l => s ε a.1 a.2 := by
  have e : (fun a : ℝ × P k l => s ε a.1 a.2) =
      fun a => (a.2.1, (1 - a.1) • a.2.2 + a.1 • (w ε a.2 • a.2.2)) := by
    funext a; unfold s; rw [add_smul, mul_smul]
  rw [e]
  have := (wy_cont (k := k) (l := l) (ε := ε)).comp (continuous_snd (X := ℝ))
  exact (by fun_prop : Continuous fun a : ℝ × P k l => a.2.1).prodMk
    ((by fun_prop : Continuous fun a : ℝ × P k l => (1 - a.1) • a.2.2).add (continuous_fst.smul this))

lemma s_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (z : P k l) : ‖(s ε t z).2‖ ^ 2 ≤ ‖z.2‖ ^ 2 := by
  have h0 := w_nonneg (ε := ε) z
  have h1 := w_le (ε := ε) z
  have h2 : 0 ≤ (1 - t) + t * w ε z := add_nonneg (by linarith [ht.2]) (mul_nonneg ht.1 h0)
  have h3 : (1 - t) + t * w ε z ≤ 1 := by nlinarith [ht.1]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  change ‖_ • z.2‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg h2]
  exact mul_le_of_le_one_left (norm_nonneg _) h3

lemma s_zero (z : P k l) : s ε 0 z = z := by simp [s]

/-- Points with `ξ ≥ η + ε` or `η = 0` do not move. -/
lemma s_fix (t : ℝ) {z : P k l} (h : ‖z.2‖ ^ 2 ≤ ‖z.1‖ ^ 2 - ε ∨ z.2 = 0) : s ε t z = z := by
  by_cases h0 : z.2 = 0
  · unfold s; rw [h0, smul_zero, ← h0]
  have h1 := h.resolve_right h0
  have h2 : 0 < ‖z.2‖ ^ 2 := by positivity
  have h3 : w ε z = 1 := by
    refine min_eq_left ?_
    rw [Real.one_le_sqrt, le_div_iff₀ h2, one_mul]
    exact h1.trans (le_max_left _ _)
  unfold s; rw [h3]; simp

lemma s_one_small {z : P k l} (h : ‖z.1‖ ^ 2 ≤ ε) : (s ε 1 z).2 = 0 := by
  have : w ε z = 0 := by
    unfold w; rw [max_eq_right (by linarith), zero_div, Real.sqrt_zero]; exact min_eq_right zero_le_one
  change ((1 - 1 : ℝ) + 1 * w ε z) • z.2 = 0
  rw [this]; simp

lemma s_one_big {z : P k l} (h : ε ≤ ‖z.1‖ ^ 2) : ‖(s ε 1 z).2‖ ^ 2 ≤ ‖z.1‖ ^ 2 - ε := by
  have e : ‖(s ε 1 z).2‖ ^ 2 = w ε z ^ 2 * ‖z.2‖ ^ 2 := by
    change ‖((1 - 1 : ℝ) + 1 * w ε z) • z.2‖ ^ 2 = _
    rw [sub_self, zero_add, one_mul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [e]
  by_cases h0 : ‖z.2‖ ^ 2 = 0
  · rw [h0, mul_zero]; linarith
  have h2 : 0 < ‖z.2‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
  have h3 : w ε z ^ 2 ≤ (‖z.1‖ ^ 2 - ε) / ‖z.2‖ ^ 2 := by
    have := pow_le_pow_left₀ (w_nonneg z) (min_le_right 1 √(max (‖z.1‖ ^ 2 - ε) 0 / ‖z.2‖ ^ 2)) 2
    rwa [Real.sq_sqrt (by positivity), max_eq_left (by linarith)] at this
  calc _ ≤ (‖z.1‖ ^ 2 - ε) / ‖z.2‖ ^ 2 * ‖z.2‖ ^ 2 := mul_le_mul_of_nonneg_right h3 h2.le
    _ = _ := div_mul_cancel₀ _ h0
end coords

variable {E : Type*} {H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M] [I.Boundaryless] [T2Space M]
  [SecondCountableTopology M] {J : Type} [Fintype J] (S : Setup I M J)

/-- The lower set. -/
def low : Set M := {q | S.f q ≤ S.c - S.ε}
/-- The open cell in the `j`-th chart. -/
def cell (j : J) : Set M := (S.F j).φ.symm '' {z | ‖z.1‖ ^ 2 < S.ε ∧ z.2 = 0}
/-- The set `{G ≤ c - ε}`. -/
def lowG : Set M := {q | S.G q ≤ S.c - S.ε}

lemma cell_target {j : J} {z : P (S.k j) (S.l j)} (h : ‖z.1‖ ^ 2 ≤ S.ε ∧ z.2 = 0) :
    z ∈ (S.F j).φ.target := S.ball j z (by rw [h.2, norm_zero]; nlinarith [S.pos])

open Classical in
/-- The deformation. -/
def def' (t : ℝ) (q : M) : M :=
  if h : ∃ j, q ∈ (S.F j).φ.source then (S.F h.choose).φ.symm (s S.ε t ((S.F h.choose).φ q)) else q

lemma def_in (t : ℝ) {j : J} {q : M} (hq : q ∈ (S.F j).φ.source) :
    def' S t q = (S.F j).φ.symm (s S.ε t ((S.F j).φ q)) := by
  have h : ∃ j, q ∈ (S.F j).φ.source := ⟨j, hq⟩
  unfold def'; rw [dite_eq_left h]
  have e := S.disj _ _ q h.choose_spec hq
  rw [e]

lemma def_out (t : ℝ) {q : M} (h : ∀ j, q ∉ (S.F j).φ.source) : def' S t q = q :=
  dite_eq_right fun ⟨j, hj⟩ => h j hj

/-- In the set `{G ≤ c - ε}` only points of the cores move. -/
lemma off_core {j : J} {q : M} (hq : q ∈ (S.F j).φ.source) (h : q ∈ lowG S)
    (hn : 2 * S.ε ≤ N ((S.F j).φ q)) (t : ℝ) : s S.ε t ((S.F j).φ q) = (S.F j).φ q := by
  have h1 : S.G q ≤ S.c - S.ε := h
  rw [S.G_in hq, S.μz _ hn, (S.F j).eq q hq] at h1
  exact s_fix t (Or.inl (by linarith))

lemma stays {j : J} {q : M} (hq : q ∈ (S.F j).φ.source) (h : q ∈ lowG S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    s S.ε t ((S.F j).φ q) ∈ (S.F j).φ.target := by
  rcases le_total (2 * S.ε) (N ((S.F j).φ q)) with h1 | h1
  · rw [off_core S hq h h1]; exact mem_target _ hq
  · refine S.ball j _ ?_
    have := s_le (ε := S.ε) ht ((S.F j).φ q)
    unfold N at h1
    change ‖((S.F j).φ q).1‖ ^ 2 + _ ≤ _
    nlinarith [S.pos, sq_nonneg ‖((S.F j).φ q).2‖]

lemma g_mono {k l : ℕ} {z z' : P k l} (h1 : z.1 = z'.1) (h2 : ‖z.2‖ ^ 2 ≤ ‖z'.2‖ ^ 2) :
    (S.g z : ℝ) ≤ S.g z' := by
  have : S.μ (N z') ≤ S.μ (N z) := S.anti (by unfold N; rw [h1]; linarith)
  unfold Setup.g; rw [h1]; linarith

lemma low_sub : low S ⊆ lowG S := fun q hq => (S.G_le q).trans hq

lemma cell_sub (j : J) : cell S j ⊆ lowG S := by
  rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
  change S.G _ ≤ _
  rw [S.G_symm (cell_target S ⟨h1.le, h2⟩)]
  have h3 := S.mono (sq_nonneg ‖z.1‖)
  have h4 := S.μ0
  unfold Setup.g N; rw [h2, norm_zero]
  simp only [add_zero] at h3
  have e : ‖z.1‖ ^ 2 + 2 * (0 : ℝ) ^ 2 = ‖z.1‖ ^ 2 := by ring
  rw [e]; linarith

lemma def_cont : ContinuousOn (uncurry (def' S)) (Icc 0 1 ×ˢ lowG S) := by
  rintro ⟨t, q⟩ ⟨ht, hq⟩
  by_cases h : ∃ j, q ∈ (S.F j).φ.source
  · obtain ⟨j, h⟩ := h
    have c1 : ContinuousAt (fun a : ℝ × M => s S.ε a.1 ((S.F j).φ a.2)) (t, q) := by
      have c2 : ContinuousAt (S.F j).φ q :=
        ((S.F j).φ.contMDiffOn.contMDiffAt ((S.F j).φ.open_source.mem_nhds h)).continuousAt
      exact s_cont.continuousAt.comp (f := fun a : ℝ × M => (a.1, (S.F j).φ a.2))
        (continuousAt_fst.prodMk (c2.comp (f := Prod.snd) continuousAt_snd))
    have c3 : ContinuousAt (S.F j).φ.symm (s S.ε t ((S.F j).φ q)) :=
      ((S.F j).φ.contMDiffOn_invFun.contMDiffAt ((S.F j).φ.open_target.mem_nhds (stays S h hq ht))).continuousAt
    have c4 := ContinuousAt.comp (f := fun a : ℝ × M => s S.ε a.1 ((S.F j).φ a.2)) (x := (t, q)) c3 c1
    refine (c4.congr ?_).continuousWithinAt
    filter_upwards [continuousAt_snd.preimage_mem_nhds ((S.F j).φ.open_source.mem_nhds h)] with a ha
    exact (def_in S a.1 ha).symm
  · push Not at h
    have c1 : ∀ᶠ a : ℝ × M in 𝓝[Icc 0 1 ×ˢ lowG S] (t, q), uncurry (def' S) a = a.2 := by
      have c2 : ∀ᶠ r in 𝓝 q, ∀ j, r ∉ S.core j := eventually_all.2 fun j =>
        (S.core_compact j).isClosed.isOpen_compl.mem_nhds fun h' => h j (S.core_source j h')
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (continuousAt_snd.eventually c2)] with a ha hb
      change def' S a.1 a.2 = a.2
      by_cases h1 : ∃ j, a.2 ∈ (S.F j).φ.source
      · obtain ⟨j, h1⟩ := h1
        rw [def_in S _ h1, off_core S h1 ha.2 (by
          by_contra h2; exact hb j (S.mem_core h1 (not_le.1 h2).le)), left_inv _ h1]
      · push Not at h1; exact def_out S _ h1
    refine ContinuousWithinAt.congr_of_eventuallyEq continuous_snd.continuousWithinAt c1 ?_
    exact def_out S t h

lemma def_stays {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {q : M} (hq : q ∈ lowG S) : def' S t q ∈ lowG S := by
  by_cases h : ∃ j, q ∈ (S.F j).φ.source
  · obtain ⟨j, h⟩ := h
    rw [def_in S t h]
    change S.G _ ≤ _
    rw [S.G_symm (stays S h hq ht)]
    refine (g_mono S (z := s S.ε t ((S.F j).φ q)) (z' := (S.F j).φ q) rfl (s_le ht _)).trans ?_
    rw [← S.G_symm (mem_target _ h), left_inv _ h]; exact hq
  · push Not at h; rw [def_out S t h]; exact hq

lemma def_zero (q : M) : def' S 0 q = q := by
  by_cases h : ∃ j, q ∈ (S.F j).φ.source
  · obtain ⟨j, h⟩ := h
    rw [def_in S 0 h, s_zero, left_inv _ h]
  · push Not at h; exact def_out S 0 h

lemma def_one {q : M} (hq : q ∈ lowG S) : def' S 1 q ∈ low S ∪ ⋃ j, cell S j := by
  by_cases h : ∃ j, q ∈ (S.F j).φ.source
  · obtain ⟨j, h⟩ := h
    rw [def_in S 1 h]
    rcases lt_or_ge (‖((S.F j).φ q).1‖ ^ 2) S.ε with h1 | h1
    · exact Or.inr (mem_iUnion.2 ⟨j, s S.ε 1 ((S.F j).φ q), ⟨h1, s_one_small h1.le⟩, rfl⟩)
    · left
      have ht := stays S h hq (t := 1) (by simp)
      change S.f _ ≤ _
      rw [(S.F j).eq _ (mem_source _ ht), right_inv _ ht]
      have := s_one_big h1
      change S.c - ‖((S.F j).φ q).1‖ ^ 2 + _ ≤ _
      linarith
  · push Not at h; rw [def_out S 1 h]; left
    have h1 : S.G q ≤ _ := hq
    rwa [S.G_out fun j h' => h j (S.core_source j h')] at h1

lemma def_fix (t : ℝ) {q : M} (hq : q ∈ low S ∪ ⋃ j, cell S j) : def' S t q = q := by
  rcases hq with hq | hq
  · by_cases h : ∃ j, q ∈ (S.F j).φ.source
    · obtain ⟨j, h⟩ := h
      have h1 : S.f q ≤ _ := hq
      rw [(S.F j).eq q h] at h1
      rw [def_in S t h, s_fix t (Or.inl (by linarith)), left_inv _ h]
    · push Not at h; exact def_out S t h
  · obtain ⟨j, z, ⟨h1, h2⟩, rfl⟩ := mem_iUnion.1 hq
    have ht := cell_target S ⟨h1.le, h2⟩
    rw [def_in S t (mem_source _ ht), right_inv _ ht, s_fix t (Or.inr h2)]

/-- Step 4: the deformation of the set `{G ≤ c - ε}`. -/
theorem step4 : Retract (low S ∪ ⋃ j, cell S j) (lowG S) :=
  ⟨union_subset (low_sub S) (iUnion_subset fun j => cell_sub S j), def' S, def_cont S,
    fun _ ht _ hq => def_stays S ht hq, fun q _ => def_zero S q, fun _ hq => def_one S hq,
    fun t _ _ hq => def_fix S t hq⟩

/-- The characteristic map of the `j`-th cell. -/
def char (j : J) : C(Cells.Complex.D (S.k j), M) where
  toFun z := (S.F j).φ.symm (√S.ε • z.1, 0)
  continuous_toFun := by
    refine (S.F j).φ.contMDiffOn_invFun.continuousOn.comp_continuous
      (f := fun z : Cells.Complex.D (S.k j) => ((√S.ε • z.1, 0) : P (S.k j) (S.l j))) (by fun_prop) fun z => ?_
    refine cell_target S ⟨?_, rfl⟩
    change ‖√S.ε • z.1‖ ^ 2 ≤ _
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt S.pos.le]
    exact mul_le_of_le_one_right S.pos.le (pow_le_one₀ (norm_nonneg _) (Cells.Complex.D_le z))

/-- `e` is an open cell with the characteristic map `Φ`, attached to `A`. -/
structure IsCell (A e : Set M) {k : ℕ} (Φ : C(Cells.Complex.D k, M)) : Prop where
  image : Φ '' {z | ‖z.1‖ < 1} = e
  inj : InjOn Φ {z | ‖z.1‖ < 1}
  border : ∀ z, ‖z.1‖ = 1 → Φ z ∈ A

lemma norm_scale {k : ℕ} (x : V k) : ‖√S.ε • x‖ ^ 2 = S.ε * ‖x‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt S.pos.le]

lemma char_target {j : J} (z : Cells.Complex.D (S.k j)) :
    ((√S.ε • z.1, 0) : P (S.k j) (S.l j)) ∈ (S.F j).φ.target := by
  refine cell_target S ⟨?_, rfl⟩
  change ‖√S.ε • z.1‖ ^ 2 ≤ _
  rw [norm_scale]
  exact mul_le_of_le_one_right S.pos.le (pow_le_one₀ (norm_nonneg _) (Cells.Complex.D_le z))

lemma isCell (j : J) : IsCell (low S) (cell S j) (char S j) := by
  have sp := Real.sqrt_pos.2 S.pos
  refine ⟨?_, ?_, ?_⟩
  · ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨_, ⟨?_, rfl⟩, rfl⟩
      change ‖√S.ε • z.1‖ ^ 2 < _
      rw [norm_scale]
      exact mul_lt_of_lt_one_right S.pos (pow_lt_one₀ (norm_nonneg _) hz two_ne_zero)
    · rintro ⟨⟨x, y⟩, ⟨h1, h2⟩, rfl⟩
      obtain rfl : y = 0 := h2
      have e : √S.ε • (√S.ε)⁻¹ • x = x := smul_inv_smul₀ sp.ne' x
      have h3 : ‖(√S.ε)⁻¹ • x‖ < 1 := by
        have h4 := norm_scale S ((√S.ε)⁻¹ • x)
        rw [e] at h4
        have h5 : ‖x‖ ^ 2 < S.ε := h1
        rw [h4] at h5
        by_contra h6
        exact absurd h5 (not_lt.2 (le_mul_of_one_le_right S.pos.le (one_le_pow₀ (not_lt.1 h6))))
      refine ⟨⟨(√S.ε)⁻¹ • x, mem_closedBall_zero_iff.2 h3.le⟩, h3, ?_⟩
      change (S.F j).φ.symm (√S.ε • (√S.ε)⁻¹ • x, 0) = _
      rw [e]
  · intro z _ z' _ h
    have h1 := congrArg (S.F j).φ h
    change (S.F j).φ ((S.F j).φ.symm _) = (S.F j).φ ((S.F j).φ.symm _) at h1
    rw [right_inv _ (char_target S z), right_inv _ (char_target S z')] at h1
    exact Subtype.ext (smul_right_injective _ sp.ne' (congrArg Prod.fst h1))
  · intro z hz
    change S.f ((S.F j).φ.symm _) ≤ _
    rw [(S.F j).eq _ (mem_source _ (char_target S z)), right_inv _ (char_target S z)]
    change S.c - ‖√S.ε • z.1‖ ^ 2 + ‖(0 : V (S.l j))‖ ^ 2 ≤ _
    rw [norm_scale, hz]; simp

lemma cell_off (j : J) : Disjoint (cell S j) (low S) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩ h
  have ht := cell_target S ⟨h1.le, h2⟩
  change S.f _ ≤ _ at h
  rw [(S.F j).eq _ (mem_source _ ht), right_inv _ ht, h2, norm_zero] at h
  linarith

lemma cell_disj {i j : J} (h : i ≠ j) : Disjoint (cell S i) (cell S j) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, h1, rfl⟩ ⟨z', h2, h3⟩
  refine h (S.disj i j _ (mem_source _ (cell_target S ⟨h1.1.le, h1.2⟩)) ?_)
  rw [← h3]; exact mem_source _ (cell_target S ⟨h2.1.le, h2.2⟩)

/-- Step 4, the conclusion. -/
theorem join : Retract (low S ∪ ⋃ j, cell S j) {q | S.f q ≤ S.c + S.ε} := (step4 S).trans S.step3

end Arche.Lessons.ManifoldForms.Join
