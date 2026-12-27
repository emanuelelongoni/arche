import Arche.Lessons.Next.N4Sheets.Roots
import Arche.Lessons.Coverings.FreeQuotient

set_option autoImplicit false

/-! `x.top.sheets.which-cover`: the exponential map and the cosine as orbit maps, and a map with
countably infinite fibres that is not a covering. -/

noncomputable section
namespace Arche.Lessons.Next.N4Sheets.WhichCover
open Set Topology SharedA Roots
open scoped Real

/-! ### Openness, which the exercise assumes -/

lemma ex_open : IsOpenMap ex := by
  intro A hA
  have := (Complex.isOpenMap_exp A hA).preimage (continuous_subtypeVal (p := (· ∈ P)))
  convert this using 1
  ext w
  exact ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, congrArg Subtype.val h⟩, fun ⟨z, hz, h⟩ => ⟨z, hz, Subtype.ext h⟩⟩

lemma ex_eq {z w : ℂ} : ex z = ex w ↔ ∃ k : ℤ, z = w + k * (2 * π * Complex.I) := by
  rw [← Complex.exp_eq_exp_iff_exists_int, Subtype.ext_iff]
  rfl

lemma ex_surjective : Function.Surjective ex := fun c =>
  ⟨Complex.log c, Subtype.ext (Complex.exp_log c.2)⟩

lemma norm_period (k : ℤ) : ‖(k : ℂ) * (2 * π * Complex.I)‖ = 2 * π * |(k : ℝ)| := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_intCast, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  norm_num
  ring

lemma small {k : ℤ} (h : 2 * π * |(k : ℝ)| < 2) : k = 0 := by
  by_contra hk
  have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  nlinarith [Real.pi_gt_three]

/-! ### Step 1 -/

/-- The translations by `2πik`. -/
def T : Subgroup (Equiv.Perm ℂ) where
  carrier := {σ | ∃ k : ℤ, ∀ z, σ z = z + k * (2 * π * Complex.I)}
  one_mem' := ⟨0, fun z => by simp⟩
  mul_mem' := by
    rintro σ τ ⟨j, hj⟩ ⟨k, hk⟩
    exact ⟨j + k, fun z => by rw [Equiv.Perm.mul_apply, hj, hk]; push_cast; ring⟩
  inv_mem' := by
    rintro σ ⟨k, hk⟩
    refine ⟨-k, fun z => ?_⟩
    change σ.symm z = _
    rw [Equiv.symm_apply_eq, hk]; push_cast; ring

lemma T_smul (g : T) : ∃ k : ℤ, ∀ z : ℂ, g • z = z + k * (2 * π * Complex.I) := g.2

theorem ex_quotient : IsQuotientCoveringMap ex T := by
  refine { toIsQuotientMap := ex_open.isQuotientMap ex_continuous ex_surjective
           toContinuousConstSMul := ⟨fun g => ?_⟩
           apply_eq_iff_mem_orbit := ?_
           disjoint := fun e => ⟨Metric.ball e 1, Metric.ball_mem_nhds _ one_pos, ?_⟩ }
  · obtain ⟨k, hk⟩ := T_smul g
    simp only [hk]; fun_prop
  · intro z w
    rw [ex_eq]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨⟨Equiv.addRight (k * (2 * π * Complex.I)), k, fun _ => rfl⟩, hk.symm⟩
    · rintro ⟨g, hg⟩
      obtain ⟨k, hk⟩ := T_smul g
      exact ⟨k, hg.symm.trans (hk w)⟩
  · -- a disc of radius `1` is moved off itself
    rintro g ⟨_, ⟨z, hz, rfl⟩, hg⟩
    obtain ⟨k, hk⟩ := T_smul g
    have hg : g • z ∈ Metric.ball e 1 := hg
    rw [hk] at hg
    rw [mem_ball_iff_norm] at hz hg
    have : ‖(k : ℂ) * (2 * π * Complex.I)‖ < 2 := by
      calc _ = ‖(z + k * (2 * π * Complex.I) - e) - (z - e)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
        _ < 2 := by linarith
    rw [norm_period] at this
    have k0 := small this
    refine Subtype.ext (Equiv.ext fun w => ?_)
    have := hk w
    rw [k0] at this
    exact this.trans (by simp)

theorem partA : IsCoveringMap ex := Arche.Lessons.Coverings.FreeQuotient.covering ex_quotient

lemma period_injective (z : ℂ) :
    Function.Injective fun k : ℤ => z + k * (2 * π * Complex.I) := fun j k h => by
  have := mul_right_cancel₀ Complex.two_pi_I_ne_zero (add_left_cancel h)
  exact_mod_cast this

lemma ex_fibre (z : ℂ) : ex ⁻¹' {ex z} = range fun k : ℤ => z + k * (2 * π * Complex.I) := by
  ext w
  rw [mem_preimage, mem_singleton_iff, ex_eq]
  exact ⟨fun ⟨k, h⟩ => ⟨k, h.symm⟩, fun ⟨k, h⟩ => ⟨k, h.symm⟩⟩

lemma ex_fibres (c : P) : (ex ⁻¹' {c}).Countable ∧ (ex ⁻¹' {c}).Infinite := by
  obtain ⟨z, rfl⟩ := ex_surjective c
  rw [ex_fibre]
  exact ⟨countable_range _, infinite_range_of_injective (period_injective z)⟩

/-! ### Step 2 -/

/-- The exponential map on the plane without `0`. -/
def ex' (z : P) : P := ex z.1

lemma oP : IsOpen P := isClosed_singleton.isOpen_compl

lemma ex'_facts : Function.Surjective ex' ∧ IsLocalHomeomorph ex' := by
  refine ⟨fun c => ?_, partA.isLocalHomeomorph.comp oP.isOpenEmbedding_subtypeVal.isLocalHomeomorph⟩
  obtain ⟨z, hz, h0⟩ := (ex_fibres c).2.exists_notMem_finite (finite_singleton 0)
  exact ⟨⟨z, h0⟩, hz⟩

lemma ex'_fibres (c : P) : (ex' ⁻¹' {c}).Countable ∧ (ex' ⁻¹' {c}).Infinite := by
  have : Subtype.val '' (ex' ⁻¹' {c}) = ex ⁻¹' {c} \ {0} := by
    ext z
    exact ⟨fun ⟨w, hw, h⟩ => h ▸ ⟨hw, w.2⟩, fun hz => ⟨⟨z, hz.2⟩, hz.1, rfl⟩⟩
  constructor
  · refine countable_of_injective_of_countable_image Subtype.val_injective.injOn ?_
    rw [this]; exact (ex_fibres c).1.mono sdiff_subset
  · refine Infinite.of_image Subtype.val ?_
    rw [this]; exact (ex_fibres c).2.sdiff (finite_singleton 0)

theorem partB : ¬ IsCoveringMap ex' := by
  intro cov
  let one : P := ⟨1, one_ne_zero⟩
  have H := cov one
  have : Nonempty (ex' ⁻¹' {one}) := (ex'_fibres one).2.nonempty.to_subtype
  have := H.discreteTopology_fiber
  let t := H.toTrivialization
  let D := Metric.ball (0 : ℂ) 1
  -- a small disc `A` around `1` in the evenly covered set and in `exp D`
  have oO : IsOpen (Subtype.val '' t.baseSet ∩ Complex.exp '' D) :=
    (oP.isOpenMap_subtypeVal _ t.open_baseSet).inter (Complex.isOpenMap_exp _ Metric.isOpen_ball)
  obtain ⟨ε, hε, sub⟩ := Metric.isOpen_iff.1 oO 1
    ⟨⟨one, H.mem_toTrivialization_baseSet, rfl⟩, 0, Metric.mem_ball_self one_pos, Complex.exp_zero⟩
  let A := Metric.ball (1 : ℂ) ε
  have A0 (w : A) : w.1 ∈ P := by obtain ⟨⟨c, -, hc⟩, -⟩ := sub w.2; exact hc ▸ c.2
  let i (w : A) : P := ⟨w, A0 w⟩
  have Ab (w : A) : i w ∈ t.baseSet := by
    obtain ⟨⟨c, hc, h⟩, -⟩ := sub w.2
    exact (show c = i w from Subtype.ext h) ▸ hc
  -- a point `a ≠ 1` of `A`, and `z ∈ D` over it
  have ha : (1 + (ε / 2 : ℝ) : ℂ) ∈ A := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  let a : A := ⟨_, ha⟩
  obtain ⟨-, z, hz, hza⟩ := sub ha
  have z0 : z ≠ 0 := by
    rintro rfl
    rw [Complex.exp_zero] at hza
    have : (0 : ℝ) = ε / 2 := by exact_mod_cast (add_eq_left.1 hza.symm).symm
    linarith
  let z' : P := ⟨z, z0⟩
  have z'a : ex' z' = i a := Subtype.ext hza
  -- the sheet through `z`, as the image of `A`
  let s (w : A) : P := t.toOpenPartialHomeomorph.symm (i w, (t z').2)
  have tar (w : A) : (i w, (t z').2) ∈ t.target := t.mem_target.2 (Ab w)
  have es (w : A) : ex' (s w) = i w := t.proj_symm_apply (tar w)
  have sa : s a = z' := by
    have := t.symm_apply_mk_proj (x := z') (t.mem_source.2 (z'a ▸ Ab a))
    rwa [z'a] at this
  have cs : Continuous s := by
    refine t.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous ?_ tar
    exact (continuous_subtypeVal.subtype_mk _).prodMk continuous_const
  let V : Set ℂ := range fun w => (s w).1
  have : PreconnectedSpace A :=
    isPreconnected_iff_preconnectedSpace.1 (convex_ball (1 : ℂ) ε).isPreconnected
  have conn : IsPreconnected V := isPreconnected_range (continuous_subtypeVal.comp cs)
  -- the other discs `D + 2πik`
  let D' : Set ℂ := ⋃ k ∈ {k : ℤ | k ≠ 0}, Metric.ball ((k : ℂ) * (2 * π * Complex.I)) 1
  have oD' : IsOpen D' := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have dis : Disjoint D D' := by
    refine disjoint_left.2 fun x h1 h2 => ?_
    obtain ⟨k, hk, h2⟩ := mem_iUnion₂.1 h2
    rw [mem_ball_iff_norm] at h1 h2
    refine hk (small ?_)
    rw [← norm_period]
    calc _ = ‖(x - 0) - (x - k * (2 * π * Complex.I))‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
      _ < 2 := by linarith
  have cover : V ⊆ D ∪ D' := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨-, d, hd, h⟩ := sub w.2
    have : ex (s w).1 = ex d := (es w).trans (Subtype.ext h.symm)
    obtain ⟨k, hk⟩ := ex_eq.1 this
    change (s w).1 ∈ _
    rw [hk]
    rcases eq_or_ne k 0 with rfl | k0
    · left; simpa using hd
    · refine .inr (mem_iUnion₂.2 ⟨k, k0, ?_⟩)
      rw [mem_ball_iff_norm, add_sub_cancel_right]
      simpa using mem_ball_iff_norm.1 hd
  have inD : V ⊆ D := conn.subset_left_of_subset_union Metric.isOpen_ball oD' dis cover
    ⟨z, ⟨a, congrArg Subtype.val sa⟩, hz⟩
  -- but the only point of `D` over `1` is `0`
  let o : A := ⟨1, Metric.mem_ball_self hε⟩
  have so : (s o).1 ∈ D := inD ⟨o, rfl⟩
  have : ex (s o).1 = ex 0 := (es o).trans (Subtype.ext Complex.exp_zero.symm)
  obtain ⟨k, hk⟩ := ex_eq.1 this
  rw [zero_add] at hk
  have k0 : k = 0 := small (by
    rw [← norm_period, ← hk]
    have := mem_ball_zero_iff.1 so
    linarith)
  exact (s o).2 (by rw [mem_singleton_iff, hk, k0]; simp)

/-! ### Step 3 -/

/-- The plane without the integer multiples of `π`. -/
abbrev Q : Set ℂ := {z | ∀ k : ℤ, z ≠ k * π}
abbrev X : Set ℂ := {1, -1}ᶜ

lemma mem_Q {z : ℂ} : z ∈ Q ↔ Complex.sin z ≠ 0 := by
  rw [Ne, Complex.sin_eq_zero_iff]; push Not; rfl

lemma cos_mem {z : ℂ} : Complex.cos z ∈ X ↔ z ∈ Q := by
  rw [mem_Q, mem_compl_iff, not_iff_not, mem_insert_iff, mem_singleton_iff, ← sq_eq_one_iff,
    ← pow_eq_zero_iff (two_ne_zero) (a := Complex.sin z)]
  have := Complex.sin_sq_add_cos_sq z
  constructor <;> intro h <;> linear_combination this - h

/-- The cosine as a map of these sets. -/
def co (z : Q) : X := ⟨Complex.cos z, cos_mem.2 z.2⟩

lemma co_local : IsLocalHomeomorph co := by
  have oX : IsOpen X := (toFinite ({1, -1} : Set ℂ)).isClosed.isOpen_compl
  have eQ : Q = Complex.cos ⁻¹' X := ext fun z => cos_mem.symm
  refine restrict_local (f := Complex.cos) (eQ ▸ oX.preimage Complex.continuous_cos) oX ?_ co
    fun _ => rfl
  intro z hz
  have h := (Complex.hasStrictDerivAt_cos z).hasStrictFDerivAt_equiv (neg_ne_zero.2 (mem_Q.1 hz))
  exact ⟨h.toOpenPartialHomeomorph _, h.mem_toOpenPartialHomeomorph_source,
    h.toOpenPartialHomeomorph_coe.symm⟩

lemma co_surjective : Function.Surjective co := fun c => by
  obtain ⟨z, hz⟩ := Complex.cos_surjective c.1
  exact ⟨⟨z, cos_mem.1 (hz ▸ c.2)⟩, Subtype.ext hz⟩

/-- `cos z = cos w` exactly if `z - w` or `z + w` is in `2πℤ`. -/
lemma cos_eq {z w : ℂ} : Complex.cos z = Complex.cos w ↔
    ∃ k : ℤ, z = w + 2 * π * k ∨ z = -w + 2 * π * k := by
  rw [← sub_eq_zero, Complex.cos_sub_cos, mul_eq_zero, mul_eq_zero]
  simp only [neg_eq_zero, OfNat.ofNat_ne_zero, false_or, Complex.sin_eq_zero_iff]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact ⟨k, .inr (by linear_combination 2 * hk)⟩
    · exact ⟨k, .inl (by linear_combination 2 * hk)⟩
  · rintro ⟨k, rfl | rfl⟩
    · exact .inr ⟨k, by ring⟩
    · exact .inl ⟨k, by ring⟩

/-- The maps `z ↦ ±z + 2πk`. -/
def G : Subgroup (Equiv.Perm ℂ) where
  carrier := {σ | ∃ k : ℤ, (∀ z, σ z = z + 2 * π * k) ∨ ∀ z, σ z = -z + 2 * π * k}
  one_mem' := ⟨0, .inl fun z => by simp⟩
  mul_mem' := by
    rintro σ τ ⟨j, hj | hj⟩ ⟨k, hk | hk⟩
    · exact ⟨j + k, .inl fun z => by rw [Equiv.Perm.mul_apply, hj, hk]; push_cast; ring⟩
    · exact ⟨j + k, .inr fun z => by rw [Equiv.Perm.mul_apply, hj, hk]; push_cast; ring⟩
    · exact ⟨j - k, .inr fun z => by rw [Equiv.Perm.mul_apply, hj, hk]; push_cast; ring⟩
    · exact ⟨j - k, .inl fun z => by rw [Equiv.Perm.mul_apply, hj, hk]; push_cast; ring⟩
  inv_mem' := by
    rintro σ ⟨k, hk | hk⟩
    · refine ⟨-k, .inl fun z => ?_⟩
      change σ.symm z = _
      rw [Equiv.symm_apply_eq, hk]; push_cast; ring
    · refine ⟨k, .inr fun z => ?_⟩
      change σ.symm z = _
      rw [Equiv.symm_apply_eq, hk]; ring

lemma G_cos (g : G) (z : ℂ) : Complex.cos (g.1 z) = Complex.cos z := by
  obtain ⟨σ, k, h | h⟩ := g
  · exact cos_eq.2 ⟨k, .inl (h z)⟩
  · exact cos_eq.2 ⟨k, .inr (h z)⟩

/-- The set is a union of orbits, so the group acts on it. -/
instance : MulAction G Q where
  smul g z := ⟨g.1 z, cos_mem.1 (by rw [G_cos]; exact cos_mem.2 z.2)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

lemma G_val (g : G) (z : Q) : (g • z).1 = g.1 z.1 := rfl

/-- The elements of `G` preserve distances. -/
lemma G_dist (g : G) (z w : ℂ) : ‖g.1 z - g.1 w‖ = ‖z - w‖ := by
  obtain ⟨σ, k, h | h⟩ := g
  · change ‖σ z - σ w‖ = _
    rw [h, h, add_sub_add_right_eq_sub]
  · change ‖σ z - σ w‖ = _
    rw [h, h, add_sub_add_right_eq_sub, neg_sub_neg, norm_sub_rev]

/-- There is a positive `δ` such that all `gz` with `g ≠ 1` have at least the distance `δ` from `z`:
only finitely many points `-z + 2πk` lie in the disc of radius `1`. -/
lemma gap (z : Q) : ∃ δ : ℝ, 0 < δ ∧ ∀ g : G, g ≠ 1 → δ ≤ ‖g.1 z.1 - z.1‖ := by
  let d (k : ℤ) : ℝ := ‖(-z.1 + 2 * π * k) - z.1‖
  have dpos (k : ℤ) : 0 < d k := by
    refine norm_pos_iff.2 fun h => z.2 k ?_
    linear_combination -h / 2
  have nk (k : ℤ) : ‖(2 * π * k : ℂ)‖ = 2 * π * |(k : ℝ)| := by
    rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]; norm_num
  have fin : {k : ℤ | d k ≤ 1}.Finite := by
    refine (finite_Icc (-⌈1 + ‖2 * z.1‖⌉) ⌈1 + ‖2 * z.1‖⌉).subset fun k hk => ?_
    have h1 : ‖(2 * π * k : ℂ)‖ ≤ 1 + ‖2 * z.1‖ := by
      calc _ = ‖((-z.1 + 2 * π * k) - z.1) + 2 * z.1‖ := by congr 1; ring
        _ ≤ d k + ‖2 * z.1‖ := norm_add_le _ _
        _ ≤ _ := by have : d k ≤ 1 := hk; linarith
    rw [nk] at h1
    have h2 : |(k : ℝ)| ≤ ⌈1 + ‖2 * z.1‖⌉ := by
      have := Int.le_ceil (1 + ‖2 * z.1‖)
      nlinarith [Real.pi_gt_three, abs_nonneg (k : ℝ)]
    exact abs_le.1 (by exact_mod_cast h2)
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ k, δ ≤ d k := by
    rcases {k : ℤ | d k ≤ 1}.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun k => ?_⟩
      by_contra hk
      exact (h ▸ (le_of_not_ge hk : k ∈ {k : ℤ | d k ≤ 1}) : k ∈ (∅ : Set ℤ))
    · obtain ⟨m, -, hm⟩ := exists_min_image _ d fin h
      refine ⟨min 1 (d m), lt_min one_pos (dpos m), fun k => ?_⟩
      by_cases hk : d k ≤ 1
      · exact (min_le_right _ _).trans (hm k hk)
      · exact (min_le_left _ _).trans (le_of_not_ge hk)
  refine ⟨min δ 1, lt_min δ0 one_pos, fun g hg => ?_⟩
  obtain ⟨σ, k, h | h⟩ := g
  · refine (min_le_right _ _).trans ?_
    change 1 ≤ ‖σ z.1 - z.1‖
    rw [h, add_sub_cancel_left, nk]
    have : k ≠ 0 := by
      rintro rfl
      exact hg (Subtype.ext (Equiv.ext fun w => by
        change σ w = w
        rw [h]; simp))
    have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs this
    nlinarith [Real.pi_gt_three]
  · refine (min_le_left _ _).trans ?_
    change δ ≤ ‖σ z.1 - z.1‖
    rw [h]; exact hδ k

theorem co_quotient : IsQuotientCoveringMap co G := by
  refine { toIsQuotientMap := co_local.isOpenMap.isQuotientMap co_local.continuous co_surjective
           toContinuousConstSMul := ⟨fun g => ?_⟩
           apply_eq_iff_mem_orbit := ?_
           disjoint := fun z => ?_ }
  · refine Continuous.subtype_mk (f := fun z : Q => g.1 z.1) ?_ _
    obtain ⟨σ, k, h | h⟩ := g <;> simp only [h] <;> fun_prop
  · intro z w
    rw [Subtype.ext_iff]
    change Complex.cos z = Complex.cos w ↔ _
    constructor
    · intro h
      obtain ⟨k, h | h⟩ := cos_eq.1 h
      · exact ⟨⟨Equiv.addRight (2 * π * k), k, .inl fun _ => rfl⟩, Subtype.ext h.symm⟩
      · exact ⟨⟨(Equiv.neg ℂ).trans (Equiv.addRight (2 * π * k)), k, .inr fun _ => rfl⟩,
          Subtype.ext h.symm⟩
    · rintro ⟨g, rfl⟩
      exact G_cos g w
  · obtain ⟨δ, δ0, hδ⟩ := gap z
    refine ⟨Subtype.val ⁻¹' Metric.ball z.1 (δ / 2),
      continuous_subtypeVal.continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds _ (by linarith)), ?_⟩
    rintro g ⟨_, ⟨w, hw, rfl⟩, hg⟩
    by_contra ne
    have hw : ‖w.1 - z.1‖ < δ / 2 := mem_ball_iff_norm.1 hw
    have hg : ‖g.1 w.1 - z.1‖ < δ / 2 := mem_ball_iff_norm.1 hg
    have h1 := G_dist g z.1 w.1
    rw [norm_sub_rev z.1] at h1
    have h2 := norm_add_le (g.1 z.1 - g.1 w.1) (g.1 w.1 - z.1)
    rw [sub_add_sub_cancel] at h2
    linarith [hδ g ne]

theorem partC : IsCoveringMap co := Arche.Lessons.Coverings.FreeQuotient.covering co_quotient

lemma co_fibres (c : X) : (co ⁻¹' {c}).Countable ∧ (co ⁻¹' {c}).Infinite := by
  obtain ⟨z, rfl⟩ := co_surjective c
  constructor
  · refine countable_of_injective_of_countable_image (f := Subtype.val)
      Subtype.val_injective.injOn (((countable_range fun k : ℤ => z.1 + 2 * π * k).union
        (countable_range fun k : ℤ => -z.1 + 2 * π * k)).mono ?_)
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨k, h | h⟩ := cos_eq.1 (congrArg Subtype.val hw : Complex.cos w = Complex.cos z)
    · exact .inl ⟨k, h.symm⟩
    · exact .inr ⟨k, h.symm⟩
  · have eq (k : ℤ) : Complex.cos (z.1 + 2 * π * k) = Complex.cos z := cos_eq.2 ⟨k, .inl rfl⟩
    refine infinite_of_injective_forall_mem
      (f := fun k : ℤ => (⟨z.1 + 2 * π * k, cos_mem.1 (by rw [eq]; exact cos_mem.2 z.2)⟩ : Q))
      (fun j k h => ?_) fun k => Subtype.ext (eq k)
    have h := add_left_cancel (congrArg Subtype.val h)
    have := mul_left_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) h
    exact_mod_cast this

/-- `x.top.sheets.which-cover.solution`. -/
theorem whichCover :
    -- (a)
    (Function.Surjective ex ∧ IsCoveringMap ex ∧
      ∀ c, (ex ⁻¹' {c}).Countable ∧ (ex ⁻¹' {c}).Infinite) ∧
    -- (b)
    (Function.Surjective ex' ∧ IsLocalHomeomorph ex' ∧ ¬ IsCoveringMap ex' ∧
      ∀ c, (ex' ⁻¹' {c}).Countable ∧ (ex' ⁻¹' {c}).Infinite) ∧
    -- (c)
    (Function.Surjective co ∧ IsCoveringMap co ∧
      ∀ c, (co ⁻¹' {c}).Countable ∧ (co ⁻¹' {c}).Infinite) :=
  ⟨⟨ex_surjective, partA, ex_fibres⟩, ⟨ex'_facts.1, ex'_facts.2, partB, ex'_fibres⟩,
    co_surjective, partC, co_fibres⟩

end Arche.Lessons.Next.N4Sheets.WhichCover
