import Arche.Lessons.Manifolds.OneManifolds
import TauCeti.Geometry.Manifold.RegularValue.Fibre

/-! Step 1 of `geo.manifolds.degree-two.proof`: a proper function on a manifold of dimension one
takes two regular values equally often modulo two. -/

open Set Filter Topology TauCeti
open scoped Manifold ContDiff

namespace Arche.Lessons.Manifolds.CurveParity

/-! ### Changes of the sign -/

/-- The function `g` passes through the value `c` with a derivative that is not zero. -/
def Crosses (g : ℝ → ℝ) (c : ℝ) : Prop := ∀ x, g x = c → ∃ g', HasDerivAt g g' x ∧ g' ≠ 0

theorem same_sign {g : ℝ → ℝ} (hg : Continuous g) {c p q : ℝ} (pq : p ≤ q)
    (h : ∀ x ∈ Icc p q, g x ≠ c) : 0 < (g p - c) * (g q - c) := by
  by_contra n
  have hp : g p - c ≠ 0 := sub_ne_zero.mpr (h p ⟨le_rfl, pq⟩)
  have hq : g q - c ≠ 0 := sub_ne_zero.mpr (h q ⟨pq, le_rfl⟩)
  have n' := lt_of_le_of_ne (not_lt.mp n) (mul_ne_zero hp hq)
  have : c ∈ uIcc (g p) (g q) := by
    rcases mul_neg_iff.mp n' with ⟨a, b⟩ | ⟨a, b⟩
    · exact mem_uIcc.mpr (.inr ⟨by linarith, by linarith⟩)
    · exact mem_uIcc.mpr (.inl ⟨by linarith, by linarith⟩)
  obtain ⟨x, hx, e⟩ := intermediate_value_uIcc hg.continuousOn this
  exact h x (uIcc_of_le pq ▸ hx) e

/-- At a crossing the difference `g - c` changes its sign. -/
theorem change {g : ℝ → ℝ} {c z : ℝ} (hz : g z = c) {g' : ℝ} (h : HasDerivAt g g' z)
    (n : g' ≠ 0) : ∃ ε > 0, (∀ x ∈ Ioo (z - ε) z, (g x - c) * g' < 0) ∧
      ∀ x ∈ Ioo z (z + ε), 0 < (g x - c) * g' := by
  have lim := hasDerivAt_iff_tendsto_slope.mp h
  have ev : ∀ᶠ x in 𝓝[≠] z, 0 < slope g z x * g' :=
    (lim.mul_const g').eventually (lt_mem_nhds (mul_self_pos.mpr n))
  obtain ⟨ε, he, hε⟩ := Metric.mem_nhdsWithin_iff.mp ev
  have key : ∀ x, |x - z| < ε → x ≠ z → 0 < (x - z)⁻¹ * ((g x - c) * g') := by
    intro x hx hn
    have := hε ⟨by rwa [Metric.mem_ball, Real.dist_eq], hn⟩
    rw [mem_ofPred_eq, slope_def_field, hz, div_eq_inv_mul, mul_assoc] at this
    exact this
  refine ⟨ε, he, fun x hx => ?_, fun x hx => ?_⟩
  · have := key x (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]) hx.2.ne
    exact neg_of_mul_pos_right this (inv_nonpos.mpr (by linarith [hx.2]))
  · have := key x (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]) hx.1.ne'
    exact pos_of_mul_pos_right this (inv_nonneg.mpr (by linarith [hx.1]))

/-- The number of the crossings between `a` and `b` is even exactly if `g - c` has the same sign
at `a` and at `b`. -/
theorem crossings {g : ℝ → ℝ} (hg : Continuous g) {c a : ℝ} (hc : Crosses g c) (ga : g a ≠ c) :
    ∀ n b, a ≤ b → g b ≠ c → {x ∈ Icc a b | g x = c}.Finite → {x ∈ Icc a b | g x = c}.ncard = n →
      (Even n ↔ 0 < (g a - c) * (g b - c)) := by
  intro n
  induction n with
  | zero =>
    intro b ab _ fin h0
    have e := (ncard_eq_zero fin).mp h0
    simpa using same_sign hg ab fun x hx h =>
      (eq_empty_iff_forall_notMem.mp e x ⟨hx, h⟩).elim
  | succ n ih =>
    intro b ab gb fin hn
    have ne : {x ∈ Icc a b | g x = c}.Nonempty := nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨z, ⟨hz, gz⟩, mz⟩ := fin.exists_maximal ne
    have mz' : ∀ x ∈ Icc a b, g x = c → x ≤ z := fun x hx h =>
      le_of_not_gt fun l => absurd (mz ⟨hx, h⟩ l.le) (not_le.mpr l)
    have az : a < z := lt_of_le_of_ne hz.1 fun h => ga (h ▸ gz)
    have zb : z < b := lt_of_le_of_ne hz.2 fun h => gb (h ▸ gz)
    obtain ⟨g', hg', n0⟩ := hc z gz
    obtain ⟨ε, he, left, right⟩ := change gz hg' n0
    obtain ⟨p, hp1, hp2⟩ := exists_between (max_lt az (by linarith : z - ε < z))
    obtain ⟨q, hq1, hq2⟩ := exists_between (lt_min zb (by linarith : z < z + ε))
    have ap : a < p := (le_max_left _ _).trans_lt hp1
    have εp : z - ε < p := (le_max_right _ _).trans_lt hp1
    have qb : q < b := hq2.trans_le (min_le_left _ _)
    have qε : q < z + ε := hq2.trans_le (min_le_right _ _)
    have lp := left p ⟨εp, hp2⟩
    have rq := right q ⟨hq1, qε⟩
    have gp : g p ≠ c := fun h => by rw [h, sub_self, zero_mul] at lp; exact lt_irrefl _ lp
    have eq : {x ∈ Icc a p | g x = c} = {x ∈ Icc a b | g x = c} \ {z} := by
      ext x
      constructor
      · rintro ⟨hx, h⟩
        exact ⟨⟨⟨hx.1, by linarith [hx.2]⟩, h⟩, fun e : x = z => by linarith [hx.2]⟩
      · rintro ⟨⟨hx, h⟩, e⟩
        have lz : x < z := lt_of_le_of_ne (mz' x hx h) e
        refine ⟨⟨hx.1, le_of_not_gt fun l => ?_⟩, h⟩
        have := left x ⟨by linarith, lz⟩
        rw [h, sub_self, zero_mul] at this
        exact lt_irrefl _ this
    have s := ih p ap.le gp (eq ▸ fin.sdiff) (by
      rw [eq, ncard_sdiff_singleton_of_mem (show z ∈ {x ∈ Icc a b | g x = c} from ⟨hz, gz⟩), hn]
      rfl)
    have sq := same_sign hg (c := c) qb.le fun x hx h => by
      linarith [mz' x ⟨by linarith [hx.1], hx.2⟩ h, hx.1]
    have opp : (g p - c) * (g b - c) < 0 := by
      have h1 : (g p - c) * (g q - c) * (g' * g') < 0 := by
        have := mul_neg_of_neg_of_pos lp rq; nlinarith
      have h2 : (g p - c) * (g q - c) < 0 := neg_of_mul_neg_left h1 (mul_self_nonneg g')
      have h3 := mul_neg_of_neg_of_pos h2 sq
      have h4 : (g p - c) * (g b - c) * ((g q - c) * (g q - c)) < 0 := by nlinarith
      exact neg_of_mul_neg_left h4 (mul_self_nonneg _)
    rw [Nat.even_add_one, s]
    have nz : (g a - c) * (g p - c) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr ga) (sub_ne_zero.mpr gp)
    have key : (g a - c) * (g p - c) * ((g a - c) * (g b - c)) < 0 := by
      have := mul_neg_of_pos_of_neg (mul_self_pos.mpr (sub_ne_zero.mpr ga)) opp
      nlinarith
    constructor
    · intro h
      have := lt_of_le_of_ne (not_lt.mp h) nz
      exact pos_of_mul_neg_right key this.le
    · intro h h'
      exact absurd key (not_lt.mpr (mul_pos h' h).le)

/-- A function on the line whose values far out are not between `c` and `d`. -/
theorem line {g : ℝ → ℝ} (hg : Continuous g) {c d R : ℝ} (hc : Crosses g c) (hd : Crosses g d)
    (far : ∀ x, R ≤ |x| → g x ∉ uIcc c d) (fc : (g ⁻¹' {c}).Finite) (fd : (g ⁻¹' {d}).Finite) :
    Even (g ⁻¹' {c}).ncard ↔ Even (g ⁻¹' {d}).ncard := by
  set S := max R 0
  have S0 : 0 ≤ S := le_max_right _ _
  have fa := far (-S) (by rw [abs_neg, abs_of_nonneg S0]; exact le_max_left _ _)
  have fb := far S (by rw [abs_of_nonneg S0]; exact le_max_left _ _)
  have all {y : ℝ} (hy : y ∈ uIcc c d) : {x ∈ Icc (-S) S | g x = y} = g ⁻¹' {y} := by
    refine ext fun x => ⟨fun h => h.2, fun h => ⟨abs_le.mp (le_of_not_gt fun l => ?_), h⟩⟩
    exact far x ((le_max_left _ _).trans l.le) ((h : g x = y) ▸ hy)
  have out {y : ℝ} (h : y ∉ uIcc c d) : 0 < (y - c) * (y - d) := by
    rw [mem_uIcc, not_or, not_and, not_and] at h
    rcases le_or_gt c y with l | l <;> rcases le_or_gt d y with l' | l'
    · have : c ≠ y := fun e => h.2 l' e.ge
      have : d ≠ y := fun e => h.1 l e.ge
      exact mul_pos (sub_pos.mpr (lt_of_le_of_ne l ‹_›)) (sub_pos.mpr (lt_of_le_of_ne l' ‹_›))
    · exact absurd l'.le (h.1 l)
    · exact absurd l.le (h.2 l')
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hc' := crossings hg hc (a := -S) (fun h => fa (h ▸ left_mem_uIcc)) _ S (by linarith)
    (fun h => fb (h ▸ left_mem_uIcc)) (by rw [all left_mem_uIcc]; exact fc) rfl
  have hd' := crossings hg hd (a := -S) (fun h => fa (h ▸ right_mem_uIcc)) _ S (by linarith)
    (fun h => fb (h ▸ right_mem_uIcc)) (by rw [all right_mem_uIcc]; exact fd) rfl
  rw [all left_mem_uIcc] at hc'
  rw [all right_mem_uIcc] at hd'
  rw [hc', hd']
  have := mul_pos (out fa) (out fb)
  have e : (g (-S) - c) * (g S - c) * ((g (-S) - d) * (g S - d)) > 0 := by nlinarith
  exact ⟨fun h => pos_of_mul_pos_right e h.le, fun h => pos_of_mul_pos_left e h.le⟩

/-! ### Curves -/

variable {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace L]
  [ChartedSpace E L] [IsManifold 𝓘(ℝ, E) ∞ L] [T2Space L] [SecondCountableTopology L]

omit [IsManifold 𝓘(ℝ, E) ∞ L] [T2Space L] [SecondCountableTopology L] in
theorem crosses_of_regular {φ : ℝ → L} (hφ : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ φ) {τ : L → ℝ}
    (hτ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ τ) {c : ℝ} (hc : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ, ℝ) τ c) :
    Crosses (τ ∘ φ) c := by
  intro x hx
  have reg := (hc (φ x) hx).comp ((hφ x).isRegularPoint (by simp))
  rw [isRegularPoint_iff_surjective_fderiv] at reg
  have df : DifferentiableAt ℝ (τ ∘ φ) x :=
    (hτ.comp hφ.contMDiff).contDiff.differentiable (by simp) x
  refine ⟨_, df.hasDerivAt, fun z => ?_⟩
  obtain ⟨v, hv⟩ := reg 1
  have : fderiv ℝ (τ ∘ φ) x v = v * deriv (τ ∘ φ) x := by
    rw [← fderiv_apply_one_eq_deriv, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [this, z, mul_zero] at hv
  exact zero_ne_one hv

omit [IsManifold 𝓘(ℝ, E) ∞ L] [T2Space L] [SecondCountableTopology L] in
theorem finite_fibre (hE : Module.finrank ℝ E = 1) {τ : L → ℝ} {c d : ℝ}
    (cpt : IsCompact (τ ⁻¹' uIcc c d)) (hτ : Continuous τ)
    {y : ℝ} (hy : y ∈ uIcc c d)
    (hr : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ, ℝ) τ y) : (τ ⁻¹' {y}).Finite := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  exact (cpt.of_isClosed_subset (isClosed_singleton.preimage hτ)
    (preimage_mono (singleton_subset_iff.mpr hy))).finite (hr.isDiscrete_preimage (by simp [hE]))

/-- The claim for one component. -/
theorem connected [ConnectedSpace L] (hE : Module.finrank ℝ E = 1) {τ : L → ℝ}
    (hτ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ τ) {c d : ℝ} (cpt : IsCompact (τ ⁻¹' uIcc c d))
    (hc : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ, ℝ) τ c) (hd : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ, ℝ) τ d) :
    Even (τ ⁻¹' {c}).ncard ↔ Even (τ ⁻¹' {d}).ncard := by
  have fc := finite_fibre hE cpt hτ.continuous left_mem_uIcc hc
  have fd := finite_fibre hE cpt hτ.continuous right_mem_uIcc hd
  obtain ⟨lin, cir⟩ := OneManifolds.classification (I := 𝓘(ℝ, E)) (M := L) hE
  by_cases cL : CompactSpace L
  · -- on a circle the sign returns after one turn
    obtain ⟨Φ⟩ := cir cL
    have : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
    let φ : ℝ → L := fun t => Φ.symm (t : AddCircle (1:ℝ))
    have lφ : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ φ := fun t =>
      (AddCircle.isLocalDiffeomorph_coe 1 ∞ t).comp (hg := Φ.symm.isLocalDiffeomorph _)
    have per : ∀ t, φ (t + 1) = φ t := fun t => by simp [φ]
    have bij (a : ℝ) : BijOn φ (Ico a (a + 1)) univ := by
      refine ⟨mapsTo_univ _ _, fun x hx y hy e => ?_, fun q _ => ?_⟩
      · exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hx hy).mp (Φ.symm.injective e)
      · have : Φ q ∈ ((↑) : ℝ → AddCircle (1:ℝ)) '' Ico a (a + 1) := by
          rw [AddCircle.coe_image_Ico_eq]; trivial
        obtain ⟨t, ht, e⟩ := this
        exact ⟨t, ht, by simp [φ, e]⟩
    have cg : Continuous (τ ∘ φ) := hτ.continuous.comp lφ.contMDiff.continuous
    obtain ⟨a, -, ha⟩ : ∃ a ∈ Ico (0:ℝ) (0 + 1), φ a ∉ τ ⁻¹' {c} ∪ τ ⁻¹' {d} := by
      by_contra! h
      refine (Ico_infinite (by norm_num : (0:ℝ) < 0 + 1)) ?_
      exact Finite.of_finite_image ((fc.union fd).subset (image_subset_iff.mpr h)) (bij 0).injOn
    have count {y : ℝ} (hy : φ a ∉ τ ⁻¹' {y}) (fy : (τ ⁻¹' {y}).Finite) :
        {x ∈ Icc a (a + 1) | (τ ∘ φ) x = y}.Finite ∧
        {x ∈ Icc a (a + 1) | (τ ∘ φ) x = y}.ncard = (τ ⁻¹' {y}).ncard := by
      have b : BijOn φ {x ∈ Icc a (a + 1) | (τ ∘ φ) x = y} (τ ⁻¹' {y}) := by
        have sub : ∀ x ∈ {x ∈ Icc a (a + 1) | (τ ∘ φ) x = y}, x ∈ Ico a (a + 1) := by
          rintro x ⟨hx, h⟩
          refine ⟨hx.1, lt_of_le_of_ne hx.2 fun e => hy ?_⟩
          rw [← per, ← e]; exact h
        refine ⟨fun x hx => hx.2, (bij a).injOn.mono sub, fun q hq => ?_⟩
        obtain ⟨x, hx, rfl⟩ := (bij a).surjOn (mem_univ q)
        exact ⟨x, ⟨Ico_subset_Icc_self hx, hq⟩, rfl⟩
      exact ⟨b.finite_iff_finite.mpr fy, b.ncard_eq⟩
    have ev {y : ℝ} (hy : φ a ∉ τ ⁻¹' {y}) (fy : (τ ⁻¹' {y}).Finite)
        (hr : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ, ℝ) τ y) : Even (τ ⁻¹' {y}).ncard := by
      obtain ⟨f, e⟩ := count hy fy
      have e1 : (τ ∘ φ) (a + 1) = (τ ∘ φ) a := congrArg τ (per a)
      refine (crossings cg (crosses_of_regular lφ hτ hr) hy _ (a + 1) (by linarith)
        (by rw [e1]; exact hy) f e).mpr ?_
      rw [e1]
      exact mul_self_pos.mpr (sub_ne_zero.mpr hy)
    exact iff_of_true (ev (fun h => ha (.inl h)) fc hc) (ev (fun h => ha (.inr h)) fd hd)
  · obtain ⟨Φ⟩ := lin cL
    have cg : Continuous (τ ∘ Φ.symm) := hτ.continuous.comp Φ.symm.continuous
    have hcr {y : ℝ} (hr : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ, ℝ) τ y) :=
      crosses_of_regular Φ.symm.isLocalDiffeomorph hτ hr
    have count (y : ℝ) : (τ ∘ Φ.symm) ⁻¹' {y} = Φ '' (τ ⁻¹' {y}) :=
      (Φ.toEquiv.image_eq_preimage_symm (τ ⁻¹' {y})).symm
    have cpt' : IsCompact ((τ ∘ Φ.symm) ⁻¹' uIcc c d) := by
      rw [show (τ ∘ Φ.symm) ⁻¹' uIcc c d = Φ '' (τ ⁻¹' uIcc c d) from
        (Φ.toEquiv.image_eq_preimage_symm (τ ⁻¹' uIcc c d)).symm]
      exact cpt.image Φ.continuous
    obtain ⟨R, hR⟩ := cpt'.isBounded.exists_norm_le
    have := line cg (R := R + 1) (hcr hc) (hcr hd)
      (fun x hx h => by linarith [hR x h, Real.norm_eq_abs x])
      (count c ▸ fc.image _) (count d ▸ fd.image _)
    have inj : Function.Injective Φ := Φ.injective
    rwa [count, count, ncard_image_of_injective _ inj, ncard_image_of_injective _ inj] at this

/-- geo.manifolds.degree-two.proof, step 1. A smooth function `τ` on a manifold of dimension one,
proper as a map to the interval `T`, takes two regular values equally often modulo two. -/
theorem parity (hE : Module.finrank ℝ E = 1) {τ : L → ℝ} {T : Set ℝ} (oT : T.OrdConnected)
    (hτ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ τ)
    (proper : ∀ K ⊆ T, IsCompact K → IsCompact (τ ⁻¹' K)) {c d : ℝ} (cT : c ∈ T) (dT : d ∈ T)
    (hc : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ, ℝ) τ c) (hd : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ, ℝ) τ d) :
    (τ ⁻¹' {c}).Finite ∧ (τ ⁻¹' {d}).Finite ∧
      (Even (τ ⁻¹' {c}).ncard ↔ Even (τ ⁻¹' {d}).ncard) := by
  classical
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have cpt := proper _ (oT.uIcc_subset cT dT) isCompact_uIcc
  have fc := finite_fibre hE cpt hτ.continuous left_mem_uIcc hc
  have fd := finite_fibre hE cpt hτ.continuous right_mem_uIcc hd
  refine ⟨fc, fd, ?_⟩
  have : LocallyConnectedSpace L := ChartedSpace.locallyConnectedSpace E L
  let π : L → ConnectedComponents L := (↑)
  have comp (k : ConnectedComponents L) :
      (((fc.toFinset.filter fun x => π x = k).card : ℕ) : ZMod 2) =
        ((fd.toFinset.filter fun x => π x = k).card : ℕ) := by
    obtain ⟨x₀, rfl⟩ := ConnectedComponents.surjective_coe k
    let C : TopologicalSpace.Opens L := ⟨connectedComponent x₀, isOpen_connectedComponent⟩
    have : ConnectedSpace C := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
    have hC : Topology.IsClosedEmbedding (Subtype.val : C → L) :=
      isClosed_connectedComponent.isClosedEmbedding_subtypeVal
    have key := connected (L := C) hE (τ := fun x => τ x) (hτ.comp contMDiff_subtypeVal)
      (hC.isCompact_preimage cpt) (hc.restrict C) (hd.restrict C)
    have card {y : ℝ} (fy : (τ ⁻¹' {y}).Finite) :
        ((fun x : C => τ x) ⁻¹' {y}).ncard = (fy.toFinset.filter fun x => π x = π x₀).card := by
      rw [← ncard_image_of_injective _ Subtype.val_injective, ← ncard_coe_finset]
      congr 1
      ext x
      simp only [mem_image, mem_preimage, mem_singleton_iff, Subtype.exists, exists_and_left,
        exists_prop, exists_eq_right_right, Finset.coe_filter, Finite.mem_toFinset, mem_ofPred_eq]
      refine and_congr_right fun _ => ?_
      exact ⟨fun h => ConnectedComponents.coe_eq_coe'.mpr h,
        fun h => ConnectedComponents.coe_eq_coe'.mp h⟩
    rw [card fc, card fd] at key
    rcases Nat.even_or_odd (fc.toFinset.filter fun x => π x = π x₀).card with h | h
    · rw [(ZMod.natCast_eq_zero_iff_even).mpr h, (ZMod.natCast_eq_zero_iff_even).mpr (key.mp h)]
    · rw [(ZMod.natCast_eq_one_iff_odd).mpr h, (ZMod.natCast_eq_one_iff_odd).mpr
        (Nat.not_even_iff_odd.mp fun h' => Nat.not_even_iff_odd.mpr h (key.mpr h'))]
  let F := (fc.toFinset ∪ fd.toFinset).image π
  have sum {y : ℝ} (fy : (τ ⁻¹' {y}).Finite) (s : fy.toFinset ⊆ fc.toFinset ∪ fd.toFinset) :
      (((τ ⁻¹' {y}).ncard : ℕ) : ZMod 2) =
        ∑ k ∈ F, (((fy.toFinset.filter fun x => π x = k).card : ℕ) : ZMod 2) := by
    rw [ncard_eq_toFinset_card _ fy, Finset.card_eq_sum_card_fiberwise (f := π) (t := F)
      fun x hx => Finset.mem_image_of_mem π (s hx), Nat.cast_sum]
  rw [← ZMod.natCast_eq_zero_iff_even, ← ZMod.natCast_eq_zero_iff_even,
    sum fc Finset.subset_union_left, sum fd Finset.subset_union_right,
    Finset.sum_congr rfl fun k _ => comp k]

end Arche.Lessons.Manifolds.CurveParity
