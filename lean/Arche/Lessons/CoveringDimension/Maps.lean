import Arche.Lessons.CoveringDimension.Walls
import Arche.Lessons.CoveringDimension.Sum
import Arche.Lessons.CompactSpaces.Tietze

/-!
# Dimension and maps to spheres

Certifies `top.dimension.maps.proof`. The condition `dim X ≤ n` is `CovLE X (n + 1)`.
-/

noncomputable section
namespace Arche.Lessons.CoveringDimension.Maps
open Set Metric Basic Shared

/-- Every continuous map from a closed subset of `X` to `T` is the restriction of a continuous
map from `X` to `T`. -/
def Extends (X T : Type*) [TopologicalSpace X] [TopologicalSpace T] : Prop :=
  ∀ A : Set X, IsClosed A → ∀ f : C(A, T), ∃ F : C(X, T), ∀ a : A, F a = f a

/-- The sphere `S^n` in the Euclidean space of `n + 1` coordinates. -/
abbrev S (n : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The boundary `Q` of the cube: the points whose largest coordinate has the absolute value `1`. -/
abbrev Q (n : ℕ) := sphere (0 : Fin (n + 1) → ℝ) 1

/-! ### Step 1 -/

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The map `y ↦ y / ‖y‖` between the unit spheres of two norms. -/
def radial (L : E ≃L[ℝ] F) (y : sphere (0 : E) 1) : sphere (0 : F) 1 :=
  ⟨‖L y‖⁻¹ • L y, by
    have : L y ≠ 0 := fun h => ne_zero_of_mem_unit_sphere y (L.map_eq_zero_iff.1 h)
    simpa using norm_smul_inv_norm (𝕜 := ℝ) this⟩

theorem radial_ne (L : E ≃L[ℝ] F) (y : sphere (0 : E) 1) : ‖L y‖ ≠ 0 := fun h =>
  ne_zero_of_mem_unit_sphere y (L.map_eq_zero_iff.1 (norm_eq_zero.1 h))

theorem radial_continuous (L : E ≃L[ℝ] F) : Continuous (radial L) := by
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun y : sphere (0 : E) 1 => L y := L.continuous.comp continuous_subtypeVal
  exact (h.norm.inv₀ (radial_ne L)).smul h

theorem radial_inverse (L : E ≃L[ℝ] F) (y : sphere (0 : E) 1) :
    radial L.symm (radial L y) = y := by
  have hy : ‖(y : E)‖ = 1 := by simp
  have h := radial_ne L y
  apply Subtype.ext
  change ‖L.symm (‖L y‖⁻¹ • L y)‖⁻¹ • L.symm (‖L y‖⁻¹ • L y) = y
  rw [map_smul, L.symm_apply_apply, norm_smul, hy, norm_inv, norm_norm, mul_one, inv_inv,
    smul_smul, mul_inv_cancel₀ h, one_smul]

/-- The two maps are inverse to each other. -/
def sphereHomeomorph (L : E ≃L[ℝ] F) : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 where
  toFun := radial L
  invFun := radial L.symm
  left_inv := radial_inverse L
  right_inv := radial_inverse L.symm
  continuous_toFun := radial_continuous L
  continuous_invFun := radial_continuous L.symm
end

theorem Extends.congr {X T T' : Type*} [TopologicalSpace X] [TopologicalSpace T]
    [TopologicalSpace T'] (h : Extends X T) (e : T ≃ₜ T') : Extends X T' := fun A hA f => by
  obtain ⟨F, hF⟩ := h A hA (ContinuousMap.comp ⟨e.symm, e.symm.continuous⟩ f)
  refine ⟨ContinuousMap.comp ⟨e, e.continuous⟩ F, fun a => ?_⟩
  change e (F a) = f a
  rw [hF]
  exact e.apply_symm_apply _

/-- Step 1. The condition for `S^n` is equivalent to the condition for `Q`. -/
theorem extends_iff (X : Type*) [TopologicalSpace X] (n : ℕ) :
    Extends X (S n) ↔ Extends X (Q n) :=
  let e := sphereHomeomorph (EuclideanSpace.equiv (Fin (n + 1)) ℝ)
  ⟨fun h => h.congr e, fun h => h.congr e.symm⟩

/-! ### Steps 2 and 3 -/

variable {X : Type*} [MetricSpace X] {n : ℕ}

/-- The function of Urysohn, also if one of the closed sets is empty. -/
theorem urysohn {P R : Set X} (hP : IsClosed P) (hR : IsClosed R) (h : Disjoint P R) :
    ∃ u : X → ℝ, Continuous u ∧ (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧ (∀ x, u x = 0 ↔ x ∈ P) ∧
      ∀ x, u x = 1 ↔ x ∈ R := by
  have zP : ∀ x, dst P x = 0 ↔ x ∈ P := fun x => by rw [dst_eq_zero, hP.closure_eq]
  have zR : ∀ x, dst R x = 0 ↔ x ∈ R := fun x => by rw [dst_eq_zero, hR.closure_eq]
  have pos : ∀ x, 0 < dst P x + dst R x := fun x => by
    have h1 := dst_nonneg P x
    have h2 := dst_nonneg R x
    refine lt_of_le_of_ne (by linarith) fun h0 => ?_
    exact disjoint_left.1 h ((zP x).1 (by linarith)) ((zR x).1 (by linarith))
  refine ⟨fun x => dst P x / (dst P x + dst R x), (dst_continuous P).div
    ((dst_continuous P).add (dst_continuous R)) fun x => (pos x).ne', fun x =>
    ⟨div_nonneg (dst_nonneg _ _) (pos x).le, (div_le_one (pos x)).2
      (by linarith [dst_nonneg R x])⟩, fun x => ?_, fun x => ?_⟩
  · rw [div_eq_zero_iff, or_iff_left (pos x).ne', zP]
  · rw [div_eq_one_iff_eq (pos x).ne', ← zR]
    constructor <;> intro h <;> linarith

/-- The largest coordinate. -/
theorem exists_coordinate (y : Fin (n + 1) → ℝ) : ∃ i, |y i| = ‖y‖ := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => |y i|
  exact ⟨i, le_antisymm (norm_le_pi_norm y i)
    ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => hi j)⟩

/-- Step 2: a function that is `1` on `A`, `-1` on `B` and `0` only on the wall. -/
theorem wall_function {A B V W : Set X} (hA : IsClosed A) (hB : IsClosed B) (hV : IsOpen V)
    (hW : IsOpen W) (hAV : A ⊆ V) (hBW : B ⊆ W) (hVW : V ∩ W = ∅) :
    ∃ g : X → ℝ, Continuous g ∧ (∀ x ∈ A, g x = 1) ∧ (∀ x ∈ B, g x = -1) ∧
      ∀ x, g x = 0 → x ∈ (V ∪ W)ᶜ := by
  have d : ∀ x ∈ V, x ∉ W := fun x h1 h2 =>
    (hVW ▸ (⟨h1, h2⟩ : x ∈ V ∩ W) : x ∈ (∅ : Set X))
  obtain ⟨u, uc, -, u0, u1⟩ := urysohn hV.isClosed_compl hA
    (disjoint_left.2 fun x h1 h2 => h1 (hAV h2))
  obtain ⟨v, vc, -, v0, v1⟩ := urysohn hW.isClosed_compl hB
    (disjoint_left.2 fun x h1 h2 => h1 (hBW h2))
  refine ⟨fun x => u x - v x, uc.sub vc, fun x hx => ?_, fun x hx => ?_, fun x hx h => ?_⟩
  · beta_reduce; rw [(u1 x).2 hx, (v0 x).2 (d x (hAV hx)), sub_zero]
  · beta_reduce; rw [(v1 x).2 hx, (u0 x).2 fun h => d x h (hBW hx), zero_sub]
  · have hx : u x = v x := sub_eq_zero.1 hx
    rcases h with h | h
    · exact (u0 x).1 (hx.trans ((v0 x).2 (d x h))) h
    · exact (v0 x).1 (hx.symm.trans ((u0 x).2 fun h' => d x h' h)) h

/-- Step 2. Glue an extension `F` of `f` to a map `g` without zeros. -/
theorem extends_of_covLE [TopologicalSpace.SeparableSpace X] (h : CovLE X (n + 1)) :
    Extends X (Q n) := by
  intro A hA f
  have fn : ∀ a, ‖(f a).1‖ = 1 := fun a => by simp
  have fc : ∀ i, Continuous fun a => (f a).1 i := fun i =>
    (continuous_apply i).comp (continuous_subtypeVal.comp f.continuous)
  have cl : ∀ i (c : ℝ), IsClosed (Subtype.val '' {a : A | (f a).1 i = c}) := fun i c =>
    hA.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_eq (fc i) continuous_const)
  obtain ⟨V, W, hV, hW, hAV, hBW, hVW, hL⟩ := ((Walls.walls n).1 X).1 h
    (fun i => Subtype.val '' {a : A | (f a).1 i = 1})
    (fun i => Subtype.val '' {a : A | (f a).1 i = -1}) (fun i => cl i _) (fun i => cl i _)
    fun i => eq_empty_of_forall_notMem fun x => by
      rintro ⟨⟨a, ha, rfl⟩, b, hb, hab⟩
      obtain rfl : b = a := Subtype.ext hab
      have h1 : (f b).1 i = 1 := ha
      have h2 : (f b).1 i = -1 := hb
      linarith
  choose g gc gA gB gL using fun i => wall_function (cl i 1) (cl i (-1)) (hV i) (hW i) (hAV i)
    (hBW i) (hVW i)
  have g0 : ∀ x, (fun i => g i x) ≠ 0 := fun x hx => by
    have : x ∈ ⋂ i, (V i ∪ W i)ᶜ := mem_iInter.2 fun i => gL i x (congrFun hx i)
    rw [hL] at this
    exact this
  -- the extension by Tietze's theorem
  choose F _ hF using fun i => (CompactSpaces.Tietze.extensions hA).1 ⟨_, fc i⟩ fun a => by
    rw [← fn a]; exact norm_le_pi_norm (f a).1 i
  have hF : ∀ i (a : A), F i a = (f a).1 i := fun i a => hF i a
  let K : X → ℝ → Fin (n + 1) → ℝ := fun x t i => (1 - t) * F i x + t * g i x
  have KA : ∀ a : A, ∀ t, K a t ≠ 0 := fun a t h0 => by
    obtain ⟨i, hi⟩ := exists_coordinate (f a).1
    rw [fn a] at hi
    have hK : (1 - t) * F i a + t * g i a = 0 := congrFun h0 i
    rw [hF i a] at hK
    rcases (abs_eq zero_le_one).1 hi with h1 | h1
    · rw [h1, gA i a ⟨a, h1, rfl⟩] at hK; linarith
    · rw [h1, gB i a ⟨a, h1, rfl⟩] at hK; linarith
  let P : Set X := {x | ∃ t : unitInterval, K x t = 0}
  have hP : IsClosed P := by
    have : P = Prod.fst '' {p : X × unitInterval | K p.1 p.2 = 0} := by
      ext x
      exact ⟨fun ⟨t, ht⟩ => ⟨(x, t), ht, rfl⟩, by rintro ⟨⟨_, t⟩, ht, rfl⟩; exact ⟨t, ht⟩⟩
    rw [this]
    refine isClosedMap_fst_of_compactSpace _ (isClosed_eq (continuous_pi fun i => ?_)
      continuous_const)
    have h1 := (F i).continuous
    have h2 := gc i
    fun_prop
  obtain ⟨u, uc, u01, u0, u1⟩ := urysohn hA hP (disjoint_left.2 fun x hx ⟨t, ht⟩ =>
    KA ⟨x, hx⟩ t ht)
  let k : X → Fin (n + 1) → ℝ := fun x => K x (u x)
  have kc : Continuous k := continuous_pi fun i => by
    have h1 := (F i).continuous
    have h2 := gc i
    change Continuous fun x => (1 - u x) * F i x + u x * g i x
    fun_prop
  have k0 : ∀ x, k x ≠ 0 := fun x hx => by
    by_cases hxP : x ∈ P
    · refine g0 x (funext fun i => ?_)
      have := congrFun hx i
      change (1 - u x) * F i x + u x * g i x = 0 at this
      rw [(u1 x).2 hxP] at this
      change g i x = 0
      linarith
    · exact hxP ⟨⟨u x, u01 x⟩, hx⟩
  have kA : ∀ a : A, k a = (f a).1 := fun a => funext fun i => by
    change (1 - u a) * F i a + u a * g i a = _
    rw [(u0 a).2 a.2, hF]; ring
  have kQ : ∀ x, ‖k x‖⁻¹ • k x ∈ sphere (0 : Fin (n + 1) → ℝ) 1 := fun x => by
    simpa using norm_smul_inv_norm (𝕜 := ℝ) (k0 x)
  refine ⟨⟨fun x => ⟨‖k x‖⁻¹ • k x, kQ x⟩,
    Continuous.subtype_mk ((kc.norm.inv₀ fun x => norm_ne_zero_iff.2 (k0 x)).smul kc) kQ⟩,
    fun a => Subtype.ext ?_⟩
  change ‖k a‖⁻¹ • k a = (f a).1
  rw [kA, fn, inv_one, one_smul]

/-- Step 3. The coordinates of an extension give walls without a common point. -/
theorem covLE_of_extends (h : Extends X (Q n)) : CovLE X (n + 1) := by
  refine Walls.covLE_of_walls fun A B hA hB hAB => ?_
  choose u uc u01 u0 u1 using fun i => urysohn (hA i) (hB i)
    (disjoint_iff_inter_eq_empty.2 (hAB i))
  let f : X → Fin (n + 1) → ℝ := fun x i => 1 - 2 * u i x
  have fc : Continuous f := continuous_pi fun i => by
    have := uc i
    change Continuous fun x => 1 - 2 * u i x
    fun_prop
  have fle : ∀ x, ‖f x‖ ≤ 1 := fun x => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    rw [Real.norm_eq_abs, abs_le]
    change -1 ≤ 1 - 2 * u i x ∧ 1 - 2 * u i x ≤ 1
    constructor <;> linarith [(u01 i x).1, (u01 i x).2]
  have fA : ∀ i, ∀ x ∈ A i, f x i = 1 := fun i x hx => by
    change 1 - 2 * u i x = 1
    rw [(u0 i x).2 hx]; ring
  have fB : ∀ i, ∀ x ∈ B i, f x i = -1 := fun i x hx => by
    change 1 - 2 * u i x = -1
    rw [(u1 i x).2 hx]; ring
  let C : Set X := {x | ‖f x‖ = 1}
  have memC : ∀ x i, |f x i| = 1 → x ∈ C := fun x i hi =>
    le_antisymm (fle x) (hi ▸ norm_le_pi_norm (f x) i)
  obtain ⟨H, hH⟩ := h C (isClosed_eq fc.norm continuous_const)
    ⟨fun x => ⟨f x, mem_sphere_zero_iff_norm.2 x.2⟩,
      Continuous.subtype_mk (fc.comp continuous_subtypeVal) _⟩
  have hH : ∀ x ∈ C, (H x).1 = f x := fun x hx => congrArg Subtype.val (hH ⟨x, hx⟩)
  have Hc : ∀ i, Continuous fun x => (H x).1 i := fun i =>
    (continuous_apply i).comp (continuous_subtypeVal.comp H.continuous)
  refine ⟨fun i => {x | 0 < (H x).1 i}, fun i => {x | (H x).1 i < 0},
    fun i => isOpen_lt continuous_const (Hc i), fun i => isOpen_lt (Hc i) continuous_const,
    fun i x hx => ?_, fun i x hx => ?_, fun i => ?_, ?_⟩
  · rw [mem_ofPred_eq, hH x (memC x i (by rw [fA i x hx, abs_one])), fA i x hx]
    exact one_pos
  · rw [mem_ofPred_eq, hH x (memC x i (by rw [fB i x hx, abs_neg, abs_one])), fB i x hx]
    norm_num
  · exact eq_empty_of_forall_notMem fun x hx => lt_asymm (show 0 < (H x).1 i from hx.1) hx.2
  · refine eq_empty_of_forall_notMem fun x hx => ne_zero_of_mem_unit_sphere (H x) ?_
    funext i
    have := mem_iInter.1 hx i
    exact le_antisymm (not_lt.1 fun h => this (Or.inl h)) (not_lt.1 fun h => this (Or.inr h))

/-! ### The example -/

/-- The ball in `ℝ^(n+1)` has the dimension `n + 1`: it is a closed subset, and it contains a
cube. -/
theorem ball_dimension (n : ℕ) :
    CovLE (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (n + 2) ∧
      ¬ CovLE (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (n + 1) := by
  refine ⟨Closed.closed_subset isClosed_closedBall (Sum.sum.{0}.2 (n + 1)).2.1, fun h => ?_⟩
  let L := EuclideanSpace.equiv (Fin (n + 1)) ℝ
  have h0 : L.symm ⁻¹' ball 0 1 ∈ nhds (0 : Fin (n + 1) → ℝ) :=
    L.symm.continuous.continuousAt.preimage_mem_nhds (by
      rw [map_zero]; exact ball_mem_nhds _ one_pos)
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.1 h0
  have hI : Icc (fun _ : Fin (n + 1) => -r) (fun _ => r) ⊆ closedBall 0 r := fun x hx => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr.le]
    exact fun i => abs_le.2 ⟨hx.1 i, hx.2 i⟩
  let I : Set (Fin (n + 1) → ℝ) := Icc (fun _ => -r) fun _ => r
  have hs : L.symm '' I ⊆ closedBall 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact ball_subset_closedBall (hb (hI hx))
  have h1 := Subspace.subset_of_subset hs h
  exact (Lebesgue.box fun _ => by linarith).2
    (h1.homeomorph (L.symm.toHomeomorph.isEmbedding.homeomorphImage I).symm)

/-- The identity of the sphere does not extend to the ball: `-h` would have no fixed point. -/
theorem no_retraction (n : ℕ) :
    ¬ ∃ h : C(closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, S n),
      ∀ x, ‖x.1‖ = 1 → (h x).1 = x.1 := by
  rintro ⟨h, hh⟩
  have hn : ∀ x, ‖(h x).1‖ = 1 := fun x => by simp
  have hb : ∀ x, -(h x).1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun x => by
    rw [mem_closedBall_zero_iff, norm_neg, hn]
  obtain ⟨x, hx⟩ := Simplicial.Brouwer.brouwer
    (C := closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ⟨0, by simp⟩
    (isCompact_closedBall _ _) (convex_closedBall _ _)
    (fun x => ⟨-(h x).1, hb x⟩)
    (Continuous.subtype_mk (continuous_subtypeVal.comp h.continuous).neg hb)
  have hx' : -(h x).1 = x.1 := congrArg Subtype.val hx
  have h1 : ‖x.1‖ = 1 := by rw [← hx', norm_neg, hn]
  rw [hh x h1] at hx'
  have h3 : (2 : ℝ) • x.1 = 0 := by
    rw [two_smul]; nth_rewrite 1 [← hx']; exact neg_add_cancel _
  have h2 : x.1 = 0 := (smul_eq_zero.1 h3).resolve_left two_ne_zero
  rw [h2, norm_zero] at h1
  exact zero_ne_one h1

/-- `top.dimension.maps.proof`. For a separable metric space `X` and `n ≥ 0`, `dim X ≤ n` (that
is `CovLE X (n + 1)`) if and only if every continuous map from a closed subset of `X` to `S^n`
extends to `X`. The example: the ball in `ℝ^(n+1)` has the dimension `n + 1`, that is
`dim ≤ n + 1` and not `dim ≤ n`, and the identity of `S^n` has no continuous extension from the
ball to `S^n`. -/
theorem maps (n : ℕ) :
    (∀ (X : Type*) [MetricSpace X] [TopologicalSpace.SeparableSpace X],
      CovLE X (n + 1) ↔ Extends X (S n)) ∧
    (CovLE (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (n + 2) ∧
      ¬ CovLE (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (n + 1)) ∧
    ¬ ∃ h : C(closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, S n),
      ∀ x, ‖x.1‖ = 1 → (h x).1 = x.1 :=
  ⟨fun X _ _ => ⟨fun h => (extends_iff X n).2 (extends_of_covLE h),
    fun h => covLE_of_extends ((extends_iff X n).1 h)⟩, ball_dimension n, no_retraction n⟩

end Arche.Lessons.CoveringDimension.Maps
