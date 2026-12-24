import Arche.Lessons.Sheaves.Exponential
import Arche.Lessons.Sheaves.EgFunctions
import Arche.Lessons.Sheaves.Arcs

/-! # There is no logarithm on the punctured plane -/

open TopologicalSpace Topology Filter Set Complex
open scoped Real
noncomputable section
namespace Arche.Lessons.Sheaves.FalseSurjective
open Exponential

/-! ## The counterexample -/

/-- The claim: a morphism of sheaves that is surjective on all stalks is surjective on `X`. -/
def Claim : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (F G : Presheaf X), F.IsSheaf → G.IsSheaf → ∀ φ : Hom F G,
    (∀ x, Function.Surjective (φ.stalk x)) → Function.Surjective (φ.app ⊤)

/-- The witness: `f ↦ e ^ f` on the punctured plane, and the section `z`. -/
theorem witness : (holomorphic Plane).IsSheaf ∧ (holomorphicUnits Plane).IsSheaf ∧
    (∀ x, Function.Surjective ((expo Plane).stalk x)) ∧ ¬ ∃ f, (expo Plane).app ⊤ f = coordinate :=
  ⟨functions_isSheaf _, functions_isSheaf _, (exact Plane).surj, coordinate_not_exp⟩

lemma not_claim : ¬ Claim := fun h =>
  witness.2.2.2 (h _ _ _ witness.1 witness.2.1 _ witness.2.2.1 coordinate)

/-! ## What is true: the kernel decides -/

variable {X : Type} [TopologicalSpace X] {F G : Presheaf X}

/-- The kernel of a morphism. -/
def kernel (φ : Hom F G) : Presheaf X where
  sec U := (φ.app U).ker
  res h := AddMonoidHom.mk' (fun s => ⟨F.res h s.1, by
    rw [AddMonoidHom.mem_ker, φ.naturality, s.2, map_zero]⟩)
    fun s t => Subtype.ext (map_add (F.res h) s.1 t.1)
  res_self h s := Subtype.ext (F.res_self h s.1)
  res_res h k s := Subtype.ext (F.res_res h k s.1)

/-- The inclusion of the kernel. -/
def inclusion (φ : Hom F G) : Hom (kernel φ) F := ⟨fun _ => AddSubgroup.subtype _, fun _ _ => rfl⟩

lemma kernel_isSheaf (hF : F.IsSheaf) (hG : G.IsSheaf) (φ : Hom F G) : (kernel φ).IsSheaf := by
  intro ι W U hW hU s hs
  obtain ⟨t, ht, ut⟩ := hF ι W U hW hU (fun i => (s i).1) fun i j => congrArg Subtype.val (hs i j)
  refine ⟨⟨t, hG.ext hW hU fun i => ?_⟩, fun i => Subtype.ext (ht i), fun t' ht' =>
    Subtype.ext (ut _ fun i => congrArg Subtype.val (ht' i))⟩
  rw [← φ.naturality, ht, map_zero]
  exact (s i).2

lemma kernel_exact (φ : Hom F G) (surj : ∀ x, Function.Surjective (φ.stalk x)) :
    Exact.ShortExact (inclusion φ) φ where
  inj := Stalks.stalk_injective _ fun _ => Subtype.val_injective
  mid x g := by
    constructor
    · intro hg
      obtain ⟨U, hU, f, rfl⟩ := F.exists_germ g
      rw [φ.stalk_germ, G.germ_eq_zero_iff] at hg
      obtain ⟨W, hW, k, e⟩ := hg
      refine ⟨(kernel φ).germ hW ⟨F.res k f, by rw [AddMonoidHom.mem_ker, φ.naturality, e]⟩, ?_⟩
      exact ((inclusion φ).stalk_germ hW _).trans (F.germ_res k hW f)
    · rintro ⟨n, rfl⟩
      obtain ⟨U, hU, n, rfl⟩ := (kernel φ).exists_germ n
      rw [Hom.stalk_germ, Hom.stalk_germ]
      exact (congrArg _ n.2).trans (map_zero _)
  surj := surj

/-- If `Ȟ¹` of the kernel is `0` for a cover on whose sets there are solutions, there is a global
solution. The differences of the solutions are the cocycle. -/
lemma criterion (hF : F.IsSheaf) (hG : G.IsSheaf) (φ : Hom F G)
    (surj : ∀ x, Function.Surjective (φ.stalk x)) {m : ℕ} (U : Fin m → Opens X)
    (hU : ⨆ a, U a = ⊤) (h0 : ∀ c : H (kernel φ) U 1, c = 0) (h : G.sec ⊤)
    (hl : ∀ a, ∃ g, φ.app (U a) g = G.res le_top h) : ∃ t, φ.app ⊤ t = h := by
  choose g hg using hl
  have hK := kernel_isSheaf hF hG φ
  have e := kernel_exact φ surj
  obtain ⟨f, hf, -⟩ := Exact.exists_cocycle hK hF hG e hg
  exact (Exact.class_eq_zero_iff hK hF hG e hU hg hf).2 (h0 _)

/-! ## Three sectors around `0` -/

/-- The sector of all `z ≠ 0` whose angle with `w_j`, a third root of `1`, is less than
`arccos (2/5)`, about `66` degrees. -/
def sector (j : Fin 3) : Opens Plane :=
  ⟨{z | 2 / 5 * ‖(z : ℂ)‖ < Arcs.L j z}, isOpen_lt
    (continuous_const.mul continuous_subtypeVal.norm)
    ((Arcs.L_continuous j).comp continuous_subtypeVal)⟩

lemma mem_sector {j : Fin 3} {z : Plane} : z ∈ sector j ↔ 2 / 5 * ‖(z : ℂ)‖ < Arcs.L j z := Iff.rfl

/-- A sector belongs to an arc on the unit circle. -/
lemma sector_cover : ⨆ j, sector j = ⊤ := by
  refine top_le_iff.1 fun z _ => ?_
  have hz : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 z.2
  let c : Circle := ⟨(‖(z : ℂ)‖⁻¹ : ℝ) • (z : ℂ), mem_sphere_zero_iff_norm.2 <| by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz.ne']⟩
  obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (show c ∈ ⨆ j, Arcs.arc j from Arcs.arc_cover ▸ trivial)
  refine Opens.mem_iSup.2 ⟨j, ?_⟩
  have h : 2 / 5 < Arcs.L j ((‖(z : ℂ)‖⁻¹ : ℝ) • (z : ℂ)) := hj
  rwa [Arcs.L_smul, inv_mul_eq_div, lt_div_iff₀ hz] at h

lemma sector_triple {z : Plane} (h0 : z ∈ sector 0) (h1 : z ∈ sector 1) (h2 : z ∈ sector 2) :
    False := by
  rw [mem_sector] at h0 h1 h2
  have := Arcs.L_sum z
  linarith [norm_nonneg (z : ℂ)]

lemma sector_convex (j : Fin 3) : Convex ℝ {v : ℂ | 2 / 5 * ‖v‖ < Arcs.L j v} := by
  intro v hv w hw a b ha hb hab
  have h3 : ‖a • v + b • w‖ ≤ a * ‖v‖ + b * ‖w‖ := (norm_add_le _ _).trans (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  simp only [mem_ofPred_eq] at hv hw ⊢
  rw [Arcs.L_add, Arcs.L_smul, Arcs.L_smul]
  rcases ha.eq_or_lt with rfl | ha
  · have : b = 1 := by linarith
    subst this
    linarith
  · nlinarith [mul_lt_mul_of_pos_left hv ha, mul_le_mul_of_nonneg_left hw.le hb]

lemma L_zero (j) : Arcs.L j 0 = 0 := by simpa using Arcs.L_smul j 0 0

/-- The intersection of two sectors is connected if it is not empty. -/
lemma pair_connected {i j : Fin 3} {p : Plane} (hp : p ∈ sector i ⊓ sector j) :
    IsConnected ((sector i ⊓ sector j : Opens Plane) : Set Plane) := by
  refine ⟨⟨p, hp⟩, (IsInducing.isPreconnected_image (f := (Subtype.val : Plane → ℂ))
    .subtypeVal).1 ?_⟩
  convert ((sector_convex i).inter (sector_convex j)).isPreconnected using 1
  ext v
  constructor
  · rintro ⟨z, hz, rfl⟩; exact hz
  · intro hv
    refine ⟨⟨v, ?_⟩, hv, rfl⟩
    rintro rfl
    have := hv.1
    simp [L_zero] at this

/-- A point of the plane given by an angle. -/
def pt (t : ℝ) : Plane := ⟨exp (t * I), exp_ne_zero _⟩

lemma pt_re (t : ℝ) : (pt t : ℂ).re = Real.cos t := exp_ofReal_mul_I_re t
lemma pt_im (t : ℝ) : (pt t : ℂ).im = Real.sin t := exp_ofReal_mul_I_im t

lemma mem_pt {j : Fin 3} {t : ℝ} : pt t ∈ sector j ↔ 2 / 5 < Arcs.L j (pt t) := by
  rw [mem_sector, show ‖(pt t : ℂ)‖ = 1 from norm_exp_ofReal_mul_I t, mul_one]

lemma p01 : pt (π / 3) ∈ sector 0 ⊓ sector 1 := by
  have := Arcs.three
  constructor <;> refine mem_pt.2 ?_ <;>
    simp [Arcs.L, pt_re, pt_im, Real.cos_pi_div_three, Real.sin_pi_div_three] <;> nlinarith

lemma p12 : pt π ∈ sector 1 ⊓ sector 2 := by
  constructor <;> refine mem_pt.2 ?_ <;> simp [Arcs.L, pt_re, pt_im] <;> norm_num

lemma p20 : pt (-(π / 3)) ∈ sector 2 ⊓ sector 0 := by
  have := Arcs.three
  constructor <;> refine mem_pt.2 ?_ <;>
    simp [Arcs.L, pt_re, pt_im, Real.cos_pi_div_three, Real.sin_pi_div_three] <;> nlinarith

/-! ### `Ȟ¹` with integer coefficients -/

/-- The sheaf `ℤ_X` on the punctured plane. -/
abbrev Z : Presheaf Plane := constantSheaf Plane ℤ

/-- The sum of a cocycle around `0`. -/
def around : Z1 Z sector →+ ℤ := AddMonoidHom.mk'
  (fun f => (f.1 0 1).1 ⟨_, p01⟩ + (f.1 1 2).1 ⟨_, p12⟩ + (f.1 2 0).1 ⟨_, p20⟩) fun f g => by
    change ((f.1 0 1).1 _ + (g.1 0 1).1 _) + ((f.1 1 2).1 _ + (g.1 1 2).1 _) +
      ((f.1 2 0).1 _ + (g.1 2 0).1 _) = _
    ring

/-- The sections over a nonempty intersection are constant. -/
lemma constant {i j : Fin 3} (s : Z.sec (sector i ⊓ sector j)) (x y : (sector i ⊓ sector j : Opens _)) :
    s.1 x = s.1 y := by
  obtain ⟨a, rfl⟩ := (EgFunctions.const_bijective (A := ℤ) (pair_connected x.2)).2 s
  rfl

lemma anti (f : Z1 Z sector) (i j : Fin 3) (x : Plane) (hx : x ∈ sector i ⊓ sector j) :
    (f.1 j i).1 ⟨x, hx.2, hx.1⟩ = -(f.1 i j).1 ⟨x, hx⟩ :=
  congrFun (congrArg Subtype.val (Z1.symm f.2 (V := sector i ⊓ sector j) le_rfl
    (le_inf inf_le_right inf_le_left))) ⟨x, hx⟩

lemma diag (f : Z1 Z sector) (i : Fin 3) (x) : (f.1 i i).1 x = 0 :=
  congrFun (congrArg Subtype.val (Z1.self f.2 i)) x

/-- A cocycle is a coboundary iff its sum around `0` is `0`. -/
lemma around_zero (f : Z1 Z sector) : cls Z sector f = 0 ↔ around f = 0 := by
  rw [cls_eq_zero_iff]
  constructor
  · rintro ⟨g, hg⟩
    have cg (i : Fin 3) (x y : sector i) : (g i).1 x = (g i).1 y :=
      constant (i := i) (j := i) (Z.res inf_le_left (g i)) ⟨x, x.2, x.2⟩ ⟨y, y.2, y.2⟩
    have v (i j) (x) (hx : x ∈ sector i ⊓ sector j) :
        (f.1 i j).1 ⟨x, hx⟩ = (g j).1 ⟨x, hx.2⟩ - (g i).1 ⟨x, hx.1⟩ :=
      congrFun (congrArg Subtype.val (hg i j)) ⟨x, hx⟩
    change (f.1 0 1).1 ⟨_, p01⟩ + (f.1 1 2).1 ⟨_, p12⟩ + (f.1 2 0).1 ⟨_, p20⟩ = 0
    rw [v, v, v, cg 1 ⟨_, p01.2⟩ ⟨_, p12.1⟩, cg 2 ⟨_, p12.2⟩ ⟨_, p20.1⟩,
      cg 0 ⟨_, p20.2⟩ ⟨_, p01.1⟩]
    ring
  · intro h
    change (f.1 0 1).1 ⟨_, p01⟩ + (f.1 1 2).1 ⟨_, p12⟩ + (f.1 2 0).1 ⟨_, p20⟩ = 0 at h
    let a : Fin 3 → ℤ := ![0, (f.1 0 1).1 ⟨_, p01⟩, (f.1 0 1).1 ⟨_, p01⟩ + (f.1 1 2).1 ⟨_, p12⟩]
    refine ⟨fun i => EgFunctions.const _ (a i), fun i j => Subtype.ext (funext fun x => ?_)⟩
    change (f.1 i j).1 x = a j - a i
    have h01 (x) : (f.1 0 1).1 x = a 1 - a 0 := (constant _ _ ⟨_, p01⟩).trans (by simp [a])
    have h12 (x) : (f.1 1 2).1 x = a 2 - a 1 := (constant _ _ ⟨_, p12⟩).trans (by simp [a])
    have h20 (x) : (f.1 2 0).1 x = a 0 - a 2 := (constant _ _ ⟨_, p20⟩).trans (by
      simp only [a, Matrix.cons_val_zero, Matrix.cons_val]; linear_combination h)
    obtain ⟨x, hx⟩ := x
    fin_cases i <;> fin_cases j
    · simpa using diag f 0 ⟨x, hx⟩
    · exact h01 _
    · exact (anti f 2 0 x ⟨hx.2, hx.1⟩).trans (by rw [h20]; exact neg_sub _ _)
    · exact (anti f 0 1 x ⟨hx.2, hx.1⟩).trans (by rw [h01]; exact neg_sub _ _)
    · simpa using diag f 1 ⟨x, hx⟩
    · exact h12 _
    · exact h20 _
    · exact (anti f 1 2 x ⟨hx.2, hx.1⟩).trans (by rw [h12]; exact neg_sub _ _)
    · simpa using diag f 2 ⟨x, hx⟩

/-- Every integer is the sum around `0` of a cocycle, as the three sectors have no common point. -/
lemma around_surjective : Function.Surjective around := by
  intro n
  let a : Fin 3 → Fin 3 → ℤ := ![![0, n, 0], ![-n, 0, 0], ![0, 0, 0]]
  refine ⟨⟨fun i j => EgFunctions.const _ (a i j), fun i j k => Subtype.ext (funext fun x => ?_)⟩, ?_⟩
  · change a i j + a j k = a i k
    obtain ⟨x, ⟨hi, hj⟩, hk⟩ := x
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
      | (simp [a]; done)
      | exact (sector_triple (z := x) (by assumption) (by assumption) (by assumption)).elim
  · change a 0 1 + a 1 2 + a 2 0 = n
    simp [a]

/-- `Ȟ¹(U, ℤ_X) ≅ ℤ` by the sum around `0`. -/
def equiv : H Z sector 1 ≃+ ℤ :=
  (QuotientAddGroup.quotientKerEquivOfSurjective _ (cls_surjective Z sector)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (AddSubgroup.ext fun f => around_zero f)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ around_surjective))

lemma equiv_cls (f : Z1 Z sector) : equiv (cls Z sector f) = around f := by
  have : (QuotientAddGroup.quotientKerEquivOfSurjective _ (cls_surjective Z sector)).symm
      (cls Z sector f) = QuotientAddGroup.mk f := (AddEquiv.symm_apply_eq _).2 rfl
  simp only [equiv, AddEquiv.trans_apply, this]
  rfl

/-! ### The logarithms on the sectors -/

/-- The angle of `w_j`. -/
def angle : Fin 3 → ℝ := ![0, 2 * π / 3, -(2 * π / 3)]

lemma cos_third : Real.cos (2 * π / 3) = -(1 / 2) := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

lemma sin_third : Real.sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

/-- `L_j(z)` is the real part of `z / w_j`. -/
lemma L_eq (j : Fin 3) (z : ℂ) : (z * exp ((-angle j : ℝ) * I)).re = Arcs.L j z := by
  rw [mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  fin_cases j
  · simp [angle, Arcs.L]
  · simp [angle, Arcs.L, cos_third, sin_third, neg_div]; ring
  · simp [angle, Arcs.L, cos_third, sin_third, neg_div]; ring

/-- The logarithm on the sector `j` with the imaginary part near the angle of `w_j`. -/
def branch (j : Fin 3) (z : ℂ) : ℂ := log (z * exp ((-angle j : ℝ) * I)) + angle j * I

lemma branch_slit {j : Fin 3} {z : Plane} (hz : z ∈ sector j) :
    (z : ℂ) * exp ((-angle j : ℝ) * I) ∈ slitPlane := by
  refine Or.inl ?_
  rw [L_eq]
  exact lt_of_le_of_lt (by positivity) (mem_sector.1 hz)

/-- The logarithms as sections of `𝒪`. -/
def logs (j : Fin 3) : (holomorphic Plane).sec (sector j) :=
  ⟨fun z => branch j z.1, good_of (emb Plane) (g := branch j) (fun _ => rfl) fun z =>
    (((differentiableAt_id (x := (z.1.1 : ℂ))).mul_const _).clog (branch_slit z.2)).add_const _⟩

lemma exp_logs : Exact.Lifts (expo Plane) sector coordinate logs := by
  intro j
  refine Subtype.ext (funext fun z => congrArg Additive.ofMul (Units.ext ?_))
  change exp (branch j z.1) = (z.1 : ℂ)
  rw [branch, exp_add, exp_log (slitPlane_ne_zero (branch_slit z.2)), mul_assoc, ← exp_add]
  simp

/-- The value of the logarithm on the sector `j` at `e ^ {it}`. -/
lemma branch_pt (j : Fin 3) (t : ℝ) (h₁ : -π < t - angle j) (h₂ : t - angle j ≤ π) :
    branch j (pt t) = t * I := by
  have : (pt t : ℂ) * exp ((-angle j : ℝ) * I) = exp ((t - angle j : ℝ) * I) := by
    change exp _ * exp _ = _
    rw [← exp_add]; congr 1; push_cast; ring
  rw [branch, this, log_exp (by simpa using h₁) (by simpa using h₂)]
  push_cast; ring

/-- The differences of the logarithms have the sum `-1` around `0`. -/
lemma around_logs (f : Z1 Z sector) (hf : Exact.Compares (period Plane) logs f) :
    around f = -1 := by
  have pi := Real.pi_pos
  have v (i j) (x) (hx : x ∈ sector i ⊓ sector j) :
      2 * π * I * ((f.1 i j).1 ⟨x, hx⟩ : ℂ) = branch j x - branch i x :=
    congrFun (congrArg Subtype.val (hf i j)) ⟨x, hx⟩
  have h1 := v 0 1 _ p01
  have h2 := v 1 2 _ p12
  have h3 := v 2 0 _ p20
  have a0 : angle 0 = 0 := rfl
  have a1 : angle 1 = 2 * π / 3 := rfl
  have a2 : angle 2 = -(2 * π / 3) := rfl
  -- the point `-1` has the angle `π` for the sector `1` and `-π` for the sector `2`
  have neg : pt π = pt (-π) := Subtype.ext (by
    change exp _ = exp _
    rw [exp_pi_mul_I]; push_cast; rw [neg_mul, exp_neg, exp_pi_mul_I]; norm_num)
  rw [branch_pt 1 _ (by rw [a1]; linarith) (by rw [a1]; linarith),
    branch_pt 0 _ (by rw [a0]; linarith) (by rw [a0]; linarith)] at h1
  have b2 : branch 2 (pt π) = (-π : ℝ) * I := (congrArg (fun z : Plane => branch 2 z) neg).trans
    (branch_pt 2 (-π) (by rw [a2]; linarith) (by rw [a2]; linarith))
  rw [branch_pt 1 _ (by rw [a1]; linarith) (by rw [a1]; linarith), b2] at h2
  rw [branch_pt 2 _ (by rw [a2]; linarith) (by rw [a2]; linarith),
    branch_pt 0 _ (by rw [a0]; linarith) (by rw [a0]; linarith)] at h3
  have : 2 * π * I * ((around f : ℤ) : ℂ) = 2 * π * I * ((-1 : ℤ) : ℂ) := by
    change 2 * π * I * (((f.1 0 1).1 _ + (f.1 1 2).1 _ + (f.1 2 0).1 _ : ℤ) : ℂ) = _
    push_cast at h1 h2 h3 ⊢
    linear_combination h1 + h2 + h3
  exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero this

/-- top.sheaves.false-surjective.witness. -/
theorem false_surjective :
    -- the claim is false for `𝒪 → 𝒪*` on `ℂ ∖ 0`
    ¬ Claim ∧
    ((holomorphic Plane).IsSheaf ∧ (holomorphicUnits Plane).IsSheaf ∧
      (∀ x, Function.Surjective ((expo Plane).stalk x)) ∧
      ¬ ∃ f, (expo Plane).app ⊤ f = coordinate) ∧
    -- the criterion with the kernel
    (∀ (X : Type) [TopologicalSpace X] (F G : Presheaf X), F.IsSheaf → G.IsSheaf →
      ∀ φ : Hom F G, (∀ x, Function.Surjective (φ.stalk x)) →
      ∀ (m : ℕ) (U : Fin m → Opens X), ⨆ a, U a = ⊤ → (∀ c : H (kernel φ) U 1, c = 0) →
      ∀ h : G.sec ⊤, (∀ a, ∃ g, φ.app (U a) g = G.res le_top h) → ∃ t, φ.app ⊤ t = h) ∧
    -- here the kernel is `ℤ_X`, and `Ȟ¹ ≅ ℤ` for three sectors, by the sum around `0`
    Exact.ShortExact (period Plane) (expo Plane) ∧ ⨆ j, sector j = ⊤ ∧
    ∃ e : H Z sector 1 ≃+ ℤ,
      (∀ (f : Z1 Z sector) (x) (hx : x ∈ sector 0 ⊓ sector 1) (y) (hy : y ∈ sector 1 ⊓ sector 2)
        (z) (hz : z ∈ sector 2 ⊓ sector 0), e (cls Z sector f) =
          (f.1 0 1).1 ⟨x, hx⟩ + (f.1 1 2).1 ⟨y, hy⟩ + (f.1 2 0).1 ⟨z, hz⟩) ∧
      -- the differences of any logarithms on the sectors generate the group
      (∃ g, Exact.Lifts (expo Plane) sector coordinate g) ∧
      ∀ g, Exact.Lifts (expo Plane) sector coordinate g →
        ∃! f : Z1 Z sector, Exact.Compares (period Plane) g f ∧
          (e (cls Z sector f) = 1 ∨ e (cls Z sector f) = -1) ∧
          ∀ c, ∃ n : ℤ, c = n • cls Z sector f := by
  refine ⟨not_claim, witness, fun _ _ _ _ hF hG φ surj _ U hU h0 h hl =>
    criterion hF hG φ surj U hU h0 h hl, exact _, sector_cover, equiv,
    fun f x hx y hy z hz => ?_, ⟨logs, exp_logs⟩, fun g hg => ?_⟩
  · rw [equiv_cls, constant _ ⟨x, hx⟩ ⟨_, p01⟩, constant _ ⟨y, hy⟩ ⟨_, p12⟩,
      constant _ ⟨z, hz⟩ ⟨_, p20⟩]
    rfl
  · have s1 : Z.IsSheaf := functions_isSheaf _
    have s2 : (holomorphic Plane).IsSheaf := functions_isSheaf _
    have s3 : (holomorphicUnits Plane).IsSheaf := functions_isSheaf _
    obtain ⟨f₀, hf₀, -⟩ := Exact.exists_cocycle s1 s2 s3 (exact _) exp_logs
    obtain ⟨f, hf, uf⟩ := Exact.exists_cocycle s1 s2 s3 (exact _) hg
    have e1 : equiv (cls Z sector f) = -1 := by
      rw [Exact.class_eq s1 s2 s3 (exact _) exp_logs hg hf₀ hf, equiv_cls, around_logs f₀ hf₀]
    refine ⟨f, ⟨hf, Or.inr e1, fun c => ⟨-equiv c, equiv.injective ?_⟩⟩, fun f' h => uf f' h.1⟩
    rw [map_zsmul, e1, smul_eq_mul]; ring

end Arche.Lessons.Sheaves.FalseSurjective
