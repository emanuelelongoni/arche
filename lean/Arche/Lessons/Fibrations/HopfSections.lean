import Arche.Lessons.Fibrations.Shared
import Arche.Lessons.Quaternions.Hopf

/-! The Hopf map on the unit quaternions and its two sections over the sphere without a point:
Step 1 of top.fibrations.hopf.proof. -/

namespace Arche.Lessons.Fibrations.HopfSections
open Set Topology Shared Quaternion
open Arche.Lessons.Quaternions.Hopf
noncomputable section

/-- The quaternions of length one. -/
abbrev S3 := Metric.sphere (0 : ℍ) 1

/-- The pure quaternions of length one. -/
abbrev S2 := {x : ℍ // Axis x}

/-- The circle `{cos t + i sin t}`. -/
abbrev S1 := {z : ℍ // ∃ t, z = turn I t}

lemma norm_S3 (q : S3) : ‖(q : ℍ)‖ = 1 := mem_sphere_zero_iff_norm.1 q.2

lemma axisI : Axis I := ⟨rfl, by rw [unitSq, normSq_def']; norm_num [I]⟩

lemma act_continuous : Continuous fun z : ℍ × ℍ => act z.1 z.2 := by unfold act; fun_prop

/-- The Hopf map `h(q) = q i q̄`. -/
def hopf : C(S3, S2) where
  toFun q := ⟨act q I, mapsAxis (norm_S3 q) axisI⟩
  continuous_toFun := (act_continuous.comp
    (continuous_subtypeVal.prodMk continuous_const)).subtype_mk _

lemma hopf_val (q : S3) : (hopf q : ℍ) = act q I := rfl

/-- The product of a point of the sphere and a point of the circle. -/
def turned (q : S3) (z : S1) : S3 := ⟨q * z, by
  obtain ⟨t, ht⟩ := z.2
  rw [mem_sphere_zero_iff_norm, norm_mul, norm_S3, ht, turnUnit axisI, one_mul]⟩

lemma turned_continuous : Continuous fun y : S3 × S1 => turned y.1 y.2 :=
  Continuous.subtype_mk (by fun_prop) _

/-- Two points `q, q'` have the same image exactly if `q' = q z` with `z` in the circle. -/
lemma hopf_eq {q q' : S3} : hopf q' = hopf q ↔ ∃ z, q' = turned q z := by
  rw [Subtype.ext_iff, hopf_val, hopf_val, fiber (norm_S3 q') (norm_S3 q)]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨⟨_, t, rfl⟩, Subtype.ext ht⟩
  · rintro ⟨⟨z, t, rfl⟩, h⟩
    exact ⟨t, congrArg Subtype.val h⟩

/-- For `h(q) = h(a)` the quotient `a⁻¹ q` is in the circle. -/
def quot (a q : S3) (h : hopf q = hopf a) : S1 := ⟨star (a : ℍ) * q, by
  obtain ⟨t, ht⟩ := (fiber (norm_S3 q) (norm_S3 a)).1 (congrArg Subtype.val h)
  exact ⟨t, by rw [ht, ← mul_assoc, (sides (norm_S3 a)).1, one_mul]⟩⟩

lemma turned_quot (a q : S3) (h : hopf q = hopf a) : turned a (quot a q h) = q :=
  Subtype.ext (by
    change (a : ℍ) * (star (a : ℍ) * q) = q
    rw [← mul_assoc, (sides (norm_S3 a)).2, one_mul])

lemma quot_continuous {X : Type*} [TopologicalSpace X] {a : S3} {f : X → S3} (hf : Continuous f)
    (h : ∀ x, hopf (f x) = hopf a) : Continuous fun x => quot a (f x) (h x) :=
  Continuous.subtype_mk (continuous_const.mul (continuous_subtypeVal.comp hf)) _

/-- A section over a set `U` makes `h⁻¹(U)` a product, by `(x, z) ↦ s(x) z` with the inverse
`q ↦ (h(q), s(h(q))⁻¹ q)`. -/
def product (U : Set S2) (s : U → S3) (cs : Continuous s) (hs : ∀ x, hopf (s x) = x) :
    ↥(hopf ⁻¹' U) ≃ₜ ↥U × S1 where
  toFun q := (⟨hopf q, q.2⟩, quot (s ⟨hopf q, q.2⟩) q (hs ⟨hopf q, q.2⟩).symm)
  invFun y := ⟨turned (s y.1) y.2, by
    rw [mem_preimage, hopf_eq.2 ⟨y.2, rfl⟩, hs]
    exact y.1.2⟩
  left_inv q := Subtype.ext (turned_quot (s ⟨hopf q, q.2⟩) q (hs ⟨hopf q, q.2⟩).symm)
  right_inv y := by
    have e : hopf (turned (s y.1) y.2) = y.1 := (hopf_eq.2 ⟨y.2, rfl⟩).trans (hs _)
    refine Prod.ext (Subtype.ext e) (Subtype.ext ?_)
    change star (s ⟨hopf (turned (s y.1) y.2), _⟩ : ℍ) * ((s y.1 : ℍ) * y.2) = y.2
    rw [show (⟨hopf (turned (s y.1) y.2), _⟩ : U) = y.1 from Subtype.ext e, ← mul_assoc,
      (sides (norm_S3 _)).1, one_mul]
  continuous_toFun := by
    have c : Continuous fun q : ↥(hopf ⁻¹' U) => (⟨hopf q, q.2⟩ : U) :=
      (hopf.continuous.comp continuous_subtypeVal).subtype_mk _
    have cs' := continuous_subtypeVal.comp (cs.comp c)
    exact c.prodMk (Continuous.subtype_mk (cs'.star.mul
      (continuous_subtypeVal.comp continuous_subtypeVal)) _)
  continuous_invFun := Continuous.subtype_mk (turned_continuous.comp
    ((cs.comp continuous_fst).prodMk continuous_snd)) _

lemma product_fst (U : Set S2) (s : U → S3) (cs : Continuous s) (hs : ∀ x, hopf (s x) = x)
    (q : ↥(hopf ⁻¹' U)) : ((product U s cs hs q).1 : S2) = hopf q := rfl

lemma axis_sq {x : ℍ} (h : Axis x) : x * x = -1 := by
  have e := (sides h.2).2
  rw [star_eq_neg.mpr h.1, mul_neg] at e
  exact neg_eq_iff_eq_neg.mp e

/-- We have `x i = 1` only for `x = -i`. -/
lemma nonzero {x : ℍ} (hx : x ≠ -I) : 1 - x * I ≠ 0 := by
  intro h
  apply hx
  have e : x * I = 1 := (sub_eq_zero.1 h).symm
  have : x * I * I = I := by rw [e, one_mul]
  rw [mul_assoc, axis_sq axisI, mul_neg, mul_one] at this
  rw [← this, neg_neg]

/-- The formula `s(x) = (1 - x i) / |1 - x i|`. -/
def formula (x : ℍ) : ℍ := ‖1 - x * I‖⁻¹ • (1 - x * I)

lemma formula_norm {x : ℍ} (hx : x ≠ -I) : ‖formula x‖ = 1 := by
  rw [formula, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (nonzero hx))]

/-- As `x² = i² = -1`, we have `(1 - x i) i = i + x = x (1 - x i)`, so `h(s(x)) = x`. -/
lemma formula_section {x : ℍ} (h : Axis x) (hx : x ≠ -I) : act (formula x) I = x := by
  have e : (1 - x * I) * I = x * (1 - x * I) := by
    rw [sub_mul, mul_sub, mul_assoc, ← mul_assoc x x I, axis_sq h, axis_sq axisI]
    simp [add_comm]
  have e' : formula x * I = x * formula x := by
    rw [formula, smul_mul_assoc, e, mul_smul_comm]
  rw [act, e', mul_assoc, (sides (formula_norm hx)).2, mul_one]

lemma formula_continuous : ContinuousOn formula {x | x ≠ -I} := by
  have c : Continuous fun x : ℍ => 1 - x * I :=
    continuous_const.sub (continuous_id.mul continuous_const)
  have n : ∀ x ∈ {x : ℍ | x ≠ -I}, ‖1 - x * I‖ ≠ 0 :=
    fun x hx => norm_ne_zero_iff.2 (nonzero hx)
  have k : ContinuousOn (fun x : ℍ => ((‖1 - x * I‖⁻¹ : ℝ) : ℍ) * (1 - x * I)) {x | x ≠ -I} :=
    (continuous_coe.comp_continuousOn (c.norm.continuousOn.inv₀ n)).mul c.continuousOn
  exact k.congr fun x _ => (coe_mul_eq_smul _ _).symm

/-- The point `i` of the sphere. -/
def north : S2 := ⟨I, axisI⟩

/-- The point `-i` of the sphere. -/
def south : S2 := ⟨-I, by simp [I], by rw [norm_neg]; exact axisI.2⟩

/-- The section `s` over the sphere without the point `-i`. -/
def s (x : {x : S2 | x ≠ south}) : S3 :=
  ⟨formula x, mem_sphere_zero_iff_norm.2 (formula_norm fun h => x.2 (Subtype.ext h))⟩

lemma s_continuous : Continuous s := by
  have c : Continuous fun x : {x : S2 | x ≠ south} => ((x : S2) : ℍ) :=
    continuous_subtypeVal.comp continuous_subtypeVal
  have m (x : {x : S2 | x ≠ south}) : ((x : S2) : ℍ) ∈ {x : ℍ | x ≠ -I} :=
    fun h => x.2 (Subtype.ext h)
  exact (formula_continuous.comp_continuous c m).subtype_mk _

lemma s_section (x : {x : S2 | x ≠ south}) : hopf (s x) = x :=
  Subtype.ext (formula_section x.1.2 fun h => x.2 (Subtype.ext h))

lemma normJ : ‖J‖ = 1 := by rw [unitSq, normSq_def']; norm_num [J]

/-- `j̄ x j ≠ -i` for `x ≠ i`. -/
lemma turnJ {x : ℍ} (hx : x ≠ I) : act (star J) x ≠ -I := by
  intro h
  apply hx
  have := congrArg (act J) h
  rw [← compose, (sides normJ).2] at this
  have e : act J (-I) = I := by ext <;> norm_num [act, I, J]
  rw [e] at this
  simpa [act] using this

/-- The section `s'(x) = j s(j̄ x j)` over the sphere without the point `i`. -/
def s' (x : {x : S2 | x ≠ north}) : S3 :=
  ⟨J * formula (act (star J) x), mem_sphere_zero_iff_norm.2 (by
    rw [norm_mul, normJ, one_mul]
    exact formula_norm (turnJ fun h => x.2 (Subtype.ext h)))⟩

lemma s'_continuous : Continuous s' := by
  have v : Continuous fun x : {x : S2 | x ≠ north} => ((x : S2) : ℍ) :=
    continuous_subtypeVal.comp continuous_subtypeVal
  have c : Continuous fun x : {x : S2 | x ≠ north} => act (star J) x :=
    (continuous_const.mul v).mul continuous_const
  have m (x : {x : S2 | x ≠ north}) : act (star J) x ∈ {x : ℍ | x ≠ -I} := by
    have : act (star J) x ≠ -I := turnJ fun h => x.2 (Subtype.ext h)
    exact this
  exact (continuous_const.mul (formula_continuous.comp_continuous c m)).subtype_mk _

lemma s'_section (x : {x : S2 | x ≠ north}) : hopf (s' x) = x := by
  apply Subtype.ext
  change act (J * formula (act (star J) x)) I = x
  have n : ‖star J‖ = 1 := by rw [Quaternion.norm_star, normJ]
  rw [compose, formula_section (mapsAxis n x.1.2) (turnJ fun h => x.2 (Subtype.ext h)),
    ← compose, (sides normJ).2]
  simp [act]

lemma north_ne_south : north ≠ south := by
  intro h
  have := congrArg (fun x : S2 => (x : ℍ).imI) h
  norm_num [north, south, I] at this

/-- top.fibrations.hopf (a). The Hopf map is locally trivial with the circle as its fibre. -/
theorem locallyTrivial : LocallyTrivial S1 hopf where
  continuous := hopf.continuous
  chart b := by
    by_cases h : b = south
    · refine ⟨{x | x ≠ north}, isOpen_ne, ?_, product _ s' s'_continuous s'_section, product_fst _ _ _ _⟩
      rw [h]
      exact north_ne_south.symm
    · exact ⟨{x | x ≠ south}, isOpen_ne, h, product _ s s_continuous s_section,
        product_fst _ _ _ _⟩

/-- The circle in the quaternions is the unit circle of the complex numbers. -/
def circleHomeo : Circle ≃ₜ S1 where
  toFun z := ⟨(z : ℂ).re • (1 : ℍ) + (z : ℂ).im • I, by
    obtain ⟨t, a, b⟩ := circle (x := (z : ℂ).re) (y := (z : ℂ).im) (by
      have := Circle.normSq_coe z
      rw [Complex.normSq_apply] at this
      linarith)
    exact ⟨t, by rw [turn, a, b]⟩⟩
  invFun q := ⟨⟨(q : ℍ).re, (q : ℍ).imI⟩, by
    obtain ⟨t, h⟩ := q.2
    rw [h, Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      Complex.norm_def, Complex.normSq_apply]
    simp [turn, I, ← sq]⟩
  left_inv z := Circle.ext (by apply Complex.ext <;> simp [I])
  right_inv q := by
    obtain ⟨_, t, rfl⟩ := q
    refine Subtype.ext ?_
    ext <;> simp [turn, I]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have c : Continuous fun z : Circle => (z : ℂ) := continuous_subtypeVal
    exact ((Complex.continuous_re.comp c).smul continuous_const).add
      ((Complex.continuous_im.comp c).smul continuous_const)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_re.comp continuous_subtypeVal).prodMk
        (continuous_imI.comp continuous_subtypeVal))

end
end Arche.Lessons.Fibrations.HopfSections
