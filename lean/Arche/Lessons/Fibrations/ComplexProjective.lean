import Arche.Lessons.Fibrations.PiN
import Arche.Lessons.Fibrations.UnitaryGroups

/-! x.top.fibrations.complex.solution: the projection of the sphere to the complex projective space,
and the homotopy groups of this space up to dimension `2n + 1`. -/

namespace Arche.Lessons.Fibrations.ComplexProjective
open Set Topology Shared Boundary Sequence Consequences Frames UnitaryGroups Normalise PiN
open scoped unitInterval Topology.Homotopy
noncomputable section

variable {n : ℕ}

/-- The sphere of the vectors of length one in `ℂ^(n+1)`. -/
abbrev Sp (n : ℕ) := Sph ℂ (n + 1)

/-- The product `λ z` with a number of the circle. -/
def times (l : Circle) (z : Sp n) : Sp n := ⟨(l : ℂ) • (z : E ℂ (n + 1)), by
  rw [mem_sphere_zero_iff_norm, norm_smul, Circle.norm_coe, one_mul]
  exact mem_sphere_zero_iff_norm.1 z.2⟩

lemma times_continuous : Continuous fun y : Circle × Sp n => times y.1 y.2 :=
  Continuous.subtype_mk (by fun_prop) _

lemma times_times (l m : Circle) (z : Sp n) : times l (times m z) = times (l * m) z :=
  Subtype.ext (smul_smul _ _ _)

lemma times_one (z : Sp n) : times 1 z = z := Subtype.ext (one_smul _ _)

/-- The relation `z ∼ λ z` with `|λ| = 1`. -/
instance rel (n : ℕ) : Setoid (Sp n) where
  r z w := ∃ l : Circle, w = times l z
  iseqv := ⟨fun z => ⟨1, (times_one z).symm⟩, fun {z w} ⟨l, h⟩ => ⟨l⁻¹, by
    rw [h, times_times, inv_mul_cancel, times_one]⟩, fun {_ _ _} ⟨l, h⟩ ⟨m, h'⟩ => ⟨m * l, by
    rw [h', h, times_times]⟩⟩

/-- The space `P^n(ℂ)` with the quotient topology. -/
abbrev P (n : ℕ) := Quotient (rel n)

/-- The projection. -/
def pr (z : Sp n) : P n := Quotient.mk _ z

lemma pr_quotient : IsQuotientMap (pr : Sp n → P n) := isQuotientMap_quotient_mk'

lemma pr_eq {z w : Sp n} : pr z = pr w ↔ ∃ l : Circle, w = times l z := Quotient.eq

/-- The number `w / |w|`. -/
def phase (w : ℂ) (h : w ≠ 0) : Circle := ⟨w / ‖w‖, by
  rw [Submonoid.unitSphere]
  exact mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)])⟩

lemma phase_mul (l : Circle) {w : ℂ} (h : w ≠ 0) :
    phase (l * w) (mul_ne_zero l.coe_ne_zero h) = l * phase w h := by
  refine Subtype.ext ?_
  change (l * w : ℂ) / (‖(l * w : ℂ)‖ : ℂ) = l * (w / ‖w‖)
  rw [norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]

lemma phase_congr {w w' : ℂ} (h : w ≠ 0) (h' : w' ≠ 0) (e : w = w') : phase w h = phase w' h' := by
  subst e
  rfl

lemma phase_continuous {Y : Type*} [TopologicalSpace Y] {f : Y → ℂ} (cf : Continuous f)
    (h : ∀ y, f y ≠ 0) : Continuous fun y => phase (f y) (h y) :=
  Continuous.subtype_mk (cf.div (by fun_prop) fun y =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h y))) _

/-- The set `U_i` of the classes with `z_i ≠ 0`. -/
def chartSet (i : Fin (n + 1)) : Set (P n) :=
  {x | Quotient.liftOn x (fun z : Sp n => (z : E ℂ (n + 1)) i ≠ 0) fun z w ⟨l, h⟩ => by
    rw [h]
    exact propext (mul_ne_zero_iff_left l.coe_ne_zero).symm}

lemma mem_chart {i : Fin (n + 1)} {z : Sp n} :
    pr z ∈ chartSet i ↔ (z : E ℂ (n + 1)) i ≠ 0 := Iff.rfl

lemma entry_continuous (i : Fin (n + 1)) : Continuous fun z : Sp n => (z : E ℂ (n + 1)) i :=
  (PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal

lemma chart_open (i : Fin (n + 1)) : IsOpen (chartSet (n := n) i) :=
  pr_quotient.isOpen_preimage.1 (isOpen_ne_fun (entry_continuous i) continuous_const)

lemma chart_ne {i : Fin (n + 1)} (z : pr ⁻¹' chartSet (n := n) i) : (z.1 : E ℂ (n + 1)) i ≠ 0 := z.2

/-- The representative with `z_i > 0`, for a point of the sphere. -/
def normal (i : Fin (n + 1)) (z : pr ⁻¹' chartSet (n := n) i) : Sp n :=
  times (phase _ (chart_ne z))⁻¹ z.1

lemma normal_continuous (i : Fin (n + 1)) : Continuous (normal (n := n) i) :=
  times_continuous.comp ((phase_continuous ((entry_continuous i).comp continuous_subtypeVal)
    chart_ne).inv.prodMk continuous_subtypeVal)

lemma normal_eq (i : Fin (n + 1)) (z w : pr ⁻¹' chartSet (n := n) i) (h : pr z.1 = pr w.1) :
    normal i z = normal i w := by
  obtain ⟨l, h⟩ := pr_eq.1 h
  have e : phase _ (chart_ne w) = l * phase _ (chart_ne z) := by
    rw [← phase_mul]
    exact phase_congr _ _ (by rw [h]; rfl)
  rw [normal, normal, e, h, times_times, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

/-- The projection over `U_i`. -/
def prOn (i : Fin (n + 1)) (z : pr ⁻¹' chartSet (n := n) i) : chartSet (n := n) i := ⟨pr z.1, z.2⟩

lemma prOn_quotient (i : Fin (n + 1)) : IsQuotientMap (prOn (n := n) i) :=
  pr_quotient.restrictPreimage_isOpen (chart_open i)

/-- The section `s` on `U_i`. It is continuous, since `U_i` has the quotient topology. -/
def section' (i : Fin (n + 1)) : C(chartSet (n := n) i, Sp n) where
  toFun x := normal i ((prOn_quotient i).surjective x).choose
  continuous_toFun := (prOn_quotient i).continuous_iff.2 ((normal_continuous i).congr fun z =>
    normal_eq i _ _ (congrArg Subtype.val
      ((prOn_quotient i).surjective (prOn i z)).choose_spec.symm))

lemma section_apply (i : Fin (n + 1)) (z : pr ⁻¹' chartSet (n := n) i) :
    section' i ⟨pr z.1, z.2⟩ = normal i z :=
  normal_eq i _ _ (congrArg Subtype.val ((prOn_quotient i).surjective (prOn i z)).choose_spec)

lemma times_section (i : Fin (n + 1)) (z : pr ⁻¹' chartSet (n := n) i) :
    times (phase _ (chart_ne z)) (section' i ⟨pr z.1, z.2⟩) = z.1 := by
  rw [section_apply, normal, times_times, mul_inv_cancel, times_one]

lemma pr_times (l : Circle) (z : Sp n) : pr (times l z) = pr z := (pr_eq.2 ⟨l, rfl⟩).symm

lemma pr_section (i : Fin (n + 1)) (x : chartSet (n := n) i) : pr (section' i x) = x := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨z, rfl⟩ := pr_quotient.surjective x
  rw [section_apply i ⟨z, hx⟩, normal, pr_times]

/-- For the section the coordinate with the number `i` is positive. -/
lemma phase_section (i : Fin (n + 1)) (x : chartSet (n := n) i) (h) :
    phase ((section' i x : E ℂ (n + 1)) i) h = 1 := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨z, rfl⟩ := pr_quotient.surjective x
  have h1 := chart_ne (n := n) (i := i) ⟨z, hx⟩
  have e : phase ((section' i ⟨pr z, hx⟩ : E ℂ (n + 1)) i) h = (phase _ h1)⁻¹ * phase _ h1 := by
    rw [← phase_mul]
    exact phase_congr _ _ (by rw [section_apply i ⟨z, hx⟩]; rfl)
  rw [e, inv_mul_cancel]

/-- Step 1. The projection is locally trivial with the circle as its fibre. -/
theorem locallyTrivial (n : ℕ) : LocallyTrivial Circle (pr : Sp n → P n) where
  continuous := pr_quotient.continuous
  chart x := by
    obtain ⟨z, rfl⟩ := pr_quotient.surjective x
    obtain ⟨i, hi⟩ : ∃ i, (z : E ℂ (n + 1)) i ≠ 0 := by
      by_contra! h
      exact ne_zero_of_mem_unit_sphere z (PiLp.ext h)
    have mem (y : chartSet (n := n) i × Circle) : pr (times y.2 (section' i y.1)) ∈ chartSet i := by
      rw [pr_times, pr_section]
      exact y.1.2
    refine ⟨chartSet i, chart_open i, hi, {
      toFun := fun z => (⟨pr z.1, z.2⟩, phase _ (chart_ne z))
      invFun := fun y => ⟨times y.2 (section' i y.1), mem y⟩
      left_inv := fun z => Subtype.ext (times_section i z)
      right_inv := fun y => ?_
      continuous_toFun := ((pr_quotient.continuous.comp continuous_subtypeVal).subtype_mk _).prodMk
        (phase_continuous ((entry_continuous i).comp continuous_subtypeVal) chart_ne)
      continuous_invFun := (times_continuous.comp (continuous_snd.prodMk
        ((section' i).continuous.comp continuous_fst))).subtype_mk _ }, fun z => rfl⟩
    refine Prod.ext (Subtype.ext ((pr_times _ _).trans (pr_section i y.1))) ?_
    have h1 : (section' i y.1 : E ℂ (n + 1)) i ≠ 0 := by
      have := y.1.2
      rwa [← pr_section i y.1, mem_chart] at this
    refine (phase_mul y.2 h1).trans ?_
    rw [phase_section, mul_one]

/-- The fibre of a locally trivial map. -/
theorem fibreHomeo {X B F : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
    {p : X → B} (hp : LocallyTrivial F p) (e : X) : Nonempty (Fibre p e ≃ₜ F) := by
  obtain ⟨U, -, hU, h, hh⟩ := hp.chart (p e)
  have mem (x : Fibre p e) : x.1 ∈ p ⁻¹' U := by
    have : p x.1 = p e := x.2
    rwa [mem_preimage, this]
  have back (f : F) : p (h.symm (⟨p e, hU⟩, f)).1 = p e := by rw [← hh, h.apply_symm_apply]
  exact ⟨{
    toFun := fun x => (h ⟨x.1, mem x⟩).2
    invFun := fun f => ⟨(h.symm (⟨p e, hU⟩, f)).1, back f⟩
    left_inv := fun x => Subtype.ext (by
      have : (⟨p e, hU⟩, (h ⟨x.1, mem x⟩).2) = h ⟨x.1, mem x⟩ :=
        Prod.ext (Subtype.ext ((hh ⟨x.1, mem x⟩).trans (show p x.1 = p e from x.2)).symm) rfl
      dsimp only
      rw [this, h.symm_apply_apply])
    right_inv := fun f => by
      change (h (h.symm (⟨p e, hU⟩, f))).2 = f
      rw [h.apply_symm_apply]
    continuous_toFun := continuous_snd.comp (h.continuous.comp (continuous_subtypeVal.subtype_mk _))
    continuous_invFun := Continuous.subtype_mk (continuous_subtypeVal.comp
      (h.symm.continuous.comp (continuous_const.prodMk continuous_id))) back }⟩

/-- x.top.fibrations.complex.solution. For `n ≥ 1` the projection from the sphere in `ℂ^(n+1)` to
`P^n(ℂ)`, with the quotient topology, is locally trivial with the circle as its fibre. For each
base point the groups `π₂` and `π_{2n+1}` of `P^n(ℂ)` are infinite cyclic, and the other groups
`π_k` with `1 ≤ k ≤ 2n` are trivial. -/
theorem complexProjective (n : ℕ) (hn : 1 ≤ n) : LocallyTrivial Circle (pr : Sp n → P n) ∧
    ∀ x : P n, Nonempty (π_ 2 (P n) x ≃* Multiplicative ℤ) ∧
      Nonempty (π_ (2 * n + 1) (P n) x ≃* Multiplicative ℤ) ∧
      ∀ k, 1 ≤ k → k ≤ 2 * n → k ≠ 2 → Subsingleton (π_ k (P n) x) := by
  refine ⟨locallyTrivial n, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := pr_quotient.surjective x
  have hp : LiftsCubes (pr : Sp n → P n) := LiftsCubes.of (locallyTrivial n)
  obtain ⟨φ⟩ := fibreHomeo (locallyTrivial n) z
  have low (k) (h1 : 1 ≤ k) (h2 : k < 2 * n + 1) : Subsingleton (π_ k (Sp n) z) :=
    complexSphere_trivial h1 h2 z
  have high (k) : Subsingleton (π_ (k + 2) (Fibre pr z) (pt pr z)) :=
    have := circleHigher (φ (pt pr z)) k
    homeo_subsingleton φ (k + 2) _
  refine ⟨?_, ?_, fun k h1 h2 h3 => ?_⟩
  · have := low 1 le_rfl (by omega)
    have := low 2 (by omega) (by omega)
    exact ⟨((MulEquiv.ofBijective (boundaryHom hp z 0)
      ⟨boundary_injective hp 0, boundary_surjective hp 1⟩).trans (homeo φ 0 rfl)).trans
        (circleOne _)⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := high (2 * m)
    have := high (2 * m + 1)
    obtain ⟨⟨f, hf⟩, all⟩ := piN (2 * (m + 1)) (complexSphere (m + 1) z)
    obtain ⟨-, ψ, -⟩ := all f hf
    exact ⟨((MulEquiv.ofBijective (projHom hp.continuous z (2 * (m + 1)))
      ⟨proj_injective hp (2 * m + 2), proj_surjective hp (2 * m + 2)⟩).symm.trans
        (homeo (complexSphere (m + 1)) (2 * (m + 1)) rfl)).trans ψ⟩
  · have := low k h1 (by omega)
    obtain rfl | h4 : k = 1 ∨ 3 ≤ k := by omega
    · have : PathConnectedSpace (Fibre pr z) := φ.symm.surjective.pathConnectedSpace φ.symm.continuous
      have := zero_subsingleton (pt pr z)
      exact (proj_surjective hp 0).subsingleton
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h4
      have := high m
      exact (proj_surjective hp (m + 2)).subsingleton

end
end Arche.Lessons.Fibrations.ComplexProjective
