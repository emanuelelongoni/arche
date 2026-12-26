import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Opens

set_option autoImplicit false

namespace Arche.Developments.NearEachPoint.Claim5

open TopologicalSpace

/-!
Certificate for the claim `m5` of `dev.top.sheaves.sheaf.near-each-point`, stated in the pause
"Repair four rules" of the section "Repairing a rule".

Everything is proved for all open sets of the complex plane, so in particular for those that do not
contain `0`.
-/

/-- `f` has the property `P` near each point of `U`: each point has an open neighbourhood `V` in `U`
such that the restriction of `f` to `V` has `P`. -/
def Near {Y : Type*} (P : ∀ V : Opens ℂ, (V → Y) → Prop) (U : Opens ℂ) (f : U → Y) : Prop :=
  ∀ a ∈ U, ∃ (V : Opens ℂ) (_ : a ∈ V) (h : V ≤ U), P V fun x => f ⟨x.1, h x.2⟩

/-- `f = e^g` with a continuous `g`. -/
def IsExp (U : Opens ℂ) (f : U → ℂ) : Prop :=
  ∃ g : U → ℂ, Continuous g ∧ ∀ z, f z = Complex.exp (g z)

/-- `f` is bounded. -/
def IsBdd (U : Opens ℂ) (f : U → ℝ) : Prop := ∃ B, ∀ z, |f z| ≤ B

/-- `f` is constant: one number is its value at all points. -/
def IsConst (U : Opens ℂ) (f : U → ℝ) : Prop := ∃ c, ∀ z, f z = c

/-- An open subset of the space `U` as an open subset of the plane. -/
def push {U : Opens ℂ} (S : Set U) (hS : IsOpen S) : Opens ℂ :=
  ⟨Subtype.val '' S, U.2.isOpenMap_subtypeVal _ hS⟩

theorem push_le {U : Opens ℂ} (S : Set U) (hS : IsOpen S) : push S hS ≤ U := by
  rintro _ ⟨y, _, rfl⟩
  exact y.2

/-- To have `P` near each point, it is enough to find open sets in the space `U`. -/
theorem near_of {Y : Type*} {P : ∀ V : Opens ℂ, (V → Y) → Prop} {U : Opens ℂ} {f : U → Y}
    (h : ∀ a : U, ∃ (S : Set U) (hS : IsOpen S), a ∈ S ∧
      P (push S hS) fun x => f ⟨x.1, push_le S hS x.2⟩) : Near P U f := by
  intro a ha
  obtain ⟨S, hS, haS, hP⟩ := h ⟨a, ha⟩
  exact ⟨push S hS, ⟨⟨a, ha⟩, haS, rfl⟩, push_le S hS, hP⟩

/-- A continuous function without zeros has the form `e^g` near each point. -/
theorem near_exp {U : Opens ℂ} {f : U → ℂ} (hf : Continuous f) (h0 : ∀ z, f z ≠ 0) :
    Near IsExp U f := by
  refine near_of fun a => ⟨{x | f x / f a ∈ Complex.slitPlane},
    Complex.isOpen_slitPlane.preimage (hf.div_const _), ?_,
    fun z => Complex.log (f ⟨z.1, push_le _ _ z.2⟩ / f a) + Complex.log (f a), ?_, fun z => ?_⟩
  · change f a / f a ∈ Complex.slitPlane
    rw [div_self (h0 a)]
    exact Complex.one_mem_slitPlane
  · refine Continuous.add (Continuous.clog ?_ ?_) continuous_const
    · exact (hf.comp (continuous_subtypeVal.subtype_mk _)).div_const _
    · rintro ⟨_, y, hy, rfl⟩
      exact hy
  · rw [Complex.exp_add, Complex.exp_log (div_ne_zero (h0 _) (h0 a)), Complex.exp_log (h0 a),
      div_mul_cancel₀ _ (h0 a)]

/-- A continuous real function is bounded near each point. -/
theorem near_bdd {U : Opens ℂ} {f : U → ℝ} (hf : Continuous f) : Near IsBdd U f := by
  refine near_of fun a => ⟨{x | |f x| < |f a| + 1}, isOpen_lt hf.abs continuous_const,
    lt_add_one |f a|, |f a| + 1, ?_⟩
  rintro ⟨_, y, hy, rfl⟩
  exact le_of_lt hy

/-- Constant near each point means locally constant. -/
theorem near_const_iff (U : Opens ℂ) (f : U → ℝ) : Near IsConst U f ↔ IsLocallyConstant f := by
  constructor
  · intro h
    refine (IsLocallyConstant.iff_exists_open f).2 fun a => ?_
    obtain ⟨V, ha, hV, c, hc⟩ := h a.1 a.2
    exact ⟨Subtype.val ⁻¹' (V : Set ℂ), V.2.preimage continuous_subtypeVal, ha,
      fun x hx => (hc ⟨x.1, hx⟩).trans (hc ⟨a.1, ha⟩).symm⟩
  · intro h
    refine near_of fun a => ⟨{x | f x = f a}, h.isOpen_fiber (f a), rfl, f a, ?_⟩
    rintro ⟨_, y, hy, rfl⟩
    exact hy

/-- On two disjoint nonempty open sets there is a function that is constant near each point and has
two different values. -/
theorem exists_not_const (V W : Opens ℂ) (hd : Disjoint (V : Set ℂ) W) (hV : (V : Set ℂ).Nonempty)
    (hW : (W : Set ℂ).Nonempty) :
    ∃ f : ↥(V ⊔ W) → ℝ, Near IsConst (V ⊔ W) f ∧ ¬IsConst (V ⊔ W) f := by
  classical
  obtain ⟨v, hv⟩ := hV
  obtain ⟨w, hw⟩ := hW
  have h1 : ∀ x ∈ V, (if x ∈ V then (1 : ℝ) else 3) = 1 := fun x hx => ite_eq_left hx
  have h3 : ∀ x ∈ W, (if x ∈ V then (1 : ℝ) else 3) = 3 := fun x hx =>
    ite_eq_right fun hx' => Set.disjoint_left.1 hd hx' hx
  refine ⟨fun x => if x.1 ∈ V then 1 else 3, ?_, ?_⟩
  · rintro a (ha | ha)
    · exact ⟨V, ha, le_sup_left, 1, fun z => h1 z.1 z.2⟩
    · exact ⟨W, ha, le_sup_right, 3, fun z => h3 z.1 z.2⟩
  · rintro ⟨c, hc⟩
    have e1 := (h1 v hv).symm.trans (hc ⟨v, Or.inl hv⟩)
    have e3 := (h3 w hw).symm.trans (hc ⟨w, Or.inr hw⟩)
    linarith

/-- The claim `m5`. -/
theorem certificate :
    -- continuous and of the form `e^g` near each point: the continuous functions without zeros
    (∀ (U : Opens ℂ) (f : U → ℂ),
      (Continuous f ∧ Near IsExp U f) ↔ (Continuous f ∧ ∀ z, f z ≠ 0)) ∧
    -- continuous and bounded near each point: all continuous functions
    (∀ (U : Opens ℂ) (f : U → ℝ), (Continuous f ∧ Near IsBdd U f) ↔ Continuous f) ∧
    -- constant near each point: the locally constant functions
    (∀ (U : Opens ℂ) (f : U → ℝ), Near IsConst U f ↔ IsLocallyConstant f) ∧
    -- on two disjoint nonempty open sets one of them is not constant
    (∀ V W : Opens ℂ, Disjoint (V : Set ℂ) W → (V : Set ℂ).Nonempty → (W : Set ℂ).Nonempty →
      ∃ f : ↥(V ⊔ W) → ℝ, Near IsConst (V ⊔ W) f ∧ ¬IsConst (V ⊔ W) f) := by
  refine ⟨fun U f => ⟨fun ⟨hf, h⟩ => ⟨hf, fun z => ?_⟩, fun ⟨hf, h0⟩ => ⟨hf, near_exp hf h0⟩⟩,
    fun U f => ⟨And.left, fun hf => ⟨hf, near_bdd hf⟩⟩, near_const_iff, exists_not_const⟩
  obtain ⟨V, hz, hV, g, -, hg⟩ := h z.1 z.2
  have e : f z = Complex.exp (g ⟨z.1, hz⟩) := hg ⟨z.1, hz⟩
  rw [e]
  exact Complex.exp_ne_zero _

end Arche.Developments.NearEachPoint.Claim5
