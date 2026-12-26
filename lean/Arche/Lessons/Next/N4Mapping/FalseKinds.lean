import Arche.Lessons.Next.N4Mapping.NeverOpposite
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Tactic

/-!
One point and the sequences of zeros and ones: a compact target for which the classes of homotopic
maps are not countable.
-/

namespace Arche.Lessons.Next.N4Mapping.FalseKinds
open Set unitInterval
open NeverOpposite (Kind)

/-- The refuted claim: maps between compact metric spaces have at most countably many classes. -/
def Claim : Prop :=
  ∀ (K Y : Type) [MetricSpace K] [CompactSpace K] [MetricSpace Y] [CompactSpace Y],
    Countable (Kind K Y)

/-- The space of all sequences of zeros and ones, with the product topology. -/
abbrev Seqs : Type := ℕ → Bool

/-- Each coordinate of a path is constant, so every path is constant. -/
theorem path_constant (γ : C(I, Seqs)) (s t : I) : γ s = γ t := by
  funext i
  have c : Continuous fun s => γ s i := (continuous_apply i).comp γ.continuous
  exact c.isConst_of_preconnectedSpace s t

/-- A homotopy between two maps from one point is a path, so the maps are equal. -/
theorem class_single (f g : C(Unit, Seqs)) : f.Homotopic g ↔ f = g := by
  refine ⟨fun ⟨H⟩ => ?_, fun e => e ▸ .refl f⟩
  ext1 x
  have := path_constant ⟨fun s => H (s, x), by fun_prop⟩ 0 1
  simpa using this

/-- The set of sequences is not countable. -/
theorem uncountable_seqs : Uncountable Seqs := by
  refine uncountable_iff_forall_not_surjective.mpr fun e he => ?_
  obtain ⟨n, hn⟩ := he fun n => !(e n n)
  have := congrFun hn n
  simp at this

/-- The classes are the points of `Y`. -/
noncomputable def classes : Kind Unit Seqs ≃ Seqs where
  toFun := Quotient.lift (fun f : C(Unit, Seqs) => f ()) fun f g h => by rw [(class_single f g).mp h]
  invFun y := Quotient.mk _ (ContinuousMap.const Unit y)
  left_inv := by rintro ⟨f⟩; exact congrArg (Quotient.mk _) (by ext1 x; rfl)
  right_inv y := rfl

/-- What fails: near each sequence there are others, and no two different ones are joined. -/
theorem close_not_joined (y : Seqs) :
    (∀ U ∈ nhds y, ∃ z ∈ U, z ≠ y) ∧ ∀ z, Joined y z → z = y := by
  constructor
  · intro U hU
    have conv : Filter.Tendsto (fun n => Function.update y n (!(y n))) Filter.atTop (nhds y) := by
      rw [tendsto_pi_nhds]
      intro i
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop i] with n hn
      rw [Function.update_of_ne hn.ne]
    obtain ⟨n, hn⟩ := (conv.eventually hU).exists
    exact ⟨_, hn, fun e => by simpa using congrFun e n⟩
  · rintro z ⟨γ⟩
    simpa using path_constant γ.toContinuousMap 1 0

/-- Certifies `top.mapping.false-kinds.witness`: the space `Y` of all sequences of zeros and ones is
compact and has a distance, maps from one point are homotopic only if they are equal, there are
uncountably many classes, and the claim is false. -/
theorem witness :
    CompactSpace Seqs ∧ TopologicalSpace.MetrizableSpace Seqs ∧
    (∀ f g : C(Unit, Seqs), f.Homotopic g ↔ f = g) ∧
    Uncountable (Kind Unit Seqs) ∧
    (∀ y : Seqs, (∀ U ∈ nhds y, ∃ z ∈ U, z ≠ y) ∧ ∀ z, Joined y z → z = y) ∧
    ¬ Claim := by
  have unc : Uncountable (Kind Unit Seqs) :=
    have := uncountable_seqs
    classes.symm.injective.uncountable
  refine ⟨inferInstance, inferInstance, class_single, unc, close_not_joined, fun claim => ?_⟩
  let : MetricSpace Seqs := TopologicalSpace.metrizableSpaceMetric Seqs
  exact not_countable_iff.mpr unc (claim Unit Seqs)

end Arche.Lessons.Next.N4Mapping.FalseKinds
