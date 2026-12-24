import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! A vector space over the field with two elements that depends only on the topology of a space:
families of functions that agree locally up to constants, modulo those that come from one function.
It is the first cohomology group. On a simply connected space it is `0`. -/

namespace Arche.Lessons.RiemannSurfaces.RiemannHurwitzTorsors
noncomputable section
open Set Filter Topology

/-- The field with two elements. -/
abbrev k := ZMod 2

local instance : TopologicalSpace k := ⊥
local instance : DiscreteTopology k := ⟨rfl⟩

variable (A : Type*) [TopologicalSpace A]

/-- Families of functions `g x` near `x` that agree locally up to constants. -/
def Fam : Submodule k (A → A → k) where
  carrier := {g | ∀ x, ∀ᶠ y in 𝓝 x, ∃ c, ∀ᶠ w in 𝓝 y, g y w = g x w + c}
  zero_mem' x := .of_forall fun y => ⟨0, .of_forall fun w => by simp⟩
  add_mem' {g h} hg hh x := by
    filter_upwards [hg x, hh x] with y ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c + d, ?_⟩
    filter_upwards [hc, hd] with w h1 h2
    simp only [Pi.add_apply, h1, h2]; ring
  smul_mem' r g hg x := by
    filter_upwards [hg x] with y ⟨c, hc⟩
    refine ⟨r * c, ?_⟩
    filter_upwards [hc] with w h1
    simp only [Pi.smul_apply, smul_eq_mul, h1]; ring

/-- The families that come from one function. -/
def Triv : Submodule k (A → A → k) where
  carrier := {g | ∃ h : A → k, ∀ x, ∃ c, ∀ᶠ w in 𝓝 x, g x w = h w + c}
  zero_mem' := ⟨0, fun x => ⟨0, .of_forall fun w => by simp⟩⟩
  add_mem' := by
    rintro g g' ⟨h, hh⟩ ⟨h', hh'⟩
    refine ⟨h + h', fun x => ?_⟩
    obtain ⟨c, hc⟩ := hh x
    obtain ⟨d, hd⟩ := hh' x
    refine ⟨c + d, ?_⟩
    filter_upwards [hc, hd] with w h1 h2
    simp only [Pi.add_apply, h1, h2]; ring
  smul_mem' := by
    rintro r g ⟨h, hh⟩
    refine ⟨r • h, fun x => ?_⟩
    obtain ⟨c, hc⟩ := hh x
    refine ⟨r * c, ?_⟩
    filter_upwards [hc] with w h1
    simp only [Pi.smul_apply, smul_eq_mul, h1]; ring

/-- The first cohomology group with two coefficients. -/
abbrev H1 : Type _ := Fam A ⧸ (Triv A).comap (Fam A).subtype

variable {A}

lemma pullback {B : Type*} [TopologicalSpace B] {φ : A → B} (hφ : Continuous φ) {g : B → B → k}
    (hg : g ∈ Fam B) : (fun a b => g (φ a) (φ b)) ∈ Fam A := by
  intro x
  filter_upwards [hφ.continuousAt.eventually (hg (φ x))] with y ⟨c, hc⟩
  exact ⟨c, hφ.continuousAt.eventually hc⟩

/-- On a simply connected space each family comes from one function: the family defines a covering
with two sheets, and this covering has a section. -/
theorem trivial [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] {g : A → A → k}
    (hg : g ∈ Fam A) : g ∈ Triv A := by
  choose U hU using fun x => _root_.eventually_nhds_iff.mp (hg x)
  have agree {i j x : A} (hi : x ∈ U i) (hj : x ∈ U j) :
      ∀ᶠ w in 𝓝 x, g j w - g i w = g j x - g i x := by
    obtain ⟨c, hc⟩ := (hU i).1 x hi
    obtain ⟨d, hd⟩ := (hU j).1 x hj
    filter_upwards [hc, hd] with w h1 h2
    have a := hc.self_of_nhds
    have b := hd.self_of_nhds
    linear_combination h1 - h2 - a + b
  let Z : FiberBundleCore A A k :=
    { baseSet := U
      isOpen_baseSet := fun i => (hU i).2.1
      indexAt := id
      mem_baseSet_at := fun x => (hU x).2.2
      coordChange := fun i j x v => v + (g j x - g i x)
      coordChange_self := fun i x _ v => by ring
      continuousOn_coordChange := fun i j => by
        rintro ⟨x, v⟩ ⟨⟨hi, hj⟩, -⟩
        refine ContinuousAt.continuousWithinAt ?_
        have : ContinuousAt (fun p : A × k => p.2 + (g j x - g i x)) (x, v) :=
          ((continuous_of_discreteTopology (f := fun v : k => v + (g j x - g i x))).comp
            continuous_snd).continuousAt
        refine this.congr ?_
        filter_upwards [continuous_fst.continuousAt.eventually (agree hi hj)] with p hp
        rw [hp]
      coordChange_comp := fun i j l x _ v => by ring }
  have cov : IsCoveringMap (Bundle.TotalSpace.proj : Z.TotalSpace → A) :=
    FiberBundle.isCoveringMap
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  obtain ⟨σ, ⟨-, h⟩, -⟩ := cov.existsUnique_continuousMap_lifts (ContinuousMap.id A) a₀ ⟨a₀, (0 : k)⟩ rfl
  have pσ (x) : (σ x).proj = x := congrFun h x
  let v : A → k := fun x => (σ x).snd
  refine ⟨fun x => g x x - v x, fun i => ?_⟩
  have hi : i ∈ U i := (hU i).2.2
  have c : ContinuousAt (fun x => ((Z.localTriv i) (σ x)).2) i := by
    refine continuous_snd.continuousAt.comp (ContinuousAt.comp (g := Z.localTriv i) ?_
      σ.continuous.continuousAt)
    refine (Z.localTriv i).continuousOn.continuousAt ((Z.localTriv i).open_source.mem_nhds ?_)
    rw [Z.mem_localTriv_source, pσ]; exact hi
  have ev : ∀ᶠ x in 𝓝 i, ((Z.localTriv i) (σ x)).2 = ((Z.localTriv i) (σ i)).2 :=
    c.eventually (isOpen_discrete {((Z.localTriv i) (σ i)).2} |>.mem_nhds rfl)
  have val (x) : ((Z.localTriv i) (σ x)).2 = v x + (g i x - g x x) := by
    rw [Z.localTriv_apply]
    change v x + (g i (σ x).proj - g (σ x).proj (σ x).proj) = _
    rw [pσ]
  refine ⟨((Z.localTriv i) (σ i)).2, ?_⟩
  filter_upwards [ev] with x hx
  rw [← hx, val]; ring

/-- Two functions on a connected space that agree locally up to constants differ by a constant. -/
lemma const_diff {B : Type*} [TopologicalSpace B] [PreconnectedSpace B] {u : B → k}
    (h : ∀ x, ∃ c, ∀ᶠ w in 𝓝 x, u w = c) (x y : B) : u x = u y := by
  have : IsLocallyConstant u := (IsLocallyConstant.iff_eventually_eq u).mpr fun x => by
    obtain ⟨c, hc⟩ := h x
    filter_upwards [hc] with w hw
    rw [hw, hc.self_of_nhds]
  exact this.apply_eq_of_preconnectedSpace x y

end
end Arche.Lessons.RiemannSurfaces.RiemannHurwitzTorsors
