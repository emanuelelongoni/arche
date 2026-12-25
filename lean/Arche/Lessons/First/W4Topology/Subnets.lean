import Arche.Lessons.First.W4Topology.Nets

set_option autoImplicit false

/-!
# Cluster points are limits of subnets

Certificate for `top.filters.subnets.proof`. Subnets are those of `Arche.FilterNet.Subnet`: the map
between the stages is nondecreasing and passes every stage.
-/

namespace Arche.Lessons.First.W4Topology.Subnets

open Set Arche.FilterNet Touching Nets

universe u w z

variable {I : Type w} [Preorder I] {X : Type u} [TopologicalSpace X]

/-- `top.filters.cluster` for nets: the net visits each neighbourhood after every stage. -/
def ClusterPoint (η : I → X) (x : X) : Prop :=
  ∀ N, IsNeighbourhood N x → ∀ i, ∃ j ≥ i, η j ∈ N

/-- `top.filters.cluster`: a limit of a net is a cluster point. -/
theorem clusterPoint_of_converges (hI : Stages I) {η : I → X} {x : X} (h : Converges η x) :
    ClusterPoint η x := by
  intro N hN i
  obtain ⟨k, hk⟩ := h.nbhd hN
  obtain ⟨j, hij, hkj⟩ := hI.2 i k
  exact ⟨j, hij, hk j hkj⟩

/-- Step 1: the set `J` of the pairs `(i, U)` with `U` an open set around `x` and `x_i ∈ U`. -/
structure Visit (η : I → X) (x : X) where
  /-- the stage of the net -/
  stage : I
  /-- the open set around `x` -/
  place : Around x
  visits : η stage ∈ place.carrier

/-- `(i, U) ≤ (j, V)` if `i ≤ j` and `V ⊆ U`. -/
instance (η : I → X) (x : X) : Preorder (Visit η x) where
  le p q := p.stage ≤ q.stage ∧ q.place.carrier ⊆ p.place.carrier
  le_refl _ := ⟨le_rfl, Subset.rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, k.2.trans h.2⟩

/-- The pair `(i, X)`. -/
def always (η : I → X) (x : X) (i : I) : Visit η x := ⟨i, whole x, mem_univ _⟩

/-- Step 1: `J` is directed. -/
theorem stages_visit (hI : Stages I) {η : I → X} {x : X} (hx : ClusterPoint η x) :
    Stages (Visit η x) := by
  refine ⟨hI.1.map (always η x), fun p q => ?_⟩
  obtain ⟨k, hpk, hqk⟩ := hI.2 p.stage q.stage
  let W := meet p.place q.place
  obtain ⟨l, hkl, hl⟩ := hx W.carrier ⟨W.carrier, W.isOpen, W.mem, Subset.rfl⟩ k
  exact ⟨⟨l, W, hl⟩, ⟨hpk.trans hkl, inter_subset_left⟩, ⟨hqk.trans hkl, inter_subset_right⟩⟩

/-- Step 1: `φ (i, U) = i` gives a subnet. -/
theorem subnet_visit (hI : Stages I) {η : I → X} {x : X} (hx : ClusterPoint η x) :
    Subnet η (η ∘ (Visit.stage : Visit η x → I)) :=
  ⟨hI, stages_visit hI hx, Visit.stage, fun _ _ h => h.1, fun i => ⟨always η x i, le_rfl⟩, rfl⟩

/-- Step 2: this subnet converges to `x`. -/
theorem converges_visit (hI : Stages I) {η : I → X} {x : X} (hx : ClusterPoint η x) :
    Converges (η ∘ (Visit.stage : Visit η x → I)) x := by
  intro U hU hxU
  obtain ⟨i₀⟩ := hI.1
  obtain ⟨i, _, hi⟩ := hx U ⟨U, hU, hxU, Subset.rfl⟩ i₀
  exact ⟨⟨i, ⟨U, hU, hxU⟩, hi⟩, fun q hq => hq.2 q.visits⟩

/-- Step 3: the limit of a subnet is a cluster point. -/
theorem clusterPoint_of_subnet {J : Type z} [Preorder J] {η : I → X} {ν : J → X} {x : X}
    (hν : Subnet η ν) (h : Converges ν x) : ClusterPoint η x := by
  obtain ⟨-, hJ, φ, mono, cofinal, rfl⟩ := hν
  intro N hN i
  obtain ⟨j₀, hj₀⟩ := cofinal i
  obtain ⟨j₁, hj₁⟩ := h.nbhd hN
  obtain ⟨j, h₀, h₁⟩ := hJ.2 j₀ j₁
  exact ⟨φ j, hj₀.trans (mono h₀), hj₁ j h₁⟩

/-- Certifies `top.filters.subnets.proof`. The subnet that is found has its stages in the larger of
the universes of `I` and `X`; a subnet that is given may have its stages in any universe `z`. -/
theorem subnets (I : Type w) [Preorder I] (X : Type u) [TopologicalSpace X] (hI : Stages I)
    (η : I → X) (x : X) :
    (ClusterPoint η x → ∃ (J : Type (max w u)) (_ : Preorder J) (ν : J → X),
      Subnet η ν ∧ Converges ν x) ∧
    ∀ (J : Type z) [Preorder J] (ν : J → X), Subnet η ν → Converges ν x → ClusterPoint η x :=
  ⟨fun hx => ⟨Visit η x, inferInstance, _, subnet_visit hI hx, converges_visit hI hx⟩,
    fun _ _ _ => clusterPoint_of_subnet⟩

/-- The equivalence in one line, for subnets with stages in the larger of the two universes. -/
theorem clusterPoint_iff (hI : Stages I) (η : I → X) (x : X) :
    ClusterPoint η x ↔ ∃ (J : Type (max w u)) (_ : Preorder J) (ν : J → X),
      Subnet η ν ∧ Converges ν x :=
  ⟨(subnets.{u, w, w} I X hI η x).1, fun ⟨_, _, _, hν, h⟩ => clusterPoint_of_subnet hν h⟩

end Arche.Lessons.First.W4Topology.Subnets
