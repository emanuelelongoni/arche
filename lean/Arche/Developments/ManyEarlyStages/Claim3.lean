import Arche.Lessons.First.W4Topology.ManyCoordinates
import Arche.Lessons.First.W4Topology.Subnets
import Arche.Developments.ManyEarlyStages.Claim1

set_option autoImplicit false

/-!
Certificate for the claim `m3` of `dev.top.filters.nets-suffice.many-early-stages`, stated in "Coming
back" and in the proof "Cluster points and subnets".

`Visit η x` is the set of the pairs `(i, U)` of a stage `i` and an open set `U` around `x` with
`η i ∈ U`; a pair is later if its stage is later and its open set is smaller.
-/

namespace Arche.Developments.ManyEarlyStages.Claim3

open Set Arche.FilterNet
open Arche.Lessons.First.W4Topology.Nets
open Arche.Lessons.First.W4Topology.Subnets
open Arche.Lessons.First.W4Topology.SequencesSuffice (HasCountableLocalBase decreasing)

universe u w z

/-- `x` is a cluster point of the net: for every open set `U` around `x` and every stage `i` there is
a stage `j ≥ i` with `η j` in `U`. -/
def Cluster {I : Type w} [Preorder I] {X : Type u} [TopologicalSpace X] (η : I → X) (x : X) : Prop :=
  ∀ U, IsOpen U → x ∈ U → ∀ i, ∃ j ≥ i, η j ∈ U

theorem cluster_iff {I : Type w} [Preorder I] {X : Type u} [TopologicalSpace X] (η : I → X) (x : X) :
    Cluster η x ↔ ClusterPoint η x := by
  constructor
  · rintro h N ⟨U, hU, hx, hUN⟩ i
    obtain ⟨j, hj, hjU⟩ := h U hU hx i
    exact ⟨j, hj, hUN hjU⟩
  · exact fun h U hU hx i => h U ⟨U, hU, hx, Subset.rfl⟩ i

/-- A strictly increasing choice of places gives a subnet. -/
theorem subnet_of_strictMono {X : Type u} (a : ℕ+ → X) {φ : ℕ+ → ℕ+} (h : StrictMono φ) :
    Subnet a (a ∘ φ) :=
  ⟨Claim1.stages_pnat, Claim1.stages_pnat, φ, h.monotone, fun i => ⟨i, h.le_apply⟩, rfl⟩

/-- One demand after the other: at a cluster point with a countable local base some subsequence
converges. -/
theorem subsequence {X : Type u} [t : TopologicalSpace X] {a : ℕ+ → X} {x : X}
    (h : Cluster a x) (hb : HasCountableLocalBase t x) :
    ∃ φ : ℕ+ → ℕ+, StrictMono φ ∧ Converges (a ∘ φ) x := by
  obtain ⟨V, hV, _, hlim⟩ := decreasing hb
  choose g hg hgV using fun (k : ℕ) (n : ℕ+) =>
    h (V k) (hV.1 _ ⟨k, rfl⟩).1 (hV.1 _ ⟨k, rfl⟩).2 (n + 1)
  let ψ : ℕ → ℕ+ := fun n => Nat.rec (g 0 1) (fun k m => g (k + 1) m) n
  have mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n =>
    (PNat.lt_add_right (ψ n) 1).trans_le (hg (n + 1) (ψ n))
  have mem (n : ℕ) : a (ψ n) ∈ V n := by
    cases n with
    | zero => exact hgV 0 1
    | succ n => exact hgV (n + 1) (ψ n)
  refine ⟨fun n => ψ n.natPred, fun m n hmn => mono (PNat.natPred_lt_natPred.2 hmn),
    fun U hU hx => ?_⟩
  obtain ⟨N, hN⟩ := hlim (fun n => a (ψ n)) mem U hU hx
  exact ⟨N.succPNat, fun n hn => hN _ (by
    have := PNat.natPred_le_natPred.2 hn
    rwa [Nat.natPred_succPNat] at this)⟩

/-- The claim `m3`. -/
theorem certificate :
    (∀ (I : Type w) [Preorder I] (X : Type u) [TopologicalSpace X] (η : I → X) (x : X), Stages I →
      -- a limit is a cluster point
      (Converges η x → Cluster η x) ∧
      -- cluster points are the limits of subnets; a given subnet may have its stages in any universe
      (Cluster η x ↔ ∃ (J : Type (max w u)) (_ : Preorder J) (ν : J → X),
        Subnet η ν ∧ Converges ν x) ∧
      (∀ (J : Type z) [Preorder J] (ν : J → X), Subnet η ν → Converges ν x → Cluster η x) ∧
      -- the stages `(i, U)`
      (∀ p q : Visit η x,
        p ≤ q ↔ p.stage ≤ q.stage ∧ q.place.carrier ⊆ p.place.carrier) ∧
      (Cluster η x → Stages (Visit η x) ∧ Monotone (Visit.stage : Visit η x → I) ∧
        (∀ i, ∃ p : Visit η x, p.stage = i ∧ p.place.carrier = univ) ∧
        Subnet η (fun p : Visit η x => η p.stage) ∧
        Converges (fun p : Visit η x => η p.stage) x)) ∧
    -- sequences, at a point with a countable local base
    (∀ (X : Type u) [t : TopologicalSpace X] (a : ℕ+ → X) (x : X), HasCountableLocalBase t x →
      (Cluster a x ↔ ∃ φ : ℕ+ → ℕ+, StrictMono φ ∧ Converges (a ∘ φ) x)) ∧
    -- that the new net converges needs once more that `x` is a cluster point: here the new stages
    -- are directed and the net does not converge to `x`
    ∃ (a : ℕ+ → Bool) (x : Bool), Stages (Visit a x) ∧
      ¬ Converges (fun p : Visit a x => a p.stage) x := by
  refine ⟨fun I _ X _ η x hI => ⟨fun h => (cluster_iff η x).2 (clusterPoint_of_converges hI h),
      (cluster_iff η x).trans (clusterPoint_iff hI η x),
      fun J _ ν hν h => (cluster_iff η x).2 (clusterPoint_of_subnet hν h), fun _ _ => Iff.rfl,
      fun h => ?_⟩, fun X t a x hb => ⟨fun h => subsequence h hb, fun ⟨φ, hφ, h⟩ =>
        (cluster_iff a x).2 (clusterPoint_of_subnet (subnet_of_strictMono a hφ) h)⟩,
      fun _ => false, true, ?_, fun h => ?_⟩
  · have hx := (cluster_iff η x).1 h
    exact ⟨stages_visit hI hx, fun _ _ h => h.1, fun i => ⟨always η x i, rfl, rfl⟩,
      subnet_visit hI hx, converges_visit hI hx⟩
  · have full (p : Visit (fun _ : ℕ+ => false) true) : p.place.carrier = univ :=
      eq_univ_of_forall fun b => by
        cases b
        · exact p.visits
        · exact p.place.mem
    exact ⟨⟨always _ _ 1⟩, fun p q => ⟨always _ _ (max p.stage q.stage),
      ⟨le_max_left _ _, by rw [full p]; exact subset_univ _⟩,
      ⟨le_max_right _ _, by rw [full q]; exact subset_univ _⟩⟩⟩
  · obtain ⟨p, hp⟩ := h {true} (isOpen_discrete _) rfl
    exact Bool.false_ne_true (hp p le_rfl)

end Arche.Developments.ManyEarlyStages.Claim3
