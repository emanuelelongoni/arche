import Arche.Developments.SequencesSee.Claim2
import Arche.Developments.ManyEarlyStages.Claim1

set_option autoImplicit false

/-!
Certificate for the claim `m2` of `dev.top.filters.nets-suffice.many-early-stages`, stated in "The
demands are the stages" with its pause.

`Around x` is the set of all open sets around `x`, and a smaller set is later. `ContinuousAtPoint f x`
says that for every open set `W` around `f x` some open set around `x` is sent into `W`. Where a net
is to be found, its stages lie in the universe of the space; where a net is given, they may lie in
any universe.
-/

namespace Arche.Developments.ManyEarlyStages.Claim2

open Set Arche.FilterNet
open Arche.Lessons.First.W4Topology.Nets
open Arche.Developments.SequencesSee.Claim2 (ContinuousAtPoint continuousAtPoint_iff)

universe u v w

/-- If `f` is not continuous at `x`, there is an open set `W` around `f x` into which `f` sends no
open set around `x`. -/
theorem bad_set {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    {x : X} (hf : ¬ ContinuousAtPoint f x) :
    ∃ W, IsOpen W ∧ f x ∈ W ∧ ∀ U, IsOpen U → x ∈ U → ∃ y ∈ U, f y ∉ W := by
  unfold ContinuousAtPoint at hf
  push Not at hf
  exact hf

/-- The claim `m2`. -/
theorem certificate (X : Type u) [TopologicalSpace X] :
    -- closure
    (∀ (A : Set X) (x : X),
      (x ∈ closure A ↔ ∃ (I : Type u) (_ : Preorder I) (η : I → X),
        Stages I ∧ (∀ i, η i ∈ A) ∧ Converges η x) ∧
      ∀ (I : Type w) [Preorder I] (η : I → X), (∀ i, η i ∈ A) → Converges η x → x ∈ closure A) ∧
    -- continuity at a point
    (∀ (Y : Type v) [TopologicalSpace Y] (f : X → Y) (x : X),
      (ContinuousAtPoint f x ↔ ∀ (I : Type u) [Preorder I] (η : I → X),
        Stages I → Converges η x → Converges (fun i => f (η i)) (f x)) ∧
      (ContinuousAtPoint f x → ∀ (I : Type w) [Preorder I] (η : I → X),
        Converges η x → Converges (fun i => f (η i)) (f x))) ∧
    -- Hausdorff spaces
    ((T2Space X ↔ ¬ ∃ (I : Type u) (_ : Preorder I) (η : I → X) (x y : X),
        Stages I ∧ x ≠ y ∧ Converges η x ∧ Converges η y) ∧
      (T2Space X → ¬ ∃ (I : Type w) (_ : Preorder I) (η : I → X) (x y : X),
        Stages I ∧ x ≠ y ∧ Converges η x ∧ Converges η y)) ∧
    -- the open sets around `x` as stages; the common later stage is the intersection
    (∀ x : X, Stages (Around x) ∧ (∀ U V : Around x, U ≤ V ↔ V.carrier ⊆ U.carrier) ∧
      (∀ U V : Around x, ∃ W : Around x, W.carrier = U.carrier ∩ V.carrier ∧ U ≤ W ∧ V ≤ W) ∧
      ∀ η : Around x → X, (∀ U, η U ∈ U.carrier) → Converges η x) ∧
    -- the same proof without a list: such a net of points with `f (x_U)` outside `W`
    (∀ (Y : Type v) [TopologicalSpace Y] (f : X → Y) (x : X), ¬ ContinuousAtPoint f x →
      ∃ W, IsOpen W ∧ f x ∈ W ∧ ∃ η : Around x → X, (∀ U, η U ∈ U.carrier ∧ f (η U) ∉ W) ∧
        Converges η x ∧ ¬ Converges (fun U => f (η U)) (f x)) ∧
    -- the pairs `(U, V)` as stages
    (∀ x y : X, Stages (Around x × Around y) ∧
      (∀ p q : Around x × Around y,
        p ≤ q ↔ q.1.carrier ⊆ p.1.carrier ∧ q.2.carrier ⊆ p.2.carrier) ∧
      (∀ η : Around x × Around y → X, (∀ p, η p ∈ p.1.carrier ∩ p.2.carrier) →
        Converges η x ∧ Converges η y) ∧
      ((∀ U V : Set X, IsOpen U → IsOpen V → x ∈ U → y ∈ V → (U ∩ V).Nonempty) →
        ∃ η : Around x × Around y → X, ∀ p, η p ∈ p.1.carrier ∩ p.2.carrier)) ∧
    -- the proof with sequences, at a point with a list `V 1 ⊇ V 2 ⊇ …`
    ∀ (Y : Type v) [TopologicalSpace Y] (f : X → Y) (x : X) (V : ℕ+ → Set X),
      (∀ n, IsOpen (V n) ∧ x ∈ V n) → (∀ n, V (n + 1) ⊆ V n) →
      (∀ U, IsOpen U → x ∈ U → ∃ n, V n ⊆ U) → ¬ ContinuousAtPoint f x →
      ∃ a : ℕ+ → X, (∀ n, a n ∈ V n) ∧ Converges a x ∧ ¬ Converges (fun n => f (a n)) (f x) := by
  have main := nets_suffice.{u, v, u}
  have pairs (x y : X) (η : Around x × Around y → X) (h : ∀ p, η p ∈ p.1.carrier ∩ p.2.carrier) :
      Converges η x ∧ Converges η y :=
    ⟨fun U hU hx => ⟨(⟨U, hU, hx⟩, whole y),
        fun q hq => by exact (show q.1.carrier ⊆ U from hq.1) (h q).1⟩,
      fun V hV hy => ⟨(whole x, ⟨V, hV, hy⟩),
        fun q hq => by exact (show q.2.carrier ⊆ V from hq.2) (h q).2⟩⟩
  have one (I : Type w) [Preorder I] (hX : T2Space X) (hI : Stages I) (η : I → X) (x y : X)
      (hx : Converges η x) (hy : Converges η y) : x = y :=
    (nets_suffice.{u, u, w} X X).2.2.1 hX I η x y hI hx hy
  refine ⟨fun A x => ⟨⟨fun hx => ?_, fun ⟨I, _, η, _, hA, h⟩ => closure_of_net hA h⟩,
      fun I _ η hA h => closure_of_net hA h⟩,
    fun Y _ f x => ⟨⟨fun hf I _ η _ h => image_of_contAt ((continuousAtPoint_iff f x).1 hf) h,
        fun h => (continuousAtPoint_iff f x).2 (((main X Y).2.1 f x).2 h)⟩,
      fun hf I _ η h => image_of_contAt ((continuousAtPoint_iff f x).1 hf) h⟩,
    ⟨⟨fun hX ⟨I, _, η, x, y, hI, hne, hx, hy⟩ =>
        hne ((nets_suffice.{u, u, u} X X).2.2.1 hX I η x y hI hx hy), fun h => ?_⟩,
      fun hX ⟨I, _, η, x, y, hI, hne, hx, hy⟩ => hne (one I hX hI η x y hx hy)⟩,
    fun x => ⟨stages_around x, fun _ _ => Iff.rfl,
      fun U V => ⟨meet U V, rfl, inter_subset_left, inter_subset_right⟩,
      fun η h => converges_of_mem η h⟩,
    fun Y _ f x hf => ?_,
    fun x y => ⟨stages_pairs x y, fun _ _ => Iff.rfl, pairs x y, fun h => ?_⟩,
    fun Y _ f x V hV mono base hf => ?_⟩
  · obtain ⟨η, hη⟩ := net_of_closure hx
    exact ⟨Around x, inferInstance, η, stages_around x, hη⟩
  · refine (nets_suffice.{u, u, u} X X).2.2.2 fun I _ η x y hI hx hy => ?_
    by_contra hne
    exact h ⟨I, _, η, x, y, hI, hne, hx, hy⟩
  · obtain ⟨W, hW, hxW, h⟩ := bad_set hf
    choose η hη hoff using fun U : Around x => h U.carrier U.isOpen U.mem
    refine ⟨W, hW, hxW, η, fun U => ⟨hη U, hoff U⟩, converges_of_mem η hη, fun hc => ?_⟩
    obtain ⟨U, hU⟩ := hc W hW hxW
    exact hoff U (hU U le_rfl)
  · choose η hη using fun p : Around x × Around y =>
      h p.1.carrier p.2.carrier p.1.isOpen p.2.isOpen p.1.mem p.2.mem
    exact ⟨η, hη⟩
  · obtain ⟨W, hW, hxW, h⟩ := bad_set hf
    choose a ha hoff using fun n => h (V n) (hV n).1 (hV n).2
    have anti (m n : ℕ+) (hmn : m ≤ n) : V n ⊆ V m := by
      induction n using PNat.recOn with
      | one => rw [le_antisymm hmn bot_le]
      | succ n ih =>
        rcases hmn.eq_or_lt with rfl | hlt
        · exact Subset.rfl
        · exact (mono n).trans (ih (PNat.lt_add_one_iff.1 hlt))
    refine ⟨a, ha, fun U hU hx => ?_, fun hc => ?_⟩
    · obtain ⟨n, hn⟩ := base U hU hx
      exact ⟨n, fun m hm => hn (anti n m hm (ha m))⟩
    · obtain ⟨n, hn⟩ := hc W hW hxW
      exact hoff n (hn n le_rfl)

end Arche.Developments.ManyEarlyStages.Claim2
