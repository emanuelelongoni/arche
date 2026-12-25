import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace Arche.Developments.QuestionsAtADistance.Claim2

/-!
Certificate for the claim `m2` of `dev.set.maps.there-and-back.questions-at-a-distance`, stated in
the section "Why backwards is better".
-/

/-- The set of the points `y` for which the rule `c` says yes, when it is told, for every `i`,
whether `y` lies in `B i`. -/
def decided {I Y : Type*} (c : (I → Prop) → Prop) (B : I → Set Y) : Set Y :=
  {y | c fun i => y ∈ B i}

/-- A set is decided by some rule exactly if it does not separate points with the same answers. -/
theorem exists_rule_iff {I Y : Type*} (B : I → Set Y) (S : Set Y) :
    (∃ c, S = decided c B) ↔ ∀ y y', (∀ i, y ∈ B i ↔ y' ∈ B i) → (y ∈ S ↔ y' ∈ S) := by
  constructor
  · rintro ⟨c, rfl⟩ y y' h
    have h1 : (fun i => y ∈ B i) = fun i => y' ∈ B i := funext fun i => propext (h i)
    exact iff_of_eq (congrArg c h1)
  · intro h
    refine ⟨fun a => ∃ y ∈ S, a = fun i => y ∈ B i, Set.ext fun y => ⟨fun hy => ⟨y, hy, rfl⟩, ?_⟩⟩
    rintro ⟨y', hy', e⟩
    exact (h y y' fun i => iff_of_eq (congrFun e i)).2 hy'

/-- The claim `m2`. -/
theorem certificate (X Y : Type*) (f : X → Y) :
    -- for every index set, every family of subsets and every rule
    (∀ (I : Type*) (B : I → Set Y) (c : (I → Prop) → Prop),
      f ⁻¹' {y | c fun i => y ∈ B i} = {x | c fun i => x ∈ f ⁻¹' B i}) ∧
    -- the sets that some rule describes are those that can be decided from the answers: points with
    -- the same answers lie both in the set or both outside
    (∀ (I : Type*) (B : I → Set Y) (S : Set Y),
      (∃ c : (I → Prop) → Prop, S = {y | c fun i => y ∈ B i}) ↔
        ∀ y y', (∀ i, y ∈ B i ↔ y' ∈ B i) → (y ∈ S ↔ y' ∈ S)) ∧
    -- union and intersection of a family: the rules "some answer is yes" and "all answers are yes"
    (∀ (I : Type*) (B : I → Set Y),
      (⋃ i, B i = decided (fun a => ∃ i, a i) B ∧ f ⁻¹' (⋃ i, B i) = ⋃ i, f ⁻¹' B i) ∧
      (⋂ i, B i = decided (fun a => ∀ i, a i) B ∧ f ⁻¹' (⋂ i, B i) = ⋂ i, f ⁻¹' B i)) ∧
    -- the same for two sets
    (∀ B B' : Set Y,
      (B ∪ B' = decided (fun a => a 0 ∨ a 1) ![B, B'] ∧ f ⁻¹' (B ∪ B') = f ⁻¹' B ∪ f ⁻¹' B') ∧
      (B ∩ B' = decided (fun a => a 0 ∧ a 1) ![B, B'] ∧ f ⁻¹' (B ∩ B') = f ⁻¹' B ∩ f ⁻¹' B')) ∧
    -- complement: the rule "the answer is no"
    (∀ B : Set Y, Set.univ \ B = decided (fun a : Unit → Prop => ¬ a ()) (fun _ => B) ∧
      f ⁻¹' (Set.univ \ B) = Set.univ \ f ⁻¹' B) ∧
    -- the points in exactly one of two sets
    ∀ B B' : Set Y, {y | Xor (y ∈ B) (y ∈ B')} = decided (fun a => Xor (a 0) (a 1)) ![B, B'] ∧
      f ⁻¹' {y | Xor (y ∈ B) (y ∈ B')} = {x | Xor (x ∈ f ⁻¹' B) (x ∈ f ⁻¹' B')} := by
  refine ⟨fun _ _ _ => rfl, fun _ B S => exists_rule_iff B S, fun I B => ⟨⟨?_, ?_⟩, ?_, ?_⟩,
    fun B B' => ⟨⟨rfl, rfl⟩, rfl, rfl⟩, fun B => ⟨?_, ?_⟩, fun B B' => ⟨rfl, rfl⟩⟩
  · exact Set.ext fun _ => Set.mem_iUnion
  · exact Set.preimage_iUnion
  · exact Set.ext fun _ => Set.mem_iInter
  · exact Set.preimage_iInter
  · exact Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  · exact Set.ext fun _ => ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨trivial, h.2⟩⟩

end Arche.Developments.QuestionsAtADistance.Claim2
