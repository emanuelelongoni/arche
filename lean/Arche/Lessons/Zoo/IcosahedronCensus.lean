import Mathlib
import Arche.Lessons.Linear.SolidModels
import Arche.Lessons.Zoo.IcosahedronCentres

namespace Arche.Lessons.Zoo.IcosahedronRotations
open Matrix MulAction Arche.Lessons.Linear RotationGroupsOfSolids
open scoped Pointwise
attribute [local instance] RotationGroupsOfSolids.action
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
local notation "V" => (Fin 3 → ℝ)
local notation "G" => (Rot ico)
local notation "φ" => Real.goldenRatio
attribute [local instance] vectorAction
attribute [local instance] cellAction

-- census (iii) and (iv)
/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Nonidentity rotations fixing the axis pointwise. -/
def about (a : Set V) : Set G := {g | g ≠ 1 ∧ ∀ x ∈ a, g • x = x}

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Antipodes have the same stabiliser by linearity. -/
theorem aboutLine (x : V) : about (line x) = (stabilizer G x : Set G) \ {1} := by
  ext g
  constructor
  · exact fun h => ⟨h.2 x (Or.inl rfl),h.1⟩
  · rintro ⟨h,ne⟩
    refine ⟨ne,?_⟩
    rintro _ (rfl|rfl)
    · exact h
    · exact (mulVec_neg x g.val.val).trans (congrArg Neg.neg (show g • x = x from h))

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The nonidentity rotations on one shell. -/
def rotations (P : Set V) := ⋃ a ∈ line '' P, about a

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Membership amounts to fixing one shell point. -/
theorem rotates {P : Set V} {g : G} : g ∈ rotations P ↔ g ≠ 1 ∧ ∃ x ∈ P, g ∈ stabilizer G x := by
  simp only [rotations,Set.mem_iUnion,Set.mem_image]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,h⟩
    rw [aboutLine] at h
    exact ⟨h.2,x,hx,h.1⟩
  · rintro ⟨ne,x,hx,h⟩
    exact ⟨_,⟨x,hx,rfl⟩,by rw [aboutLine]; exact ⟨h,ne⟩⟩

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Prime stabiliser size determines every nonidentity order by Lagrange. -/
theorem shellOrder {P : Set V} {p : ℕ} (h : Shell P p) {g : G} (hg : g ∈ rotations P) :
    orderOf g = p := by
  obtain ⟨ne,x,hx,hg⟩ := rotates.mp hg
  have d := divides hg
  rw [h.size hx] at d
  exact ((Nat.dvd_prime h.prime).mp d).resolve_left (mt orderOf_eq_one_iff.mp ne)

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Distinct axes have disjoint blocks by Euler's fixed line. -/
theorem shellCount {P : Set V} {p : ℕ} (h : Shell P p) :
    (rotations P).ncard = (line '' P).ncard * (p-1) := by
  apply blocks (h.fin.image line) about _ _ (by have := h.prime.two_le; omega)
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
    apply Set.disjoint_left.mpr
    intro g a b
    rw [aboutLine] at a b
    exact ne (lineOf (fixedPair a.2 (x := x) (y := y) a.1 b.1 (h.equal hx hy))).symm
  · rintro _ ⟨x,hx,rfl⟩
    rw [aboutLine,Set.ncard_sdiff_singleton_of_mem (show (1:G) ∈ (stabilizer G x : Set G)
      from (stabilizer G x).one_mem)]
    exact congrArg (· - 1) (h.size hx)

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Shells of different prime orders cannot overlap. -/
theorem separate {P Q : Set V} {p q : ℕ} (a : Shell P p) (b : Shell Q q) (ne : p ≠ q) :
    Disjoint (rotations P) (rotations Q) :=
  Set.disjoint_left.mpr fun _ x y => ne ((shellOrder a x).symm.trans (shellOrder b y))

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The three counts. -/
theorem totals : (rotations ico).ncard = 24 ∧ (rotations (points 3)).ncard = 20 ∧
    (rotations (points 2)).ncard = 15 := by
  rw [shellCount vertexShell,shellCount (cellShell (Or.inr rfl)),shellCount (cellShell (Or.inl rfl)),
    ← modelAxes,axisCounts.1,axisCounts.2.1,axisCounts.2.2]
  exact ⟨rfl,rfl,rfl⟩

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The 59 distinct rotations exhaust the complement of the identity. -/
theorem exhaust : rotations ico ∪ rotations (points 3) ∪ rotations (points 2) =
    (Set.univ : Set G) \ {1} := by
  have f := cellShell (Or.inr rfl)
  have e := cellShell (Or.inl rfl)
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
  · rintro g ((a|a)|a) <;> exact ⟨Set.mem_univ _,(rotates.mp a).1⟩
  rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr
        ⟨separate vertexShell e (by decide),separate f e (by decide)⟩),
    Set.ncard_union_eq (separate vertexShell f (by decide)),totals.1,totals.2.1,totals.2.2,
    Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _),Set.ncard_univ,groupOrder]


/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. C1, the three possible orders. -/
theorem C1 {g : G} (ne : g ≠ 1) : orderOf g = 5 ∨ orderOf g = 3 ∨ orderOf g = 2 := by
  rcases exhaust.ge (show g ∈ (Set.univ : Set G) \ {1} from ⟨trivial,ne⟩) with (a|a)|a
  · exact Or.inl (shellOrder vertexShell a)
  · exact Or.inr (Or.inl (shellOrder (cellShell (Or.inr rfl)) a))
  · exact Or.inr (Or.inr (shellOrder (cellShell (Or.inl rfl)) a))

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The order identifies the shell. -/
theorem byOrder :
    {g : G | orderOf g = 5} = rotations ico ∧
    {g : G | orderOf g = 3} = rotations (points 3) ∧
    {g : G | orderOf g = 2} = rotations (points 2) := by
  have split (g : G) : g = 1 ∨ (g ∈ rotations ico ∧ orderOf g = 5) ∨
      (g ∈ rotations (points 3) ∧ orderOf g = 3) ∨ (g ∈ rotations (points 2) ∧ orderOf g = 2) := by
    by_cases ne : g = 1
    · exact Or.inl ne
    right
    rcases exhaust.ge (show g ∈ (Set.univ : Set G) \ {1} from ⟨trivial,ne⟩) with (a|a)|a
    · exact Or.inl ⟨a,shellOrder vertexShell a⟩
    · exact Or.inr (Or.inl ⟨a,shellOrder (cellShell (Or.inr rfl)) a⟩)
    · exact Or.inr (Or.inr ⟨a,shellOrder (cellShell (Or.inl rfl)) a⟩)
  refine ⟨Set.Subset.antisymm ?_ (fun _ => shellOrder vertexShell),
    Set.Subset.antisymm ?_ (fun _ => shellOrder (cellShell (Or.inr rfl))),
    Set.Subset.antisymm ?_ (fun _ => shellOrder (cellShell (Or.inl rfl)))⟩
  all_goals
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg
    rcases split g with rfl|a|a|a <;> first | exact a.1 | simp at hg | omega

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Recover a stabilised cell from its centre. -/
theorem recover {n : ℕ} (hn : n = 2 ∨ n = 3) {g : G} (h : g ∈ rotations (points n)) :
    ∃ s ∈ cells n, g ∈ stabilizer G s := by
  obtain ⟨_,_,⟨s,hs,rfl⟩,hg⟩ := rotates.mp h
  exact ⟨s,hs,by rwa [← sameStab hn hs]⟩

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. C2, half turns come from edge stabilisers. -/
theorem C2 {g : G} (h : orderOf g = 2) : ∃ s ∈ cells 2, g ∈ stabilizer G s :=
  recover (Or.inl rfl) (byOrder.2.2.le h)

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. C3, third turns come from face stabilisers. -/
theorem C3 {g : G} (h : orderOf g = 3) : ∃ s ∈ cells 3, g ∈ stabilizer G s :=
  recover (Or.inr rfl) (byOrder.2.1.le h)

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Part one, using orders for angles. -/
def census : Prop :=
  (∀ g : G, g ≠ 1 → orderOf g = 5 ∨ orderOf g = 3 ∨ orderOf g = 2) ∧
  {g : G | orderOf g = 5}.ncard = 24 ∧ {g : G | orderOf g = 3}.ncard = 20 ∧
  {g : G | orderOf g = 2}.ncard = 15

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Part one follows by counting the stabiliser blocks. -/
theorem countRotations : census := by
  rw [census,byOrder.1,byOrder.2.1,byOrder.2.2]
  exact ⟨fun _ => C1,totals⟩


