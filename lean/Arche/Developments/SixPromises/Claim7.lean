import Arche.Developments.SixPromises.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Preorder.Finite

set_option autoImplicit false

namespace Arche.Developments.SixPromises.Claim7

/-!
Certificate for the claim `m7` of `dev.ana.line.equivalent-forms.six-promises`, stated in the section
"There and back": from Cover to Border, by rays.
-/

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- For each `y` in `S` everything below `y`, and for each upper bound `u` everything above `u`. -/
def rays (S : Set K) : Set (Set K) := Set.Iio '' S ∪ Set.Ioi '' upperBounds S

theorem opn_rays (S : Set K) : ∀ U ∈ rays S, Opn U := by
  rintro _ (⟨y, -, rfl⟩ | ⟨u, -, rfl⟩)
  · exact opn_Iio y
  · exact opn_Ioi u

omit [Field K] [IsStrictOrderedRing K] in
/-- If there is no least upper bound, each point is in one of the rays. -/
theorem rays_cover {S : Set K} (no : ¬ ∃ s, IsLUB S s) (x : K) : x ∈ ⋃₀ rays S := by
  by_cases hx : x ∈ upperBounds S
  · -- `x` is not the least upper bound, so there is a smaller one
    have : ¬ x ∈ lowerBounds (upperBounds S) := fun l => no ⟨x, hx, l⟩
    simp only [lowerBounds, Set.mem_ofPred_eq, not_forall, not_le] at this
    obtain ⟨u, hu, l⟩ := this
    exact ⟨_, Or.inr ⟨u, hu, rfl⟩, l⟩
  · simp only [upperBounds, Set.mem_ofPred_eq, not_forall, not_le] at hx
    obtain ⟨y, hy, l⟩ := hx
    exact ⟨_, Or.inl ⟨y, hy, rfl⟩, l⟩

omit [Field K] [IsStrictOrderedRing K] in
/-- The largest of `a` and of the ends `y` of finitely many chosen rays is an element of `S` that
none of them covers. -/
theorem not_finite {S : Set K} {a : K} (ha : a ∈ S) {F : Set (Set K)} (hF : F ⊆ rays S)
    (fin : F.Finite) : ∃ m ∈ S, a ≤ m ∧ m ∉ ⋃₀ F := by
  have fy : {y | y ∈ S ∧ Set.Iio y ∈ F}.Finite :=
    (fin.preimage Set.Iio_injective.injOn).subset fun _ hy => hy.2
  obtain ⟨m, hm, top⟩ := (fy.insert a).exists_maximal (Set.insert_nonempty _ _)
  have max (y) (hy : y ∈ insert a {y | y ∈ S ∧ Set.Iio y ∈ F}) : y ≤ m :=
    (le_total y m).elim id fun l => top hy l
  have mS : m ∈ S := by
    rcases hm with rfl | hm
    · exact ha
    · exact hm.1
  refine ⟨m, mS, max a (Set.mem_insert _ _), ?_⟩
  rintro ⟨U, hU, mU⟩
  rcases hF hU with ⟨y, hy, rfl⟩ | ⟨u, hu, rfl⟩
  · exact absurd (max y (Set.mem_insert_of_mem _ ⟨hy, hU⟩)) (not_le.2 mU)
  · exact absurd (hu mS) (not_le.2 mU)

/-- The claim `m7`. -/
theorem certificate (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    -- from Cover to Border
    (Cover K → Border K) ∧
    -- the rays are open; if `S` has an element `a` and an upper bound `b` and no least one, they cover
    -- everything from `a` to `b`, and of any finitely many of them there is a point `m` of `S` from
    -- `a` to `b` that they do not cover
    (∀ S : Set K, ∀ a ∈ S, ∀ b ∈ upperBounds S, (¬ ∃ s, IsLUB S s) →
      (∀ U ∈ rays S, Opn U) ∧ Set.Icc a b ⊆ ⋃₀ rays S ∧
      ∀ F ⊆ rays S, F.Finite → ∃ m ∈ S, m ∈ Set.Icc a b ∧ m ∉ ⋃₀ F) := by
  have main : ∀ S : Set K, ∀ a ∈ S, ∀ b ∈ upperBounds S, (¬ ∃ s, IsLUB S s) →
      (∀ U ∈ rays S, Opn U) ∧ Set.Icc a b ⊆ ⋃₀ rays S ∧
      ∀ F ⊆ rays S, F.Finite → ∃ m ∈ S, m ∈ Set.Icc a b ∧ m ∉ ⋃₀ F := by
    intro S a ha b hb no
    refine ⟨opn_rays S, fun x _ => rays_cover no x, fun F hF fin => ?_⟩
    obtain ⟨m, mS, am, hm⟩ := not_finite ha hF fin
    exact ⟨m, mS, ⟨am, hb mS⟩, hm⟩
  refine ⟨?_, main⟩
  rintro h S ⟨a, ha⟩ ⟨b, hb⟩
  by_contra no
  obtain ⟨o, c, f⟩ := main S a ha b hb no
  obtain ⟨F, hF, fin, cov⟩ := h a b (hb ha) _ o c
  obtain ⟨m, -, hm, out⟩ := f F hF fin
  exact out (cov hm)

end Arche.Developments.SixPromises.Claim7
