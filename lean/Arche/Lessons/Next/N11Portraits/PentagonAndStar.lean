import Arche.Lessons.Next.N11Portraits.StarPolygons

/-!
# The pentagon and the star
-/

namespace Arche.Lessons.Next.N11Portraits.PentagonAndStar

open Equiv Arche.Lessons.Next.N11Portraits.PolygonGroup
open Arche.Lessons.Next.N11Portraits.StarPolygons

/-- In the pentagon `x` has the neighbours `x ± 1`. -/
def pentagon : SimpleGraph (ZMod 5) := polygon 1

/-- In the star `x` has the neighbours `x ± 2`. -/
def star : SimpleGraph (ZMod 5) := polygon 2

instance : DecidableRel pentagon.Adj := inferInstanceAs (DecidableRel (polygon 1).Adj)
instance : DecidableRel star.Adj := inferInstanceAs (DecidableRel (polygon 2).Adj)

theorem isUnit_two : IsUnit (2 : ZMod 5) := IsUnit.of_mul_eq_one 3 (by decide)

/-- The two figures: the star passes through `0, 2, 4, 1, 3` and back to `0`, no edge is common,
and every pair of corners is an edge of one of them; each has five edges. -/
theorem two_figures :
    RoundTrip pentagon ∧ RoundTrip star ∧
    (star.Adj 0 2 ∧ star.Adj 2 4 ∧ star.Adj 4 1 ∧ star.Adj 1 3 ∧ star.Adj 3 0) ∧
    (∀ x y, ¬ (pentagon.Adj x y ∧ star.Adj x y)) ∧
    (∀ x y, x ≠ y → pentagon.Adj x y ∨ star.Adj x y) ∧
    pentagon.edgeFinset.card = 5 ∧ star.edgeFinset.card = 5 :=
  ⟨roundTrip_polygon (by norm_num) isUnit_one, roundTrip_polygon (by norm_num) isUnit_two,
    by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩

/-- One group: the same ten maps `x ↦ ±x + b` preserve both figures. -/
theorem one_group :
    {π | Keeps pentagon π} = (polygonGroup 5 : Set (Perm (ZMod 5))) ∧
    {π | Keeps star π} = (polygonGroup 5 : Set (Perm (ZMod 5))) ∧
    Nat.card (polygonGroup 5) = 10 := by
  have h := (star_polygons (n := 5) (by norm_num)).2.2.1
  exact ⟨h _ (roundTrip_polygon (by norm_num) isUnit_one) (keeps_of_mem (turn_mem 1)),
    h _ (roundTrip_polygon (by norm_num) isUnit_two) (keeps_of_mem (turn_mem 1)),
    card_polygonGroup (by norm_num)⟩

/-- The group carries the pair `{x, y}` to the pair `{x', y'}`. -/
def Carries (x y x' y' : ZMod 5) : Prop :=
  ∃ g ∈ polygonGroup 5, (g x = x' ∧ g y = y') ∨ (g x = y' ∧ g y = x')

/-- The pairs fall into two orbits: one pair can be carried to another exactly if both are edges of
the pentagon or neither is. -/
theorem carries_iff (x y x' y' : ZMod 5) (h : x ≠ y) (h' : x' ≠ y') :
    Carries x y x' y' ↔ (pentagon.Adj x y ↔ pentagon.Adj x' y') := by
  constructor
  · rintro ⟨g, hg, hxy⟩
    have forth : pentagon.Adj x y → pentagon.Adj (g x) (g y) := keeps_of_mem hg x y
    have back : pentagon.Adj (g x) (g y) → pentagon.Adj x y := fun h1 => by
      have := keeps_of_mem (d := 1) (inv_mem hg) _ _ h1
      rwa [← Perm.mul_apply, ← Perm.mul_apply, inv_mul_cancel] at this
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨forth, back⟩
    · exact ⟨fun h1 => (forth h1).symm, fun h1 => back h1.symm⟩
  · intro hiff
    have key : ∀ x y x' y' : ZMod 5, x ≠ y → x' ≠ y' →
        (pentagon.Adj x y ↔ pentagon.Adj x' y') → ∃ b : ZMod 5,
          ((x + b = x' ∧ y + b = y') ∨ (x + b = y' ∧ y + b = x')) ∨
          ((b - x = x' ∧ b - y = y') ∨ (b - x = y' ∧ b - y = x')) := by
      decide +kernel
    obtain ⟨b, h1 | h1⟩ := key x y x' y' h h' hiff
    · exact ⟨turn b, turn_mem b, h1⟩
    · exact ⟨reflect b, reflect_mem b, h1⟩

/-- A set of pairs that the group preserves is a union of orbits: it contains all edges of the
pentagon or none, and all edges of the star or none. -/
theorem union_of_orbits (G : SimpleGraph (ZMod 5)) (hG : ∀ g ∈ polygonGroup 5, Keeps G g) :
    (pentagon ≤ G ∨ Disjoint pentagon G) ∧ (star ≤ G ∨ Disjoint star G) := by
  have move : ∀ x y x' y', G.Adj x y → x' ≠ y' → (pentagon.Adj x y ↔ pentagon.Adj x' y') →
      G.Adj x' y' := fun x y x' y' h h' hiff => by
    obtain ⟨g, hg, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (carries_iff x y x' y' h.ne h').mpr hiff
    · exact hG g hg x y h
    · exact (hG g hg x y h).symm
  have starNot : ∀ x y, star.Adj x y → ¬ pentagon.Adj x y := by decide
  constructor
  · by_cases h : ∃ x y, pentagon.Adj x y ∧ G.Adj x y
    · obtain ⟨x, y, h1, h2⟩ := h
      exact Or.inl fun x' y' h' => move x y x' y' h2 h'.ne (iff_of_true h1 h')
    · refine Or.inr (SimpleGraph.disjoint_left.mpr fun x y h1 h2 => h ⟨x, y, h1, h2⟩)
  · by_cases h : ∃ x y, star.Adj x y ∧ G.Adj x y
    · obtain ⟨x, y, h1, h2⟩ := h
      exact Or.inl fun x' y' h' =>
        move x y x' y' h2 h'.ne (iff_of_false (starNot _ _ h1) (starNot _ _ h'))
    · refine Or.inr (SimpleGraph.disjoint_left.mpr fun x y h1 h2 => h ⟨x, y, h1, h2⟩)

/-- The relabelling `x ↦ 2x` exchanges the two figures and carries the group to itself. -/
theorem exchange :
    (∀ x y, pentagon.Adj x y ↔ star.Adj (2 * x) (2 * y)) ∧
    (∀ x y, star.Adj x y ↔ pentagon.Adj (2 * x) (2 * y)) ∧
    ∃ π : Perm (ZMod 5), (∀ x, π x = 2 * x) ∧
      (polygonGroup 5).map (MulAut.conj π).toMonoidHom = polygonGroup 5 := by
  refine ⟨by decide, by decide, ?_⟩
  obtain ⟨u, hu⟩ := isUnit_two
  exact ⟨u.mulLeft, fun x => by rw [← hu]; rfl, mul_carries_group u⟩

/-- Certifies `grp.portrait.false-same-group-same-figure.witness`: the claim is false. -/
theorem same_group_other_figure :
    ¬ ∀ n : ℕ, 3 ≤ n → ∀ P P' : SimpleGraph (ZMod n), RoundTrip P → RoundTrip P' →
      {π | Keeps P π} = {π | Keeps P' π} → P = P' := by
  intro h
  have he := h 5 (by norm_num) pentagon star two_figures.1 two_figures.2.1
    (one_group.1.trans one_group.2.1.symm)
  have h1 : pentagon.Adj 0 1 := by decide
  have h2 : ¬ star.Adj 0 1 := by decide
  exact h2 (he ▸ h1)

end Arche.Lessons.Next.N11Portraits.PentagonAndStar
