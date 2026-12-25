import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-!
# The line modulo the rational numbers

Certifies `top.built.false-hausdorff-quotient.witness`.
-/

namespace Arche.Lessons.First.W4Topology.RationalShifts

open Set Topology

/-- `x ∼ x'` if `x - x'` is rational. -/
def rel : Setoid ℝ where
  r x x' := ∃ r : ℚ, x - x' = r
  iseqv :=
    { refl := fun x => ⟨0, by simp⟩
      symm := fun {x y} ⟨r, hr⟩ => ⟨-r, by push_cast; linarith⟩
      trans := fun {x y z} ⟨r, hr⟩ ⟨s, hs⟩ => ⟨r + s, by push_cast; linarith⟩ }

/-- The line modulo the rational numbers, with the quotient topology. -/
abbrev Y : Type := Quotient rel

/-- The quotient map. -/
def q (x : ℝ) : Y := Quotient.mk rel x

lemma q_eq_iff (x x' : ℝ) : q x = q x' ↔ ∃ r : ℚ, x - x' = r := Quotient.eq (r := rel)

lemma isQuotientMap_q : IsQuotientMap q := isQuotientMap_quotient_mk'

/-- The classes are the orbits of the shifts by rational numbers. -/
lemma q_eq_iff_shift (x x' : ℝ) : q x' = q x ↔ ∃ r : ℚ, x' = x + r := by
  rw [q_eq_iff]
  exact exists_congr fun r => sub_eq_iff_eq_add'

/-- There are at least two classes. -/
lemma two_classes : q √2 ≠ q 0 := by
  rw [Ne, q_eq_iff]
  rintro ⟨r, hr⟩
  exact irrational_sqrt_two ⟨r, by linarith⟩

/-- An open set that is not empty meets every class. -/
lemma meets {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) (x : ℝ) : ∃ r : ℚ, x + r ∈ U := by
  obtain ⟨c, hc⟩ := hne
  obtain ⟨a, b, ⟨hac, hcb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hU.mem_nhds hc)
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show a - x < b - x by linarith)
  exact ⟨r, hab ⟨by linarith, by linarith⟩⟩

/-- An open set of classes that is not empty is everything. -/
lemma open_eq_univ {V : Set Y} (hV : IsOpen V) (hne : V.Nonempty) : V = univ := by
  have ho : IsOpen (q ⁻¹' V) := isQuotientMap_q.isOpen_preimage.2 hV
  have hn : (q ⁻¹' V).Nonempty := hne.preimage isQuotientMap_q.surjective
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨x, rfl⟩ := isQuotientMap_q.surjective y
  obtain ⟨r, hr⟩ := meets ho hn x
  have e : q (x + r) = q x := (q_eq_iff_shift x _).2 ⟨r, rfl⟩
  exact e ▸ hr

/-- The open sets of `Y` are `∅` and `Y`. -/
lemma isOpen_iff (V : Set Y) : IsOpen V ↔ V = ∅ ∨ V = univ := by
  constructor
  · intro hV
    exact V.eq_empty_or_nonempty.imp_right (open_eq_univ hV)
  · rintro (rfl | rfl)
    exacts [isOpen_empty, isOpen_univ]

/-- No two points of `Y` have disjoint open sets around them. -/
lemma not_separated (y y' : Y) :
    ¬ ∃ V V' : Set Y, IsOpen V ∧ IsOpen V' ∧ y ∈ V ∧ y' ∈ V' ∧ Disjoint V V' := by
  rintro ⟨V, V', hV, hV', hy, hy', hd⟩
  rw [open_eq_univ hV ⟨y, hy⟩] at hd
  exact disjoint_left.1 hd (mem_univ y') hy'

/-- Where the argument breaks: the images of two open sets that are not empty always meet, also if
the two sets are disjoint. -/
lemma images_meet {U U' : Set ℝ} (hU : U.Nonempty) (hU' : IsOpen U') (hne : U'.Nonempty) :
    (q '' U ∩ q '' U').Nonempty := by
  obtain ⟨x, hx⟩ := hU
  obtain ⟨r, hr⟩ := meets hU' hne x
  exact ⟨q x, ⟨x, hx, rfl⟩, x + r, hr, (q_eq_iff_shift x _).2 ⟨r, rfl⟩⟩

/-- Certifies `top.built.false-hausdorff-quotient.witness`: the claim is false. -/
theorem false_hausdorff_quotient :
    ¬ ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (q : X → Y),
      T2Space X → IsQuotientMap q → T2Space Y := by
  intro H
  have hR : T2Space ℝ := OrderClosedTopology.to_t2Space
  have := H ℝ Y q hR isQuotientMap_q
  obtain ⟨V, V', h⟩ := t2_separation two_classes
  exact not_separated _ _ ⟨V, V', h⟩

end Arche.Lessons.First.W4Topology.RationalShifts
