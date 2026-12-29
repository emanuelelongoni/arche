import Arche.Lessons.Astra.GrpCrystalPatterns1.Rectangles

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Gluing
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Marks Papers Rectangles

variable {t : Bool} {x y : block t}

lemma edge (h : sides x y) : point x = point y :=
  Quotient.sound (Relation.EqvGen.rel _ _ h)

lemma small {a b : ℝ} {i : ℤ} (h : b-a = i) (lo : -(1:ℝ) ≤ b-a) (hi : b-a ≤ 1) :
    b-a = -1 ∨ b-a = 0 ∨ b-a = 1 := by
  rw [h] at lo hi ⊢
  have p : -1 ≤ i := by exact_mod_cast lo
  have q : i ≤ 1 := by exact_mod_cast hi
  interval_cases i <;> norm_num

lemma vertical (r : x.val.re = y.val.re) {j : ℤ} (w : y.val.im-x.val.im = j) :
    point x = point y := by
  obtain ⟨_,_,a,b⟩ := x.2
  obtain ⟨_,_,c,d⟩ := y.2
  rcases small w (by linarith) (by linarith) with e|e|e
  · exact (edge (.inl ⟨r.symm,by linarith,by linarith⟩)).symm
  · exact congrArg point (Subtype.ext (Complex.ext r (by linarith)))
  · exact edge (.inl ⟨r,by linarith,by linarith⟩)

lemma across (l : x.val.re = 0) (r : y.val.re = width t)
    {j : ℤ} (w : y.val.im - flipY t x.val.im = j) : point x = point y := by
  have m : (⟨width t,flipY t x.val.im⟩ : ℂ) ∈ block t := by
    refine ⟨(width_pos _).le,le_rfl,?_⟩
    obtain ⟨_,_,a,b⟩ := x.2
    change -((1:ℝ)/2) ≤ flipY t x.val.im ∧ flipY t x.val.im ≤ 1/2
    cases t <;> norm_num [flipY] <;> constructor <;> linarith
  let z : block t := ⟨_,m⟩
  exact (edge (x := x) (y := z) (.inr ⟨l,rfl,rfl⟩)).trans
    (vertical (x := z) (y := y) r.symm w)

lemma horizontal {i j : ℤ} (w : y.val.re - x.val.re = i)
    (u : y.val.im - x.val.im = j) : point x = point y := by
  obtain ⟨a,b,_⟩ := x.2
  obtain ⟨c,d,_⟩ := y.2
  have v := width_le t
  rcases small w (by linarith) (by linarith) with e|e|e
  · cases t
    · symm; apply across (j := -j) (by linarith) (by linarith)
      rw [Int.cast_neg,← u,neg_sub]; rfl
    · norm_num [width] at b d; linarith
  · exact vertical (by linarith) u
  · cases t
    · exact across (by linarith) (by linarith) u
    · norm_num [width] at b d; linarith

lemma twisted {x y : block true} {i j : ℤ} (w : y.val.re - x.val.re = 1/2+i)
    (u : y.val.im + x.val.im = j) : point x = point y := by
  obtain ⟨a,b,_⟩ := x.2
  obtain ⟨c,d,_⟩ := y.2
  norm_num [width] at b d
  have p : -1 ≤ i := by exact_mod_cast (show (-1:ℝ) ≤ i by linarith)
  have q : i ≤ 0 := by exact_mod_cast (show (i:ℝ) ≤ 0 by linarith)
  interval_cases i <;> norm_num at w
  · symm
    apply across (j := j) (by linarith) (by norm_num [width]; linarith)
    simp [flipY]
    linarith
  · apply across (j := j) (by linarith) (by norm_num [width]; linarith)
    simp [flipY,u]

lemma exact_identifications (h : fold (plane t) x.1 = fold (plane t) y.1) :
    point x = point y := by
  rcases coords h with ⟨i,j,a,b⟩|⟨rfl,i,j,a,b⟩
  · exact horizontal a b
  · exact twisted a b

lemma inj (t : Bool) : Function.Injective (project t) := by
  intro u v
  induction u using Quotient.inductionOn
  induction v using Quotient.inductionOn
  exact exact_identifications

/-- The compact rectangle modulo precisely the indicated edges,
with its quotient topology, maps homeomorphically to the orbit space. -/
theorem shape (t : Bool) : Nonempty (Paper (plane t) ≃ₜ Rectangles.Model t) := by
  have : CompactSpace (block t) := isCompact_iff_compactSpace.mp (compact t)
  have : T2Space (Paper (plane t)) := separated (crystal_plane t)
  let e := Equiv.ofBijective (project t) ⟨inj t,onto t⟩
  have hc : Continuous e := cont t
  exact ⟨hc.homeoOfEquivCompactToT2.symm⟩

end Arche.Lessons.Astra.GrpCrystalPatterns1.Gluing
