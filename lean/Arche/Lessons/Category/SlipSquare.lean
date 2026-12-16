import Arche.Lessons.Category.RoundTrips
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Types.Basic

/-! M015. The same reader as in M013, now in the category of types.
Composition in Lean is in travel order. On the study page it is right to left. -/
namespace Arche.SlipSquare
open CategoryTheory Opposite

def reader : (ℤ × ℤ) ⟶ ℤ := TypeCat.ofHom RoundTrips.readSlip
def flipSign : ℤ ⟶ ℤ := TypeCat.ofHom fun t => -t
def exchange : (ℤ × ℤ) ⟶ (ℤ × ℤ) := TypeCat.ofHom Prod.swap
def diagonal : (ℤ × ℤ) ⟶ ℤ := TypeCat.ofHom fun p => p.1 - p.2

theorem paths : reader (4, 7) = 3 ∧ flipSign 3 = -3 ∧ exchange (4, 7) = (7, 4) ∧
    reader (7, 4) = -3 ∧ reader ≫ flipSign = diagonal ∧ exchange ≫ reader = diagonal ∧
    reader ≫ flipSign = exchange ≫ reader := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  have across : reader ≫ flipSign = diagonal := by
    apply TypeCat.homEquiv.injective
    funext p
    exact neg_sub p.2 p.1
  have down : exchange ≫ reader = diagonal := by
    apply TypeCat.homEquiv.injective
    funext p
    exact Eq.refl (p.1 - p.2)
  exact ⟨across, down, across.trans down.symm⟩

theorem idleFails : (reader ≫ 𝟙 ℤ) (4, 7) = 3 ∧ (exchange ≫ reader) (4, 7) = -3 ∧
    reader ≫ 𝟙 ℤ ≠ exchange ≫ reader := by
  refine ⟨rfl, rfl, ?_⟩
  intro eq
  exact (by decide : (3 : ℤ) ≠ -3) (types_congr_hom eq (4, 7))

/-- Re-express each reversed composite as the opposite of the old one. -/
theorem reversed : flipSign.op ≫ reader.op = diagonal.op ∧
    reader.op ≫ exchange.op = diagonal.op ∧
    flipSign.op ≫ reader.op = reader.op ≫ exchange.op := by
  obtain ⟨_, _, _, _, across, down, _⟩ := paths
  have up : flipSign.op ≫ reader.op = diagonal.op := by rw [← op_comp, across]
  have left : reader.op ≫ exchange.op = diagonal.op := by rw [← op_comp, down]
  exact ⟨up, left, up.trans left.symm⟩

theorem collision : reader (4, 7) = 3 ∧ reader (3, 6) = 3 ∧
    ¬ ∃ t : ℤ ⟶ (ℤ × ℤ), reader ≫ t = 𝟙 (ℤ × ℤ) := by
  refine ⟨rfl, rfl, ?_⟩
  rintro ⟨t, h⟩
  have one : t 3 = (4, 7) := types_congr_hom h (4, 7)
  have two : t 3 = (3, 6) := types_congr_hom h (3, 6)
  exact (by decide : (4 : ℤ) ≠ 3) (congrArg Prod.fst (one.symm.trans two))

/-- Keep the targets, keep the sources, finally turn the first triangles around. -/
theorem triangles :
    (∃ j : Over.mk diagonal ⟶ Over.mk flipSign, j.left = reader) ∧
    (∃ j : Over.mk diagonal ⟶ Over.mk reader, j.left = exchange) ∧
    (∃ j : Under.mk reader ⟶ Under.mk diagonal, j.right = flipSign) ∧
    (∃ j : Under.mk exchange ⟶ Under.mk diagonal, j.right = reader) ∧
    (∃ j : Under.mk flipSign.op ⟶ Under.mk diagonal.op, j.right = reader.op) ∧
    (∃ j : Under.mk reader.op ⟶ Under.mk diagonal.op, j.right = exchange.op) := by
  obtain ⟨_, _, _, _, across, down, _⟩ := paths
  obtain ⟨up, left, _⟩ := reversed
  exact ⟨⟨Over.homMk reader across, rfl⟩, ⟨Over.homMk exchange down, rfl⟩,
    ⟨Under.homMk flipSign across, rfl⟩, ⟨Under.homMk reader down, rfl⟩,
    ⟨Under.homMk reader.op up, rfl⟩, ⟨Under.homMk exchange.op left, rfl⟩⟩

universe u v
variable {C : Type u} [Category.{v} C] {X : C}

/-- Build the arrow with adapter f, then force an arbitrary adapter to be f. -/
theorem terminalIdentity (f : Over X) :
    ∃ j : f ⟶ Over.mk (𝟙 X), j.left = f.hom ∧ ∀ k, k = j := by
  refine ⟨Over.homMk f.hom (Category.comp_id f.hom), rfl, ?_⟩
  intro k
  apply Over.OverMorphism.ext
  exact (Category.comp_id k.left).symm.trans (Over.w k)

/-- Reverse the roles of source and target. The identity now comes first. -/
theorem initialIdentity (f : Under X) :
    ∃ j : Under.mk (𝟙 X) ⟶ f, j.right = f.hom ∧ ∀ k, k = j := by
  refine ⟨Under.homMk f.hom (Category.id_comp f.hom), rfl, ?_⟩
  intro k
  apply Under.UnderMorphism.ext
  exact (Category.id_comp k.right).symm.trans (Under.w k)

/-- Keep the slice fixed and reverse just the proposed universal arrow. -/
theorem writers : ∃ a b : Over.mk (𝟙 ℤ) ⟶ Over.mk reader,
    (∀ t : ℤ, a.left t = ((0, t) : ℤ × ℤ)) ∧
    (∀ t : ℤ, b.left t = ((1, t + 1) : ℤ × ℤ)) ∧ a ≠ b := by
  let first : ℤ ⟶ (ℤ × ℤ) := TypeCat.ofHom fun t => (0, t)
  let second : ℤ ⟶ (ℤ × ℤ) := TypeCat.ofHom fun t => (1, t + 1)
  have readFirst : first ≫ reader = 𝟙 ℤ := by
    apply TypeCat.homEquiv.injective
    funext t
    exact sub_zero t
  have readSecond : second ≫ reader = 𝟙 ℤ := by
    apply TypeCat.homEquiv.injective
    funext t
    exact add_sub_cancel_right t 1
  refine ⟨Over.homMk first readFirst, Over.homMk second readSecond, fun _ => rfl, fun _ => rfl, ?_⟩
  intro eq
  have atZero : ((0, 0) : ℤ × ℤ) = (1, 1) := types_congr_hom (congrArg Over.Hom.left eq) (0 : ℤ)
  exact (by decide : ((0, 0) : ℤ × ℤ) ≠ (1, 1)) atZero

end Arche.SlipSquare
