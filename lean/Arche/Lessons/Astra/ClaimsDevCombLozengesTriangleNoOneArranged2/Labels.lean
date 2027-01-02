import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Shared
import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Concentration

/-! Label a lozenge by its unique up triangle, and that triangle by the
lower end of its vertical side. This counts one lozenge at each label. -/

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Labels

open Arche.Lessons.Tilings.Lozenges Arche.Lessons.Tilings.Lozenges.Tri
open Shared Concentration Filter Finset
open scoped Classical Topology

noncomputable section

abbrev Hex (n : ℕ) := Tiling n n n
abbrev Tag := ℕ × ℤ
abbrev Point := ℝ × ℝ
abbrev Windows := ℕ → Finset Tag

def face (n : ℕ) (p : Tag) : Tri := up (p.1 - (n : ℤ)) (p.2 - p.1 + n)
def valid (n : ℕ) (p : Tag) : Prop := Inside n n n (face n p)
def position (n : ℕ) (p : Tag) : Point := ((p.1 : ℝ) / n,(p.2 : ℝ) / n)

def upright (n : ℕ) (p : Tag) (T : Hex n) : ℝ :=
  if lozB (p.1 - (n : ℤ)) (p.2 - p.1 + n) ∈ T.val then 1 else 0

def chance (n : ℕ) (p : Tag) : ℝ := avg (upright n p)

def admissible (W : Windows) : Prop :=
  ∀ᶠ n in atTop, (W n).Nonempty ∧ ∀ p ∈ W n, valid n p

def withinPatch (W : Windows) (P : Point) (δ : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ p ∈ W n, dist (position n p) P < δ

def focuses (W : Windows) (P : Point) : Prop :=
  ∀ δ : ℝ, 0 < δ → withinPatch W P δ

/-- Average number of labels per occupied column tends to infinity. -/
def deep (W : Windows) : Prop :=
  Tendsto (fun n => ((lines (W n)).card : ℝ) / (W n).card) atTop (𝓝 0)

/-- At any approaching unit segment the one-site probability tends to r. -/
def localChance (P : Point) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ n in atTop, ∀ p, valid n p → dist (position n p) P < δ → |chance n p - r| < ε

/-- The probability statement for every nonempty choice of labels in
one fixed neighborhood, even if the labels depend on n. -/
def frozen (P : Point) (r : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ W, admissible W → withinPatch W P δ → typical Hex W upright r

/-- Distances from two opposite sides, without choosing which is first.
The perpendicular distances are in metres for a width of 24 metres. -/
def pair (s a b : ℝ) : Prop :=
  (12*s = a ∧ 12*(2-s) = b) ∨ (12*s = b ∧ 12*(2-s) = a)

def distances (P : Point) (a b c d e f : ℝ) : Prop :=
  pair P.1 a b ∧ ((pair P.2 c d ∧ pair (1+P.2-P.1) e f) ∨
    (pair P.2 e f ∧ pair (1+P.2-P.1) c d))

def vertex : Fin 6 → Point := ![(0,0),(0,1),(1,2),(2,2),(2,1),(1,0)]

def fraction (i : Fin 6) : ℝ := if i = 2 ∨ i = 5 then 1 else 0

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Labels
