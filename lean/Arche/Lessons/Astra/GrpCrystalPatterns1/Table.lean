import Arche.Lessons.Astra.GrpCrystalPatterns1.Parity

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Table
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Marks Bundles Point Rows Negative Flip Peaks Lattices Residues Catalogue Models Crossings
open Arche.Lessons.Astra.GrpCrystalPatterns1.Positive Arche.Lessons.Astra.GrpCrystalPatterns1.Parallel Arche.Lessons.Astra.GrpCrystalPatterns1.Distribution

theorem borders (r : Row) : Nat.card (Border r.group) = RowBorders r := by
  cases r
  · exact two_axes .twoSq
  · exact pmg_border
  · exact no_lift Twos.neither
  · exact two_axes .twoCe
  · exact Crossings.higher .p3m1 (by decide) 3 (by decide)
  · exact Crossings.higher .p31m (by decide) 3 (by decide)
  · exact Crossings.higher .p4m (by decide) 4 (by decide)
  · exact Crossings.higher .p4g (by decide) 2 (by decide)
  · exact Crossings.higher .p6m (by decide) 6 (by decide)

lemma build {Γ : Group2} {l t : List ℕ} {k : ℕ} (a : ∀ j,
    (Classes Γ j False).ncard = l.count j ∧ (Classes Γ j True).ncard = t.count j)
    (b : Nat.card (Border Γ) = k) : marks Γ = lists l t k := by
  unfold marks lists
  rw [funext fun j => (a j).1,funext fun j => (a j).2,b]

lemma positive (r : Direct) : marks (Kind.pos r).group = table (.pos r) := by
  apply build (l := orders r.n) (t := []) (k := 0)
  · exact direct_only (fits r)
  apply disconnected
  intro a
  have p : dt (lin a.1) = 1 := base_sign (fits r) a.2.1
  linarith [a.2.2.1]

theorem compute (k : Kind) : marks k.group = table k := by
  cases k with
  | pos r => exact positive r
  | pm =>
    apply build (l := []) (t := []) _ Parity.pm_border
    rw [pm_eq]
    exact no_centres (kappa_zero (.plain .square))
  | pg =>
    apply build (l := []) (t := []) _ pg_border
    rw [pg_eq]
    exact no_centres glide
  | cm =>
    apply build (l := []) (t := []) _ cm_border
    rw [cm_eq]
    exact no_centres (kappa_zero (.plain .centred))
  | mixed r => exact build (Lists.mixed r) (borders r)

def sample (d : Data) : List ℕ :=
  [d.free 2,d.free 3,d.free 4,d.free 6,d.corners 2,d.corners 3,d.corners 4,d.corners 6,d.borders]

def p1 := Kind.pos .p1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1400000 in
theorem compare_rows : ∀ s t : Kind, sample (table s) = sample (table t) →
    s = t ∨ (s = p1 ∧ t = .pg) ∨ (s = .pg ∧ t = p1) := by
  decide

end Arche.Lessons.Astra.GrpCrystalPatterns1.Table
