import Mathlib

open PeriodPair Filter
open scoped Topology
noncomputable section
namespace Arche.Lessons.Elliptic.Curve

variable (L : PeriodPair)

def affine (x y : ℂ) := y^2 = 4*x^3 - L.g₂*x - L.g₃

open Classical in
def point (z : ℂ) : Option (ℂ × ℂ) :=
  if z ∈ L.lattice then none else some (℘[L] z, ℘'[L] z)

/-- ana.elliptic.curve.proof, well-definedness including the point at infinity. -/
theorem periodic (z : ℂ) (l : L.lattice) : point L (z+l) = point L z := by
  have he : z + l.val ∈ L.lattice ↔ z ∈ L.lattice :=
    ⟨fun h => by simpa using L.lattice.sub_mem h l.property,
     fun h => L.lattice.add_mem h l.property⟩
  simp only [point, L.weierstrassP_add_coe, L.derivWeierstrassP_add_coe]
  split_ifs <;> first | rfl | solve_by_elim [he.mp, he.mpr]

/-- ana.elliptic.curve.proof, exact description of the affine image by
the first-coordinate range and the cubic, using the choice of sign. -/
theorem image (x y : ℂ) :
    (∃ z, point L z = some (x,y)) ↔
    affine L x y ∧ ∃ z, z ∉ L.lattice ∧ ℘[L] z = x := by
  constructor
  · rintro ⟨z,h⟩
    by_cases hz : z ∈ L.lattice
    · simp [point,hz] at h
    simp [point,hz] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨L.derivWeierstrassP_sq z hz, z, hz, rfl⟩
  · rintro ⟨he,z,hz,rfl⟩
    have hs : ℘'[L] z ^ 2 = y^2 := (L.derivWeierstrassP_sq z hz).trans (Eq.symm he)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
    · exact ⟨z, by simp [point,hz,h]⟩
    · have hn : -z ∉ L.lattice := fun h' => hz (by simpa using L.lattice.neg_mem h')
      exact ⟨-z, by simp [point,hn,L.weierstrassP_neg,L.derivWeierstrassP_neg,h]⟩

/-- ana.elliptic.curve.proof, when opposite parameters coincide in the image. -/
theorem opposite (z : ℂ) (hz : z ∉ L.lattice) :
    point L z = point L (-z) ↔ ℘'[L] z = 0 := by
  have hn : -z ∉ L.lattice := fun h => hz (by simpa using L.lattice.neg_mem h)
  simp [point,hz,hn,L.weierstrassP_neg,L.derivWeierstrassP_neg,CharZero.eq_neg_self_iff]

/-- ana.elliptic.curve.proof, opposite half periods represent one class. -/
theorem half (z : ℂ) (hz : z ∉ L.lattice) (h : z+z ∈ L.lattice) :
    ℘'[L] z = 0 := by
  apply (opposite L z hz).mp
  have hp := periodic L (-z) ⟨_, h⟩
  change point L (-z + (z+z)) = _ at hp
  rwa [neg_add_cancel_left] at hp

/-- ana.elliptic.curve.proof, step 2, the sum condition excludes an
opposite pair and identifies the third class, preserving line incidence. -/
theorem thirdClass (u v w : ℂ) (hw : w ∉ L.lattice) (h : u+v+w ∈ L.lattice) :
    u+v ∉ L.lattice ∧ ∀ A B : ℂ,
    (℘'[L] w = A * ℘[L] w + B ↔ ℘'[L] (-u-v) = A * ℘[L] (-u-v) + B) := by
  constructor
  · intro he
    exact hw (by simpa using L.lattice.sub_mem h he)
  · intro A B
    let l : L.lattice := ⟨_,h⟩
    have he : -u-v + l.val = w := by change -u-v+(u+v+w) = w; ring
    rw [← he, L.weierstrassP_add_coe, L.derivWeierstrassP_add_coe]

end Arche.Lessons.Elliptic.Curve
