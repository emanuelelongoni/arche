import Arche.Lessons.Next.N1Factoring.Meeting

namespace Arche.Lessons.Astra.ClaimsDevRingRootsResultantNobodyFindsThem1.Matrix

open Polynomial Arche.Lessons.Next.N1Factoring.Meeting

/-- Columns are the images of the two descending lists of powers,
rows are read from degree m+n−1 down to degree zero. -/
theorem criterion {K : Type*} [Field K] (f g : K[X]) {m n : ℕ}
    (hf : f.natDegree = m) (hg : g.natDegree = n) (hm : 0 < m) (hn : 0 < n) :
    (matrix f g m n).det = 0 ↔ ∃ h : K[X], 0 < h.natDegree ∧ h ∣ f ∧ h ∣ g := by
  rw [det_eq hf.le hg.le]
  exact Arche.Lessons.PolynomialRoots.Resultant.commonFactor f g hf hg hm hn

end Arche.Lessons.Astra.ClaimsDevRingRootsResultantNobodyFindsThem1.Matrix
