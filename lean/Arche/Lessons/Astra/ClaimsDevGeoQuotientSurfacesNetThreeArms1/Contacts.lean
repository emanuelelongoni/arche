import Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms1.Middle

namespace Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms1.Contacts
noncomputable section

/-- Order on the r-th line from the free end. -/
def v (d : ℝ) (n e r : ℕ) := (e : ℝ) + r * (d - 2*e)/(2*n)

/-- Contact multiplicity as the balance defect, for the supplied resolution data.
The pole equation and degree formula are inputs from the orbit count. -/
theorem certificate {k : ℕ} (_hk : 2 ≤ k) (N : ℕ) (n m : Fin k → ℕ)
    (hN : 1 ≤ N) (hn : ∀ i, 2 ≤ n i)
    (poles : (∑ i, 1 / (n i : ℝ)) = (k : ℝ) - 2 + 2 / N)
    (d : ℝ) (hd : d = ∑ i, (m i : ℝ) * N / (n i : ℝ)) :
    (∀ i, v d (n i) (m i) (n i) = d/2) ∧
    (∀ i, 2 * v d (n i) (m i) 1 - v d (n i) (m i) 2 = m i) ∧
    (∀ i, 0 < 2 * v d (n i) (m i) 1 - v d (n i) (m i) 2 ↔ 0 < m i) ∧
    (∀ i r, 2 ≤ r → r < n i → 2 * v d (n i) (m i) r =
      v d (n i) (m i) (r-1) + v d (n i) (m i) (r+1)) ∧
    2 * (d/2) = ∑ i, v d (n i) (m i) (n i - 1) := by
  have ends (i : Fin k) : 2 * v d (n i) (m i) 1 - v d (n i) (m i) 2 = m i := by
    unfold v; push_cast; ring
  refine ⟨?_, ends, ?_, ?_, ?_⟩
  · intro i
    have := hn i
    unfold v; field_simp; ring
  · intro i; rw [ends]; exact_mod_cast Iff.rfl
  · intro i r hr _
    unfold v
    rw [Nat.cast_sub (by omega : 1 ≤ r)]
    push_cast
    ring
  · calc
      _ = d := by ring
      _ = _ := by
        refine (Middle.balance N n (fun i => (m i : ℝ)) hN hn poles d hd).symm.trans ?_
        apply Finset.sum_congr rfl
        intro i _
        have := hn i
        unfold v
        rw [Nat.cast_sub (by omega : 1 ≤ n i)]
        push_cast
        field_simp
        ring
end
end Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms1.Contacts
