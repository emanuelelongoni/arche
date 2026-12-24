import Mathlib
import Arche.Lessons.Geometric.MilnorSchwarz

namespace Arche.Lessons.Geometric.FiniteIndex
open Generators (finiteBall)
open MilnorSchwarz (Chains QI orbitQI)

variable {G I J : Type} [Group G]

/-- grp.geometric.finite-index.proof -/
theorem inclusion (S : Group.Generators G I) [Finite I]
    (H : Subgroup G) [H.FiniteIndex] :
    Group.FG H ∧ ∀ {J : Type} [Finite J] (T : Group.Generators H J),
      ∃ C : ℝ, 1 ≤ C ∧ (∀ g h : H,
        (T.wordLength (g⁻¹*h) : ℝ) / C - C ≤ S.wordLength ((g:G)⁻¹*h) ∧
        (S.wordLength ((g:G)⁻¹*h) : ℝ) ≤ C * T.wordLength (g⁻¹*h) + C) ∧
        ∀ x : G, ∃ h : H, (S.wordLength (x⁻¹*h) : ℝ) ≤ C := by
  let := S.normedGroup
  have d (x y : G) : dist x y = (S.wordLength (x⁻¹*y) : ℝ) := by
    rw [dist_eq_norm_inv_mul]
    rfl
  have iso (h : H) (x y : G) : dist (h • x) (h • y) = dist x y := by
    change dist ((h:G)*x) ((h:G)*y) = _
    simp [d,mul_assoc]
  have chains : Chains (X := G) := by
    intro x y
    obtain ⟨w,hw,he⟩ := S.exists_isGeodesic (x⁻¹*y)
    refine ⟨w.length,fun i => x * S.wordProd (w.take i),by simp,by simp [he],?_,?_⟩
    · intro i hi
      dsimp only
      have piece : w.take (i+1) = w.take i ++ (w.drop i).take 1 := by
        rw [List.take_drop]
        simpa [List.take_take] using (List.take_append_drop i (w.take (i+1))).symm
      rw [piece,S.wordProd_append,← mul_assoc,d,inv_mul_cancel_left]
      exact_mod_cast (S.wordLength_wordProd_le _).trans (List.length_take_le _ _)
    · rw [d,← he,hw.eq]
      linarith
  -- Invert representatives of left cosets to cover by right cosets.
  obtain ⟨R,hR⟩ := (Set.finite_range fun q : G ⧸ H => S.wordLength q.out⁻¹).bddAbove
  have dense (x : G) : ∃ h : H, dist x (h • (1:G)) ≤ (R:ℝ) := by
    let q : G ⧸ H := ↑x⁻¹
    have mem : x * q.out ∈ H := by
      have eq : (↑x⁻¹ : G ⧸ H) = ↑q.out := (Quotient.out_eq q).symm
      simpa using QuotientGroup.eq.mp eq
    refine ⟨⟨_,mem⟩,?_⟩
    change dist x (x * q.out * 1) ≤ _
    rw [d,mul_one,inv_mul_cancel_left]
    exact Nat.cast_le.mpr (by simpa using (show S.wordLength q.out⁻¹ ≤ R from hR ⟨q,rfl⟩))
  have proper (r : ℝ) : {h : H | dist (1:G) (h • (1:G)) ≤ r}.Finite := by
    apply ((finiteBall S ⌈r⌉₊).preimage ((Subtype.val_injective (p := fun g => g ∈ H)).injOn)).subset
    intro h hh
    change dist 1 ((h:G)*1) ≤ r at hh
    simp [d] at hh
    exact Nat.cast_le (α := ℝ) |>.mp (hh.trans (Nat.le_ceil r))
  obtain ⟨fg,hq⟩ := orbitQI 1 iso chains R (by positivity) dense proper
  refine ⟨fg,?_⟩
  intro J inst T
  have e (h : H) : h • (1:G) = (h:G) := mul_one _
  simpa only [QI,e,d,Subtype.coe_mk] using hq T

end Arche.Lessons.Geometric.FiniteIndex
