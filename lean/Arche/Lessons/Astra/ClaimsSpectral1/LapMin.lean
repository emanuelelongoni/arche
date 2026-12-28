import Arche.Lessons.Astra.ClaimsSpectral1.Lap

namespace Arche.Lessons.Astra.ClaimsSpectral1.LapMin
open Matrix SimpleGraph Finset Lap
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Positions in increasing order, starting at zero. -/
def order (V : Type*) [Fintype V] : V ≃ Fin (Fintype.card V) :=
  (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.trans Fin.revPerm

def idx (k : ℕ) (h : k < Fintype.card V) := (order V).symm ⟨k,h⟩
def eig (k : ℕ) (h : k < Fintype.card V) := (lap G).eigenvalues (idx k h)

omit [DecidableEq V] in
lemma pos_idx (k : ℕ) (h : k < Fintype.card V) : (order V (idx k h)).val = k := by
  simp [idx]

omit [DecidableEq V] in
lemma pos_eq {k : ℕ} {h : k < Fintype.card V} {i : V} :
    (order V i).val = k ↔ i = idx k h := by
  rw [← pos_idx k h]
  exact ⟨fun he => (order V).injective (Fin.ext he), fun e => congrArg _ (congrArg _ e)⟩

lemma lower {k : ℕ} {h : k < Fintype.card V} {i : V} (hi : k ≤ (order V i).val) :
    eig G k h ≤ (lap G).eigenvalues i := by
  have hl : order V (idx k h) ≤ order V i := by
    rw [Fin.le_def,pos_idx]
    exact hi
  apply (lap G).eigenvalues₀_antitone
  exact Fin.rev_le_rev.mp hl

lemma zero_iff (hc : G.Connected) (hn : 0 < Fintype.card V) (i : V) :
    (lap G).eigenvalues i = 0 ↔ i = idx 0 hn := by
  have he := pieces G
  rw [← Nat.card_eq_fintype_card G.ConnectedComponent,
    (SimpleGraph.card_connectedComponent_eq_one_iff).mpr hc] at he
  obtain ⟨z,hz⟩ := Fintype.card_eq_one_iff.mp he
  have h0 : (lap G).eigenvalues (idx 0 hn) = 0 :=
    le_antisymm ((lower G (h := hn) (i := z.val) (Nat.zero_le _)).trans_eq z.property)
      ((G.posSemidef_lapMatrix ℝ).eigenvalues_nonneg _)
  refine ⟨fun hi => ?_, fun e => e.symm ▸ h0⟩
  exact congrArg Subtype.val ((hz ⟨i,hi⟩).trans (hz ⟨idx 0 hn,h0⟩).symm)

lemma zero_projection (hc : G.Connected) (hn : 0 < Fintype.card V) (x : V → ℝ)
    (hx : x ⬝ᵥ 1 = 0) : v (lap G) (idx 0 hn) ⬝ᵥ x = 0 := by
  let z := idx 0 hn
  have h : G.lapMatrix ℝ *ᵥ v (lap G) z = 0 := by
    rw [diagonal (lap G), (zero_iff G hc hn z).mpr rfl, zero_smul]
  have he : v (lap G) z = v (lap G) z z • (1 : V → ℝ) := by
    funext i
    simpa using (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp h) i z (hc.preconnected i z)
  change v (lap G) z ⬝ᵥ x = 0
  rw [he,smul_dotProduct,dotProduct_comm,hx,smul_zero]

lemma centered_mode (hc : G.Connected) {k : ℕ} (hk : k < Fintype.card V) (hk' : 0 < k) :
    v (lap G) (idx k hk) ⬝ᵥ 1 = 0 := by
  have hn : (lap G).eigenvalues (idx k hk) ≠ 0 := by
    rw [Ne, zero_iff G hc (by omega), ← pos_eq, pos_idx]
    exact hk'.ne'
  have he := sym (lap G) (v (lap G) (idx k hk)) 1
  rw [G.lapMatrix_mulVec_one_eq_zero, diagonal (lap G), smul_dotProduct, dotProduct_zero,
    smul_eq_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hn

lemma second (hc : G.Connected) (hn : 1 < Fintype.card V) (x : V → ℝ)
    (hx : x ⬝ᵥ 1 = 0) : eig G 1 hn * (x ⬝ᵥ x) ≤ x ⬝ᵥ G.lapMatrix ℝ *ᵥ x := by
  rw [quad (lap G), ← mass (lap G), mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : 1 ≤ (order V i).val
  · exact mul_le_mul_of_nonneg_right (lower G hi) (sq_nonneg _)
  · rw [(pos_eq (h := (by omega : 0 < Fintype.card V))).mp (by omega : (order V i).val = 0),
      zero_projection G hc _ x hx]
    simp

#check Fin.rev_le_rev
#check SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable
#check SimpleGraph.card_connectedComponent_eq_one_iff
#check Matrix.toLinearMap₂'_apply'
