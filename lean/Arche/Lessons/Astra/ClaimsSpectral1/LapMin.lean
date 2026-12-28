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
  exact ⟨fun he => (order V).injective (Fin.ext (he.trans (pos_idx k h).symm)),
    fun e => e.symm ▸ pos_idx k h⟩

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
  rw [← (show Nat.card G.ConnectedComponent = Fintype.card G.ConnectedComponent from Nat.card_eq_fintype_card),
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
  rw [G.lapMatrix_mulVec_one_eq_zero ℝ, diagonal (lap G), smul_dotProduct, dotProduct_zero,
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

lemma third (hc : G.Connected) (hn : 2 < Fintype.card V) (x : V → ℝ)
    (hx : x ⬝ᵥ 1 = 0) (hu : x ⬝ᵥ x = 1) :
    eig G 2 hn + (eig G 1 (by omega) - eig G 2 hn) *
      (v (lap G) (idx 1 (by omega)) ⬝ᵥ x)^2 ≤ x ⬝ᵥ G.lapMatrix ℝ *ᵥ x := by
  let p : V := idx 1 (by omega)
  let w (i : V) := (v (lap G) i ⬝ᵥ x)^2
  have hm : ∑ i, w i = 1 := (mass (lap G) x).trans hu
  let d := eig G 1 (by omega) - eig G 2 hn
  have hi : (∑ i : V, if i = p then d*w p else 0) = d*w p := by simp
  rw [quad (lap G)]
  calc
    _ = ∑ i, (eig G 2 hn * w i + if i = p then d*w p else 0) := by
      rw [sum_add_distrib, ← mul_sum, hm, hi, mul_one]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      split_ifs with e
      · subst i
        change eig G 2 hn * w p + (eig G 1 _ - eig G 2 hn) * w p ≤ eig G 1 _ * w p
        exact le_of_eq (by ring)
      · rw [add_zero]
        by_cases hi : 2 ≤ (order V i).val
        · exact mul_le_mul_of_nonneg_right (lower G hi) (sq_nonneg _)
        have hi' : (order V i).val ≠ 1 := fun e' => e ((pos_eq (h := (by omega : 1 < Fintype.card V))).mp e')
        unfold w
        rw [(pos_eq (h := (by omega : 0 < Fintype.card V))).mp (by omega : (order V i).val = 0),
          zero_projection G hc _ x hx]
        simp

def Allowed (x y : V → ℝ) :=
  x ⬝ᵥ x = 1 ∧ y ⬝ᵥ y = 1 ∧ x ⬝ᵥ y = 0 ∧ x ⬝ᵥ 1 = 0 ∧ y ⬝ᵥ 1 = 0

/-- Divide by two because the two orientations of each edge are counted. -/
def drawing (x y : V → ℝ) : ℝ :=
  (∑ i, ∑ j, if G.Adj i j then (x i-x j)^2 + (y i-y j)^2 else 0) / 2

lemma energy (x y : V → ℝ) :
    drawing G x y = x ⬝ᵥ G.lapMatrix ℝ *ᵥ x + y ⬝ᵥ G.lapMatrix ℝ *ᵥ y := by
  rw [← toLinearMap₂'_apply', ← toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ,
    G.lapMatrix_toLinearMap₂' ℝ, ← add_div]
  unfold drawing
  simp only [← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split_ifs <;> simp

theorem shortest_lines (hc : G.Connected) (hn : 2 < Fintype.card V) :
    IsLeast {e | ∃ x y : V → ℝ, Allowed x y ∧ drawing G x y = e}
      (eig G 1 (by omega) + eig G 2 hn) := by
  let p : V := idx 1 (by omega)
  let q : V := idx 2 hn
  have hp : (order V p).val = 1 := pos_idx _ _
  have hq : (order V q).val = 2 := pos_idx _ _
  have hpq : p ≠ q := by intro e; rw [e] at hp; omega
  constructor
  · refine ⟨v (lap G) p, v (lap G) q,
      ⟨unit _ _,unit _ _,orth _ hpq,centered_mode G hc _ (by decide),
        centered_mode G hc _ (by decide)⟩,?_⟩
    rw [energy, diagonal (lap G), diagonal (lap G), dotProduct_smul, dotProduct_smul,
      unit, unit,smul_eq_mul,smul_eq_mul,mul_one,mul_one]
    rfl
  · rintro _ ⟨x,y,⟨hx,hy,ho,h1,h2⟩,rfl⟩
    rw [energy]
    have hle : eig G 1 (by omega) ≤ eig G 2 hn :=
      lower G (i := q) (by omega)
    have hb := bessel x y (v (lap G) p) hx hy (unit _ _) ho
    have h := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hle)
    unfold p at h
    linarith [third G hc hn x h1 hx, third G hc hn y h2 hy]

/-- Each crossing edge is counted at its unique endpoint in S. -/
def cut (S : Finset V) := ∑ i ∈ S, ((G.neighborFinset i).filter fun j => j ∉ S).card

lemma cut_quad (S : Finset V) :
    let x : V → ℝ := fun i => if i ∈ S then 1 else 0
    x ⬝ᵥ G.lapMatrix ℝ *ᵥ x = cut G S := by
  intro x
  unfold cut dotProduct
  push_cast
  rw [← sum_filter_of_ne (p := fun i => i ∈ S) (by
    intro i _
    contrapose
    intro hi
    simp [x,hi])]
  simp only [filter_mem_eq_inter, univ_inter]
  apply sum_congr rfl
  intro i hi
  rw [G.lapMatrix_mulVec_apply', show x i = 1 by simp [x,hi], one_mul]
  rw [← sum_boole]
  apply sum_congr rfl
  intro j _
  by_cases h : j ∈ S <;> simp [x,h]

theorem thin_place (hc : G.Connected) (S : Finset V)
    (hs : 0 < S.card) (ht : S.card < Fintype.card V) :
    eig G 1 (by omega) ≤ (cut G S : ℝ) * Fintype.card V /
      (S.card * ((Fintype.card V : ℝ) - S.card)) := by
  let x : V → ℝ := fun i => if i ∈ S then 1 else 0
  have hx : x ⬝ᵥ x = S.card := (centered S).1
  have hx' : x ⬝ᵥ 1 = S.card := (centered S).2
  have hx'' : x ⬝ᵥ G.lapMatrix ℝ *ᵥ x = cut G S := cut_quad G S
  have h1 : (1 : V → ℝ) ⬝ᵥ G.lapMatrix ℝ *ᵥ x = 0 := by
    rw [sym (lap G), G.lapMatrix_mulVec_one_eq_zero ℝ, zero_dotProduct]
  let y := (Fintype.card V : ℝ) • x - (S.card : ℝ) • (1 : V → ℝ)
  have hy : y ⬝ᵥ 1 = 0 := by
    unfold y
    rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,hx',ones]
    simp [mul_comm]
  have hN : (0:ℝ) < Fintype.card V := by exact_mod_cast hs.trans ht
  have hm : (S.card : ℝ) < Fintype.card V := by exact_mod_cast ht
  have he := second G hc (by omega) y hy
  simp only [y, mulVec_sub, mulVec_smul, G.lapMatrix_mulVec_one_eq_zero ℝ, smul_zero,
    sub_zero, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hx,hx',hx'',h1,dotProduct_comm (1 : V → ℝ) x,ones] at he
  apply (le_div_iff₀ (mul_pos (by positivity) (sub_pos.mpr hm))).mpr
  apply le_of_mul_le_mul_left _ hN
  linarith

end
end Arche.Lessons.Astra.ClaimsSpectral1.LapMin
