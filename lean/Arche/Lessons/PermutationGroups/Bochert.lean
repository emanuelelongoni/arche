import Arche.Lessons.PermutationGroups.Jordan
import Arche.Lessons.PermutationGroups.Bases

/-! Bochert's bound: a primitive group without `Alt(X)` has a small base and a large index. -/

namespace Arche.Lessons.PermutationGroups.Bochert

open MulAction Equiv Equiv.Perm Arche.Lessons.PermutationGroups.Defs
open Arche.Lessons.PermutationGroups.Jordan

variable {X : Type*} [DecidableEq X]

omit [DecidableEq X] in
lemma mul_inv_apply (k : Perm X) (y : X) : k (k⁻¹ y) = y := k.apply_symm_apply y

omit [DecidableEq X] in
lemma inv_mul_apply (k : Perm X) (y : X) : k⁻¹ (k y) = y := k.symm_apply_apply y

/-- Step 1. If `x` is the only point moved by both `g` and `h`, the commutator `g h g⁻¹ h⁻¹` is
the 3-cycle `(x gx hx)`. The points are followed one by one. -/
lemma commutator {g h : Perm X} {x : X} (hgx : g x ≠ x) (hhx : h x ≠ x)
    (only : ∀ y, g y ≠ y → h y ≠ y → y = x) :
    x ≠ g x ∧ x ≠ h x ∧ g x ≠ h x ∧ g * h * g⁻¹ * h⁻¹ = cyc x (g x) (h x) := by
  -- a point other than `x` that `h` moves is fixed by `g`, and conversely
  have fg : ∀ y, h y ≠ y → y ≠ x → g y = y := fun y hy hyx => by
    by_contra hc; exact hyx (only y hc hy)
  have fh : ∀ y, g y ≠ y → y ≠ x → h y = y := fun y hy hyx => by
    by_contra hc; exact hyx (only y hy hc)
  -- images and preimages of moved points are moved
  have mv : ∀ (k : Perm X) y, k y ≠ y → k (k y) ≠ k y := fun k y hy e => hy (k.injective e)
  have mv' : ∀ (k : Perm X) y, k y ≠ y → k (k⁻¹ y) ≠ k⁻¹ y := fun k y hy e => hy (by
    rw [mul_inv_apply] at e; nth_rewrite 1 [e]; exact mul_inv_apply k y)
  have hgx1 : h (g x) = g x := fh _ (mv g x hgx) hgx
  have ghx1 : g (h x) = h x := fg _ (mv h x hhx) hhx
  have hne : g x ≠ h x := fun e => mv g x hgx (by rw [e, ghx1])
  refine ⟨hgx.symm, hhx.symm, hne, ?_⟩
  have ne_inv : ∀ (k : Perm X) y, y ≠ k x → k⁻¹ y ≠ x := fun k y hy e =>
    hy (by rw [← e, mul_inv_apply])
  ext y
  simp only [Perm.mul_apply]
  by_cases h1 : y = x
  · subst h1
    have : g (h⁻¹ y) = h⁻¹ y := fg _ (mv' h y hhx) (ne_inv h y hhx.symm)
    rw [cyc_fst hgx.symm hhx.symm, inv_eq_iff_eq.2 this.symm, mul_inv_apply]
  by_cases h2 : y = g x
  · rw [h2, inv_eq_iff_eq.2 hgx1.symm, inv_mul_apply, cyc_snd hhx.symm hne, ghx1]
  by_cases h3 : y = h x
  · have : h (g⁻¹ x) = g⁻¹ x := fh _ (mv' g x hgx) (ne_inv g x hgx.symm)
    rw [h3, inv_mul_apply, this, mul_inv_apply, cyc_trd]
  rw [cyc_other h1 h2 h3]
  by_cases hy : h y = y
  · rw [inv_eq_iff_eq.2 hy.symm]
    by_cases gy : g y = y
    · rw [inv_eq_iff_eq.2 gy.symm, hy, gy]
    · have : h (g⁻¹ y) = g⁻¹ y := fh _ (mv' g y gy) (ne_inv g y h2)
      rw [this, mul_inv_apply]
  · have : g (h⁻¹ y) = h⁻¹ y := fg _ (mv' h y hy) (ne_inv h y h3)
    rw [inv_eq_iff_eq.2 this.symm, mul_inv_apply, fg y hy h1]

/-- Step 2. A smallest base has at most half of the points. -/
lemma base_le [Fintype X] [Nontrivial X] (G : Subgroup (Perm X)) [IsPreprimitive G X]
    (hG : ¬ alternatingGroup X ≤ G) : 2 * baseSize G X ≤ Fintype.card X := by
  obtain ⟨B, hc, hB⟩ := exists_base G X
  by_contra hlt
  -- a set with fewer points than `B` is not a base
  have small : ∀ C : Finset X, C.card < B.card → ∃ g : G, (∀ x ∈ C, g • x = x) ∧ g ≠ 1 := by
    intro C hC
    by_contra hn
    push Not at hn
    exact absurd (baseSize_le (G := G) (B := C) hn) (by omega)
  obtain ⟨g, hg, hg1⟩ := small Bᶜ (by rw [Finset.card_compl]; omega)
  have supp : ∀ y : X, g • y ≠ y → y ∈ B := fun y hy => by
    by_contra hyB; exact hy (hg y (Finset.mem_compl.2 hyB))
  obtain ⟨x, hx⟩ : ∃ x : X, g • x ≠ x := by
    by_contra hn
    push Not at hn
    exact hg1 (hB g fun x _ => hn x)
  obtain ⟨h, hh, hh1⟩ := small (B.erase x) (Finset.card_erase_lt_of_mem (supp x hx))
  have hhx : h • x ≠ x := fun e => hh1 (hB h fun y hy => by
    by_cases hyx : y = x
    · rw [hyx, e]
    · exact hh y (Finset.mem_erase.2 ⟨hyx, hy⟩))
  obtain ⟨n1, n2, n3, heq⟩ := commutator (g := g) (h := h) (x := x) hx hhx fun y h1 h2 => by
    by_contra hyx
    exact h2 (hh y (Finset.mem_erase.2 ⟨hyx, supp y h1⟩))
  have mem : cyc x ((g : Perm X) x) ((h : Perm X) x) ∈ G := by
    rw [← heq]
    exact G.mul_mem (G.mul_mem (G.mul_mem g.2 h.2) (G.inv_mem g.2)) (G.inv_mem h.2)
  exact hG (((jordan G).2 ⟨_, _, _, n1, n2, n3, mem⟩).2).1

/-- grp.permutation-groups.bochert.proof. A primitive group `G` of permutations of a set with
`n ≥ 2` elements that does not contain `Alt(X)` has base size at most `n / 2` and index at least
`⌈n / 2⌉!`. -/
theorem bochert [Fintype X] (hn : 2 ≤ Fintype.card X) (G : Subgroup (Perm X))
    [IsPreprimitive G X] (hG : ¬ alternatingGroup X ≤ G) :
    (baseSize G X : ℚ) ≤ (Fintype.card X : ℚ) / 2 ∧
      (⌈(Fintype.card X : ℚ) / 2⌉₊).factorial ≤ G.index := by
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 hn
  have h2 := base_le G hG
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num), mul_comm]; exact_mod_cast h2
  -- Step 3
  set n := Fintype.card X with hnn
  set b := baseSize G X
  have hceil : ⌈(n : ℚ) / 2⌉₊ ≤ n - b := by
    rw [Nat.ceil_le, div_le_iff₀ (by norm_num)]
    have : n ≤ (n - b) * 2 := by omega
    exact_mod_cast this
  have order : Nat.card G ≤ n.descFactorial b := by
    have := (Bases.bases G).1.2
    rwa [Nat.card_eq_fintype_card (α := X)] at this
  have hsym : Nat.card G * G.index = n.factorial := by
    rw [Subgroup.card_mul_index, Nat.card_eq_fintype_card, Fintype.card_perm]
  have hf : (n - b).factorial * n.descFactorial b = n.factorial :=
    Nat.factorial_mul_descFactorial (by omega)
  have hpos : 0 < n.descFactorial b := lt_of_lt_of_le Nat.card_pos order
  refine (Nat.factorial_le hceil).trans (le_of_mul_le_mul_right ?_ hpos)
  calc (n - b).factorial * n.descFactorial b = Nat.card G * G.index := by rw [hf, hsym]
    _ ≤ n.descFactorial b * G.index := Nat.mul_le_mul_right _ order
    _ = G.index * n.descFactorial b := mul_comm _ _

end Arche.Lessons.PermutationGroups.Bochert
