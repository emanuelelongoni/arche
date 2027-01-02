import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic

/-!
# The alternating groups are perfect from degree five on

`grp.solvable.an-perfect`, by the identity `(a b c) = [(a b d), (a c e)]`.
-/

namespace Arche.Lessons.Solvable.AlternatingPerfect

open Equiv Equiv.Perm Subgroup
open scoped commutatorElement

variable {α : Type*} [DecidableEq α]

/-- The cycle `a ↦ b ↦ c ↦ a`. -/
def cyc (a b c : α) : Perm α := swap a b * swap b c

/-- The values of the cycle at its three points. -/
lemma cyc_apply {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cyc a b c a = b ∧ cyc a b c b = c ∧ cyc a b c c = a := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cyc, Perm.mul_apply, swap_apply_of_ne_of_ne hab hac, swap_apply_left]
  · rw [cyc, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hac.symm hbc.symm]
  · rw [cyc, Perm.mul_apply, swap_apply_right, swap_apply_right]

/-- The cycle fixes every other point. -/
lemma cyc_apply_of_ne {a b c x : α} (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) : cyc a b c x = x := by
  rw [cyc, Perm.mul_apply, swap_apply_of_ne_of_ne hb hc, swap_apply_of_ne_of_ne ha hb]

/-- The inverse of `(a b c)` is `(a c b)`. -/
lemma cyc_inv {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (cyc a b c)⁻¹ = cyc a c b := by
  rw [inv_eq_iff_mul_eq_one]
  obtain ⟨h1, h2, h3⟩ := cyc_apply hab hac hbc
  obtain ⟨k1, k2, k3⟩ := cyc_apply hac hab (Ne.symm hbc)
  ext x
  rw [Perm.mul_apply, Perm.one_apply]
  by_cases ha : x = a
  · rw [ha, k1, h3]
  by_cases hb : x = b
  · rw [hb, k3, h1]
  by_cases hc : x = c
  · rw [hc, k2, h2]
  rw [cyc_apply_of_ne ha hc hb, cyc_apply_of_ne ha hb hc]

/-- The identity `(a b c) = [(a b d), (a c e)]`, checked point by point. -/
lemma three_cycle_identity {a b c d e : α} (h : [a, b, c, d, e].Nodup) :
    cyc a b c = ⁅cyc a b d, cyc a c e⁆ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at h
  obtain ⟨⟨ab, ac, ad, ae⟩, ⟨bc, bd, be⟩, ⟨cd, ce⟩, de⟩ := h
  rw [commutatorElement_def, cyc_inv ab ad bd, cyc_inv ac ae ce]
  obtain ⟨z1, z2, z3⟩ := cyc_apply ab ac bc
  obtain ⟨x1, x2, x3⟩ := cyc_apply ab ad bd
  obtain ⟨x1', x2', x3'⟩ := cyc_apply ad ab (Ne.symm bd)
  obtain ⟨y1, y2, y3⟩ := cyc_apply ac ae ce
  obtain ⟨y1', y2', y3'⟩ := cyc_apply ae ac (Ne.symm ce)
  ext p
  simp only [Perm.mul_apply]
  by_cases pa : p = a
  · rw [pa, z1, y1', cyc_apply_of_ne (Ne.symm ae) (Ne.symm de) (Ne.symm be), y3, x1]
  by_cases pb : p = b
  · rw [pb, z2, cyc_apply_of_ne (Ne.symm ab) be bc, x3', y1,
      cyc_apply_of_ne (Ne.symm ac) (Ne.symm bc) cd]
  by_cases pc : p = c
  · rw [pc, z3, y3', x1', cyc_apply_of_ne (Ne.symm ad) (Ne.symm cd) de, x3]
  by_cases pd : p = d
  · rw [pd, cyc_apply_of_ne (Ne.symm ad) (Ne.symm bd) (Ne.symm cd),
      cyc_apply_of_ne (Ne.symm ad) de (Ne.symm cd), x2',
      cyc_apply_of_ne (Ne.symm ab) bc be, x2]
  by_cases pe : p = e
  · rw [pe, cyc_apply_of_ne (Ne.symm ae) (Ne.symm be) (Ne.symm ce), y2',
      cyc_apply_of_ne (Ne.symm ac) cd (Ne.symm bc), y2,
      cyc_apply_of_ne (Ne.symm ae) (Ne.symm be) (Ne.symm de)]
  · rw [cyc_apply_of_ne pa pb pc, cyc_apply_of_ne pa pe pc, cyc_apply_of_ne pa pd pb,
      cyc_apply_of_ne pa pc pe, cyc_apply_of_ne pa pb pd]

variable [Fintype α]

lemma cyc_isThreeCycle {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (cyc a b c).IsThreeCycle := by
  have := isThreeCycle_swap_mul_swap_same hab.symm hbc hac
  rwa [swap_comm b a] at this

/-- Every 3-cycle is some `(a b c)`. -/
lemma exists_cyc {σ : Perm α} (h : σ.IsThreeCycle) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ σ = cyc a b c := by
  obtain ⟨a, ha⟩ : σ.supportFinset.Nonempty :=
    Finset.card_pos.mp (h.card_supportFinset ▸ Nat.succ_pos 2)
  have hn := h.nodup_iff_mem_supportFinset.mpr ha
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hn
  exact ⟨a, σ a, σ (σ a), hn.1.1, hn.1.2, hn.2,
    h.eq_swap_mul_swap_iff_mem_supportFinset.mpr ha⟩

/-- `grp.solvable.an-perfect.proof-three-cycle-identity`: the identity for five distinct points of
`{1, …, n}`; every 3-cycle is a commutator of two 3-cycles; `A_n' = A_n`; and `S_n' = A_n`. -/
theorem alternating_perfect (n : ℕ) (hn : 5 ≤ n) :
    (∀ a b c d e : Fin n, [a, b, c, d, e].Nodup → cyc a b c = ⁅cyc a b d, cyc a c e⁆) ∧
    (∀ σ : Perm (Fin n), σ.IsThreeCycle →
      ∃ x y : Perm (Fin n), x.IsThreeCycle ∧ y.IsThreeCycle ∧ σ = ⁅x, y⁆) ∧
    commutator (alternatingGroup (Fin n)) = ⊤ ∧
    commutator (Perm (Fin n)) = alternatingGroup (Fin n) := by
  have hcomm : ∀ σ : Perm (Fin n), σ.IsThreeCycle →
      ∃ x y : Perm (Fin n), x.IsThreeCycle ∧ y.IsThreeCycle ∧ σ = ⁅x, y⁆ := by
    intro σ hσ
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := exists_cyc hσ
    -- two points `d`, `e` outside `a, b, c`
    have hcard : 1 < (Finset.univ \ {a, b, c} : Finset (Fin n)).card := by
      have h1 := Finset.le_card_sdiff ({a, b, c} : Finset (Fin n)) Finset.univ
      have h2 : ({a, b, c} : Finset (Fin n)).card ≤ 3 := Finset.card_le_three
      rw [Finset.card_univ, Fintype.card_fin] at h1
      omega
    obtain ⟨d, hd, e, he, hde⟩ := Finset.one_lt_card.mp hcard
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hd he
    refine ⟨cyc a b d, cyc a c e, cyc_isThreeCycle hab (Ne.symm hd.1) (Ne.symm hd.2.1),
      cyc_isThreeCycle hac (Ne.symm he.1) (Ne.symm he.2.2), three_cycle_identity ?_⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hab, hac, Ne.symm hd.1, Ne.symm he.1⟩, ⟨hbc, Ne.symm hd.2.1, Ne.symm he.2.1⟩,
      ⟨Ne.symm hd.2.2, Ne.symm he.2.2⟩, hde⟩
  -- `A_n'`, seen inside `S_n`, contains the 3-cycles, which generate `A_n`
  have hle : alternatingGroup (Fin n) ≤
      (commutator (alternatingGroup (Fin n))).map (alternatingGroup (Fin n)).subtype := by
    rw [← closure_three_cycles_eq_alternating, closure_le]
    intro σ hσ
    obtain ⟨x, y, hx, hy, rfl⟩ := hcomm σ hσ
    rw [closure_three_cycles_eq_alternating]
    exact ⟨⁅⟨x, hx.mem_alternatingGroup⟩, ⟨y, hy.mem_alternatingGroup⟩⁆,
      commutator_mem_commutator (mem_top _) (mem_top _), rfl⟩
  refine ⟨fun a b c d e h => three_cycle_identity h, hcomm, ?_, le_antisymm ?_ ?_⟩
  · refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨y, hy, e⟩ := hle x.2
    rwa [← Subtype.ext e]
  · -- `A_n` is the kernel of the sign, whose target is abelian
    exact Group.Abelianization.commutator_le_ker (sign : Perm (Fin n) →* ℤˣ)
  · refine hle.trans ?_
    rw [map_le_iff_le_comap, commutator_def, commutator_le]
    intro x _ y _
    exact commutator_mem_commutator (mem_top (x : Perm (Fin n))) (mem_top (y : Perm (Fin n)))

end Arche.Lessons.Solvable.AlternatingPerfect
