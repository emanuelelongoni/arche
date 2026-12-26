import Arche.Lessons.CertFour.PermSmall.NormalS4
import Arche.Lessons.Astra.ZooSymmetricGroupS41.Six


namespace Arche.Lessons.Astra.ZooSymmetricGroupS41.Census

open Equiv Equiv.Perm Subgroup MulAction
open Arche.Lessons.CertFour.PermSmall.Shared
open Arche.Lessons.CertFour.PermSmall.NormalS4
open scoped Pointwise
abbrev G := Perm (Fin 4)
abbrev L := Subgroup G
abbrev t : G := swap 0 1
abbrev a : G := c[0,1,2]
abbrev b : G := c[0,1,2,3]
abbrev C (x : G) := Subgroup.centralizer ({x} : Set G)
abbrev O (H : L) := orbit (ConjAct G) H

lemma orb_size (H : L) : Nat.card (O H) * Nat.card (normalizer (H : Set G)) = 24 := by
  let e : stabilizer (ConjAct G) H ≃ normalizer (H : Set G) :=
    Equiv.subtypeEquiv ConjAct.toConjAct.symm.toEquiv fun g => conjAct_pointwise_smul_iff
  rw [← Nat.card_congr e, Nat.card_congr (orbitEquivQuotientStabilizer (ConjAct G) H)]
  exact (stabilizer (ConjAct G) H).index_mul_card.trans
    ((Nat.card_congr ConjAct.toConjAct.toEquiv).symm.trans card_S4)

lemma by_norm (H : L) (P : G → Prop) [DecidablePred P]
    (hp : ∀ g, g ∈ normalizer (H : Set G) ↔ P g) (k : ℕ)
    (h : (Finset.univ.filter P).card * k = 24) : Nat.card (O H) = k := by
  have eq : Nat.card (normalizer (H : Set G)) = (Finset.univ.filter P).card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl G) hp)
  apply mul_left_cancel₀ (Nat.card_pos (α := normalizer (H : Set G))).ne'
  rw [mul_comm _ (Nat.card (O H)),orb_size,eq,h]

lemma norm_gen (x : G) (n : ℕ) (hx : orderOf x = n) (k : ℕ)
    (h : (Finset.univ.filter (fun g : G =>
      g * x * g⁻¹ ∈ (Finset.range n).image (fun i => x^i))).card * k = 24) :
    Nat.card (O (zpowers x)) = k := by
  refine by_norm _ _ ?_ k h
  intro g
  rw [← hx, ← (isOfFinOrder_of_finite x).mem_zpowers_iff_mem_range_orderOf]
  constructor
  · intro hn; exact (mem_normalizer_iff.mp hn x).mp (mem_zpowers x)
  intro hg
  rw [← conjAct_pointwise_smul_iff]
  change (zpowers x).map (MulAut.conj g).toMonoidHom = zpowers x
  apply eq_of_le_of_card_ge
  · rw [MonoidHom.map_zpowers]; exact zpowers_le.mpr hg
  · rw [card_map_of_injective (MulAut.conj g).injective]

lemma lengths : orderOf t = 2 ∧ orderOf d1 = 2 ∧ orderOf a = 3 ∧ orderOf b = 4 := by
  simp only [← lcm_cycleType]; decide +kernel

set_option maxHeartbeats 3000000 in
lemma cyclic_counts :
    Nat.card (O (zpowers t)) = 6 ∧ Nat.card (O (zpowers d1)) = 3 ∧
    Nat.card (O (zpowers a)) = 4 ∧ Nat.card (O (zpowers b)) = 3 := by
  obtain ⟨ht,hd,ha,hb⟩ := lengths
  exact ⟨norm_gen _ _ ht 6 (by decide +kernel), norm_gen _ _ hd 3 (by decide +kernel),
    norm_gen _ _ ha 4 (by decide +kernel), norm_gen _ _ hb 3 (by decide +kernel)⟩

lemma cmem (x y : G) : y ∈ C x ↔ y*x = x*y := mem_centralizer_singleton_iff

lemma csize : Nat.card (C t) = 4 := by
  let _ : DecidablePred (· ∈ C t) := fun y => decidable_of_iff _ (cmem t y).symm
  rw [Nat.card_eq_fintype_card]; decide +kernel

set_option maxHeartbeats 6000000 in
lemma ccount : Nat.card (O (C t)) = 3 := by
  refine by_norm _ (fun g => ∀ y : G, y*t = t*y ↔ (g*y*g⁻¹)*t = t*(g*y*g⁻¹)) ?_ 3 ?_
  · intro g; simp only [mem_normalizer_iff,cmem]
  decide +kernel

lemma orbit_card {H K : L} (h : K ∈ O H) : Nat.card K = Nat.card H := by
  obtain ⟨g,rfl⟩ := h
  change Nat.card (H.map (MulAut.conj (ConjAct.ofConjAct g)).toMonoidHom) = _
  exact card_map_of_injective (MulAut.conj _).injective

lemma normal_size (H : L) [H.Normal] : Nat.card (O H) = 1 := by
  have h := orb_size H
  rw [normalizer_eq_top, card_top,card_S4] at h
  omega


end Arche.Lessons.Astra.ZooSymmetricGroupS41.Census
