import Mathlib.GroupTheory.Sylow

namespace Arche.Lessons.Actions.FixedCosetCounts

open Subgroup MulAction
open scoped Pointwise

variable {G : Type*} [Group G]

lemma translate (P : Subgroup G) (g h : G) :
    (h * g : G ⧸ P) = (g : G ⧸ P) ↔ h ∈ MulAut.conj g • P := by
  rw [eq_comm, QuotientGroup.eq, mem_pointwise_smul_iff_inv_smul_mem,
    ← map_inv, MulAut.smul_def, MulAut.conj_apply, inv_inv, mul_assoc]

lemma criterion (P H : Subgroup G) (g : G) :
    (g : G ⧸ P) ∈ fixedPoints H (G ⧸ P) ↔ H ≤ MulAut.conj g • P := by
  constructor
  · intro hf h hh
    exact (translate P g h).mp (hf ⟨h,hh⟩)
  · intro hle h
    exact (translate P g h).mpr (hle h.property)

lemma selfFixed (H : Subgroup G) [Finite H] (a : G) :
    (a : G ⧸ H) ∈ fixedPoints H (G ⧸ H) ↔ a ∈ normalizer (H : Set G) := by
  rw [criterion, ← inv_mem_iff (H := normalizer (H : Set G))]
  constructor
  · intro hl
    apply mem_normalizer_fintype
    intro x hx
    simpa only [SetLike.mem_coe, mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply] using hl hx
  · intro ha x hx
    rw [mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def, MulAut.conj_apply]
    exact (ha x).mp hx

lemma selfCount (H : Subgroup G) [Finite H] :
    Nat.card (fixedPoints H (G ⧸ H)) = H.relIndex (normalizer (H : Set G)) := by
  change _ = Nat.card (normalizer (H : Set G) ⧸ H.subgroupOf (normalizer (H : Set G)))
  refine Nat.card_congr ?_
  exact @Equiv.subtypeQuotientEquivQuotientSubtype G (· ∈ normalizer (H : Set G))
    (QuotientGroup.leftRel H) (QuotientGroup.leftRel (H.subgroupOf (normalizer (H : Set G))))
    (· ∈ fixedPoints H (G ⧸ H)) (fun a => (selfFixed H a).symm)
    (by
      intros
      unfold_projs
      rw [QuotientGroup.leftRel_apply (α := normalizer (H : Set G)),
        QuotientGroup.leftRel_apply]
      rfl)

theorem unwind (H K : Subgroup G) :
    (∀ a : G, (a : G ⧸ H) ∈ fixedPoints K (G ⧸ H) ↔ ∀ k ∈ K, a⁻¹*k*a ∈ H) ∧
    (Finite H → (∀ a : G, (a : G ⧸ H) ∈ fixedPoints H (G ⧸ H) ↔ a ∈ normalizer (H : Set G)) ∧
      Nat.card (fixedPoints H (G ⧸ H)) = H.relIndex (normalizer (H : Set G))) := by
  -- s1: unwind membership for each k. s2: use finiteness in selfFixed.
  refine ⟨fun a => ?_, fun _ => ⟨selfFixed H, selfCount H⟩⟩
  simp only [criterion, IsMemLE.le_iff_mem_imp_mem, mem_pointwise_smul_iff_inv_smul_mem,
    ← map_inv, MulAut.smul_def, MulAut.conj_apply, inv_inv]

theorem countFixed {p k : ℕ} [Fact p.Prime] (P H : Subgroup G) [P.FiniteIndex]
    (hH : Nat.card H = p^k) :
    (∀ g : G, (g : G ⧸ P) ∈ fixedPoints H (G ⧸ P) ↔ H ≤ MulAut.conj g • P) ∧
    (∀ g a : G, (g : G ⧸ P) = a → MulAut.conj g • P = MulAut.conj a • P) ∧
    Nat.card (fixedPoints H (G ⧸ P)) ≡ P.index [MOD p] ∧
    (¬ p ∣ P.index → Nat.card (fixedPoints H (G ⧸ P)) ≠ 0 ∧
      ∃ g : G, H ≤ MulAut.conj g • P) := by
  -- s1: restricted action on the finite quotient. s2: criterion and independence.
  have rep (g a : G) (e : (g : G ⧸ P) = a) : MulAut.conj g • P = MulAut.conj a • P := by
    have hx := conj_smul_eq_self_of_mem (QuotientGroup.eq.mp e)
    calc
      _ = MulAut.conj g • (MulAut.conj (g⁻¹*a) • P) := by rw [hx]
      _ = _ := by rw [← mul_smul, ← map_mul, mul_inv_cancel_left]
  -- s3
  have hc : Nat.card (fixedPoints H (G ⧸ P)) ≡ P.index [MOD p] :=
    ((IsPGroup.of_card hH).card_modEq_card_fixedPoints (G ⧸ P)).symm
  refine ⟨criterion P H, rep, hc, fun nd => ?_⟩
  -- s4
  have hn : Nat.card (fixedPoints H (G ⧸ P)) ≠ 0 := fun h =>
    nd (Nat.modEq_zero_iff_dvd.mp (by rw [← h]; exact hc.symm))
  refine ⟨hn, ?_⟩
  obtain ⟨q,hq⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hn)).1.some
  induction q using QuotientGroup.induction_on with
  | _ g => exact ⟨g, (criterion P H g).mp hq⟩

#print axioms unwind
#print axioms countFixed
section
local instance : MulAction G (Subgroup G) := MulAction.compHom _ MulAut.conj

set_option maxHeartbeats 800000 in
theorem conjugates (H : Subgroup G) :
    Nonempty (orbit G H ≃ G ⧸ normalizer (H : Set G)) ∧
    (Finite G → Nat.card (orbit G H) = Nat.card G / Nat.card (normalizer (H : Set G)) ∧
      Nat.card (orbit G H) ∣ Nat.card G) ∧
    (H.FiniteIndex → Nat.card (orbit G H) ∣ H.index ∧ Nat.card (orbit G H) ≤ H.index ∧
      (Nat.card (orbit G H) = H.index ↔ normalizer (H : Set G) = H)) ∧
    (Nat.card (orbit G H) = 1 ↔ H.Normal) := by
  -- s1: use an equivalence even for infinite orbits.
  have st : stabilizer G H = normalizer (H : Set G) := by
    ext g
    exact mem_normalizer_iff_map_conj_eq.symm
  have eqv : Nonempty (orbit G H ≃ G ⧸ normalizer (H : Set G)) := by
    rw [← st]
    exact ⟨orbitEquivQuotientStabilizer G H⟩
  have count : Nat.card (orbit G H) = (normalizer (H : Set G)).index := by
    rw [index_eq_card]
    exact Nat.card_congr (Classical.choice eqv)
  rw [count]
  refine ⟨eqv, fun _ => ⟨index_eq_card_div _, index_dvd_card _⟩, ?_, ?_⟩ -- s2
  · -- s3
    intro fin
    have d := index_dvd_of_le (le_normalizer (H := H))
    refine ⟨d, Nat.le_of_dvd H.index_pos d, ?_⟩
    constructor
    · intro he
      have hr : H.relIndex (normalizer (H : Set G)) = 1 := by
        apply Nat.eq_of_mul_eq_mul_right H.index_pos
        conv_lhs => rhs; rw [← he]
        rw [relIndex_mul_index le_normalizer, one_mul]
      exact le_antisymm (relIndex_eq_one.mp hr) le_normalizer
    · rintro e
      rw [e]
  · -- s4
    rw [index_eq_one, normalizer_eq_top_iff]
end

#print axioms conjugates
end Arche.Lessons.Actions.FixedCosetCounts
