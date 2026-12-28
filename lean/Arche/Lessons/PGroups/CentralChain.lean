import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

/-!
# A central chain in a group of order `p ^ n`
-/

namespace Arche.Lessons.PGroups.CentralChain

open Subgroup

variable {G : Type*} [Group G] {p n : ℕ} [hp : Fact p.Prime]

/-- One step: over a normal subgroup of order `p ^ i` with `i < n` there is a normal subgroup of
order `p ^ (i + 1)` which is central modulo the first. It is the preimage of a subgroup `⟨y⟩` of order
`p` of the centre of the quotient. -/
theorem step (hG : Nat.card G = p ^ n) {i : ℕ} (hi : i < n) (N : Subgroup G) [N.Normal]
    (hN : Nat.card N = p ^ i) :
    ∃ K : Subgroup G, K.Normal ∧ N < K ∧ Nat.card K = p ^ (i + 1) ∧
      K.map (QuotientGroup.mk' N) ≤ center (G ⧸ N) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ hp.out.ne_zero)
  have hq : Nat.card (G ⧸ N) = p ^ (n - i) := by
    have := N.card_mul_index
    rw [hN, hG, ← pow_mul_pow_sub p hi.le] at this
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos i) this
  have pq : IsPGroup p (G ⧸ N) := IsPGroup.of_card hq
  have : Nontrivial (G ⧸ N) := Finite.one_lt_card_iff_nontrivial.1
    (hq ▸ Nat.one_lt_pow (by omega) hp.out.one_lt)
  -- the centre of the quotient is not trivial, so a power of an element of it has order `p`
  obtain ⟨z, hz⟩ := (nontrivial_iff_exists_ne (1 : center (G ⧸ N))).1 pq.center_nontrivial
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.1 (pq.to_subgroup (center (G ⧸ N))) z
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hz (orderOf_eq_one_iff.1 (by simpa using hk))
  let y : G ⧸ N := (z ^ p ^ (k - 1) : center (G ⧸ N))
  have hyc : y ∈ center (G ⧸ N) := (z ^ p ^ (k - 1)).2
  have hy : orderOf y = p := by
    rw [orderOf_coe, orderOf_pow_of_dvd (pow_ne_zero _ hp.out.ne_zero)
      (hk ▸ pow_dvd_pow p (Nat.sub_le k 1)), hk, Nat.pow_div (Nat.sub_le k 1) hp.out.pos,
      Nat.sub_sub_self (Nat.one_le_iff_ne_zero.2 hk0), pow_one]
  have hC : zpowers y ≤ center (G ⧸ N) := zpowers_le.2 hyc
  have hCn : (zpowers y).Normal := ⟨fun a ha g => by
    rwa [mem_center_iff.1 (hC ha) g, mul_inv_cancel_right]⟩
  -- pull back
  have hle : N ≤ (zpowers y).comap (QuotientGroup.mk' N) := by
    conv_lhs => rw [← QuotientGroup.ker_mk' N]
    exact ker_le_comap _ _
  have hcard : Nat.card ((zpowers y).comap (QuotientGroup.mk' N)) = p ^ (i + 1) := by
    have h1 := ((zpowers y).comap (QuotientGroup.mk' N)).card_mul_index
    rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective N)] at h1
    have h2 := (zpowers y).card_mul_index
    have h3 := N.card_mul_index
    rw [Nat.card_zpowers, hy] at h2
    have h4 : N.index = p * (zpowers y).index := h2.symm
    rw [hN, h4, ← h1, ← mul_assoc, ← pow_succ] at h3
    exact (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero index_ne_zero_of_finite) h3).symm
  refine ⟨(zpowers y).comap (QuotientGroup.mk' N), hCn.comap _, lt_of_le_of_ne hle fun e => ?_,
    hcard, (map_comap_le _ _).trans hC⟩
  rw [← e, hN] at hcard
  exact absurd (Nat.pow_right_injective hp.out.two_le hcard) (by omega)

omit hp in
/-- The two forms of the centrality condition agree. -/
theorem central_iff (N K : Subgroup G) [N.Normal] : K.map (QuotientGroup.mk' N) ≤ center (G ⧸ N) ↔
    ∀ x ∈ K, ∀ g : G, x⁻¹ * g⁻¹ * x * g ∈ N := by
  have h (x g : G) : x⁻¹ * g⁻¹ * x * g ∈ N ↔ (g : G ⧸ N) * x = x * g := by
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, mul_inv_rev]
    simp only [mul_assoc]
  constructor
  · exact fun H x hx g => (h x g).2 (mem_center_iff.1 (H (mem_map_of_mem _ hx)) g)
  · rintro H _ ⟨x, hx, rfl⟩
    refine mem_center_iff.2 fun g => ?_
    induction g using QuotientGroup.induction_on with | H g => exact (h x g).1 (H x hx g)

/-- `grp.pgroups.central-chain.proof-iterate-the-centre-of-the-quotient`. -/
theorem central_chain (hG : Nat.card G = p ^ n) :
    ∃ C : Fin (n + 1) → Subgroup G, C 0 = ⊥ ∧ C (Fin.last n) = ⊤ ∧ StrictMono C ∧
      (∀ i, (C i).Normal) ∧ (∀ i, Nat.card (C i) = p ^ (i : ℕ)) ∧
      ∀ i : Fin n,
        (∀ _ : (C i.castSucc).Normal,
          (C i.succ).map (QuotientGroup.mk' (C i.castSucc)) ≤ center (G ⧸ C i.castSucc)) ∧
        ∀ x ∈ C i.succ, ∀ g : G, x⁻¹ * g⁻¹ * x * g ∈ C i.castSucc := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ hp.out.ne_zero)
  -- build the first `m + 1` terms by induction on `m`
  have build : ∀ m ≤ n, ∃ C : ℕ → Subgroup G, C 0 = ⊥ ∧
      (∀ i ≤ m, (C i).Normal ∧ Nat.card (C i) = p ^ i) ∧
      ∀ i < m, C i < C (i + 1) ∧ ∀ x ∈ C (i + 1), ∀ g : G, x⁻¹ * g⁻¹ * x * g ∈ C i := by
    intro m
    induction m with
    | zero =>
      refine fun _ => ⟨fun _ => ⊥, rfl, fun i hi => ⟨inferInstance, ?_⟩, fun i hi => by omega⟩
      rw [Nat.le_zero.1 hi, pow_zero, card_bot]
    | succ m ih =>
      intro hm
      obtain ⟨C, h0, h1, h2⟩ := ih (by omega)
      have := (h1 m le_rfl).1
      obtain ⟨K, k1, k2, k3, k4⟩ := step hG (by omega : m < n) (C m) (h1 m le_rfl).2
      refine ⟨fun i => if i ≤ m then C i else K, by simpa using h0, fun i hi => ?_, fun i hi => ?_⟩
      · by_cases h : i ≤ m
        · simpa [h] using h1 i h
        · obtain rfl : i = m + 1 := by omega
          simpa using ⟨k1, k3⟩
      · by_cases h : i < m
        · simpa [h.le, Nat.succ_le_of_lt h] using h2 i h
        · obtain rfl : i = m := by omega
          simpa using ⟨k2, (central_iff _ _).1 k4⟩
  obtain ⟨C, h0, h1, h2⟩ := build n le_rfl
  refine ⟨fun i => C i, h0, ?_, Fin.strictMono_iff_lt_succ.2 fun i => (h2 i i.2).1,
    fun i => (h1 i (Nat.lt_succ_iff.1 i.2)).1, fun i => (h1 i (Nat.lt_succ_iff.1 i.2)).2,
    fun i => ⟨fun _ => (central_iff _ _).2 (h2 i i.2).2, (h2 i i.2).2⟩⟩
  exact eq_top_of_card_eq _ (by rw [hG]; exact (h1 n le_rfl).2)

end Arche.Lessons.PGroups.CentralChain
