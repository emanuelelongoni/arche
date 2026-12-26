import Mathlib.GroupTheory.ClassEquation
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-! # A subgroup of the full power of `p`, by induction through the class equation -/

namespace Arche.Lessons.Catalogue.Sylow.ExistenceByClassEquation

open Subgroup

/-- If `p` divides `|G|` and the index of every centraliser other than `G`, then `p` divides
`|Z(G)|`, by the class equation. -/
lemma dvd_center {G : Type*} [Group G] [Finite G] {p : ℕ} (hG : p ∣ Nat.card G)
    (h : ∀ x : G, centralizer {x} ≠ ⊤ → p ∣ (centralizer {x}).index) :
    p ∣ Nat.card (center G) := by
  have eq := Group.nat_card_center_add_sum_card_noncenter_eq_card G
  refine (Nat.dvd_add_left ?_).mp (eq ▸ hG)
  refine finsum_mem_induction (p ∣ ·) (dvd_zero p) (fun _ _ => dvd_add) fun c hc => ?_
  induction c using Quotient.inductionOn with
  | _ x =>
    change (ConjClasses.mk x).carrier.Nontrivial at hc
    change p ∣ Nat.card (ConjClasses.mk x).carrier
    have size : (centralizer {x}).index = (ConjClasses.mk x).carrier.ncard := by
      rw [index_centralizer_eq_ncard]
      congr 1
    rw [Nat.card_coe_set_eq, ← size]
    refine h x fun top => ?_
    rw [top, index_top] at size
    have two : 1 < (ConjClasses.mk x).carrier.ncard :=
      Set.one_lt_ncard_iff_nontrivial.mpr hc
    omega

universe u

/-- The induction on the order of the group. -/
lemma step {p : ℕ} (hp : p.Prime) (N : ℕ) : ∀ (G : Type u) [Group G] [Finite G],
    Nat.card G = N → ∀ n m : ℕ, Nat.card G = p ^ n * m → ¬ p ∣ m →
      ∃ H : Subgroup G, Nat.card H = p ^ n := by
  have := Fact.mk hp
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro G _ _ hN n m hG hm
  rcases n with _ | n
  · exact ⟨⊥, by simp⟩
  have mpos : 0 < m := Nat.pos_of_ne_zero fun h => hm (h ▸ dvd_zero p)
  by_cases h : ∃ x : G, centralizer {x} ≠ ⊤ ∧ ¬ p ∣ (centralizer {x}).index
  · -- Case 1: the centraliser `C` is smaller and has the same power of `p`
    obtain ⟨x, hx, hi⟩ := h
    set C : Subgroup G := centralizer {x} with hC
    have mul : Nat.card C * C.index = p ^ (n + 1) * m := by rw [C.card_mul_index, hG]
    have co : (p ^ (n + 1)).Coprime C.index :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hi)
    obtain ⟨m', hm'⟩ : p ^ (n + 1) ∣ Nat.card C := co.dvd_of_dvd_mul_right ⟨m, mul⟩
    have fac : m' * C.index = m := by
      rw [hm', mul_assoc] at mul
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) mul
    have less : Nat.card C < N := by
      rw [← hN]
      refine lt_of_le_of_ne C.card_le_card_group fun e => hx ?_
      exact C.eq_top_of_card_eq e
    obtain ⟨H, hH⟩ := ih _ less C rfl (n + 1) m' hm' fun d => hm (fac ▸ d.mul_right _)
    exact ⟨H.map C.subtype, by rw [card_map_of_injective C.subtype_injective, hH]⟩
  · -- Case 2: a central subgroup `Z` of order `p`, and the quotient by it
    push Not at h
    have hc : p ∣ Nat.card (center G) :=
      dvd_center (hG ▸ Dvd.dvd.mul_right (dvd_pow_self p n.succ_ne_zero) m) h
    obtain ⟨⟨z, hz⟩, hzp⟩ := exists_prime_orderOf_dvd_card' (G := center G) p hc
    have ho : orderOf z = p := by rw [← hzp, ← Subgroup.orderOf_coe]
    set Z : Subgroup G := zpowers z with hZ
    have cZ : Nat.card Z = p := by rw [hZ, Nat.card_zpowers, ho]
    have nZ : Z.Normal := ⟨fun y hy g => by
      have : y ∈ center G := (zpowers_le.mpr hz) hy
      rw [mem_center_iff.mp this g, mul_inv_cancel_right]
      exact hy⟩
    have cQ : Nat.card (G ⧸ Z) = p ^ n * m := by
      have := Z.card_eq_card_quotient_mul_card_subgroup
      rw [hG, cZ, pow_succ, mul_right_comm] at this
      exact (Nat.eq_of_mul_eq_mul_right hp.pos this).symm
    have less : Nat.card (G ⧸ Z) < N := by
      rw [← hN, hG, cQ, pow_succ, mul_right_comm]
      exact lt_mul_of_one_lt_right (Nat.mul_pos (pow_pos hp.pos n) mpos) hp.one_lt
    obtain ⟨Q, hQ⟩ := ih _ less (G ⧸ Z) rfl n m cQ hm
    refine ⟨Q.comap (QuotientGroup.mk' Z), ?_⟩
    have i1 : Q.index = m := by
      have := Q.card_mul_index
      rw [hQ, cQ] at this
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos n) this
    have i2 := (Q.comap (QuotientGroup.mk' Z)).card_mul_index
    rw [index_comap_of_surjective Q (QuotientGroup.mk'_surjective Z), i1, hG] at i2
    exact Nat.eq_of_mul_eq_mul_right mpos i2

/-- A finite group of order `p ^ n * m`, where the prime `p` does not divide `m`, has a subgroup of
order `p ^ n`.
Atom: `grp.sylow.existence.proof-class-equation-induction`. -/
theorem certificate {G : Type*} [Group G] [Finite G] {p n m : ℕ} (hp : p.Prime)
    (hG : Nat.card G = p ^ n * m) (hm : ¬ p ∣ m) : ∃ H : Subgroup G, Nat.card H = p ^ n :=
  step hp _ G rfl n m hG hm

end Arche.Lessons.Catalogue.Sylow.ExistenceByClassEquation
