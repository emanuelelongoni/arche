import Mathlib
import Arche.Lessons.Nilpotent.SharpClassBound
import Arche.Lessons.Astra.PgroupsOrderPCubed1.Classification

/-! The five groups of order `p³` and their classes, with completeness of the list stated for every
group of order `p³`. Replaces the certificate of the same solution in `B30`; the helper lemmas are
repeated here so that the large file `B30` need not be imported. -/

namespace Arche.Lessons.Sol.L6.B92

open Subgroup Group
open Arche.Lessons.Astra.PgroupsOrderPCubed1
open Arche.Lessons.Astra.PgroupsOrderPCubed1.Shared Arche.Lessons.PGroups
  Arche.Lessons.PGroups.HeisenbergRecognition Arche.Lessons.PGroups.PSquaredByPRecognition
  Arche.Lessons.PGroups.AbelianOrderPCubed Arche.Lessons.PGroups.CyclicIndexNormalForm
  Arche.Lessons.PGroups.CyclicIndexModels

universe u v w

open scoped commutatorElement

section Helpers
variable {G : Type*} [Group G]

lemma class_abelian [Nontrivial G] (hc : ∀ a b : G, a * b = b * a) :
    IsNilpotent G ∧ nilpotencyClass G = 1 := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := hc }
  have : IsNilpotent G := inferInstance
  refine ⟨this, le_antisymm CommGroup.nilpotencyClass_le_one (Nat.one_le_iff_ne_zero.2 fun h => ?_)⟩
  exact not_subsingleton G (nilpotencyClass_zero_iff_subsingleton.1 h)

lemma lcs_one : (⊤ : Subgroup G).lowerCentralSeries 1 = _root_.commutator G := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero,
    _root_.commutator_def]

lemma lcs_two : (⊤ : Subgroup G).lowerCentralSeries 2 = ⁅_root_.commutator G, (⊤ : Subgroup G)⁆ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Subgroup.lowerCentralSeries_succ, lcs_one]

lemma nil_of_lcs {n : ℕ} (h : (⊤ : Subgroup G).lowerCentralSeries n = ⊥) : IsNilpotent G :=
  Subgroup.nilpotent_iff_lowerCentralSeries.2 ⟨n, h⟩

lemma class_eq_of_lcs {n : ℕ} (h : (⊤ : Subgroup G).lowerCentralSeries (n + 1) = ⊥)
    (h' : (⊤ : Subgroup G).lowerCentralSeries n ≠ ⊥) :
    IsNilpotent G ∧ nilpotencyClass G = n + 1 := by
  have := nil_of_lcs h
  refine ⟨this, le_antisymm (lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.1 h) ?_⟩
  by_contra hh
  exact h' (lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.2 (by omega))

lemma class_two (hc : _root_.commutator G ≤ center G) (hne : _root_.commutator G ≠ ⊥) :
    IsNilpotent G ∧ nilpotencyClass G = 2 := by
  refine class_eq_of_lcs (n := 1) ?_ (by rwa [lcs_one])
  rw [show (1 : ℕ) + 1 = 2 from rfl, lcs_two, commutator_eq_bot_iff_le_centralizer,
    coe_top, centralizer_univ]
  exact hc

lemma center_eq (c : G) (hc : ∀ g, g * c = c * g) (n : ℕ)
    (h : ∀ z : G, (∀ g, g * z = z * g) → ∃ k : Fin n, z = c ^ (k : ℕ)) : center G = zpowers c := by
  apply le_antisymm
  · intro z hz
    obtain ⟨k, hk⟩ := h z (mem_center_iff.1 hz)
    rw [hk]; exact pow_mem (mem_zpowers c) _
  · rw [zpowers_le]; exact mem_center_iff.2 hc

lemma card_zp {c : G} {n : ℕ} (hn : 0 < n) (h1 : c ^ n = 1) (h2 : ∀ m : Fin n, c ^ (m : ℕ) = 1 → (m:ℕ) = 0) :
    Nat.card (zpowers c) = n := by
  rw [Nat.card_zpowers, orderOf_eq_iff hn]
  exact ⟨h1, fun m hm h0 h => by have := h2 ⟨m, hm⟩ h; simp at this; omega⟩

end Helpers

lemma abelian_facts {G : Type*} [Group G] [Nontrivial G] (hc : ∀ a b : G, a * b = b * a) :
    center G = ⊤ ∧ upperCentralSeries G 0 = ⊥ ∧ upperCentralSeries G 1 = ⊤ ∧
      IsNilpotent G ∧ nilpotencyClass G = 1 := by
  have : center G = ⊤ := eq_top_iff.2 fun z _ => mem_center_iff.2 fun g => hc g z
  exact ⟨this, rfl, by rw [upperCentralSeries_one, this], class_abelian hc⟩

lemma nonabelian_cube {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] (h : Nat.card G = p ^ 3)
    (hn : ¬ ∀ a b : G, a * b = b * a) : IsNilpotent G ∧ nilpotencyClass G = 2 := by
  have hb := Arche.Lessons.Nilpotent.SharpClassBound.abelianisation_is_not_cyclic (G := G) h (by omega)
  have := hb.1
  have h0 : nilpotencyClass G ≠ 0 := fun e => by
    have := nilpotencyClass_zero_iff_subsingleton.1 e
    exact hn fun a b => Subsingleton.elim _ _
  have h1 : nilpotencyClass G ≠ 1 := fun e => by
    have hc := Group.IsNilpotent.nilpotencyClass_le_one_iff.1 e.le
    exact hn fun a b => hc.is_comm.comm a b
  exact ⟨hb.1, by have := hb.2; omega⟩

lemma two_step {G : Type*} [Group G] [Finite G] (h8 : Nat.card G = 8) (hz : Nat.card (center G) = 2)
    (hn : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card (center G) = 2 ∧ Nat.card (upperCentralSeries G 0) = 1 ∧
      Nat.card (upperCentralSeries G 1) = 2 ∧ Nat.card (upperCentralSeries G 2) = 8 ∧
      IsNilpotent G ∧ nilpotencyClass G = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hnil, hc⟩ := nonabelian_cube (p := 2) (G := G) (by rw [h8]; norm_num) hn
  have top : upperCentralSeries G 2 = ⊤ := by
    rw [upperCentralSeries_eq_top_iff_nilpotencyClass_le]; omega
  refine ⟨hz, ?_, by rwa [upperCentralSeries_one], by rw [top, card_top, h8], hnil, hc⟩
  rw [upperCentralSeries_zero, card_bot]

/-- `x.grp.nilpotent.p-groups-nilpotent.01.solution` -/
theorem classes_of_order_p_cubed_complete :
    -- (a) the abelian groups of order 8
    (∀ (A : Type u) [CommGroup A], Nat.card A = 8 → Nat.card (center A) = 8 ∧
      Nat.card (upperCentralSeries A 0) = 1 ∧ Nat.card (upperCentralSeries A 1) = 8 ∧
      IsNilpotent A ∧ nilpotencyClass A = 1) ∧
    (Nat.card (C 8) = 8 ∧ Nat.card (C 4 × C 2) = 8 ∧ Nat.card (Fin 3 → C 2) = 8) ∧
    (center (DihedralGroup 4) = zpowers (.r 2) ∧ center (QuaternionGroup 2) = zpowers (.a 2)) ∧
    (Nat.card (center (DihedralGroup 4)) = 2 ∧ Nat.card (upperCentralSeries (DihedralGroup 4) 0) = 1 ∧
      Nat.card (upperCentralSeries (DihedralGroup 4) 1) = 2 ∧
      Nat.card (upperCentralSeries (DihedralGroup 4) 2) = 8 ∧
      IsNilpotent (DihedralGroup 4) ∧ nilpotencyClass (DihedralGroup 4) = 2) ∧
    (Nat.card (center (QuaternionGroup 2)) = 2 ∧
      Nat.card (upperCentralSeries (QuaternionGroup 2) 0) = 1 ∧
      Nat.card (upperCentralSeries (QuaternionGroup 2) 1) = 2 ∧
      Nat.card (upperCentralSeries (QuaternionGroup 2) 2) = 8 ∧
      IsNilpotent (QuaternionGroup 2) ∧ nilpotencyClass (QuaternionGroup 2) = 2) ∧
    -- the list of groups of order 8 is complete
    (∀ (G : Type v) [Group G], Nat.card G = 8 →
      Eight.Five 2 (DihedralGroup 4) (QuaternionGroup 2) G) ∧
    -- (b) odd primes
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      (IsNilpotent (C (p ^ 3)) ∧ nilpotencyClass (C (p ^ 3)) = 1) ∧
      (IsNilpotent (C (p ^ 2) × C p) ∧ nilpotencyClass (C (p ^ 2) × C p) = 1) ∧
      (IsNilpotent (Fin 3 → C p) ∧ nilpotencyClass (Fin 3 → C p) = 1) ∧
      (IsNilpotent (Heis p) ∧ nilpotencyClass (Heis p) = 2) ∧
      (IsNilpotent (Model p) ∧ nilpotencyClass (Model p) = 2) ∧
      (∀ (G : Type w) [Group G], Nat.card G = p ^ 3 →
        Eight.Five p (Heis p) (Model p) G ∧ IsNilpotent G ∧
          (nilpotencyClass G = 1 ∨ nilpotencyClass G = 2))) := by
  have hC (n : ℕ) : Nat.card (C n) = n := Nat.card_zmod n
  have c8 : Nat.card (C 8) = 8 ∧ Nat.card (C 4 × C 2) = 8 ∧ Nat.card (Fin 3 → C 2) = 8 := by
    refine ⟨hC _, by rw [Nat.card_prod, hC, hC], by rw [Nat.card_fun, hC, Nat.card_fin]; rfl⟩
  have zD : center (DihedralGroup 4) = zpowers (.r 2) :=
    center_eq _ (by decide) 2 (by decide)
  have zQ : center (QuaternionGroup 2) = zpowers (.a 2) :=
    center_eq _ (by decide) 2 (by decide)
  have dD : Nat.card (center (DihedralGroup 4)) = 2 := by
    rw [zD]; exact card_zp (by omega) (by decide) (by decide)
  have dQ : Nat.card (center (QuaternionGroup 2)) = 2 := by
    rw [zQ]; exact card_zp (by omega) (by decide) (by decide)
  have d := two_step (G := DihedralGroup 4) (by rw [DihedralGroup.nat_card]) dD (by decide)
  have q := two_step (G := QuaternionGroup 2)
    (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]) dQ (by decide)
  refine ⟨fun A _ h => ?_, c8, ⟨zD, zQ⟩, d, q, fun G _ h => ?_, fun p _ odd => ?_⟩
  · have : Finite A := Nat.finite_of_card_ne_zero (by omega)
    have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨z, u0, u1, hn, hc⟩ := abelian_facts (G := A) mul_comm
    exact ⟨by rw [z, card_top, h], by rw [u0, card_bot], by rw [u1, card_top, h], hn, hc⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact ((Classification.certificate (p := 2) (G := G) (by rw [h]; norm_num)).2 rfl).1
  · have hp := (Fact.out : p.Prime)
    have five := ((Classification.certificate (p := p) (G := C (p ^ 3)) (hC _)).1 odd).1
    have ab : ∀ (A : Type) [CommGroup A], Nat.card A = p ^ 3 →
        IsNilpotent A ∧ nilpotencyClass A = 1 := by
      intro A _ h
      have : 1 < p ^ 3 := Nat.one_lt_pow (by omega) hp.one_lt
      have : Finite A := Nat.finite_of_card_ne_zero (by omega)
      have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.1 (by omega)
      exact class_abelian mul_comm
    refine ⟨ab _ five.sizes.1, ab _ five.sizes.2.1, ab _ five.sizes.2.2.1,
      nonabelian_cube five.sizes.2.2.2.1 five.noncomm.1,
      nonabelian_cube five.sizes.2.2.2.2 five.noncomm.2, fun G _ h => ?_⟩
    refine ⟨((Classification.certificate (p := p) (G := G) h).1 odd).1, ?_⟩
    by_cases comm : ∀ a b : G, a * b = b * a
    · have : 1 < p ^ 3 := Nat.one_lt_pow (by omega) hp.one_lt
      have : Finite G := Nat.finite_of_card_ne_zero (by omega)
      have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
      obtain ⟨hn, hc⟩ := class_abelian comm
      exact ⟨hn, .inl hc⟩
    · obtain ⟨hn, hc⟩ := nonabelian_cube h comm
      exact ⟨hn, .inr hc⟩

end Arche.Lessons.Sol.L6.B92
