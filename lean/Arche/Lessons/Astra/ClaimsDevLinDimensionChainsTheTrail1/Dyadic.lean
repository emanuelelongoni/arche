import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.GroupTheory.Torsion

namespace Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail1.Dyadic

noncomputable section
open AddSubgroup Function
abbrev C := AddCircle (1 : ℚ)
abbrev D := AddCommGroup.primaryComponent C 2

lemma denominator (q : ℚ) : (q : C) ∈ D ↔ ∃ n : ℕ, q.den = 2 ^ n := by
  have h : addOrderOf (q : C) = q.den := by
    simpa using (AddCircle.addOrderOf_coe_rat (p := (1 : ℚ)) (q := q))
  rw [AddCommGroup.mem_primaryComponent_iff_addOrderOf, h]

/-- The clock hand at 1/2^n, viewed in the 2-primary subgroup of ℚ/ℤ. -/
def hand (n : ℕ) : D :=
  ⟨((1 / (↑(2 ^ n : ℕ)) : ℚ) : C), AddCommGroup.mem_primaryComponent_iff_addOrderOf.mpr
    ⟨n, AddCircle.addOrderOf_period_div (by positivity)⟩⟩

lemma hand_order (n : ℕ) : addOrderOf (hand n) = 2 ^ n := by
  rw [← addOrderOf_injective D.subtype D.subtype_injective]
  exact AddCircle.addOrderOf_period_div (by positivity)

lemma level (x : D) : ∃ n : ℕ, addOrderOf x = 2 ^ n := by
  rw [← addOrderOf_injective D.subtype D.subtype_injective]
  exact AddCommGroup.mem_primaryComponent_iff_addOrderOf.mp x.property

lemma multiple {x : D} {n : ℕ} (h : addOrderOf x ∣ 2 ^ n) :
    ∃ k : ℕ, k • hand n = x := by
  rw [← addOrderOf_injective D.subtype D.subtype_injective,
    addOrderOf_dvd_iff_nsmul_eq_zero] at h
  obtain ⟨k, -, hk⟩ := (AddCircle.nsmul_eq_zero_iff (by positivity)).mp h
  rw [AddCircle.natCast_div_mul_eq_nsmul] at hk
  exact ⟨k, Subtype.ext hk⟩

lemma ladder {i j : ℕ} (h : i ≤ j) : hand i ∈ zmultiples (hand j) := by
  obtain ⟨k, hk⟩ := multiple (x := hand i) (n := j) (by rw [hand_order]; exact pow_dvd_pow _ h)
  exact hk ▸ (zmultiples (hand j)).nsmul_mem (mem_zmultiples _) k

lemma generates {x : D} {n : ℕ} (h : addOrderOf x = 2 ^ n) :
    zmultiples x = zmultiples (hand n) := by
  obtain ⟨k, hk⟩ := multiple (n := n) (dvd_of_eq h)
  have incl : zmultiples x ≤ zmultiples (hand n) :=
    zmultiples_le.mpr (hk ▸ (zmultiples (hand n)).nsmul_mem (mem_zmultiples _) k)
  apply SetLike.coe_injective
  refine Set.eq_of_subset_of_ncard_le incl ?_ ?_
  · change Nat.card (zmultiples (hand n)) ≤ Nat.card (zmultiples x)
    rw [Nat.card_zmultiples, Nat.card_zmultiples, hand_order, h]
  · apply Set.finite_of_ncard_ne_zero
    change Nat.card (zmultiples (hand n)) ≠ 0
    rw [Nat.card_zmultiples, hand_order]
    positivity

lemma proper (H : AddSubgroup D) (hne : H ≠ ⊤) :
    ∃ n : ℕ, H = zmultiples (hand n) ∧ Nat.card H = 2 ^ n ∧ Finite H := by
  classical
  have missing : ∃ n, hand n ∉ H := by
    by_contra! h
    apply hne
    apply top_unique
    intro x _
    obtain ⟨n, hn⟩ := level x
    obtain ⟨k, rfl⟩ := multiple (n := n) (dvd_of_eq hn)
    exact H.nsmul_mem (h n) k
  have h0 : hand 0 = 0 := by
    have h := addOrderOf_nsmul_eq_zero (hand 0)
    simpa [hand_order] using h
  have hmiss := Nat.find_spec missing
  obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find missing ≠ 0 from fun e => hmiss (by rw [e, h0]; exact H.zero_mem))
  rw [he] at hmiss
  have hn : hand n ∈ H := not_not.mp (Nat.find_min missing (by omega))
  have eq : H = zmultiples (hand n) := by
    refine le_antisymm ?_ (zmultiples_le.mpr hn)
    intro x hx
    obtain ⟨j, hj⟩ := level x
    have hjH := zmultiples_le.mpr hx
    rw [generates hj] at hjH
    have le : j ≤ n := le_of_not_gt fun h => hmiss (hjH (ladder h))
    obtain ⟨k, rfl⟩ := multiple (n := j) (dvd_of_eq hj)
    exact (zmultiples (hand n)).nsmul_mem (ladder le) k
  have card : Nat.card H = 2 ^ n := by rw [eq, Nat.card_zmultiples, hand_order]
  exact ⟨n, eq, card, Nat.finite_of_card_ne_zero (by rw [card]; positivity)⟩

lemma halve (n : ℕ) : hand (n+1) + hand (n+1) = hand n := by
  apply Subtype.ext
  change ((↑(1 / (↑(2 ^ (n + 1) : ℕ)) : ℚ) : C) + _) = _
  simp only [hand, ← AddCircle.coe_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, pow_succ]
  congr 1
  field_simp
  ring

theorem m5 :
    (∀ q : ℚ, (q : C) ∈ D ↔ ∃ n : ℕ, q.den = 2 ^ n) ∧
    (∀ H : AddSubgroup D, H ≠ ⊤ →
      ∃ n : ℕ, H = zmultiples (hand n) ∧ Nat.card H = 2 ^ n ∧ Finite H) ∧
    Infinite D ∧
    (∀ f : D →+ D, Injective f → Surjective f) ∧
    Surjective (fun x : D => x + x) ∧ ¬Injective (fun x : D => x + x) ∧
    Injective (fun x : ℤ => x + x) ∧ ¬Surjective (fun x : ℤ => x + x) := by
  have hi : Injective hand := by
    intro i j h
    apply (pow_right_strictMono₀ (show (1 : ℕ) < 2 by decide)).injective
    simpa only [hand_order] using congrArg addOrderOf h
  have : Infinite D := Infinite.of_injective hand hi
  refine ⟨denominator, proper, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    apply AddMonoidHom.range_eq_top.mp
    by_contra h
    obtain ⟨_, _, _, hfin⟩ := proper f.range h
    have : Finite D := Finite.of_injective f.rangeRestrict
      (fun _ _ h => hf (congrArg Subtype.val h))
    exact not_finite D
  · intro x
    obtain ⟨n, hn⟩ := level x
    obtain ⟨k, rfl⟩ := multiple (n := n) (dvd_of_eq hn)
    exact ⟨k • hand (n+1), by dsimp only; rw [← smul_add, halve]⟩
  · intro h
    have h0 := addOrderOf_nsmul_eq_zero (hand 0)
    have hz : hand 0 = 0 := by simpa [hand_order] using h0
    exact Nat.one_ne_zero (hi (h (show hand (0+1) + hand (0+1) = hand 0 + hand 0 by
      rw [halve, hz, add_zero])))
  · intro x y h
    dsimp at h
    omega
  · intro h
    obtain ⟨x, hx⟩ := h 1
    dsimp at hx
    omega

end
end Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail1.Dyadic
