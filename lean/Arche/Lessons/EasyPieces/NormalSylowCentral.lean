import Mathlib

/-! Certificate of `x.grp.extensions.all-sylow-cyclic.06.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.NormalSylowCentral

open scoped commutatorElement

theorem main {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime)
    (P : Sylow p G) (hP_normal : (P : Subgroup G).Normal)
    (hpG' : ¬ p ∣ Nat.card (commutator G)) :
    (∀ g x : G, x ∈ P → ⁅g, x⁆ = g * x * g⁻¹ * x⁻¹) ∧
    (∀ g x : G, x ∈ P → ⁅g, x⁆ ∈ (P : Subgroup G)) ∧
    (∀ g x : G, x ∈ P → ⁅g, x⁆ ∈ commutator G) ∧
    ((P : Subgroup G) ⊓ commutator G = ⊥) ∧
    (∀ g x : G, x ∈ P → ⁅g, x⁆ = 1) ∧
    (∀ g x : G, x ∈ P → g * x = x * g) ∧
    ((P : Subgroup G) ≤ Subgroup.center G) := by
  have _ : Fact p.Prime := ⟨hp⟩
  -- [g, x] = (g x g⁻¹) x⁻¹
  have hcomm_eq : ∀ g x : G, x ∈ P → ⁅g, x⁆ = g * x * g⁻¹ * x⁻¹ := fun g x _ =>
    commutatorElement_def g x
  -- [g, x] lies in P
  have hmemP : ∀ g x : G, x ∈ P → ⁅g, x⁆ ∈ (P : Subgroup G) := by
    intro g x hx
    rw [commutatorElement_def]
    exact (P : Subgroup G).mul_mem (hP_normal.conj_mem x hx g)
      ((P : Subgroup G).inv_mem hx)
  -- [g, x] lies in G'
  have hmemG' : ∀ g x : G, x ∈ P → ⁅g, x⁆ ∈ commutator G := by
    intro g x _
    exact Subgroup.commutator_mem_commutator (by simp) (by simp)
  -- P ∩ G' = {e}
  have hinter : (P : Subgroup G) ⊓ commutator G = ⊥ := by
    let I : Subgroup G := (P : Subgroup G) ⊓ commutator G
    have hdvdP : Nat.card I ∣ Nat.card (P : Subgroup G) :=
      Subgroup.card_dvd_of_le inf_le_left
    have hdvdG' : Nat.card I ∣ Nat.card (commutator G) :=
      Subgroup.card_dvd_of_le inf_le_right
    have hcardP : Nat.card (P : Subgroup G) =
        p ^ Nat.factorization (Nat.card G) p :=
      P.card_eq_multiplicity
    have hcop : Nat.Coprime (Nat.card (P : Subgroup G)) (Nat.card (commutator G)) := by
      rw [hcardP]
      exact (hp.coprime_pow_of_not_dvd hpG').symm
    have hcardI : Nat.card I = 1 := Nat.eq_one_of_dvd_coprimes hcop hdvdP hdvdG'
    exact Subgroup.card_eq_one.mp hcardI
  -- [g, x] = 1
  have hcomm_one : ∀ g x : G, x ∈ P → ⁅g, x⁆ = 1 := by
    intro g x hx
    have hmem : ⁅g, x⁆ ∈ (P : Subgroup G) ⊓ commutator G :=
      ⟨hmemP g x hx, hmemG' g x hx⟩
    rw [hinter] at hmem
    simpa using hmem
  -- g x = x g
  have hcommute : ∀ g x : G, x ∈ P → g * x = x * g := by
    intro g x hx
    exact (commutatorElement_eq_one_iff_mul_comm).mp (hcomm_one g x hx)
  -- P is central
  have hcenter : (P : Subgroup G) ≤ Subgroup.center G := by
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro g
    exact hcommute g x hx
  exact ⟨hcomm_eq, hmemP, hmemG', hinter, hcomm_one, hcommute, hcenter⟩

end Arche.Lessons.EasyPieces.NormalSylowCentral
