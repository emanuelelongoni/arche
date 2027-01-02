import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# Passing a Sylow subgroup down to a subgroup

A subgroup `H` acts on the left cosets of a subgroup `P` of full `p`-power order. The number of the
cosets is prime to `p`, so one orbit has a size prime to `p`, and the stabiliser of a coset in it
carries the whole power of `p` in `|H|`.
-/

namespace Arche.Lessons.Catalogue.Sylow.DescentToSubgroup

open MulAction Subgroup

variable {G : Type*} [Group G]

/-- The conjugate `gPg⁻¹`. -/
abbrev conj (g : G) (P : Subgroup G) : Subgroup G := P.map (MulAut.conj g).toMonoidHom

theorem mem_conj {g x : G} {P : Subgroup G} : x ∈ conj g P ↔ g⁻¹ * x * g ∈ P := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [mul_assoc] using hy
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

/-- The stabiliser of `gP` in `H` is `H ∩ gPg⁻¹`. -/
theorem stabilizer_coset (H P : Subgroup G) (g : G) :
    stabilizer H (g : G ⧸ P) = (H ⊓ conj g P).subgroupOf H := by
  ext h
  rw [mem_stabilizer_iff, mem_subgroupOf, mem_inf, mem_conj]
  change ((h.1 * g : G) : G ⧸ P) = g ↔ _
  rw [eq_comm, QuotientGroup.eq]
  simp [mul_assoc]

/-- If `p` does not divide the size of a finite set, it does not divide the size of some orbit. For a prime `p` this says
that a set of size prime to `p` has an orbit of size prime to `p`. -/
theorem exists_orbit {A X : Type*} [Group A] [MulAction A X] [Finite X] {p : ℕ}
    (h : ¬ p ∣ Nat.card X) : ∃ x : X, ¬ p ∣ Nat.card (orbit A x) := by
  classical
  by_contra! hc
  apply h
  have : Fintype (Quotient (orbitRel A X)) := Fintype.ofFinite _
  rw [Nat.card_congr (selfEquivSigmaOrbits A X), Nat.card_sigma]
  exact Finset.dvd_sum fun ω _ => hc _

/-- The first claim, by the action of `H` on the cosets of `P`. -/
theorem exists_full_intersection [Finite G] {p n m a b : ℕ} [hp : Fact p.Prime]
    (hG : Nat.card G = p ^ n * m) (hm : ¬ p ∣ m) (P : Subgroup G) (hP : Nat.card P = p ^ n)
    (H : Subgroup G) (hH : Nat.card H = p ^ a * b) (hb : ¬ p ∣ b) :
    ∃ g : G, Nat.card (H ⊓ conj g P : Subgroup G) = p ^ a := by
  have hX : Nat.card (G ⧸ P) = m := by
    have h1 := P.card_mul_index
    rw [hP, hG] at h1
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos n) h1
  obtain ⟨x, hx⟩ := exists_orbit (A := H) (X := G ⧸ P) (p := p) (by rwa [hX])
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  refine ⟨g, ?_⟩
  have h1 : Nat.card (orbit H (g : G ⧸ P)) * Nat.card (H ⊓ conj g P : Subgroup G) = p ^ a * b := by
    rw [← hH, ← Nat.card_congr (orbitProdStabilizerEquivGroup H (g : G ⧸ P)), Nat.card_prod,
      stabilizer_coset, Nat.card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv]
  have h2 : Nat.card (H ⊓ conj g P : Subgroup G) ∣ p ^ n := by
    have := Subgroup.card_dvd_of_le (inf_le_right : H ⊓ conj g P ≤ conj g P)
    rwa [Nat.card_congr (P.equivMapOfInjective _ (MulAut.conj g).injective).symm.toEquiv, hP] at this
  obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow hp.out).1 h2
  rw [hc] at h1 ⊢
  -- Compare the powers of `p` in `|O| p ^ c = p ^ a b`.
  apply Nat.dvd_antisymm
  · exact (Nat.Coprime.pow_left c ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hb)).dvd_of_dvd_mul_right
      (h1 ▸ dvd_mul_left _ _)
  · exact (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hx)).dvd_of_dvd_mul_left
      (h1 ▸ dvd_mul_right _ _)

/-- Atom: `grp.sylow.sylow-descends-to-subgroup.proof-orbits-on-cosets`. -/
theorem sylow_descends_to_subgroup :
    (∀ {G : Type*} [Group G] [Finite G] {p n m : ℕ} [Fact p.Prime]
      (_ : Nat.card G = p ^ n * m) (_ : ¬ p ∣ m) (P : Subgroup G) (_ : Nat.card P = p ^ n)
      (H : Subgroup G),
      (∀ {a b : ℕ}, Nat.card H = p ^ a * b → ¬ p ∣ b →
        ∃ g : G, Nat.card (H ⊓ conj g P : Subgroup G) = p ^ a ∧
          ∃ S : Sylow p H, (S : Subgroup H) = (H ⊓ conj g P).subgroupOf H) ∧
      (IsPGroup p H → ∃ g : G, H ≤ conj g P)) ∧
    -- The conjugate cannot be dropped: two subgroups of order `2` of `S₃` meet trivially.
    (Nat.card (Equiv.Perm (Fin 3)) = 2 ^ 1 * 3 ∧
      Nat.card (zpowers (Equiv.swap (0 : Fin 3) 1)) = 2 ^ 1 ∧
      Nat.card (zpowers (Equiv.swap (0 : Fin 3) 2)) = 2 ^ 1 ∧
      zpowers (Equiv.swap (0 : Fin 3) 1) ⊓ zpowers (Equiv.swap (0 : Fin 3) 2) = ⊥) := by
  constructor
  · intro G _ _ p n m hp hG hm P hP H
    constructor
    · intro a b hH hb
      obtain ⟨g, hg⟩ := exists_full_intersection hG hm P hP H hH hb
      have hb0 : b ≠ 0 := by rintro rfl; exact hb (dvd_zero p)
      have hc : Nat.card ((H ⊓ conj g P).subgroupOf H) = p ^ (Nat.card H).factorization p := by
        rw [Nat.card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv, hg, hH,
          Nat.factorization_mul (pow_pos hp.out.pos a).ne' hb0,
          add_apply, Nat.factorization_eq_zero_of_not_dvd hb, hp.out.factorization_pow]
        simp
      exact ⟨g, hg, Sylow.ofCard _ hc, rfl⟩
    · intro hH
      obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 hH
      obtain ⟨g, hg⟩ := exists_full_intersection hG hm P hP H (b := 1) (by rw [ha, mul_one])
        hp.out.not_dvd_one
      refine ⟨g, ?_⟩
      rw [← inf_eq_left]
      exact Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hg, ha])
  · have h1 : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 := orderOf_eq_prime (by decide) (by decide)
    have h2 : orderOf (Equiv.swap (0 : Fin 3) 2) = 2 := orderOf_eq_prime (by decide) (by decide)
    refine ⟨by rw [Nat.card_perm, Nat.card_fin]; rfl, by rw [Nat.card_zpowers, h1]; rfl,
      by rw [Nat.card_zpowers, h2]; rfl, ?_⟩
    rw [eq_bot_iff]
    rintro x ⟨hx, hy⟩
    have hx' : x ∈ zpowers (Equiv.swap (0 : Fin 3) 1) := hx
    have hy' : x ∈ zpowers (Equiv.swap (0 : Fin 3) 2) := hy
    rw [mem_zpowers_iff_mem_range_orderOf, h1] at hx'
    rw [mem_zpowers_iff_mem_range_orderOf, h2] at hy'
    clear hx hy h1 h2
    rw [mem_bot]
    revert x
    decide

end Arche.Lessons.Catalogue.Sylow.DescentToSubgroup
