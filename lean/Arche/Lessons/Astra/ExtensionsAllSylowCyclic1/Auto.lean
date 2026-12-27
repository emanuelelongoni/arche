import Mathlib
import Arche.Lessons.PGroups.AutOfCyclicAndRankTwo

namespace Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Auto
open Subgroup Arche.Lessons.PGroups.AutOfCyclicAndRankTwo
open scoped IsMulCommutative
variable {p e : ℕ} [Fact p.Prime] {P : Type*} [Group P] [IsCyclic P]

lemma kernel (he : 1 ≤ e) :
    Nat.card (ZMod.unitsMap (show p ∣ p^e from dvd_pow_self p (by omega))).ker = p^(e-1) := by
  have hp : p.Prime := Fact.out
  have h := Subgroup.card_ker_mul_card_of_surjective
    (ZMod.unitsMap_surjective (show p ∣ p^e from dvd_pow_self p (by omega)))
  rw [Nat.card_eq_fintype_card (α := (ZMod p)ˣ),ZMod.card_units_eq_totient,
    Nat.totient_prime hp,Nat.card_eq_fintype_card (α := (ZMod (p^e))ˣ),
    ZMod.card_units_eq_totient,Nat.totient_prime_pow hp he] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt) h

lemma power (he : 1 ≤ e) (hc : Nat.card P = p^e) (σ : MulAut P)
    (cop : (orderOf σ).Coprime p) (ne : σ ≠ 1) :
    ∃ k : ℕ, (∀ x, σ x = x^k) ∧ ¬ k ≡ 1 [MOD p] := by
  have hp : p.Prime := Fact.out
  obtain ⟨⟨φ,hφ⟩,_⟩ := (cyclic_and_rank_two hp).1 e P he hc
  obtain ⟨u,rfl⟩ := φ.surjective σ
  refine ⟨(u : ZMod (p^e)).val,hφ u,fun bad => ne ?_⟩
  let ρ := ZMod.unitsMap (show p ∣ p^e from dvd_pow_self p (by omega))
  have hu : u ∈ ρ.ker := by
    rw [MonoidHom.mem_ker]
    apply Units.ext
    change (ZMod.castHom (show p ∣ p^e from dvd_pow_self p (by omega)) (ZMod p)) (u : ZMod (p^e)) = 1
    rw [←ZMod.natCast_zmod_val (u : ZMod (p^e)), map_natCast]
    simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr bad
  have d : orderOf u ∣ p^(e-1) := by
    rw [←kernel (p := p) he,← Nat.card_zpowers]
    exact card_dvd_of_le (zpowers_le.mpr hu)
  rw [← orderOf_eq_one_iff,φ.orderOf_eq]
  rw [φ.orderOf_eq] at cop
  exact (cop.pow_right _).eq_one_of_dvd d


lemma fixed (hc : Nat.card P = p^e) (σ : MulAut P)
    {k : ℕ} (hk : ∀ x, σ x = x^k) (bad : ¬ k ≡ 1 [MOD p]) : ∀ x, σ x = x → x = 1 := by
  have hp : p.Prime := Fact.out
  have : Finite P := Nat.finite_of_card_ne_zero (hc ▸ (pow_pos hp.pos _).ne')
  let D : Subgroup P := σ.toMonoidHom.eqLocus (MonoidHom.id P)
  have db : D = ⊥ := by
    by_contra dn
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp (hc ▸ D.card_subgroup_dvd_card)
    have ip : i ≠ 0 := by
      rintro rfl
      exact dn (Subgroup.card_eq_one.mp (by simpa using hi))
    obtain ⟨z,oz⟩ := exists_prime_orderOf_dvd_card' (G := D) p (hi ▸ dvd_pow_self p ip)
    have he : σ z = z := z.property
    rw [hk] at he
    apply bad
    rw [← oz,←Subgroup.orderOf_coe,← pow_eq_pow_iff_modEq,pow_one]
    exact he
  intro x hx
  have m : x ∈ D := hx
  rwa [db,mem_bot] at m

theorem certificate (he : 1 ≤ e) (hc : Nat.card P = p^e) :
    (p = 2 → IsPGroup 2 (MulAut P)) ∧
    ∀ σ : MulAut P, (orderOf σ).Coprime p → σ ≠ 1 →
      (∃ k : ℕ, (∀ x, σ x = x ^ k) ∧ ¬ k ≡ 1 [MOD p]) ∧
      (∀ k : ℤ, (∀ x, σ x = x ^ k) →
        ¬ k ≡ 1 [ZMOD (p:ℤ)] ∧ ∀ x, σ x * x⁻¹ = x ^ (k-1)) ∧
      (∀ x, σ x = x ↔ x = 1) ∧
      (∃ δ : MulAut P, ∀ x, δ x = σ x * x⁻¹) ∧
      Function.Surjective (fun x => σ x * x⁻¹) := by
  have hp : p.Prime := Fact.out
  have : Finite P := Nat.finite_of_card_ne_zero (hc ▸ (pow_pos hp.pos _).ne')
  constructor
  · rintro rfl
    apply IsPGroup.of_card (n := e-1)
    rw [IsCyclic.card_mulAut,hc,Nat.totient_prime_pow hp he]
    simp
  intro σ cop ne
  obtain ⟨k,hk,bad⟩ := power he hc σ cop ne
  have fx := fixed hc σ hk bad
  refine ⟨⟨k,hk,bad⟩,?_,fun x => ⟨fx x,fun e => by simp [e]⟩,?_⟩
  · intro j hj
    refine ⟨?_,fun x => by rw [hj,zpow_sub,zpow_one]⟩
    obtain ⟨z,oz⟩ := exists_prime_orderOf_dvd_card' (G := P) p (hc ▸ dvd_pow_self p (by omega))
    intro h
    have zz : σ z = z := by
      rw [hj]
      rw [← oz] at h
      simpa using (zpow_eq_zpow_iff_modEq (x := z)).mpr h
    rw [fx z zz,orderOf_one] at oz
    exact hp.ne_one oz.symm
  · let : CommGroup P := IsCyclic.commGroup
    let δ : P →* P := {
      toFun := fun x => σ x * x⁻¹
      map_one' := by simp
      map_mul' := fun x y => by simp only [map_mul,mul_inv_rev]; ac_rfl }
    have inj : Function.Injective δ := by
      apply (MonoidHom.ker_eq_bot_iff _).mp
      apply eq_bot_iff.mpr
      intro x hx
      exact fx x (mul_inv_eq_one.mp hx)
    have bij := Function.Injective.bijective_of_finite inj
    exact ⟨⟨MulEquiv.ofBijective δ bij,fun _ => rfl⟩,bij.2⟩

end Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Auto
