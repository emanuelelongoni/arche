import Arche.Lessons.PGroups.SubgroupCounts

namespace Arche.Lessons.Astra.PgroupsCountingSubgroups1.Conjugation

open Subgroup Arche.Lessons.PGroups.SubgroupCounts

theorem certificate {p n : ℕ} (hp : p.Prime) (G : Type*) [Group G]
    (hG : Nat.card G = p ^ n) :
    (∀ k ≤ n, Nat.card {N : Subgroup G // N.Normal ∧ Nat.card N = p ^ k} ≡ 1 [MOD p] ∧
      ∃ N : Subgroup G, N.Normal ∧ Nat.card N = p ^ k) ∧
    (∀ d, d ∣ Nat.card G → ∃ N : Subgroup G, N.Normal ∧ Nat.card N = d) := by
  have : Finite G := (Nat.card_pos_iff.mp (hG.symm ▸ pow_pos hp.pos n)).2
  suffices main : ∀ k ≤ n, Nat.card {N : Subgroup G // N.Normal ∧ Nat.card N = p ^ k} ≡ 1 [MOD p] ∧
      ∃ N : Subgroup G, N.Normal ∧ Nat.card N = p ^ k by
    refine ⟨main,fun d hd => ?_⟩
    obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow hp).mp (hG ▸ hd)
    exact (main k hk).2
  intro k hk
  have total := (pairs_with_maximal_subgroups hp n G hG).modEq k hk
  -- Same conjugation action as in SubgroupCounts.conjugation, but use the
  -- fixed-point congruence in the opposite direction, starting from the pair count.
  have := Fact.mk hp
  let conj (g : G) (H : Subgroup G) : Subgroup G := H.map (MulAut.conj g).toMonoidHom
  have mem {g x : G} {H : Subgroup G} : x ∈ conj g H ↔ g⁻¹ * x * g ∈ H := by
    constructor
    · rintro ⟨h, hh, rfl⟩
      change g⁻¹ * (g * h * g⁻¹) * g ∈ H
      simpa [mul_assoc] using hh
    · intro h
      refine ⟨_, h, ?_⟩
      change g * (g⁻¹ * x * g) * g⁻¹ = x
      group
  -- `G` acts by conjugation on its subgroups of order `p ^ k`
  let S := {H : Subgroup G // Nat.card H = p ^ k}
  let _ : MulAction G S :=
    { smul := fun g H => ⟨conj g H.1,
        (card_map_of_injective (MulAut.conj g).injective).trans H.2⟩
      one_smul := fun H => Subtype.ext (Subgroup.ext fun x => by
        change x ∈ conj 1 H.1 ↔ _
        rw [mem]; simp)
      mul_smul := fun a b H => Subtype.ext (Subgroup.ext fun x => by
        change x ∈ conj (a * b) H.1 ↔ x ∈ conj a (conj b H.1)
        rw [mem, mem, mem]
        simp [mul_assoc]) }
  -- the fixed points are the normal subgroups
  have fixed (H : S) : H ∈ MulAction.fixedPoints G S ↔ H.1.Normal := by
    constructor
    · intro h
      refine ⟨fun x hx g => ?_⟩
      have e : conj g H.1 = H.1 := congrArg Subtype.val (h g)
      rw [← e, mem]
      simpa [mul_assoc] using hx
    · intro h g
      refine Subtype.ext (Subgroup.ext fun x => ?_)
      change x ∈ conj g H.1 ↔ _
      rw [mem]
      simpa using (h.mem_comm_iff (a := g⁻¹ * x) (b := g))
  have cong := (IsPGroup.of_card hG).card_modEq_card_fixedPoints S
  let e : MulAction.fixedPoints G S ≃ {N : Subgroup G // N.Normal ∧ Nat.card N = p ^ k} :=
    { toFun := fun H => ⟨H.1.1, (fixed H.1).1 H.2, H.1.2⟩
      invFun := fun N => ⟨⟨N.1, N.2.2⟩, (fixed _).2 N.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e] at cong
  have normalCount := cong.symm.trans total
  refine ⟨normalCount,?_⟩
  have pos : 0 < Nat.card {N : Subgroup G // N.Normal ∧ Nat.card N = p ^ k} := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h] at normalCount
    exact hp.one_lt.ne' (Nat.dvd_one.mp (Nat.modEq_zero_iff_dvd.mp normalCount.symm))
  obtain ⟨⟨N,hN⟩⟩ := (Nat.card_pos_iff.mp pos).1
  exact ⟨N,hN⟩

end Arche.Lessons.Astra.PgroupsCountingSubgroups1.Conjugation
