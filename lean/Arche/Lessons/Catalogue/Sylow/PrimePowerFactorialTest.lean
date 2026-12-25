import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic

/-! A group of order `p ^ k * m` is not simple if `p ^ k` does not divide `(m - 1)!`. -/

set_option autoImplicit false

namespace Arche.Lessons.Catalogue.Sylow.PrimePowerFactorialTest

open Subgroup

variable {G : Type*} [Group G] {p k m : ℕ}

/-- A Sylow `p`-subgroup of a group of order `p ^ k * m`, with `m` prime to `p`, has order `p ^ k`
and index `m`. -/
lemma sylow [Finite G] (hp : p.Prime) (hG : Nat.card G = p ^ k * m) (hm : ¬ p ∣ m)
    (S : Sylow p G) : Nat.card S.toSubgroup = p ^ k ∧ S.toSubgroup.index = m := by
  have := Fact.mk hp
  have h0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  have h1 : Nat.card S.toSubgroup = p ^ k := by
    have h2 := S.card_eq_multiplicity
    rwa [hG, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) h0, add_apply,
      hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hm,
      add_zero] at h2
  refine ⟨h1, ?_⟩
  have h2 := S.toSubgroup.card_mul_index
  rw [h1, hG] at h2
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) h2

/-- The action on the left cosets of a subgroup `S` of index `m` embeds the quotient by its core in
the group of permutations of `m` points, so the index of the core divides `m!`. -/
lemma index_core (S : Subgroup G) [S.FiniteIndex] : S.normalCore.index ∣ S.index.factorial := by
  rw [normalCore_eq_ker, index_ker]
  refine (card_subgroup_dvd_card _).trans ?_
  rw [Nat.card_perm, ← index]

lemma factorial (hm : 1 < m) : m.factorial = m * (m - 1).factorial :=
  (Nat.mul_factorial_pred (by omega)).symm

/-- Atom: `grp.sylow.prime-power-factorial-test.proof-act-on-cosets`. If `G` is simple, its action on
the `m` cosets of a Sylow `p`-subgroup is faithful, so `p ^ k * m` divides `m * (m - 1)!`. -/
theorem byCosets (hp : p.Prime) (_hk : 1 ≤ k) (hG : Nat.card G = p ^ k * m) (hm : ¬ p ∣ m)
    (h1 : 1 < m) (hd : ¬ p ^ k ∣ (m - 1).factorial) : ¬ IsSimpleGroup G := by
  intro hs
  have : Finite G := Nat.finite_of_card_ne_zero
    (by rw [hG]; exact (Nat.mul_pos (pow_pos hp.pos k) (by omega)).ne')
  obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow p G))
  obtain ⟨-, hi⟩ := sylow hp hG hm S
  let φ : G →* Equiv.Perm (G ⧸ S.toSubgroup) := MulAction.toPermHom G (G ⧸ S.toSubgroup)
  have hle : φ.ker ≤ S.toSubgroup := by
    rw [← normalCore_eq_ker]; exact normalCore_le _
  have hker : φ.ker = ⊥ := by
    refine (φ.normal_ker.eq_bot_or_eq_top).resolve_right fun h => ?_
    rw [h, top_le_iff] at hle
    rw [hle, index_top] at hi
    omega
  have h2 := card_dvd_of_injective φ ((MonoidHom.ker_eq_bot_iff φ).mp hker)
  rw [Nat.card_perm, ← index, hi, hG, factorial h1, mul_comm] at h2
  exact hd (Nat.dvd_of_mul_dvd_mul_left (by omega) h2)

/-- The core of a Sylow `p`-subgroup is a normal `p`-subgroup of order at least `p ^ (k - e)`, where
`p ^ e` is the largest power of `p` that divides `m!`. -/
lemma core [Finite G] (hp : p.Prime) (hG : Nat.card G = p ^ k * m) (hm : ¬ p ∣ m) (S : Sylow p G)
    {e : ℕ} (he : ¬ p ^ (e + 1) ∣ m.factorial) :
    S.toSubgroup.normalCore.Normal ∧ IsPGroup p S.toSubgroup.normalCore ∧
      p ^ (k - e) ≤ Nat.card S.toSubgroup.normalCore := by
  have := Fact.mk hp
  obtain ⟨-, hi⟩ := sylow hp hG hm S
  have hpg : IsPGroup p S.toSubgroup.normalCore := S.isPGroup.to_le (normalCore_le _)
  refine ⟨inferInstance, hpg, ?_⟩
  obtain ⟨c, hc⟩ := hpg.exists_card_eq
  rw [hc]
  refine Nat.pow_le_pow_right hp.pos ?_
  by_contra hlt
  have h1 := S.toSubgroup.normalCore.card_mul_index
  have h2 : p ^ (k - c) ∣ S.toSubgroup.normalCore.index := by
    refine Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos c) ?_
    rw [← pow_add, Nat.add_sub_cancel' (by omega), ← hc, h1, hG]
    exact dvd_mul_right _ _
  exact he ((pow_dvd_pow p (by omega)).trans (h2.trans (hi ▸ index_core S.toSubgroup)))

/-- Atom: `grp.sylow.prime-power-factorial-test.proof-core-of-the-sylow`. The powers of `p` that
divide `m!` are those that divide `(m - 1)!`, so the core of a Sylow `p`-subgroup is not trivial. -/
theorem byCore (hp : p.Prime) (_hk : 1 ≤ k) (hG : Nat.card G = p ^ k * m) (hm : ¬ p ∣ m)
    (h1 : 1 < m) (hd : ¬ p ^ k ∣ (m - 1).factorial) : ¬ IsSimpleGroup G := by
  intro hs
  have : Finite G := Nat.finite_of_card_ne_zero
    (by rw [hG]; exact (Nat.mul_pos (pow_pos hp.pos k) (by omega)).ne')
  obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow p G))
  have same (i : ℕ) : p ^ i ∣ m.factorial ↔ p ^ i ∣ (m - 1).factorial := by
    rw [factorial h1]
    exact ((hp.coprime_iff_not_dvd.mpr hm).pow_left i).dvd_mul_left
  -- `p ^ e` is the largest power of `p` that divides `m!`
  obtain ⟨e, he, he'⟩ : ∃ e, p ^ e ∣ m.factorial ∧ ¬ p ^ (e + 1) ∣ m.factorial :=
    ⟨_, Nat.ordProj_dvd _ p, Nat.pow_succ_factorization_not_dvd (Nat.factorial_ne_zero m) hp⟩
  have hek : e < k := by
    by_contra h
    exact hd ((pow_dvd_pow p (by omega)).trans ((same e).mp he))
  obtain ⟨hn, -, hc⟩ := core hp hG hm S he'
  rcases hn.eq_bot_or_eq_top with h | h
  · rw [h, card_bot] at hc
    exact absurd hc (not_le.mpr (Nat.one_lt_pow (by omega) hp.one_lt))
  · have h2 := normalCore_le S.toSubgroup
    rw [h, top_le_iff] at h2
    have h3 := (sylow hp hG hm S).2
    rw [h2, index_top] at h3
    omega

end Arche.Lessons.Catalogue.Sylow.PrimePowerFactorialTest
