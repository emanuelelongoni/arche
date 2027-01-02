import Arche.Lessons.CertFour.AbFinite.Shared
import Arche.Lessons.CertFour.AbFinite.PowerOfExponent

set_option autoImplicit false

namespace Arche.Lessons.CertFour.AbFinite.CoprimeSplitting

open Subgroup Monoid Shared

universe u
variable {A : Type u} [CommGroup A]

/-- Arithmetic of part 3: orders `x`, `y` with product `mn`, `x` prime to `n` and `y` prime to `m`. -/
theorem sizes {m n x y : ℕ} (hm : 0 < m) (hn : 0 < n) (prod : x * y = m * n)
    (hx : Nat.Coprime x n) (hy : Nat.Coprime y m) : x = m ∧ y = n := by
  have xm : x ∣ m := hx.dvd_of_dvd_mul_right (prod ▸ Dvd.intro _ rfl)
  have yn : y ∣ n := hy.dvd_of_dvd_mul_left (prod ▸ Dvd.intro_left _ rfl)
  obtain ⟨a, rfl⟩ := xm
  obtain ⟨b, rfl⟩ := yn
  have ab : a * b = 1 := by
    have h : (x * y) * (a * b) = (x * y) * 1 := by rw [mul_one]; nlinarith [prod]
    exact Nat.eq_of_mul_eq_mul_left (by
      rcases Nat.eq_zero_or_pos (x * y) with h0 | h0
      · rcases Nat.mul_eq_zero.mp h0 with h | h <;> simp [h] at hm hn
      · exact h0) h
  have ha := Nat.eq_one_of_mul_eq_one_right ab
  have hb := Nat.eq_one_of_mul_eq_one_left ab
  simp [ha, hb]

/-- A finite `A[k]` has order prime to `l` when `k` is: its order divides a power of `k`. -/
theorem killed_coprime [Finite A] {k l : ℕ} (hk : 0 < k) (h : Nat.Coprime k l) :
    Nat.Coprime (Nat.card (killed A k)) l := by
  obtain ⟨s, hs⟩ := PowerOfExponent.card_dvd_pow (G := killed A k) hk
    fun x => Subtype.ext (mem_killed.mp x.2)
  exact (h.pow_left s).coprime_dvd_left hs

/-- grp.abelian.coprime-splitting.proof-bezout. -/
theorem by_bezout (A : Type u) [CommGroup A] (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (cop : Nat.Coprime m n) (kills : ∀ a : A, a ^ (m * n) = 1) (u v : ℤ)
    (bez : 1 = u * m + v * n) :
    (InternalProduct (killed A m) (killed A n) ∧
      ∀ a : A, a ^ (v * n) ∈ killed A m ∧ a ^ (u * m) ∈ killed A n ∧
        a ^ (v * n) * a ^ (u * m) = a ∧
        ∀ b ∈ killed A m, ∀ c ∈ killed A n, a = b * c → b = a ^ (v * n) ∧ c = a ^ (u * m)) ∧
    (killed A m = powers A n ∧ killed A n = powers A m) ∧
    (Finite A → Nat.card A = m * n → Nat.card (killed A m) = m ∧ Nat.card (killed A n) = n) := by
  have split (a : A) : a ^ (v * n) * a ^ (u * m) = a := by
    rw [← zpow_add, add_comm, ← bez, zpow_one]
  have inM (a : A) : a ^ (v * n) ∈ killed A m := by
    rw [mem_killed, ← zpow_natCast, ← zpow_mul,
      show v * n * m = ((m * n : ℕ) : ℤ) * v by push_cast; ring, zpow_mul, zpow_natCast,
      kills, one_zpow]
  have inN (a : A) : a ^ (u * m) ∈ killed A n := by
    rw [mem_killed, ← zpow_natCast, ← zpow_mul,
      show u * m * n = ((m * n : ℕ) : ℤ) * u by push_cast; ring, zpow_mul, zpow_natCast,
      kills, one_zpow]
  have deadM {a : A} (h : a ∈ killed A m) : a ^ (u * m) = 1 := by
    rw [mul_comm, zpow_mul, zpow_natCast, mem_killed.mp h, one_zpow]
  have deadN {a : A} (h : a ∈ killed A n) : a ^ (v * n) = 1 := by
    rw [mul_comm, zpow_mul, zpow_natCast, mem_killed.mp h, one_zpow]
  have prod : InternalProduct (killed A m) (killed A n) := by
    refine internal_of (fun a => ⟨_, inM a, _, inN a, split a⟩) fun a h k => ?_
    rw [← split a, deadM h, deadN k, one_mul]
  refine ⟨⟨prod, fun a => ⟨inM a, inN a, split a, ?_⟩⟩, ⟨?_, ?_⟩, ?_⟩
  · intro b hb c hc e
    have := prod.bijective.injective (a₁ := (⟨b, hb⟩, ⟨c, hc⟩))
      (a₂ := (⟨_, inM a⟩, ⟨_, inN a⟩)) (e.symm.trans (split a).symm)
    rw [Prod.mk.injEq, Subtype.mk.injEq, Subtype.mk.injEq] at this
    exact this
  · ext a
    rw [mem_killed, mem_powers]
    constructor
    · intro h
      refine ⟨a ^ v, ?_⟩
      rw [← zpow_natCast, ← zpow_mul]
      have := split a
      rwa [deadM (mem_killed.mpr h), mul_one] at this
    · rintro ⟨b, rfl⟩
      rw [← pow_mul, mul_comm, kills]
  · ext a
    rw [mem_killed, mem_powers]
    constructor
    · intro h
      refine ⟨a ^ u, ?_⟩
      rw [← zpow_natCast, ← zpow_mul]
      have := split a
      rwa [deadN (mem_killed.mpr h), one_mul] at this
    · rintro ⟨b, rfl⟩
      rw [← pow_mul, kills]
  · intro F size
    exact sizes hm hn (prod.card.trans size) (killed_coprime hm cop) (killed_coprime hn cop.symm)

/-- grp.abelian.coprime-splitting.proof-count-kernel-and-image. -/
theorem by_counting (A : Type u) [CommGroup A] [Finite A] (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (cop : Nat.Coprime m n) (kills : ∀ a : A, a ^ (m * n) = 1) :
    InternalProduct (killed A m) (killed A n) ∧
    (killed A m = powers A n ∧ killed A n = powers A m) ∧
    (Nat.card A = m * n → Nat.card (killed A m) = m ∧ Nat.card (killed A n) = n) := by
  have meet {k l : ℕ} (hc : Nat.Coprime k l) (a : A) (h : a ∈ killed A k) (h' : a ∈ killed A l) :
      a = 1 := by
    have d : orderOf a ∣ Nat.gcd k l := Nat.dvd_gcd
      (orderOf_dvd_of_pow_eq_one (mem_killed.mp h)) (orderOf_dvd_of_pow_eq_one (mem_killed.mp h'))
    rw [hc] at d
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp d)
  have inj : Function.Injective (fun x : killed A m × killed A n => (x.1 : A) * (x.2 : A)) := 
    mul_injective (eq_bot_iff.mpr fun a ha => mem_bot.mpr (meet cop a ha.1 ha.2))
  -- the chain `|A| = |A[m]| |A^m| ≤ |A[m]| |A[n]| ≤ |A|`
  have pos : 0 < Nat.card (killed A m) := Nat.card_pos
  have le (k l : ℕ) (hk : ∀ a : A, a ^ (k * l) = 1) : powers A k ≤ killed A l := by
    intro a ha
    obtain ⟨b, rfl⟩ := mem_powers.mp ha
    rw [mem_killed, ← pow_mul, hk]
  have kills' (a : A) : a ^ (n * m) = 1 := by rw [mul_comm]; exact kills a
  have upper : Nat.card (killed A m) * Nat.card (killed A n) ≤ Nat.card A := by
    rw [← Nat.card_prod]; exact Nat.card_le_card_of_injective _ inj
  have lagrange := card_killed_mul_card_powers (A := A) m
  have small : Nat.card (powers A m) ≤ Nat.card (killed A n) :=
    Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective (le m n kills))
  have eq : Nat.card (killed A n) = Nat.card (powers A m) := by
    refine le_antisymm (Nat.le_of_mul_le_mul_left ?_ pos) small
    rw [lagrange]; exact upper
  have size : Nat.card (killed A m) * Nat.card (killed A n) = Nat.card A := by rw [eq, lagrange]
  have onto : Function.Surjective (fun x : killed A m × killed A n => (x.1 : A) * (x.2 : A)) :=
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨inj, by rw [Nat.card_prod, size]⟩).surjective
  have prod : InternalProduct (killed A m) (killed A n) := by
    refine internal_of (fun a => ?_) (meet cop)
    obtain ⟨x, hx⟩ := onto a
    exact ⟨x.1, x.1.2, x.2, x.2.2, hx⟩
  have second : powers A m = killed A n :=
    Subgroup.eq_of_le_of_card_ge (le m n kills) eq.le
  -- exchange `m` and `n`: `|A[n]| |A^n| = |A| = |A[n]| |A[m]|`
  have first : powers A n = killed A m := by
    refine Subgroup.eq_of_le_of_card_ge (le n m kills') ?_
    have h := card_killed_mul_card_powers (A := A) n
    rw [← size, mul_comm] at h
    exact (Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := killed A n)) h).ge
  refine ⟨prod, ⟨first.symm, second.symm⟩, fun h => ?_⟩
  exact sizes hm hn (prod.card.trans h) (killed_coprime hm cop) (killed_coprime hn cop.symm)

end Arche.Lessons.CertFour.AbFinite.CoprimeSplitting
