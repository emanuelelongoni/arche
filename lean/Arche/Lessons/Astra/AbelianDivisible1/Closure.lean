import Arche.Lessons.Astra.AbelianDivisible1.Shared

namespace Arche.Lessons.Astra.AbelianDivisible1.Closure

open Shared
open scoped DirectSum

variable {A B ι : Type*} [AddCommGroup A] [AddCommGroup B]

theorem image (f : A →+ B) (hf : Function.Surjective f) (ha : Divisible A) :
    Divisible B := by
  intro n hn b
  obtain ⟨a, rfl⟩ := hf b
  obtain ⟨x, rfl⟩ := ha n hn a
  exact ⟨f x, (map_nsmul f x n).symm⟩

theorem quotient (N : AddSubgroup A) (ha : Divisible A) : Divisible (A ⧸ N) :=
  image (QuotientAddGroup.mk' N) QuotientAddGroup.mk_surjective ha

theorem generated (D : ι → AddSubgroup A) (h : ∀ i, Divisible (D i)) :
    Divisible (⨆ i, D i : AddSubgroup A) := by
  intro n hn x
  obtain ⟨y, hy⟩ : ∃ y : (⨆ i, D i : AddSubgroup A), n • y.val = x.val := by
    refine AddSubgroup.iSup_induction D
      (C := fun x => ∃ y : (⨆ i, D i : AddSubgroup A), n • y.val = x) x.property ?_ ?_ ?_
    · intro i a ha
      obtain ⟨z, hz⟩ := h i n hn ⟨a, ha⟩
      exact ⟨⟨z.val, (le_iSup D i) z.property⟩, congrArg Subtype.val hz⟩
    · exact ⟨0, smul_zero _⟩
    · rintro a b ⟨y, rfl⟩ ⟨z, rfl⟩
      exact ⟨y + z, smul_add n y.val z.val⟩
  exact ⟨y, Subtype.ext hy⟩

private theorem bezout {q t : ℕ} (h : q.Coprime t) {x : A} (hx : t • x = 0) :
    q • (q.gcdA t • x) = x := by
  have hz := Nat.gcd_eq_gcd_ab q t
  rw [h.gcd_eq_one, Nat.cast_one, mul_comm (t : ℤ)] at hz
  have he := congrArg (fun a : ℤ => a • x) hz
  simp only [one_smul, add_smul, mul_smul, natCast_zsmul, hx, smul_zero, add_zero] at he
  exact he.symm

theorem primary {p : ℕ} (hp : p.Prime) (hA : ∀ x : A, ∃ m : ℕ, p ^ m • x = 0) :
    (∀ q : ℕ, q.Prime → q ≠ p → Function.Bijective (fun x : A => q • x)) ∧
    (Divisible A ↔ Function.Surjective (fun x : A => p • x)) := by
  have aux (q : ℕ) (hq : q.Prime) (hne : q ≠ p) (x : A) :
      ∃ a : ℤ, q • (a • x) = x := by
    obtain ⟨m, hm⟩ := hA x
    exact ⟨_, bezout (((Nat.coprime_primes hq hp).mpr hne).pow_right m) hm⟩
  have bij (q : ℕ) (hq : q.Prime) (hne : q ≠ p) :
      Function.Bijective (fun x : A => q • x) := by
    constructor
    · intro x y h
      obtain ⟨a, ha⟩ := aux q hq hne (x-y)
      rw [smul_comm, smul_sub, show q • x = q • y from h, sub_self, smul_zero] at ha
      exact sub_eq_zero.mp ha.symm
    · intro x
      obtain ⟨a, ha⟩ := aux q hq hne x
      exact ⟨a • x, ha⟩
  refine ⟨bij, fun h => h p hp.pos, fun h => (primes A).mpr ?_⟩
  intro q hq
  by_cases he : q = p
  · exact he.symm ▸ h
  · exact (bij q hq he).2
