import Arche.Lessons.First.W7Symmetry.Torsor
import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false

namespace Arche.Developments.AsManyAsDegree.Claim3

/-!
Certificate for the claim `m3` of `dev.fld.symmetry.torsor.as-many-as-the-degree`, stated in the
section "Three numbers in a row".

The automorphisms of the field `L` are the elements of `L ≃+* L`; the product is the composition and
`1` is the identity.
-/

open Polynomial Module Arche.Lessons.First

/-- If `x ↦ x^(p^k)` is the identity with `k ≥ 1`, then the `p^n` elements of `L` are roots of
`X^(p^k) - X`, and `n ≤ k`. -/
theorem le_of_identity {L : Type*} [Field L] {p n k : ℕ} (hp : p.Prime) (hL : Nat.card L = p ^ n)
    (hk : k ≠ 0) (h : ∀ x : L, x ^ p ^ k = x) : n ≤ k := by
  have : Finite L := Nat.finite_of_card_ne_zero (hL ▸ pow_ne_zero n hp.ne_zero)
  have := Fintype.ofFinite L
  have hne : (X ^ p ^ k - X : L[X]) ≠ 0 := X_pow_sub_X_ne_zero (Nat.one_lt_pow hk hp.one_lt)
  have hc : (Finset.univ : Finset L).card ≤ (X ^ p ^ k - X : L[X]).natDegree :=
    card_le_degree_of_subset_roots fun x _ => (mem_roots hne).mpr (by simp [h x])
  rw [natDegree_X_pow_sub_X (Nat.one_lt_pow hk hp.one_lt), Finset.card_univ,
    ← Nat.card_eq_fintype_card, hL] at hc
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hc

/-- The claim `m3`. -/
theorem certificate (L : Type*) [Field L] (p n : ℕ) (hp : p.Prime) (hL : Nat.card L = p ^ n) :
    -- `x ↦ x^p` is an automorphism `φ` of `L`, with the powers `x ↦ x^(p^k)`
    (∃ φ : L ≃+* L, (∀ x, φ x = x ^ p) ∧ (∀ (k : ℕ) (x : L), (φ ^ k) x = x ^ p ^ k) ∧
      -- `1, φ, …, φ^(n-1)` are different
      (∀ i < n, ∀ j < n, φ ^ i = φ ^ j → i = j) ∧
      -- and they are all automorphisms of `L`
      ∀ σ : L ≃+* L, ∃ i < n, σ = φ ^ i) ∧
    -- there is exactly one field `K` with `p` elements in `L`; it consists of `0, 1, …, p - 1`, all
    -- automorphisms of `L` fix its elements, and the degree of `L` over it is `n`
    ∃ K : Subfield L, (∀ K' : Subfield L, Nat.card K' = p ↔ K' = K) ∧
      (∀ x : L, x ∈ K ↔ ∃ m < p, x = (m : L)) ∧
      (∀ σ : L ≃+* L, ∀ x ∈ K, σ x = x) ∧ finrank K L = n := by
  have : Finite L := Nat.finite_of_card_ne_zero (hL ▸ pow_ne_zero n hp.ne_zero)
  have := Fact.mk hp
  have : CharP L p := by
    have := Fintype.ofFinite L
    have h0 : ((p ^ n : ℕ) : L) = 0 := by
      rw [← hL, Nat.card_eq_fintype_card, Nat.cast_card_eq_zero]
    rw [Nat.cast_pow] at h0
    exact ringChar.of_eq (CharP.ringChar_of_prime_eq_zero hp (eq_zero_of_pow_eq_zero h0))
  let _ : Algebra (ZMod p) L := ZMod.algebra L p
  have deg : finrank (ZMod p) L = n := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := L)
    rw [hL, Nat.card_zmod] at h
    exact (Nat.pow_right_injective hp.two_le h).symm
  constructor
  · -- `φ` respects sums and products, and it is injective on a finite set
    let φ : L ≃+* L := RingEquiv.ofBijective (frobenius L p)
      (Finite.injective_iff_bijective.mp (frobenius L p).injective)
    have hφ (x : L) : φ x = x ^ p := rfl
    have hpow (k : ℕ) (x : L) : (φ ^ k) x = x ^ p ^ k := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', RingAut.mul_apply, ih, hφ, ← pow_mul, ← pow_succ]
    have lt (i j : ℕ) (hij : i < j) (hj : j < n) : φ ^ i ≠ φ ^ j := fun e => by
      have h1 : φ ^ (j - i) = 1 := by
        rw [← Nat.add_sub_of_le hij.le, pow_add] at e
        exact left_eq_mul.mp e
      have := le_of_identity hp hL (k := j - i) (by omega) fun x => by
        rw [← hpow, h1]
        rfl
      omega
    have inj : ∀ i < n, ∀ j < n, φ ^ i = φ ^ j → i = j := fun i hi j hj e => by
      rcases lt_trichotomy i j with h | h | h
      exacts [absurd e (lt i j h hj), h, absurd e.symm (lt j i h hi)]
    refine ⟨φ, hφ, hpow, inj, fun σ => ?_⟩
    -- there cannot be more than `n`
    let up (σ : L ≃+* L) : L ≃ₐ[ZMod p] L := AlgEquiv.ofCommutes σ fun c =>
      RingHom.congr_fun (Subsingleton.elim ((σ : L →+* L).comp (algebraMap (ZMod p) L))
        (algebraMap (ZMod p) L)) c
    have hup : Function.Injective up := fun σ τ e =>
      RingEquiv.ext fun x => show up σ x = up τ x from DFunLike.congr_fun e x
    obtain ⟨_, le⟩ := W7Symmetry.Torsor.card_aut_le (ZMod p) L
    have : Finite (L ≃+* L) := Finite.of_injective up hup
    have hc := (Nat.card_le_card_of_injective up hup).trans (le.trans deg.le)
    have bij : Function.Bijective fun i : Fin n => φ ^ (i : ℕ) :=
      Function.Injective.bijective_of_nat_card_le
        (fun i j e => Fin.ext (inj i i.2 j j.2 e)) (by simpa using hc)
    obtain ⟨i, hi⟩ := bij.2 σ
    exact ⟨i, i.2, hi.symm⟩
  · let K : Subfield L := (algebraMap (ZMod p) L).fieldRange
    have mem (x : L) : x ∈ K ↔ ∃ m < p, x = (m : L) := by
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨z.val, z.val_lt, by rw [← map_natCast (algebraMap (ZMod p) L), ZMod.natCast_zmod_val]⟩
      · rintro ⟨m, -, rfl⟩
        exact natCast_mem K m
    have card : Nat.card K = p := by
      have := Nat.card_congr
        (Equiv.ofInjective (algebraMap (ZMod p) L) (algebraMap (ZMod p) L).injective)
      rw [Nat.card_zmod] at this
      exact this.symm
    refine ⟨K, fun K' => ⟨fun h => ?_, fun h => h ▸ card⟩, mem, fun σ x hx => ?_, ?_⟩
    · have le : (K : Set L) ⊆ K' := fun x hx => by
        obtain ⟨m, -, rfl⟩ := (mem x).mp hx
        exact natCast_mem K' m
      exact SetLike.coe_injective
        (Set.eq_of_subset_of_ncard_le le (h.trans card.symm).le (Set.toFinite _)).symm
    · obtain ⟨m, -, rfl⟩ := (mem x).mp hx
      exact map_natCast σ m
    · have h := Module.natCard_eq_pow_finrank (K := K) (V := L)
      rw [hL, card] at h
      exact (Nat.pow_right_injective hp.two_le h).symm

end Arche.Developments.AsManyAsDegree.Claim3
