import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevRingNearCheckingBringASolution2.Finite

abbrev ideal (p : ℕ) : Ideal ℤ := Ideal.span {(p : ℤ)}

instance ideal_prime (p : ℕ) [hp : Fact p.Prime] : (ideal p).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp.out)

theorem mem_compl {p : ℕ} [Fact p.Prime] {s : ℤ} :
    s ∈ (ideal p).primeCompl ↔ ¬ (p : ℤ) ∣ s :=
  not_congr Ideal.mem_span_singleton

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev Near (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] :=
  LocalizedModule (ideal p).primeCompl M

/-- A quotient killed by a power of p is the localization if its kernel
is killed by a denominator. -/
private theorem quotient {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (p : ℕ) [hp : Fact p.Prime] (k : ℕ) (d : ℤ) (hd : ¬ (p : ℤ) ∣ d)
    (f : M →ₗ[ℤ] N) (hs : Function.Surjective f)
    (ht : ∀ y : N, (p : ℤ)^k • y = 0)
    (hk : ∀ x : M, f x = 0 → d • x = 0) : Nonempty (Near p M ≃+ N) := by
  let S := (ideal p).primeCompl
  have : IsLocalizedModule S f := by
    constructor
    · intro s
      have hp' := (Nat.prime_iff_prime_int.mp hp.out).irreducible
      have hc : IsCoprime (s : ℤ) ((p : ℤ)^k) :=
        (hp'.isRelPrime_iff_not_dvd.mpr (mem_compl.mp s.property)).symm.isCoprime.pow_right
      obtain ⟨a,b,e⟩ := hc
      have inv (y : N) : a • ((s : ℤ) • y) = y := by
        have h := congrArg (fun z : ℤ => z • y) e
        simpa [add_smul, mul_smul, ht] using h
      rw [Module.End.isUnit_iff]
      exact Function.bijective_iff_has_inverse.mpr ⟨fun y => a • y, inv, fun y => by
        change (s : ℤ) • a • y = y
        rw [smul_comm, inv]⟩
    · intro y
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨(x,1), one_smul S _⟩
    · intro x y he
      refine ⟨⟨d,mem_compl.mpr hd⟩, ?_⟩
      change d • x = d • y
      rw [← sub_eq_zero, ← smul_sub]
      exact hk _ (by rw [map_sub, he, sub_self])
  let e := IsLocalizedModule.iso S f
  exact ⟨{ toEquiv := e.toEquiv, map_add' := e.map_add }⟩

private def red {n m : ℕ} (h : m ∣ n) : ZMod n →ₗ[ℤ] ZMod m :=
  (ZMod.castHom h (ZMod m)).toAddMonoidHom.toIntLinearMap

private theorem kill {n m : ℕ} (h : m ∣ n) (d : ℤ) (e : (n : ℤ) = d*m)
    (x : ZMod n) (hx : red h x = 0) : d • x = 0 := by
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  change ZMod.castHom h (ZMod m) _ = 0 at hx
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  rw [zsmul_eq_mul, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd, e]
  exact mul_dvd_mul_left d hx

private theorem cyclic (p : ℕ) [Fact p.Prime] (k m n : ℕ) (d : ℤ)
    (hd : ¬ (p : ℤ) ∣ d) (hm : (p : ℤ)^k = m) (h : m ∣ n) (e : (n : ℤ) = d*m) :
    Nonempty (Near p (ZMod n) ≃+ ZMod m) := by
  apply quotient p k d hd (red h) (ZMod.castHom_surjective h) _ (kill h d e)
  intro y
  rw [hm, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

def Identified (M N : Type) [AddCommGroup M] [AddCommGroup N] (k : ℕ) :=
  Nonempty (M ≃+ N) ∧ Nat.card M = k

private theorem ident {M N : Type} [AddCommGroup M] [AddCommGroup N] {k : ℕ}
    (h : Nonempty (M ≃+ N)) (hn : Nat.card N = k) : Identified M N k :=
  ⟨h, (Nat.card_congr h.some.toEquiv).trans hn⟩

theorem count_near_a_prime :
    Identified (Near 2 (ZMod 72)) (ZMod 8) 8 ∧
    Identified (Near 3 (ZMod 72)) (ZMod 9) 9 ∧
    Identified (Near 5 (ZMod 72)) (ZMod 1) 1 ∧
    Identified (Near 2 (ZMod 6 × ZMod 2)) (ZMod 2 × ZMod 2) 4 := by
  refine ⟨ident (cyclic 2 3 8 72 9 (by decide) (by decide) (by decide) (by decide)) ?_,
    ident (cyclic 3 2 9 72 8 (by decide) (by decide) (by decide) (by decide)) ?_,
    ident (cyclic 5 0 1 72 72 (by decide) (by decide) (by decide) (by decide)) ?_,
    ident ?_ ?_⟩
  · simp [Nat.card_eq_fintype_card, ZMod.card]
  · simp [Nat.card_eq_fintype_card, ZMod.card]
  · simp [Nat.card_eq_fintype_card]
  · let r := red (by decide : 2 ∣ 6)
    apply quotient 2 1 3 (by decide) (r.prodMap (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2))
    · rintro ⟨x,y⟩
      obtain ⟨a,ha⟩ := ZMod.castHom_surjective (by decide : 2 ∣ 6) x
      exact ⟨(a,y), Prod.ext ha rfl⟩
    · rintro ⟨x,y⟩
      ext <;> simp [zsmul_eq_mul, show (2 : ZMod 2) = 0 by decide]
    · rintro ⟨x,y⟩ he
      have hy : y = 0 := congrArg Prod.snd he
      exact Prod.ext (kill (by decide : 2 ∣ 6) 3 (by decide) x (congrArg Prod.fst he))
        (by simp [hy])
  · simp [Nat.card_eq_fintype_card, ZMod.card]

abbrev Local (p : ℕ) [Fact p.Prime] := Localization.AtPrime (ideal p)

/-- The integer map and its scalar extension to any localization. -/
def form {A : Type} [CommRing A] (v : A × A) : A := 84*v.1 + 90*v.2

private theorem image (A : Type) [CommRing A] (z : A) :
    z ∈ Set.range (form (A := A)) ↔ (6 : A) ∣ z := by
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩
    exact ⟨14*x + 15*y, by simp [form]; ring⟩
  · rintro ⟨w,rfl⟩
    exact ⟨(-w,w), by simp [form]; ring⟩

private theorem unit (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsUnit (n : Local p) ↔ ¬ p ∣ n := by
  have h := IsLocalization.AtPrime.isUnit_to_map_iff (Local p) (ideal p) (n : ℤ)
  rw [mem_compl, map_natCast] at h
  exact_mod_cast h

private theorem criterion (p : ℕ) [hp : Fact p.Prime] :
    Function.Surjective (form (A := Local p)) ↔ ¬ p ∣ 6 := by
  rw [← unit p 6, isUnit_iff_dvd_one]
  constructor
  · intro h
    exact (image (Local p) 1).mp (h 1)
  · intro h z
    exact (image (Local p) z).mpr (h.trans (one_dvd _))

theorem where_not_surjective :
    (∀ z : ℤ, z ∈ Set.range (form (A := ℤ)) ↔ 6 ∣ z) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      (Function.Surjective (form (A := Local p)) ↔
        IsUnit (84 : Local p) ∨ IsUnit (90 : Local p)) ∧
      (¬ Function.Surjective (form (A := Local p)) ↔ p = 2 ∨ p = 3)) := by
  refine ⟨image ℤ, ?_⟩
  intro p hp
  rw [criterion, show IsUnit (84 : Local p) ↔ ¬ p ∣ 84 by simpa using unit p 84,
    show IsUnit (90 : Local p) ↔ ¬ p ∣ 90 by simpa using unit p 90]
  have h : p ∣ 6 ↔ p ∣ 84 ∧ p ∣ 90 := by
    constructor
    · intro hd
      exact ⟨hd.trans (by decide), hd.trans (by decide)⟩
    · rintro ⟨h₁,h₂⟩
      exact Nat.dvd_sub h₂ h₁
  constructor
  · rw [h]; tauto
  · rw [not_not, show 6 = 2*3 by decide, hp.out.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three]

end Arche.Lessons.Astra.ClaimsDevRingNearCheckingBringASolution2.Finite
