import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAlgClosureModelsLawsTwoLists1.Laws

variable {A : Type*} [AddCommGroup A]

private lemma combine (a b : ℤ) :
    (∀ x : A, (↑(a.gcd b) : ℤ) • x = 0) ↔
    (∀ x : A, a • x = 0) ∧ (∀ x : A, b • x = 0) := by
  constructor
  · intro h
    constructor
    · obtain ⟨t, ht⟩ := Int.gcd_dvd_left a b
      intro x
      rw [ht, mul_zsmul, h]
    · obtain ⟨t, ht⟩ := Int.gcd_dvd_right a b
      intro x
      rw [ht, mul_zsmul, h]
  · rintro ⟨ha, hb⟩ x
    rw [Int.gcd_eq_gcd_ab, add_zsmul, mul_zsmul, mul_zsmul, ha, hb, zero_add]

lemma law (k m n : ℤ) :
    (∀ x y z : A, k • x + m • y + n • z = 0) ↔
      (∀ x : A, Int.gcd (k.gcd m) n • x = 0) := by
  simp_rw [← natCast_zsmul, combine]
  constructor
  · intro h
    exact ⟨⟨fun x => by simpa using h x 0 0, fun y => by simpa using h 0 y 0⟩,
      fun z => by simpa using h 0 0 z⟩
  · rintro ⟨⟨hk, hm⟩, hn⟩ x y z
    rw [hk, hm, hn, zero_add, zero_add]


lemma product (r : ℕ) (n : Fin r → ℕ) (_hn : ∀ i, 1 ≤ n i) (g : ℕ) :
    (∀ x : (i : Fin r) → ZMod (n i), g • x = 0) ↔ ∀ i, n i ∣ g := by
  constructor
  · intro h i
    have hi := congrFun (h (fun _ => 1)) i
    change g • (1 : ZMod (n i)) = 0 at hi
    rw [nsmul_eq_mul, mul_one] at hi
    exact (ZMod.natCast_eq_zero_iff g (n i)).mp hi
  · intro h x
    funext i
    change g • x i = 0
    rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff g (n i)).mpr (h i), zero_mul]


theorem certificate (A : Type*) [AddCommGroup A] (k m n : ℤ)
    (r : ℕ) (d : Fin r → ℕ) (hd : ∀ i, 1 ≤ d i) :
    ((∀ x y z : A, k • x + m • y + n • z = 0) ↔
      (∀ x : A, Int.gcd (k.gcd m) n • x = 0)) ∧
    ((∀ x y z : (i : Fin r) → ZMod (d i), k • x + m • y + n • z = 0) ↔
      ∀ i, d i ∣ Int.gcd (k.gcd m) n) :=
  ⟨law k m n, (law k m n).trans (product r d hd _)⟩

end Arche.Lessons.Astra.ClaimsDevAlgClosureModelsLawsTwoLists1.Laws
