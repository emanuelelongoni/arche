import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion

set_option autoImplicit false

namespace Arche.Developments.AskTheIdentity.Claim1

/-!
Certificate for the claim `m1` of `dev.cat.maps.known-by-maps.ask-the-identity`, stated in the opening.

`C n` is the cyclic group with `n` elements, the integers modulo `n` with addition, written as a product.
The integers with addition are `Multiplicative ℤ`, and `Multiplicative.ofAdd 1` is the number `1` in them.
`DihedralGroup 4` is the group of the symmetries of a square, `QuaternionGroup 2` the quaternion group
with eight elements. `Set.BijOn F univ S` says that `F` matches everything one to one with `S`.
-/

/-- The cyclic group with `n` elements. -/
abbrev C (n : ℕ) : Type := Multiplicative (ZMod n)

/-- A homomorphism from the integers can send `1` to any element, and then everything else is decided. -/
theorem from_integers (G : Type*) [Group G] :
    Function.Bijective fun f : Multiplicative ℤ →* G => f (Multiplicative.ofAdd 1) :=
  (zpowersHom G).symm.bijective

/-- The homomorphisms from the cyclic group with `n` elements match the `x` with `x ^ n = 1`. -/
theorem from_cyclic (n : ℕ) (G : Type*) [Group G] :
    Set.BijOn (fun f : C n →* G => f (Multiplicative.ofAdd 1)) Set.univ {x | x ^ n = 1} := by
  have power : ∀ k : ℤ, (Multiplicative.ofAdd (k : ZMod n) : C n) = Multiplicative.ofAdd 1 ^ k := by
    intro k
    rw [← ofAdd_zsmul, zsmul_one]
  refine ⟨fun f _ => ?_, fun f _ g _ h => ?_, fun x hx => ?_⟩
  · change f _ ^ n = 1
    rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero, map_one]
  · refine MonoidHom.ext fun a => ?_
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective a.toAdd
    have ha : a = Multiplicative.ofAdd 1 ^ k := by rw [← power, hk, ofAdd_toAdd]
    rw [ha, map_zpow, map_zpow]
    exact congrArg (· ^ k) h
  · let F : ℤ →+ Additive G := zmultiplesHom (Additive G) (Additive.ofMul x)
    have hF : F n = 0 := by
      change (n : ℤ) • Additive.ofMul x = 0
      rw [natCast_zsmul, ← ofMul_pow, show x ^ n = 1 from hx, ofMul_one]
    refine ⟨AddMonoidHom.toMultiplicativeLeft (ZMod.lift n ⟨F, hF⟩), trivial, ?_⟩
    change (ZMod.lift n ⟨F, hF⟩ (1 : ZMod n)).toMul = x
    have := ZMod.lift_coe n ⟨F, hF⟩ 1
    rw [Int.cast_one] at this
    rw [this]
    change ((1 : ℤ) • Additive.ofMul x).toMul = x
    rw [one_zsmul, toMul_ofMul]

/-- In a group with two elements every element is `1` or the given other one `c`, and `c * c = 1`. -/
theorem two_elements {T : Type*} [Group T] (hT : Nat.card T = 2) {c : T} (hc : c ≠ 1) :
    (∀ t, t = 1 ∨ t = c) ∧ c * c = 1 := by
  obtain ⟨a, b, -, hab⟩ := Nat.card_eq_two_iff.mp hT
  have all : ∀ t, t = a ∨ t = b := fun t => by
    have : t ∈ ({a, b} : Set T) := hab ▸ Set.mem_univ t
    simpa using this
  refine ⟨fun t => ?_, ?_⟩
  · rcases all t with rfl | rfl <;> rcases all c with rfl | rfl <;> rcases all 1 with h | h <;>
      simp_all
  · rw [← sq, ← hT, pow_card_eq_one']

/-- The homomorphisms from a group with two elements, `1` and `c`, match the `x` with `x * x = 1`. -/
theorem from_two {T : Type*} [Group T] (hT : Nat.card T = 2) {c : T} (hc : c ≠ 1)
    (G : Type*) [Group G] :
    Set.BijOn (fun f : T →* G => f c) Set.univ {x | x * x = 1} := by
  classical
  obtain ⟨all, hcc⟩ := two_elements hT hc
  refine ⟨fun f _ => ?_, fun f _ g _ h => ?_, fun x hx => ?_⟩
  · change f c * f c = 1
    rw [← map_mul, hcc, map_one]
  · refine MonoidHom.ext fun t => ?_
    rcases all t with rfl | rfl
    · rw [map_one, map_one]
    · exact h
  · have hx : x * x = 1 := hx
    refine ⟨{ toFun := fun t => if t = 1 then 1 else x, map_one' := ite_eq_left rfl, map_mul' := ?_ },
      trivial, ite_eq_right hc⟩
    intro s t
    rcases all s with rfl | rfl <;> rcases all t with rfl | rfl <;> simp [hc, hcc, hx]

/-- Claim `m1`. The numbers of `x` with `xx = 1` in the cyclic group with eight elements, in `C4 × C2`, in
`C2 × C2 × C2`, in the group of symmetries of a square and in the quaternion group, each of which has eight
elements. For every group `G` the homomorphisms from the integers match the elements of `G`, and those from
any group with two elements match the `x` with `xx = 1`, by the image of the element that is not `1`. -/
theorem certificate :
    (Nat.card {x : C 8 // x * x = 1} = 2 ∧ Nat.card {x : C 4 × C 2 // x * x = 1} = 4 ∧
      Nat.card {x : C 2 × C 2 × C 2 // x * x = 1} = 8 ∧
      Nat.card {x : DihedralGroup 4 // x * x = 1} = 6 ∧
      Nat.card {x : QuaternionGroup 2 // x * x = 1} = 2) ∧
    (Nat.card (C 8) = 8 ∧ Nat.card (C 4 × C 2) = 8 ∧ Nat.card (C 2 × C 2 × C 2) = 8 ∧
      Nat.card (DihedralGroup 4) = 8 ∧ Nat.card (QuaternionGroup 2) = 8) ∧
    (∀ (G : Type*) [Group G],
      Function.Bijective fun f : Multiplicative ℤ →* G => f (Multiplicative.ofAdd 1)) ∧
    ∀ (T : Type*) [Group T], Nat.card T = 2 → ∀ c : T, c ≠ 1 → ∀ (G : Type*) [Group G],
      Set.BijOn (fun f : T →* G => f c) Set.univ {x | x * x = 1} := by
  refine ⟨?_, ?_, fun G _ => from_integers G, fun T _ hT c hc G _ => from_two hT hc G⟩
  · simp only [Nat.card_eq_fintype_card]
    decide
  · simp only [Nat.card_eq_fintype_card]
    decide

end Arche.Developments.AskTheIdentity.Claim1
