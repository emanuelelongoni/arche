import Arche.Developments.WhatGoesForX.Claim4
import Arche.Lessons.First.W6Polynomials.Universal
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
Certificates for the drills of `library/drills/dev.ring.free.universal.what-goes-for-x.yaml`.

`R[X]` is the polynomial ring, `C a` is the constant `a`, and for `n > 0` `ZMod n` is the ring of remainders on
division by `n`. Rings have a `1` and need not be commutative. For an abelian group `A`, `AddMonoid.End A` is the ring of additive
maps from `A` to itself: sums are taken point by point, the product is composition, and `1` is the map that does nothing.
-/

set_option autoImplicit false

namespace Arche.Drills.Items.WhatGoesForX

open Polynomial Finset
open Arche.Lessons.First.W6Polynomials
open Arche.Developments.WhatGoesForX (Claim4.expand Claim4.expand_iff)

/-! ### One rule for all powers -/

/-- `dev.ring.free.universal.what-goes-for-x/another-rule`. In every ring `s² = 2s + 3` gives `s³ = 7s + 6` and
`s⁴ = 20s + 21`. The integers `3` and `-1` satisfy the equation, and they already show that no other
coefficients will do. -/
theorem another_rule :
    (∀ (S : Type*) [Ring S] (s : S), s ^ 2 = 2 * s + 3 →
      s ^ 3 = 7 * s + 6 ∧ s ^ 4 = 20 * s + 21) ∧
    ((3 : ℤ) ^ 2 = 2 * 3 + 3 ∧ (-1 : ℤ) ^ 2 = 2 * (-1) + 3) ∧
    ∀ a b c d : ℤ, (∀ s : ℤ, s = 3 ∨ s = -1 → s ^ 3 = a * s + b ∧ s ^ 4 = c * s + d) ↔
      a = 7 ∧ b = 6 ∧ c = 20 ∧ d = 21 := by
  refine ⟨fun S _ s hs => ?_, by decide, fun a b c d => ⟨fun h => ?_, ?_⟩⟩
  · have h3 : s ^ 3 = 7 * s + 6 := by
      have e : s ^ 3 = 2 * s ^ 2 + 3 * s := by
        rw [pow_succ, hs, add_mul, mul_assoc, ← pow_two, hs]
      rw [e, hs]; noncomm_ring; norm_num
    refine ⟨h3, ?_⟩
    have e : s ^ 4 = 7 * s ^ 2 + 6 * s := by
      rw [pow_succ, h3, add_mul, mul_assoc, ← pow_two]
    rw [e, hs]; noncomm_ring; norm_num
  · have h1 := h 3 (.inl rfl)
    have h2 := h (-1) (.inr rfl)
    norm_num at h1 h2
    omega
  · rintro ⟨rfl, rfl, rfl, rfl⟩ s (rfl | rfl) <;> norm_num

/-- The map `(x, y) ↦ (y, x + y)` on pairs of integers. -/
def fibMap : AddMonoid.End (ℤ × ℤ) :=
  AddMonoidHom.mk' (fun p => (p.2, p.1 + p.2)) fun p q => by
    ext <;> simp only [Prod.fst_add, Prod.snd_add]
    ring

/-- The map `(x, y) ↦ (y, x)` on pairs of integers. -/
def swapMap : AddMonoid.End (ℤ × ℤ) := AddMonoidHom.mk' (fun p => (p.2, p.1)) fun _ _ => rfl

/-- `dev.ring.free.universal.what-goes-for-x/who-satisfies-it`. The remainder `3` modulo `5` and the map
`(x, y) ↦ (y, x + y)` satisfy `s² = s + 1`; the remainder `2` modulo `7` and the exchange do not. Also the
values that the explanation gives. -/
theorem who_satisfies_it :
    ((3 : ZMod 5) ^ 2 = 3 + 1 ∧ (2 : ZMod 7) ^ 2 ≠ 2 + 1 ∧
      fibMap ^ 2 = fibMap + 1 ∧ swapMap ^ 2 ≠ swapMap + 1) ∧
    ((3 : ZMod 5) ^ 2 = 9 ∧ (9 : ZMod 5) = 4 ∧ (2 : ZMod 7) ^ 2 = 4 ∧ (2 : ZMod 7) + 1 = 3 ∧
      (4 : ZMod 7) ≠ 3) ∧
    (∀ x y : ℤ, fibMap (x, y) = (y, x + y) ∧ (fibMap ^ 2) (x, y) = (x + y, x + 2 * y) ∧
      (x + y, x + 2 * y) = (y, x + y) + (x, y)) ∧
    swapMap ^ 2 = 1 ∧
    ∀ x y : ℤ, swapMap (x, y) = (y, x) ∧ (swapMap + 1) (x, y) = (x + y, x + y) := by
  have f2 : ∀ x y : ℤ, (fibMap ^ 2) (x, y) = (x + y, x + 2 * y) := fun x y => by
    rw [pow_two]
    show (x + y, y + (x + y)) = _
    ext <;> simp only
    ring
  have fs : ∀ x y : ℤ, (x + y, x + 2 * y) = (y, x + y) + (x, y) := fun x y => by
    ext <;> simp only [Prod.mk_add_mk] <;> ring
  have s2 : swapMap ^ 2 = 1 := by rw [pow_two]; rfl
  have s1 : ∀ x y : ℤ, (swapMap + 1) (x, y) = (x + y, x + y) := fun x y => by
    show (y + x, x + y) = _
    rw [add_comm y x]
  refine ⟨⟨by decide, by decide, AddMonoidHom.ext fun p => (f2 p.1 p.2).trans (fs p.1 p.2),
    fun h => ?_⟩, by decide, fun x y => ⟨rfl, f2 x y, fs x y⟩, s2, fun x y => ⟨rfl, s1 x y⟩⟩
  have := DFunLike.congr_fun h (1, 0)
  rw [s2, s1] at this
  exact absurd (congrArg Prod.snd this) (by decide)

/-! ### Rows of coefficients -/

/-- `dev.ring.free.universal.what-goes-for-x/product-over-six`. Over `ℤ/6` the product is `1 + 5X`, with the
coefficients `1, 5, 0`. Both factors and the product have degree `1`, and `2 · 3 = 0` though neither is `0`. -/
theorem product_over_six :
    (let p : (ZMod 6)[X] := (1 + 2 * X) * (1 + 3 * X)
     ((p.coeff 0).val = 1 ∧ (p.coeff 1).val = 5 ∧ (p.coeff 2).val = 0) ∧
      p = 1 + 5 * X + 6 * X ^ 2 ∧ p = 1 + 5 * X ∧ p.degree = 1) ∧
    (1 + 2 * X : (ZMod 6)[X]).degree = 1 ∧ (1 + 3 * X : (ZMod 6)[X]).degree = 1 ∧
    (2 : ZMod 6) * 3 = 0 ∧ (2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0 := by
  have deg : ∀ a : ZMod 6, a ≠ 0 → (1 + C a * X : (ZMod 6)[X]).degree = 1 := fun a ha => by
    rw [add_comm, ← C_1, degree_linear ha]
  have h6 : (6 : (ZMod 6)[X]) = 0 := by
    rw [← map_ofNat C 6, show (OfNat.ofNat 6 : ZMod 6) = 0 by decide, C_0]
  have e : ((1 + 2 * X) * (1 + 3 * X) : (ZMod 6)[X]) = 1 + 5 * X := by
    linear_combination X ^ 2 * h6
  have e' : (1 + 5 * X : (ZMod 6)[X]) = C 1 + C 5 * X := by rw [C_1, map_ofNat]
  refine ⟨⟨?_, by ring, e, ?_⟩, ?_, ?_, by decide, by decide, by decide⟩
  · rw [e, e']
    simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]
    decide
  · rw [e]; simpa only [map_ofNat] using deg 5 (by decide)
  · simpa only [map_ofNat] using deg 2 (by decide)
  · simpa only [map_ofNat] using deg 3 (by decide)

/-- `dev.ring.free.universal.what-goes-for-x/same-values`. Over `ℤ/3` the polynomials `X³` and `X` are different and
have the same value at each remainder. `X` is not a constant. In the larger ring `(ℤ/3)[X]` the values at `X`
are `X³` and `X`, and these are different. -/
theorem same_values :
    (X ^ 3 : (ZMod 3)[X]) ≠ X ∧
    (∀ a : ZMod 3, (X ^ 3 : (ZMod 3)[X]).eval a = (X : (ZMod 3)[X]).eval a) ∧
    ((X ^ 3 : (ZMod 3)[X]).eval 0 = 0 ∧ (X ^ 3 : (ZMod 3)[X]).eval 1 = 1 ∧
      (X ^ 3 : (ZMod 3)[X]).eval 2 = 8 ∧ (8 : ZMod 3) = 2) ∧
    (∀ a : ZMod 3, (X : (ZMod 3)[X]) ≠ C a) ∧
    (X ^ 3 : (ZMod 3)[X]).eval₂ C X = X ^ 3 ∧ (X : (ZMod 3)[X]).eval₂ C X = X := by
  have n : Nontrivial (ZMod 3) := ⟨0, 1, by decide⟩
  refine ⟨fun h => ?_, fun a => ?_, ?_, fun a => X_ne_C a, ?_, eval₂_X _ _⟩
  · have := congrArg (fun p : (ZMod 3)[X] => p.coeff 1) h
    simp [coeff_X_pow] at this
  · rw [eval_pow, eval_X]
    clear n
    revert a
    decide
  · simp only [eval_pow, eval_X]
    clear n
    decide
  · rw [eval₂_pow, eval₂_X]

/-! ### Where does `X` go? -/

/-- `dev.ring.free.universal.what-goes-for-x/follow-x`. There is exactly one homomorphism `ℤ[X] → ℤ/7` with `X ↦ 3`,
and its values at `10`, `X² + 1`, `X⁶` and `3X - 2` are the remainders `3, 3, 1, 0`. -/
theorem follow_x :
    (∃! f : ℤ[X] →+* ZMod 7, f X = 3) ∧
    ∀ f : ℤ[X] →+* ZMod 7, f X = 3 →
      (f 10).val = 3 ∧ (f (X ^ 2 + 1)).val = 3 ∧ (f (X ^ 6)).val = 1 ∧ (f (3 * X - 2)).val = 0 := by
  constructor
  · obtain ⟨F, hF, un⟩ := (Universal.partA (Int.castRingHom (ZMod 7)) 3).2.1 fun _ => mul_comm _ _
    exact ⟨F, hF.2, fun G hG => un G ⟨fun r => RingHom.congr_fun
      (RingHom.ext_int (G.comp C) (Int.castRingHom (ZMod 7))) r, hG⟩⟩
  · intro f hf
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, hf]
    decide

/-- If there is exactly one homomorphism from `R` to a commutative ring `S`, then the homomorphisms from `R[X]`
to `S` correspond to the elements of `S`, by the image of `X`. -/
theorem card_hom {R S : Type*} [Ring R] [CommRing S] [Subsingleton (R →+* S)] (φ : R →+* S) :
    Function.Bijective (fun F : R[X] →+* S => F X) ∧ Nat.card (R[X] →+* S) = Nat.card S := by
  have h : Function.Bijective (fun F : R[X] →+* S => F X) :=
    ⟨fun F G hX => Universal.unique
      (RingHom.congr_fun (Subsingleton.elim (F.comp C) (G.comp C))) hX,
     fun s => ⟨Universal.hom φ s fun _ => mul_comm _ _, Universal.hom_X _ _ _⟩⟩
  exact ⟨h, Nat.card_congr (Equiv.ofBijective _ h)⟩

/-- In `ℤ/2` one has `1 + 1 = 0`, so there is no homomorphism from `(ℤ/2)[X]` to a ring where this fails. -/
theorem no_hom {S : Type*} [Ring S] (hS : (1 : S) + 1 ≠ 0) : IsEmpty ((ZMod 2)[X] →+* S) :=
  ⟨fun F => hS (by
    rw [← map_one (F.comp C), ← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero])⟩

/-- `dev.ring.free.universal.what-goes-for-x/count-the-homomorphisms`. The four numbers `6, 2, 0, 4`. Also the
reasons: there is exactly one homomorphism from `ℤ` to each ring, one from `ℤ/2` to `ℤ/2` and one to the pairs,
where it sends `1` to `(1, 1)`, the image of `X` is then any element, and there is no homomorphism from `(ℤ/2)[X]`
to a ring in which `1 + 1` is not `0`. -/
theorem count_the_homomorphisms :
    (Nat.card (ℤ[X] →+* ZMod 6) = 6 ∧ Nat.card ((ZMod 2)[X] →+* ZMod 2) = 2 ∧
      Nat.card ((ZMod 2)[X] →+* ZMod 6) = 0 ∧ Nat.card ((ZMod 2)[X] →+* ZMod 2 × ZMod 2) = 4) ∧
    (∀ (S : Type*) [Ring S], ∃! _φ : ℤ →+* S, True) ∧
    ((∃! _φ : ZMod 2 →+* ZMod 2, True) ∧ ∃! φ : ZMod 2 →+* ZMod 2 × ZMod 2, φ 1 = (1, 1)) ∧
    (Function.Bijective (fun F : ℤ[X] →+* ZMod 6 => F X) ∧
      Function.Bijective (fun F : (ZMod 2)[X] →+* ZMod 2 => F X) ∧
      Function.Bijective (fun F : (ZMod 2)[X] →+* ZMod 2 × ZMod 2 => F X)) ∧
    (∀ (S : Type*) [Ring S], (1 : S) + 1 ≠ 0 → IsEmpty ((ZMod 2)[X] →+* S)) ∧
    (1 : ZMod 2) + 1 = 0 ∧ (1 : ZMod 6) + 1 ≠ 0 ∧ (1 : ZMod 2 × ZMod 2) + 1 = 0 := by
  have a := card_hom (Int.castRingHom (ZMod 6))
  have b := card_hom (RingHom.id (ZMod 2))
  have c := card_hom ((RingHom.id (ZMod 2)).prod (RingHom.id (ZMod 2)))
  have : IsEmpty ((ZMod 2)[X] →+* ZMod 6) := no_hom (by decide)
  refine ⟨⟨?_, ?_, Nat.card_of_isEmpty, ?_⟩,
    fun S _ => ⟨Int.castRingHom S, trivial, fun φ _ => RingHom.ext_int φ _⟩,
    ⟨⟨RingHom.id _, trivial, fun _ _ => Subsingleton.elim _ _⟩,
      ⟨(RingHom.id (ZMod 2)).prod (RingHom.id (ZMod 2)), rfl, fun _ _ => Subsingleton.elim _ _⟩⟩,
    ⟨a.1, b.1, c.1⟩, fun _ _ => no_hom, by decide, by decide, by decide⟩
  · rw [a.2, Nat.card_zmod]
  · rw [b.2, Nat.card_zmod]
  · rw [c.2, Nat.card_prod, Nat.card_zmod]

/-! ### May this be put in? -/

/-- The homomorphism that keeps the constants and sends `X` to `s` exists exactly if `s` commutes with all. -/
theorem may_iff {S : Type*} [Ring S] (s : S) :
    (∃ F : S[X] →+* S, (∀ c, F (C c) = c) ∧ F X = s) ↔ ∀ c, s * c = c * s :=
  (Universal.partA (RingHom.id S) s).1

/-- `dev.ring.free.universal.what-goes-for-x/which-matrices`. For the rational `2 × 2` matrices the homomorphism
exists for the matrix `0` and for three times the identity, and not for the other two. For every ring `S` a homomorphism from
`S[X]` to `S` that fixes the constants and sends `X` to `s` exists exactly if `s` commutes with all elements of `S`. The products of the notes are given too. -/
theorem which_matrices :
    let R := Matrix (Fin 2) (Fin 2) ℚ
    let May : R → Prop := fun s => ∃ F : R[X] →+* R, (∀ c, F (C c) = c) ∧ F X = s
    (May !![0, 0; 0, 0] ∧ May !![3, 0; 0, 3] ∧ ¬ May !![0, 1; 1, 0] ∧ ¬ May !![1, 0; 0, 2]) ∧
    (∀ (S : Type*) [Ring S] (s : S),
      (∃ F : S[X] →+* S, (∀ c, F (C c) = c) ∧ F X = s) ↔ ∀ c, s * c = c * s) ∧
    ((!![1, 0; 0, 0] * !![0, 1; 1, 0] : R) = !![0, 1; 0, 0] ∧
      (!![0, 1; 1, 0] * !![1, 0; 0, 0] : R) = !![0, 0; 1, 0]) ∧
    (!![1, 0; 0, 2] * !![0, 1; 0, 0] : R) = !![0, 1; 0, 0] ∧
      (!![0, 1; 0, 0] * !![1, 0; 0, 2] : R) = !![0, 2; 0, 0] := by
  intro R May
  have p1 : (!![1, 0; 0, 0] * !![0, 1; 1, 0] : R) = !![0, 1; 0, 0] := by decide +kernel
  have p2 : (!![0, 1; 1, 0] * !![1, 0; 0, 0] : R) = !![0, 0; 1, 0] := by decide +kernel
  have p3 : (!![1, 0; 0, 2] * !![0, 1; 0, 0] : R) = !![0, 1; 0, 0] := by decide +kernel
  have p4 : (!![0, 1; 0, 0] * !![1, 0; 0, 2] : R) = !![0, 2; 0, 0] := by decide +kernel
  refine ⟨⟨(may_iff _).2 fun c => ?_, (may_iff _).2 fun c => ?_, fun h => ?_, fun h => ?_⟩, fun _ _ => may_iff,
    ⟨p1, p2⟩, p3, p4⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, mul_comm]
  · have e := (may_iff _).1 h !![1, 0; 0, 0]
    rw [p1, p2] at e
    have := congrFun (congrFun e 0) 1
    simp at this
  · have e := (may_iff _).1 h !![0, 1; 0, 0]
    rw [p3, p4] at e
    have := congrFun (congrFun e 0) 1
    simp at this

/-- The map `(x, y) ↦ (x, -y)` on pairs of integers. -/
def flipMap : AddMonoid.End (ℤ × ℤ) :=
  AddMonoidHom.mk' (fun p => (p.1, -p.2)) fun p q => by
    ext <;> simp only [Prod.fst_add, Prod.snd_add]
    ring

/-- `dev.ring.free.universal.what-goes-for-x/where-the-square-breaks`. The first two lines hold in `R[X]` for every
ring `R`. The third line does not follow, even with `s² = c²`: it holds exactly if `s` and `c` commute, and the
two maps of the explanation refute it. The fourth line follows from the third. In the example `s² = c² = 1` and
`(s - c)(s + c) = sc - cs` is not `0`, so the claim is false. -/
theorem where_the_square_breaks :
    -- the first two lines
    (∀ (R : Type*) [Ring R] (c : R),
      ((X : R[X]) - C c) * (X + C c) = X ^ 2 + X * C c - C c * X - C c ^ 2 ∧
      (X : R[X]) * C c = C c * X ∧ ((X : R[X]) - C c) * (X + C c) = X ^ 2 - C c ^ 2) ∧
    -- the third line
    (¬ ∀ (R : Type) [Ring R] (s c : R), s ^ 2 = c ^ 2 → (s - c) * (s + c) = s ^ 2 - c ^ 2) ∧
    (∀ (R : Type*) [Ring R] (s c : R), (s - c) * (s + c) = s ^ 2 - c ^ 2 ↔ s * c = c * s) ∧
    -- the fourth line follows from the third
    (∀ (R : Type*) [Ring R] (s c : R), (s - c) * (s + c) = s ^ 2 - c ^ 2 → s ^ 2 = c ^ 2 →
      (s - c) * (s + c) = 0) ∧
    -- the example
    (∀ x y : ℤ, swapMap (x, y) = (y, x) ∧ flipMap (x, y) = (x, -y)) ∧
    swapMap ^ 2 = 1 ∧ flipMap ^ 2 = 1 ∧
    (swapMap - flipMap) * (swapMap + flipMap) = swapMap * flipMap - flipMap * swapMap ∧
    (swapMap - flipMap) * (swapMap + flipMap) ≠ 0 := by
  have s2 : swapMap ^ 2 = 1 := by rw [pow_two]; rfl
  have c2 : flipMap ^ 2 = 1 := by
    rw [pow_two]
    exact AddMonoidHom.ext fun p => Prod.ext rfl (neg_neg p.2)
  have ne : swapMap * flipMap ≠ flipMap * swapMap := fun h =>
    absurd (congrArg Prod.snd (DFunLike.congr_fun h (1, 0)))
      (show ¬ ((1 : ℤ) = -1) by decide)
  have e : (swapMap - flipMap) * (swapMap + flipMap) = swapMap * flipMap - flipMap * swapMap := by
    rw [Claim4.expand, s2, c2]; abel
  refine ⟨fun R _ c => ⟨Claim4.expand _ _, X_mul_C c, (Claim4.expand_iff _ _).2 (X_mul_C c)⟩,
    fun h => ne ((Claim4.expand_iff _ _).1 (h _ swapMap flipMap (s2.trans c2.symm))), fun _ _ => Claim4.expand_iff,
    fun R _ s c h hs => by rw [h, hs, sub_self], fun _ _ => ⟨rfl, rfl⟩, s2, c2, e, ?_⟩
  rw [e]
  exact sub_ne_zero.2 ne

/-! ### Another letter -/

/-- The polynomial `p` can be written as `a₀ + a₁u + ⋯ + aₙuⁿ` with integers `aᵢ`. -/
def Written (u p : ℤ[X]) : Prop := ∃ (n : ℕ) (a : ℕ → ℤ), p = ∑ i ∈ range (n + 1), C (a i) * u ^ i

/-- If `X` is a polynomial `v` in `u`, then every polynomial can be written with `u`. -/
theorem written_of_back {u v : ℤ[X]} (h : v.comp u = X) (p : ℤ[X]) : Written u p := by
  refine ⟨(p.comp v).natDegree, (p.comp v).coeff, ?_⟩
  rw [← eval₂_eq_sum_range]
  show p = (p.comp v).comp u
  rw [comp_assoc, h, comp_X]

/-- `dev.ring.free.universal.what-goes-for-x/letters-for-integers`. Every integer polynomial can be written with
`X - 5` and with `3 - X`; with `2X` and with `X²` this is not so, and `X` itself cannot be written. With `2X` the
coefficient at `X` is always even, and with `X²` only even exponents occur. -/
theorem letters_for_integers :
    ((∀ p, Written (X - 5) p) ∧ (¬ ∀ p, Written (2 * X) p) ∧ (∀ p, Written (3 - X) p) ∧
      ¬ ∀ p, Written (X ^ 2) p) ∧
    (¬ Written (2 * X) X ∧ ¬ Written (X ^ 2) X) ∧
    ((X : ℤ[X]) = (X - 5) + 5 ∧ (X : ℤ[X]) = 3 - (3 - X)) ∧
    (∀ p, Written (2 * X) p → 2 ∣ p.coeff 1) ∧
    ∀ p, Written (X ^ 2) p → ∀ k, p.coeff k ≠ 0 → Even k := by
  have two : ∀ p, Written (2 * X) p → 2 ∣ p.coeff 1 := by
    rintro _ ⟨n, a, rfl⟩
    rw [finsetSum_coeff]
    refine dvd_sum fun i _ => ?_
    rw [mul_pow, ← map_ofNat C 2, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
    split_ifs with h
    · exact ⟨a i, by rw [← h]; exact mul_comm _ _⟩
    · exact dvd_zero 2
  have sq : ∀ p, Written (X ^ 2) p → ∀ k, p.coeff k ≠ 0 → Even k := by
    rintro _ ⟨n, a, rfl⟩ k hk
    rw [finsetSum_coeff] at hk
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hk
    rw [← pow_mul, coeff_C_mul_X_pow] at hi
    exact (by_contra fun h => hi (ite_eq_right h) : k = 2 * i) ▸ even_two_mul i
  have n2 : ¬ Written (2 * X) X := fun h => by
    have := two _ h
    rw [coeff_X_one] at this
    omega
  have nsq : ¬ Written (X ^ 2) X := fun h =>
    absurd (sq _ h 1 (by rw [coeff_X_one]; decide)) (by decide)
  exact ⟨⟨written_of_back (v := X + 5) (by simp), fun h => n2 (h X),
    written_of_back (v := 3 - X) (by simp), fun h => nsq (h X)⟩, ⟨n2, nsq⟩,
    ⟨by ring, by ring⟩, two, sq⟩

end Arche.Drills.Items.WhatGoesForX
