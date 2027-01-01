import Arche.Developments.InsteadOfExponents.Claim3
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
Certificates for the drills of `library/drills/dev.ring.free.monoid.instead-of-exponents.yaml`.

`MonoidAlgebra ℤ M` is the ring of all finite sums of elements of the monoid `M` with integer coefficients, and
`single m n` is the single term `n m`. A monoid whose operation is addition is written with `Multiplicative`.
-/

set_option autoImplicit false

namespace Arche.Drills.Items.InsteadOfExponents

open Finset MonoidAlgebra Multiplicative
open Arche.Developments.InsteadOfExponents

/-! ### Multiply and collect -/

section Even

variable {S : Type*} [Ring S] {g : S}

/-- The product of two sums `a + bg`, if `g ^ 2 = 1`. -/
theorem mul_form (h : g ^ 2 = 1) (a b c d : ℤ) :
    ((a : S) + b * g) * (c + d * g) = ((a * c + b * d : ℤ) : S) + ((a * d + b * c : ℤ) : S) * g := by
  have h' : g * g = 1 := (pow_two g).symm.trans h
  simp only [← zsmul_one (R := S)]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h']
  module

/-- If the coefficients are determined, a sum `a + bg` is `0` only if `a = b = 0`. -/
theorem zero_form (hi : ∀ a b c d : ℤ, (a : S) + b * g = c + d * g → a = c ∧ b = d) (a b : ℤ) :
    (a : S) + b * g = 0 ↔ a = 0 ∧ b = 0 :=
  ⟨fun h => hi a b 0 0 (by simpa using h), by rintro ⟨rfl, rfl⟩; simp⟩

end Even

/-- Such a ring exists: in the pairs of integers take `g = (1, -1)`. -/
theorem even_odd_exists : ((1, -1) : ℤ × ℤ) ^ 2 = 1 ∧
    ∀ a b c d : ℤ, (a : ℤ × ℤ) + (b : ℤ × ℤ) * (1, -1) = (c : ℤ × ℤ) + (d : ℤ × ℤ) * (1, -1) → a = c ∧ b = d := by
  refine ⟨rfl, fun a b c d h => ?_⟩
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp at h1 h2
  omega

/-- `dev.ring.free.monoid.instead-of-exponents/even-and-odd`. In every ring with such an element `g` the
coefficients are `14, 11` and `16, 16`, and no others. Also the steps of the explanation, the count of the five
coins, and an example of such a ring. -/
theorem even_and_odd :
    (∀ (S : Type*) [Ring S] (g : S), g ^ 2 = 1 →
      (∀ a b c d : ℤ, (a : S) + b * g = c + d * g → a = c ∧ b = d) →
      (∀ a b : ℤ, (2 + 3 * g) * (1 + 4 * g) = a + b * g ↔ a = 14 ∧ b = 11) ∧
      (∀ c d : ℤ, (1 + g) ^ 5 = c + d * g ↔ c = 16 ∧ d = 16) ∧
      (1 + g) ^ 2 = 2 * (1 + g) ∧ (1 + g) ^ 5 = 16 * (1 + g)) ∧
    ((univ.filter fun f : Fin 5 → Bool => Even (univ.filter fun i => f i).card).card = 16 ∧
      Fintype.card (Fin 5 → Bool) = 32) ∧
    ∃ g : ℤ × ℤ, g ^ 2 = 1 ∧ ∀ a b c d : ℤ, (a : ℤ × ℤ) + b * g = c + d * g → a = c ∧ b = d := by
  refine ⟨fun S _ g h hi => ?_, ⟨by decide +kernel, by decide +kernel⟩, _, even_odd_exists⟩
  have e1 : (2 + 3 * g) * (1 + 4 * g) = ((14 : ℤ) : S) + ((11 : ℤ) : S) * g := by
    have := mul_form h 2 3 1 4
    norm_num at this ⊢
    exact this
  have e2 : (1 + g) ^ 2 = 2 * (1 + g) := by
    rw [pow_two, mul_add, mul_one, add_mul, one_mul, ← pow_two, h, two_mul]
    abel
  have e5 : (1 + g) ^ 5 = 16 * (1 + g) := by
    have two : ∀ (n : ℤ) , (n : S) * (1 + g) * (1 + g) = ((2 * n : ℤ) : S) * (1 + g) := fun n => by
      rw [mul_assoc, ← pow_two, e2, ← mul_assoc]
      push_cast
      rw [(Int.cast_commute n (2 : S)).eq]
    have e2' : (1 + g) ^ 2 = ((2 : ℤ) : S) * (1 + g) := by rw [e2]; norm_num
    rw [pow_succ, pow_succ, pow_succ, e2', two, two, two]
    norm_num
  have e6 : (1 + g) ^ 5 = ((16 : ℤ) : S) + ((16 : ℤ) : S) * g := by rw [e5, mul_add]; norm_num
  refine ⟨fun a b => ?_, fun c d => ?_, e2, e5⟩
  · rw [e1]
    refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
    exact ⟨(hi _ _ _ _ h).1.symm, (hi _ _ _ _ h).2.symm⟩
  · rw [e6]
    refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
    exact ⟨(hi _ _ _ _ h).1.symm, (hi _ _ _ _ h).2.symm⟩

/-- `dev.ring.free.monoid.instead-of-exponents/letters-that-do-not-commute`. In the ring of the words in two
letters the second answer is right and the other three are different from it. -/
theorem letters_that_do_not_commute :
    let x : MonoidAlgebra ℤ (FreeMonoid (Fin 2)) := single (.of 0) 1
    let y : MonoidAlgebra ℤ (FreeMonoid (Fin 2)) := single (.of 1) 1
    x * y ≠ y * x ∧ (x + y) * (x - y) = x ^ 2 - x * y + y * x - y ^ 2 ∧
    (x + y) * (x - y) ≠ x ^ 2 - y ^ 2 ∧
    (x + y) * (x - y) ≠ x ^ 2 + x * y - y * x - y ^ 2 ∧
    (x + y) * (x - y) ≠ x ^ 2 - 2 * (x * y) + y ^ 2 := by
  intro x y
  -- put two matrices in for the letters
  let F := MonoidAlgebra.lift ℤ (Matrix (Fin 2) (Fin 2) ℤ) (FreeMonoid (Fin 2))
    (FreeMonoid.lift ![!![0, 1; 0, 0], !![0, 0; 1, 0]])
  have hx : F x = !![0, 1; 0, 0] := by simp [F, x]
  have hy : F y = !![0, 0; 1, 0] := by simp [F, y]
  refine ⟨fun h => ?_, by noncomm_ring, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · have := congrArg F h
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, hx, hy] at this
    revert this
    decide

/-! ### What may be put in? -/

/-- Restricting to `M` is a bijection from the ring homomorphisms on sums with integer coefficients to the maps from `M` that respect products and `1`. -/
theorem integer_maps (M S : Type*) [Monoid M] [Ring S] :
    Set.BijOn (fun (Φ : MonoidAlgebra ℤ M →+* S) (m : M) => Φ (single m 1)) Set.univ
      {μ | Claim3.Respects μ} := by
  have h := Claim3.maps_out (M := M) (Int.castRingHom S)
  have e1 : {Φ : MonoidAlgebra ℤ M →+* S | ∀ r, Φ (single 1 r) = Int.castRingHom S r} = Set.univ :=
    Set.eq_univ_of_forall fun Φ r =>
      RingHom.congr_fun (RingHom.ext_int (Φ.comp singleOneRingHom) (Int.castRingHom _)) r
  have e2 : {μ : M → S | Claim3.Respects μ ∧ ∀ r m, Int.castRingHom S r * μ m = μ m * Int.castRingHom S r} =
      {μ | Claim3.Respects μ} :=
    Set.ext fun μ => ⟨fun h => h.1, fun h => ⟨h, fun r m => Int.cast_comm r _⟩⟩
  rwa [e1, e2] at h

/-- To count the ring homomorphisms, count what may be put in. -/
theorem count {M S T : Type*} [Monoid M] [Ring S] {key : (M → S) → T} {P : Set T}
    (h : Set.BijOn key {μ | Claim3.Respects μ} P) : Nat.card (MonoidAlgebra ℤ M →+* S) = P.ncard := by
  rw [← Set.ncard_univ]
  exact Set.ncard_congr' (h.comp (integer_maps M S)).equiv

/-- `dev.ring.free.monoid.instead-of-exponents/count-the-choices`. The numbers `8, 64, 4, 4`. The invertible
elements of `ℤ/8` are `1, 3, 5, 7`, and these are the ones with the square `1`. -/
theorem count_the_choices :
    (Nat.card (MonoidAlgebra ℤ (Multiplicative ℕ) →+* ZMod 8) = 8 ∧
      Nat.card (MonoidAlgebra ℤ (Multiplicative (ℕ × ℕ)) →+* ZMod 8) = 64 ∧
      Nat.card (MonoidAlgebra ℤ (Multiplicative ℤ) →+* ZMod 8) = 4 ∧
      ∀ (G : Type*) [Group G] (g : G), g ≠ 1 → g ^ 2 = 1 → (∀ x, x = 1 ∨ x = g) →
        Nat.card (MonoidAlgebra ℤ G →+* ZMod 8) = 4) ∧
    Nat.card (ℤ →+* ZMod 8) = 1 ∧
    {s : ZMod 8 | IsUnit s} = ({1, 3, 5, 7} : Finset (ZMod 8)) ∧
    {s : ZMod 8 | s ^ 2 = 1} = ({1, 3, 5, 7} : Finset (ZMod 8)) := by
  have u : {s : ZMod 8 | IsUnit s} = ({1, 3, 5, 7} : Finset (ZMod 8)) := by
    ext s
    simp only [Set.mem_ofPred_eq, isUnit_iff_exists_inv, Finset.mem_coe]
    revert s; decide
  have q : {s : ZMod 8 | s ^ 2 = 1} = ({1, 3, 5, 7} : Finset (ZMod 8)) := by
    ext s
    simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    revert s; decide
  have c4 : ({1, 3, 5, 7} : Finset (ZMod 8)).card = 4 := by decide
  refine ⟨⟨?_, ?_, ?_, fun G _ g hg h2 hG => ?_⟩, ?_, u, q⟩
  · rw [count (Claim3.one_variable _), Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]
  · rw [count (Claim3.two_variables _), Set.eq_univ_of_forall (s := {p : ZMod 8 × ZMod 8 | _})
      fun p => mul_comm p.1 p.2, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]
  · rw [count (Claim3.negative_powers _), u, Set.ncard_coe_finset, c4]
  · rw [count (Claim3.even_odd hg h2 hG _), q, Set.ncard_coe_finset, c4]
  · exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨Int.castRingHom _⟩⟩

/-- An additive map from pairs of integers to pairs of integers, given by a matrix with the rows `a, b` and
`c, d`. -/
def pairMap (a b c d : ℤ) : AddMonoid.End (ℤ × ℤ) :=
  AddMonoidHom.mk' (fun p => (a * p.1 + b * p.2, c * p.1 + d * p.2)) fun p q => by
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

theorem pairMap_apply (a b c d : ℤ) (p : ℤ × ℤ) :
    pairMap a b c d p = (a * p.1 + b * p.2, c * p.1 + d * p.2) := rfl

/-- There is a ring homomorphism from the polynomials in `X` and `Y` with integer coefficients, `XY = YX`, to the
ring `S` that sends `X` to `s` and `Y` to `t`. -/
def Works {S : Type*} [Ring S] (s t : S) : Prop :=
  ∃ Φ : MonoidAlgebra ℤ (Multiplicative (ℕ × ℕ)) →+* S,
    Φ (single (ofAdd (1, 0)) 1) = s ∧ Φ (single (ofAdd (0, 1)) 1) = t

theorem key (S : Type*) [Ring S] (s t : S) : Works s t ↔ s * t = t * s := by
  have h := (Claim3.two_variables S).comp (integer_maps _ S)
  constructor
  · rintro ⟨Φ, rfl, rfl⟩
    exact h.1 (Set.mem_univ Φ)
  · intro hst
    obtain ⟨Φ, -, hΦ⟩ := h.2.2 (show (s, t) ∈ {p : S × S | p.1 * p.2 = p.2 * p.1} from hst)
    exact ⟨Φ, congrArg Prod.fst hΦ, congrArg Prod.snd hΦ⟩

/-- `dev.ring.free.monoid.instead-of-exponents/two-maps-for-two-letters`. For any two elements `s` and `t` of any
ring there is a ring homomorphism with `X ↦ s` and `Y ↦ t` exactly if `st = ts`. This holds in the first and the
third case, and not in the other two. Also the values of the explanation. -/
theorem two_maps_for_two_letters :
    (∀ (S : Type*) [Ring S] (s t : S), Works s t ↔ s * t = t * s) ∧
    (∀ x y : ℤ, pairMap 0 1 1 0 (x, y) = (y, x) ∧ pairMap 2 0 0 2 (x, y) = (2 * x, 2 * y) ∧
      pairMap 1 0 0 0 (x, y) = (x, 0) ∧ pairMap 1 1 0 1 (x, y) = (x + y, y) ∧
      pairMap 1 3 0 1 (x, y) = (x + 3 * y, y) ∧ pairMap 0 (-1) 1 0 (x, y) = (-y, x)) ∧
    (Works (pairMap 0 1 1 0) (pairMap 2 0 0 2) ∧ ¬ Works (pairMap 0 1 1 0) (pairMap 1 0 0 0) ∧
      Works (pairMap 1 1 0 1) (pairMap 1 3 0 1) ∧ ¬ Works (pairMap 0 (-1) 1 0) (pairMap 0 1 1 0)) ∧
    -- the explanation; the map on the right of a product comes first
    (∀ f : AddMonoid.End (ℤ × ℤ), pairMap 2 0 0 2 * f = f * pairMap 2 0 0 2) ∧
    (∀ x y : ℤ, (pairMap 1 1 0 1 * pairMap 1 3 0 1) (x, y) = (x + 4 * y, y) ∧
      (pairMap 1 3 0 1 * pairMap 1 1 0 1) (x, y) = (x + 4 * y, y)) ∧
    ((pairMap 0 1 1 0 * pairMap 1 0 0 0) (1, 0) = (0, 1) ∧
      (pairMap 1 0 0 0 * pairMap 0 1 1 0) (1, 0) = (0, 0)) ∧
    (pairMap 0 (-1) 1 0 * pairMap 0 1 1 0) (1, 0) = (-1, 0) ∧
    (pairMap 0 1 1 0 * pairMap 0 (-1) 1 0) (1, 0) = (1, 0) := by
  have dbl : ∀ f : AddMonoid.End (ℤ × ℤ), pairMap 2 0 0 2 * f = f * pairMap 2 0 0 2 := fun f => by
    have d : ∀ p, pairMap 2 0 0 2 p = p + p := fun p => by
      rw [pairMap_apply]
      ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
    exact AddMonoidHom.ext fun p => (d (f p)).trans ((map_add f p p).symm.trans (congrArg f (d p).symm))
  have third : ∀ x y : ℤ, (pairMap 1 1 0 1 * pairMap 1 3 0 1) (x, y) = (x + 4 * y, y) ∧
      (pairMap 1 3 0 1 * pairMap 1 1 0 1) (x, y) = (x + 4 * y, y) := fun x y => by
    constructor
    · show pairMap 1 1 0 1 (pairMap 1 3 0 1 (x, y)) = _
      simp only [pairMap_apply]
      ext <;> simp only <;> ring
    · show pairMap 1 3 0 1 (pairMap 1 1 0 1 (x, y)) = _
      simp only [pairMap_apply]
      ext <;> simp only <;> ring
  refine ⟨key, fun x y => by simp [pairMap_apply], ⟨(key _ _ _).2 (dbl _).symm, fun h => ?_, (key _ _ _).2 ?_,
    fun h => ?_⟩, dbl, third, by decide, by decide, by decide⟩
  · have := DFunLike.congr_fun ((key _ _ _).1 h) (1, 0)
    revert this; decide
  · exact AddMonoidHom.ext fun p => (third p.1 p.2).1.trans (third p.1 p.2).2.symm
  · have := DFunLike.congr_fun ((key _ _ _).1 h) (1, 0)
    revert this; decide

/-! ### Find the largest -/

/-- In how many of the `9` cases the die `1, 2, 3` and the die `a, b, c` have the sum `k`. -/
def cases (a b c k : ℕ) : ℕ :=
  ((Icc 1 3 ×ˢ (univ : Finset (Fin 3))).filter fun p => p.1 + ![a, b, c] p.2 = k).card

/-- A face with the number `u` gives the sums `u + 1, u + 2, u + 3`, once each. -/
theorem cases_eq (a b c k : ℕ) : cases a b c k = (if a + 1 ≤ k ∧ k ≤ a + 3 then 1 else 0) +
    (if b + 1 ≤ k ∧ k ≤ b + 3 then 1 else 0) + if c + 1 ≤ k ∧ k ≤ c + 3 then 1 else 0 := by
  have face : ∀ u : ℕ, (∑ i ∈ Icc 1 3, if i + u = k then 1 else 0) =
      if u + 1 ≤ k ∧ k ≤ u + 3 then 1 else 0 := fun u => by
    rw [show Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide, sum_insert (by decide), sum_insert (by decide),
      sum_singleton]
    split_ifs <;> omega
  rw [← face, ← face, ← face, cases, card_filter, sum_product_right, Fin.sum_univ_three]
  rfl

/-- `dev.ring.free.monoid.instead-of-exponents/find-the-die`. The numbers `1, 4, 4` give these sums, and no other
three positive numbers in order of size do. Also the product of the two polynomials. -/
theorem find_the_die :
    (∀ a b c : ℕ, 1 ≤ a → a ≤ b → b ≤ c →
      ((cases a b c 2 = 1 ∧ cases a b c 3 = 1 ∧ cases a b c 4 = 1 ∧
        cases a b c 5 = 2 ∧ cases a b c 6 = 2 ∧ cases a b c 7 = 2) ↔ a = 1 ∧ b = 4 ∧ c = 4)) ∧
    ((.X + .X ^ 2 + .X ^ 3) * (.X + 2 * .X ^ 4) : Polynomial ℤ) =
      .X ^ 2 + .X ^ 3 + .X ^ 4 + 2 * .X ^ 5 + 2 * .X ^ 6 + 2 * .X ^ 7 := by
  refine ⟨fun a b c ha hab hbc => ⟨fun h => ?_, ?_⟩, by ring⟩
  · obtain ⟨h2, h3, h4, h5, -, -⟩ := h
    rw [cases_eq] at h2 h3 h4 h5
    have a1 : a = 1 := by split_ifs at h2 <;> omega
    subst a1
    have b2 : b ≠ 1 ∧ c ≠ 1 := by split_ifs at h2 <;> omega
    have b3 : b ≠ 2 ∧ c ≠ 2 := by split_ifs at h3 <;> omega
    have b4 : b ≠ 3 ∧ c ≠ 3 := by split_ifs at h4 <;> omega
    split_ifs at h5 <;> omega
  · rintro ⟨rfl, rfl, rfl⟩
    decide

/-- The elements can be put in an order, of two different ones always one the smaller, such that `m < m'` always
implies `m n < m' n`. The operation is `op`. -/
def CanBeOrdered {M : Type*} (op : M → M → M) : Prop :=
  ∃ lt : M → M → Prop, (∀ m, ¬ lt m m) ∧ (∀ a b c, lt a b → lt b c → lt a c) ∧
    (∀ a b, a ≠ b → lt a b ∨ lt b a) ∧ ∀ m m' n, lt m m' → lt (op m n) (op m' n)

/-- `dev.ring.free.monoid.instead-of-exponents/which-can-be-ordered`. The integers under addition and the positive
fractions under multiplication can be ordered so, with their usual order; the five hours under addition and the
numbers `0, 1, 2, …` under multiplication cannot. -/
theorem which_can_be_ordered :
    CanBeOrdered (fun m n : ℤ => m + n) ∧ ¬ CanBeOrdered (fun m n : ZMod 5 => m + n) ∧
    CanBeOrdered (fun m n : {q : ℚ // 0 < q} => m * n) ∧ ¬ CanBeOrdered (fun m n : ℕ => m * n) ∧
    (∀ m m' n : ℤ, m < m' → m + n < m' + n) ∧
    ∀ m m' n : {q : ℚ // 0 < q}, m < m' → m * n < m' * n := by
  have hz : ∀ m m' n : ℤ, m < m' → m + n < m' + n := fun _ _ n h => by omega
  have hq : ∀ m m' n : {q : ℚ // 0 < q}, m < m' → m * n < m' * n := fun m m' n h =>
    Subtype.coe_lt_coe.1 (mul_lt_mul_of_pos_right (Subtype.coe_lt_coe.2 h) n.2)
  refine ⟨⟨_, lt_irrefl, fun _ _ _ => lt_trans, fun _ _ => lt_or_gt_of_ne, hz⟩, ?_,
    ⟨_, lt_irrefl, fun _ _ _ => lt_trans, fun _ _ => lt_or_gt_of_ne, hq⟩, ?_, hz, hq⟩
  · rintro ⟨lt, irr, tr, tot, add⟩
    rcases tot 0 1 (by decide) with h | h
    · have h1 : lt 1 2 := add 0 1 1 h
      have h2 : lt 2 3 := add 1 2 1 h1
      have h3 : lt 3 4 := add 2 3 1 h2
      have h4 : lt 4 0 := add 3 4 1 h3
      exact irr 0 (tr _ _ _ h (tr _ _ _ h1 (tr _ _ _ h2 (tr _ _ _ h3 h4))))
    · have h1 : lt 2 1 := add 1 0 1 h
      have h2 : lt 3 2 := add 2 1 1 h1
      have h3 : lt 4 3 := add 3 2 1 h2
      have h4 : lt 0 4 := add 4 3 1 h3
      exact irr 0 (tr _ _ _ h4 (tr _ _ _ h3 (tr _ _ _ h2 (tr _ _ _ h1 h))))
  · rintro ⟨lt, irr, -, tot, mul⟩
    rcases tot 1 2 (by decide) with h | h
    · exact irr 0 (mul 1 2 0 h)
    · exact irr 0 (mul 2 1 0 h)

/-! ### What is lost? -/

/-- In how many cases the sum of the die `d` and a die with the numbers `f` on the faces `F` leaves the remainder
`r` on division by `3`. -/
def remainder (d : Fin 6 → ℕ) {F : Type*} [Fintype F] (f : F → ℕ) (r : ℕ) : ℕ :=
  ((univ : Finset (Fin 6 × F)).filter fun p => (d p.1 + f p.2) % 3 = r).card

/-- With the die `d` one learns nothing about a secret die with the faces `F`: any two of them give each remainder
equally often. -/
def Hides (d : Fin 6 → ℕ) (F : Type*) [Fintype F] : Prop :=
  ∀ f f' : F → ℕ, (∀ i, 0 < f i) → (∀ i, 0 < f' i) → ∀ r < 3, remainder d f r = remainder d f' r

theorem remainder_eq (d : Fin 6 → ℕ) {F : Type*} [Fintype F] (f : F → ℕ) (r : ℕ) :
    remainder d f r = ∑ j, (univ.filter fun i => (d i + f j) % 3 = r).card := by
  rw [remainder, card_filter, Fintype.sum_prod_type_right]
  simp only [card_filter]

theorem mod_form (d : Fin 6 → ℕ) (m r : ℕ) : (univ.filter fun i => (d i + m) % 3 = r).card =
    (univ.filter fun i => (d i + m % 3) % 3 = r).card := by
  simp only [Nat.add_mod_mod]

/-- `dev.ring.free.monoid.instead-of-exponents/which-dice-hide`. The first two dice hide everything, whatever number
of faces the secret die has. The other two do not, if it has at least one face; the constant dice `3` and `1`
can be told apart. -/
theorem which_dice_hide :
    (∀ (F : Type*) [Fintype F], Hides ![1, 2, 3, 4, 5, 6] F ∧ Hides ![1, 1, 2, 2, 3, 3] F) ∧
    (∀ (F : Type*) [Fintype F] [Nonempty F],
      ¬ Hides ![1, 2, 3, 4, 5, 5] F ∧ ¬ Hides ![1, 1, 2, 3, 3, 3] F) ∧
    -- each remainder occurs twice for each face of the secret die
    (∀ m : ℕ, ∀ r < 3, (univ.filter fun i : Fin 6 => (![1, 2, 3, 4, 5, 6] i + m) % 3 = r).card = 2 ∧
      (univ.filter fun i : Fin 6 => (![1, 1, 2, 2, 3, 3] i + m) % 3 = r).card = 2) ∧
    -- the remainders `0, 1, 2` on the last two dice, and what the two constant secret dice give with them
    ((List.range 3).map (fun r => (univ.filter fun i : Fin 6 => ![1, 2, 3, 4, 5, 5] i % 3 = r).card) = [1, 2, 3] ∧
      (List.range 3).map (fun r => (univ.filter fun i : Fin 6 => ![1, 1, 2, 3, 3, 3] i % 3 = r).card) =
        [3, 2, 1]) ∧
    ((List.range 3).map (remainder ![1, 2, 3, 4, 5, 5] fun _ : Fin 6 => 3) = [6, 12, 18] ∧
      (List.range 3).map (remainder ![1, 2, 3, 4, 5, 5] fun _ : Fin 6 => 1) = [18, 6, 12] ∧
      (List.range 3).map (remainder ![1, 1, 2, 3, 3, 3] fun _ : Fin 6 => 3) = [18, 12, 6] ∧
      (List.range 3).map (remainder ![1, 1, 2, 3, 3, 3] fun _ : Fin 6 => 1) = [6, 18, 12]) := by
  have two : ∀ m : ℕ, ∀ r < 3, (univ.filter fun i : Fin 6 => (![1, 2, 3, 4, 5, 6] i + m) % 3 = r).card = 2 ∧
      (univ.filter fun i : Fin 6 => (![1, 1, 2, 2, 3, 3] i + m) % 3 = r).card = 2 := fun m r hr => by
    rw [mod_form, mod_form ![1, 1, 2, 2, 3, 3]]
    have hm : m % 3 < 3 := Nat.mod_lt _ (by decide)
    generalize m % 3 = k at hm
    revert r k
    decide
  refine ⟨fun F _ => ⟨fun f f' _ _ r hr => ?_, fun f f' _ _ r hr => ?_⟩, fun F _ _ => ⟨fun h => ?_, fun h => ?_⟩,
    two, by decide, by decide +kernel⟩
  · rw [remainder_eq, remainder_eq, sum_congr rfl fun j _ => (two (f j) r hr).1,
      sum_congr rfl fun j _ => (two (f' j) r hr).1]
  · rw [remainder_eq, remainder_eq, sum_congr rfl fun j _ => (two (f j) r hr).2,
      sum_congr rfl fun j _ => (two (f' j) r hr).2]
  · have := h (fun _ => 3) (fun _ => 1) (fun _ => by decide) (fun _ => by decide) 0 (by decide)
    simp only [remainder_eq, sum_const, smul_eq_mul] at this
    have := Nat.eq_of_mul_eq_mul_left (card_pos.2 univ_nonempty) this
    revert this; decide
  · have := h (fun _ => 3) (fun _ => 1) (fun _ => by decide) (fun _ => by decide) 0 (by decide)
    simp only [remainder_eq, sum_const, smul_eq_mul] at this
    have := Nat.eq_of_mul_eq_mul_left (card_pos.2 univ_nonempty) this
    revert this; decide

/-- `dev.ring.free.monoid.instead-of-exponents/which-divide-zero`. In every ring with such an element `g` there is
a sum `v = a + bg` other than `0` with `uv = 0` for `u = 1 + g` and for `u = 2 - 2g`, and there is none for
`u = 1 + 2g` and for `u = 3`. The products of the explanation and an example of such a ring are given too. -/
theorem which_divide_zero :
    (∀ (S : Type*) [Ring S] (g : S), g ^ 2 = 1 →
      (∀ a b c d : ℤ, (a : S) + b * g = c + d * g → a = c ∧ b = d) →
      let Z : S → Prop := fun u => ∃ a b : ℤ, (a : S) + b * g ≠ 0 ∧ u * (a + b * g) = 0
      (Z (1 + g) ∧ Z (2 - 2 * g) ∧ ¬ Z (1 + 2 * g) ∧ ¬ Z 3) ∧
      (1 + g) * (1 - g) = 0 ∧ (2 - 2 * g) * (1 + g) = 0 ∧
      ∀ a b : ℤ, (1 + 2 * g) * (a + b * g) = ((a + 2 * b : ℤ) : S) + ((2 * a + b : ℤ) : S) * g) ∧
    ∃ g : ℤ × ℤ, g ^ 2 = 1 ∧ ∀ a b c d : ℤ, (a : ℤ × ℤ) + b * g = c + d * g → a = c ∧ b = d := by
  refine ⟨fun S _ g h hi => ?_, _, even_odd_exists⟩
  intro Z
  have z := zero_form hi
  have p1 : (1 + g) * (1 - g) = 0 := by
    rw [mul_sub, mul_one, add_mul, one_mul, ← pow_two, h]; abel
  have p2 : (2 - 2 * g) * (1 + g) = 0 := by
    have : (1 - g) * (1 + g) = 0 := by rw [mul_add, mul_one, sub_mul, one_mul, ← pow_two, h]; abel
    rw [show 2 - 2 * g = 2 * (1 - g) by rw [mul_sub, mul_one], mul_assoc, this, mul_zero]
  have p3 : ∀ a b : ℤ, (1 + 2 * g) * (a + b * g) = ((a + 2 * b : ℤ) : S) + ((2 * a + b : ℤ) : S) * g :=
    fun a b => by
      have := mul_form h 1 2 a b
      rw [one_mul, one_mul, add_comm b (2 * a)] at this
      simpa using this
  refine ⟨⟨⟨1, -1, fun h0 => ?_, ?_⟩, ⟨1, 1, fun h0 => ?_, ?_⟩, ?_, ?_⟩, p1, p2, p3⟩
  · exact one_ne_zero ((z _ _).1 h0).1
  · rw [← p1]; push_cast; rw [neg_one_mul, sub_eq_add_neg]
  · exact one_ne_zero ((z _ _).1 h0).1
  · rw [← p2]; push_cast; rw [one_mul]
  · rintro ⟨a, b, hv, h0⟩
    rw [p3, z] at h0
    exact hv ((z _ _).2 (by omega))
  · rintro ⟨a, b, hv, h0⟩
    have e : (3 : S) * (a + b * g) = ((3 * a : ℤ) : S) + ((3 * b : ℤ) : S) * g := by
      push_cast
      rw [mul_add, mul_assoc]
    rw [e, z] at h0
    exact hv ((z _ _).2 (by omega))

end Arche.Drills.Items.InsteadOfExponents
