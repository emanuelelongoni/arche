import Mathlib
import Arche.Lessons.PGroups.Order16Models

namespace Arche.Lessons.PGroups.Order16Invariants

open Arche.Lessons.PGroups.Order16Models Subgroup

set_option maxHeartbeats 1000000

variable {G H : Type} [Group G] [Group H]

-- Step 1 (squares). In Central the fields i,j,k stand for k,m,n respectively.

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. D8 square formula. -/
def sqD8 (x : D8) : D8 :=
  ⟨if x.j = 0 then 2 * x.i else 0, 0⟩

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. D8 self-product. -/
theorem squaresD8 : ∀ x : D8, x ^ 2 = sqD8 x := by decide +kernel

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Q16 square formula. -/
def sqQ16 (x : Q16) : Q16 :=
  ⟨if x.j = 0 then 2 * x.i else 4, 0⟩

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Q16 self-product. -/
theorem squaresQ16 : ∀ x : Q16, x ^ 2 = sqQ16 x := by decide +kernel

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. SD16 square formula. -/
def sqSD16 (x : SD16) : SD16 :=
  ⟨if x.j = 0 then 2 * x.i else if x.i.val % 2 = 0 then 0 else 4, 0⟩

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. SD16 self-product. -/
theorem squaresSD16 : ∀ x : SD16, x ^ 2 = sqSD16 x := by decide +kernel

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. M16 square formula. -/
def sqM16 (x : M16) : M16 :=
  ⟨if x.j = 0 then 2 * x.i else 6 * x.i, 0⟩

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. M16 self-product. -/
theorem squaresM16 : ∀ x : M16, x ^ 2 = sqM16 x := by decide +kernel

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. By4 square formula. -/
def sqBy4 (x : By4) : By4 :=
  if x.j.val % 2 = 0 then ⟨2 * x.i, 0⟩ else ⟨0, 2⟩

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. By4 self-product. -/
theorem squaresBy4 : ∀ x : By4, x ^ 2 = sqBy4 x := by decide +kernel

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Shear square formula. -/
def sqShear (x : Shear) : Shear :=
  ⟨2 * x.i, x.k * Fin.ofNat 2 x.i.val, 0⟩

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Shear self-product. -/
theorem squaresShear : ∀ x : Shear, x ^ 2 = sqShear x := by decide +kernel

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. TimesD square formula. -/
def sqTimesD (x : TimesD) : TimesD :=
  match x.2 with
  | .r i => if i.val % 2 = 0 then 1 else (1, .r 2)
  | .sr _ => 1

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. TimesD self-product. -/
theorem squaresTimesD : ∀ x : TimesD, x ^ 2 = sqTimesD x := by decide +kernel

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. TimesQ square formula. -/
def sqTimesQ (x : TimesQ) : TimesQ :=
  match x.2 with
  | .a i => if i.val % 2 = 0 then 1 else (1, .a 2)
  | .xa _ => (1, .a 2)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. TimesQ self-product. -/
theorem squaresTimesQ : ∀ x : TimesQ, x ^ 2 = sqTimesQ x := by decide +kernel

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Central square formula. -/
def sqCentral (x : Central) : Central :=
  ⟨Fin.ofNat 4 (2 * (x.i.val + x.j.val * x.k.val)), 0, 0⟩

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Central self-product. -/
theorem squaresCentral : ∀ x : Central, x ^ 2 = sqCentral x := by decide +kernel

-- Step 2 (involutions-and-exponent). Only the square functions are enumerated.
/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Discard the identity among the roots of unity of degree two. -/
theorem count [Fintype G] [DecidableEq G] (s : G → G) (hs : ∀ x, x ^ 2 = s x) :
    Nat.card {x : G // orderOf x = 2} =
      Fintype.card {x : G // s x = 1 ∧ x ≠ 1} := by
  rw [← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun x => by rw [orderOf_eq_prime_iff, hs]

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Repeated squaring kills all elements and the witness survives the penultimate square. -/
theorem powerBound (s : G → G) (hs : ∀ x, x ^ 2 = s x) (a : G) (n : ℕ)
    (upper : ∀ x, s x ^ (2 ^ n : ℕ) = 1) (lower : a ^ (2 ^ n : ℕ) ≠ 1) :
    Monoid.exponent G = 2 ^ (n + 1) := by
  have kills (x : G) : x ^ (2 ^ (n + 1) : ℕ) = 1 := by
    rw [pow_succ', pow_mul, hs, upper]
  apply Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one kills)
  rw [← orderOf_eq_prime_pow (p := 2) (n := n) lower (kills a)]
  exact Monoid.order_dvd_exponent a

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. In (a) every square is a power of a², whose fourth power is trivial. -/
theorem evenPowers (s : G → G) (a : G) (k : G → ℕ)
    (even : ∀ x, s x = (a ^ 2) ^ k x) (fourth : (a ^ 2) ^ 4 = 1) :
    ∀ x, s x ^ 4 = 1 := by
  intro x
  rw [even, ← pow_mul, Nat.mul_comm, pow_mul, fourth, one_pow]

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. D8 involutions and exponent. -/
theorem ordersD8 :
    Nat.card {x : D8 // orderOf x = 2} = 9 ∧ Monoid.exponent D8 = 8 := by
  rw [count sqD8 squaresD8]
  refine ⟨by decide +kernel, powerBound sqD8 squaresD8 D8.a 2 ?_ ?_⟩
  · exact evenPowers sqD8 D8.a (fun x => (sqD8 x).i.val / 2)
      (by decide +kernel) (by decide +kernel)
  · change D8.a ^ 4 ≠ 1
    rw [show 4 = 2 * 2 from rfl, pow_mul, squaresD8]
    decide +kernel

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Q16 involutions and exponent. -/
theorem ordersQ16 :
    Nat.card {x : Q16 // orderOf x = 2} = 1 ∧ Monoid.exponent Q16 = 8 := by
  rw [count sqQ16 squaresQ16]
  refine ⟨by decide +kernel, powerBound sqQ16 squaresQ16 Q16.a 2 ?_ ?_⟩
  · exact evenPowers sqQ16 Q16.a (fun x => (sqQ16 x).i.val / 2)
      (by decide +kernel) (by decide +kernel)
  · change Q16.a ^ 4 ≠ 1
    rw [show 4 = 2 * 2 from rfl, pow_mul, squaresQ16]
    decide +kernel

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. SD16 involutions and exponent. -/
theorem ordersSD16 :
    Nat.card {x : SD16 // orderOf x = 2} = 5 ∧ Monoid.exponent SD16 = 8 := by
  rw [count sqSD16 squaresSD16]
  refine ⟨by decide +kernel, powerBound sqSD16 squaresSD16 SD16.a 2 ?_ ?_⟩
  · exact evenPowers sqSD16 SD16.a (fun x => (sqSD16 x).i.val / 2)
      (by decide +kernel) (by decide +kernel)
  · change SD16.a ^ 4 ≠ 1
    rw [show 4 = 2 * 2 from rfl, pow_mul, squaresSD16]
    decide +kernel

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. M16 involutions and exponent. -/
theorem ordersM16 :
    Nat.card {x : M16 // orderOf x = 2} = 3 ∧ Monoid.exponent M16 = 8 := by
  rw [count sqM16 squaresM16]
  refine ⟨by decide +kernel, powerBound sqM16 squaresM16 M16.a 2 ?_ ?_⟩
  · exact evenPowers sqM16 M16.a (fun x => (sqM16 x).i.val / 2)
      (by decide +kernel) (by decide +kernel)
  · change M16.a ^ 4 ≠ 1
    rw [show 4 = 2 * 2 from rfl, pow_mul, squaresM16]
    decide +kernel

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. By4 involutions and exponent. -/
theorem ordersBy4 :
    Nat.card {x : By4 // orderOf x = 2} = 3 ∧ Monoid.exponent By4 = 4 := by
  rw [count sqBy4 squaresBy4]
  refine ⟨by decide +kernel, powerBound sqBy4 squaresBy4 By4.a 1 ?_ ?_⟩
  · decide +kernel
  · change By4.a ^ 2 ≠ 1
    rw [squaresBy4]
    decide +kernel

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Shear involutions and exponent. -/
theorem ordersShear :
    Nat.card {x : Shear // orderOf x = 2} = 7 ∧ Monoid.exponent Shear = 4 := by
  rw [count sqShear squaresShear]
  refine ⟨by decide +kernel, powerBound sqShear squaresShear Shear.a 1 ?_ ?_⟩
  · decide +kernel
  · change Shear.a ^ 2 ≠ 1
    rw [squaresShear]
    decide +kernel

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. TimesD involutions and exponent. -/
theorem ordersTimesD :
    Nat.card {x : TimesD // orderOf x = 2} = 11 ∧ Monoid.exponent TimesD = 4 := by
  rw [count sqTimesD squaresTimesD]
  refine ⟨by decide +kernel, powerBound sqTimesD squaresTimesD TimesD.r 1 ?_ ?_⟩
  · decide +kernel
  · change TimesD.r ^ 2 ≠ 1
    rw [squaresTimesD]
    decide +kernel

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. TimesQ involutions and exponent. -/
theorem ordersTimesQ :
    Nat.card {x : TimesQ // orderOf x = 2} = 3 ∧ Monoid.exponent TimesQ = 4 := by
  rw [count sqTimesQ squaresTimesQ]
  refine ⟨by decide +kernel, powerBound sqTimesQ squaresTimesQ TimesQ.A 1 ?_ ?_⟩
  · decide +kernel
  · change TimesQ.A ^ 2 ≠ 1
    rw [squaresTimesQ]
    decide +kernel

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Central involutions and exponent. -/
theorem ordersCentral :
    Nat.card {x : Central // orderOf x = 2} = 7 ∧ Monoid.exponent Central = 4 := by
  rw [count sqCentral squaresCentral]
  refine ⟨by decide +kernel, powerBound sqCentral squaresCentral Central.w 1 ?_ ?_⟩
  · decide +kernel
  · change Central.w ^ 2 ≠ 1
    rw [squaresCentral]
    decide +kernel

-- Step 3 (centres). First justify the normal form generating sets.
/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. A two-letter normal form generates. -/
theorem twoLetters [DecidableEq G] (a b : G) (i j : G → ℕ)
    (form : ∀ x, x = a ^ i x * b ^ j x) :
    closure (↑({a, b} : Finset G) : Set G) = ⊤ := by
  apply (eq_top_iff' _).mpr
  intro x
  let K := closure (↑({a, b} : Finset G) : Set G)
  have ha : a ∈ K := subset_closure (by simp)
  have hb : b ∈ K := subset_closure (by simp)
  rw [form x]
  exact K.mul_mem (K.pow_mem ha _) (K.pow_mem hb _)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. A three-letter normal form generates whenever the three letters belong to the closure. -/
theorem threeLetters (S : Finset G) (a b c : G) (i j k : G → ℕ)
    (letters : ∀ K : Subgroup G, (↑S : Set G) ⊆ K → a ∈ K ∧ b ∈ K ∧ c ∈ K)
    (form : ∀ x, x = a ^ i x * b ^ j x * c ^ k x) :
    closure (↑S : Set G) = ⊤ := by
  apply (eq_top_iff' _).mpr
  intro x
  let K := closure (↑S : Set G)
  obtain ⟨ha, hb, hc⟩ := letters K subset_closure
  rw [form x]
  exact K.mul_mem (K.mul_mem (K.pow_mem ha _) (K.pow_mem hb _)) (K.pow_mem hc _)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Centrality is commutation with the letters, by Subgroup.centralizer_closure. -/
theorem centerTest (S Z : Finset G) (gen : closure (↑S : Set G) = ⊤)
    (test : ∀ x, (∀ y ∈ S, y * x = x * y) ↔ x ∈ Z) :
    (↑(center G) : Set G) = ↑Z := by
  rw [← centralizer_univ, ← coe_top, ← gen, centralizer_closure]
  exact Set.ext fun x => (mem_centralizer_iff.trans (test x))

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. The proper centre gives noncommutativity. -/
theorem properCenter [Fintype G] (Z : Finset G) (hz : (↑(center G) : Set G) = ↑Z)
    (size : Fintype.card G = 16) {n : ℕ} (num : Z.card = n) (lt : n < 16) :
    Nat.card G = 16 ∧ ¬ IsMulCommutative G ∧ Nat.card (center G) = n := by
  have hc : Nat.card (center G) = n := by
    change (↑(center G) : Set G).ncard = n
    rw [hz, Set.ncard_coe_finset, num]
  have hg := (Nat.card_eq_fintype_card (α := G)).trans size
  refine ⟨hg, fun h => ?_, hc⟩
  have ht : center G = ⊤ := (eq_top_iff' _).mpr fun x =>
    mem_center_iff.mpr fun y => h.is_comm.comm y x
  rw [ht, card_top, hg] at hc
  omega

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. D8 generators. -/
theorem genD8 :
    closure (↑({D8.a, D8.b} : Finset D8) : Set D8) = ⊤ :=
  twoLetters D8.a D8.b (fun x => x.i.val) (fun x => x.j.val) (by decide +kernel)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. D8 centre. -/
theorem centerD8 :
    (↑(center D8) : Set D8) = ↑({1, D8.a ^ 4} : Finset D8) :=
  centerTest _ _ genD8 (by decide +kernel)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. D8 cardinalities and noncommutativity. -/
theorem sizesD8 :
    Nat.card D8 = 16 ∧ ¬ IsMulCommutative D8 ∧ Nat.card (center D8) = 2 :=
  properCenter _ centerD8 (by decide +kernel) (by decide +kernel) (by decide)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Q16 generators. -/
theorem genQ16 :
    closure (↑({Q16.a, Q16.b} : Finset Q16) : Set Q16) = ⊤ :=
  twoLetters Q16.a Q16.b (fun x => x.i.val) (fun x => x.j.val) (by decide +kernel)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Q16 centre. -/
theorem centerQ16 :
    (↑(center Q16) : Set Q16) = ↑({1, Q16.a ^ 4} : Finset Q16) :=
  centerTest _ _ genQ16 (by decide +kernel)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Q16 cardinalities and noncommutativity. -/
theorem sizesQ16 :
    Nat.card Q16 = 16 ∧ ¬ IsMulCommutative Q16 ∧ Nat.card (center Q16) = 2 :=
  properCenter _ centerQ16 (by decide +kernel) (by decide +kernel) (by decide)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. SD16 generators. -/
theorem genSD16 :
    closure (↑({SD16.a, SD16.b} : Finset SD16) : Set SD16) = ⊤ :=
  twoLetters SD16.a SD16.b (fun x => x.i.val) (fun x => x.j.val) (by decide +kernel)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. SD16 centre. -/
theorem centerSD16 :
    (↑(center SD16) : Set SD16) = ↑({1, SD16.a ^ 4} : Finset SD16) :=
  centerTest _ _ genSD16 (by decide +kernel)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. SD16 cardinalities and noncommutativity. -/
theorem sizesSD16 :
    Nat.card SD16 = 16 ∧ ¬ IsMulCommutative SD16 ∧ Nat.card (center SD16) = 2 :=
  properCenter _ centerSD16 (by decide +kernel) (by decide +kernel) (by decide)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. M16 generators. -/
theorem genM16 :
    closure (↑({M16.a, M16.b} : Finset M16) : Set M16) = ⊤ :=
  twoLetters M16.a M16.b (fun x => x.i.val) (fun x => x.j.val) (by decide +kernel)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. M16 centre. -/
theorem centerM16 :
    (↑(center M16) : Set M16) = ↑({1, M16.a ^ 2, M16.a ^ 4, M16.a ^ 6} : Finset M16) :=
  centerTest _ _ genM16 (by decide +kernel)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. M16 cardinalities and noncommutativity. -/
theorem sizesM16 :
    Nat.card M16 = 16 ∧ ¬ IsMulCommutative M16 ∧ Nat.card (center M16) = 4 :=
  properCenter _ centerM16 (by decide +kernel) (by decide +kernel) (by decide)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. By4 generators. -/
theorem genBy4 :
    closure (↑({By4.a, By4.b} : Finset By4) : Set By4) = ⊤ :=
  twoLetters By4.a By4.b (fun x => x.i.val) (fun x => x.j.val) (by decide +kernel)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. By4 centre. -/
theorem centerBy4 :
    (↑(center By4) : Set By4) = ↑({1, By4.a ^ 2, By4.b ^ 2, By4.a ^ 2 * By4.b ^ 2} : Finset By4) :=
  centerTest _ _ genBy4 (by decide +kernel)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. By4 cardinalities and noncommutativity. -/
theorem sizesBy4 :
    Nat.card By4 = 16 ∧ ¬ IsMulCommutative By4 ∧ Nat.card (center By4) = 4 :=
  properCenter _ centerBy4 (by decide +kernel) (by decide +kernel) (by decide)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Shear generators. -/
theorem genShear :
    closure (↑({Shear.a, Shear.d} : Finset Shear) : Set Shear) = ⊤ :=
  by
    refine threeLetters _ Shear.a Shear.c Shear.d (fun x => x.i.val)
      (fun x => x.j.val) (fun x => x.k.val) ?_ (by decide +kernel)
    intro K h
    have ha : Shear.a ∈ K := h (by simp)
    have hd : Shear.d ∈ K := h (by simp)
    have rel : Shear.c = Shear.a⁻¹ * (Shear.d * Shear.a * Shear.d⁻¹) := by decide +kernel
    exact ⟨ha, rel.symm ▸ K.mul_mem (K.inv_mem ha) (K.mul_mem (K.mul_mem hd ha) (K.inv_mem hd)), hd⟩

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Shear centre. -/
theorem centerShear :
    (↑(center Shear) : Set Shear) = ↑({1, Shear.a ^ 2, Shear.c, Shear.a ^ 2 * Shear.c} : Finset Shear) :=
  centerTest _ _ genShear (by decide +kernel)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Shear cardinalities and noncommutativity. -/
theorem sizesShear :
    Nat.card Shear = 16 ∧ ¬ IsMulCommutative Shear ∧ Nat.card (center Shear) = 4 :=
  properCenter _ centerShear (by decide +kernel) (by decide +kernel) (by decide)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. In (d) test the two generators of the second factor and use the product centre formula. -/
theorem productCenter [DecidableEq H] (a b : H) (i j : H → ℕ)
    (form : ∀ x, x = b ^ i x * a ^ j x)
    (test : ∀ x, (∀ y ∈ ({b, a} : Finset H), y * x = x * y) ↔ x ∈ ({1, a ^ 2} : Finset H))
    (Z : Finset (Multiplicative (ZMod 2) × H))
    (pairs : ∀ x : Multiplicative (ZMod 2) × H, x.2 ∈ ({1, a ^ 2} : Finset H) ↔ x ∈ Z) :
    (↑(center (Multiplicative (ZMod 2) × H)) : Set (Multiplicative (ZMod 2) × H)) = ↑Z := by
  have factor := centerTest _ _ (twoLetters b a i j form) test
  rw [Subgroup.center_prod]
  ext x
  change x.1 ∈ center _ ∧ x.2 ∈ (↑(center H) : Set H) ↔ x ∈ Z
  have first : x.1 ∈ center _ := mem_center_iff.mpr fun y => mul_comm y _
  rw [factor, and_iff_right first]
  exact pairs x

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. TimesD generators. -/
theorem genTimesD :
    closure (↑({TimesD.u, TimesD.r, TimesD.s} : Finset TimesD) : Set TimesD) = ⊤ :=
  by
    refine threeLetters _ TimesD.u TimesD.s TimesD.r
      (fun x => x.1.toAdd.val)
      (fun x => match x.2 with | .r _ => 0 | .sr _ => 1)
      (fun x => match x.2 with | .r t | .sr t => t.val) ?_ (by decide +kernel)
    intro K h
    exact ⟨h (by simp), h (by simp), h (by simp)⟩

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. TimesD centre. -/
theorem centerTimesD :
    (↑(center TimesD) : Set TimesD) = ↑({1, TimesD.u, TimesD.r ^ 2, TimesD.u * TimesD.r ^ 2} : Finset TimesD) :=
  productCenter (H := DihedralGroup 4) (.r 1) (.sr 0)
    (fun x => match x with | .r _ => 0 | .sr _ => 1)
    (fun x => match x with | .r t | .sr t => t.val)
    (by decide +kernel) (by decide +kernel) _ (by decide +kernel)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. TimesD cardinalities and noncommutativity. -/
theorem sizesTimesD :
    Nat.card TimesD = 16 ∧ ¬ IsMulCommutative TimesD ∧ Nat.card (center TimesD) = 4 :=
  properCenter _ centerTimesD (by decide +kernel) (by decide +kernel) (by decide)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. TimesQ generators. -/
theorem genTimesQ :
    closure (↑({TimesQ.u, TimesQ.A, TimesQ.B} : Finset TimesQ) : Set TimesQ) = ⊤ :=
  by
    refine threeLetters _ TimesQ.u TimesQ.B TimesQ.A
      (fun x => x.1.toAdd.val)
      (fun x => match x.2 with | .a _ => 0 | .xa _ => 1)
      (fun x => match x.2 with | .a t | .xa t => t.val) ?_ (by decide +kernel)
    intro K h
    exact ⟨h (by simp), h (by simp), h (by simp)⟩

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. TimesQ centre. -/
theorem centerTimesQ :
    (↑(center TimesQ) : Set TimesQ) = ↑({1, TimesQ.u, TimesQ.A ^ 2, TimesQ.u * TimesQ.A ^ 2} : Finset TimesQ) :=
  productCenter (H := QuaternionGroup 2) (.a 1) (.xa 0)
    (fun x => match x with | .a _ => 0 | .xa _ => 1)
    (fun x => match x with | .a t | .xa t => t.val)
    (by decide +kernel) (by decide +kernel) _ (by decide +kernel)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. TimesQ cardinalities and noncommutativity. -/
theorem sizesTimesQ :
    Nat.card TimesQ = 16 ∧ ¬ IsMulCommutative TimesQ ∧ Nat.card (center TimesQ) = 4 :=
  properCenter _ centerTimesQ (by decide +kernel) (by decide +kernel) (by decide)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Central generators. -/
theorem genCentral :
    closure (↑({Central.w, Central.x, Central.y} : Finset Central) : Set Central) = ⊤ :=
  by
    refine threeLetters _ Central.w Central.x Central.y
      (fun x => x.i.val) (fun x => x.j.val) (fun x => x.k.val) ?_ (by decide +kernel)
    intro K h
    exact ⟨h (by simp), h (by simp), h (by simp)⟩

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Central centre. -/
theorem centerCentral :
    (↑(center Central) : Set Central) = ↑({1, Central.w, Central.w ^ 2, Central.w ^ 3} : Finset Central) :=
  centerTest _ _ genCentral (by decide +kernel)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Central cardinalities and noncommutativity. -/
theorem sizesCentral :
    Nat.card Central = 16 ∧ ¬ IsMulCommutative Central ∧ Nat.card (center Central) = 4 :=
  properCenter _ centerCentral (by decide +kernel) (by decide +kernel) (by decide)

-- Step 4 (generators). Cyclicity rules out rank one.
/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. A noncommutative finite group needs at least two generators. -/
theorem atLeastTwo [Finite G] (nc : ¬ IsMulCommutative G) : 2 ≤ Group.rank G := by
  classical
  by_contra! h
  obtain ⟨S, size, gen⟩ := Group.rank_spec G
  have cyc : IsCyclic G := by
    apply isCyclic_iff_exists_zpowers_eq_top.mpr
    rcases (show S.card = 0 ∨ S.card = 1 by omega) with hz | ho
    · have hS := Finset.card_eq_zero.mp hz
      refine ⟨1, top_unique ?_⟩
      rw [← gen, hS]
      simp
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp ho
      exact ⟨x, by simpa [zpowers_eq_closure] using gen⟩
  exact nc IsCyclic.isMulCommutative

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. In an exponent-two quotient the four listed cosets are closed, even with repetitions. -/
theorem four (sq : ∀ x : H, x ^ 2 = 1) (a b : H) :
    ∃ V : Subgroup H, a ∈ V ∧ b ∈ V ∧ Nat.card V ≤ 4 := by
  have comm := (Commute.of_orderOf_dvd_two
    (fun x : H => orderOf_dvd_iff_pow_eq_one.mpr (sq x)) a b).eq
  have cancel (x : H) : x * x = 1 := (pow_two x).symm.trans (sq x)
  let T : Set H := {1, a, b, a * b}
  have ma (x : H) (hx : x ∈ T) : x * a ∈ T := by
    rcases hx with rfl | rfl | rfl | rfl
    · simp [T]
    · simp [T, cancel]
    · simp [T, ← comm]
    · rw [mul_assoc, ← comm, ← mul_assoc, cancel, one_mul]
      simp [T]
  have mb (x : H) (hx : x ∈ T) : x * b ∈ T := by
    rcases hx with rfl | rfl | rfl | rfl
    · simp [T]
    · simp [T]
    · simp [T, cancel]
    · simp [T, mul_assoc, cancel]
  let V : Subgroup H := {
    carrier := T
    one_mem' := by simp [T]
    mul_mem' := by
      intro x y hx hy
      rcases hy with rfl | rfl | rfl | rfl
      · rwa [mul_one]
      · exact ma x hx
      · exact mb x hx
      · rw [← mul_assoc]
        exact mb _ (ma x hx)
    inv_mem' := by
      intro x hx
      rwa [inv_eq_of_mul_eq_one_right (cancel x)] }
  refine ⟨V, show a ∈ T by simp [T], show b ∈ T by simp [T], ?_⟩
  change T.ncard ≤ 4
  unfold T
  apply (Set.ncard_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (Set.ncard_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (Set.ncard_insert_le _ _).trans
  simp

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. The inverse image of the four cosets has at most eight elements. -/
theorem fourCosets (N : Subgroup G) [N.Normal] (size : Nat.card N = 2)
    (squares : ∀ x : G, x ^ 2 ∈ N) (g h : G) :
    ∃ U : Subgroup G, g ∈ U ∧ h ∈ U ∧ Nat.card U ≤ 8 := by
  have sq : ∀ x : G ⧸ N, x ^ 2 = 1 := by
    intro x
    induction x using QuotientGroup.induction_on with
    | _ y =>
      change (QuotientGroup.mk' N y) ^ 2 = 1
      rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact squares y
  obtain ⟨V, hg, hh, hv⟩ := four sq (QuotientGroup.mk' N g) (QuotientGroup.mk' N h)
  refine ⟨V.comap (QuotientGroup.mk' N), hg, hh, ?_⟩
  have bound : Nat.card (V.comap (QuotientGroup.mk' N)) = Nat.card N * Nat.card V :=
    (Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet N (V : Set (G ⧸ N)))).trans
      (Nat.card_prod _ _)
  rw [bound, size]
  omega

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Build the central square subgroup and exclude a generating pair. -/
theorem atLeastThree [Finite G] (size : Nat.card G = 16) (nc : ¬ IsMulCommutative G)
    (s : G → G) (hs : ∀ x, x ^ 2 = s x) (z w : G) (hz : z ∈ center G)
    (hne : z ≠ 1) (hz2 : s z = 1) (hit : s w = z) (allSq : ∀ x, s x = 1 ∨ s x = z) :
    3 ≤ Group.rank G := by
  classical
  have zz : z * z = 1 := by rw [← pow_two, hs, hz2]
  let N : Subgroup G := {
    carrier := {1, z}
    one_mem' := Or.inl rfl
    mul_mem' := by
      rintro x y (rfl | rfl) (rfl | rfl)
      · exact Or.inl (one_mul _)
      · exact Or.inr (one_mul _)
      · exact Or.inr (mul_one _)
      · exact Or.inl zz
    inv_mem' := by
      rintro x (rfl | rfl)
      · exact Or.inl inv_one
      · exact Or.inr (inv_eq_of_mul_eq_one_right zz) }
  have rangeSq : Set.range (fun x : G => x ^ 2) = (N : Set G) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change y ^ 2 ∈ N
      rw [hs]
      exact allSq y
    · rintro (rfl | rfl)
      · exact ⟨1, one_pow _⟩
      · exact ⟨w, (hs w).trans hit⟩
  have normal : N.Normal := normal_of_le_center (by
    rintro x (rfl | rfl)
    · exact (center G).one_mem
    · exact hz)
  have two : Nat.card N = 2 := Set.ncard_pair (Ne.symm hne)
  have eight : Nat.card (G ⧸ N) = 8 := by
    have := N.card_eq_card_quotient_mul_card_subgroup
    rw [size, two] at this
    omega
  by_contra! h
  obtain ⟨S, num, gen⟩ := Group.rank_spec G
  have := atLeastTwo nc
  obtain ⟨g, k, _, rfl⟩ := Finset.card_eq_two.mp (show S.card = 2 by omega)
  obtain ⟨U, hg, hk, hu⟩ := fourCosets N two (fun x => by
    change x ^ 2 ∈ (N : Set G)
    rw [← rangeSq]
    exact ⟨x, rfl⟩) g k
  have ht : U = ⊤ := by
    apply top_unique
    rw [← gen, U.closure_le]
    simp only [Finset.coe_insert, Finset.coe_singleton]
    rintro x (rfl | rfl)
    · exact hg
    · exact hk
  rw [ht, card_top] at hu
  have := N.card_eq_card_quotient_mul_card_subgroup
  rw [eight, two] at this
  omega

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. D8 rank. -/
theorem rankD8 : Group.rank D8 = 2 := by
  apply Nat.le_antisymm ((Group.rank_le genD8).trans (by decide +kernel))
  exact atLeastTwo sizesD8.2.1

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Q16 rank. -/
theorem rankQ16 : Group.rank Q16 = 2 := by
  apply Nat.le_antisymm ((Group.rank_le genQ16).trans (by decide +kernel))
  exact atLeastTwo sizesQ16.2.1

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. SD16 rank. -/
theorem rankSD16 : Group.rank SD16 = 2 := by
  apply Nat.le_antisymm ((Group.rank_le genSD16).trans (by decide +kernel))
  exact atLeastTwo sizesSD16.2.1

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. M16 rank. -/
theorem rankM16 : Group.rank M16 = 2 := by
  apply Nat.le_antisymm ((Group.rank_le genM16).trans (by decide +kernel))
  exact atLeastTwo sizesM16.2.1

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. By4 rank. -/
theorem rankBy4 : Group.rank By4 = 2 := by
  apply Nat.le_antisymm ((Group.rank_le genBy4).trans (by decide +kernel))
  exact atLeastTwo sizesBy4.2.1

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Shear rank. -/
theorem rankShear : Group.rank Shear = 2 := by
  apply Nat.le_antisymm ((Group.rank_le genShear).trans (by decide +kernel))
  exact atLeastTwo sizesShear.2.1

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. TimesD rank. -/
theorem rankTimesD : Group.rank TimesD = 3 := by
  apply Nat.le_antisymm ((Group.rank_le genTimesD).trans (by decide +kernel))
  refine atLeastThree sizesTimesD.1 sizesTimesD.2.1 sqTimesD squaresTimesD
    ((1, .r 2) : TimesD) TimesD.r ?_ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  change ((1, .r 2) : TimesD) ∈ (↑(center TimesD) : Set TimesD)
  rw [centerTimesD]
  exact Finset.mem_coe.mpr (by decide +kernel)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. TimesQ rank. -/
theorem rankTimesQ : Group.rank TimesQ = 3 := by
  apply Nat.le_antisymm ((Group.rank_le genTimesQ).trans (by decide +kernel))
  refine atLeastThree sizesTimesQ.1 sizesTimesQ.2.1 sqTimesQ squaresTimesQ
    ((1, .a 2) : TimesQ) TimesQ.A ?_ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  change ((1, .a 2) : TimesQ) ∈ (↑(center TimesQ) : Set TimesQ)
  rw [centerTimesQ]
  exact Finset.mem_coe.mpr (by decide +kernel)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Central rank. -/
theorem rankCentral : Group.rank Central = 3 := by
  apply Nat.le_antisymm ((Group.rank_le genCentral).trans (by decide +kernel))
  refine atLeastThree sizesCentral.1 sizesCentral.2.1 sqCentral squaresCentral
    (Central.w ^ 2) Central.w ?_ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  change (Central.w ^ 2) ∈ (↑(center Central) : Set Central)
  rw [centerCentral]
  exact Finset.mem_coe.mpr (by decide +kernel)

-- Step 5 (separation). Read off triples and transport them along an isomorphism.
/-- grp.pgroups.order-16-invariants. Row labels for the nine normal forms. -/
inductive Model where
  | d8 | q16 | sd16 | m16 | by4 | shear | timesd | timesq | central
  deriving DecidableEq, Fintype

/-- grp.pgroups.order-16-invariants. Underlying type of a row. -/
def Model.carrier : Model → Type
  | .d8 => D8
  | .q16 => Q16
  | .sd16 => SD16
  | .m16 => M16
  | .by4 => By4
  | .shear => Shear
  | .timesd => TimesD
  | .timesq => TimesQ
  | .central => Central

/-- grp.pgroups.order-16-invariants. The group structure of each row. -/
instance (m : Model) : Group m.carrier := by
  cases m <;> unfold Model.carrier <;> infer_instance

/-- grp.pgroups.order-16-invariants. Finite enumeration of each row. -/
instance (m : Model) : Fintype m.carrier := by
  cases m <;> unfold Model.carrier <;> infer_instance

/-- grp.pgroups.order-16-invariants. The columns d, i and exp. -/
def Model.triple : Model → ℕ × ℕ × ℕ
  | .d8 => (2, 9, 8)
  | .q16 => (2, 1, 8)
  | .sd16 => (2, 5, 8)
  | .m16 => (2, 3, 8)
  | .by4 => (2, 3, 4)
  | .shear => (2, 7, 4)
  | .timesd => (3, 11, 4)
  | .timesq => (3, 3, 4)
  | .central => (3, 7, 4)

/-- grp.pgroups.order-16-invariants. Centre column. -/
def Model.centerOrder : Model → ℕ
  | .d8 | .q16 | .sd16 => 2
  | _ => 4

/-- grp.pgroups.order-16-invariants. The three invariants of an arbitrary finite group. -/
noncomputable def invariants (K : Type) [Group K] [Finite K] : ℕ × ℕ × ℕ :=
  (Group.rank K, Nat.card {x : K // orderOf x = 2}, Monoid.exponent K)

/-- grp.pgroups.order-16-invariants. All numerical assertions for one row. -/
def Correct (m : Model) : Prop :=
  Nat.card m.carrier = 16 ∧ ¬ IsMulCommutative m.carrier ∧
  invariants m.carrier = m.triple ∧ Nat.card (center m.carrier) = m.centerOrder

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Assemble the conclusions of the first four steps. -/
theorem rows (m : Model) : Correct m := by
  cases m
  · exact ⟨sizesD8.1, sizesD8.2.1, Prod.ext rankD8
      (Prod.ext ordersD8.1 ordersD8.2), sizesD8.2.2⟩
  · exact ⟨sizesQ16.1, sizesQ16.2.1, Prod.ext rankQ16
      (Prod.ext ordersQ16.1 ordersQ16.2), sizesQ16.2.2⟩
  · exact ⟨sizesSD16.1, sizesSD16.2.1, Prod.ext rankSD16
      (Prod.ext ordersSD16.1 ordersSD16.2), sizesSD16.2.2⟩
  · exact ⟨sizesM16.1, sizesM16.2.1, Prod.ext rankM16
      (Prod.ext ordersM16.1 ordersM16.2), sizesM16.2.2⟩
  · exact ⟨sizesBy4.1, sizesBy4.2.1, Prod.ext rankBy4
      (Prod.ext ordersBy4.1 ordersBy4.2), sizesBy4.2.2⟩
  · exact ⟨sizesShear.1, sizesShear.2.1, Prod.ext rankShear
      (Prod.ext ordersShear.1 ordersShear.2), sizesShear.2.2⟩
  · exact ⟨sizesTimesD.1, sizesTimesD.2.1, Prod.ext rankTimesD
      (Prod.ext ordersTimesD.1 ordersTimesD.2), sizesTimesD.2.2⟩
  · exact ⟨sizesTimesQ.1, sizesTimesQ.2.1, Prod.ext rankTimesQ
      (Prod.ext ordersTimesQ.1 ordersTimesQ.2), sizesTimesQ.2.2⟩
  · exact ⟨sizesCentral.1, sizesCentral.2.1, Prod.ext rankCentral
      (Prod.ext ordersCentral.1 ordersCentral.2), sizesCentral.2.2⟩

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Rank, the order-two subtype and the exponent transport across isomorphisms. -/
theorem transport [Finite G] [Finite H] (e : G ≃* H) :
    invariants G = invariants H := by
  refine Prod.ext (Group.rank_congr e) (Prod.ext ?_ (Monoid.exponent_eq_of_mulEquiv e))
  change Nat.card {x : G // orderOf x = 2} = Nat.card {x : H // orderOf x = 2}
  apply Nat.card_congr
  exact e.toEquiv.subtypeEquiv fun x => by
    change orderOf x = 2 ↔ orderOf (e x) = 2
    rw [e.orderOf_eq]

/-- grp.pgroups.order-16-invariants. The table, distinct triples and pairwise nonisomorphism. -/
def Table : Prop :=
  (∀ m, Correct m) ∧ Function.Injective Model.triple ∧
  ∀ m n : Model, m ≠ n → IsEmpty (m.carrier ≃* n.carrier)

/-- grp.pgroups.order-16-invariants.proof-compute-squares-and-centres. Separate the computed rows by the three invariants. -/
theorem computeSquaresAndCentres : Table := by
  have distinct : ∀ m n : Model, m.triple = n.triple → m = n := by decide +kernel
  refine ⟨rows, fun {m n} => distinct m n, fun m n h => ⟨fun e => h (distinct m n ?_)⟩⟩
  rw [← (rows m).2.2.1, ← (rows n).2.2.1, transport e]

/-- grp.pgroups.order-16-invariants. The nine nonabelian groups and the invariants separating them. -/
theorem order16Invariants : Table := computeSquaresAndCentres

#print axioms computeSquaresAndCentres
#print axioms order16Invariants

end Arche.Lessons.PGroups.Order16Invariants
