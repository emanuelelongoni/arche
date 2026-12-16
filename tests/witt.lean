import Arche

open Polynomial Arche.Witt

-- VII.5.13. Only the numerical divisibility is supplied.
example (a d n : ℕ) (ha : 1 < a) (hd : 0 < d) (hlt : d < n)
    (divides : (a : ℤ)^d - 1 ∣ (a : ℤ)^n - 1) :
    (cyclotomic n ℤ).eval ↑a ∣ ((a : ℤ)^n - 1) / ((a : ℤ)^d - 1) :=
  quotientFactor ha hd hlt divides

example :
    0 < (4 : ℤ) ∧ 0 < (2 : ℤ) ∧ 0 < (12 : ℤ) ∧
    (4 : ℤ) ∣ 12 ∧ (2 : ℤ) ∣ 12 ∧ (12 : ℤ) / 2 = 6 ∧ ¬(4 : ℤ) ∣ (12 : ℤ) / 2 :=
  lostFour

example :
    (cyclotomic 1 ℤ).eval 3 = 2 ∧ (cyclotomic 2 ℤ).eval 3 = 4 ∧
    (2 : ℤ) ∣ (cyclotomic 1 ℤ).eval 3 ∧ (2 : ℤ) ∣ (cyclotomic 2 ℤ).eval 3 :=
  shareTwo

-- VII.5.12. All primitive roots are on the strict side.
example {n a : ℕ} (hn : 1 < n) (ha : 1 < a) (z : ℂ) (hz : IsPrimitiveRoot z n) :
    (a : ℝ) - 1 < ‖(a : ℂ) - z‖ :=
  farther hn ha z hz

example {n a : ℕ} (hn : 1 < n) (ha : 1 < a) :
    a - 1 < ((cyclotomic n ℤ).eval ↑a).natAbs :=
  productBound hn ha

example {n a : ℕ} (hn : 0 < n) (ha : 1 < a)
    (divides : (cyclotomic n ℤ).eval ↑a ∣ (a : ℤ) - 1) : n = 1 :=
  smallDivisor hn ha divides

-- VII.5.14, fourth bullet. An empty index set is allowed.
example {q n r : ℕ} (hq : 1 < q) (hn : 0 < n) (d : Fin r → ℕ)
    (bounds : ∀ i, 0 < d i ∧ d i < n)
    (exactDiv : ∀ i, (q : ℤ) ^ d i - 1 ∣ (q : ℤ) ^ n - 1)
    (eq : (q : ℤ) ^ n - 1 = ((q : ℤ) - 1) +
      ∑ i, ((q : ℤ) ^ n - 1) / ((q : ℤ) ^ d i - 1)) :
    (cyclotomic n ℤ).eval ↑q ∣ (q : ℤ) - 1 ∧ n = 1 :=
  classEquation hq hn d bounds exactDiv eq

example :
    (4 : ℤ)^1 - 1 = 3 ∧ (4 : ℤ)^3 - 1 = 63 ∧
    (4 : ℤ)^1 - 1 ∣ (4 : ℤ)^3 - 1 ∧
    ((4 : ℤ)^3 - 1) / ((4 : ℤ)^1 - 1) = 21 ∧
    (cyclotomic 3 ℤ).eval 4 = 21 ∧
    (cyclotomic 3 ℤ).eval 4 ∣ ((4 : ℤ)^3 - 1) / ((4 : ℤ)^1 - 1) :=
  newBase

example :
    1 < (4 : ℕ) ∧ 0 < (3 : ℕ) ∧ 3 ≤ (3 : ℕ) ∧
    (4 : ℤ)^3 - 1 ∣ (4 : ℤ)^3 - 1 ∧
    ((4 : ℤ)^3 - 1) / ((4 : ℤ)^3 - 1) = 1 ∧
    ¬ (cyclotomic 3 ℤ).eval 4 ∣ ((4 : ℤ)^3 - 1) / ((4 : ℤ)^3 - 1) :=
  equalIndices

/-- info: 'Arche.Witt.readExponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.Witt.readExponents

/-- info: 'Arche.Witt.setAside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.Witt.setAside

/-- info: 'Arche.Witt.keepTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.Witt.keepTop

/-- info: 'Arche.Witt.quotientFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.Witt.quotientFactor

/-- info: 'Arche.Witt.lostFour' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Arche.Witt.lostFour

/-- info: 'Arche.Witt.shareTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.Witt.shareTwo

/-- info: 'Arche.Witt.farther' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.Witt.farther

/-- info: 'Arche.Witt.productBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.Witt.productBound

/-- info: 'Arche.Witt.smallDivisor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.Witt.smallDivisor

/-- info: 'Arche.Witt.classEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.Witt.classEquation

/-- info: 'Arche.Witt.newBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.Witt.newBase

/-- info: 'Arche.Witt.equalIndices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.Witt.equalIndices
