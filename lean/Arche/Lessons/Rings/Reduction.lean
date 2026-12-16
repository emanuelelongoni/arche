import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Aluffi V.5.15. Reduction can hide a nonunit in two different ways. -/
namespace Arche.Reduction
open Polynomial
noncomputable section

def res (p : ℕ) (f : ℤ[X]) := f.map (Int.castRingHom (ZMod p))

theorem topTerm (p : ℕ) [Fact p.Prime] (f : ℤ[X]) (hf : f ≠ 0) :
    (res p f).degree = f.degree ↔ ¬ (p:ℤ) ∣ f.leadingCoeff := by
  have top : (res p f).coeff f.natDegree ≠ 0 ↔ ¬ (p:ℤ) ∣ f.leadingCoeff := by
    rw [res, coeff_map, coeff_natDegree, Int.coe_castRingHom, ne_eq,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [← top]
  constructor
  · intro deg
    have nonzero : res p f ≠ 0 := by rwa [ne_eq, ← degree_eq_bot, deg, degree_eq_bot]
    rw [← natDegree_eq_of_degree_eq deg, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr nonzero
  · intro survives
    apply le_antisymm degree_map_le
    rw [degree_eq_natDegree hf]
    exact le_degree_of_ne_zero survives

theorem primitiveFactor (f g : ℤ[X]) (prim : f.IsPrimitive)
    (divides : g ∣ f) (nu : ¬ IsUnit g) : 0 < g.natDegree := by
  by_contra! h
  have eq := eq_C_of_natDegree_le_zero h
  rw [eq] at nu divides
  exact nu (isUnit_C.mpr (prim _ divides))

theorem keepBoth (p : ℕ) [Fact p.Prime] (f g h : ℤ[X]) (eq : f = g*h)
    (hf : f ≠ 0) (deg : (res p f).degree = f.degree) :
    (res p g).natDegree = g.natDegree ∧ (res p h).natDegree = h.natDegree := by
  have hn : res p f ≠ 0 := by rwa [ne_eq, ← degree_eq_bot, deg, degree_eq_bot]
  have prod : res p f = res p g * res p h := by rw [eq, res, Polynomial.map_mul]; rfl
  have sum := natDegree_eq_of_degree_eq deg
  rw [eq] at hf
  rw [prod] at hn
  obtain ⟨hg, hh⟩ := mul_ne_zero_iff.mp hf
  obtain ⟨hg', hh'⟩ := mul_ne_zero_iff.mp hn
  rw [prod, eq, natDegree_mul hg hh, natDegree_mul hg' hh'] at sum
  have left : (res p g).natDegree ≤ g.natDegree := natDegree_map_le
  have right : (res p h).natDegree ≤ h.natDegree := natDegree_map_le
  omega

theorem testPrime (p : ℕ) [Fact p.Prime] (f : ℤ[X]) (prim : f.IsPrimitive)
    (deg : (res p f).degree = f.degree) (irr : Irreducible (res p f)) : Irreducible f := by
  contrapose irr
  by_cases hu : IsUnit f
  · exact fun hi => hi.not_isUnit (hu.map (mapRingHom (Int.castRingHom (ZMod p))))
  obtain ⟨g, h, ng, nh, eq⟩ := (irreducible_or_factor hu).resolve_left irr
  have dg := primitiveFactor f g prim ⟨h, eq⟩ ng
  have dh := primitiveFactor f h prim ⟨g, eq.trans (mul_comm _ _)⟩ nh
  obtain ⟨dg', dh'⟩ := keepBoth p f g h eq prim.ne_zero deg
  have pg := not_isUnit_of_natDegree_pos (res p g) (dg' ▸ dg)
  have ph := not_isUnit_of_natDegree_pos (res p h) (dh' ▸ dh)
  have prod : res p f = res p g * res p h := by rw [eq, res, Polynomial.map_mul]; rfl
  exact fun hi => (hi.isUnit_or_isUnit prod).elim pg ph

/- The common reduction. V.5.3 is quoted only for a quadratic. -/
def binary : (ZMod 2)[X] := X^2 + X + 1

theorem binaryCheck : binary.natDegree = 2 ∧ binary.eval 0 = 1 ∧ binary.eval 1 = 1 ∧
    (∀ x : ZMod 2, ¬ IsRoot binary x) ∧ Irreducible binary := by
  have zero : binary.eval 0 = 1 := by simp [binary]
  have one : binary.eval 1 = 1 := by simp [binary]; decide
  have none : ∀ x : ZMod 2, ¬ IsRoot binary x := by
    intro x
    have choices : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases choices x with rfl | rfl <;> simp [IsRoot, zero, one]
  have deg : binary.natDegree = 2 := by
    simpa [binary] using (natDegree_quadratic (a := (1:ZMod 2)) (b:=1) (c:=1) one_ne_zero)
  exact ⟨deg, zero, one, none,
    irreducible_of_degree_le_three_of_not_isRoot (by simp [deg]) none⟩

def original : ℤ[X] := X^2 + X + 1
def scaled : ℤ[X] := C 3 * X^2 + C 3 * X + C 3
def cubic : ℤ[X] := C 2 * X^3 + C 3 * X^2 + C 3 * X + C 1

/-- Read the input coefficients before looking for integer factors. -/
theorem parityImages : res 2 original = binary ∧ res 2 scaled = binary ∧ res 2 cubic = binary := by
  have even : (2 : ZMod 2) = 0 := by decide
  have odd : (3 : ZMod 2) = 1 := by decide
  simp only [original, scaled, cubic, res, binary, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_one, map_C, map_X, Int.coe_castRingHom,
    Int.cast_ofNat, even, odd, C_0, C_1, zero_mul, one_mul, zero_add, and_self]

theorem primitiveAtOne (f : ℤ[X]) (h : f.coeff 0 = 1) : f.IsPrimitive := by
  intro d hd
  exact isUnit_of_dvd_one (h ▸ (C_dvd_iff_dvd_coeff d f).mp hd 0)

theorem basic : original.IsPrimitive ∧ original.degree = 2 ∧ ¬ IsUnit original ∧
    res 2 original = binary := by
  have prim := primitiveAtOne original (by simp [original])
  have deg : original.degree = 2 := by
    simpa [original] using (degree_quadratic (a := (1:ℤ)) (b:=1) (c:=1) one_ne_zero)
  exact ⟨prim, deg, not_isUnit_of_degree_pos _ (by rw [deg]; decide), by simp [res, original, binary]⟩

theorem firstCheck : original = X^2 + X + 1 ∧ original.IsPrimitive ∧
    original.degree = 2 ∧ (res 2 original).degree = original.degree ∧
    res 2 original = binary ∧ Irreducible (res 2 original) ∧ Irreducible original := by
  obtain ⟨prim, deg, _, image⟩ := basic
  have keep : (res 2 original).degree = original.degree := by
    apply (topTerm 2 original prim.ne_zero).mpr
    have lead : original.leadingCoeff = 1 := by
      simpa [original] using (leadingCoeff_quadratic (a := (1:ℤ)) (b:=1) (c:=1) one_ne_zero)
    rw [lead]
    decide
  have irr : Irreducible (res 2 original) := image.symm ▸ binaryCheck.2.2.2.2
  exact ⟨rfl, prim, deg, keep, image, irr, testPrime 2 original prim keep irr⟩

theorem contentTrap : scaled = C 3 * original ∧ scaled.content = 3 ∧ ¬ scaled.IsPrimitive ∧
    ¬ IsUnit (C (3:ℤ)) ∧ ¬ IsUnit original ∧ ¬ Irreducible scaled ∧
    res 2 (C 3) = 1 ∧ res 2 scaled = binary ∧
    (res 2 scaled).degree = scaled.degree ∧ Irreducible (res 2 scaled) := by
  have split : scaled = C 3 * original := by unfold scaled original; ring
  have non : ¬ IsUnit (C (3:ℤ)) := by rw [isUnit_C, Int.isUnit_iff]; decide
  obtain ⟨prim, _, nu, image⟩ := basic
  have failure : ¬ Irreducible scaled := fun i => (i.isUnit_or_isUnit split).elim non nu
  have c : scaled.content = 3 := by
    rw [split, content_C_mul, prim.content_eq_one, mul_one]
    rfl
  have bad : ¬ scaled.IsPrimitive := fun h => by
    have hc := h.content_eq_one
    rw [c] at hc
    contradiction
  have lost : res 2 (C 3) = 1 := by
    simp only [res, map_C, Int.coe_castRingHom, Int.cast_ofNat, show (3:ZMod 2) = 1 by decide, C_1]
  have red : res 2 scaled = binary := by
    rw [split, res, Polynomial.map_mul]
    change res 2 (C 3) * res 2 original = binary
    rw [lost, one_mul, image]
  have keep : (res 2 scaled).degree = scaled.degree := by
    rw [red, degree_eq_natDegree binaryCheck.2.2.2.2.ne_zero, binaryCheck.1,
      scaled, degree_quadratic (by decide)]
    rfl
  exact ⟨split, c, bad, non, nu, failure, lost, red, keep, red.symm ▸ binaryCheck.2.2.2.2⟩

theorem degreeTrap : cubic.IsPrimitive ∧ cubic = (C 2 * X + 1) * original ∧
    ¬ IsUnit (C (2:ℤ) * X + 1) ∧ ¬ IsUnit original ∧ ¬ Irreducible cubic ∧
    res 2 (C 2 * X + 1) = 1 ∧ res 2 cubic = binary ∧
    cubic.degree = 3 ∧ (res 2 cubic).degree = 2 ∧ Irreducible (res 2 cubic) := by
  have prim := primitiveAtOne cubic (by simp [cubic])
  have split : cubic = (C 2 * X + 1) * original := by unfold cubic original; norm_num; ring
  have line : ¬ IsUnit (C (2:ℤ) * X + 1) := by
    apply not_isUnit_of_natDegree_pos
    rw [← C_1, natDegree_linear (by decide)]
    decide
  have nu := basic.2.2.1
  have failure : ¬ Irreducible cubic := fun i => (i.isUnit_or_isUnit split).elim line nu
  have lost : res 2 (C 2 * X + 1) = 1 := by
    simp only [res, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
      map_C, Int.coe_castRingHom, Int.cast_ofNat, show (2:ZMod 2) = 0 by decide, C_0,
      zero_mul, zero_add]
  have red : res 2 cubic = binary := by
    rw [split, res, Polynomial.map_mul]
    change res 2 (C 2 * X + 1) * res 2 original = binary
    rw [lost, one_mul, basic.2.2.2]
  refine ⟨prim, split, line, nu, failure, lost, red, degree_cubic (by decide), ?_, ?_⟩
  · rw [red, degree_eq_natDegree binaryCheck.2.2.2.2.ne_zero, binaryCheck.1]
    rfl
  · rw [red]; exact binaryCheck.2.2.2.2

theorem threeCheck : res 2 original = res 2 scaled ∧ res 2 scaled = res 2 cubic ∧
    Irreducible (res 2 original) ∧ Irreducible original ∧
    ¬ Irreducible scaled ∧ ¬ Irreducible cubic := by
  obtain ⟨a, b, c⟩ := parityImages
  have common : Irreducible (res 2 original) := a.symm ▸ binaryCheck.2.2.2.2
  obtain ⟨_, _, _, _, _, scalar, _⟩ := contentTrap
  obtain ⟨_, _, _, _, line, _⟩ := degreeTrap
  obtain ⟨_, _, _, _, _, _, integer⟩ := firstCheck
  exact ⟨a.trans b.symm, b.trans c.symm, common, integer, scalar, line⟩

/- Design one polynomial for three different experiments. -/
def repair : ℤ[X] := C 3 * X^2 + X + 1

theorem design : repair.IsPrimitive ∧ repair.degree = 2 ∧ repair.leadingCoeff = 3 := by
  refine ⟨primitiveAtOne repair (by simp [repair]), ?_, ?_⟩
  · simpa [repair] using (degree_quadratic (a := (3:ℤ)) (b:=1) (c:=1) (by decide))
  · simpa [repair] using (leadingCoeff_quadratic (a := (3:ℤ)) (b:=1) (c:=1) (by decide))

theorem loseAtThree : res 3 repair = X + 1 ∧ (res 3 repair).degree = 1 := by
  have image : res 3 repair = X + 1 := by
    simp only [repair, res, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
      map_C, map_X, Int.coe_castRingHom, Int.cast_ofNat, show (3:ZMod 3) = 0 by decide,
      C_0, zero_mul, zero_add]
  refine ⟨image, ?_⟩
  rw [image]
  simpa using (degree_linear (a := (1:ZMod 3)) (b:=1) one_ne_zero)

theorem proveAtTwo : res 2 repair = binary ∧ (res 2 repair).degree = repair.degree ∧
    Irreducible (res 2 repair) ∧ Irreducible repair := by
  have image : res 2 repair = binary := by
    simp only [repair, res, binary, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
      Polynomial.map_pow, map_C, map_X, Int.coe_castRingHom, Int.cast_ofNat,
      show (3:ZMod 2) = 1 by decide, C_1, one_mul]
  have keep : (res 2 repair).degree = repair.degree := by
    rw [topTerm 2 repair design.1.ne_zero, design.2.2]
    decide
  have irr : Irreducible (res 2 repair) := image.symm ▸ binaryCheck.2.2.2.2
  exact ⟨image, keep, irr, testPrime 2 repair design.1 keep irr⟩

theorem splitAtFive : (res 5 repair).degree = repair.degree ∧ (res 5 repair).eval 1 = 0 ∧
    res 5 repair = (X - 1) * (C 3 * X - 1) ∧
    ¬ IsUnit (X - 1 : (ZMod 5)[X]) ∧ ¬ IsUnit (C (3:ZMod 5)*X - 1) ∧
    ¬ Irreducible (res 5 repair) := by
  have keep : (res 5 repair).degree = repair.degree := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    rw [topTerm 5 repair design.1.ne_zero, design.2.2]
    decide
  have image : res 5 repair = C 3 * X^2 + X + 1 := by
    simp only [res, repair, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul,
      Polynomial.map_pow, map_X, map_C, Int.coe_castRingHom, Int.cast_ofNat]
  have root : (res 5 repair).eval 1 = 0 := by rw [image]; simp; decide
  have product : res 5 repair = (X - 1) * (C 3 * X - 1) := by
    calc
      res 5 repair = C 3 * X^2 + C (-4) * X + 1 := by
        rw [image, show (-4:ZMod 5) = 1 by decide, C_1, one_mul]
      _ = (X - 1) * (C 3 * X - 1) := by
        rw [show (-4:ZMod 5) = -(3 + 1) by decide, map_neg, map_add, C_1]
        ring
  have line (a : ZMod 5) (ha : a ≠ 0) : ¬ IsUnit (C a * X - 1) := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    apply not_isUnit_of_natDegree_pos
    rw [sub_eq_add_neg, ← C_1, ← map_neg, natDegree_linear ha]
    decide
  have left : ¬ IsUnit (X - 1 : (ZMod 5)[X]) := by simpa using line 1 (by decide)
  have right := line 3 (by decide)
  exact ⟨keep, root, product, left, right, fun i => (i.isUnit_or_isUnit product).elim left right⟩

theorem converseTrap : repair.IsPrimitive ∧ Irreducible repair ∧
    (res 5 repair).degree = repair.degree ∧ ¬ Irreducible (res 5 repair) :=
  ⟨design.1, proveAtTwo.2.2.2, splitAtFive.1, splitAtFive.2.2.2.2.2⟩

theorem repairCheck : repair = C 3 * X^2 + X + 1 ∧ repair.IsPrimitive ∧ repair.degree = 2 ∧
    res 3 repair = X + 1 ∧ (res 3 repair).degree = 1 ∧
    res 2 repair = binary ∧ (res 2 repair).degree = repair.degree ∧
    Irreducible (res 2 repair) ∧ Irreducible repair ∧
    (res 5 repair).degree = repair.degree ∧ (res 5 repair).eval 1 = 0 ∧
    res 5 repair = (X - 1) * (C 3 * X - 1) ∧
    ¬ IsUnit (X - 1 : (ZMod 5)[X]) ∧ ¬ IsUnit (C (3:ZMod 5)*X - 1) ∧
    ¬ Irreducible (res 5 repair) := by
  obtain ⟨prim, deg, _⟩ := design
  obtain ⟨drop, one⟩ := loseAtThree
  obtain ⟨image, keep, irr, _⟩ := proveAtTwo
  obtain ⟨_, root, split, left, right, _⟩ := splitAtFive
  obtain ⟨_, verdict, full, failure⟩ := converseTrap
  exact ⟨rfl, prim, deg, drop, one, image, keep, irr, verdict, full, root, split, left, right, failure⟩

end
end Arche.Reduction
