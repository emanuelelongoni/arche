import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Roman III §§5–6. Keep the constant factor visible across the change of rings. -/
namespace Arche.RingContent
open Polynomial

noncomputable def f : ℤ[X] := C 6 * X + C 9
noncomputable def g : ℤ[X] := C 2 * X + C 3

theorem primitivePart : g.IsPrimitive := by
  intro d hd
  have divides := (C_dvd_iff_dvd_coeff d g).mp hd
  have two : d ∣ 2 := by simpa [g, coeff_C_mul_X] using divides 1
  have three : d ∣ 3 := by simpa [g, coeff_C_mul_X] using divides 0
  exact isUnit_of_dvd_one (by simpa using dvd_sub three two)

theorem extractThree : f = C 3 * g ∧ g.IsPrimitive ∧ f.content = 3 ∧ ¬ f.IsPrimitive := by
  have split : f = C 3 * g := by unfold f g; norm_num; ring
  have content : f.content = 3 := by
    rw [split, content_C_mul, primitivePart.content_eq_one, mul_one]
    rfl
  exact ⟨split, primitivePart, content, fun h => by
    have := h.content_eq_one
    rw [content] at this
    contradiction⟩

theorem overIntegers : f.natDegree = 1 ∧ ¬ IsUnit f ∧ ¬ IsUnit (C (3:ℤ)) ∧ ¬ IsUnit g ∧
    ¬ Irreducible f ∧ ¬ Prime f := by
  have df : f.natDegree = 1 := natDegree_eq_one.mpr ⟨6, by decide, 9, rfl⟩
  have dg : g.natDegree = 1 := natDegree_eq_one.mpr ⟨2, by decide, 3, rfl⟩
  have three : ¬ IsUnit (C (3:ℤ)) := by rw [isUnit_C, Int.isUnit_iff]; decide
  have ng := not_isUnit_of_natDegree_pos g (by omega)
  have split : ¬ Irreducible f := fun irr =>
    (irr.isUnit_or_isUnit extractThree.1).elim three ng
  exact ⟨df, not_isUnit_of_natDegree_pos f (by omega), three, ng, split,
    fun hp => split hp.irreducible⟩

theorem constantUnit (a : ℚ[X]) (ha : a ≠ 0) (hd : a.natDegree = 0) : IsUnit a := by
  rw [eq_C_of_natDegree_eq_zero hd] at ha ⊢
  rw [isUnit_C, isUnit_iff_ne_zero]
  exact fun h => ha (by rw [h, C_0])

theorem linear (p : ℚ[X]) (hd : p.natDegree = 1) : Irreducible p := by
  have hn : p ≠ 0 := by intro h; simp [h] at hd
  refine ⟨not_isUnit_of_natDegree_pos p (by omega), ?_⟩
  intro a b hab
  rw [hab] at hn hd
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
  rw [natDegree_mul ha hb] at hd
  exact (show a.natDegree = 0 ∨ b.natDegree = 0 by omega).imp
    (constantUnit a ha) (constantUnit b hb)

noncomputable def liftQ (p : ℤ[X]) := p.map (Int.castRingHom ℚ)

theorem overRationals : liftQ f = C 6 * X + C 9 ∧ liftQ f = C 3 * liftQ g ∧
    C (3:ℚ) * C (1/3) = 1 ∧ IsUnit (C (3:ℚ)) ∧
    ¬ IsUnit (liftQ f) ∧ Irreducible (liftQ f) ∧ Prime (liftQ f) := by
  have image : liftQ f = C 6 * X + C 9 := by
    simp only [liftQ, f, Polynomial.map_add, Polynomial.map_mul, map_C, map_X,
      Int.coe_castRingHom, Int.cast_ofNat]
  have split : liftQ f = C 3 * liftQ g := by
    rw [extractThree.1]
    simp only [liftQ, Polynomial.map_mul, map_C, Int.coe_castRingHom, Int.cast_ofNat]
  have inv : C (3:ℚ) * C (1/3) = 1 := by rw [← map_mul]; norm_num
  have irr := linear (liftQ f) (natDegree_eq_one.mpr ⟨6, by decide, 9, image.symm⟩)
  exact ⟨image, split, inv, IsUnit.of_mul_eq_one _ inv, irr.not_isUnit, irr, irr.prime⟩

theorem failedTransfer : 0 < f.natDegree ∧ Irreducible (liftQ f) ∧ ¬ Irreducible f :=
  ⟨by rw [overIntegers.1]; decide, overRationals.2.2.2.2.2.1, overIntegers.2.2.2.2.1⟩

theorem companion : liftQ g = C 2 * X + C 3 ∧ ¬ IsUnit (liftQ g) ∧
    Irreducible (liftQ g) ∧ Prime (liftQ g) ∧ Irreducible g ∧ Prime g := by
  have image : liftQ g = C 2 * X + C 3 := by
    simp only [liftQ, g, Polynomial.map_add, Polynomial.map_mul, map_C, map_X,
      Int.coe_castRingHom, Int.cast_ofNat]
  have iq := linear (liftQ g) (natDegree_eq_one.mpr ⟨2, by decide, 3, image.symm⟩)
  have iz := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast primitivePart).mpr iq
  exact ⟨image, iq.not_isUnit, iq, iq.prime, iz, iz.prime⟩

theorem vanishes (p : ℕ) (a : ℤ[X]) :
    a.map (Int.castRingHom (ZMod p)) = 0 ↔ C (p:ℤ) ∣ a := by
  rw [C_dvd_iff_dvd_coeff]
  constructor
  · intro eq i
    have hi := congrArg (fun q : (ZMod p)[X] => q.coeff i) eq
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simpa only [coeff_map, coeff_zero, Int.coe_castRingHom] using hi
  · intro hd
    ext i
    simpa only [coeff_map, coeff_zero, Int.coe_castRingHom] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hd i)

theorem gauss (a b : ℤ[X]) (ha : a.IsPrimitive) (hb : b.IsPrimitive) :
    (a*b).IsPrimitive := by
  intro d hd
  by_contra nu
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (mt Int.isUnit_iff_natAbs_eq.mpr nu)
  have : Fact p.Prime := ⟨hp⟩
  have pn : ¬ IsUnit (p:ℤ) := by simpa [Int.isUnit_iff_natAbs_eq] using hp.ne_one
  have common : C (p:ℤ) ∣ a*b := (map_dvd C (Int.natCast_dvd.mpr pd)).trans hd
  have zero := (vanishes p (a*b)).mpr common
  rw [Polynomial.map_mul] at zero
  rcases mul_eq_zero.mp zero with h | h
  · exact pn (ha _ ((vanishes p a).mp h))
  · exact pn (hb _ ((vanishes p b).mp h))

noncomputable def h : ℤ[X] := C 3 * X + C 2
noncomputable def k : ℤ[X] := C 6 * X + C 4

theorem otherPart : k = C 2 * h ∧ h.IsPrimitive ∧ k.content = 2 := by
  have split : k = C 2 * h := by unfold k h; norm_num; ring
  have prim : h.IsPrimitive := by
    intro d hd
    have divides := (C_dvd_iff_dvd_coeff d h).mp hd
    have two : d ∣ 2 := by simpa [h, coeff_C_mul_X] using divides 0
    have three : d ∣ 3 := by simpa [h, coeff_C_mul_X] using divides 1
    exact isUnit_of_dvd_one (by simpa using dvd_sub three two)
  refine ⟨split, prim, ?_⟩
  rw [split, content_C_mul, prim.content_eq_one, mul_one]
  rfl

theorem shortcut : f * k = C 6 * (g * h) ∧ (g*h).IsPrimitive ∧ (f*k).content = 6 := by
  have group : f * k = C 6 * (g*h) := by
    rw [extractThree.1, otherPart.1, mul_mul_mul_comm, ← map_mul]
    rfl
  have core := gauss g h primitivePart otherPart.2.1
  refine ⟨group, core, ?_⟩
  rw [group, content_C_mul, core.content_eq_one, mul_one]
  rfl

theorem expand : C (6:ℤ) * X * C 4 = C 24 * X ∧ C (9:ℤ) * (C 6 * X) = C 54 * X ∧
    f*k = C 36 * X^2 + C 78 * X + C 36 := by
  unfold f k
  norm_num
  constructor
  · ring
  constructor <;> ring

theorem checkGcd : 78 = 2 * 36 + 6 ∧ 36 = 6 * 6 ∧ Nat.gcd 36 78 = 6 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [Nat.gcd_rec, show 78 % 36 = 6 by decide, Nat.gcd_rec, show 36 % 6 = 0 by decide,
    Nat.gcd_zero_left]

theorem productCheck : k.content = 2 ∧ (f*k).content = 6 ∧
    f*k = C 36 * X^2 + C 78 * X + C 36 ∧ Nat.gcd 36 78 = 6 :=
  ⟨otherPart.2.2, shortcut.2.2, expand.2.2, checkGcd.2.2⟩

/-- Read both verdicts across the inclusion, retaining the actual inverse. -/
theorem lineCheck : f.content = 3 ∧ ¬ f.IsPrimitive ∧ g.IsPrimitive ∧
    ¬ IsUnit f ∧ ¬ Irreducible f ∧ ¬ Prime f ∧
    ¬ IsUnit (liftQ f) ∧ Irreducible (liftQ f) ∧ Prime (liftQ f) ∧
    ¬ IsUnit g ∧ Irreducible g ∧ Prime g ∧
    ¬ IsUnit (liftQ g) ∧ Irreducible (liftQ g) ∧ Prime (liftQ g) ∧
    ¬ IsUnit (C (3:ℤ)) ∧ C (3:ℚ) * C (1/3) = 1 ∧ IsUnit (C (3:ℚ)) := by
  obtain ⟨_, pg, value, nf⟩ := extractThree
  obtain ⟨_, nz, three, ng, _, np⟩ := overIntegers
  obtain ⟨_, _, inv, u, nq, _, pq⟩ := overRationals
  obtain ⟨_, ngq, gf, qg, ig, p⟩ := companion
  obtain ⟨_, iq, ni⟩ := failedTransfer
  exact ⟨value, nf, pg, nz, ni, np, nq, iq, pq, ng, ig, p, ngq, gf, qg, three, inv, u⟩

/-- Two source checks only. The full exercises belong to the subsequent survey. -/
theorem quadraticSlip : ¬ IsUnit (6:ZMod 15) ∧ (2:ZMod 15)^2 = 4 ∧
    3 * (2:ZMod 15)^2 + 2 + 1 = 0 := by
  refine ⟨?_, by decide, by decide⟩
  intro u
  exact (by decide : (5:ZMod 15) ≠ 0) (u.mul_left_cancel (by decide))

theorem quarticSlip {K : Type*} [Field K] [CharZero K] (a : K) (ha : a^4 = 2) :
    a^4 + 2 ≠ 0 := by
  rw [ha]
  norm_num

end Arche.RingContent
