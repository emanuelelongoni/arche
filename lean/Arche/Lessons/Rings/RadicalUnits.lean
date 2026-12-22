import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Arche.RadicalUnits

variable {R : Type*} [CommRing R]

def radical (R : Type*) [CommRing R] : Ideal R := sInf {M : Ideal R | M.IsMaximal}

theorem mem_radical {x : R} : x ∈ radical R ↔ ∀ M : Ideal R, M.IsMaximal → x ∈ M :=
  Ideal.mem_sInf

theorem unitTest (a : R) : a ∈ radical R ↔ ∀ r : R, IsUnit (1 - r * a) := by
  constructor
  · intro ha r
    by_contra hn
    obtain ⟨M, hm, hx⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr hn)
    have h := M.add_mem hx (M.mul_mem_left r (mem_radical.mp ha M hm))
    rw [sub_add_cancel] at h
    exact (Ideal.isMaximal_iff.mp hm).1 h
  · intro h
    apply mem_radical.mpr
    intro M hm
    by_contra hn
    obtain ⟨r,m,hm',he⟩ := hm.exists_inv hn
    have e : 1 - r*a = m := by rw [← he, add_sub_cancel_left]
    exact hm.ne_top (M.eq_top_of_isUnit_mem (e.symm ▸ hm' : 1 - r*a ∈ M) (h r))

theorem nilUnits {a : R} (ha : IsNilpotent a) :
    ∀ r : R, IsUnit (1 - r*a) := by
  have H : a ∈ radical R := by
    apply mem_radical.mpr
    intro M hm
    obtain ⟨n,hn⟩ := ha
    exact hm.isPrime.mem_of_pow_mem n (hn.symm ▸ M.zero_mem)
  exact (unitTest a).mp H

theorem strictExample :
    PowerSeries.X ∈ radical (PowerSeries ℚ) ∧ ¬ IsNilpotent (PowerSeries.X : PowerSeries ℚ) := by
  constructor
  · apply (unitTest _).mpr
    intro r
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  · rintro ⟨n,hn⟩
    have h := congrArg (PowerSeries.coeff (R := ℚ) n) hn
    rw [PowerSeries.coeff_X_pow_self, map_zero] at h
    exact one_ne_zero h

theorem liftUnit (x : R) (h : IsUnit (Ideal.Quotient.mk (radical R) x)) : IsUnit x := by
  obtain ⟨w, hw⟩ := h.exists_left_inv
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
  have hz : y*x-1 ∈ radical R := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,map_mul,map_one,hw,sub_self]
  have hu := (unitTest _).mp hz (-1)
  have he : 1 - -1 * (y*x-1) = y*x := by ring
  rw [he] at hu
  exact isUnit_of_mul_isUnit_right hu

theorem liftProof (R : Type*) [CommRing R] : radical (R ⧸ radical R) = ⊥ := by
  apply eq_bot_iff.mpr
  intro b hb
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply (unitTest _).mpr
  intro r
  apply liftUnit
  rw [map_sub,map_one,map_mul]
  exact (unitTest _).mp hb _

theorem corresponding (R : Type*) [CommRing R] : radical (R ⧸ radical R) = ⊥ := by
  let q := Ideal.Quotient.mk (radical R)
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  apply eq_bot_iff.mpr
  intro b hb
  obtain ⟨x, rfl⟩ := hq b
  change Ideal.Quotient.mk (radical R) x = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply mem_radical.mpr
  intro M hm
  have H : RingHom.ker q ≤ M := by
    rw [show RingHom.ker q = radical R from Ideal.mk_ker]
    exact fun _ ha => mem_radical.mp ha M hm
  have hM : (M.map q).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le hq H
  have hx : x ∈ (M.map q).comap q := mem_radical.mp hb _ hM
  rwa [Ideal.comap_map_of_surjective q hq, ← RingHom.ker_eq_comap_bot, sup_of_le_left H] at hx

def related (a b : R) := ∃ u : R, IsUnit u ∧ b = u*a
def strong (R : Type*) [CommRing R] := ∀ a b : R, a ∣ b → b ∣ a → related a b

theorem mutualDivisors {a b : R} (h : related a b) : a ∣ b ∧ b ∣ a := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  exact ⟨⟨u,mul_comm _ _⟩,⟨v,by rw [mul_comm u, mul_assoc,hv,mul_one]⟩⟩

theorem domainStrong (R : Type*) [CommRing R] [IsDomain R] : strong R := by
  rintro a b ⟨s,hs⟩ ⟨t,ht⟩
  by_cases hb : b = 0
  · exact ⟨1,isUnit_one,by rw [ht,hb,zero_mul,one_mul]⟩
  have H : b * (1-s*t) = 0 := by
    rw [mul_sub,mul_one,mul_comm s,← mul_assoc,← ht,← hs,sub_self]
  have hst := sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hb)
  exact ⟨s,IsUnit.of_mul_eq_one _ hst.symm,hs.trans (mul_comm _ _)⟩

theorem factorUnit {s t : R} (h : 1-s*t ∈ radical R) : IsUnit s := by
  have hu := (unitTest _).mp h 1
  rw [one_mul,sub_sub_cancel] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem multiplier {a b s t : R} (hs : b = s*a) (h : 1-s*t ∈ radical R) :
    IsUnit s ∧ related a b :=
  ⟨factorUnit h, s, factorUnit h, hs⟩

theorem strongOfDivisors (h : ∀ z : R, z ≠ 0 → (∃ b : R, b ≠ 0 ∧ b*z=0) → z ∈ radical R) :
    strong R := by
  rintro a b ⟨s,hs⟩ ⟨t,ht⟩
  by_cases hb : b = 0
  · exact ⟨1,isUnit_one,by rw [ht,hb,zero_mul,one_mul]⟩
  have H : b * (1-s*t) = 0 := by
    rw [mul_sub,mul_one,mul_comm s,← mul_assoc,← ht,← hs,sub_self]
  have hz : 1-s*t ∈ radical R := by
    by_cases hz : 1-s*t = 0
    · rw [hz]; exact Ideal.zero_mem _
    exact h _ hz ⟨b,hb,H⟩
  exact (multiplier (hs.trans (mul_comm _ _)) hz).2

private def unopZ : ℤᵐᵒᵖ →+* ℤ where
  toFun := MulOpposite.unop
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' x y := mul_comm y.unop x.unop

local instance : Module ℤᵐᵒᵖ (ZMod 5) := Module.compHom (ZMod 5) unopZ
local instance : IsCentralScalar ℤ (ZMod 5) := ⟨fun _ _ => rfl⟩

abbrev PairRing := TrivSqZeroExt ℤ (ZMod 5)

theorem failure :
    let a : PairRing := (0,1)
    let b : PairRing := (0,2)
    a ∣ b ∧ b ∣ a ∧ ¬ related a b ∧ ¬ strong PairRing := by
  let a : PairRing := (0,1)
  let b : PairRing := (0,2)
  have hab : a ∣ b :=
    ⟨(2,0), TrivSqZeroExt.ext (by rfl) (by
      change (2 : ZMod 5) = (0 : ℤ) • (0 : ZMod 5) + (2 : ℤ) • (1 : ZMod 5)
      decide)⟩
  have hba : b ∣ a :=
    ⟨(3,0), TrivSqZeroExt.ext (by rfl) (by
      change (1 : ZMod 5) = (0 : ℤ) • (0 : ZMod 5) + (3 : ℤ) • (2 : ZMod 5)
      decide)⟩
  have hn : ¬ related a b := by
    rintro ⟨u,hu,he⟩
    have H : IsUnit u.fst := hu.map (TrivSqZeroExt.fstHom ℤ ℤ (ZMod 5))
    have h : (2 : ZMod 5) = u.fst • (1 : ZMod 5) := by
      have hh := congrArg TrivSqZeroExt.snd he
      change (2 : ZMod 5) = u.fst • (1 : ZMod 5) + (0 : ℤ) • u.snd at hh
      rwa [zero_smul,add_zero] at hh
    rcases Int.isUnit_iff.mp H with h1 | h1
    · rw [h1] at h
      exact (by decide : (2 : ZMod 5) ≠ (1 : ℤ) • (1 : ZMod 5)) h
    · rw [h1] at h
      exact (by decide : (2 : ZMod 5) ≠ (-1 : ℤ) • (1 : ZMod 5)) h
  exact ⟨hab,hba,hn,fun h => hn (h _ _ hab hba)⟩

end Arche.RadicalUnits
