import Mathlib

namespace Arche.Lessons.Astra.AbelianDivisible1.Prufer

open AddSubgroup

noncomputable section

abbrev Q := AddCircle (1 : ℚ)

variable (p : ℕ) (hp : p.Prime)

def P : AddSubgroup Q where
  carrier := {x | ∃ k : ℕ, p^k • x = 0}
  zero_mem' := ⟨0,by simp⟩
  neg_mem' := by rintro x ⟨k,hk⟩; exact ⟨k,by rw [smul_neg,hk,neg_zero]⟩
  add_mem' := by
    rintro x y ⟨k,hk⟩ ⟨l,hl⟩
    exact ⟨k+l,by rw [smul_add,pow_add,mul_smul _ _ y,hl,smul_zero,add_zero,
      mul_comm,mul_smul,hk,smul_zero]⟩

theorem denominator (x : ℚ) : addOrderOf (x : Q) = x.den := by
  simpa using AddCircle.addOrderOf_coe_rat (p := (1 : ℚ)) (q := x)

include hp in
lemma killed (x : Q) (k : ℕ) :
    p^k • x = 0 ↔ ∃ a : ℤ, x = (((a : ℚ) / p^k : ℚ) : Q) := by
  constructor
  · intro h
    obtain ⟨m,_,e⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1 : ℚ)) (pow_pos hp.pos k)).mp h
    exact ⟨m,by simpa using e.symm⟩
  · rintro ⟨a,rfl⟩
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul]
    have h : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [Nat.cast_pow,mul_div_cancel₀ _ (pow_ne_zero _ h)]
    exact AddCircle.coe_eq_zero_iff.mpr ⟨a,by simp⟩

include hp in
lemma member (x : Q) : x ∈ P p ↔ ∃ k : ℕ, addOrderOf x = p^k := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨m,_,e⟩ := (Nat.dvd_prime_pow hp).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h)
    exact ⟨m,e⟩
  · rintro ⟨k,h⟩
    exact ⟨k,addOrderOf_dvd_iff_nsmul_eq_zero.mp h.dvd⟩

def gen (hp : p.Prime) (k : ℕ) : P p :=
  ⟨((1 / (p : ℚ)^k : ℚ) : Q),k,(killed p hp _ _).mpr ⟨1,by simp⟩⟩

def L (hp : p.Prime) (k : ℕ) := zmultiples (gen p hp k)

lemma layer (k : ℕ) (x : P p) : x ∈ L p hp k ↔ p^k • x = 0 := by
  rw [← Subtype.ext_iff]
  change _ ↔ p^k • x.val = 0
  rw [killed p hp, L,mem_zmultiples_iff]
  apply exists_congr
  intro a
  rw [Subtype.ext_iff]
  change a • (((1 : ℚ) / p^k : ℚ) : Q) = x.val ↔ _
  rw [← AddCircle.coe_zsmul,zsmul_eq_mul,mul_one_div,eq_comm]

lemma order (k : ℕ) : addOrderOf (gen p hp k) = p^k := by
  rw [← addOrderOf_injective (P p).subtype Subtype.val_injective]
  change addOrderOf (((1 : ℚ) / p^k : ℚ) : Q) = _
  simpa using AddCircle.addOrderOf_period_div (p := (1 : ℚ)) (pow_pos hp.pos k)

lemma card (k : ℕ) : Nat.card (L p hp k) = p^k := by rw [L,Nat.card_zmultiples,order]

#check AddCircle.coe_eq_zero_iff
#check Complex.exp_nat_mul
#check QuotientAddGroup.lift
#check QuotientAddGroup.quotientKerEquivOfSurjective
#check AddEquiv.ofBijective
#check AddSubgroup.isAddCyclic_zmultiples
