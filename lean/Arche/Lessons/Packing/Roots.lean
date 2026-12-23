import Mathlib
namespace Arche.Lessons.Packing.Roots
open Finset
set_option maxHeartbeats 800000
abbrev I := Fin 8
abbrev V := I → ℤ
def D (x : V) := (∑ i, x i)%2 = 0
def Q (x : V) := ∑ i, x i ^ 2
def support (x : V) := univ.filter fun i => x i ≠ 0
def minus (x : V) := univ.filter fun i => x i = -1

lemma parity (x : V) : (Q x - ∑ i, x i)%2 = 0 := by
  apply Int.emod_eq_zero_of_dvd
  rw [Q,← sum_sub_distrib]
  apply dvd_sum
  intro i _
  rw [sq,← mul_sub_one]
  rcases Int.even_or_odd (x i) with ⟨t,ht⟩|⟨t,ht⟩
  · exact dvd_mul_of_dvd_left (by omega) _
  · exact dvd_mul_of_dvd_right (by omega) _

/-- x.geo.packing.roots.solution, integer minimum and equality cases. -/
theorem integral (x : V) :
    (D x → x ≠ 0 → 2 ≤ Q x) ∧
    (D x ∧ Q x = 2 ↔ (support x).card = 2 ∧ ∀ i, x i = 0 ∨ x i = 1 ∨ x i = -1) := by
  have p := parity x
  unfold D
  constructor
  · intro h n
    obtain ⟨i,hi⟩ := Function.ne_iff.mp n
    have pos : 0 < Q x := lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i))
    omega
  have count (h : ∀ i, x i = 0 ∨ x i = 1 ∨ x i = -1) :
      Q x = (support x).card := by
    rw [Q,support,← sum_boole]
    apply sum_congr rfl
    intro i _
    rcases h i with a|a|a <;> norm_num [a]
  constructor
  · rintro ⟨_,q⟩
    have h (i) : x i = 0 ∨ x i = 1 ∨ x i = -1 := by
      have l : x i ^ 2 ≤ Q x := single_le_sum (f := fun j => x j ^ 2)
        (fun j _ => sq_nonneg _) (mem_univ i)
      by_contra! n
      rcases (show x i ≤ -2 ∨ 2 ≤ x i by omega) with a|a <;> nlinarith
    exact ⟨by have := count h; omega,h⟩
  · rintro ⟨c,h⟩
    have := count h
    omega

-- Four times the squared length of x + (1/2,...,1/2).
def H (x : V) := ∑ i, (2*x i + 1)^2

/-- x.geo.packing.roots.solution, half-integer minimum and sign condition. -/
theorem half (x : V) : 8 ≤ H x ∧
    (D x ∧ H x = 8 ↔ (minus x).card % 2 = 0 ∧ ∀ i, x i = 0 ∨ x i = -1) := by
  have l (i : I) (_ : i ∈ (univ : Finset I)) : (1 : ℤ) ≤ (2*x i + 1)^2 := by
    have : 0 < (2*x i + 1)^2 := sq_pos_of_ne_zero (by omega)
    omega
  have t : ∑ _i : I, (1 : ℤ) = 8 := by simp [I]
  have count (h : ∀ i, x i = 0 ∨ x i = -1) : ∑ i, x i = -((minus x).card : ℤ) := by
    rw [minus,← sum_boole,← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rcases h i with a|a <;> norm_num [a]
  refine ⟨t ▸ sum_le_sum l,?_⟩
  unfold D H
  constructor
  · rintro ⟨p,q⟩
    have e := (sum_eq_sum_iff_of_le l).mp (t.trans q.symm)
    have h (i) : x i = 0 ∨ x i = -1 := by
      specialize e i (mem_univ i)
      by_contra! n
      rcases (show x i ≤ -2 ∨ 1 ≤ x i by omega) with a|a <;> nlinarith
    exact ⟨by have := count h; omega,h⟩
  · rintro ⟨p,h⟩
    refine ⟨by have := count h; omega,?_⟩
    rw [← t]
    apply sum_congr rfl
    intro i _
    rcases h i with a|a <;> norm_num [a]

abbrev Pair := ↥(powersetCard 2 (univ : Finset I))
abbrev Signed := Σ s : Pair, (↥s.val → Bool)
lemma integerCount : Fintype.card Signed = 112 := by
  rw [Fintype.card_sigma]
  have h (s : Pair) : Fintype.card (↥s.val → Bool) = 4 := by
    rw [Fintype.card_fun,Fintype.card_coe,(mem_powersetCard.mp s.property).2]
    decide
  simp only [h,sum_const,card_univ,nsmul_eq_mul,Pair,Fintype.card_coe,card_powersetCard]
  decide

lemma halfCount : ((powerset (univ : Finset I)).filter fun s => s.card % 2 = 0).card = 128 := by
  decide +kernel


def signed (p : Signed) : V := fun i =>
  if h : i ∈ p.1.val then if p.2 ⟨i,h⟩ then 1 else -1 else 0

lemma suppSigned (p : Signed) : support (signed p) = p.1.val := by
  ext i
  unfold support
  rw [mem_filter]
  simp only [mem_univ,true_and,signed]
  split_ifs <;> simp_all

lemma signedInj : Function.Injective signed := by
  rintro ⟨s,a⟩ ⟨t,b⟩ h
  have eq : s = t := Subtype.ext ((suppSigned ⟨s,a⟩).symm.trans
    ((congrArg support h).trans (suppSigned ⟨t,b⟩)))
  subst t
  have ab : a = b := by
    funext i
    have := congrFun h i.val
    simp only [signed,dite_eq_left i.property,Subtype.coe_eta] at this
    cases ha : a i <;> cases hb : b i <;> simp_all
  rw [ab]

lemma signedRange (x : V) : D x ∧ Q x = 2 ↔ ∃ p, signed p = x := by
  rw [(integral x).2]
  constructor
  · rintro ⟨c,h⟩
    let s : Pair := ⟨support x,mem_powersetCard.mpr ⟨subset_univ _,c⟩⟩
    refine ⟨⟨s,fun i => decide (x i.val = 1)⟩,?_⟩
    funext i
    rcases h i with a|a|a <;> norm_num [signed,s,support,a]
  · rintro ⟨p,rfl⟩
    refine ⟨by rw [suppSigned]; exact (mem_powersetCard.mp p.1.property).2,?_⟩
    intro i
    unfold signed
    split_ifs <;> simp

def signs (s : Finset I) : V := fun i => if i ∈ s then -1 else 0
lemma minusSigns (s : Finset I) : minus (signs s) = s := by
  ext i
  by_cases h : i ∈ s <;> simp [minus,signs,h]

lemma signsRange (x : V) : D x ∧ H x = 8 ↔ ∃ s : Finset I, s.card%2 = 0 ∧ signs s = x := by
  rw [(half x).2]
  constructor
  · rintro ⟨c,h⟩
    refine ⟨minus x,c,?_⟩
    funext i
    rcases h i with a|a <;> norm_num [signs,minus,a]
  · rintro ⟨s,c,rfl⟩
    refine ⟨by rw [minusSigns]; exact c,?_⟩
    intro i
    unfold signs
    split <;> simp

-- The two layers are written in doubled coordinates.
def layer (m : ℤ) (x : V) : V := fun i => 2*x i + m
lemma sumLayer (m : ℤ) (x : V) : (∑ i, layer m x i)%4 = 0 ↔ D x := by
  simp only [layer,sum_add_distrib,← mul_sum,sum_const,card_univ,I,Fintype.card_fin,nsmul_eq_mul,D]
  norm_num
  omega

lemma indexD (x : V) : D x ↔ ¬ D (x-Pi.single 0 1) := by
  simp only [D,Pi.sub_apply,sum_sub_distrib]
  simp [Pi.single_apply]
  omega

lemma disjoint (x y : V) : layer 0 x ≠ layer 1 y := by
  intro h
  have := congrFun h 0
  unfold layer at this
  omega

lemma twiceShift : D (fun _ => 1) := by norm_num [D,I]

/-- x.geo.packing.roots.solution, count via both parametrizations and density
using the two indices and the dimension-eight ball formula. -/
theorem roots :
    (∀ x, D x → x ≠ 0 → 2 ≤ Q x) ∧ (∀ x, 8 ≤ H x) ∧
    (∀ m x, (∑ i, layer m x i)%4 = 0 ↔ D x) ∧
    (∀ x, D x ↔ ¬ D (x-Pi.single 0 1)) ∧
    (∀ x y, layer 0 x ≠ layer 1 y) ∧ D (fun _ => 1) ∧
    Function.Injective signed ∧ Function.Injective signs ∧
    (∀ x, D x ∧ Q x = 2 ↔ ∃ p, signed p = x) ∧
    (∀ x, D x ∧ H x = 8 ↔ ∃ s : Finset I, s.card%2 = 0 ∧ signs s = x) ∧
    Fintype.card Signed + ((powerset (univ : Finset I)).filter fun s => s.card%2 = 0).card = 240 ∧
    (Real.pi^4 / 24) * (Real.sqrt 2 / 2)^8 / (2/2) = Real.pi^4 / 384 := by
  refine ⟨fun x => (integral x).1,fun x => (half x).1,sumLayer,indexD,disjoint,twiceShift,
    signedInj,Function.LeftInverse.injective (g := minus) minusSigns,
    signedRange,signsRange,by rw [integerCount,halfCount],?_⟩
  rw [div_pow,show 8 = 2*4 by decide,pow_mul (Real.sqrt 2),Real.sq_sqrt (by norm_num)]
  ring
end Arche.Lessons.Packing.Roots
