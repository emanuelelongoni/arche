import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModScalarsRulesEndlessFactorials1.OddPart
noncomputable section
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def Split (a b c : A) := a = b+c ∧ (∃ k : ℕ, addOrderOf b = 2^k) ∧ Odd (addOrderOf c)

lemma ofKills {a b c : A} {k m : ℕ} (h : a = b+c) (hm : Odd m)
    (hb : (2^k : ℕ) • b = 0) (hc : m • c = 0) : Split a b c := by
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hb)
  exact ⟨h, ⟨i,hi⟩, hm.of_dvd_nat (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hc)⟩

lemma both {x : A} {k m : ℕ} (hm : Odd m)
    (h : (2^k : ℕ) • x = 0) (h' : m • x = 0) : x = 0 := by
  have he := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h')
  rw [(hm.coprime_two_left.pow_left k).gcd_eq_one, Nat.dvd_one] at he
  exact addOrderOf_eq_one_iff.mp he

lemma killSub {x y : A} {n m : ℕ} (hx : n • x = 0) (hy : m • y = 0) :
    (n*m) • (x-y) = 0 := by
  rw [smul_sub, mul_comm, mul_smul, hx, smul_zero, mul_comm, mul_smul, hy, smul_zero, sub_zero]

lemma unique {a b c d e : A} (h : Split a b c) (h' : Split a d e) : b = d ∧ c = e := by
  obtain ⟨hab,⟨i,hi⟩,hc⟩ := h
  obtain ⟨hde,⟨j,hj⟩,he⟩ := h'
  have heq : b-d = e-c := by rw [sub_eq_sub_iff_add_eq_add]; grind [add_comm]
  have hd : b-d = 0 := by
    apply both (k := i+j) (he.mul hc)
    · rw [pow_add, ← hi, ← hj]
      exact killSub (addOrderOf_nsmul_eq_zero b) (addOrderOf_nsmul_eq_zero d)
    · rw [heq]
      exact killSub (addOrderOf_nsmul_eq_zero e) (addOrderOf_nsmul_eq_zero c)
  exact ⟨sub_eq_zero.mp hd, (sub_eq_zero.mp (heq.symm.trans hd)).symm⟩

lemma existsSplit [Finite A] (a : A) : ∃ p : A × A, Split a p.1 p.2 := by
  obtain ⟨k,m,hm,h⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.card_pos (α := A)).ne'
  have e : ((2^k : ℕ)*m) • a = 0 := by rw [← h]; exact card_nsmul_eq_zero'
  obtain ⟨r,s,hrs⟩ := Nat.isCoprime_iff_coprime.mpr (hm.coprime_two_left.pow_left k)
  refine ⟨(s • (m • a),r • ((2^k : ℕ) • a)), ofKills (k := k) ?_ hm ?_ ?_⟩
  · dsimp
    have he := congrArg (fun z : ℤ => z • a) hrs
    simp only [add_smul, mul_smul, natCast_zsmul, one_smul] at he
    exact he.symm.trans (add_comm _ _)
  · dsimp
    rw [smul_comm, ← mul_smul, e, smul_zero]
  · dsimp
    rw [smul_comm, ← mul_smul, mul_comm, e, smul_zero]

def proj [Finite A] (a : A) := (existsSplit a).choose.2

lemma spec [Finite A] {a b c : A} (h : Split a b c) : proj a = c :=
  (unique (existsSplit a).choose_spec h).2

lemma natural [Finite A] [Finite B] (f : A →+ B) (a : A) : f (proj a) = proj (f a) := by
  let b := (existsSplit a).choose.1
  obtain ⟨ha,⟨i,hi⟩,hc⟩ : Split a b (proj a) := (existsSplit a).choose_spec
  symm
  apply spec (b := f b)
  apply ofKills (k := i) ((congrArg f ha).trans (map_add f b (proj a))) hc
  · rw [← hi, ← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
  · rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]

lemma clock (x : ZMod 12) : proj x = 4*x := by
  apply spec (b := 9*x)
  apply ofKills (k := 2) (m := 3) _ (by decide)
  all_goals revert x; decide

def naive (x : A) := if Odd (addOrderOf x) then x else 0

#check Nat.isCoprime_iff_coprime
#check Int.natAbs_dvd_natAbs
