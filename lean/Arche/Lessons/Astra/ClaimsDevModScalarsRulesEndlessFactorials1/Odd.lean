import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModScalarsRulesEndlessFactorials1.Odd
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
  simpa only [he, one_smul] using addOrderOf_nsmul_eq_zero x

lemma killSub {x y : A} {n m : ℕ} (hx : n • x = 0) (hy : m • y = 0) :
    (n*m) • (x-y) = 0 := by
  rw [smul_sub, mul_comm, mul_smul, hx, smul_zero, mul_comm, mul_smul, hy, smul_zero, sub_zero]

lemma unique {a b c d e : A} (h : Split a b c) (h' : Split a d e) : b = d ∧ c = e := by
  obtain ⟨hab,⟨i,hi⟩,hc⟩ := h
  obtain ⟨hde,⟨j,hj⟩,he⟩ := h'
  have heq : b-d = e-c := by rw [sub_eq_sub_iff_add_eq_add]; exact hab.symm.trans (hde.trans (add_comm _ _))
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

lemma noInteger : ¬ ∃ N : ℤ, ∀ (G : Type) [AddCommGroup G] [Finite G] (a : G), proj a = N • a := by
  rintro ⟨N,h⟩
  have hN : N = 0 := by
    by_contra hn
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt N.natAbs (by decide : 1 < (2:ℕ))
    have hz : proj (1 : ZMod (2^k)) = 0 := by
      apply spec (b := 1)
      refine ⟨(add_zero _).symm, ⟨k, ZMod.addOrderOf_one _⟩, ?_⟩
      simp
    rw [h, zsmul_eq_mul, mul_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    have hd : 2^k ∣ N.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hz
    exact (not_le_of_gt hk) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd)
  have ho : proj (1 : ZMod 3) = 1 := by
    apply spec (b := 0)
    refine ⟨(zero_add _).symm, ⟨0, by simp⟩, ?_⟩
    rw [ZMod.addOrderOf_one]
    decide
  rw [h, hN, zero_smul] at ho
  exact zero_ne_one ho

theorem certificate :
    (∀ (A : Type*) [AddCommGroup A] [Finite A] (a : A), ∃! p : A × A, Split a p.1 p.2) ∧
    (∀ (A B : Type*) [AddCommGroup A] [AddCommGroup B] [Finite A] [Finite B]
      (f : A →+ B) (a : A), f (proj a) = proj (f a)) ∧
    (∀ x : ZMod 12, proj x = 4*x) ∧
    (¬ ∃ N : ℤ, ∀ (G : Type) [AddCommGroup G] [Finite G] (a : G), proj a = N • a) ∧
    (∃ f : ZMod 6 →+ ZMod 3, f (naive 1) ≠ naive (f 1)) := by
  refine ⟨?_, fun _ _ _ _ _ _ => natural, clock, noInteger, ?_⟩
  · intro A _ _ a
    obtain ⟨p,hp⟩ := existsSplit a
    exact ⟨p,hp,fun q hq => Prod.ext (unique hq hp).1 (unique hq hp).2⟩
  · let f := ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)
    refine ⟨f.toAddMonoidHom, ?_⟩
    change f (naive 1) ≠ naive (f 1)
    rw [map_one]
    simp [naive, ZMod.addOrderOf_one, show ¬ Odd 6 by decide, show Odd 3 by decide]

end
end Arche.Lessons.Astra.ClaimsDevModScalarsRulesEndlessFactorials1.Odd
