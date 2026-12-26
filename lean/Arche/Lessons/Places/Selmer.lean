import Mathlib
import Arche.Lessons.Places.Shared
import Arche.Lessons.QuadraticForms.Shared

/-! nt.places.selmer.proof: the equation `3x³ + 4y³ + 5z³ = 0` has a solution at every place. -/

namespace Arche.Lessons.Places.Selmer
open PadicInt Polynomial Places.Shared QuadraticForms.Shared Arche.Lessons.Padic

section Cubes
variable {p : ℕ} [hp : Fact p.Prime]

/-- Step 1, `p ≠ 3`: a unit is a cube exactly if its remainder is one. -/
theorem cube (h : p ≠ 3) {u : ℤ_[p]} (hu : IsUnit u) : (∃ b, b^3 = u) ↔ ∃ c : ZMod p, c^3 = toZMod u := by
  constructor
  · rintro ⟨b,rfl⟩; exact ⟨toZMod b,(map_pow _ _ _).symm⟩
  rintro ⟨c,hc⟩
  obtain ⟨x,rfl⟩ : ∃ x : ℤ_[p], toZMod x = c := ⟨c.val,by simp⟩
  have ne : toZMod x ≠ 0 := by
    intro z; rw [z] at hc
    exact (Squares.unitRed u).mp hu (by rw [← hc]; simp)
  have three : (3 : ZMod p) ≠ 0 := by
    have := natZero (p := p) (n := 3) fun q hq d => by
      rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp d]; exact h
    exact_mod_cast this
  obtain ⟨b,hb,-⟩ := liftRoot 3 1 u x (by simpa using hc) (by simp [three,ne])
  exact ⟨b,by simpa using hb⟩

/-- Step 1, `p ≡ 2` modulo `3`: cubing is injective on the nonzero remainders, so every one is a cube. -/
lemma allCubes (h : p % 3 = 2) {c : ZMod p} (hc : c ≠ 0) : ∃ d, d^3 = c := by
  have inj : Function.Injective fun x : (ZMod p)ˣ => x^3 := by
    intro x y e
    have one : (x/y)^3 = 1 := by rw [div_pow]; exact div_eq_one.mpr e
    have o3 := orderOf_dvd_of_pow_eq_one one
    have op := orderOf_dvd_of_pow_eq_one (ZMod.units_pow_card_sub_one_eq_one p (x/y))
    rcases (Nat.dvd_prime Nat.prime_three).mp o3 with o | o
    · exact div_eq_one.mp (orderOf_eq_one_iff.mp o)
    · rw [o] at op; have := hp.out.two_le; omega
  obtain ⟨d,hd⟩ := Finite.surjective_of_injective inj (Units.mk0 c hc)
  exact ⟨d,by simpa using congrArg Units.val hd⟩

theorem cubeTwo (h : p % 3 = 2) {u : ℤ_[p]} (hu : IsUnit u) : ∃ b, b^3 = u :=
  (cube (by rintro rfl; simp at h) hu).mpr (allCubes h ((Squares.unitRed u).mp hu))

/-- Step 1, `p = 3`: a unit that is `1` modulo `9` is a cube. One of `1`, `4`, `7` is an approximate root. -/
theorem cubeThree {u : ℤ_[3]} (h : (9 : ℤ_[3]) ∣ u-1) : ∃ b, b^3 = u := by
  obtain ⟨w,hw⟩ := h
  -- modulo `27`
  obtain ⟨c,uc,hc⟩ : ∃ c : ℤ_[3], IsUnit c ∧ (3 : ℤ_[3])^3 ∣ c^3-u := by
    have r (a : ℤ_[3]) (e : toZMod w = toZMod a) : (3 : ℤ_[3]) ∣ w-a := by simpa using (Hensel.residue w a).mp e
    have unit (a : ℤ_[3]) (e : toZMod a = 1) : IsUnit a := (Squares.unitRed a).mpr (by rw [e]; exact one_ne_zero)
    have t := (by decide : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2) (toZMod w)
    rcases t with t | t | t
    · obtain ⟨m,hm⟩ := r 0 (by rw [t,map_zero])
      exact ⟨1,isUnit_one,-m,by linear_combination -hw-9*hm⟩
    · obtain ⟨m,hm⟩ := r 1 (by rw [t,map_one])
      exact ⟨4,unit 4 (by rw [map_ofNat]; decide),2-m,by linear_combination -hw-9*hm⟩
    · obtain ⟨m,hm⟩ := r 2 (by rw [t,map_ofNat])
      exact ⟨7,unit 7 (by rw [map_ofNat]; decide),12-m,by linear_combination -hw-9*hm⟩
  let f : ℤ_[3][X] := X^3-C u
  have n3 : ‖(3 : ℤ_[3])‖ = (3 : ℝ)⁻¹ := by simpa using (PadicInt.norm_p (p := 3))
  obtain ⟨b,⟨hb,-⟩,-⟩ := Hensel.newton f c (by
    have d : f.derivative.eval c = 3*c^2 := by simp [f]; norm_num
    have le := (Hensel.boundDvd (p := 3) 3 (c^3-u)).mpr (by exact_mod_cast hc)
    rw [d,norm_mul,norm_pow,PadicInt.isUnit_iff.mp uc,n3,show f.eval c = c^3-u by simp [f]]
    refine le.trans_lt ?_
    rw [show ((3 : ℕ) : ℤ_[3]) = 3 from rfl,n3]; norm_num)
  exact ⟨b,sub_eq_zero.mp (by simpa [f] using hb)⟩

/-- A quotient `c/a` of units that is a cube. -/
lemma quotient {a c : ℤ_[p]} (ha : IsUnit a) (hc : IsUnit c)
    (h : ∀ u : ℤ_[p], IsUnit u → a*u = c → ∃ b, b^3 = u) : ∃ b : ℤ_[p], b ≠ 0 ∧ a*b^3 = c := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,hb⟩ := h (↑a⁻¹*c) (a⁻¹.isUnit.mul hc) (by simp)
  refine ⟨b,?_,by rw [hb]; simp⟩
  rintro rfl
  have := (a⁻¹.isUnit.mul hc).ne_zero
  rw [← hb] at this; simp at this

/-- Step 3: for `p ≡ 1` modulo `3` the cubes have index three among the nonzero remainders. So if `a` is not a
cube, one of `b`, `b/a`, `b/a²` is one. -/
lemma classes (h : p % 3 = 1) {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (n : ¬ ∃ c, c^3 = a) :
    (∃ c, c^3 = b) ∨ (∃ c, c^3 = b/a) ∨ ∃ c, c^3 = b/a^2 := by
  let H := (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ).range
  let x := Units.mk0 a ha
  let y := Units.mk0 b hb
  have three : Nat.card ((ZMod p)ˣ ⧸ H) = 3 := by
    have := IsCyclic.index_powMonoidHom_range (G := (ZMod p)ˣ) 3
    rw [Nat.card_eq_fintype_card (α := (ZMod p)ˣ),ZMod.card_units,
      Nat.gcd_eq_right (by have := hp.out.two_le; omega : 3 ∣ p-1)] at this
    exact this
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have nx : (x : (ZMod p)ˣ ⧸ H) ≠ 1 := by
    intro e
    obtain ⟨c,hc⟩ := (QuotientGroup.eq_one_iff x).mp e
    exact n ⟨c,by simpa [x] using congrArg Units.val hc⟩
  obtain ⟨k,hk⟩ := mem_powers_of_prime_card three (g' := (y : (ZMod p)ˣ ⧸ H)) nx
  -- only the remainder of `k` modulo three matters
  have x3 : (x : (ZMod p)ˣ ⧸ H)^3 = 1 := by
    have := pow_card_eq_one' (x := (x : (ZMod p)ˣ ⧸ H)); rwa [three] at this
  have red : ((x^(k%3) : (ZMod p)ˣ) : (ZMod p)ˣ ⧸ H) = y := by
    rw [← hk]
    change (x : (ZMod p)ˣ ⧸ H)^(k%3) = (x : (ZMod p)ˣ ⧸ H)^k
    conv_rhs => rw [← Nat.div_add_mod k 3,pow_add,pow_mul,x3,one_pow,one_mul]
  obtain ⟨c,hc⟩ := QuotientGroup.eq.mp red
  have e : (c : ZMod p)^3 = b/a^(k%3) := by
    have := congrArg Units.val hc
    simp only [powMonoidHom_apply,Units.val_pow_eq_pow_val,Units.val_mul,Units.val_inv_eq_inv_val,x,y,Units.val_mk0] at this
    rw [this]; ring
  have : k%3 = 0 ∨ k%3 = 1 ∨ k%3 = 2 := by omega
  rcases this with t | t | t <;> rw [t] at e
  · exact .inl ⟨c,by simpa using e⟩
  · exact .inr (.inl ⟨c,by simpa using e⟩)
  · exact .inr (.inr ⟨c,e⟩)

end Cubes

/-- A solution of Selmer's equation that is not zero. -/
def Sol (K : Type*) [Field K] : Prop := ∃ x y z : K, (x,y,z) ≠ (0,0,0) ∧ 3*x^3+4*y^3+5*z^3 = 0

/-- Solutions with an integral coordinate that is not zero. -/
lemma ofInt {p : ℕ} [Fact p.Prime] {x y z : ℤ_[p]} (ne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (e : 3*x^3+4*y^3+5*z^3 = 0) :
    Sol ℚ_[p] := by
  refine ⟨x,y,z,?_,by exact_mod_cast congrArg ((↑) : ℤ_[p] → ℚ_[p]) e⟩
  simp only [ne_eq,Prod.mk.injEq,PadicInt.coe_eq_zero]; tauto

/-- Step 2, the real numbers. -/
lemma realSol : Sol ℝ := by
  obtain ⟨x,hx⟩ : ∃ x : ℝ, x^3 = -(4/3) := by
    refine ⟨-(4/3 : ℝ)^((3:ℝ)⁻¹),?_⟩
    rw [Odd.neg_pow (by decide),← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]; norm_num
  exact ⟨x,1,0,by simp,by rw [hx]; norm_num⟩

lemma unitOf {p : ℕ} [hp : Fact p.Prime] (n : ℕ) (h : ∀ q : ℕ, q.Prime → q ∣ n → p ≠ q) : IsUnit (n : ℤ_[p]) :=
  (Squares.unitRed _).mpr (by rw [map_natCast]; exact natZero h)

/-- Step 2, `p = 2`: `-5/3` is a cube. -/
lemma twoSol : Sol ℚ_[2] := by
  have u3 : IsUnit (3 : ℤ_[2]) := (Squares.unitRed _).mpr (by rw [map_ofNat]; decide)
  have u5 : IsUnit (5 : ℤ_[2]) := (Squares.unitRed _).mpr (by rw [map_ofNat]; decide)
  obtain ⟨x,-,hx⟩ := quotient u3 u5.neg fun u hu _ => cubeTwo rfl hu
  exact ofInt (x := x) (y := 0) (z := 1) (by simp) (by linear_combination hx)

/-- Step 2, the other `p ≡ 2` modulo `3`: `-4/3` is a cube. -/
lemma twoModThree {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) (h : p % 3 = 2) : Sol ℚ_[p] := by
  have u3 : IsUnit (3 : ℤ_[p]) := (Squares.unitRed _).mpr (by
    rw [map_ofNat]
    have := natZero (p := p) (n := 3) fun q hq d => by
      rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp d]; rintro rfl; simp at h
    exact_mod_cast this)
  have u2 : IsUnit (2 : ℤ_[p]) := (Squares.unitRed _).mpr (by rw [map_ofNat]; exact twoNe h2)
  have u4 : IsUnit (4 : ℤ_[p]) := by rw [show (4 : ℤ_[p]) = 2^2 by norm_num]; exact u2.pow 2
  obtain ⟨x,-,hx⟩ := quotient u3 u4.neg fun u hu _ => cubeTwo h hu
  exact ofInt (x := x) (y := 1) (z := 0) (by simp) (by linear_combination hx)

/-- Step 2, `p = 3`: `-5/4 ≡ 1` modulo `9`. -/
lemma threeSol : Sol ℚ_[3] := by
  have u4 : IsUnit (4 : ℤ_[3]) := (Squares.unitRed _).mpr (by rw [map_ofNat]; decide)
  have u5 : IsUnit (5 : ℤ_[3]) := (Squares.unitRed _).mpr (by rw [map_ofNat]; decide)
  obtain ⟨y,-,hy⟩ := quotient u4 u5.neg fun u _ e => cubeThree (by
    -- `4(u-1) = -9`
    have d : (9 : ℤ_[3]) ∣ 4*(u-1) := ⟨-1,by linear_combination e⟩
    exact u4.dvd_mul_left.mp d)
  exact ofInt (x := 0) (y := y) (z := 1) (by simp) (by linear_combination hy)

/-- Step 3: `p ≡ 1` modulo `3`. One of `3`, `5`, `5/3` and `15` is a cube. -/
theorem oneModThree {p : ℕ} [hp : Fact p.Prime] (h : p % 3 = 1) : Sol ℚ_[p] := by
  have ne3 : p ≠ 3 := by rintro rfl; simp at h
  have ne5 : p ≠ 5 := by rintro rfl; simp at h
  have r3 : (3 : ZMod p) ≠ 0 := by
    have := natZero (p := p) (n := 3) fun q hq d => by
      rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp d]; exact ne3
    exact_mod_cast this
  have r5 : (5 : ZMod p) ≠ 0 := by
    have := natZero (p := p) (n := 5) fun q hq d => by
      rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp d]; exact ne5
    exact_mod_cast this
  have u3 : IsUnit (3 : ℤ_[p]) := (Squares.unitRed _).mpr (by rwa [map_ofNat])
  have u5 : IsUnit (5 : ℤ_[p]) := (Squares.unitRed _).mpr (by rwa [map_ofNat])
  by_cases c3 : ∃ c : ZMod p, c^3 = 3
  · obtain ⟨c,hc⟩ := (cube ne3 u3).mpr (by rwa [map_ofNat])
    exact ofInt (x := c) (y := -1) (z := -1) (by simp) (by linear_combination 3*hc)
  rcases classes h r3 r5 c3 with c5 | c5 | ⟨d,hd⟩
  · obtain ⟨c,hc⟩ := (cube ne3 u5).mpr (by rwa [map_ofNat])
    exact ofInt (x := -c) (y := c) (z := -1) (by simp) (by linear_combination hc)
  · obtain ⟨c,-,hc⟩ := quotient u3 u5 fun u hu e => (cube ne3 hu).mpr (by
      obtain ⟨d,hd⟩ := c5
      refine ⟨d,hd.trans ?_⟩
      have := congrArg toZMod e
      rw [map_mul,map_ofNat,map_ofNat] at this
      rw [← this]; field_simp)
    exact ofInt (x := c) (y := 0) (z := -1) (by simp) (by linear_combination hc)
  · have u15 : IsUnit (15 : ℤ_[p]) := by rw [show (15 : ℤ_[p]) = 3*5 by norm_num]; exact u3.mul u5
    obtain ⟨c,hc⟩ := (cube ne3 u15).mpr ⟨3*d,by
      rw [mul_pow,hd,map_ofNat]; field_simp; norm_num⟩
    exact ofInt (x := 3*c) (y := 5) (z := -7) (.inr (.inl u5.ne_zero)) (by linear_combination 81*hc)

/-- nt.places.selmer.proof: Selmer's equation is solvable everywhere locally. -/
theorem selmer (v : Place) : ∃ x y z : v.Completion, (x,y,z) ≠ (0,0,0) ∧ 3*x^3+4*y^3+5*z^3 = 0 := by
  cases v with
  | infinite => exact realSol
  | prime p =>
    change Sol ℚ_[p]
    have c : (p : ℕ) % 3 = 0 ∨ (p : ℕ) % 3 = 1 ∨ (p : ℕ) % 3 = 2 := by omega
    rcases c with c | c | c
    · obtain ⟨p,hp⟩ := p
      obtain rfl : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero c)
      exact threeSol
    · exact oneModThree c
    · by_cases h : (p : ℕ) = 2
      · obtain ⟨p,hp⟩ := p
        obtain rfl : p = 2 := h
        exact twoSol
      · exact twoModThree h c

end Arche.Lessons.Places.Selmer
