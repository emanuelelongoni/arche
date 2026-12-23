import Mathlib

namespace Arche.Lessons.SumsOfSquares.Unique

variable {a b c d n : ℤ}

lemma mixed (e : a^2+b^2 = n) (f : c^2+d^2 = n) :
    n ∣ (a*d-b*c)*(a*d+b*c) := by
  refine ⟨a^2-c^2,?_⟩
  linear_combination a^2*f - c^2*e

lemma norm (e : a^2+b^2 = n) (f : c^2+d^2 = n) :
    (a*c+b*d)^2+(a*d-b*c)^2 = n^2 := by
  linear_combination (c^2+d^2)*e+n*f

def Same (a b c d : ℤ) :=
  ((c = a ∨ c = -a) ∧ (d = b ∨ d = -b)) ∨
  ((c = b ∨ c = -b) ∧ (d = a ∨ d = -a))

lemma aligned {p : ℕ} (hp : p.Prime) (e : a^2+b^2 = (p : ℤ))
    (f : c^2+d^2 = (p : ℤ)) (div : (p : ℤ) ∣ a*d-b*c) : Same a b c d := by
  have pos : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have cases : a*d-b*c = 0 ∨ ((a*d-b*c = p ∨ a*d-b*c = -(p : ℤ)) ∧ a*c+b*d = 0) := by
    have eq := norm e f
    have bound : -(p : ℤ) ≤ a*d-b*c ∧ a*d-b*c ≤ p := by
      constructor <;> nlinarith [sq_nonneg (a*c+b*d)]
    obtain ⟨k,hk⟩ := div
    rw [hk] at bound ⊢
    have lo : -1 ≤ k := by by_contra! h; nlinarith [bound.1]
    have hi : k ≤ 1 := by by_contra! h; nlinarith [bound.2]
    rw [hk] at eq
    interval_cases k <;> simp at eq <;> simp [eq]
  have nz : a ≠ 0 := by
    intro h
    have ep : b^2 = (p : ℤ) := by simpa [h] using e
    have en := congrArg Int.natAbs ep
    rw [Int.natAbs_pow,Int.natAbs_natCast] at en
    have ef := hp.factorization_self
    rw [← en,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at ef
    omega
  have cop : IsCoprime a b := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    apply Nat.isUnit_iff.mp
    apply (Nat.prime_iff.mp hp).squarefree
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_mul,← e,sq,sq]
    exact dvd_add (mul_dvd_mul (Int.gcd_dvd_left a b) (Int.gcd_dvd_left a b))
      (mul_dvd_mul (Int.gcd_dvd_right a b) (Int.gcd_dvd_right a b))
  have unit (t : ℤ) (ht : t^2*(p : ℤ) = p) : t = 1 ∨ t = -1 := by
    have h : t^2 = 1 := mul_right_cancel₀ pos.ne' (by simpa using ht : t^2*(p : ℤ) = 1*p)
    exact sq_eq_one_iff.mp h
  rcases cases with h|⟨_,h⟩
  · have ac : a ∣ c := cop.dvd_of_dvd_mul_left ⟨d,by linarith⟩
    obtain ⟨t,ht⟩ := ac
    have hd : d = b*t := by
      apply mul_left_cancel₀ nz
      rw [ht] at h
      linear_combination h
    have eq : t^2*(p : ℤ) = p := by
      rw [ht,hd] at f
      linear_combination f-t^2*e
    rcases unit t eq with rfl|rfl <;> simp [Same,ht,hd]
  · have ad : a ∣ d := cop.dvd_of_dvd_mul_left ⟨-c,by linarith⟩
    obtain ⟨t,ht⟩ := ad
    have hc : c = -b*t := by
      apply mul_left_cancel₀ nz
      rw [ht] at h
      linear_combination h
    have eq : t^2*(p : ℤ) = p := by
      rw [ht,hc] at f
      linear_combination f-t^2*e
    rcases unit t eq with rfl|rfl <;> simp [Same,ht,hc]

/-- nt.squares.unique.proof -/
theorem unique {p : ℕ} (hp : p.Prime) (e : a^2+b^2 = (p : ℤ))
    (f : c^2+d^2 = (p : ℤ)) : Same a b c d := by
  have prime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  rcases prime.dvd_or_dvd (mixed e f) with h|h
  · exact aligned hp e f h
  · have flip := aligned hp e (c := -c) (d := d) (by simpa using f) (by simpa using h)
    unfold Same at *
    omega

lemma proportional (ha : 0 < a) (hc : 0 < c) (hn : 0 < n)
    (e : a^2+b^2 = n) (f : c^2+d^2 = n) (h : a*d = b*c) :
    (a,b) = (c,d) := by
  let t := (c : ℚ)/a
  have ha' : 0 < (a : ℚ) := by exact_mod_cast ha
  have hc' : 0 < (c : ℚ) := by exact_mod_cast hc
  have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
  have h' : (a : ℚ)*d = b*c := by exact_mod_cast h
  have ht : (c : ℚ) = t*a := (div_mul_cancel₀ _ ha'.ne').symm
  have hd : (d : ℚ) = t*b := by
    apply mul_left_cancel₀ ha'.ne'
    rw [ht] at h'
    linear_combination h'
  have e' : (a : ℚ)^2+b^2 = n := by exact_mod_cast e
  have f' : (c : ℚ)^2+d^2 = n := by exact_mod_cast f
  rw [ht,hd] at f'
  have sqt : t^2 = 1 := by
    apply mul_right_cancel₀ hn'.ne'
    linear_combination f'-t^2*e'
  have one : t = 1 := by nlinarith [show 0 < t from div_pos hc' ha']
  rw [one,one_mul] at ht hd
  exact Prod.ext (by exact_mod_cast ht.symm) (by exact_mod_cast hd.symm)

/-- x.nt.squares.two-representations.solution (a) -/
theorem proper (_hn : Odd n) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (oa : Odd a) (eb : Even b) (oc : Odd c) (_ed : Even d)
    (e : a^2+b^2 = n) (f : c^2+d^2 = n) (ne : (a,b) ≠ (c,d)) :
    let g := Int.gcd n (a*d-b*c)
    (g : ℤ) ∣ n ∧ 1 < g ∧ (g : ℤ) < n := by
  have prod := mixed e f
  have ap : 0 < a := by obtain ⟨k,h⟩ := oa; omega
  have cp : 0 < c := by obtain ⟨k,h⟩ := oc; omega
  have np : 0 < n := by nlinarith
  have dot : 0 < a*c+b*d := add_pos_of_pos_of_nonneg (mul_pos ap cp) (mul_nonneg hb hd)
  have bound : |a*d-b*c| < n := by
    have eq := norm e f
    rw [abs_lt]
    constructor <;> nlinarith [sq_pos_of_pos dot]
  have diff : a*d ≠ b*c := fun h => ne (proportional ap cp np e f h)
  have nz := abs_pos.mpr (sub_ne_zero.mpr diff)
  have other : (a*c-b*d)^2+(a*d+b*c)^2 = n^2 := by
    linear_combination norm e f
  have odd : Odd (a*c-b*d) := (oa.mul oc).sub_even (eb.mul_right d)
  have nt : a*c-b*d ≠ 0 := by obtain ⟨k,h⟩ := odd; omega
  have upper : a*d+b*c < n := by nlinarith [sq_pos_of_ne_zero nt]
  have lower : 0 < a*d+b*c := by
    have := mul_nonneg ha hd
    have := mul_nonneg hb hc
    omega
  let g := Int.gcd n (a*d-b*c)
  have gl : (g : ℤ) ∣ n := Int.gcd_dvd_left _ _
  have gr : (g : ℤ) ∣ a*d-b*c := Int.gcd_dvd_right _ _
  have lt := lt_of_le_of_lt (Int.le_of_dvd nz (show (g : ℤ) ∣ |a*d-b*c| by
    rcases le_total 0 (a*d-b*c) with h|h
    · rwa [abs_of_nonneg h]
    rwa [abs_of_nonpos h,dvd_neg])) bound
  have gt : 1 < g := by
    have pos : 0 < g := Int.gcd_pos_of_ne_zero_left _ np.ne'
    by_contra! h
    have cop : IsCoprime n (a*d-b*c) := Int.isCoprime_iff_gcd_eq_one.mpr (by change g = 1; omega)
    exact upper.not_ge (Int.le_of_dvd lower (cop.dvd_of_dvd_mul_left prod))
  exact ⟨gl,gt,lt⟩

/-- x.nt.squares.two-representations.solution (b) -/
theorem worked :
    (3 : ℤ)^2+1000^2 = 1000009 ∧ (235 : ℤ)^2+972^2 = 1000009 ∧
    Int.gcd 1000009 (3*972-1000*235) = 3413 ∧ 1000009 = 293*3413 := by
  have diff : (3 : ℤ)*972-1000*235 = -232084 := by norm_num
  have r₁ : 1000009 % 232084 = 71673 := by decide
  have r₂ : 232084 % 71673 = 17065 := by decide
  have r₃ : 71673 % 17065 = 3413 := by decide
  have r₄ : 17065 % 3413 = 0 := by decide
  refine ⟨by norm_num,by norm_num,?_,by norm_num⟩
  rw [diff]
  change Nat.gcd 1000009 232084 = 3413
  rw [Nat.gcd_comm,Nat.gcd_rec,r₁,Nat.gcd_rec,r₂,Nat.gcd_rec,r₃,Nat.gcd_rec,r₄,Nat.gcd_zero_left]

/-- x.nt.squares.two-representations.solution, both parts. -/
theorem twoRepresentations :
    (∀ n a b c d : ℤ, Odd n → 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
      Odd a → Even b → Odd c → Even d → a^2+b^2 = n → c^2+d^2 = n → (a,b) ≠ (c,d) →
      let g := Int.gcd n (a*d-b*c)
      (g : ℤ) ∣ n ∧ 1 < g ∧ (g : ℤ) < n) ∧
    (3 : ℤ)^2+1000^2 = 1000009 ∧ (235 : ℤ)^2+972^2 = 1000009 ∧
    Int.gcd 1000009 (3*972-1000*235) = 3413 ∧ 1000009 = 293*3413 :=
  ⟨fun _ _ _ _ _ => proper,worked⟩

end Arche.Lessons.SumsOfSquares.Unique
