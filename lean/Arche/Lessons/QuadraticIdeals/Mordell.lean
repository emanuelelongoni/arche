import Mathlib
import Arche.Lessons.QuadraticIdeals.Five
namespace Arche.Lessons.QuadraticIdeals.Mordell
open QuadraticAlgebra Ideal Five
open scoped nonZeroDivisors
def s : R := ⟨0,1⟩

lemma oddX (x y : ℤ) (h : y^2 = x^3-5) : ¬ 2 ∣ x := by
  rintro ⟨a,rfl⟩
  have t : y^2 % 8 = 3 := by
    rw [h,show (2*a)^3 = 8*a^3 by ring]; omega
  rw [sq,Int.mul_emod] at t
  have := Int.emod_nonneg y (by decide : (8:ℤ) ≠ 0)
  have := Int.emod_lt_of_pos y (by decide : (0:ℤ) < 8)
  interval_cases y%8 <;> norm_num at t

lemma noCommon (x y : ℤ) (h : y^2 = x^3-5) (odd : ¬ 2 ∣ x)
    (e : ((y:R)+s)*(y-s) = (x:R)^3) :
    IsCoprime (span {(y:R)+s}) (span {(y:R)-s}) := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra v
  obtain ⟨P,hP,le⟩ := Ideal.exists_le_maximal _ v
  have p := hP.isPrime
  rw [sup_le_iff,span_singleton_le_iff_mem,span_singleton_le_iff_mem] at le
  have mx := p.mem_of_pow_mem 3 (show (x:R)^3 ∈ P by rw [← e]; exact P.mul_mem_right _ le.1)
  have ms : (2:R)*s ∈ P := by convert P.sub_mem le.1 le.2 using 1; ring
  have force (l : ℕ) (hl : l.Prime) (m : (l:R) ∈ P) : (l:ℤ) ∣ x := by
    by_contra n
    have cp : IsCoprime (l:ℤ) x := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact (show l.Coprime x.natAbs by
        rw [hl.coprime_iff_not_dvd]; simpa using mt Int.natAbs_dvd_natAbs.mp n)
    obtain ⟨a,b,t⟩ := cp.map (Int.castRingHom R)
    simp at t
    exact p.ne_top ((Ideal.eq_top_iff_one _).mpr (t ▸ P.add_mem (P.mul_mem_left a m) (P.mul_mem_left b mx)))
  have root := (p.mem_or_mem ms).resolve_left (fun m => odd (by simpa using force 2 Nat.prime_two (by simpa)))
  have five : (5:R) ∈ P := by
    convert P.neg_mem (P.mul_mem_left s root) using 1; decide
  obtain ⟨a,ha⟩ := (show (5:ℤ) ∣ x by simpa using force 5 (by decide) (by simpa))
  rw [ha] at h
  have dy : (5:ℤ) ∣ y^2 := ⟨25*a^3-1,by linear_combination h⟩
  obtain ⟨b,hb⟩ := (show Prime (5:ℤ) by norm_num).dvd_of_dvd_pow dy
  rw [hb] at h
  rw [show (5*b)^2 = 25*b^2 by ring,show (5*a)^3 = 125*a^3 by ring] at h
  omega


lemma units (u : Rˣ) : (u:R) = 1 ∨ (u:R) = -1 := by
  have t := isUnit_iff_norm_isUnit.mp u.isUnit
  rw [Int.isUnit_iff] at t
  generalize (u:R) = z at *
  obtain ⟨a,b⟩ := z
  simp [norm_def] at t
  have e : b = 0 := by
    by_contra v
    have : 1 ≤ b^2 := by have := sq_pos_of_ne_zero v; omega
    rcases t with t|t <;> nlinarith [sq_nonneg a]
  subst b
  simp at t
  have l : -1 ≤ a := by rcases t with t|t <;> nlinarith
  have r : a ≤ 1 := by rcases t with t|t <;> nlinarith
  interval_cases a <;> first | decide | norm_num at t

lemma cube (x y : ℤ) (e : ((y:R)+s)*(y-s) = (x:R)^3)
    (cp : IsCoprime (span {(y:R)+s}) (span {(y:R)-s})) :
    ∃ z : R, (y:R)+s = z^3 := by
  have prod : span {(y:R)+s} * span {(y:R)-s} = span {(x:R)} ^ 3 := by
    rw [span_singleton_mul_span_singleton,e,span_singleton_pow]
  obtain ⟨I,h⟩ := exists_eq_pow_of_mul_eq_pow_of_coprime cp prod
  have ne : I ≠ 0 := by
    intro q
    rw [q,zero_pow (by decide : 3 ≠ 0)] at h
    have := span_singleton_eq_bot.mp h
    simpa [s] using congrArg im this
  let J : NZ := ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr ne⟩
  have c : cl J ^ 3 = 1 := by
    rw [← map_pow,principalClass]
    exact ⟨⟨_,h.symm⟩⟩
  have b : cl J * cl J = 1 := by
    rcases classes.2 (cl J) with a|a <;> rw [a]
    · simp
    exact orderTwo.1
  rw [pow_succ,sq,b,one_mul] at c
  obtain ⟨z,hz⟩ := ((principalClass J).mp c).principal
  change I = span {z} at hz
  rw [hz,span_singleton_pow,span_singleton_eq_span_singleton] at h
  obtain ⟨u,hu⟩ := h
  rcases units u with v|v <;> rw [v] at hu
  · exact ⟨z,by simpa using hu⟩
  exact ⟨-z,by linear_combination -hu⟩

lemma impossible (a b : ℤ) (h : 1 = b*(3*a^2-5*b^2)) : False := by
  have d := Int.isUnit_iff.mp (isUnit_of_dvd_one (show b ∣ 1 from ⟨_,h⟩))
  have t : 4 ≤ 3*a^2 ∧ 3*a^2 ≤ 6 := by rcases d with d|d <;> rw [d] at h <;> constructor <;> nlinarith
  have l : -1 ≤ a := by nlinarith
  have r : a ≤ 1 := by nlinarith
  interval_cases a <;> norm_num at t

/-- nt.ideals.mordell.proof. Parity, coprime ideal factors, cube extraction and coefficient comparison. -/
theorem mordell : ¬ ∃ x y : ℤ, y^2 = x^3-5 := by
  rintro ⟨x,y,h⟩
  have o := oddX x y h
  have e : ((y:R)+s)*(y-s) = (x:R)^3 := by
    have t : (y:R)^2 = (x:R)^3-5 := by exact_mod_cast h
    have u : s^2 = -5 := by decide
    linear_combination t - u
  have cp := noCommon x y h o e
  obtain ⟨⟨a,b⟩,v⟩ := cube x y e cp
  have i := congrArg im v
  simp [s,pow_succ] at i
  exact impossible a b (by linear_combination i)

end Arche.Lessons.QuadraticIdeals.Mordell
