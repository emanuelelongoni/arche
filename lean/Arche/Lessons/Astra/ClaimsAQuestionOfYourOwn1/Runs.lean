import Arche.Lessons.Astra.ClaimsAQuestionOfYourOwn1.Powers
import Mathlib
namespace Arche.Lessons.Astra.ClaimsAQuestionOfYourOwn1.Runs
open Finset

def total (m k : ℕ) := ∑ i ∈ range k, (m+i)
def runs (n : ℕ) : Set (ℕ × ℕ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ total p.1 p.2 = n}
def long (n : ℕ) : Set (ℕ × ℕ) := {p ∈ runs n | 2 ≤ p.2}
def divisors (n : ℕ) : Set ℕ := {d | d ∣ n ∧ Odd d}

lemma double (m k : ℕ) : 2*total m k + k = k*(2*m+k) := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total, sum_range_succ]
    unfold total at ih
    nlinarith

def key (p : ℕ × ℕ) := if p.2 % 2 = 1 then p.2 else 2*p.1+p.2-1

lemma factors {n m k : ℕ} (h : (m,k) ∈ runs n) :
    Odd (key (m,k)) ∧ ∃ e : ℕ, n = key (m,k)*e ∧
      (key (m,k) = k ∧ 2*e+1 = 2*m+k ∨ 2*e = k ∧ key (m,k)+1 = 2*m+k) := by
  change 0 < m ∧ 0 < k ∧ total m k = n at h
  have eq := double m k
  rw [h.2.2] at eq
  simp only [key,Nat.odd_iff]
  split
  · let e := (2*m+k-1)/2
    have ee : 2*e+1 = 2*m+k := by unfold e;omega
    rw [← ee] at eq
    exact ⟨by omega,e,by nlinarith,Or.inl ⟨rfl,ee⟩⟩
  · let d := 2*m+k-1
    have ed : d+1 = 2*m+k := by unfold d;omega
    have ek : 2*(k/2) = k := by omega
    rw [← ed] at eq
    refine ⟨by omega,k/2,?_,Or.inr ⟨ek,ed⟩⟩
    change n = d*(k/2)
    nlinarith [congrArg (d * ·) ek]

lemma make {n d : ℕ} (hn : 0 < n) (hd : d ∈ divisors n) :
    ∃ p ∈ runs n, key p = d := by
  obtain ⟨⟨e,he⟩,odd⟩ := hd
  rw [Nat.odd_iff] at odd
  have ep : 0 < e := Nat.pos_of_ne_zero (by intro h; simp [h] at he;omega)
  by_cases lt : d < 2*e
  · let m := (2*e+1-d)/2
    have hm : 2*m+d = 2*e+1 := by unfold m;omega
    have eq := double m d
    rw [hm] at eq
    exact ⟨(m,d),⟨by change 0 < m;omega,by change 0 < d;omega,
      by change total m d = n;nlinarith⟩,by simp [key,odd]⟩
  · let m := (d+1-2*e)/2
    have hm : 2*m+2*e = d+1 := by unfold m;omega
    have eq := double m (2*e)
    rw [hm] at eq
    exact ⟨(m,2*e),⟨by change 0 < m;omega,by change 0 < 2*e;omega,
      by change total m (2*e) = n;nlinarith⟩,by simp [key,hm]⟩

lemma bij (n : ℕ) (hn : 0 < n) : Set.BijOn key (runs n) (divisors n) := by
  refine ⟨?_,?_,fun d hd => make hn hd⟩
  · rintro ⟨m,k⟩ h
    obtain ⟨odd,e,he,_⟩ := factors h
    exact ⟨⟨e,he⟩,odd⟩
  · rintro ⟨m,k⟩ h ⟨r,s⟩ h' eq
    obtain ⟨odd,e,he,u⟩ := factors h
    obtain ⟨_,f,hf,v⟩ := factors h'
    rw [eq] at he u odd
    have ef := Nat.eq_of_mul_eq_mul_left (show 0 < key (r,s) by rw [Nat.odd_iff] at odd;omega)
      (he.symm.trans hf)
    change 0 < m ∧ 0 < k ∧ total m k = n at h
    change 0 < r ∧ 0 < s ∧ total r s = n at h'
    apply Prod.ext <;> simp only <;> omega

theorem count (n : ℕ) (hn : 0 < n) :
    (runs n).Finite ∧ (divisors n).Finite ∧ (runs n).ncard = (divisors n).ncard ∧
    (long n).ncard = (divisors n).ncard - 1 := by
  have fin : (divisors n).Finite := (Set.finite_Iic n).subset fun _ hd => Nat.le_of_dvd hn hd.1
  have one : (n,1) ∈ runs n := by simp [runs,total,hn]
  have remove : long n = runs n \ {(n,1)} := by
    ext ⟨m,k⟩
    simp only [long,runs,Set.mem_ofPred_eq,Set.mem_sdiff,Set.mem_singleton_iff,Prod.mk.injEq]
    by_cases h : k = 1
    · subst k;simp [total]
    · omega
  have e := (bij n hn).ncard_eq
  exact ⟨(bij n hn).finite_iff_finite.mpr fin,fin,e,by rw [remove,Set.ncard_sdiff_singleton_of_mem one,e]⟩

theorem which (n : ℕ) (hn : 0 < n) :
    ((long n).Nonempty ↔ ∃ d : ℕ, d ∣ n ∧ Odd d ∧ 1 < d) ∧
    ((long n).Nonempty ↔ ¬ ∃ k : ℕ, n = 2^k) := by
  suffices h : (long n).Nonempty ↔ ∃ d : ℕ, d ∣ n ∧ Odd d ∧ 1 < d from
    ⟨h,h.trans (Powers.odd_iff n hn)⟩
  constructor
  · rintro ⟨⟨m,k⟩,h,hk⟩
    obtain ⟨odd,e,he,eq⟩ := factors h
    change 0 < m ∧ 0 < k ∧ total m k = n at h
    change 2 ≤ k at hk
    exact ⟨_,⟨e,he⟩,odd,by omega⟩
  · rintro ⟨d,dvd,odd,big⟩
    obtain ⟨⟨m,k⟩,h,hk⟩ := make hn (show d ∈ divisors n from ⟨dvd,odd⟩)
    refine ⟨(m,k),h,?_⟩
    change 0 < m ∧ 0 < k ∧ total m k = n at h
    change 2 ≤ k
    by_contra! hsmall
    have : k = 1 := by omega
    simp [key,this] at hk
    omega

theorem opening :
    total 4 2 = 9 ∧ total 2 3 = 9 ∧
    total 7 2 = 15 ∧ total 4 3 = 15 ∧ total 1 5 = 15 ∧
    total 3 3 = 12 ∧ ¬ (long 8).Nonempty := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  intro h
  exact (which 8 (by decide)).2.mp h ⟨3,rfl⟩

end Arche.Lessons.Astra.ClaimsAQuestionOfYourOwn1.Runs
