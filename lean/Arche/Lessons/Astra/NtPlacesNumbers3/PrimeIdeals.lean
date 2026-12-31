import Arche.Lessons.Astra.NtPlacesNumbers3.Congruence

namespace Arche.Lessons.Astra.NtPlacesNumbers3.PrimeIdeals
noncomputable section
open Arche.Lessons.Astra.NtPlacesNumbers3 Shared
open Arche.Lessons.Astra.NtPlacesNumbers3.Order Arche.Lessons.Astra.NtPlacesNumbers3.Congruence

variable {r : ℤ} {n p : ℕ}

lemma oneKernel (r : ℤ) : K r 1 = 1 := by
  rw [Ideal.one_eq_top,Ideal.eq_top_iff_one,mem (by simp)]
  simp

lemma primeBelow {Q : Ideal E} (hq : Q.IsPrime) (l : List ℕ)
    (h : (l.prod:E) ∈ Q) : ∃ p ∈ l, (p:E) ∈ Q := by
  induction l with
  | nil =>
    simp only [List.prod_nil,Nat.cast_one] at h
    exact (hq.one_notMem h).elim
  | cons a l ih =>
    rw [List.prod_cons,Nat.cast_mul] at h
    rcases hq.mem_or_mem h with ha|hl
    · exact ⟨a,List.mem_cons_self,ha⟩
    obtain ⟨p,hp,e⟩ := ih hl
    exact ⟨p,List.mem_cons_of_mem _ hp,e⟩

lemma allFactors (hn : n ≠ 0) (root : (n:ℤ) ∣ 6-r^3)
    {Q : Ideal E} (hq : Q.IsPrime) (h : Q ∣ K r n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p:E) ∈ Q := by
  have e : (n:E) ∈ Q := Ideal.le_of_dvd h (by
    rw [mem root,nat]
    simp [ev])
  rw [← Nat.prod_primeFactorsList hn] at e
  obtain ⟨p,hp,b⟩ := primeBelow hq _ e
  exact ⟨p,Nat.prime_of_mem_primeFactorsList hp,Nat.dvd_of_mem_primeFactorsList hp,b⟩

/-- Modulo every prime divisor Q of the linear factor, θ is r.
Every element consequently reduces to an integer, and Q is determined
by the rational prime it contains. -/
lemma uniqueAbove (hp : p.Prime) (d : p ∣ n) (root : (n:ℤ) ∣ 6-r^3)
    {Q : Ideal E} (hq : Q.IsPrime) (above : (p:E) ∈ Q) (h : Q ∣ K r n) :
    Q = K r p := by
  have tr : θ - (r:E) ∈ Q := Ideal.le_of_dvd h (by
    rw [mem root]
    change (n:ℤ) ∣ ev (Shared.add θ (sc (-1) ⟨r,0,0⟩)) r
    simp [ev,θ,Shared.add,sc])
  symm
  apply (maximal (down d root) hp).eq_of_le hq.ne_top
  intro x hx
  obtain ⟨k,hk⟩ := (mem (down d root) x).mp hx
  have f : x = (ev x r : E) + (θ - (r:E))*⟨x.b+x.c*r,x.c,0⟩ := by
    change x = Shared.add ⟨ev x r,0,0⟩
      (Shared.mul (Shared.add θ (sc (-1) ⟨r,0,0⟩)) ⟨x.b+x.c*r,x.c,0⟩)
    ext <;> simp only [θ,ev,sc,Shared.add,Shared.mul] <;> ring
  rw [f,hk,Int.cast_mul,Int.cast_natCast]
  exact Q.add_mem (Q.mul_mem_right _ above) (Q.mul_mem_right _ tr)

lemma divisor (hn : n ≠ 0) (root : (n:ℤ) ∣ 6-r^3) (d : p ∣ n) :
    K r p ∣ K r n := by
  obtain ⟨m,rfl⟩ := d
  exact ⟨K r m,product hn root⟩

theorem unique (hn : n ≠ 0) (root : (n:ℤ) ∣ 6-r^3) (hp : p.Prime) (d : p ∣ n) :
    ∃! Q : Ideal E, Q.IsPrime ∧ (p:E) ∈ Q ∧ Q ∣ K r n := by
  refine ⟨K r p,⟨(maximal (down d root) hp).isPrime,?_,divisor hn root d⟩,?_⟩
  · rw [mem (down d root),nat]
    simp [ev]
  exact fun Q a => uniqueAbove hp d root a.1 a.2.1 a.2.2

lemma power (k : ℕ) (hn : n^k ≠ 0) (root : ((n^k:ℕ):ℤ) ∣ 6-r^3) :
    K r (n^k) = K r n ^ k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,oneKernel]
  | succ k ih =>
    rw [pow_succ] at hn root ⊢
    rw [product hn root,ih (left_ne_zero_of_mul hn) (down (dvd_mul_right _ _) root),pow_succ]

/-- Every prime power occurs to exactly the exponent in the integer
norm. The forward direction compares norms of generators. -/
theorem exponent (hn : n ≠ 0) (root : (n:ℤ) ∣ 6-r^3)
    (hp : p.Prime) (d : p ∣ n) (k : ℕ) : K r p ^ k ∣ K r n ↔ k ≤ n.factorization p := by
  rw [← hp.pow_dvd_iff_le_factorization hn]
  constructor
  · obtain ⟨v,hv,nv⟩ := generator hn root
    obtain ⟨w,hw,nw⟩ := generator hp.ne_zero (down d root)
    rw [hv,hw,Ideal.span_singleton_pow,Ideal.span_singleton_dvd_span_singleton_iff_dvd]
    rintro ⟨u,rfl⟩
    have e (k : ℕ) : N (w^k) = N w ^ k := by
      induction k with
      | zero => rw [pow_zero,pow_zero,one]; decide
      | succ k ih => rw [pow_succ,nm,ih,pow_succ]
    rw [nm,e,Int.natAbs_mul,Int.natAbs_pow,nw] at nv
    exact ⟨_,nv.symm⟩
  intro a
  rw [← power k (pow_ne_zero _ hp.ne_zero) (down a root)]
  exact divisor hn root a

theorem split (l : List ℕ) (hn : l.prod ≠ 0) (root : (l.prod:ℤ) ∣ 6-r^3) :
    K r l.prod = (l.map (K r)).prod := by
  induction l with
  | nil => simp [oneKernel]
  | cons p l ih =>
    rw [List.prod_cons] at hn root ⊢
    rw [product hn root,ih (right_ne_zero_of_mul hn) (down (dvd_mul_left _ _) root),
      List.map_cons,List.prod_cons]

theorem factorization (hn : n ≠ 0) (root : (n:ℤ) ∣ 6-r^3) :
    K r n = (n.primeFactorsList.map (K r)).prod := by
  simpa only [Nat.prod_primeFactorsList hn] using
    split (r := r) n.primeFactorsList (by rwa [Nat.prod_primeFactorsList hn])
      (by rwa [Nat.prod_primeFactorsList hn])

end
end Arche.Lessons.Astra.NtPlacesNumbers3.PrimeIdeals
