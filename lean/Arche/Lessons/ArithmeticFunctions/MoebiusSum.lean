import Mathlib

namespace Arche.Lessons.ArithmeticFunctions.MoebiusSum
open Finset Nat ArithmeticFunction
noncomputable section

/-- nt.functions.mobius-sum.proof, cancellation in squarefree pairs. -/
theorem divisorSum (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, moebius d = if n = 1 then 1 else 0 := by
  classical
  by_cases one : n = 1
  · subst n; simp
  obtain ⟨p,hp,pn⟩ := Nat.exists_prime_and_dvd one
  let S := n.divisors.filter Squarefree
  let L := S.filter fun d => ¬ p ∣ d
  let R := S.filter fun d => p ∣ d
  have pair (d) (hd : d ∈ L) : p*d ∈ R := by
    obtain ⟨hd,nd⟩ := mem_filter.mp hd
    obtain ⟨dn,sq⟩ := mem_filter.mp hd
    have cp := hp.coprime_iff_not_dvd.mpr nd
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_divisors.mpr
      ⟨cp.mul_dvd_of_dvd_of_dvd pn (dvd_of_mem_divisors dn),hn.ne'⟩,
      Nat.squarefree_mul_iff.mpr ⟨cp,hp.squarefree,sq⟩⟩,dvd_mul_right _ _⟩
  have image : L.image (p * ·) = R := by
    ext e
    rw [mem_image]
    constructor
    · rintro ⟨d,hd,rfl⟩; exact pair d hd
    · intro he
      obtain ⟨he,⟨d,rfl⟩⟩ := mem_filter.mp he
      obtain ⟨dn,sq⟩ := mem_filter.mp he
      obtain ⟨cp,_,sd⟩ := Nat.squarefree_mul_iff.mp sq
      exact ⟨d,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_divisors.mpr
        ⟨dvd_trans (dvd_mul_left _ _) (dvd_of_mem_divisors dn),hn.ne'⟩,sd⟩,
        hp.coprime_iff_not_dvd.mp cp⟩,rfl⟩
  have cancel : ∑ e ∈ R, moebius e = -(∑ d ∈ L, moebius d) := by
    rw [← image, sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp.pos e),
      ← sum_neg_distrib]
    refine sum_congr rfl fun d hd => ?_
    have a := mem_filter.mp (mem_filter.mp hd).1
    have b := mem_filter.mp (mem_filter.mp (pair d hd)).1
    rw [moebius_apply_of_squarefree b.2, moebius_apply_of_squarefree a.2,
      cardFactors_mul hp.ne_zero (pos_of_mem_divisors a.1).ne',
      cardFactors_apply_prime hp, pow_add]
    simp
  have trim : ∑ d ∈ S, moebius d = ∑ d ∈ n.divisors, moebius d :=
    sum_subset (filter_subset _ _) fun d hd h =>
      moebius_eq_zero_of_not_squarefree fun sq => h (mem_filter.mpr ⟨hd,sq⟩)
  rw [← trim, ← sum_filter_add_sum_filter_not S (fun d => p ∣ d), cancel,
    ite_eq_right one, neg_add_cancel]

variable {A : Type*} [CommRing A]
def Z (A : Type*) [CommRing A] : ArithmeticFunction A :=
  ⟨fun n => if n = 0 then 0 else 1, by simp⟩
def M (A : Type*) [CommRing A] : ArithmeticFunction A :=
  ⟨fun n => (moebius n : A), by simp⟩

lemma byZ (f : ArithmeticFunction A) (n : ℕ) :
    (f * Z A) n = ∑ d ∈ n.divisors, f d := by
  rw [ArithmeticFunction.mul_apply, sum_divisorsAntidiagonal (fun a b => f a * Z A b)]
  refine sum_congr rfl fun d hd => ?_
  have h := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (mem_divisors.mp hd).2)
    (dvd_of_mem_divisors hd)) (pos_of_mem_divisors hd)
  simp [Z,h.ne']

/-- nt.functions.mobius-sum.proof, the convolution identity after casting. -/
theorem inverse (A : Type*) [CommRing A] : M A * Z A = 1 := by
  ext n
  by_cases hz : n = 0
  · subst n; simp
  rw [byZ, ArithmeticFunction.one_apply]
  change ∑ d ∈ n.divisors, (moebius d : A) = _
  rw [← Int.cast_sum, divisorSum n (Nat.pos_of_ne_zero hz)]
  split <;> simp

/-- nt.functions.mobius.proof-invert-a-function, multiplication on the right. -/
theorem viaRing (f g : ArithmeticFunction A) :
    (∀ n : ℕ, 0 < n → g n = ∑ d ∈ n.divisors, f d) ↔
    (∀ n : ℕ, 0 < n → f n = ∑ d ∈ n.divisors, (moebius (n/d) : A) * g d) := by
  have extPos (a b : ArithmeticFunction A) :
      (∀ n, 0 < n → a n = b n) ↔ a = b := by
    constructor
    · intro e; ext n; cases n with
      | zero => simp
      | succ k => exact e _ (Nat.succ_pos k)
    · rintro rfl n _; rfl
  have byM (n : ℕ) : (g * M A) n = ∑ d ∈ n.divisors, (moebius (n/d) : A) * g d := by
    rw [ArithmeticFunction.mul_apply, sum_divisorsAntidiagonal (fun a b => g a * M A b)]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp only [← byZ f, ← byM, extPos]
  constructor
  · intro e
    rw [e, mul_assoc, mul_comm (Z A), inverse, mul_one]
  · intro e
    rw [e, mul_assoc, inverse, mul_one]

lemma middle {n e : ℕ} (he : e ∈ n.divisors) :
    (∑ d ∈ n.divisors with e ∣ d, moebius (n/d)) = (if e = n then 1 else 0) ∧
    (∑ d ∈ n.divisors with e ∣ d, moebius (d/e)) = (if e = n then 1 else 0) := by
  have ep := pos_of_mem_divisors he
  obtain ⟨en,nz⟩ := mem_divisors.mp he
  have mp := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) en) ep
  have E := Nat.mul_div_cancel' en
  have I : (n.divisors.filter (e ∣ ·)) = (n/e).divisors.image (e * ·) := by
    ext d
    simp only [mem_filter, mem_divisors, mem_image]
    constructor
    · rintro ⟨⟨dn,_⟩,⟨k,rfl⟩⟩
      exact ⟨k,⟨(Nat.mul_dvd_mul_iff_left ep).mp (by rwa [E]),mp.ne'⟩,rfl⟩
    · rintro ⟨k,⟨km,_⟩,rfl⟩
      exact ⟨⟨E ▸ Nat.mul_dvd_mul_left e km,nz⟩,dvd_mul_right _ _⟩
  have D : n/e = 1 ↔ e = n := by
    constructor
    · intro a; rwa [a,mul_one] at E
    · rintro rfl; exact Nat.div_self ep
  rw [I, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left ep h),
    sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left ep h)]
  simp only [← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ ep,
    Nat.sum_div_divisors, divisorSum _ mp, D, and_self]

lemma regroup (n : ℕ) (a : ℕ → ℕ → ℤ) (f : ℕ → A) :
    ∑ d ∈ n.divisors, ∑ e ∈ d.divisors, (a e d : A) * f e =
    ∑ e ∈ n.divisors, ((∑ d ∈ n.divisors with e ∣ d, a e d : ℤ) : A) * f e := by
  have H (d) (hd : d ∈ n.divisors) :
      d.divisors = n.divisors.filter (· ∣ d) := by
    ext e
    have dn := dvd_of_mem_divisors hd
    simp [mem_divisors,(pos_of_mem_divisors hd).ne',(mem_divisors.mp hd).2]
    grind [dvd_trans]
  simp only [Int.cast_sum, sum_mul, sum_filter]
  rw [sum_comm (s := n.divisors) (t := n.divisors)]
  refine sum_congr rfl fun d hd => ?_
  rw [H d hd, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : e ∣ d <;> simp [h]

/-- nt.functions.mobius.proof-exchange-the-sums, the two inner sums. -/
theorem viaExchange (f g : ℕ → A) :
    (∀ n : ℕ, 0 < n → g n = ∑ d ∈ n.divisors, f d) ↔
    (∀ n : ℕ, 0 < n → f n = ∑ d ∈ n.divisors, (moebius (n/d) : A) * g d) := by
  constructor
  · intro h n hn
    symm
    have E := regroup n (fun _ d => moebius (n/d)) f
    simp only [← mul_sum] at E
    refine Eq.trans (sum_congr rfl fun d hd => congrArg (_ * ·)
      (h d (pos_of_mem_divisors hd))) (E.trans ?_)
    rw [sum_eq_single n]
    · simp [(middle (Nat.mem_divisors.mpr ⟨dvd_refl n,hn.ne'⟩)).1]
    · intro e he ne; simp [(middle he).1,ne]
    · simp [hn.ne']
  · intro h n hn
    symm
    refine Eq.trans (sum_congr rfl fun d hd => h d (pos_of_mem_divisors hd))
      ((regroup n (fun e d => moebius (d/e)) g).trans ?_)
    rw [sum_eq_single n]
    · simp [(middle (Nat.mem_divisors.mpr ⟨dvd_refl n,hn.ne'⟩)).2]
    · intro e he ne; simp [(middle he).2,ne]
    · simp [hn.ne']
end
end Arche.Lessons.ArithmeticFunctions.MoebiusSum
