import Arche.Lessons.Products.DirectProduct

namespace Arche.Lessons.Astra.ClaimsArrowsFirst1.Clocks

noncomputable section
open Finset
open Arche.Lessons.Products.DirectProduct

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (n : ι → ℕ) (m : κ → ℕ)

abbrev Hands := ∀ i, ZMod (n i)

def count (q : ℕ) := (univ.filter fun i => q ∣ n i).card

private def killed (d : ℕ) := Nat.card {x : Hands n // d • x = 0}

private lemma by_gcd (hn : ∀ i, 0 < n i) (d : ℕ) :
    killed n d = ∏ i, (n i).gcd d := by
  let e : {x : Hands n // d • x = 0} ≃ (∀ i, {x : ZMod (n i) // d • x = 0}) :=
    { toFun := fun x i => ⟨x.val i,congrFun x.property i⟩
      invFun := fun x => ⟨fun i => (x i).val,funext fun i => (x i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [killed,Nat.card_congr e,Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  letI : NeZero (n i) := ⟨(hn i).ne'⟩
  exact directProductEx03NumberOfResidues (n i) d

private lemma next_gcd (a p k : ℕ) (hp : p.Prime) :
    a.gcd (p^(k+1)) = a.gcd (p^k) * if p^(k+1) ∣ a then p else 1 := by
  split_ifs with h
  · rw [Nat.gcd_eq_right h,Nat.gcd_eq_right ((pow_dvd_pow p (Nat.le_succ k)).trans h),pow_succ]
  rw [mul_one]
  have dvd := Nat.gcd_dvd_left a (p^(k+1))
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd dvd
    obtain ⟨j,hj,e⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right a (p^(k+1)))
    rw [e] at dvd ⊢
    have ne : j ≠ k+1 := fun eq => h (eq ▸ dvd)
    exact pow_dvd_pow _ (by omega)
  exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans
    (pow_dvd_pow _ (Nat.le_succ _)))

private lemma ratio (hn : ∀ i, 0 < n i) (p k : ℕ) (hp : p.Prime) :
    killed n (p^(k+1)) = killed n (p^k) * p ^ count n (p^(k+1)) := by
  rw [by_gcd n hn,by_gcd n hn]
  simp_rw [next_gcd _ _ _ hp]
  rw [Finset.prod_mul_distrib,← Finset.prod_filter,Finset.prod_const,count]

private lemma necessary (hn : ∀ i, 0 < n i) (hm : ∀ j, 0 < m j)
    (e : Hands n ≃+ Hands m) (p k : ℕ) (hp : p.Prime) :
    count n (p^(k+1)) = count m (p^(k+1)) := by
  have eq (d : ℕ) : killed n d = killed m d := by
    refine Nat.card_congr (Equiv.subtypeEquiv e.toEquiv ?_)
    intro x
    change d • x = 0 ↔ d • e x = 0
    rw [← map_nsmul,map_eq_zero_iff _ e.injective]
  have pos : 0 < killed m (p^k) := by
    rw [by_gcd m hm]
    exact Finset.prod_pos fun i _ => Nat.gcd_pos_of_pos_left _ (hm i)
  have both := eq (p^(k+1))
  rw [ratio n hn p k hp,ratio m hm p k hp,eq] at both
  exact Nat.pow_right_injective hp.one_lt (Nat.eq_of_mul_eq_mul_left pos both)

