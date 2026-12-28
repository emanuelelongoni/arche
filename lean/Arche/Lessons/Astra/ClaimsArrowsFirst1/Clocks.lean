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

/-- One slot per prime in each clock. Its label records the prime and
the exponent minus one, so every label represents a nontrivial prime power. -/
private abbrev Slot := Σ i, (n i).primeFactors
private abbrev Label := {p : ℕ // p.Prime} × ℕ
private def label (x : Slot n) : Label :=
  (⟨x.2.val,Nat.prime_of_mem_primeFactors x.2.property⟩,
    (n x.1).factorization x.2.val - 1)

private lemma exponent (x : Slot n) :
    (n x.1).factorization x.2.val = (label n x).2 + 1 := by
  obtain ⟨hp,dvd,ne⟩ := Nat.mem_primeFactors.mp x.2.property
  have pos := hp.factorization_pos_of_dvd ne dvd
  unfold label
  dsimp
  omega

private def slots_at (t : Label) (hn : ∀ i, 0 < n i) :
    {x : Slot n // label n x = t} ≃ {i : ι // (n i).factorization t.1.val = t.2 + 1} where
  toFun x := ⟨x.val.1,by rw [← x.property]; exact exponent n x.val⟩
  invFun i := by
    have d := Nat.dvd_of_factorization_pos (show (n i.val).factorization t.1.val ≠ 0 by
      rw [i.property]; omega)
    have mem := Nat.mem_primeFactors.mpr ⟨t.1.property,d,(hn i.val).ne'⟩
    refine ⟨⟨i.val,⟨t.1.val,mem⟩⟩,Prod.ext rfl ?_⟩
    change (n i.val).factorization t.1.val - 1 = t.2
    rw [i.property,Nat.add_sub_cancel]
  left_inv x := by
    apply Subtype.ext
    apply Sigma.ext rfl
    apply heq_of_eq
    apply Subtype.ext
    exact (congrArg (fun t : Label => t.1.val) x.property).symm
  right_inv _ := rfl

private lemma exact_count (t : Label) (hn : ∀ i, 0 < n i) :
    Nat.card {x : Slot n // label n x = t} + count n (t.1.val ^ (t.2+2)) =
      count n (t.1.val ^ (t.2+1)) := by
  rw [Nat.card_congr (slots_at n t hn),Nat.card_eq_fintype_card,Fintype.card_subtype]
  unfold count
  let p := t.1.val
  let k := t.2
  let s := univ.filter (fun i => p^(k+1) ∣ n i)
  have e := Finset.card_filter_add_card_filter_not (s := s) (fun i => (n i).factorization p = k+1)
  have a : s.filter (fun i => (n i).factorization p = k+1) =
      univ.filter (fun i => (n i).factorization p = k+1) := by
    ext i
    simp only [s,mem_filter,mem_univ,true_and,t.1.property.pow_dvd_iff_le_factorization (hn i).ne']
    omega
  have b : s.filter (fun i => ¬ (n i).factorization p = k+1) =
      univ.filter (fun i => p^(k+2) ∣ n i) := by
    ext i
    simp only [s,mem_filter,mem_univ,true_and,t.1.property.pow_dvd_iff_le_factorization (hn i).ne']
    omega
  rw [a,b] at e
  exact e

private def size (t : Label) := t.1.val ^ (t.2+1)

private def decompose (hn : ∀ i, 0 < n i) :
    Hands n ≃+ ∀ x : Slot n, ZMod (size (label n x)) := by
  let D := fun x : Slot n => x.2.val ^ ((n x.1).factorization x.2.val)
  have eq (x : Slot n) : D x = size (label n x) := by
    unfold D
    rw [exponent n x]
    rfl
  let split : Hands n ≃+ (∀ x : Slot n, ZMod (D x)) :=
    { toFun := fun a x => ZMod.equivPi (n x.1) (hn x.1).ne' (a x.1) x.2
      invFun := fun b i => (ZMod.equivPi (n i) (hn i).ne').symm (fun p => b ⟨i,p⟩)
      left_inv := fun a => funext fun i => (ZMod.equivPi (n i) (hn i).ne').symm_apply_apply (a i)
      right_inv := fun b => funext fun x => congrFun
        ((ZMod.equivPi (n x.1) (hn x.1).ne').apply_symm_apply (fun p => b ⟨x.1,p⟩)) x.2
      map_add' := fun a b => funext fun x => congrFun
        (map_add (ZMod.equivPi (n x.1) (hn x.1).ne') (a x.1) (b x.1)) x.2 }
  exact split.trans (RingEquiv.piCongrRight fun x => ZMod.ringEquivCongr (eq x)).toAddEquiv

private lemma sufficient (hn : ∀ i, 0 < n i) (hm : ∀ j, 0 < m j)
    (same : ∀ p k : ℕ, p.Prime → count n (p^(k+1)) = count m (p^(k+1))) :
    Nonempty (Hands n ≃+ Hands m) := by
  classical
  have eq (t : Label) : Nat.card {x : Slot n // label n x = t} =
      Nat.card {x : Slot m // label m x = t} := by
    have e := exact_count n t hn
    rw [same _ (t.2+1) t.1.property,same _ t.2 t.1.property,← exact_count m t hm] at e
    exact Nat.add_right_cancel e
  let matchAt (t : Label) : {x : Slot n // label n x = t} ≃ {x : Slot m // label m x = t} :=
    Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using eq t)
  let e : Slot n ≃ Slot m := (Equiv.sigmaFiberEquiv (label n)).symm.trans
    ((Equiv.sigmaCongrRight matchAt).trans (Equiv.sigmaFiberEquiv (label m)))
  have lab (x : Slot n) : label n x = label m (e x) :=
    ((matchAt (label n x) ⟨x,rfl⟩).property).symm
  let changeSize : (∀ x : Slot n, ZMod (size (label n x))) ≃+
      (∀ x : Slot n, ZMod (size (label m (e x)))) :=
    (RingEquiv.piCongrRight (fun x => ZMod.ringEquivCongr (congrArg size (lab x)))).toAddEquiv
  let reindex := (RingEquiv.piCongrLeft (fun y => ZMod (size (label m y))) e).toAddEquiv
  exact ⟨(decompose n hn).trans (changeSize.trans (reindex.trans (decompose m hm).symm))⟩

/-- All positive prime exponents are written k+1. The index types may be
empty and the hours may include ones. -/
theorem clocks (hn : ∀ i, 0 < n i) (hm : ∀ j, 0 < m j) :
    Nonempty (Hands n ≃+ Hands m) ↔
      ∀ p k : ℕ, p.Prime → count n (p^(k+1)) = count m (p^(k+1)) :=
  ⟨fun ⟨e⟩ => necessary n m hn hm e,sufficient n m hn hm⟩

end
end Arche.Lessons.Astra.ClaimsArrowsFirst1.Clocks
