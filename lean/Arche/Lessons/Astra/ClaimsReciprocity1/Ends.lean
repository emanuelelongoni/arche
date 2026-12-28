import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsReciprocity1.Ends
noncomputable section

-- Adapt the factorial argument in Arche.Lessons.Reciprocity.TwoProblems.
private lemma divisor {x p : ℕ} (hx : 1 ≤ x) (hp : p.Prime) (hd : p ∣ 20*x^2-1) :
    p%10=1 ∨ p%10=9 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have big : 1 ≤ 20*x^2 := by have : 0 < x := hx; change 0 < _; positivity
  have odd : p ≠ 2 := by intro he; rw [he] at hd; omega
  have oo := Nat.odd_iff.mp (hp.odd_of_ne_two odd)
  have eq : 20*(x : ZMod p)^2 = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub big] at hd
    simpa using sub_eq_zero.mp hd
  have root : (10*(x : ZMod p))^2 = 5 := calc
    _ = 5*(20*(x : ZMod p)^2) := by ring
    _ = 5 := by rw [eq, mul_one]
  have square : IsSquare ((5:ℕ) : ZMod p) := ⟨10*x, by rw [←sq, root]; norm_num⟩
  have t := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by decide : 5%4=1) odd).mpr square
  have ne : p ≠ 5 := by intro h; rw [h] at hd; omega
  have test : ∀ i : ZMod 5, (i*i).val = 0 ∨ (i*i).val = 1 ∨ (i*i).val = 4 := by decide
  obtain ⟨i,hi⟩ := t
  have r := test i
  rw [← hi, ZMod.val_natCast] at r
  have nz : ¬ 5 ∣ p := fun d => ne ((Nat.dvd_prime hp).mp d |>.resolve_left (by decide)).symm
  omega

private lemma large {n p : ℕ} (hp : p.Prime) (hd : p ∣ 20*n.factorial^2-1) :
    n < p := by
  by_contra! h
  have d : p ∣ 20*n.factorial^2 :=
    dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_factorial hp.pos h) (by decide : 2 ≠ 0)) _
  have := Nat.factorial_pos n
  have big : 1 ≤ 20*n.factorial^2 := by change 0 < _; positivity
  have diff := Nat.dvd_sub d hd
  rw [Nat.sub_sub_self big] at diff
  exact hp.not_dvd_one diff

theorem factorialPrime (n : ℕ) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ∣ 20*n.factorial^2-1 ∧ p%10 = 9 := by
  let N := 20*n.factorial^2-1
  have pos := Nat.factorial_pos n
  have : 0 < n.factorial^2 := by positivity
  have big : 9 ≤ N := by unfold N; omega
  have rem : N%10 = 9 := by unfold N; omega
  by_contra! bad
  have factors : ∀ p ∈ N.primeFactorsList, p ≡ 1 [MOD 10] := by
    intro p h
    obtain ⟨hp,hd⟩ := (Nat.mem_primeFactorsList (by omega : N ≠ 0)).mp h
    exact (divisor pos hp hd).resolve_right (bad p hp (large hp hd) hd)
  have prod : ∀ l : List ℕ, (∀ p ∈ l, p ≡ 1 [MOD 10]) → l.prod ≡ 1 [MOD 10] := by
    intro l
    induction l with
    | nil => intro; rfl
    | cons a l ih =>
      intro h
      simpa using (h a (by simp)).mul (ih fun p hp => h p (by simp [hp]))
  have h := prod _ factors
  rw [Nat.prod_primeFactorsList (by omega)] at h
  change N%10 = 1 at h
  omega

theorem certificate : Set.Infinite {p : ℕ | p.Prime ∧ p%10 = 9} := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨p,hp,h,_,r⟩ := factorialPrime n
  exact ⟨p, ⟨hp,r⟩, by omega⟩

end
end Arche.Lessons.Astra.ClaimsReciprocity1.Ends
