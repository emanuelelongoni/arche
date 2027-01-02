import Mathlib

namespace Arche.Lessons.Astra.ClaimsRamsey1.Last

def Regular {n : ℕ} (a : Fin n → ℤ) :=
  ∀ c : ℕ, 0 < c → ∀ f : ℕ → Fin c, ∃ x : Fin n → ℕ,
    (∀ i, 0 < x i) ∧ (∀ i j, f (x i) = f (x j)) ∧ ∑ i, a i * (x i : ℤ) = 0

/-- Discard terminal zeros in base p, then read the units digit. -/
def digit (p : ℕ) (hp : p.Prime) (x : ℕ) : Fin p :=
  if _h : 0 < x ∧ p ∣ x then digit p hp (x/p)
  else ⟨x%p, Nat.mod_lt x hp.pos⟩
termination_by x
decreasing_by exact Nat.div_lt_self _h.1 hp.one_lt

lemma nonzero (p : ℕ) (hp : p.Prime) (x : ℕ) (hx : 0 < x) :
    0 < (digit p hp x).val := by
  rw [digit]
  split
  · rename_i h
    exact nonzero p hp _ (Nat.div_pos (Nat.le_of_dvd hx h.2) hp.pos)
  · rename_i h
    exact Nat.pos_of_ne_zero (fun e => h ⟨hx,Nat.dvd_of_mod_eq_zero e⟩)
termination_by x
decreasing_by exact Nat.div_lt_self hx hp.one_lt

private lemma reduce {n p : ℕ} (hp : p.Prime) (j : Fin n) (a : Fin n → ℤ)
    (x : Fin n → ℕ) (pos : ∀ i, 0 < x i)
    (mono : ∀ i k, digit p hp (x i) = digit p hp (x k))
    (eqn : ∑ i, a i * (x i : ℤ) = 0) :
    ∃ s : Finset (Fin n), s.Nonempty ∧ (p : ℤ) ∣ ∑ i ∈ s, a i := by
  by_cases all : ∀ i, p ∣ x i
  · let y := fun i => x i / p
    have div (i) : digit p hp (x i) = digit p hp (y i) := by
      rw [digit, dite_eq_left ⟨pos i,all i⟩]
    have eqy : ∑ i, a i * (y i : ℤ) = 0 := by
      apply mul_right_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
      rw [zero_mul, Finset.sum_mul, ← eqn]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel (all i)]
    exact reduce hp j a y (fun i => Nat.div_pos (Nat.le_of_dvd (pos i) (all i)) hp.pos)
      (fun i k => by rw [← div, ← div, mono]) eqy
  push Not at all
  obtain ⟨k,hk⟩ := all
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨Finset.univ.filter (fun i => ¬ p ∣ x i), ⟨k, by simp [hk]⟩, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have nz : (x k : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  apply mul_right_cancel₀ nz
  rw [zero_mul, Int.cast_sum, Finset.sum_mul, Finset.sum_filter]
  have hz := congrArg (fun t : ℤ => (t : ZMod p)) eqn
  push_cast at hz
  refine Eq.trans (Finset.sum_congr rfl ?_) hz
  intro i _
  by_cases hi : p ∣ x i
  · simp [hi, (ZMod.natCast_eq_zero_iff _ _).mpr hi]
  · have d := congrArg Fin.val (mono i k)
    rw [digit, dite_eq_right (by simp [hi]), digit, dite_eq_right (by simp [hk])] at d
    have e : (x i : ZMod p) = (x k : ZMod p) := by
      change x i % p = x k % p at d
      rw [← ZMod.natCast_mod (x i), d, ZMod.natCast_mod]
    simp [hi,e]
termination_by x j
decreasing_by exact Nat.div_lt_self (pos j) hp.one_lt

theorem necessary {n : ℕ} (hn : 0 < n) (a : Fin n → ℤ) (h : Regular a) :
    ∃ s : Finset (Fin n), s.Nonempty ∧ ∑ i ∈ s, a i = 0 := by
  obtain ⟨p,large,hp⟩ := Nat.exists_infinite_primes ((∑ i, |a i|).toNat + 1)
  obtain ⟨x,pos,mono,eqn⟩ := h p hp.pos (digit p hp)
  obtain ⟨s,ne,dvd⟩ := reduce hp ⟨0,hn⟩ a x pos mono eqn
  refine ⟨s,ne,Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd ?_⟩
  have bound : |∑ i ∈ s, a i| ≤ ∑ i, |a i| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity))
  rw [Int.natAbs_natCast]
  rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs]
  omega

theorem three_z (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : digit 5 (by decide) x = digit 5 (by decide) y)
    (hyz : digit 5 (by decide) y = digit 5 (by decide) z) : x + y ≠ 3*z := by
  intro e
  let a : Fin 3 → ℤ := ![1,1,-3]
  let w : Fin 3 → ℕ := ![x,y,z]
  have pos : ∀ i, 0 < w i := by intro i; fin_cases i <;> simp [w,hx,hy,hz]
  have mono : ∀ i j, digit 5 (by decide) (w i) = digit 5 (by decide) (w j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [w,hxy,hyz]
  have eqn : ∑ i, a i * (w i : ℤ) = 0 := by simp [a,w,Fin.sum_univ_succ]; omega
  obtain ⟨s,hs,hd⟩ := reduce (p := 5) (by decide) 0 a w pos mono eqn
  have no : ∀ t : Finset (Fin 3), t.Nonempty → ¬ (5 : ℤ) ∣ ∑ i ∈ t, a i := by
    unfold a
    decide
  exact no s hs hd

end Arche.Lessons.Astra.ClaimsRamsey1.Last
