import Mathlib
namespace Arche.Lessons.EllipticCurves.Mordell
open Polynomial

lemma integralRoot {a b : ℤ} {x : ℚ} (h : x^3+a*x+b=0) :
    ∃ n : ℤ, (n : ℚ) = x := by
  have mon : (X^3+(C a*X+C b)).Monic := by
    apply monic_X_pow_add
    exact lt_of_le_of_lt (degree_add_le _ _) (max_lt
      (lt_of_le_of_lt (degree_C_mul_X_le _) (by norm_num))
      (lt_of_le_of_lt degree_C_le (by norm_num)))
  obtain ⟨n,hn⟩ := isInteger_of_is_root_of_monic mon
    (show aeval x (X^3+(C a*X+C b)) = 0 by simpa [← add_assoc] using h)
  exact ⟨n,by simpa using hn⟩

/-- nt.elliptic.mordell.proof, the integral split model required for descent. -/
theorem splitModel {a b : ℤ} {x y z : ℚ}
    (hx : x^3+a*x+b=0) (hy : y^3+a*y+b=0) (hz : z^3+a*z+b=0)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ i j k : ℤ, (i:ℚ)=x ∧ (j:ℚ)=y ∧ (k:ℚ)=z ∧ i+j+k=0 ∧
      ∀ t : ℚ, t^3+a*t+b=(t-i)*(t-j)*(t-k) := by
  obtain ⟨i,rfl⟩ := integralRoot hx
  obtain ⟨j,rfl⟩ := integralRoot hy
  obtain ⟨k,rfl⟩ := integralRoot hz
  have d : (i:ℚ)^2+i*j+(j:ℚ)^2+a=0 := by
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr xy)
    linear_combination hx - hy
  have fac (t : ℚ) : t^3+a*t+b=(t-i)*(t-j)*(t+i+j) := by
    linear_combination hx + (t-i)*d
  rw [fac] at hz
  have sum := (mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr xz.symm) (sub_ne_zero.mpr yz.symm))
  refine ⟨i,j,k,rfl,rfl,rfl,?_,fun t => ?_⟩
  · exact_mod_cast (show (i:ℚ)+j+k=0 by linear_combination sum)
  · rw [fac]
    linear_combination (t-i)*(t-j)*sum

/-- nt.elliptic.mordell.proof, arithmetic of one height comparison. -/
theorem halfBound (u v w C : ℝ) (hd : 4*v ≤ w+C) (ht : w ≤ 2*u+C) :
    v ≤ u/2+C/2 := by linarith

/-- nt.elliptic.mordell.proof, a natural number counting the remaining half units. -/
theorem decrease (u v c : ℝ) (large : 2*c+1 < u) (step : v ≤ u/2+c) :
    v < u-1/2 ∧ ⌈2*(v-(2*c+1))⌉₊ < ⌈2*(u-(2*c+1))⌉₊ := by
  have drop : v < u-1/2 := by linarith
  refine ⟨drop,?_⟩
  let n := ⌈2*(u-(2*c+1))⌉₊
  have bound : 2*(u-(2*c+1)) ≤ (n:ℝ) := Nat.le_ceil _
  have hn : 1 ≤ n := Nat.ceil_pos.mpr (by linarith)
  have next : ⌈2*(v-(2*c+1))⌉₊ ≤ n-1 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub hn, Nat.cast_one]
    linarith
  change _ < n
  omega

variable {A : Type*} [AddCommGroup A]

/-- nt.elliptic.mordell.proof, reversing a finite chain of doublings and translations. -/
theorem backtrack (S : Set A) (P : ℕ → A) (n : ℕ)
    (last : P n ∈ S) (links : ∀ i < n, P i - 2 • P (i+1) ∈ S) :
    P 0 ∈ AddSubgroup.closure S := by
  induction n generalizing P with
  | zero => exact AddSubgroup.subset_closure last
  | succ n ih =>
    have tail := ih (fun i => P (i+1)) last (fun i hi => links (i+1) (by omega))
    have double : 2 • P 1 ∈ AddSubgroup.closure S :=
      (AddSubgroup.closure S).nsmul_mem tail 2
    have first := AddSubgroup.subset_closure (links 0 (Nat.succ_pos n))
    simpa using (AddSubgroup.closure S).add_mem first double

/-- nt.elliptic.mordell.proof, step 2 in contrapositive form. If generation fails,
a counterexample of least remaining descent length cannot have a smaller half
after translation by a representative. -/
theorem obstruction (Q : Set A) (h : A → ℝ) (c : ℝ)
    (failure : AddSubgroup.closure (Q ∪ {P | h P ≤ 2*c+1}) ≠ ⊤) :
    ∃ P : A, 2*c+1 < h P ∧ ∀ R : A, P - 2 • R ∈ Q → h P/2+c < h R := by
  classical
  let G := AddSubgroup.closure (Q ∪ {P | h P ≤ 2*c+1})
  let length (P : A) := ⌈2*(h P-(2*c+1))⌉₊
  have bad : ∃ n : ℕ, ∃ P : A, P ∉ G ∧ length P = n := by
    by_contra! hgood
    apply failure
    apply top_unique
    intro P _
    exact by_contradiction fun hp => hgood (length P) P hp rfl
  obtain ⟨P,hP,hmin⟩ := Nat.find_spec bad
  have large : 2*c+1 < h P := by
    by_contra! small
    exact hP (AddSubgroup.subset_closure (Or.inr small))
  refine ⟨P,large,?_⟩
  intro R rep
  by_contra! small
  have less : length R < Nat.find bad := hmin ▸ (decrease _ _ _ large small).2
  have mem : R ∈ G := by
    by_contra hr
    exact (Nat.find_min bad less) ⟨R,hr,rfl⟩
  have q : P - 2 • R ∈ G := AddSubgroup.subset_closure (Or.inl rep)
  exact hP (by simpa using G.add_mem q (G.nsmul_mem mem 2))

end Arche.Lessons.EllipticCurves.Mordell
