import Mathlib

namespace Arche.NilVariables
noncomputable section

-- Coordinate i represents the variable numbered i + 1.
abbrev A := MvPolynomial ℕ ℝ

def J : Ideal A := Ideal.span (Set.range fun i : ℕ => MvPolynomial.X i ^ (i+1))

def y (i : ℕ) : A ⧸ J := Ideal.Quotient.mk J (MvPolynomial.X i)
def I : Ideal (A ⧸ J) := Ideal.span (Set.range fun i => y (i+1))

theorem relation (i : ℕ) : y i ^ (i+1) = 0 := by
  rw [y, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_range_self i)

theorem each (x : A ⧸ J) (hx : x ∈ I) : ∃ n : ℕ, 0 < n ∧ x ^ n = 0 := by
  unfold I Ideal.span at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    exact ⟨i+2, by omega, relation _⟩
  | zero => exact ⟨1,by decide,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨m,hm,ea⟩ := ha
    obtain ⟨n,hn,eb⟩ := hb
    exact ⟨m+n-1, by omega, (Commute.all a b).add_pow_add_eq_zero_of_pow_eq_zero ea eb⟩
  | smul a b _ ih =>
    obtain ⟨n,hn,e⟩ := ih
    exact ⟨n,hn, by rw [smul_eq_mul, mul_pow, e, mul_zero]⟩

open Polynomial

theorem survives (n : ℕ) : y n ^ n ≠ 0 := by
  let f : A →+* ℝ[X] :=
    MvPolynomial.eval₂Hom C (fun i => if i = n then X else 0)
  let L : Ideal ℝ[X] := Ideal.span {X ^ (n+1)}
  have sub : J ≤ L.comap f := by
    refine Ideal.span_le.mpr ?_
    rintro z ⟨i,rfl⟩
    change f (MvPolynomial.X i ^ (i+1)) ∈ L
    rw [map_pow, show f (MvPolynomial.X i) = (if i = n then X else 0) from
      MvPolynomial.eval₂Hom_X' _ _ i]
    split
    · subst i
      exact Ideal.subset_span rfl
    · simp
  rw [Ne, y, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  intro e
  have a : f (MvPolynomial.X n ^ n) ∈ L := sub e
  have fx : f (MvPolynomial.X n) = X := by simp [f]
  rw [map_pow,fx] at a
  have bad := X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp a) n (by omega)
  simp at bad

theorem outside : (1 : A ⧸ J) ≠ 0 ∧ (1 : A ⧸ J) ∉ I := by
  have ne : (1 : A ⧸ J) ≠ 0 := by
    intro eq
    exact survives 1 (by rw [pow_one, ← mul_one (y 1), eq, mul_zero])
  refine ⟨ne, fun h => ?_⟩
  obtain ⟨n,_,e⟩ := each _ h
  exact ne (by simpa using e)

theorem sharp :
    (y 1 + y 2) ^ 3 = 3 * y 1 * y 2 ^ 2 ∧ 3 * y 1 * y 2 ^ 2 ≠ 0 := by
  constructor
  · have h : y 1 ^ 2 = 0 := relation 1
    have g : y 2 ^ 3 = 0 := relation 2
    calc
      _ = y 1 ^ 2 * (y 1 + 3 * y 2) + 3 * y 1 * y 2 ^ 2 + y 2 ^ 3 := by ring
      _ = _ := by rw [h, g, zero_mul, zero_add, add_zero]
  let d : ℕ →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 2
  have vanish (p : A) (hp : p ∈ J) : ∀ q : A, (p * q).coeff d = 0 := by
    unfold J Ideal.span at hp
    induction hp using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      have ne : ¬ Finsupp.single i (i+1) ≤ d := by
        intro e
        have h := e i
        by_cases h1 : i = 1
        · subst i
          simp [d] at h
        by_cases h2 : i = 2
        · subst i
          simp [d] at h
        simp [d, Ne.symm h1, Ne.symm h2] at h
      intro q
      dsimp only
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul', ite_eq_right ne]
    | zero => simp
    | add a b _ _ ha hb =>
      intro q
      simp [add_mul, ha, hb]
    | smul a b _ h =>
      intro q
      rw [smul_eq_mul, mul_comm a b, mul_assoc]
      exact h _
  let p := (MvPolynomial.monomial d (3 : ℝ) : A)
  have ep : Ideal.Quotient.mk J p = 3 * y 1 * y 2 ^ 2 := by
    have he : p = MvPolynomial.C (3 : ℝ) * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 := by
      dsimp [p,d]
      rw [MvPolynomial.monomial_add_single, ← MvPolynomial.C_mul_X_pow_eq_monomial, pow_one]
    rw [he, map_mul, map_mul, map_pow, map_ofNat, map_ofNat]
    rfl
  rw [← ep, Ne, Ideal.Quotient.eq_zero_iff_mem]
  intro hp
  have eq := vanish p hp 1
  simp [p] at eq

theorem exercise :
    (∀ x ∈ I, ∃ n : ℕ, 0 < n ∧ x ^ n = 0) ∧
    (∀ n : ℕ, 0 < n → y n ∈ I ∧ y n ^ n ≠ 0 ∧ I ^ n ≠ ⊥) ∧
    y 1 ^ 2 = 0 ∧ y 2 ^ 2 ≠ 0 ∧ (y 1 + y 2) ^ 4 = 0 ∧
    ((y 1 + y 2) ^ 3 = 3 * y 1 * y 2 ^ 2 ∧ 3 * y 1 * y 2 ^ 2 ≠ 0) := by
  refine ⟨each, ?_, relation 1, survives 2, ?_, sharp⟩
  case refine_2 =>
    exact (Commute.all _ _).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero (relation 1) (relation 2) (by decide)
  intro n hn
  have yn : y n ∈ I := Ideal.subset_span ⟨n-1, by dsimp; rw [Nat.sub_add_cancel hn]⟩
  refine ⟨yn,survives n,fun h => ?_⟩
  have mem := Ideal.pow_mem_pow yn n
  rw [h] at mem
  exact survives n mem

end
end Arche.NilVariables
