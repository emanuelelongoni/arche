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

theorem exercise :
    (∀ x ∈ I, ∃ n : ℕ, 0 < n ∧ x ^ n = 0) ∧
    (∀ n : ℕ, 0 < n → y n ∈ I ∧ y n ^ n ≠ 0 ∧ I ^ n ≠ ⊥) ∧
    y 1 ^ 2 = 0 ∧ y 2 ^ 2 ≠ 0 ∧ (y 1 + y 2) ^ 4 = 0 := by
  refine ⟨each, ?_, relation 1, survives 2, ?_⟩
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
