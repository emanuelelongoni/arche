import Mathlib
import Arche.Lessons.Partitions.TripleProduct

/-! Auxiliary lemmas on power series for the certificates on the identities of Rogers and
Ramanujan: equality through a given degree, the reciprocals `1/(q)_n`, and the Gaussian
polynomials as approximations of these reciprocals. -/

namespace Arche.Lessons.QSeries.Series
open Finset PowerSeries
open Arche.Lessons.Partitions.Gaussian Arche.Lessons.Partitions.TripleProduct
noncomputable section

variable {K : Type} [Field K]

/-- Power series are read through degree `d-1`. -/
def cut (d : ℕ) : K⟦X⟧ →+* K⟦X⟧ ⧸ Ideal.span ({(X : K⟦X⟧)^d} : Set K⟦X⟧) := Ideal.Quotient.mk _

lemma cut_iff (d : ℕ) (a b : K⟦X⟧) : cut d a = cut d b ↔ X^d ∣ a-b := by
  rw [cut, Ideal.Quotient.eq, Ideal.mem_span_singleton]

lemma cut_X (d n : ℕ) (h : d ≤ n) : cut d (X : K⟦X⟧) ^ n = 0 := by
  rw [← map_pow, ← map_zero (cut d), cut_iff, sub_zero]
  exact pow_dvd_pow _ h

lemma cut_coeff {d : ℕ} {a b : K⟦X⟧} (h : cut d a = cut d b) {j : ℕ} (hj : j < d) :
    coeff j a = coeff j b := by
  have := X_pow_dvd_iff.mp ((cut_iff ..).mp h) j hj
  rwa [map_sub, sub_eq_zero] at this

lemma cut_ext {a b : K⟦X⟧} (h : ∀ d, cut d a = cut d b) : a = b := by
  ext j
  exact cut_coeff (h (j+1)) (Nat.lt_succ_self j)

/-- `1/(q)_n` with `q` the variable. -/
def e (n : ℕ) : K⟦X⟧ := (euler X n)⁻¹

lemma constant (n : ℕ) : constantCoeff (euler (X : K⟦X⟧) n) = 1 := by
  simp [euler, map_prod]

lemma e_mul (n : ℕ) : e n * euler (X : K⟦X⟧) n = 1 :=
  PowerSeries.inv_mul_cancel _ (by rw [constant]; exact one_ne_zero)

lemma mul_e (n : ℕ) : euler (X : K⟦X⟧) n * e n = 1 := by rw [mul_comm, e_mul]

/-- The formula with factorials: `(q)_k (q)_w` times the Gaussian polynomial is `(q)_{k+w}`. -/
lemma gauss {R : Type} [CommRing R] (q : R) (k w : ℕ) :
    G q k w * euler q k * euler q w = euler q (k+w) := by
  simp only [euler_fac, pow_add, ← factorial q k w]
  ring

lemma gauss_e (k w : ℕ) : G (X : K⟦X⟧) k w = euler X (k+w) * (e k * e w) := by
  rw [← gauss]
  linear_combination (-(G (X : K⟦X⟧) k w)) * (mul_e (K := K) k) * (euler X w * e w)
    - G (X : K⟦X⟧) k w * mul_e (K := K) w

/-- Through degree `w` the partitions with at most `k` parts, all at most `w`, are all
partitions with at most `k` parts. They are counted by `1/(q)_k`. -/
lemma manyColumns (k w : ℕ) : cut w (G (X : K⟦X⟧) k w) = cut w (e k) := by
  have h : euler (X : K⟦X⟧) (w+k) * e w = ∏ i ∈ range k, (1-X^(w+i+1)) := by
    rw [euler, prod_range_add, ← euler, mul_right_comm, mul_e, one_mul]
  have one : cut w (∏ i ∈ range k, (1-(X : K⟦X⟧)^(w+i+1))) = 1 := by
    rw [map_prod]
    apply prod_eq_one
    intro i _
    rw [map_sub, map_one, map_pow, cut_X _ _ (by omega), sub_zero]
  rw [gauss_e, add_comm, mul_comm (e k), ← mul_assoc, h, map_mul, one, one_mul]

/-- The same for partitions into parts of size at most `w`, with a bound `k` for their number. -/
lemma manyRows (k w : ℕ) : cut k (G (X : K⟦X⟧) k w) = cut k (e w) := by
  rw [gauss_e, mul_comm (e k), add_comm, ← gauss_e, manyColumns]

/-- `1/(q)_n` does not change any more through degree `d-1` when `n ≥ d`. -/
lemma e_stable (d n : ℕ) (h : d ≤ n) : cut d (e n : K⟦X⟧) = cut d (e d) := by
  have E (m : ℕ) : cut d (euler (X : K⟦X⟧) m) = euler (cut d (X : K⟦X⟧)) m := by
    simp only [euler, map_prod, map_sub, map_one, map_pow]
  have z : cut d (X : K⟦X⟧) ^ d = 0 := cut_X d d le_rfl
  have s : cut d (euler (X : K⟦X⟧) n) = cut d (euler X d) := by
    rw [E, E]
    exact stable _ z n h
  calc
    _ = cut d (e n) * cut d (euler X d * e d) := by rw [mul_e, map_one, mul_one]
    _ = cut d (e n * euler X n) * cut d (e d) := by rw [map_mul, map_mul, s]; ring
    _ = _ := by rw [e_mul, map_one, one_mul]

end
end Arche.Lessons.QSeries.Series
