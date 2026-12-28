import Arche.Lessons.CharPoly.Companion

namespace Arche.Lessons.Astra.ClaimsLinCharpolyCayleyHamilton2.Stairs

open Polynomial Matrix

variable {K : Type*} [Field K] {n : ℕ}

def factors (T : Matrix (Fin n) (Fin n) K) (i : ℕ) (hi : i ≤ n) :=
  (List.ofFn fun j : Fin i =>
    T - T (j.castLE hi) (j.castLE hi) • (1 : Matrix (Fin n) (Fin n) K)).prod

/-- The factor on the right kills the last potentially nonzero coordinate. -/
theorem first (T : Matrix (Fin n) (Fin n) K) (h : T.IsUpperTriangular)
    (i : ℕ) (hi : i ≤ n) (v : Fin n → K) (hv : ∀ j : Fin n, i ≤ j.val → v j = 0) :
    factors T i hi *ᵥ v = 0 := by
  induction i generalizing v with
  | zero =>
    have e : v = 0 := funext fun j => hv j (Nat.zero_le _)
    rw [e,mulVec_zero]
  | succ i ih =>
    let k : Fin n := ⟨i,hi⟩
    unfold factors
    rw [List.ofFn_succ',List.concat_eq_append,List.prod_append,List.prod_singleton,
      ← mulVec_mulVec]
    apply ih (Nat.le_of_succ_le hi)
    intro j hj
    change ((T - T k k • (1 : Matrix (Fin n) (Fin n) K)) *ᵥ v) j = 0
    rw [mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : i < l.val
    · rw [hv l hl,mul_zero]
    by_cases lt : l < j
    · simp [h lt,Ne.symm (ne_of_lt lt)]
    have jl : j = k := Fin.ext (by dsimp [k]; omega)
    have ll : l = k := Fin.ext (by dsimp [k]; omega)
    simp [jl,ll]

theorem stairs (T : Matrix (Fin n) (Fin n) K) (h : T.IsUpperTriangular)
    (i : ℕ) (hi : i ≤ n) (j : Fin n) (hj : j.val < i) :
    factors T i hi *ᵥ Pi.single j 1 = 0 := by
  apply first T h
  intro l hl
  exact Pi.single_eq_of_ne (show l ≠ j by omega) _

/-- The cyclic-block proof of Cayley–Hamilton gives an annihilator. A nonzero
remainder would give a shorter monic relation for the same vector. -/
theorem ownEquation (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K) (hv : v ≠ 0)
    (f : K[X]) (hf : f.Monic) (kill : aeval A f *ᵥ v = 0)
    (least : ∀ g : K[X], g.Monic → aeval A g *ᵥ v = 0 → f.natDegree ≤ g.natDegree) :
    f ∣ A.charpoly := by
  have ne : f ≠ 1 := by rintro rfl; simp [hv] at kill
  rw [← modByMonic_eq_zero_iff_dvd hf]
  by_contra hn
  let r := A.charpoly %ₘ f
  have rem : aeval A r *ᵥ v = 0 := by
    unfold r
    rw [modByMonic_eq_sub_mul_div, mul_comm, map_sub, map_mul, sub_mulVec,
      ← mulVec_mulVec, kill, mulVec_zero, Arche.Lessons.CharPoly.Companion.byCyclic,
      zero_mulVec, sub_zero]
  have low := least _ (monic_mul_leadingCoeff_inv hn) (by
    rw [mul_comm, map_mul, ← mulVec_mulVec, rem, mulVec_zero])
  rw [natDegree_mul_leadingCoeff_inv _ hn] at low
  exact (natDegree_modByMonic_lt _ hf ne).not_ge low

end Arche.Lessons.Astra.ClaimsLinCharpolyCayleyHamilton2.Stairs
