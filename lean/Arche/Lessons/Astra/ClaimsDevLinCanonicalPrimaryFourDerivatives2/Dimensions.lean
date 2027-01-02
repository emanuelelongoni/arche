import Arche.Lessons.Operator.Coprime

open Polynomial Module LinearMap
open Arche.Lessons.Operator.Coprime
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalPrimaryFourDerivatives2.Dimensions

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

lemma cp {c : ℝ} {q : ℝ[X]} (h : eval c q ≠ 0) : IsCoprime (X - C c) q :=
  (irreducible_X_sub_C c).coprime_iff_not_dvd.mpr (fun e => h (dvd_iff_isRoot.mp e))

lemma linearPiece (T : End ℝ V) (c : ℝ) (r : ℕ) (q : ℝ[X])
    (ch : T.charpoly = q * (X - C c)^r) (hq : q.eval c ≠ 0) :
    finrank ℝ (piece T ((X - C c)^r)) = r := by
  have eq : piece T ((X - C c)^r) = T.maxGenEigenspace c := by
    apply le_antisymm
    · simpa [piece, Module.End.genEigenspace_nat, Algebra.algebraMap_eq_smul_one] using
        T.genEigenspace_le_maximal c r
    rw [T.maxGenEigenspace_eq_genEigenspace_finrank c, Module.End.genEigenspace_nat]
    intro x hx
    have hk : x ∈ piece T ((X - C c)^(finrank ℝ V)) := by
      simpa [piece, Algebra.algebraMap_eq_smul_one] using hx
    obtain ⟨a,b,e⟩ := (show IsCoprime ((X - C c)^(finrank ℝ V)) q from (cp hq).pow_left)
    have bx : aeval T (b*q) x = x := by
      have ee := congrArg (fun p : ℝ[X] => aeval T p x) e
      rw [map_add, LinearMap.add_apply, map_mul, mul_apply_eq_comp, mem_ker.mp hk, map_zero, zero_add,
        map_one, one_apply_eq_self] at ee
      exact ee
    have bb := congrArg (aeval T ((X - C c)^r)) bx
    rw [← mul_apply_eq_comp, ← map_mul, show (X - C c)^r * (b*q) = b*T.charpoly by rw [ch]; ring,
      map_mul, T.aeval_self_charpoly, mul_zero, LinearMap.zero_apply] at bb
    exact bb.symm
  rw [eq, LinearMap.finrank_maxGenEigenspace_eq, ch,
    rootMultiplicity_mul_X_sub_C_pow (show q ≠ 0 from fun e => hq (by simp [e])),
    rootMultiplicity_eq_zero (show ¬ q.IsRoot c from hq), zero_add]

lemma dims (T : End ℝ V) {p q : ℝ[X]} (hc : IsCoprime p q) :
    finrank ℝ (piece T (p*q)) = finrank ℝ (piece T p) + finrank ℝ (piece T q) := by
  obtain ⟨hs,hd,-⟩ := splitTwo T hc
  have a := (piece T p).finrank_sup_add_finrank_inf_eq (piece T q)
  rw [hd.eq_bot, finrank_bot, add_zero, ← hs] at a
  exact a

theorem how_large (T : End ℝ V) (dim : finrank ℝ V = 9)
    (ch : T.charpoly = (X - 1)^2 * (X + 2)^3 * (X^2 + 1)^2) :
    finrank ℝ (ker ((T - 1)^2)) = 2 ∧ finrank ℝ (ker ((T + 2)^3)) = 3 ∧
    finrank ℝ (ker ((T^2 + 1)^2)) = 4 := by
  let A : ℝ[X] := (X - C 1)^2
  let B : ℝ[X] := (X - C (-2))^3
  let D : ℝ[X] := (X^2 + 1)^2
  have h : T.charpoly = A*B*D := by simpa [A,B,D,map_ofNat] using ch
  have hA : finrank ℝ (piece T A) = 2 :=
    linearPiece T 1 2 (B*D) (by rw [h]; unfold A; ring) (by norm_num [B,D])
  have hB : finrank ℝ (piece T B) = 3 :=
    linearPiece T (-2) 3 (A*D) (by rw [h]; unfold B; ring) (by norm_num [A,D])
  have hAB : IsCoprime A B := (cp (c:=1) (q:=X - C (-2)) (by norm_num)).pow
  have hD : IsCoprime (A*B) D :=
    IsCoprime.mul_left ((cp (c:=1) (q:=D) (by norm_num [D])).pow_left)
      ((cp (c:=-2) (q:=D) (by norm_num [D])).pow_left)
  have tot : finrank ℝ (piece T (A*B*D)) = 9 := by
    rw [← h, piece, T.aeval_self_charpoly, ker_zero, finrank_top, dim]
  rw [dims T hD, dims T hAB, hA, hB] at tot
  have dd : finrank ℝ (piece T D) = 4 := by omega
  have eA : aeval T A = (T - 1)^2 := by simp [A]
  have eB : aeval T B = (T + 2)^3 := by simp [B,map_ofNat]
  have eD : aeval T D = (T^2 + 1)^2 := by simp [D]
  rw [← eA, ← eB, ← eD]
  exact ⟨hA,hB,dd⟩

end Arche.Lessons.Astra.ClaimsDevLinCanonicalPrimaryFourDerivatives2.Dimensions
