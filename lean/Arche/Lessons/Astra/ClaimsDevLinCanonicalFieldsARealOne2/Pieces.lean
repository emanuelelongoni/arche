import Mathlib
import Arche.Lessons.Next.LinCanonical.RankCount

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalFieldsARealOne2.Pieces

open Module Polynomial
open Arche.Lessons.First.L2Annihilate.Vector
open Arche.Lessons.Next.LinCanonical.Split
open Arche.Lessons.Next.LinCanonical.RankCount

noncomputable def p : ℝ[X] := X ^ 2 + 1

lemma degree_p : p.natDegree = 2 := by
  simp [p]

lemma irred : Irreducible p := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [degree_p]; decide
  · intro x hx
    simp [p, IsRoot] at hx
    nlinarith [sq_nonneg x]

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem real_pieces (T : End ℝ V) (hd : finrank ℝ V = 10)
    (hz : (T ^ 2 + 1) ^ 3 = 0)
    (hr : finrank ℝ (LinearMap.range (T ^ 2 + 1)) = 6)
    (hs : finrank ℝ (LinearMap.range ((T ^ 2 + 1) ^ 2)) = 2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → V) (f : ι → ℝ[X])
    (hV : DirectSum.IsInternal fun i => cyc T (u i))
    (hf : ∀ i, VectorMinimal T (u i) (f i)) :
    Nat.card {i // f i = p} = 0 ∧ Nat.card {i // f i = p^2} = 1 ∧
    Nat.card {i // f i = p^3} = 1 ∧
    Nat.card {i // p ∣ f i} = 2 ∧ Nat.card {i // p^2 ∣ f i} = 2 ∧
    Nat.card {i // p^3 ∣ f i} = 1 := by
  classical
  have hp : p.Monic := by simpa [p] using monic_X_pow_add_C (1 : ℝ) (n := 2) (by decide)
  have he : aeval T p = T^2 + 1 := by simp [p]
  have form (i : ι) : ∃ a ≤ 3, f i = p^a := by
    have hdvd : f i ∣ p^3 := (kills_iff (hf i) _).mp (by rw [map_pow, he, hz]; simp)
    obtain ⟨a,ha,h⟩ := (dvd_prime_pow irred.prime 3).mp hdvd
    exact ⟨a,ha,eq_of_monic_of_associated (hf i).1 (hp.pow a) h⟩
  let n := fun e : ℕ => Nat.card {i // p^e ∣ f i}
  have diff (e : ℕ) : n e = n (e+1) + Nat.card {i // f i = p^e} := by
    dsimp [n]
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have eq (i : ι) : p^e ∣ f i ↔ p^(e+1) ∣ f i ∨ f i = p^e := by
      obtain ⟨a,_,ha⟩ := form i
      rw [ha, pow_dvd_pow_iff irred.ne_zero irred.not_isUnit,
        pow_dvd_pow_iff irred.ne_zero irred.not_isUnit]
      constructor
      · intro h
        rcases h.eq_or_lt with rfl | ht
        · exact Or.inr rfl
        · exact Or.inl ht
      · rintro (h | h)
        · omega
        · exact (pow_dvd_pow_iff irred.ne_zero irred.not_isUnit).mp (dvd_of_eq h.symm)
    rw [show Finset.univ.filter (fun i => p^e ∣ f i) =
        Finset.univ.filter (fun i => p^(e+1) ∣ f i) ∪
        Finset.univ.filter (fun i => f i = p^e) by ext; simp [eq]]
    apply Finset.card_union_of_disjoint
    rw [Finset.disjoint_left]
    intro i hi hj
    have h := (Finset.mem_filter.mp hi).2
    rw [(Finset.mem_filter.mp hj).2, pow_dvd_pow_iff irred.ne_zero irred.not_isUnit] at h
    omega
  have r1 := count hV hf irred (e := 1) (by decide)
  have r2 := count hV hf irred (e := 2) (by decide)
  have r3 := count hV hf irred (e := 3) (by decide)
  have r4 := count hV hf irred (e := 4) (by decide)
  have h4 : (T^2+1)^4 = 0 := by rw [show 4 = 3+1 by decide, pow_succ, hz, zero_mul]
  rw [he] at r1 r2 r3 r4
  simp only [degree_p, Nat.reduceSub] at r1 r2 r3 r4
  rw [pow_zero, pow_one, pow_one, hr] at r1
  rw [pow_one, hr, hs] at r2
  rw [hs, hz] at r3
  rw [hz,h4] at r4
  have hone : LinearMap.range (1 : End ℝ V) = ⊤ := LinearMap.range_id
  rw [hone,finrank_top,hd] at r1
  have hzero : finrank ℝ (LinearMap.range (0 : End ℝ V)) = 0 := by simp
  rw [hzero] at r3
  rw [hzero] at r4
  have d1 := diff 1
  have d2 := diff 2
  have d3 := diff 3
  simp only [n, Nat.reduceAdd, pow_one] at d1 d2 d3
  omega

/-- A decomposition of the kind in the question exists for each such operator. -/
theorem exists_pieces (T : End ℝ V) (hd : finrank ℝ V = 10)
    (hz : (T ^ 2 + 1)^3 = 0) :
    ∃ (k : ℕ) (u : Fin (k+1) → V) (f : Fin (k+1) → ℝ[X]),
      (DirectSum.IsInternal fun i => cyc T (u i)) ∧
      (∀ i, VectorMinimal T (u i) (f i)) ∧
      ∀ i, f i = p ∨ f i = p^2 ∨ f i = p^3 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨k,u,f,h⟩ := pieces T
  refine ⟨k,u,f,h.internal,h.minimal, fun i => ?_⟩
  have hp : p.Monic := by simpa [p] using monic_X_pow_add_C (1 : ℝ) (n := 2) (by decide)
  have hdvd : f i ∣ p^3 := (kills_iff (h.minimal i) _).mp (by simp [p, hz])
  obtain ⟨a,ha,hass⟩ := (dvd_prime_pow irred.prime 3).mp hdvd
  have he := eq_of_monic_of_associated (h.minimal i).1 (hp.pow a) hass
  interval_cases a
  · rw [pow_zero] at he
    have h0 := h.chain 0 i (Fin.zero_le _)
    rw [he] at h0
    exact (h.first (eq_of_monic_of_associated (h.minimal 0).1 monic_one
      (associated_one_iff_isUnit.mpr (isUnit_of_dvd_one h0)))).elim
  · exact Or.inl (by simpa using he)
  · exact Or.inr (Or.inl he)
  · exact Or.inr (Or.inr he)

end Arche.Lessons.Astra.ClaimsDevLinCanonicalFieldsARealOne2.Pieces
