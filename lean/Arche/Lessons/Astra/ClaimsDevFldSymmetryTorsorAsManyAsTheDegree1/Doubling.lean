import Arche.Lessons.Astra.ClaimsDevFldSymmetryTorsorAsManyAsTheDegree1.Angles
import Arche.Lessons.Astra.ClaimsDevFldSymmetryTorsorAsManyAsTheDegree1.Indices
import Arche.Lessons.Astra.ClaimsDevFldSymmetryTorsorAsManyAsTheDegree1.Conjugates

namespace Arche.Lessons.Astra.ClaimsDevFldSymmetryTorsorAsManyAsTheDegree1.Doubling
open Angles Polynomial IntermediateField
open Arche.Developments.AsManyAsDegree.Claim5 (turn)
open Arche.Developments.AsManyAsDegree.Claim1 (exists_aut)

theorem certificate (n : ℕ) (hn : 3 ≤ n) :
    let a := value n 1
    let g := AdjoinSimple.gen ℚ a
    (∀ z : ℂ, aeval z (minpoly ℚ a) = 0 ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n/2 ∧ k.Coprime n ∧ z = value n k) ∧
    (∀ i j, i ≤ n/2 → j ≤ n/2 → value n i = value n j → i = j) ∧
    (Odd n → (∃ σ : ℚ⟮a⟯ ≃ₐ[ℚ] ℚ⟮a⟯, σ g = g^2 - 2) ∧
      ∃ j : ℕ, 0 < j ∧ step^[j] a = a) ∧
    (Even n → aeval (step a) (minpoly ℚ a) ≠ 0 ∧ ∀ j : ℕ, 0 < j → step^[j] a ≠ a) ∧
    (Odd n → n ≤ 15 → ∀ z : ℂ, aeval z (minpoly ℚ a) = 0 →
      ∃ j : ℕ, z = ↑(step^[j] a)) := by
  intro a g
  let f := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have hv : f a = turn n + (turn n)⁻¹ := by simpa using! formula n 1
  have hz : IsPrimitiveRoot (turn n) n := Complex.isPrimitiveRoot_exp n (by omega)
  have roots (z : ℂ) : aeval z (minpoly ℚ a) = 0 ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n/2 ∧ k.Coprime n ∧ z = value n k := by
    rw [← minpoly.algHom_eq f f.injective, hv, Conjugates.roots n hn _ hz]
    constructor
    · rintro ⟨k,hk,hc,e⟩
      rw [← formula] at e
      have pos : 1 ≤ k := by
        by_contra! h
        simp [show k = 0 by omega] at hc
        omega
      by_cases b : k ≤ n/2
      · exact ⟨k,pos,b,hc,e⟩
      · exact ⟨n-k,by omega,by omega,(Nat.coprime_self_sub_left hk.le).mpr hc,
          by rw [flip n k hn hk.le,e]⟩
    · rintro ⟨k,_,hb,hc,rfl⟩
      exact ⟨k,by omega,hc,formula n k⟩
  have test (x : ℝ) : aeval x (minpoly ℚ a) = 0 ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n/2 ∧ k.Coprime n ∧ x = value n k := by
    rw [← map_eq_zero_iff f f.injective, ← aeval_algHom_apply, roots]
    simp only [show ∀ y, f y = (y : ℂ) from fun y => rfl, Complex.ofReal_inj]
  have check (k : ℕ) (hk : k < n) :
      aeval (value n k) (minpoly ℚ a) = 0 ↔ k.Coprime n := by
    rw [test]
    by_cases b : k ≤ n/2
    · constructor
      · rintro ⟨l,_,hl,hc,e⟩
        rwa [distinct n hn k l b hl e]
      · intro hc
        refine ⟨k,?_,b,hc,rfl⟩
        by_contra! h
        simp [show k = 0 by omega] at hc
        omega
    · rw [← flip n k hn hk.le, ← Nat.coprime_self_sub_left hk.le]
      constructor
      · rintro ⟨l,_,hl,hc,e⟩
        rwa [distinct n hn (n-k) l (by omega) hl e]
      · exact fun hc => ⟨n-k,by omega,by omega,hc,rfl⟩
  have hi : IsIntegral ℚ a := by
    apply minpoly.ne_zero_iff.mp
    intro e
    have h := (check 0 (by omega)).mp (by rw [e,map_zero])
    simp at h
    omega
  have first : step a = value n 2 := by simpa using iter n 1
  refine ⟨roots, distinct n hn, ?_, ?_, ?_⟩
  · intro ho
    constructor
    · apply exists_aut hi
      rw [← map_eq_zero_iff ℚ⟮a⟯.val ℚ⟮a⟯.val.injective]
      rw [← aeval_algHom_apply]
      change aeval (step a) _ = _
      rw [first, check 2 (by omega)]
      exact ho.coprime_two_left
    · obtain ⟨j,hj,e⟩ := Indices.back n hn ho
      exact ⟨j,hj,by rw [iter, ← reduce n _ hn, e]⟩
  · intro he
    have bad : ¬ Nat.Coprime 2 n := by rw [Nat.coprime_two_left]; exact Nat.not_odd_iff_even.mpr he
    constructor
    · rw [first, ne_eq, check 2 (by omega)]
      exact bad
    · intro j hj eq
      have cp := (check (2^j % n) (Nat.mod_lt _ (by omega))).mp (by
        rw [reduce n _ hn, ← iter, eq]
        exact minpoly.aeval _ _)
      have cp' : Nat.Coprime (2^j) n := by
        rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec]
        exact cp
      exact bad (cp'.of_dvd_left (dvd_pow_self _ hj.ne'))
  · intro ho hu z hz'
    obtain ⟨k,hk,hb,hc,rfl⟩ := (roots z).mp hz'
    obtain ⟨j,e⟩ := Indices.small n hn ho hu k hk hb hc
    refine ⟨j,?_⟩
    rw [iter, ← reduce n (2^j) hn]
    rcases e with e|e
    · rw [e]
    · rw [e, flip n k hn (by omega)]

end Arche.Lessons.Astra.ClaimsDevFldSymmetryTorsorAsManyAsTheDegree1.Doubling
