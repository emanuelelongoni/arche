import Mathlib
set_option autoImplicit false
noncomputable section
namespace Arche.Lessons.Astra.ClaimsConstructible1.Folds
open IntermediateField Module Polynomial

abbrev Ground := IntermediateField ℚ ℂ

inductive Tower (B : Ground) (d : ℕ) : Ground → Prop
  | base : Tower B d B
  | root {F : Ground} (past : Tower B d F) (z : ℂ) (f : F[X])
      (nf : f ≠ 0) (deg : f.natDegree ≤ d) (h : aeval z f = 0) :
      Tower B d ((F⟮z⟯).restrictScalars ℚ)

def Reached (B : Ground) (d : ℕ) (z : ℂ) := ∃ F, Tower B d F ∧ z ∈ F

/-- The equations are over the whole current field, so all four field
operations are allowed before and after every adjunction. -/
def Small (d n : ℕ) := 0 < n ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ≤ d

lemma tower_bound {d : ℕ} {F : Ground} (h : Tower ⊥ d F) : Small d (finrank ℚ F) := by
  induction h with
  | base =>
    rw [IntermediateField.finrank_bot]
    exact ⟨by decide, fun q hq hd => (hq.not_dvd_one hd).elim⟩
  | @root K _ z f nf deg h ih =>
    have hi : IsIntegral K z := isAlgebraic_iff_isIntegral.mp ⟨f,nf,h⟩
    have hd := (natDegree_le_of_dvd (minpoly.dvd K z h) nf).trans deg
    change Small d (finrank ℚ K⟮z⟯)
    rw [← Module.finrank_mul_finrank ℚ K K⟮z⟯,adjoin.finrank hi]
    have hp := minpoly.natDegree_pos hi
    refine ⟨Nat.mul_pos ih.1 hp, fun q hq hdiv => ?_⟩
    rcases hq.dvd_mul.mp hdiv with h'|h'
    · exact ih.2 q hq h'
    · exact (Nat.le_of_dvd hp h').trans hd

lemma degree {d : ℕ} {z : ℂ} (h : Reached ⊥ d z) :
    IsIntegral ℚ z ∧ Small d (minpoly ℚ z).natDegree := by
  obtain ⟨F,ht,hz⟩ := h
  have hs := tower_bound ht
  have := Module.finite_of_finrank_pos hs.1
  have hi : IsIntegral ℚ z := (IsIntegral.of_finite ℚ (⟨z,hz⟩ : F)).map F.val
  have dv := finrank_dvd_of_le_right (adjoin_simple_le_iff.mpr hz)
  rw [adjoin.finrank hi] at dv
  exact ⟨hi,minpoly.natDegree_pos hi,fun q hq he => hs.2 q hq (he.trans dv)⟩

lemma polygon {d p : ℕ} (hp : Nat.Prime p) {z : ℂ} (hz : IsPrimitiveRoot z p)
    (h : Reached ⊥ d z) : Small d (p-1) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have e := (degree h).2
  rwa [← hz.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hp.pos),
      natDegree_cyclotomic,Nat.totient_prime hp] at e

lemma factors {n : ℕ} (hs : Small 3 n) (q : ℕ) (hq : q.Prime) (hd : q ∣ n) :
    q = 2 ∨ q = 3 := by
  have := hs.2 q hq hd
  have := hq.two_le
  omega

theorem certificate :
    (∀ z : ℂ, Reached ⊥ 3 z → IsIntegral ℚ z ∧
      ∀ q : ℕ, q.Prime → q ∣ (minpoly ℚ z).natDegree → q = 2 ∨ q = 3) ∧
    (∀ p : ℕ, p.Prime → 3 < p → ∀ z : ℂ, IsPrimitiveRoot z p → Reached ⊥ 3 z →
      ∀ q : ℕ, q.Prime → q ∣ p-1 → q = 2 ∨ q = 3) :=
  ⟨fun _ h => ⟨(degree h).1,factors (degree h).2⟩,
    fun _ hp _ _ hz h => factors (polygon hp hz h)⟩

end Arche.Lessons.Astra.ClaimsConstructible1.Folds
