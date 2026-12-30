import Arche.Lessons.Convex.Minimax

open Matrix Set
open Arche.Lessons.Convex.Minimax

namespace Arche.Lessons.Astra.ClaimsDevLinInequalitiesGameLeftOrRight1.Games

noncomputable section

def coin : Matrix (Fin 2) (Fin 2) ℝ := !![2,0;0,1]

theorem m1 :
    max (min (coin 0 0) (coin 0 1)) (min (coin 1 0) (coin 1 1)) = 0 ∧
    min (max (coin 0 0) (coin 1 0)) (max (coin 0 1) (coin 1 1)) = 1 ∧
    IsLeast ((fun q : ℝ => max (2*q) (1-q)) '' Icc 0 1) (2/3) ∧
    (∀ q ∈ Icc (0 : ℝ) 1, max (2*q) (1-q) = 2/3 ↔ q = 1/3) ∧
    IsGreatest ((fun p : ℝ => min (2*p) (1-p)) '' Icc 0 1) (2/3) ∧
    (∀ p ∈ Icc (0 : ℝ) 1, min (2*p) (1-p) = 2/3 ↔ p = 1/3) := by
  refine ⟨by norm_num [coin], by norm_num [coin], ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨1/3, by norm_num, by norm_num⟩, ?_⟩
    rintro _ ⟨q,_,rfl⟩
    by_cases h : q ≤ 1/3
    · exact (show (2/3 : ℝ) ≤ 1-q by linarith).trans (le_max_right _ _)
    · exact (show (2/3 : ℝ) ≤ 2*q by linarith).trans (le_max_left _ _)
  · intro q _
    constructor
    · intro h
      have ha := le_max_left (2*q) (1-q)
      have hb := le_max_right (2*q) (1-q)
      linarith
    · rintro rfl
      norm_num
  · refine ⟨⟨1/3, by norm_num, by norm_num⟩, ?_⟩
    rintro _ ⟨p,_,rfl⟩
    by_cases h : p ≤ 1/3
    · exact (min_le_left _ _).trans (show (2*p : ℝ) ≤ 2/3 by linarith)
    · exact (min_le_right _ _).trans (show (1-p : ℝ) ≤ 2/3 by linarith)
  · intro p _
    constructor
    · intro h
      have ha := min_le_left (2*p) (1-p)
      have hb := min_le_right (2*p) (1-p)
      linarith
    · rintro rfl
      norm_num

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

def result (A : Matrix I J ℝ) (v : ℝ) : Prop :=
  IsGreatest (lo A '' P I) v ∧ IsLeast (hi A '' P J) v

def secures (A : Matrix I J ℝ) (p : I → ℝ) (q : J → ℝ) (v : ℝ) : Prop :=
  (∀ z ∈ P J, v ≤ p ⬝ᵥ (A *ᵥ z)) ∧ ∀ z ∈ P I, z ⬝ᵥ (A *ᵥ q) ≤ v

theorem value_of (A : Matrix I J ℝ) {p : I → ℝ} {q : J → ℝ} {v : ℝ}
    (hp : p ∈ P I) (hq : q ∈ P J) (hv : secures A p q v) : result A v := by
  have low : ∀ z ∈ P I, lo A z ≤ v :=
    fun z hz => ((minimum A z).2 ⟨q,hq,rfl⟩).trans (hv.2 z hz)
  have high : ∀ z ∈ P J, v ≤ hi A z :=
    fun z hz => (hv.1 z hz).trans ((maximum A z).2 ⟨p,hp,rfl⟩)
  obtain ⟨j,hj,ej⟩ := (minimum A p).1
  obtain ⟨i,his,ei⟩ := (maximum A q).1
  have ep : lo A p = v := le_antisymm (low p hp) ((hv.1 j hj).trans_eq ej)
  have eq : hi A q = v := le_antisymm (ei.symm.trans_le (hv.2 i his)) (high q hq)
  exact ⟨⟨⟨p,hp,ep⟩, by rintro _ ⟨z,hz,rfl⟩; exact low z hz⟩,
    ⟨⟨q,hq,eq⟩, by rintro _ ⟨z,hz,rfl⟩; exact high z hz⟩⟩

theorem m2 (A : Matrix I J ℝ) (p : I → ℝ) (q : J → ℝ) (v : ℝ)
    (hp : p ∈ P I) (hq : q ∈ P J)
    (hl : (fun _ => v) ≤ Aᵀ *ᵥ p) (hu : A *ᵥ q ≤ (fun _ => v)) :
    secures A p q v ∧ result A v := by
  have h : secures A p q v := by
    constructor
    · intro z hz
      have e := dotProduct_le_dotProduct_of_nonneg_left hl hz.1
      rw [dotProduct_transpose_mulVec A z p] at e
      simpa [dotProduct, ← Finset.sum_mul, hz.2] using e
    · intro z hz
      have e := dotProduct_le_dotProduct_of_nonneg_left hu hz.1
      simpa [dotProduct, ← Finset.sum_mul, hz.2] using e
  exact ⟨h,value_of A hp hq h⟩

def shifted (A : Matrix I J ℝ) (s : ℝ) : Matrix I J ℝ := Matrix.of fun i j => A i j+s

omit [Nonempty I] [Nonempty J] in
theorem shift_payoff (A : Matrix I J ℝ) (s : ℝ) {p : I → ℝ} {q : J → ℝ}
    (hp : p ∈ P I) (hq : q ∈ P J) :
    p ⬝ᵥ (shifted A s *ᵥ q) = p ⬝ᵥ (A *ᵥ q) + s := by
  have e : shifted A s *ᵥ q = A *ᵥ q + s • (1 : I → ℝ) := by
    ext i
    simp [shifted, mulVec, dotProduct, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hq.2]
  rw [e, dotProduct_add, dotProduct_smul, dotProduct_one, hp.2, smul_eq_mul, mul_one]

theorem m4 (A : Matrix I J ℝ) (s : ℝ) :
    (∀ v, result A v → result (shifted A s) (v+s)) ∧
      ∀ p ∈ P I, ∀ q ∈ P J, ∀ v, secures A p q v ↔ secures (shifted A s) p q (v+s) := by
  have h p (hp : p ∈ P I) q (hq : q ∈ P J) v :
      secures A p q v ↔ secures (shifted A s) p q (v+s) := by
    constructor
    · intro hh
      exact ⟨fun z hz => by rw [shift_payoff A s hp hz]; exact (add_le_add_iff_right s).mpr (hh.1 z hz),
        fun z hz => by rw [shift_payoff A s hz hq]; exact (add_le_add_iff_right s).mpr (hh.2 z hz)⟩
    · intro hh
      refine ⟨fun z hz => ?_, fun z hz => ?_⟩
      · have e := hh.1 z hz
        rw [shift_payoff A s hp hz] at e
        exact (add_le_add_iff_right s).mp e
      · have e := hh.2 z hz
        rw [shift_payoff A s hz hq] at e
        exact (add_le_add_iff_right s).mp e
  refine ⟨?_,h⟩
  intro v hv
  obtain ⟨w, hw, _, p, hp, q, hq, hl, hu⟩ := byDuality A
  rw [hv.1.unique hw]
  exact value_of _ hp hq ((h p hp q hq w).mp ⟨hl,hu⟩)

def diagonalValue {K : Type} [Fintype K] (a : K → ℝ) := (∑ i, (a i)⁻¹)⁻¹
def diagonalChoice {K : Type} [Fintype K] (a : K → ℝ) (i : K) := diagonalValue a/a i

private theorem diagonal_game {K : Type} [Fintype K] [DecidableEq K] [Nonempty K] (a : K → ℝ)
    (ha : ∀ i, 0 < a i) :
    (diagonalValue a)⁻¹ = ∑ i, (a i)⁻¹ ∧ diagonalChoice a ∈ P K ∧
    secures (diagonal a) (diagonalChoice a) (diagonalChoice a) (diagonalValue a) ∧
    result (diagonal a) (diagonalValue a) := by
  have hs : 0 < ∑ i, (a i)⁻¹ :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (ha i)) Finset.univ_nonempty
  have hc : diagonalChoice a ∈ P K := by
    refine ⟨fun i => div_nonneg (inv_nonneg.mpr hs.le) (ha i).le, ?_⟩
    simp only [diagonalChoice, div_eq_mul_inv, ← Finset.mul_sum, diagonalValue,
      inv_mul_cancel₀ hs.ne']
  have hm (i : K) : (diagonal a *ᵥ diagonalChoice a) i = diagonalValue a := by
    rw [mulVec_diagonal, diagonalChoice]
    field_simp [(ha i).ne']
  have pair := m2 (diagonal a) (diagonalChoice a) (diagonalChoice a) (diagonalValue a)
    hc hc (by rw [diagonal_transpose]; exact fun i => (hm i).ge) (fun i => (hm i).le)
  exact ⟨inv_inv _,hc,pair.1,pair.2⟩

private theorem ten_hands :
    diagonalValue (fun i : Fin 10 => if i = 0 then (1000 : ℝ) else 1) = 1000/9001 := by
  norm_num [diagonalValue, Fin.sum_univ_succ]

theorem m5 {K : Type} [Fintype K] [DecidableEq K] [Nonempty K] (a : K → ℝ)
    (ha : ∀ i, 0 < a i) :
    ((diagonalValue a)⁻¹ = ∑ i, (a i)⁻¹) ∧ diagonalChoice a ∈ P K ∧
    secures (diagonal a) (diagonalChoice a) (diagonalChoice a) (diagonalValue a) ∧
    result (diagonal a) (diagonalValue a) ∧
    diagonalValue (fun i : Fin 10 => if i = 0 then (1000 : ℝ) else 1) = 1000/9001 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := diagonal_game a ha
  exact ⟨h₁,h₂,h₃,h₄,ten_hands⟩

def scissors : Matrix (Fin 3) (Fin 3) ℝ := !![0,-2,1;2,0,-1;-1,1,0]

theorem m6 {K : Type} [Fintype K] [Nonempty K] (A : Matrix K K ℝ) (h : Aᵀ = -A) :
    (∀ p, p ⬝ᵥ (A *ᵥ p) = 0) ∧ result A 0 ∧
      ∀ p : Fin 3 → ℝ, (p ∈ P (Fin 3) ∧ 0 ≤ scissorsᵀ *ᵥ p) ↔
        p = ![1/4,1/4,1/2] := by
  have hz (p : K → ℝ) : p ⬝ᵥ (A *ᵥ p) = 0 := by
    have e := dotProduct_transpose_mulVec A p p
    rw [h, neg_mulVec, dotProduct_neg] at e
    linarith
  obtain ⟨v, hv, hw, p, hp, q, hq, hl, hu⟩ := byDuality A
  have hv0 : v = 0 := le_antisymm ((hl p hp).trans_eq (hz p)) ((hz q).symm.trans_le (hu q hq))
  refine ⟨hz, hv0 ▸ ⟨hv,hw⟩, ?_⟩
  intro p
  constructor
  · rintro ⟨hp, hnon⟩
    have e := hp.2
    have h0 := hnon (0 : Fin 3)
    have h1 := hnon (1 : Fin 3)
    have h2 := hnon (2 : Fin 3)
    simp only [Fin.sum_univ_three] at e
    simp only [mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
    change (0 : ℝ) ≤ 0*p 0+2*p 1+(-1)*p 2 at h0
    change (0 : ℝ) ≤ (-2)*p 0+0*p 1+1*p 2 at h1
    change (0 : ℝ) ≤ 1*p 0+(-1)*p 1+0*p 2 at h2
    funext j
    fin_cases j <;> simp <;> linarith
  · rintro rfl
    refine ⟨⟨?_, by norm_num [Fin.sum_univ_three]⟩, ?_⟩
    · intro j
      fin_cases j <;> norm_num
    · intro j
      fin_cases j <;> norm_num [scissors, mulVec, dotProduct, Fin.sum_univ_three]

end

end Arche.Lessons.Astra.ClaimsDevLinInequalitiesGameLeftOrRight1.Games
