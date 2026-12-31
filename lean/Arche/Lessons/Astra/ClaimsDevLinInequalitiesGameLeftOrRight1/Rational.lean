import Arche.Lessons.Convex.Minimax

open Matrix Set
open Arche.Lessons.Convex.Minimax

namespace Arche.Lessons.Astra.ClaimsDevLinInequalitiesGameLeftOrRight1.Rational

noncomputable section

private def Lifts (J : Type) [Fintype J] : Prop :=
  ∀ (I : Type) [Fintype I] (A : I → J → ℚ) (b : I → ℚ),
    (∃ x : J → ℝ, ∀ i, ∑ j, (A i j : ℝ)*x j ≤ (b i : ℝ)) →
    ∃ x : J → ℚ, ∀ i, ∑ j, A i j*x j ≤ b i

private theorem between {I : Type} [Fintype I] (a b : I → ℚ)
    (h : ∀ i j, a i < 0 → 0 < a j → b i/a i ≤ b j/a j) :
    ∃ t : ℚ, ∀ i, a i ≠ 0 → a i*t ≤ b i := by
  classical
  let L := (Finset.univ.filter fun i => a i < 0).image fun i => b i/a i
  let U := (Finset.univ.filter fun i => 0 < a i).image fun i => b i/a i
  have membershipL i (hi : a i < 0) : b i/a i ∈ L := by
    exact Finset.mem_image.mpr ⟨i, by simp [hi], rfl⟩
  have membershipU i (hi : 0 < a i) : b i/a i ∈ U := by
    exact Finset.mem_image.mpr ⟨i, by simp [hi], rfl⟩
  have ordered l u (hl : l ∈ L) (hu : u ∈ U) : l ≤ u := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu
    exact h i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have pick : ∃ t, (∀ l ∈ L, l ≤ t) ∧ (∀ u ∈ U, t ≤ u) := by
    by_cases hL : L.Nonempty
    · exact ⟨L.max' hL, fun _ hd => Finset.le_max' _ _ hd,
        fun u hu => ordered _ u (Finset.max'_mem L hL) hu⟩
    · by_cases hU : U.Nonempty
      · exact ⟨U.min' hU, fun l hl => (hL ⟨l,hl⟩).elim, fun _ hu => Finset.min'_le _ _ hu⟩
      · exact ⟨0, fun l hl => (hL ⟨l,hl⟩).elim, fun u hu => (hU ⟨u,hu⟩).elim⟩
  obtain ⟨t,ht,ht'⟩ := pick
  refine ⟨t, fun i hn => ?_⟩
  rcases lt_or_gt_of_ne hn with hi|hi
  · have hh := ht _ (membershipL i hi)
    have he := (div_le_iff_of_neg hi).mp hh
    simpa [mul_comm] using he
  · have hh := ht' _ (membershipU i hi)
    have he := (le_div_iff₀ hi).mp hh
    simpa [mul_comm] using he

private theorem lifts (J : Type) [Fintype J] : Lifts J := by
  classical
  refine Fintype.induction_empty_option (P := Lifts) ?_ ?_ ?_ J
  · intro J K _ e ih
    let _ : Fintype J := Fintype.ofEquiv K e.symm
    intro I _ A b h
    obtain ⟨x,hx⟩ := h
    have hm (i : I) : ∑ j, (A i (e j) : ℝ)*x (e j) = ∑ k, (A i k : ℝ)*x k :=
      e.sum_comp (fun k => (A i k : ℝ)*x k)
    obtain ⟨y,hy⟩ := ih I (fun i j => A i (e j)) b
      ⟨x ∘ e, fun i => by simp only [Function.comp_apply, hm]; exact hx i⟩
    refine ⟨y ∘ e.symm, fun i => ?_⟩
    simpa only [Function.comp_apply, e.apply_symm_apply] using
      (show (∑ k, A i (e (e.symm k))*y (e.symm k)) ≤ b i from
        ((e.symm.sum_comp (fun j => A i (e j)*y j)).trans_le (hy i)))
  ·
    intro I _ A b h
    obtain ⟨x,hx⟩ := h
    exact ⟨0, fun i => by simpa using (show (0 : ℚ) ≤ b i by exact_mod_cast (by simpa using hx i : (0 : ℝ) ≤ (b i : ℝ)))⟩
  · intro J _ ih I _ A b h
    let a (i : I) := A i none
    let B : (I ⊕ (I × I)) → J → ℚ :=
      Sum.elim (fun i k => if a i = 0 then A i (some k) else 0)
        (fun ij k => if a ij.1 < 0 ∧ 0 < a ij.2 then
          a ij.2*A ij.1 (some k) - a ij.1*A ij.2 (some k) else 0)
    let c : I ⊕ (I × I) → ℚ :=
      Sum.elim (fun i => if a i = 0 then b i else 0)
        (fun ij => if a ij.1 < 0 ∧ 0 < a ij.2 then a ij.2*b ij.1-a ij.1*b ij.2 else 0)
    obtain ⟨x,hx⟩ := h
    have hx' (i : I) : (a i : ℝ)*x none + ∑ k : J, (A i (some k) : ℝ)*x (some k) ≤ (b i : ℝ) := by
      simpa [Fintype.sum_option, a] using hx i
    have realFeas : ∃ y : J → ℝ, ∀ i, ∑ k, (B i k : ℝ)*y k ≤ (c i : ℝ) := by
      refine ⟨fun k => x (some k), ?_⟩
      rintro (i | ⟨i,j⟩)
      · by_cases hi : a i = 0
        · simpa [B,c,hi] using hx' i
        · simp [B,c,hi]
      · by_cases hj : a i < 0 ∧ 0 < a j
        · simp only [B,c,Sum.elim_inr,hj.1,hj.2,and_self,ite_true,Rat.cast_sub,Rat.cast_mul,sub_mul,mul_assoc,
            Finset.sum_sub_distrib,← Finset.mul_sum]
          have h₁ := mul_le_mul_of_nonneg_left (hx' i)
            (show (0 : ℝ) ≤ (a j : ℝ) by exact_mod_cast hj.2.le)
          have h₂ := mul_le_mul_of_nonpos_left (hx' j)
            (show (a i : ℝ) ≤ 0 by exact_mod_cast hj.1.le)
          nlinarith only [h₁,h₂]
        · simp [B,c,hj]
    obtain ⟨y,hy⟩ := ih (I ⊕ (I × I)) B c realFeas
    let r (i : I) := b i - ∑ k, A i (some k)*y k
    have hcomp (i j : I) (hi : a i < 0) (hj : 0 < a j) : r i/a i ≤ r j/a j := by
      have hh := hy (.inr (i,j))
      simp only [B,c,Sum.elim_inr,hi,hj,and_self,ite_true,sub_mul,mul_assoc,
        Finset.sum_sub_distrib,← Finset.mul_sum] at hh
      apply (div_le_iff_of_neg hi).mpr
      calc
        r i ≥ (a i*r j)/a j := by
          apply (div_le_iff₀ hj).mpr
          unfold r
          nlinarith only [hh]
        _ = r j/a j*a i := by ring
    obtain ⟨t,ht⟩ := between a r hcomp
    refine ⟨fun k => k.elim t y, fun i => ?_⟩
    simp only [Fintype.sum_option,Option.elim_none,Option.elim_some]
    change a i*t + ∑ k, A i (some k)*y k ≤ b i
    by_cases hi : a i = 0
    · simpa [B,c,hi] using hy (.inl i)
    · exact (le_sub_iff_add_le).mp (ht i hi)

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

private abbrev Vars (I J : Type) := I ⊕ J ⊕ Unit
private abbrev Rows (I J : Type) := (I ⊕ J) ⊕ (I ⊕ J) ⊕ Fin 4

private def coeff (A : Matrix I J ℚ) : Rows I J → Vars I J → ℚ := by
  classical
  exact Sum.elim
    (Sum.elim (fun i => -Pi.single (.inl i) 1) (fun j => -Pi.single (.inr (.inl j)) 1))
    (Sum.elim
      (Sum.elim (fun i => Sum.elim 0 (Sum.elim (A i) (fun _ => -1)))
        (fun j => Sum.elim (fun i => -A i j) (Sum.elim 0 (fun _ => 1))))
      (fun r => if r = 0 then Sum.elim 1 0 else if r = 1 then Sum.elim (-1) 0 else
        if r = 2 then Sum.elim 0 (Sum.elim 1 0) else Sum.elim 0 (Sum.elim (-1) 0)))

private def rhs : Rows I J → ℚ :=
  Sum.elim 0 (Sum.elim 0 ![1,-1,1,-1])

def realMatrix (A : Matrix I J ℚ) : Matrix I J ℝ := Matrix.of fun i j => A i j

omit [Nonempty I] [Nonempty J] in
private theorem rows_iff (A : Matrix I J ℚ) (p : I → ℝ) (q : J → ℝ) (v : ℝ) :
    (∀ r : Rows I J, ∑ k, (coeff A r k : ℝ)*(Sum.elim p (Sum.elim q (fun _ => v)) k) ≤ (rhs r : ℝ)) ↔
      p ∈ P I ∧ q ∈ P J ∧ (fun _ => v) ≤ (realMatrix A)ᵀ *ᵥ p ∧
        realMatrix A *ᵥ q ≤ (fun _ => v) := by
  classical
  let z : Vars I J → ℝ := Sum.elim p (Sum.elim q (fun _ => v))
  change (∀ r, ∑ k, (coeff A r k : ℝ)*z k ≤ (rhs r : ℝ)) ↔ _
  have ep (i : I) : (∑ k, (coeff A (.inl (.inl i)) k : ℝ)*z k) = -p i := by
    simp [coeff,z,Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [hki]
    · simp
  have eq (j : J) : (∑ k, (coeff A (.inl (.inr j)) k : ℝ)*z k) = -q j := by
    simp [coeff,z,Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj]
    · simp
  have eA (i : I) : (∑ k, (coeff A (.inr (.inl (.inl i))) k : ℝ)*z k) =
      (realMatrix A *ᵥ q) i - v := by
    simp [coeff,z,realMatrix,mulVec,dotProduct,Fintype.sum_sum_type,sub_eq_add_neg]
  have eB (j : J) : (∑ k, (coeff A (.inr (.inl (.inr j))) k : ℝ)*z k) =
      v - ((realMatrix A)ᵀ *ᵥ p) j := by
    simp [coeff,z,realMatrix,mulVec,dotProduct,Fintype.sum_sum_type,sub_eq_add_neg,
      ← Finset.sum_neg_distrib, add_comm]
  have eS (r : Fin 4) : (∑ k, (coeff A (.inr (.inr r)) k : ℝ)*z k) =
      (![∑ i, p i, -(∑ i, p i), ∑ j, q j, -(∑ j, q j)] : Fin 4 → ℝ) r := by
    fin_cases r <;> simp [coeff,z,Fintype.sum_sum_type,Finset.sum_neg_distrib]
  constructor
  · intro h
    have nonp (i : I) : 0 ≤ p i := by
      have hh := h (.inl (.inl i))
      rw [ep] at hh
      simpa [rhs] using hh
    have nonq (j : J) : 0 ≤ q j := by
      have hh := h (.inl (.inr j))
      rw [eq] at hh
      simpa [rhs] using hh
    have hs (r : Fin 4) := h (.inr (.inr r))
    simp_rw [eS] at hs
    have hp1 := hs 0
    have hp2 := hs 1
    have hq1 := hs 2
    have hq2 := hs 3
    norm_num [rhs] at hp1 hp2 hq1 hq2
    refine ⟨⟨nonp,by linarith⟩,⟨nonq,by linarith⟩,fun j => ?_,fun i => ?_⟩
    · have hh := h (.inr (.inl (.inr j)))
      rw [eB] at hh
      exact sub_nonpos.mp (by simpa [rhs] using hh)
    · have hh := h (.inr (.inl (.inl i)))
      rw [eA] at hh
      exact sub_nonpos.mp (by simpa [rhs] using hh)
  · rintro ⟨hp,hq,h₁,h₂⟩
    rintro ((i | j) | (i | j) | r)
    · rw [ep]
      simpa [rhs] using hp.1 i
    · rw [eq]
      simpa [rhs] using hq.1 j
    · rw [eA]
      simpa [rhs] using sub_nonpos.mpr (h₂ i)
    · rw [eB]
      simpa [rhs] using sub_nonpos.mpr (h₁ j)
    · rw [eS]
      fin_cases r <;> norm_num [rhs,hp.2,hq.2]

theorem m3 (A : Matrix I J ℚ) :
    ∃ (p : I → ℚ) (q : J → ℚ) (v : ℚ),
      (fun i => (p i : ℝ)) ∈ P I ∧ (fun j => (q j : ℝ)) ∈ P J ∧
      (∀ r ∈ P J, (v : ℝ) ≤ (fun i => (p i : ℝ)) ⬝ᵥ (realMatrix A *ᵥ r)) ∧
      ∀ r ∈ P I, r ⬝ᵥ (realMatrix A *ᵥ fun j => (q j : ℝ)) ≤ (v : ℝ) := by
  classical
  obtain ⟨v, _, _, p, hp, q, hq, hl, hu⟩ := byDuality (realMatrix A)
  have hlo (j : J) : v ≤ ((realMatrix A)ᵀ *ᵥ p) j := by
    have h := hl (Pi.single j 1) (pureStrategy j)
    rwa [← dotProduct_transpose_mulVec, single_dotProduct, one_mul] at h
  have hup (i : I) : (realMatrix A *ᵥ q) i ≤ v := by
    have h := hu (Pi.single i 1) (pureStrategy i)
    rwa [single_dotProduct, one_mul] at h
  have hh := (rows_iff A p q v).mpr ⟨hp,hq,hlo,hup⟩
  obtain ⟨x,hx⟩ := lifts (Vars I J) (Rows I J) (coeff A) rhs ⟨_,hh⟩
  let p' (i : I) := x (.inl i)
  let q' (j : J) := x (.inr (.inl j))
  let v' := x (.inr (.inr ()))
  have rows : ∀ r : Rows I J, ∑ k, (coeff A r k : ℝ) * (x k : ℝ) ≤ (rhs r : ℝ) := by
    intro r
    exact_mod_cast hx r
  have ee : Sum.elim (fun i => (p' i : ℝ)) (Sum.elim (fun j => (q' j : ℝ)) (fun _ => (v' : ℝ))) =
      fun k : Vars I J => (x k : ℝ) := by
    funext k
    rcases k with i | j | u
    · rfl
    · rfl
    · cases u
      rfl
  have hh' := (rows_iff A (fun i => (p' i : ℝ)) (fun j => (q' j : ℝ)) (v' : ℝ)).mp (ee ▸ rows)
  refine ⟨p',q',v',hh'.1,hh'.2.1,?_,?_⟩
  · intro r hr
    have e := dotProduct_le_dotProduct_of_nonneg_left hh'.2.2.1 hr.1
    rw [dotProduct_transpose_mulVec (realMatrix A)] at e
    simpa [dotProduct, ← Finset.sum_mul, hr.2] using e
  · intro r hr
    have e := dotProduct_le_dotProduct_of_nonneg_left hh'.2.2.2 hr.1
    simpa [dotProduct, ← Finset.sum_mul, hr.2] using e

end

end Arche.Lessons.Astra.ClaimsDevLinInequalitiesGameLeftOrRight1.Rational
