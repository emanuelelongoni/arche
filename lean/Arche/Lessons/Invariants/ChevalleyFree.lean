import Arche.Lessons.Invariants.ChevalleySyzygy
import Arche.Lessons.Invariants.Shared
import Arche.Lessons.CommutativeRings.Dimension
namespace Arche.Lessons.Invariants.ChevalleyFree
noncomputable section
open MvPolynomial Finset Arche.Lessons.Invariants.Invariant
open Arche.Lessons.Invariants.ChevalleySyzygy (reflecting syzygy)
open Arche.Lessons.Invariants.Shared (component_mul)

section Grading
variable {σ ι : Type*}
local notation "P" => MvPolynomial σ ℂ

variable {f : ι → MvPolynomial σ ℂ} {d : ι → ℕ} (hom : ∀ i, (f i).IsHomogeneous (d i))
include hom

/-- Substitution of forms of the degrees `d i` turns the weight into the degree. -/
lemma aeval_homogeneous {H : MvPolynomial ι ℂ} {e : ℕ} (h : H.IsWeightedHomogeneous d e) :
    (aeval f H).IsHomogeneous e := by
  rw [as_sum H, map_sum]
  refine IsHomogeneous.sum _ _ _ fun a ha => ?_
  rw [aeval_monomial]
  refine IsHomogeneous.C_mul ?_ _
  rw [← h (mem_support_iff.mp ha), Finsupp.weight_apply]
  exact IsHomogeneous.prod _ _ _ fun i _ => by
    simpa [mul_comm] using (hom i).pow (a i)

lemma component_aeval (H : MvPolynomial ι ℂ) (e : ℕ) :
    homogeneousComponent e (aeval f H) = aeval f (weightedHomogeneousComponent d e H) := by
  classical
  induction H using MvPolynomial.induction_on' with
  | monomial a c =>
    have h := isWeightedHomogeneous_monomial d a c (rfl : Finsupp.weight d a = _)
    rw [weightedHomogeneousComponent_of_mem h, homogeneousComponent_of_mem (aeval_homogeneous hom h)]
    split <;> simp
  | add p q hp hq => simp only [map_add, hp, hq]

omit hom in
/-- The chain rule. -/
lemma chain [Fintype ι] (H : MvPolynomial ι ℂ) (k : σ) :
    pderiv k (aeval f H) = ∑ i, aeval f (pderiv i H) * pderiv k (f i) := by
  classical
  induction H using MvPolynomial.induction_on with
  | C a => simp [← algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, pderiv_mul, hp]
    simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, sum_add_distrib, sum_mul]
    refine congrArg₂ _ ?_ ?_
    · exact sum_congr rfl fun i _ => by ring
    · rw [sum_eq_single j]
      · simp
      · intro i _ h; simp [pderiv_X_of_ne h.symm]
      · simp

end Grading

section Independent
variable {G σ ι : Type*} [Group G] [Fintype G] [Fintype σ] [Fintype ι] (A : Action ℂ G σ)
local notation "P" => MvPolynomial σ ℂ
local notation "I" => Ideal.span (positive A)

omit [Fintype G] [Fintype σ] [Fintype ι] in
lemma aeval_fixed {f : ι → P} (hf : ∀ i, f i ∈ fixed A) (H : MvPolynomial ι ℂ) :
    aeval f H ∈ fixed A := by
  have : (aeval f : MvPolynomial ι ℂ →ₐ[ℂ] P).range ≤ fixed A := by
    rw [aeval_range]
    exact Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hf i)
  exact this ⟨H, rfl⟩

set_option maxHeartbeats 800000 in
/-- Step 2 of the proof of Chevalley's theorem. Homogeneous invariants that generate the ideal `I`,
none of which can be left out, are algebraically independent. -/
theorem independent (gen : Subgroup.closure (reflecting A) = ⊤) (f : ι → P) (d : ι → ℕ)
    (hf : ∀ i, f i ∈ fixed A) (hom : ∀ i, (f i).IsHomogeneous (d i)) (hd : ∀ i, 0 < d i)
    (span : I = Ideal.span (Set.range f)) (least : ∀ i, f i ∉ Ideal.span (f '' {i}ᶜ)) :
    AlgebraicIndependent ℂ f := by
  classical
  rw [algebraicIndependent_iff]
  by_contra! hne
  -- a relation of least degree, all of whose monomials have the same degree in `x`
  have ex : ∃ e, ∃ H : MvPolynomial ι ℂ, H.IsWeightedHomogeneous d e ∧ aeval f H = 0 ∧ H ≠ 0 := by
    obtain ⟨H, h0, hH⟩ := hne
    obtain ⟨e, he⟩ : ∃ e, weightedHomogeneousComponent d e H ≠ 0 := by
      by_contra! h
      exact hH (by rw [← sum_weightedHomogeneousComponent d H]; simp [h])
    exact ⟨e, _, weightedHomogeneousComponent_isWeightedHomogeneous e H,
      by rw [← component_aeval hom, h0, map_zero], he⟩
  let e := Nat.find ex
  obtain ⟨H, hH, h0, hne⟩ : ∃ H : MvPolynomial ι ℂ, H.IsWeightedHomogeneous d e ∧ aeval f H = 0 ∧
    H ≠ 0 := Nat.find_spec ex
  have small {e' : ℕ} (he : e' < e) {K : MvPolynomial ι ℂ} (hK : K.IsWeightedHomogeneous d e')
      (h : aeval f K = 0) : K = 0 := by
    by_contra hn
    exact Nat.find_min ex he ⟨K, hK, h, hn⟩
  -- the invariants `h i`
  let h : ι → P := fun i => aeval f (pderiv i H)
  have hfix (i : ι) : h i ∈ fixed A := aeval_fixed A hf _
  have big {i : ι} (hi : h i ≠ 0) : d i ≤ e := by
    by_contra hlt
    apply hi
    have : pderiv i H = 0 := by
      ext a
      rw [coeff_pderiv]
      have := hH.coeff_eq_zero (a + Finsupp.single i 1) (by
        rw [map_add, Finsupp.weight_single]; simp; omega)
      rw [this]; simp
    simp [h, this]
  have deriv {i : ι} (hi : d i ≤ e) : (pderiv i H).IsWeightedHomogeneous d (e - d i) :=
    IsWeightedHomogeneous.pderiv hH (Nat.sub_add_cancel hi)
  have hhom {i : ι} (hi : h i ≠ 0) : (h i).IsHomogeneous (e - d i) :=
    aeval_homogeneous hom (deriv (big hi))
  have notAll : ∃ i, h i ≠ 0 := by
    by_contra! all
    have zero (i : ι) : pderiv i H = 0 := by
      by_cases hi : d i ≤ e
      · exact small (by have := hd i; omega) (deriv hi) (all i)
      · ext a
        have := hH.coeff_eq_zero (a + Finsupp.single i 1) (by
          rw [map_add, Finsupp.weight_single]; simp; omega)
        rw [coeff_pderiv, this]; simp
    have euler := hH.sum_weight_X_mul_pderiv
    simp only [zero, mul_zero, smul_zero, sum_const_zero] at euler
    have e0 : e = 0 := by
      by_contra hn
      exact (smul_ne_zero hn hne) euler.symm
    have const : H = C (H.coeff 0) := by
      ext a
      rw [coeff_C]
      split
      · rename_i ha; rw [ha]
      · rename_i ha
        apply hH.coeff_eq_zero
        rw [e0]
        intro w
        apply ha
        ext i
        have : d i * a i ≤ Finsupp.weight d a := by
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
          simpa [mul_comm] using
            single_le_sum (f := fun j => a j * d j) (fun _ _ => Nat.zero_le _) (mem_univ i)
        have := hd i
        simp only [FunLike.coe_zero, Pi.zero_apply]
        rcases Nat.eq_zero_or_pos (a i) with z | z
        · exact z
        · have := Nat.mul_pos (hd i) z; omega
    rw [const, aeval_C, algebraMap_eq, C_eq_zero] at h0
    exact hne (by rw [const, h0, C_0])
  -- a smallest part of the `h i` that generates the same ideal of the ring of invariants
  let h' : ι → fixed A := fun i => ⟨h i, hfix i⟩
  obtain ⟨M, hM⟩ := exists_minimal_of_wellFoundedLT
    (fun M : Finset ι => ∀ j, h' j ∈ Ideal.span (h' '' (M : Set ι)))
    ⟨univ, fun j => Ideal.subset_span ⟨j, by simp, rfl⟩⟩
  obtain ⟨i₀, hi₀⟩ : M.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    obtain ⟨i, hi⟩ := notAll
    have := hM.1 i
    rw [hn] at this
    simp only [coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at this
    exact hi (congrArg Subtype.val this)
  have indispensable : h' i₀ ∉ Ideal.span (h' '' (M.erase i₀ : Set ι)) := by
    intro hin
    have : M ≤ M.erase i₀ := by
      refine hM.2 (fun j => ?_) (erase_subset _ _)
      refine (Ideal.span_le.mpr ?_) (hM.1 j)
      rintro _ ⟨i, hi, rfl⟩
      by_cases he : i = i₀
      · rw [he]; exact hin
      · exact Ideal.subset_span ⟨i, by simp [he, mem_coe.mp hi], rfl⟩
    exact (mem_erase.mp (this hi₀)).1 rfl
  -- the other `h j` are combinations with homogeneous coefficients
  have comb (j : ι) : ∃ c : ι → P, (∀ i, c i ∈ fixed A) ∧ h j = ∑ i ∈ M, c i * h i := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' _).mp (hM.1 j)
    refine ⟨fun i => (c i).1, fun i => (c i).2, ?_⟩
    have := congrArg Subtype.val hc
    simpa [h'] using this.symm
  choose c hc hcomb using comb
  let g : ι → ι → P := fun j i =>
    if d j ≤ d i then homogeneousComponent (d i - d j) (c j i) else 0
  have ghom (j i : ι) (k : σ) : (g j i * pderiv k (f j)).IsHomogeneous (d i - 1) := by
    dsimp only [g]
    split
    · have := (homogeneousComponent_isHomogeneous (d i - d j) (c j i)).mul (hom j |>.pderiv (i := k))
      convert this using 1
      have := hd j; omega
    · rw [zero_mul]; exact isHomogeneous_zero _ _ _
  have gcomb (j : ι) : h j = ∑ i ∈ M, g j i * h i := by
    by_cases hj : h j = 0
    · by_cases hje : d j ≤ e
      · have := congrArg (homogeneousComponent (e - d j)) (hcomb j)
        rw [hj, map_zero, map_sum] at this
        rw [hj, this]
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : h i = 0
        · simp [hi]
        rw [component_mul (hhom hi)]
        have := big hi
        by_cases hij : d j ≤ d i
        · rw [ite_eq_left (by omega), show e - d j - (e - d i) = d i - d j by omega]
          simp [g, hij]
        · rw [ite_eq_right (by omega)]; simp [g, hij]
      · rw [hj]
        symm
        refine sum_eq_zero fun i _ => ?_
        by_cases hi : h i = 0
        · simp [hi]
        have := big hi
        simp [g, show ¬ d j ≤ d i by omega]
    · have := congrArg (homogeneousComponent (e - d j)) (hcomb j)
      rw [homogeneousComponent_eq_self (hhom hj), map_sum] at this
      rw [this]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : h i = 0
      · simp [hi]
      rw [component_mul (hhom hi)]
      have := big hi
      have := big hj
      by_cases hij : d j ≤ d i
      · rw [ite_eq_left (by omega), show e - d j - (e - d i) = d i - d j by omega]
        simp [g, hij]
      · rw [ite_eq_right (by omega)]; simp [g, hij]
  -- differentiate the relation
  let p : ι → σ → P := fun i k => pderiv k (f i) + ∑ j ∈ univ \ M, g j i * pderiv k (f j)
  have rel (k : σ) : ∑ i ∈ M, h i * p i k = 0 := by
    have := chain (f := f) H k
    rw [h0, map_zero, ← sum_sdiff (subset_univ M)] at this
    simp only [p, mul_add, sum_add_distrib]
    rw [this, add_comm]
    congr 1
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    change _ = h j * _
    rw [gcomb j, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  -- by the first step the bracket lies in `I`
  have inI (k : σ) : p i₀ k ∈ I := by
    refine syzygy A gen (h i₀) (hfix i₀) (fun i : ↥(M.erase i₀) => h i.1) (fun i => hfix _) ?_
      (d i₀ - 1) (p i₀ k) ?_ (fun i => - p i.1 k) ?_
    · intro a ha heq
      apply indispensable
      refine (Submodule.mem_span_image_finset_iff_exists_fun' _).mpr
        ⟨fun i => if hi : i ∈ M.erase i₀ then ⟨a ⟨i, hi⟩, ha _⟩ else 0, ?_⟩
      apply Subtype.ext
      change _ = h i₀
      rw [heq, ← sum_coe_sort (M.erase i₀)]
      simp [h', mul_comm]
    · exact (hom i₀).pderiv.add (IsHomogeneous.sum _ _ _ fun j _ => ghom j i₀ k)
    · have := rel k
      rw [← add_sum_erase _ _ hi₀] at this
      rw [eq_neg_of_add_eq_zero_left this, ← sum_coe_sort (M.erase i₀)]
      simp
  -- Euler's formula and the part of degree `d i₀`
  let J := Ideal.span (f '' {i₀}ᶜ)
  have part (k : σ) {x : P} (hx : x ∈ I) : homogeneousComponent (d i₀) (X k * x) ∈ J := by
    rw [span, Ideal.mem_span_range_iff_exists_fun] at hx
    obtain ⟨a, rfl⟩ := hx
    rw [mul_sum, map_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [← mul_assoc, component_mul (hom i)]
    split
    · by_cases hi : i = i₀
      · subst hi
        have z : (X k * a i).coeff 0 = 0 := by
          rw [← constantCoeff_eq, map_mul, constantCoeff_X, zero_mul]
        rw [Nat.sub_self, homogeneousComponent_zero, z, C_0, zero_mul]
        exact Ideal.zero_mem _
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)
    · exact Ideal.zero_mem _
  have total : ∑ k, X k * p i₀ k = d i₀ • f i₀ + ∑ j ∈ univ \ M, g j i₀ * (d j • f j) := by
    simp only [p, mul_add, sum_add_distrib, mul_sum]
    rw [(hom i₀).sum_X_mul_pderiv, sum_comm]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [← (hom j).sum_X_mul_pderiv, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have totalHom : (∑ k, X k * p i₀ k).IsHomogeneous (d i₀) := by
    refine IsHomogeneous.sum _ _ _ fun k _ => ?_
    have := (isHomogeneous_X ℂ k).mul
      ((hom i₀).pderiv (i := k) |>.add (IsHomogeneous.sum (univ \ M) _ _ fun j _ => ghom j i₀ k))
    rwa [show 1 + (d i₀ - 1) = d i₀ by have := hd i₀; omega] at this
  have inJ : ∑ k, X k * p i₀ k ∈ J := by
    rw [← homogeneousComponent_eq_self totalHom, map_sum]
    exact Ideal.sum_mem _ fun k _ => part k (inI k)
  rw [total] at inJ
  have rest : ∑ j ∈ univ \ M, g j i₀ * (d j • f j) ∈ J := by
    refine Ideal.sum_mem _ fun j hj => ?_
    rw [nsmul_eq_mul]
    refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, ?_, rfl⟩))
    rintro rfl
    exact (mem_sdiff.mp hj).2 hi₀
  have last := (Ideal.add_mem_iff_left _ rest).mp inJ
  apply least i₀
  have := Ideal.mul_mem_left J (C (d i₀ : ℂ)⁻¹) last
  rwa [nsmul_eq_mul, ← mul_assoc, ← map_natCast C, ← map_mul,
    inv_mul_cancel₀ (by exact_mod_cast (hd i₀).ne'), map_one, one_mul] at this

end Independent
end
end Arche.Lessons.Invariants.ChevalleyFree
