import Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Shared

namespace Arche.Lessons.Astra.ProbLine3.Instruments
open Matrix MeasureTheory ProbabilityTheory Finset
open Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Shared
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma normSq (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun _ _ => mul_self_nonneg _

lemma gram (Z : Matrix ι κ ℝ) (hz : Function.Injective Z.mulVec) (l : κ → ℝ) :
    ∃ u, (Z *ᵥ u) ᵥ* Z = l := by
  let G := Zᵀ.mulVecLin.comp Z.mulVecLin
  have hi : Function.Injective G := by
    intro x y h
    have e : (Z *ᵥ (x-y)) ᵥ* Z = 0 := by
      rw [← mulVec_transpose]
      exact (map_sub G x y).trans (sub_eq_zero.mpr h)
    apply sub_eq_zero.mp
    apply hz
    rw [mulVec_zero, ← dotProduct_self_eq_zero, dotProduct_mulVec, e, zero_dotProduct]
  obtain ⟨u,hu⟩ := LinearMap.injective_iff_surjective.mp hi l
  exact ⟨u, by rw [← mulVec_transpose]; exact hu⟩

lemma pyth (x y : ι → ℝ) (h : (x-y) ⬝ᵥ y = 0) :
    x ⬝ᵥ x = y ⬝ᵥ y + (x-y) ⬝ᵥ (x-y) := by
  rw [sub_dotProduct] at h
  rw [dotProduct_sub,sub_dotProduct,sub_dotProduct,dotProduct_comm y x]
  linarith

def scale (v x : ι → ℝ) := fun i => x i / Real.sqrt (v i)
def cost (v x : ι → ℝ) := ∑ i, 1 / v i * x i ^ 2
def risk (v a : ι → ℝ) := ∑ i, a i ^ 2 * v i

lemma blue (v : ι → ℝ) (hv : ∀ i, 0 < v i)
    (X : Matrix ι κ ℝ) (hx : LinearIndependent ℝ X.col) (l : κ → ℝ) :
    ∃ a : ι → ℝ, (∀ β, a ⬝ᵥ (X *ᵥ β) = l ⬝ᵥ β) ∧
      (∀ c : ι → ℝ, (∀ β, c ⬝ᵥ (X *ᵥ β) = l ⬝ᵥ β) →
        risk v c = risk v a + risk v (c-a)) ∧
      ∀ y : ι → ℝ, ∃ b : κ → ℝ, l ⬝ᵥ b = a ⬝ᵥ y ∧
        ∀ t, cost v (y-X *ᵥ t) = cost v (y-X *ᵥ b) + cost v (X *ᵥ (b-t)) := by
  let Z : Matrix ι κ ℝ := Matrix.of fun i j => X i j / Real.sqrt (v i)
  have sc (b : κ → ℝ) : Z *ᵥ b = scale v (X *ᵥ b) := by
    ext i
    simp only [Z, mulVec, dotProduct, of_apply, scale, Finset.sum_div]
    apply sum_congr rfl
    intro j _
    ring
  have nz (i : ι) := (Real.sqrt_pos.mpr (hv i)).ne'
  have hz : Function.Injective Z.mulVec := by
    intro x y h
    apply mulVec_injective_iff.mpr hx
    rw [sc,sc] at h
    exact funext fun i => (div_left_inj₀ (nz i)).mp (congrFun h i)
  obtain ⟨u,hu⟩ := gram Z hz l
  let a := scale v (Z *ᵥ u)
  have dual (x y : ι → ℝ) : scale v x ⬝ᵥ y = x ⬝ᵥ scale v y := by
    apply sum_congr rfl
    intro i _
    simp only [scale]
    ring
  have ua (β) : a ⬝ᵥ X *ᵥ β = l ⬝ᵥ β := by
    rw [show a = scale v (Z *ᵥ u) from rfl,dual,← sc,dotProduct_mulVec,hu]
  refine ⟨a,ua,?_,?_⟩
  · intro c hc
    have cross : (c-a) ⬝ᵥ X *ᵥ u = 0 := by rw [sub_dotProduct,hc,ua,sub_self]
    unfold risk
    rw [← add_zero (∑ i, c i ^ 2 * v i), ← mul_zero (-2:ℝ), ← cross]
    simp only [dotProduct, Finset.mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have ha : a i * v i = (X *ᵥ u) i := by
      simp only [a,sc,scale,div_div,Real.mul_self_sqrt (hv i).le,div_mul_cancel₀ _ (hv i).ne']
    simp only [Pi.sub_apply]
    rw [← ha]
    ring
  · intro y
    obtain ⟨b,hb⟩ := gram Z hz (scale v y ᵥ* Z)
    have eq (t) : cost v (y-X *ᵥ t) =
        (scale v y - Z *ᵥ t) ⬝ᵥ (scale v y - Z *ᵥ t) := by
      rw [sc]
      apply sum_congr rfl
      intro i _
      simp only [scale, Pi.sub_apply, ← sub_div, ← sq, div_pow, Real.sq_sqrt (hv i).le]
      ring
    refine ⟨b,?_,fun t => ?_⟩
    · rw [← hu,← dotProduct_mulVec,dotProduct_comm, dotProduct_mulVec,hb,
        ← dotProduct_mulVec,dotProduct_comm]
      exact (dual _ _).symm
    rw [eq,eq]
    have h : (scale v y - Z *ᵥ b) ⬝ᵥ Z *ᵥ (b-t) = 0 := by
      rw [sub_dotProduct,dotProduct_mulVec,dotProduct_mulVec,hb,sub_self]
    have e : (scale v y - Z *ᵥ t) - (scale v y - Z *ᵥ b) = Z *ᵥ (b-t) := by
      rw [mulVec_sub]; abel
    rw [pyth (scale v y - Z *ᵥ t) (scale v y - Z *ᵥ b)
      (by rw [e,dotProduct_comm]; exact h), e,sc (b-t)]
    congr 1
    apply sum_congr rfl
    intro i _
    simp only [scale, ← sq, div_pow, Real.sq_sqrt (hv i).le]
    ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma moments (v : ι → ℝ) (hv : ∀ i, 0 < v i) (Y : ι → Ω → ℝ)
    (hy : ∀ i, MemLp (Y i) 2 P) (hvar : ∀ i, Var[Y i; P] = v i)
    (hu : ∀ i j, i ≠ j → cov[Y i,Y j; P] = 0) (a : ι → ℝ) :
    P[estimate Y a] = a ⬝ᵥ (fun i => P[Y i]) ∧ Var[estimate Y a; P] = risk v a := by
  let W := fun i ω => (Real.sqrt (v i))⁻¹ * Y i ω
  let c := fun i => a i * Real.sqrt (v i)
  have hm : Model P 1 W := by
    refine ⟨one_pos,fun i => (hy i).const_mul _,?_,?_⟩
    · intro i
      simp only [W,variance_const_mul,hvar,inv_pow,Real.sq_sqrt (hv i).le,
        inv_mul_cancel₀ (hv i).ne']
    · intro i j hij
      simp only [W,covariance_const_mul_left,covariance_const_mul_right,hu i j hij,mul_zero]
  have he : estimate Y a = estimate W c := by
    apply sum_congr rfl
    intro i _
    ext ω
    simp only [W,c, ← mul_assoc,mul_inv_cancel_right₀ (Real.sqrt_pos.mpr (hv i)).ne']
  rw [he, hm.mean,hm.var,mul_one]
  constructor
  · apply sum_congr rfl
    intro i _
    simp only [W,c, integral_const_mul, ← mul_assoc,
      mul_inv_cancel_right₀ (Real.sqrt_pos.mpr (hv i)).ne']
  · apply sum_congr rfl
    intro i _
    simp [c,mul_pow,Real.sq_sqrt (hv i).le]

def total (v : ι → ℝ) := ∑ i, 1/v i
def weights (v : ι → ℝ) := fun i => (1/v i)/total v

lemma mean [Nonempty ι] (v : ι → ℝ) (hv : ∀ i, 0 < v i) :
    (∑ i, weights v i) = 1 ∧ risk v (weights v) = 1/total v ∧
    (∀ c : ι → ℝ, ∑ i, c i = 1 → risk v (weights v) ≤ risk v c) ∧
    ∀ y : ι → ℝ, weights v ⬝ᵥ y = (∑ i, y i / v i) / total v ∧
      ∀ b : ℝ, cost v (fun i => y i - weights v ⬝ᵥ y) ≤ cost v (fun i => y i - b) := by
  have ht : 0 < total v := sum_pos (fun i _ => one_div_pos.mpr (hv i)) univ_nonempty
  have hw : ∑ i, weights v i = 1 := by
    unfold weights
    rw [← Finset.sum_div]
    exact div_self ht.ne'
  have he (i : ι) : weights v i * v i = 1/total v := by
    unfold weights
    field_simp [(hv i).ne',ht.ne']
  refine ⟨hw,?_,?_,?_⟩
  · unfold risk
    simp_rw [sq,mul_assoc,he]
    rw [← sum_mul,hw,one_mul]
  · intro c hc
    have h : ∑ i, (c i - weights v i) * (2 / total v) = 0 := by
      rw [← sum_mul, sum_sub_distrib,hc,hw,sub_self,zero_mul]
    unfold risk
    rw [← add_zero (∑ i, weights v i ^ 2 * v i),← h,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [show 2 / total v = 2 * (weights v i * v i) by rw [he]; ring]
    nlinarith [mul_nonneg (sq_nonneg (c i - weights v i)) (hv i).le]
  · intro y
    have val : weights v ⬝ᵥ y = (∑ i, y i / v i) / total v := by
      rw [Finset.sum_div]
      apply sum_congr rfl
      intro i _
      unfold weights
      ring
    refine ⟨val,fun b => ?_⟩
    have hz : ∑ i, (y i / v i - (1/v i) * (weights v ⬝ᵥ y)) = 0 := by
      rw [sum_sub_distrib,← sum_mul,val]
      exact sub_eq_zero.mpr (mul_div_cancel₀ _ ht.ne').symm
    have hh := congrArg (fun z => z * (2 * (weights v ⬝ᵥ y - b))) hz
    simp only [zero_mul, sum_mul] at hh
    unfold cost
    rw [← add_zero (∑ i, 1 / v i * (y i - weights v ⬝ᵥ y)^2), ← hh, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hn := mul_nonneg (one_div_pos.mpr (hv i)).le (sq_nonneg (weights v ⬝ᵥ y - b))
    simp only [div_eq_mul_inv] at hn ⊢
    linarith

theorem certificate (v : ι → ℝ) (hv : ∀ i, 0 < v i) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (let d : Fin 2 → ℝ := ![1,4]
     risk d ![1,0] = 1 ∧ risk d ![1/2,1/2] = 5/4 ∧
     weights d = ![4/5,1/5] ∧ risk d (weights d) = 4/5 ∧ (4/5:ℝ) < 1 ∧ (1:ℝ) < 5/4) ∧
    (∀ Y : ι → Ω → ℝ, (∀ i, MemLp (Y i) 2 μ) → (∀ i, Var[Y i; μ] = v i) →
      (∀ i j, i ≠ j → cov[Y i,Y j; μ] = 0) → ∀ a,
      μ[estimate Y a] = a ⬝ᵥ (fun i => μ[Y i]) ∧ Var[estimate Y a; μ] = risk v a) ∧
    (Nonempty ι →
      (∑ i, weights v i) = 1 ∧ risk v (weights v) = 1/total v ∧
      (∀ c : ι → ℝ, ∑ i, c i = 1 → risk v (weights v) ≤ risk v c) ∧
      ∀ y : ι → ℝ, weights v ⬝ᵥ y = (∑ i, y i / v i) / total v ∧
        ∀ b : ℝ, cost v (fun i => y i - weights v ⬝ᵥ y) ≤ cost v (fun i => y i - b)) ∧
    ∀ X : Matrix ι κ ℝ, LinearIndependent ℝ X.col → ∀ l : κ → ℝ,
      ∃ a : ι → ℝ, (∀ β, a ⬝ᵥ (X *ᵥ β) = l ⬝ᵥ β) ∧
        (∀ c : ι → ℝ, (∀ β, c ⬝ᵥ (X *ᵥ β) = l ⬝ᵥ β) →
          risk v a ≤ risk v c ∧ (risk v a = risk v c → c = a)) ∧
        ∀ y : ι → ℝ, ∃ b : κ → ℝ, l ⬝ᵥ b = a ⬝ᵥ y ∧
          ∀ t, cost v (y-X *ᵥ b) ≤ cost v (y-X *ᵥ t) ∧
            (cost v (y-X *ᵥ b) = cost v (y-X *ᵥ t) → t = b) := by
  refine ⟨?_, moments v hv, fun _ => mean v hv, ?_⟩
  · norm_num [weights,total,risk,Fin.sum_univ_two, funext_iff, Fin.forall_fin_two]
  intro X hx l
  obtain ⟨a,ha,hc,hy⟩ := blue v hv X hx l
  refine ⟨a,ha,?_,?_⟩
  · intro c h
    have p (i : ι) (_ : i ∈ univ) := mul_nonneg (sq_nonneg ((c-a) i)) (hv i).le
    rw [hc c h]
    refine ⟨le_add_of_nonneg_right (sum_nonneg p), fun he => ?_⟩
    have z : risk v (c-a) = 0 := by linarith
    apply sub_eq_zero.mp
    funext i
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg p).mp z i (mem_univ i))).resolve_right (hv i).ne')
  · intro y
    obtain ⟨b,hb,h⟩ := hy y
    refine ⟨b,hb,fun t => ?_⟩
    have p (i : ι) (_ : i ∈ univ) :=
      mul_nonneg (one_div_pos.mpr (hv i)).le (sq_nonneg ((X *ᵥ (b-t)) i))
    rw [h t]
    refine ⟨le_add_of_nonneg_right (sum_nonneg p), fun he => ?_⟩
    have z : cost v (X *ᵥ (b-t)) = 0 := by linarith
    symm
    apply sub_eq_zero.mp
    apply mulVec_injective_iff.mpr hx
    rw [mulVec_zero]
    funext i
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg p).mp z i (mem_univ i))).resolve_left
      (one_div_pos.mpr (hv i)).ne')

end
end Arche.Lessons.Astra.ProbLine3.Instruments

