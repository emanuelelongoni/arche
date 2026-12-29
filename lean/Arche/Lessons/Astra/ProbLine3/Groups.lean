import Mathlib

namespace Arche.Lessons.Astra.ProbLine3.Groups
open MeasureTheory Module Real
noncomputable section

variable {q : ℕ} (n : Fin q → ℕ)

abbrev I := Σ g, Fin (n g)
abbrev V := I n → ℝ
def N := ∑ g, n g

def X : (Fin q → ℝ) →ₗ[ℝ] V n where
  toFun m i := m i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def C : ℝ →ₗ[ℝ] V n where
  toFun m _ := m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def avg (y : V n) (g : Fin q) := (∑ i : Fin (n g), y ⟨g,i⟩) / n g
def grand (y : V n) := (∑ i, y i) / N n

def P : V n →ₗ[ℝ] V n where
  toFun y := X n (avg n y)
  map_add' a b := by ext i; simp [X,avg,Finset.sum_add_distrib,add_div]
  map_smul' c a := by ext i; simp [X,avg,← Finset.mul_sum,mul_div_assoc]

def P₀ : V n →ₗ[ℝ] V n where
  toFun y := C n (grand n y)
  map_add' a b := by ext i; simp [C,grand,Finset.sum_add_distrib,add_div]
  map_smul' c a := by ext i; simp [C,grand,← Finset.mul_sum,mul_div_assoc]

def between (y : V n) := ∑ g, n g * (avg n y g - grand n y)^2
def withinSS (y : V n) := ∑ g, ∑ i : Fin (n g), (y ⟨g,i⟩ - avg n y g)^2
def ss (y : V n) := y ⬝ᵥ y

lemma cardI : Fintype.card (I n) = N n := by simp [I,N,Fintype.card_sigma]

lemma nest : LinearMap.range (C n) ≤ LinearMap.range (X n) := by
  rintro _ ⟨c,rfl⟩
  exact ⟨fun _ => c,rfl⟩

lemma projection (hn : ∀ g, 0 < n g) :
    finrank ℝ (LinearMap.range (X n)) = q ∧
    LinearMap.IsProj (LinearMap.range (X n)) (P n) ∧
    ∀ y w, w ∈ LinearMap.range (X n) → (y - P n y) ⬝ᵥ w = 0 := by
  have hi : Function.Injective (X n) := by
    intro x y h
    funext g
    exact congrFun h ⟨g,⟨0,hn g⟩⟩
  refine ⟨by rw [LinearMap.finrank_range_of_inj hi]; simp,
    ⟨fun y => ⟨avg n y,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨m,rfl⟩
    funext i
    simp [P,X,avg, Nat.ne_of_gt (hn i.1)]
  · rintro y _ ⟨m,rfl⟩
    rw [dotProduct,Fintype.sum_sigma]
    apply Finset.sum_eq_zero
    intro g _
    change (∑ i : Fin (n g), (y ⟨g,i⟩ - avg n y g) * m g) = 0
    rw [← Finset.sum_mul,Finset.sum_sub_distrib]
    simp [avg, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hn g).ne' : (n g : ℝ) ≠ 0)]

lemma nullProjection (h : q < N n) :
    finrank ℝ (LinearMap.range (C n)) = 1 ∧
    LinearMap.IsProj (LinearMap.range (C n)) (P₀ n) ∧
    ∀ y w, w ∈ LinearMap.range (C n) → (y - P₀ n y) ⬝ᵥ w = 0 := by
  have hn : N n ≠ 0 := by omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (I n) by rw [cardI]; omega)
  have hi : Function.Injective (C n) := fun _ _ e => congrFun e i
  refine ⟨by rw [LinearMap.finrank_range_of_inj hi]; simp,
    ⟨fun y => ⟨grand n y,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨m,rfl⟩
    ext
    simp only [P₀,C,grand,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_const,Finset.card_univ,cardI,nsmul_eq_mul]
    field_simp
  · rintro y _ ⟨m,rfl⟩
    change (∑ i, (y i - grand n y) * m) = 0
    rw [← Finset.sum_mul,Finset.sum_sub_distrib]
    rw [Finset.sum_const, Finset.card_univ, cardI, nsmul_eq_mul, grand,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn), sub_self,zero_mul]

lemma formulas (y : V n) :
    ss n (P n y - P₀ n y) = between n y ∧ ss n (y - P n y) = withinSS n y := by
  simp [ss,dotProduct,Fintype.sum_sigma,P,P₀,C,X,between,withinSS,sq]

lemma splitSS (hn : ∀ g, 0 < n g) (y : V n) :
    ss n (y - P₀ n y) = withinSS n y + between n y := by
  obtain ⟨_,hp,ort⟩ := projection n hn
  have a := ort y (P n y - P₀ n y) ((LinearMap.range (X n)).sub_mem (hp.map_mem y)
    (nest n ⟨grand n y,rfl⟩))
  rw [← (formulas n y).1, ← (formulas n y).2]
  unfold ss
  rw [show y - P₀ n y = y - P n y + (P n y - P₀ n y) by abel,
      add_dotProduct,dotProduct_add,dotProduct_add,a,dotProduct_comm (P n y - P₀ n y),a]
  ring

section
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
-- Expand the input of Q along its coordinate axes, then integrate one column at a time.
private lemma formula {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ε : Ω → ι → ℝ) (v : ℝ)
    (hint : ∀ i j, Integrable (fun ω => ε ω i * ε ω j) μ)
    (hcov : ∀ i j, (∫ ω, ε ω i * ε ω j ∂μ) = if i = j then v else 0)
    (Q : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    (∫ ω, ε ω ⬝ᵥ Q (ε ω) ∂μ) = LinearMap.trace ℝ _ Q * v := by
  let axis (j : ι) : ι → ℝ := Pi.single j 1
  have decomp (x : ι → ℝ) : Q x = ∑ j, x j • Q (axis j) := by
    have de : (∑ j, x j • axis j) = x := by
      funext k
      simp [Finset.sum_apply, axis, Pi.single_apply]
    simp_rw [← map_smul, ← map_sum, de]
  let col (j : ι) (ω : Ω) := ε ω ⬝ᵥ (ε ω j • Q (axis j))
  have expand (j : ι) (ω : Ω) :
      col j ω = ∑ k, ε ω k * ε ω j * Q (axis j) k := by
    simp [col,dotProduct,mul_assoc]
  have ic (j : ι) : Integrable (col j) μ := by
    rw [funext (expand j)]
    exact integrable_finsetSum _ fun k _ => (hint k j).mul_const _
  have ec (j : ι) : ∫ ω, col j ω ∂μ = Q (axis j) j * v := by
    simp_rw [expand]
    rw [integral_finsetSum _ (fun k _ => (hint k j).mul_const (Q (axis j) k))]
    simp [integral_mul_const,hcov,ite_mul,mul_comm]
  simp_rw [decomp (ε _), dotProduct_sum]
  change (∫ ω, ∑ j, col j ω ∂μ) = _
  rw [integral_finsetSum _ (fun j _ => ic j),
      LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ ι), LinearMap.toMatrix_eq_toMatrix']
  simp only [ec, Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix'_apply,axis,Finset.sum_mul]
end

def Unbiased {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (m v : ℝ) (e : Ω → V n) : Prop :=
    (∫ ω, between n (C n m + e ω) / ((q : ℝ)-1) ∂μ) = v ∧
    (∫ ω, withinSS n (C n m + e ω) / ((N n : ℝ)-q) ∂μ) = v

theorem expected {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hn : ∀ g, 0 < n g) (h : q < N n) (hq : 2 ≤ q)
    (m v : ℝ) (e : Ω → V n)
    (hint : ∀ i j, Integrable (fun ω => e ω i * e ω j) μ)
    (cov : ∀ i j, (∫ ω, e ω i * e ω j ∂μ) = if i = j then v else 0) :
    Unbiased n μ m v e := by
  unfold Unbiased
  obtain ⟨r,hp,ort⟩ := projection n hn
  obtain ⟨r₀,hp₀,ort₀⟩ := nullProjection n h
  have mc : C n m ∈ LinearMap.range (C n) := ⟨m,rfl⟩
  have g (z : V n) : between n (C n m + z) = z ⬝ᵥ (P n - P₀ n) z := by
    rw [← (formulas n _).1,map_add,map_add,hp.map_id _ (nest n mc),hp₀.map_id _ mc,
      add_sub_add_left_eq_sub,LinearMap.sub_apply]
    have a := ort z (P n z) (hp.map_mem _)
    have b := ort z (P₀ n z) (nest n (hp₀.map_mem _))
    have c := ort₀ z (P₀ n z) (hp₀.map_mem _)
    rw [sub_dotProduct] at a b c
    unfold ss
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_sub,
      dotProduct_comm (P₀ n z) (P n z)]
    linarith
  have w (z : V n) : withinSS n (C n m + z) =
      z ⬝ᵥ (LinearMap.id - P n : V n →ₗ[ℝ] V n) z := by
    rw [← (formulas n _).2,map_add,hp.map_id _ (nest n mc),add_sub_add_left_eq_sub,
      ss,sub_dotProduct,dotProduct_comm (P n z),ort z _ (hp.map_mem _),sub_zero]
    rfl
  have p₁ : (q : ℝ)-1 ≠ 0 := (sub_pos.mpr (by exact_mod_cast (show 1 < q by omega))).ne'
  have p₂ : (N n : ℝ)-q ≠ 0 := (sub_pos.mpr (by exact_mod_cast h)).ne'
  constructor
  · simp_rw [g,integral_div,formula μ e v hint cov,map_sub,hp.trace,hp₀.trace,r,r₀,Nat.cast_one]
    field_simp
  · simp_rw [w,integral_div,formula μ e v hint cov,map_sub,hp.trace,r,LinearMap.trace_id,
      Module.finrank_pi,cardI]
    field_simp

def fisher (y : V n) :=
  (ss n (P n y - P₀ n y) / ((finrank ℝ (LinearMap.range (X n)) : ℝ) -
    finrank ℝ (LinearMap.range (C n)))) /
  (ss n (y - P n y) / ((Fintype.card (I n) : ℝ) - finrank ℝ (LinearMap.range (X n))))

def Anova (y : V n) : Prop :=
    LinearMap.range (C n) < LinearMap.range (X n) ∧
    finrank ℝ (LinearMap.range (C n)) = 1 ∧ finrank ℝ (LinearMap.range (X n)) = q ∧
    (∀ w ∈ LinearMap.range (X n), (y - P n y) ⬝ᵥ w = 0) ∧
    (∀ w ∈ LinearMap.range (C n), (y - P₀ n y) ⬝ᵥ w = 0) ∧
    ss n (y - P₀ n y) = withinSS n y + between n y ∧
    ss n (P n y - P₀ n y) = between n y ∧ ss n (y - P n y) = withinSS n y ∧
    (withinSS n y ≠ 0 → fisher n y =
      (between n y / ((q : ℝ)-1)) / (withinSS n y / ((N n : ℝ)-q)))

theorem anova (hn : ∀ g, 0 < n g) (h : q < N n) (hq : 2 ≤ q) (y : V n) :
    Anova n y := by
  unfold Anova
  obtain ⟨r,_,o⟩ := projection n hn
  obtain ⟨r₀,_,o₀⟩ := nullProjection n h
  refine ⟨lt_of_le_of_ne (nest n) ?_,r₀,r,o y,o₀ y,splitSS n hn y,(formulas n y).1,
    (formulas n y).2,fun _ => ?_⟩
  · intro he
    rw [he,r] at r₀
    omega
  · rw [fisher,r,r₀,Nat.cast_one,cardI,(formulas n y).1,(formulas n y).2]

abbrev sizes : Fin 2 → ℕ := fun _ => 3
def Y : V sizes := fun i => ![![3,5,7],![8,10,12]] i.1 i.2
def weights : V sizes := X sizes ![-1/3,1/3]
def s2 (y : V sizes) := withinSS sizes y / 4
def se (y : V sizes) := √(s2 y) * √(ss sizes weights)
def width (c : ℝ) (y : V sizes) := c * se y
def interval (c : ℝ) (y : V sizes) :=
  Set.Icc (weights ⬝ᵥ y - width c y) (weights ⬝ᵥ y + width c y)

def Contrast : Prop :=
    weights ∈ LinearMap.range (X sizes) ∧
    ss sizes weights = 2/3 ∧
    (∀ m, weights ⬝ᵥ X sizes m = m 1 - m 0) ∧
    (∀ y, weights ⬝ᵥ y = avg sizes y 1 - avg sizes y 0) ∧
    X sizes ![1,0] ⬝ᵥ X sizes ![0,1] = 0

lemma contrast : Contrast := by
  unfold Contrast
  refine ⟨⟨_,rfl⟩,?_,?_,?_,?_⟩ <;>
    norm_num [ss,dotProduct,Fintype.sum_sigma,sizes,Fin.sum_univ_succ,weights,X,avg] <;>
    intros <;> ring!

def Data : Prop :=
    N sizes = 6 ∧ avg sizes Y = ![5,10] ∧
    P sizes Y = X sizes ![5,10] ∧
    Y - P sizes Y = (fun i => ![-2,0,2] i.2) ∧
    withinSS sizes Y = 16 ∧ s2 Y = 4 ∧
    grand sizes Y = 7.5 ∧ between sizes Y = 37.5 ∧ weights ⬝ᵥ Y = 5

lemma data : Data := by
  unfold Data
  have av : avg sizes Y = ![5,10] := by
    funext g
    fin_cases g <;> norm_num [avg,sizes,Y,Fin.sum_univ_succ]
  have p : P sizes Y = X sizes ![5,10] := congrArg (X sizes) av
  have g : grand sizes Y = 7.5 := by
    norm_num [grand,N,Y,Fintype.sum_sigma,sizes,Fin.sum_univ_succ]
  refine ⟨by simp [N,sizes],av,p,?_,?_⟩
  · rw [p]
    funext i
    obtain ⟨a,b⟩ := i
    change Fin 3 at b
    fin_cases a <;> fin_cases b <;> norm_num [Y,X]
  · rw [contrast.2.2.2.1 Y]
    norm_num [s2,withinSS,between,av,g,sizes,Fin.sum_univ_succ,Y]

def Observed : Prop :=
    fisher sizes Y = 9.375 ∧ fisher sizes Y > 7.71 ∧
    se Y = 2 * √(2/3) ∧ (weights ⬝ᵥ Y / se Y)^2 = fisher sizes Y ∧
    4.5325 < width 2.776 Y ∧ width 2.776 Y < 4.5335 ∧
    0.465 < weights ⬝ᵥ Y - width 2.776 Y ∧ weights ⬝ᵥ Y - width 2.776 Y < 0.475 ∧
    9.525 < weights ⬝ᵥ Y + width 2.776 Y ∧ weights ⬝ᵥ Y + width 2.776 Y < 9.535 ∧
    0 ∉ interval 2.776 Y ∧ 7.705 < (2.776:ℝ)^2 ∧ (2.776:ℝ)^2 < 7.715 ∧
    (∀ c : ℝ, 0 ≤ c → (0 ∉ interval c Y ↔ c^2 < fisher sizes Y))

lemma observed : Observed := by
  unfold Observed
  have d := data
  unfold Data at d
  obtain ⟨hn,_,_,_,hw,hs,_,hb,hc⟩ := d
  have f : fisher sizes Y = 9.375 := by
    rw [(anova sizes (by intro i; exact Nat.zero_lt_succ 2) (by rw [hn]; decide) (by decide) Y).2.2.2.2.2.2.2.2
      (by rw [hw]; norm_num),hw,hb,hn]
    norm_num
  have s : se Y = 2 * √(2/3) := by rw [se,hs,contrast.2.1]; norm_num
  have ps : 0 < se Y := by rw [s]; positivity
  have t : (weights ⬝ᵥ Y / se Y)^2 = fisher sizes Y := by
    rw [hc,s,f,div_pow,mul_pow,sq_sqrt (by norm_num)]
    norm_num
  have sw : (width 2.776 Y)^2 = (2.776:ℝ)^2 * (4*(2/3)) := by
    rw [width,s,mul_pow,mul_pow,sq_sqrt (by norm_num)]
    norm_num
  have pw : 0 < width 2.776 Y := mul_pos (by norm_num) ps
  have lo : 4.5325 < width 2.776 Y := by nlinarith
  have hi : width 2.776 Y < 4.5335 := by nlinarith
  refine ⟨f,by rw [f]; norm_num,s,t,lo,hi,by linarith,by linarith,by linarith,
    by linarith,?_,by norm_num,by norm_num,?_⟩
  · exact fun h => by linarith [show weights ⬝ᵥ Y - width 2.776 Y ≤ 0 from h.1]
  · intro c hp
    rw [← t,hc,sq_lt_sq₀ hp (div_nonneg (by norm_num) ps.le),lt_div_iff₀ ps]
    simp only [interval,hc,width,Set.mem_Icc]
    have := mul_nonneg hp ps.le
    constructor
    · intro h
      by_contra! hh
      exact h ⟨by linarith,by linarith⟩
    · intro h hh
      linarith [hh.1]

theorem two_groups :
    Contrast ∧ Data ∧ Observed ∧
    (∀ (q : ℕ) (n : Fin q → ℕ), (∀ g, 0 < n g) → q < N n → 2 ≤ q →
      ∀ y : V n, Anova n y) ∧
    (∀ (q : ℕ) (n : Fin q → ℕ), (∀ g, 0 < n g) → q < N n → 2 ≤ q →
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (m v : ℝ) (e : Ω → V n),
        (∀ i j, Integrable (fun ω => e ω i * e ω j) μ) →
        (∀ i j, (∫ ω, e ω i * e ω j ∂μ) = if i = j then v else 0) →
        Unbiased n μ m v e) :=
  ⟨contrast,data,observed,fun _ n => anova n,
    fun _ n hn h hq _ _ μ _ m v e => expected n μ hn h hq m v e⟩

end
end Arche.Lessons.Astra.ProbLine3.Groups
