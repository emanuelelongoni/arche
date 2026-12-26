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
-- Same finite covariance expansion as ThreeAngles2.Degrees.formula.
private lemma formula {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ε : Ω → ι → ℝ) (v : ℝ)
    (hint : ∀ i j, Integrable (fun ω => ε ω i * ε ω j) μ)
    (hcov : ∀ i j, (∫ ω, ε ω i * ε ω j ∂μ) = if i = j then v else 0)
    (Q : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    (∫ ω, ε ω ⬝ᵥ Q (ε ω) ∂μ) = LinearMap.trace ℝ _ Q * v := by
  let A := LinearMap.toMatrix' Q
  have he (ω : Ω) : ε ω ⬝ᵥ Q (ε ω) =
      ∑ i, ∑ j, A i j * (ε ω i * ε ω j) := by
    have hh : Q (ε ω) = A *ᵥ ε ω := by simp [A]
    rw [hh]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    (hint i j).const_mul (A i j))]
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ ι), LinearMap.toMatrix_eq_toMatrix',
    Matrix.trace, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (hint i j).const_mul (A i j))]
  simp [integral_const_mul, hcov, A]
end

theorem expected {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hn : ∀ g, 0 < n g) (h : q < N n) (hq : 2 ≤ q)
    (m v : ℝ) (e : Ω → V n)
    (hint : ∀ i j, Integrable (fun ω => e ω i * e ω j) μ)
    (cov : ∀ i j, (∫ ω, e ω i * e ω j ∂μ) = if i = j then v else 0) :
    (∫ ω, between n (C n m + e ω) / ((q : ℝ)-1) ∂μ) = v ∧
    (∫ ω, withinSS n (C n m + e ω) / ((N n : ℝ)-q) ∂μ) = v := by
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
