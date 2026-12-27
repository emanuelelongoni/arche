import Arche.Lessons.Astra.ClaimsDevChemShapesOneFormOutOfThePlane2.Counting
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevChemShapesOneFormOutOfThePlane2.Rectangle

abbrev I := Fin 2 × Fin 2
abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev L := E ≃ₗᵢ[ℝ] E
def s (i : Fin 2) : ℝ := if i = 0 then 1 else -1
def P (a b : ℝ) (i : I) : E := !₂[s i.1*a,s i.2*b,0]
lemma s2 (i : Fin 2) : s i * s i = 1 := by fin_cases i <;> norm_num [s]
lemma smul (i j : Fin 2) : s (i+j) = s i * s j := by fin_cases i <;> fin_cases j <;> norm_num [s]

def D (x y z : ℝ) (hx : x*x = 1) (hy : y*y = 1) (hz : z*z = 1) : L where
  toFun v := !₂[x*v 0,y*v 1,z*v 2]
  invFun v := !₂[x*v 0,y*v 1,z*v 2]
  left_inv v := by ext i; fin_cases i <;> simp [← mul_assoc,hx,hy,hz]
  right_inv v := by ext i; fin_cases i <;> simp [← mul_assoc,hx,hy,hz]
  map_add' v w := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' k v := by ext i; fin_cases i <;> simp <;> ring
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_succ]
    simp [mul_pow,show x^2=1 by rwa [sq],show y^2=1 by rwa [sq],show z^2=1 by rwa [sq]]

def direction (F : E ≃ᵢ E) := LinearMap.det F.toRealLinearIsometryEquiv.toLinearEquiv.toLinearMap

lemma dir_comp (F G : E ≃ᵢ E) : direction (F.trans G) = direction G * direction F := by
  have e : (F.trans G).toRealLinearIsometryEquiv =
      F.toRealLinearIsometryEquiv.trans G.toRealLinearIsometryEquiv := by
    ext v : 1
    rw [LinearIsometryEquiv.trans_apply,IsometryEquiv.toRealLinearIsometryEquiv_apply F,
      map_sub,IsometryEquiv.toRealLinearIsometryEquiv_apply,IsometryEquiv.toRealLinearIsometryEquiv_apply,
      IsometryEquiv.toRealLinearIsometryEquiv_apply]
    simp [IsometryEquiv.trans_apply]
  unfold direction
  rw [e]
  exact LinearMap.det_comp _ _

lemma diag_dir (x y z : ℝ) (hx : x*x = 1) (hy : y*y = 1) (hz : z*z = 1) :
    direction (D x y z hx hy hz).toIsometryEquiv = x*y*z := by
  have e (T : L) : T.toIsometryEquiv.toRealLinearIsometryEquiv = T := by
    ext v : 1
    rw [IsometryEquiv.toRealLinearIsometryEquiv_apply]
    change T v - T 0 = _
    rw [map_zero,sub_zero]
  rw [direction,e,← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply,D]

def turn (k : I) : E ≃ᵢ E :=
  (D (s k.1) (s k.2) (s k.1 * s k.2) (s2 _) (s2 _) (by rw [mul_mul_mul_comm,s2,s2,one_mul])).toIsometryEquiv

lemma proper (k : I) : direction (turn k) = 1 := by
  rw [turn,diag_dir,mul_mul_mul_comm,s2,s2,one_mul]

lemma move (k i : I) (a b : ℝ) : turn k (P a b i) = P a b (k+i) := by
  ext j; fin_cases j <;> simp [turn,D,P,smul,mul_assoc]

def distSq (a b : ℝ) (d : I) := (if d.1 = 0 then 0 else 4*a^2) + (if d.2 = 0 then 0 else 4*b^2)

lemma lengths (i j : I) (a b : ℝ) : dist (P a b i) (P a b j) ^ 2 = distSq a b (i+j) := by
  rw [dist_eq_norm_sub,EuclideanSpace.norm_sq_eq]
  obtain ⟨u,v⟩ := i
  obtain ⟨w,x⟩ := j
  fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases x <;>
    norm_num [P,s,Fin.sum_univ_succ,distSq] <;> ring

lemma distinct {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) : Function.Injective (distSq a b) := by
  have h : a^2 ≠ b^2 := fun e => hab ((sq_eq_sq₀ ha.le hb.le).mp e)
  have h2 := sq_pos_of_pos hb
  have h' := sq_pos_of_pos ha
  rintro ⟨u,v⟩ ⟨w,x⟩ e
  fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases x <;>
    first | rfl | (norm_num [distSq] at e; first | linarith | (exfalso; apply h; linarith))

def Realized (a b : ℝ) (σ : Equiv.Perm I) :=
  ∃ F : E ≃ᵢ E, direction F = 1 ∧ ∀ i, F (P a b i) = P a b (σ i)

lemma action {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (σ : Equiv.Perm I) :
    Realized a b σ ↔ ∃ k, ∀ i, σ i = k+i := by
  constructor
  · rintro ⟨F,_,e⟩
    refine ⟨σ 0,fun i => ?_⟩
    have h : distSq a b (σ 0 + σ i) = distSq a b (0+i) := by
      rw [← lengths,← lengths,← e,← e,F.dist_eq]
    exact (by decide : ∀ k j i : I, k+j = 0+i → j = k+i) _ _ _ (distinct ha hb hab h)
  · rintro ⟨k,e⟩
    exact ⟨turn k,proper k,fun i => (move k i a b).trans (congrArg (P a b) (e i).symm)⟩

def PairEquivalent (a b : ℝ) (i j k l : I) :=
  ∃ σ, Realized a b σ ∧ ((σ i = k ∧ σ j = l) ∨ (σ i = l ∧ σ j = k))

def LabelEquivalent (a b : ℝ) (x y : Equiv.Perm I) :=
  ∃ σ, Realized a b σ ∧ ∀ i, x i = y (σ i)

lemma mirror (a b : ℝ) (M : E ≃ᵢ E) (h : direction M = -1) :
    ∃ T : E ≃ᵢ E, direction T = 1 ∧ ∀ i, T (M (P a b i)) = P a b i := by
  let flip := (D 1 1 (-1) (by norm_num) (by norm_num) (by norm_num)).toIsometryEquiv
  have hf : direction flip = -1 := by unfold flip; rw [diag_dir]; norm_num
  have hm : direction M.symm = -1 := by
    have e := dir_comp M M.symm
    have z : direction (M.trans M.symm) = 1 := by
      have u : (M.trans M.symm).toRealLinearIsometryEquiv = LinearIsometryEquiv.refl ℝ E := by
        ext x : 1
        rw [IsometryEquiv.toRealLinearIsometryEquiv_apply]
        simp
      rw [direction,u]
      exact LinearMap.det_id
    rw [z,h] at e
    linarith
  refine ⟨M.symm.trans flip,by rw [dir_comp,hf,hm]; norm_num,fun i => ?_⟩
  rw [IsometryEquiv.trans_apply,M.symm_apply_apply]
  ext j; fin_cases j <;> simp [flip,D,P]

theorem certificate (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Function.Injective (P a b) ∧
    (∀ σ, Realized a b σ ↔ σ ∈ Counting.shifts) ∧
    (Nat.card {i : I // i ≠ 0} = 3 ∧
      ∀ i j : I, i ≠ j → ∃! d : I, d ≠ 0 ∧ PairEquivalent a b i j 0 d) ∧
    (∀ x y, LabelEquivalent a b x y ↔ Counting.same x y) ∧ Counting.Claim ∧
    (∀ M : E ≃ᵢ E, direction M = -1 → ∃ T : E ≃ᵢ E, direction T = 1 ∧
      ∀ i, T (M (P a b i)) = P a b i) := by
  refine ⟨?_,?_,⟨?_,?_⟩,?_,Counting.count,mirror a b⟩
  · intro i j e
    have h : distSq a b (i+j) = distSq a b (i+i) := by rw [← lengths,← lengths,e]
    exact (add_left_cancel (distinct ha hb hab h)).symm
  · intro σ
    rw [action ha hb hab]
    exact ⟨fun ⟨k,h⟩ => ⟨k,Equiv.ext fun i => (h i).symm⟩,
      fun ⟨k,h⟩ => ⟨k,fun i => DFunLike.congr_fun h.symm i⟩⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · intro i j ne
    refine ⟨i+j,⟨(by decide : ∀ i j : I, i ≠ j → i+j ≠ 0) _ _ ne,Equiv.addLeft i,
      ⟨turn i,proper i,fun l => move i l a b⟩,Or.inl ⟨(by decide : ∀ i : I, i+i = 0) i,rfl⟩⟩,?_⟩
    rintro d ⟨_,σ,hσ,g⟩
    obtain ⟨k,e⟩ := (action ha hb hab σ).mp hσ
    rw [e,e] at g
    exact (by decide : ∀ i j k d : I, (k+i=0 ∧ k+j=d) ∨ (k+i=d ∧ k+j=0) → d=i+j) _ _ _ _ g
  · intro x y
    constructor
    · rintro ⟨σ,hσ,e⟩
      obtain ⟨k,h⟩ := (action ha hb hab σ).mp hσ
      exact ⟨k,fun i => by rw [e,h]⟩
    · rintro ⟨k,h⟩
      exact ⟨Equiv.addLeft k,⟨turn k,proper k,fun i => move k i a b⟩,h⟩

end Arche.Lessons.Astra.ClaimsDevChemShapesOneFormOutOfThePlane2.Rectangle
