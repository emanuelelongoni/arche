import Mathlib
import Arche.Lessons.RiemannIntegral.Classes

noncomputable section
namespace Arche.Lessons.RiemannIntegral.Fundamental
open Set Defs Rules
variable {a b d : ℝ} {f g : ℝ → ℝ}

def area (f : ℝ → ℝ) (a x : ℝ) := integral f a x

lemma constInt (c : ℝ) (e : a < b) : integral (fun _ => c) a b = c*(b-a) := by
  obtain ⟨A,B⟩ := enclosure (f := fun _ => c)
    ⟨|c|,fun _ _ => le_rfl⟩ (.one e)
  have L := le_lo (f := fun _ => c) e.le (fun _ _ => le_rfl)
  have U := hi_le (f := fun _ => c) e.le (fun _ _ => le_rfl)
  exact le_antisymm (B.trans (mul_le_mul_of_nonneg_right U (sub_nonneg.mpr e.le)))
    ((mul_le_mul_of_nonneg_right L (sub_nonneg.mpr e.le)).trans A)

lemma prefixInt (h : Integrable f a b) (l : a < d) (r : d ≤ b) : Integrable f a d := by
  rcases r.eq_or_lt with rfl|R
  · exact h
  exact ((splitAtPoint l R h.1).1.mp h).1

lemma increment (h : Integrable f a b) {x y : ℝ} (l : a ≤ x) (r : y ≤ b) (e : x < y) :
    Integrable f x y ∧ area f a y - area f a x = integral f x y := by
  have K := prefixInt h (l.trans_lt e) r
  unfold area
  rcases l.eq_or_lt with rfl|L
  · exact ⟨K,by simp⟩
  have S := splitAtPoint L e K.1
  exact ⟨(S.1.mp K).2,by rw [S.2 K]; ring⟩

lemma bound (h : Integrable f a b) (e : a < b) {M : ℝ}
    (H : ∀ t ∈ Icc a b, |f t| ≤ M) : |integral f a b| ≤ M*(b-a) := by
  obtain ⟨k,K⟩ := absolute h
  rw [← constInt M e]
  exact K.trans (mono k (Classes.continuous e continuousOn_const) H)

lemma strip (h : Integrable f a b) {x y c M : ℝ} (l : a ≤ x) (r : y ≤ b) (e : x < y)
    (H : ∀ t ∈ Icc x y, |f t - c| ≤ M) :
    |area f a y - area f a x - c*(y-x)| ≤ M*(y-x) := by
  obtain ⟨k,K⟩ := increment h l r e
  obtain ⟨j,J⟩ := Rules.add k
    (Classes.continuous e (continuousOn_const (c := -c)))
  have P := bound j e (M := M) (by intro t ht; simpa [sub_eq_add_neg] using H t ht)
  rw [J,constInt _ e,neg_mul] at P
  rw [K,sub_eq_add_neg (integral f x y)]
  exact P

lemma bothWays (h : Integrable f a b) {x y c M : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (H : ∀ t ∈ Icc a b, |t-x| ≤ |y-x| → |f t - c| ≤ M) :
    |area f a y - area f a x - c*(y-x)| ≤ M*|y-x| := by
  rcases lt_trichotomy x y with e|e|e
  · rw [abs_of_pos (sub_pos.mpr e)]
    apply strip h hx.1 hy.2 e
    intro t ht
    apply H t (Icc_subset_Icc hx.1 hy.2 ht)
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1),abs_of_pos (sub_pos.mpr e)]
    linarith [ht.2]
  · subst y; simp
  · rw [abs_sub_comm y x,abs_of_pos (sub_pos.mpr e),← abs_neg,
      show -(area f a y - area f a x - c*(y-x)) = area f a x - area f a y - c*(x-y) by ring]
    apply strip h hy.1 hx.2 e
    intro t ht
    apply H t (Icc_subset_Icc hy.1 hx.2 ht)
    rw [abs_sub_comm t x,abs_sub_comm y x,abs_of_nonneg (sub_nonneg.mpr ht.2),
      abs_of_pos (sub_pos.mpr e)]
    linarith [ht.1]

/-- ana.integral.fundamental-one.proof, continuity and the relative derivative. -/
theorem first (h : Integrable f a b) :
    ContinuousOn (area f a) (Icc a b) ∧ ∀ x ∈ Icc a b, ContinuousWithinAt f (Icc a b) x →
      HasDerivWithinAt (area f a) (f x) (Icc a b) x := by
  constructor
  · obtain ⟨M,H⟩ := h.1
    intro x hx
    have N : 0 ≤ M := (abs_nonneg _).trans (H x hx)
    apply Metric.continuousWithinAt_iff.mpr
    intro ε E
    refine ⟨ε/(M+1),by positivity,?_⟩
    intro y hy Y
    rw [Real.dist_eq] at Y ⊢
    have P := bothWays h (c := 0) (M := M) hx hy
      (fun t ht _ => by simpa using H t ht)
    rw [zero_mul,sub_zero] at P
    linarith [(lt_div_iff₀ (by positivity : 0 < M+1)).mp Y,abs_nonneg (y-x)]
  · intro x hx C
    rw [hasDerivWithinAt_iff_tendsto_slope,Metric.tendsto_nhdsWithin_nhds]
    intro ε E
    obtain ⟨δ,D,H⟩ := Metric.continuousWithinAt_iff.mp C _ (half_pos E)
    refine ⟨δ,D,?_⟩
    intro y hy Y
    have N : y-x ≠ 0 := sub_ne_zero.mpr (show y ≠ x from hy.2)
    have P := bothWays h (c := f x) (M := ε/2) hx hy.1 (by
      intro t ht T
      rw [← Real.dist_eq] at *
      exact (H ht (T.trans_lt Y)).le)
    rw [Real.dist_eq,slope_def_field,div_sub' N,mul_comm (y-x) (f x),abs_div]
    exact ((div_le_iff₀ (abs_pos.mpr N)).mpr P).trans_lt (half_lt_self E)


/-- ana.integral.fundamental-two.proof, the mean value theorem on each piece. -/
theorem second (h : Integrable f a b) (F : ℝ → ℝ)
    (H : ∀ t ∈ Icc a b, HasDerivWithinAt F (f t) (Icc a b) t) :
    integral f a b = F b - F a := by
  apply h.unique
  intro p
  have B := h.1
  clear h
  induction p with
  | @one x y e =>
    have C : ContinuousOn F (Icc x y) := fun t ht => (H t ht).continuousWithinAt
    obtain ⟨z,hz,Z⟩ := exists_hasDerivAt_eq_slope F f e C
      (fun t ht => (H t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    obtain ⟨L,U⟩ := B.bounds (Ioo_subset_Icc_self hz)
    rw [← (eq_div_iff (sub_ne_zero.mpr e.ne')).mp Z]
    exact ⟨mul_le_mul_of_nonneg_right L (sub_nonneg.mpr e.le),
      mul_le_mul_of_nonneg_right U (sub_nonneg.mpr e.le)⟩
  | join p q l r =>
    obtain ⟨A,C⟩ := l (fun t ht => (H t (Icc_subset_Icc le_rfl q.lt.le ht)).mono
      (Icc_subset_Icc le_rfl q.lt.le)) (B.sub le_rfl q.lt.le)
    obtain ⟨D,E⟩ := r (fun t ht => (H t (Icc_subset_Icc p.lt.le le_rfl ht)).mono
      (Icc_subset_Icc p.lt.le le_rfl)) (B.sub p.lt.le le_rfl)
    change lower f p + lower f q ≤ _ ∧ _ ≤ upper f p + upper f q
    constructor <;> linarith

def Primitive (F f : ℝ → ℝ) (a b : ℝ) :=
  ∀ t ∈ Icc a b, HasDerivWithinAt F (f t) (Icc a b) t

/-- ana.integral.antiderivative.proof, use the area primitive and zero derivative. -/
theorem antiderivative (e : a < b) (h : ContinuousOn f (Icc a b)) :
    Primitive (area f a) f a b ∧
    (∀ F G, Primitive F f a b → Primitive G f a b →
      ∃ c : ℝ, ∀ t ∈ Icc a b, F t - G t = c) ∧
    ∀ F, Primitive F f a b → integral f a b = F b - F a := by
  have A : Primitive (area f a) f a b :=
    fun t ht => (first (Classes.continuous e h)).2 t ht (h t ht)
  have diff (F G : ℝ → ℝ) (P : Primitive F f a b) (Q : Primitive G f a b) :
      ∃ c : ℝ, ∀ t ∈ Icc a b, F t - G t = c := by
    have Z (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt (F-G) 0 (Icc a b) t := by
      simpa only [sub_self] using (P t ht).sub (Q t ht)
    exact ⟨F a - G a,constant_of_derivWithin_zero
      (fun t ht => (Z t ht).differentiableWithinAt)
      (fun t ht => (Z t (Ico_subset_Icc_self ht)).derivWithin
        (uniqueDiffOn_Icc e t (Ico_subset_Icc_self ht)))⟩
  refine ⟨A,diff,fun F P => ?_⟩
  obtain ⟨c,C⟩ := diff F (area f a) P A
  have L := C a (left_mem_Icc.mpr e.le)
  have R := C b (right_mem_Icc.mpr e.le)
  simp only [area,integral_self] at L R
  linarith

end Arche.Lessons.RiemannIntegral.Fundamental
