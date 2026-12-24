import Arche.Lessons.CircleInversion.Coaxal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! geo.inversion.descartes.proof: Descartes' equation by inverting the table of inner products. -/

noncomputable section
namespace Arche.Lessons.CircleInversion.Descartes

open Complex OnePoint Shared Touching Coaxal Matrix

/-- Four oriented circles that touch pairwise and have pairwise disjoint interiors. -/
def Config (v : Fin 4 → E) : Prop :=
  (∀ i, Oriented (v i)) ∧ (∀ i j, i ≠ j → Touch (K (v i)) (K (v j))) ∧
    ∀ i j, i ≠ j → Disjoint (D (v i)) (D (v j))

/-! ### Step 1 -/

/-- The matrix with all entries `1`. -/
def U : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun _ _ => 1

lemma U_sq : U * U = (4 : ℝ) • U := by
  ext i j; simp [U, Matrix.mul_apply]

def G (v : Fin 4 → E) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => form (v i) (v j)

lemma off_diagonal {v : Fin 4 → E} (h : Config v) {i j : Fin 4} (hij : i ≠ j) :
    form (v i) (v j) = -1 :=
  (touch_form (h.1 i) (h.1 j) (h.2.1 i j hij) (h.2.2 i j hij)).1

lemma table {v : Fin 4 → E} (h : Config v) : G v = (2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - U := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have : form (v i) (v i) = 1 := h.1 i
    simp [G, U, this]; norm_num
  · simp [G, U, off_diagonal h hij, Matrix.one_apply_ne hij]

/-- The inverse of the table. -/
def Gi : Matrix (Fin 4) (Fin 4) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - (1 / 4 : ℝ) • U

lemma table_inverse {v : Fin 4 → E} (h : Config v) : G v * Gi = 1 := by
  rw [table h, Gi, sub_mul, mul_sub, mul_sub]
  simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, U_sq, smul_smul]
  module

/-! ### Step 2 -/

/-- The rows are the coordinates `(k, x, y, m)` of the four vectors. -/
def V (v : Fin 4 → E) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i => ![(v i).1, (v i).2.1.re, (v i).2.1.im, (v i).2.2]

/-- The matrix of the form. -/
def Q : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, -1/2; 0, 1, 0, 0; 0, 0, 1, 0; -1/2, 0, 0, 0]
def Qi : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, -2; 0, 1, 0, 0; 0, 0, 1, 0; -2, 0, 0, 0]

lemma Qi_Q : Qi * Q = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Qi, Q, Matrix.mul_apply, Fin.sum_univ_four]

lemma V_Q_V (v : Fin 4 → E) : V v * Q * (V v)ᵀ = G v := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, V, Q, G, Matrix.of_apply,
    form_eq]
  simp
  ring

lemma inverted {v : Fin 4 → E} (h : Config v) : (V v)ᵀ * Gi * V v = Qi := by
  have h1 : V v * (Q * (V v)ᵀ * Gi) = 1 := by
    rw [← table_inverse h, ← V_Q_V]; simp only [Matrix.mul_assoc]
  have h2 : Q * (V v)ᵀ * Gi * V v = 1 := mul_eq_one_comm.mp h1
  calc (V v)ᵀ * Gi * V v = Qi * Q * ((V v)ᵀ * Gi * V v) := by rw [Qi_Q, one_mul]
    _ = Qi * (Q * (V v)ᵀ * Gi * V v) := by simp only [Matrix.mul_assoc]
    _ = Qi := by rw [h2, mul_one]

/-- The entry for two columns. -/
lemma entry {v : Fin 4 → E} (h : Config v) (e f : Fin 4) :
    1 / 2 * ∑ j, V v j e * V v j f - 1 / 4 * ((∑ j, V v j e) * ∑ j, V v j f) = Qi e f := by
  rw [← inverted h]
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Gi, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, U, Matrix.of_apply, smul_eq_mul]
  simp
  ring

lemma descartes_curvatures {v : Fin 4 → E} (h : Config v) :
    (∑ j, (v j).1) ^ 2 = 2 * ∑ j, (v j).1 ^ 2 := by
  have := entry h 0 0
  simp only [V, Qi, Matrix.of_apply, Fin.sum_univ_four] at this ⊢
  simp at this
  linarith

lemma descartes_centres {v : Fin 4 → E} (h : Config v) :
    (∑ j, (v j).2.1) ^ 2 = 2 * ∑ j, (v j).2.1 ^ 2 := by
  have xx := entry h 1 1
  have yy := entry h 2 2
  have xy := entry h 1 2
  simp only [V, Qi, Matrix.of_apply, Fin.sum_univ_four] at xx yy xy ⊢
  simp at xx yy xy
  apply Complex.ext
  · simp [sq]; linarith
  · simp [sq]; linarith

/-! ### Step 3 -/

/-- Replace `v i` by twice the sum of the others minus `v i`. -/
def exchange (i : Fin 4) (v : Fin 4 → E) : Fin 4 → E :=
  Function.update v i ((2 : ℝ) • (∑ j ∈ Finset.univ.erase i, v j) - v i)

/-- The mirror of the exchange. -/
def mirror (i : Fin 4) (v : Fin 4 → E) : E :=
  (1 / 2 : ℝ) • (v i - ∑ j ∈ Finset.univ.erase i, v j)

lemma sum_others (i : Fin 4) (v : Fin 4 → E) :
    ∑ j ∈ Finset.univ.erase i, v j = (∑ j, v j) - v i := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]

lemma form_sum {v : Fin 4 → E} (h : Config v) (j : Fin 4) : form (∑ l, v l) (v j) = -2 := by
  have e (l : Fin 4) : form (v l) (v j) = (2 : ℝ) * (if l = j then 1 else 0) - 1 := by
    have := congrFun (congrFun (table h) l) j
    simpa [G, U, Matrix.one_apply] using this
  rw [Fin.sum_univ_four, form_add_left, form_add_left, form_add_left, e, e, e, e]
  fin_cases j <;> norm_num

lemma form_mirror {v : Fin 4 → E} (h : Config v) (i j : Fin 4) :
    form (mirror i v) (v j) = if j = i then 2 else 0 := by
  have e : mirror i v = v i - (1 / 2 : ℝ) • ∑ l, v l := by rw [mirror, sum_others]; module
  rw [e, form_sub_left, form_smul_left, form_sum h]
  by_cases hij : j = i
  · subst hij; rw [show form (v j) (v j) = 1 from h.1 j, ite_eq_left rfl]; norm_num
  · rw [off_diagonal h (Ne.symm hij), ite_eq_right hij]; norm_num

lemma mirror_oriented {v : Fin 4 → E} (h : Config v) (i : Fin 4) : Oriented (mirror i v) := by
  have e : form (mirror i v) (∑ l, v l) = 2 := by
    rw [Fin.sum_univ_four, form_add_right, form_add_right, form_add_right, form_mirror h,
      form_mirror h, form_mirror h, form_mirror h]
    fin_cases i <;> norm_num
  have e' : mirror i v = v i - (1 / 2 : ℝ) • ∑ l, v l := by rw [mirror, sum_others]; module
  rw [Oriented]
  nth_rw 2 [e']
  rw [form_sub_right, form_smul_right, e, form_mirror h, ite_eq_left rfl]; norm_num

/-- The reflection fixes three of the vectors and exchanges the fourth one. -/
lemma sigma_mirror {v : Fin 4 → E} (h : Config v) (i j : Fin 4) :
    sigma (mirror i v) (v j) = exchange i v j := by
  rw [sigma, form_comm, form_mirror h]
  by_cases hij : j = i
  · subst hij
    rw [ite_eq_left rfl, exchange, Function.update_self, mirror, sum_others]; module
  · rw [ite_eq_right hij, exchange, Function.update_of_ne hij]; simp

lemma config_exchange {v : Fin 4 → E} (h : Config v) (i : Fin 4) : Config (exchange i v) := by
  have hn := mirror_oriented h i
  have hb := (invVec_invol hn).bijective
  refine ⟨fun j => ?_, fun j l hjl => ?_, fun j l hjl => ?_⟩
  · rw [← sigma_mirror h]; exact sigma_oriented hn (h.1 j)
  · rw [← sigma_mirror h, ← sigma_mirror h, ← image_K hn, ← image_K hn, touch_image hb]
    exact h.2.1 j l hjl
  · rw [← sigma_mirror h, ← sigma_mirror h, ← image_D hn, ← image_D hn,
      Set.disjoint_image_iff hb.1]
    exact h.2.2 j l hjl

lemma sum_point {v : Fin 4 → E} (h : Config v) {j l : Fin 4} (hjl : j ≠ l) {z : Plane}
    (h1 : z ∈ K (v j)) (h2 : z ∈ K (v l)) : ∃ t : ℝ, t ≠ 0 ∧ v j + v l = t • p z := by
  obtain ⟨t, ht⟩ :=
    (touch_form (h.1 j) (h.1 l) (h.2.1 j l hjl) (h.2.2 j l hjl)).2 z h1 h2
  refine ⟨t, ?_, ht⟩
  rintro rfl
  rw [zero_smul] at ht
  refine (h.2.1 j l hjl).1 ?_
  rw [eq_neg_of_add_eq_zero_left ht, K_neg]

/-- The touching points of the other three circles lie on the mirror. -/
lemma point_on_mirror {v : Fin 4 → E} (h : Config v) {i j l : Fin 4} (hj : j ≠ i) (hl : l ≠ i)
    (hjl : j ≠ l) {z : Plane} (h1 : z ∈ K (v j)) (h2 : z ∈ K (v l)) : z ∈ K (mirror i v) := by
  obtain ⟨t, ht, e⟩ := sum_point h hjl h1 h2
  have : form (mirror i v) (t • p z) = 0 := by
    rw [← e, form_add_right, form_mirror h, form_mirror h, ite_eq_right hj, ite_eq_right hl, add_zero]
  rw [form_smul_right] at this
  exact (mul_eq_zero.mp this).resolve_left ht

/-- No point lies on three of the circles: move it to `∞`; then there are three half-planes with
parallel boundaries, and each two have opposite directions. -/
lemma no_triple_point {v : Fin 4 → E} (h : Config v) {j l m : Fin 4} (hjl : j ≠ l) (hjm : j ≠ m)
    (hlm : l ≠ m) {z : Plane} (h1 : z ∈ K (v j)) (h2 : z ∈ K (v l)) (h3 : z ∈ K (v m)) : False := by
  obtain ⟨J, S, -, -, hz, hS, hKS, lin, s, -, hs⟩ := exists_move z
  have opp {a b : Fin 4} (hab : a ≠ b) (ha : z ∈ K (v a)) (hb : z ∈ K (v b)) :
      (S (v a)).2.1 + (S (v b)).2.1 = 0 := by
    obtain ⟨t, -, e⟩ := sum_point h hab ha hb
    have e1 : S (v a + v b) = S (v a) + S (v b) := by simpa using lin 1 1 (v a) (v b)
    have e2 : S (t • p z) = t • S (p z) := by simpa using lin t 0 (p z) 0
    rw [e, e2, hs] at e1
    have := congrArg (fun u : E => u.2.1) e1
    simpa using this.symm
  have a := opp hjl h1 h2
  have b := opp hjm h1 h3
  have c := opp hlm h2 h3
  have hw : (S (v j)).2.1 = 0 := by linear_combination (a + b - c) / 2
  have k : (S (v j)).1 = 0 := by
    have : (∞ : Plane) ∈ K (S (v j)) := by
      rw [← hKS, ← hz]; exact Set.mem_image_of_mem _ h1
    rw [mem_K, form_p_infty] at this; linarith
  exact w_ne_zero (hS _ (h.1 j)) k hw

/-- Two generalised circles with three different common points are equal. -/
lemma eq_of_three {C C' : Set Plane} (h : GenCircle C) (h' : GenCircle C') {x y z : Plane}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hx : x ∈ C ∩ C') (hy : y ∈ C ∩ C')
    (hz : z ∈ C ∩ C') : C = C' := by
  by_contra hne
  obtain ⟨u, ou, rfl⟩ := exists_oriented h
  obtain ⟨u', ou', rfl⟩ := exists_oriented h'
  have le : (K u ∩ K u').encard ≤ 2 := by
    obtain ⟨c2, c1, c0⟩ := count ou ou' hne
    rcases lt_trichotomy |form u u'| 1 with g | g | g
    · rw [c2 g]
    · rw [c1 g]; norm_num
    · rw [c0 g]; norm_num
  have three : ({x, y, z} : Set Plane).encard = 3 := by
    rw [Set.encard_eq_three]; exact ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have sub : ({x, y, z} : Set Plane) ⊆ K u ∩ K u' := by
    rintro w (rfl | rfl | rfl) <;> assumption
  have := (Set.encard_le_encard sub).trans le
  rw [three] at this
  norm_num at this

/-- `C` contains the points at which two of the three circles other than `v i` touch. -/
def ThroughPoints (v : Fin 4 → E) (i : Fin 4) (C : Set Plane) : Prop :=
  ∀ j l z, j ≠ i → l ≠ i → j ≠ l → z ∈ K (v j) → z ∈ K (v l) → z ∈ C

/-- There is exactly one generalised circle through the three points, and the inversion in it sends
the circle of `v i` to the new circle. -/
lemma exchange_inversion {v : Fin 4 → E} (h : Config v) (i : Fin 4) :
    (∃! C, GenCircle C ∧ ThroughPoints v i C) ∧
    ∀ C I, GenCircle C → ThroughPoints v i C → InversionIn C I →
      I '' K (v i) = K (exchange i v i) := by
  have hn := mirror_oriented h i
  have thr : ThroughPoints v i (K (mirror i v)) := fun j l z hj hl hjl =>
    point_on_mirror h hj hl hjl
  have uniq : ∀ C, GenCircle C ∧ ThroughPoints v i C → C = K (mirror i v) := by
    rintro C ⟨hC, hT⟩
    have others : ∀ i : Fin 4, ∃ j l m : Fin 4,
        j ≠ i ∧ l ≠ i ∧ m ≠ i ∧ j ≠ l ∧ j ≠ m ∧ l ≠ m := by decide
    obtain ⟨j, l, m, hj, hl, hm, hjl, hjm, hlm⟩ := others i
    obtain ⟨x, ⟨x1, x2⟩, -⟩ := (h.2.1 j l hjl).2
    obtain ⟨y, ⟨y1, y2⟩, -⟩ := (h.2.1 j m hjm).2
    obtain ⟨z, ⟨z1, z2⟩, -⟩ := (h.2.1 l m hlm).2
    refine eq_of_three hC (K_genCircle hn) (x := x) (y := y) (z := z) ?_ ?_ ?_
      ⟨hT _ _ _ hj hl hjl x1 x2, thr _ _ _ hj hl hjl x1 x2⟩
      ⟨hT _ _ _ hj hm hjm y1 y2, thr _ _ _ hj hm hjm y1 y2⟩
      ⟨hT _ _ _ hl hm hlm z1 z2, thr _ _ _ hl hm hlm z1 z2⟩
    · rintro rfl; exact no_triple_point h hjl hjm hlm x1 x2 y2
    · rintro rfl; exact no_triple_point h hjl hjm hlm x1 x2 z2
    · rintro rfl; exact no_triple_point h hjl hjm hlm y1 z1 y2
  refine ⟨⟨_, ⟨K_genCircle hn, thr⟩, uniq⟩, fun C I hC hT hI => ?_⟩
  rw [uniq C ⟨hC, hT⟩] at hI
  rw [eq_invVec hn hI, image_K hn, sigma_mirror h]

/-! ### Step 4 -/

/-- The quadruples that arise by repeated exchanges. -/
inductive Reach (v : Fin 4 → E) : (Fin 4 → E) → Prop
  | start : Reach v v
  | step (i : Fin 4) {u : Fin 4 → E} : Reach v u → Reach v (exchange i u)

lemma curvature_exchange (i : Fin 4) (v : Fin 4 → E) :
    (exchange i v i).1 = 2 * (∑ j ∈ Finset.univ.erase i, (v j).1) - (v i).1 := by
  rw [exchange, Function.update_self]; simp [Prod.fst_sum]

lemma integers {v : Fin 4 → E} (h : Config v) (hk : ∀ j, ∃ m : ℤ, (v j).1 = m) {u : Fin 4 → E}
    (hu : Reach v u) : Config u ∧ ∀ j, ∃ m : ℤ, (u j).1 = m := by
  induction hu with
  | start => exact ⟨h, hk⟩
  | step i _ ih =>
    refine ⟨config_exchange ih.1 i, fun j => ?_⟩
    by_cases hij : j = i
    · subst hij
      choose m hm using ih.2
      exact ⟨2 * (∑ l ∈ Finset.univ.erase j, m l) - m j, by
        rw [curvature_exchange, Finset.sum_congr rfl fun l _ => hm l, hm]; push_cast; rfl⟩
    · rw [exchange, Function.update_of_ne hij]; exact ih.2 j

/-- geo.inversion.descartes.proof. The indices `1, 2, 3, 4` of the prose are `0, 1, 2, 3` here;
(c) is stated for the exchange of any of the four circles, and `exchange 3 v` is the prose case. -/
theorem descartes {v : Fin 4 → E} (h : Config v) :
    (∀ j, (v j).1 ≠ 0 → K (v j) = circle ((1 / (v j).1 : ℝ) • (v j).2.1) (1 / |(v j).1|)) ∧
    ((v 0).1 + (v 1).1 + (v 2).1 + (v 3).1) ^ 2 =
      2 * ((v 0).1 ^ 2 + (v 1).1 ^ 2 + (v 2).1 ^ 2 + (v 3).1 ^ 2) ∧
    ((v 0).2.1 + (v 1).2.1 + (v 2).2.1 + (v 3).2.1) ^ 2 =
      2 * ((v 0).2.1 ^ 2 + (v 1).2.1 ^ 2 + (v 2).2.1 ^ 2 + (v 3).2.1 ^ 2) ∧
    (exchange 3 v = ![v 0, v 1, v 2, (2 : ℝ) • (v 0 + v 1 + v 2) - v 3] ∧
      ∀ i, Config (exchange i v) ∧
        (∀ j l m z z', j ≠ l → j ≠ m → l ≠ m → z ∈ K (v j) → z ∈ K (v l) →
          z' ∈ K (v j) → z' ∈ K (v m) → z ≠ z') ∧
        (∃! C, GenCircle C ∧ ThroughPoints v i C) ∧
        ∀ C I, GenCircle C → ThroughPoints v i C → InversionIn C I →
          I '' K (v i) = K (exchange i v i)) ∧
    ((∀ j, ∃ m : ℤ, (v j).1 = m) → ∀ u, Reach v u → ∀ j, ∃ m : ℤ, (u j).1 = m) := by
  refine ⟨fun j hj => K_circle (h.1 j) hj, by simpa [Fin.sum_univ_four] using descartes_curvatures h,
    by simpa [Fin.sum_univ_four] using descartes_centres h, ⟨?_, fun i => ⟨config_exchange h i, ?_,
    exchange_inversion h i⟩⟩, fun hk u hu => (integers h hk hu).2⟩
  · ext1 j
    have e : ∑ l ∈ Finset.univ.erase (3 : Fin 4), v l = v 0 + v 1 + v 2 := by
      rw [sum_others, Fin.sum_univ_four]; abel
    fin_cases j
    · simp [exchange, Function.update_of_ne]
    · simp [exchange, Function.update_of_ne]
    · simp [exchange, Function.update_of_ne]
    · change exchange 3 v 3 = _
      rw [exchange, Function.update_self, e]; rfl
  · rintro j l m z z' hjl hjm hlm h1 h2 h3 h4 rfl
    exact no_triple_point h hjl hjm hlm h1 h2 h4

end Arche.Lessons.CircleInversion.Descartes
end
