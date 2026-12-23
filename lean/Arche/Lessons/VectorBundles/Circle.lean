import Arche.Lessons.VectorBundles.CircleGlue
import Arche.Lessons.VectorBundles.Homotopy

/-! x.top.bundles.circle.solution. The gluing matrix and step 2 are in `CircleGlue.lean`, and the
paths of matrices of step 3 in `MatrixPaths.lean`. -/

noncomputable section
open Set Topology Matrix unitInterval
namespace Arche.Lessons.VectorBundles.Circle
open Shared Shared.VBundle Cocycles CircleGlue MatrixPaths Projections

universe v w
variable {K : Type*} [RCLike K] {k : ℕ}

/-- x.top.bundles.circle.solution, step 1. The bundle `e^*E` over the interval is trivial by
top.bundles.homotopy (c), and this gives `ψ` and the matrix `g`. -/
theorem exists_glue (E : VBundle.{0, v} K Circle) (hE : E.HasRank k) : Nonempty (Glue E k) := by
  have h : (ContinuousMap.id I).Homotopic (ContinuousMap.const I 0) :=
    ⟨{ toFun := fun z => unitInterval.symm z.1 * z.2
       continuous_toFun := by fun_prop
       map_zero_left := fun t => by ext; simp
       map_one_left := fun t => by ext; simp }⟩
  obtain ⟨l, ⟨f⟩⟩ := Homotopy.isTrivial_of_contraction h (E.pull e)
  obtain rfl : k = l := by
    have := (f.lin 0).finrank_eq
    rw [hE.pull e 0] at this
    exact this.trans (Module.finrank_fin_fun K)
  exact glue_of_iso f.symm

variable {E : VBundle.{0, v} K Circle} {F : VBundle.{0, w} K Circle}

/-- Step 4: a path `b` from `1` to `h⁻¹ g` gives an isomorphism. -/
lemma isom_of_joined (G : Glue E k) (H : Glue F k)
    (h : JoinedIn (Inv K (Fin k)) 1 (H.g⁻¹ * G.g)) : Isom E F := by
  obtain ⟨b, hb⟩ := h
  refine (isom_iff G H).2 ⟨b, b.continuous, hb, ?_⟩
  rw [b.source, b.target, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ H.det.isUnit]

lemma det_quot (G : Glue E k) (H : Glue F k) : (H.g⁻¹ * G.g).det = H.g.det⁻¹ * G.g.det := by
  rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv']

/-- Step 4 for `K = ℂ`: all bundles of the rank `k` are isomorphic. -/
lemma isom_complex {E : VBundle.{0, v} ℂ Circle} {F : VBundle.{0, w} ℂ Circle} (hk : 1 ≤ k)
    (G : Glue E k) (H : Glue F k) : Isom E F := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine isom_of_joined G H (complex_joined _ _ (by simp) ?_)
  rw [det_quot]; exact mul_ne_zero (inv_ne_zero H.det) G.det

/-- Step 4 for `K = ℝ`: only the sign of the determinant matters. -/
lemma isom_real {E : VBundle.{0, v} ℝ Circle} {F : VBundle.{0, w} ℝ Circle} (hk : 1 ≤ k)
    (G : Glue E k) (H : Glue F k) : Isom E F ↔ (0 < G.g.det ↔ 0 < H.g.det) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  constructor
  · intro h
    obtain ⟨b, cb, db, hb⟩ := (isom_iff G H).1 h
    have s := (real_joined _ _ (db 0) (db 1)).1 ⟨⟨⟨b, cb⟩, rfl, rfl⟩, db⟩
    have d := congrArg det hb
    rw [det_mul, det_mul] at d
    have g0 := G.det; have h0 := H.det; have b0 := db 0; have b1 := db 1
    rcases lt_or_gt_of_ne b0 with p | p
    · have p1 : (b 1).det < 0 := lt_of_le_of_ne (not_lt.1 fun q => p.not_gt (s.2 q)) b1
      constructor
      · intro g1
        by_contra hn
        have := mul_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.1 hn) h0) p1
        exact this.not_gt (d ▸ mul_neg_of_neg_of_pos p g1)
      · intro h1
        by_contra hn
        have := mul_pos_of_neg_of_neg p (lt_of_le_of_ne (not_lt.1 hn) g0)
        exact this.not_gt (d ▸ mul_neg_of_pos_of_neg h1 p1)
    · rw [← mul_pos_iff_of_pos_left p, ← d, mul_pos_iff_of_pos_right (s.1 p)]
  · intro h
    refine isom_of_joined G H ((real_joined _ _ (by simp) ?_).2 ?_)
    · rw [det_quot]; exact mul_ne_zero (inv_ne_zero H.det) G.det
    · rw [det_quot, det_one]
      refine iff_of_true one_pos ?_
      rcases lt_or_gt_of_ne H.det with p | p
      · have q : G.g.det < 0 := lt_of_le_of_ne (not_lt.1 fun q => p.not_gt (h.1 q)) G.det
        exact mul_pos_of_neg_of_neg (inv_lt_zero.2 p) q
      · exact mul_pos (inv_pos.2 p) (h.2 p)

/-! ### The two real bundles -/

/-- For the trivial bundle `g = 1`. -/
def trivialGlue (K : Type*) [RCLike K] (k : ℕ) : Glue (trivial K Circle k) k where
  L _ := LinearEquiv.refl K _
  cont := trivial_continuous_iff.2 ⟨e.continuous.comp continuous_fst, continuous_snd⟩
  g := 1
  det := by simp
  ends v := by rw [Matrix.one_mulVec, e_ends]

/-- The matrix of the orthogonal projection onto the line in `ℝ²` that has half the angle of `z`. -/
def halfAngle : C(Circle, Matrix (Fin 2) (Fin 2) ℝ) :=
  ⟨fun z => !![(1 + (z : ℂ).re) / 2, (z : ℂ).im / 2; (z : ℂ).im / 2, (1 - (z : ℂ).re) / 2], by
    refine continuous_matrix fun i j => ?_
    have h1 : Continuous fun z : Circle => (z : ℂ).re :=
      Complex.continuous_re.comp continuous_subtypeVal
    have h2 : Continuous fun z : Circle => (z : ℂ).im :=
      Complex.continuous_im.comp continuous_subtypeVal
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop⟩

/-- The basis vector `(cos πt, sin πt)` of the line over `e(t)`. -/
def m (t : I) : Fin 2 → ℝ := ![Real.cos (Real.pi * t), Real.sin (Real.pi * t)]

lemma m_cont : Continuous m := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [m] <;> fun_prop

unseal e in
lemma e_coord (t : I) : ((e t : Circle) : ℂ).re = Real.cos (2 * (Real.pi * t)) ∧
    ((e t : Circle) : ℂ).im = Real.sin (2 * (Real.pi * t)) := by
  have h : ((e t : Circle) : ℂ) = Complex.exp ((2 * (Real.pi * t) : ℝ) * Complex.I) := by
    change ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ) = _
    rw [Circle.coe_exp, mul_assoc]
  rw [h]
  exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩

lemma halfAngle_e (t : I) : halfAngle (e t) = vecMulVec (m t) (m t) := by
  obtain ⟨h1, h2⟩ := e_coord t
  have h := Real.sin_sq_add_cos_sq (Real.pi * t)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [halfAngle, m, vecMulVec_apply, h1, h2, Real.cos_two_mul, Real.sin_two_mul] <;> nlinarith

lemma m_dot (t : I) : m t ⬝ᵥ m t = 1 := by
  have h := Real.sin_sq_add_cos_sq (Real.pi * t)
  simp [m, dotProduct, Fin.sum_univ_two]; nlinarith

lemma halfAngle_mulVec (t : I) (v : Fin 2 → ℝ) : halfAngle (e t) *ᵥ v = (m t ⬝ᵥ v) • m t := by
  rw [halfAngle_e, vecMulVec_mulVec]; ext i; simp [mul_comm]

lemma halfAngle_mul (z : Circle) : halfAngle z * halfAngle z = halfAngle z := by
  obtain ⟨t, rfl⟩ := e_surj z
  apply Matrix.mulVec_injective
  funext v
  rw [← Matrix.mulVec_mulVec, halfAngle_mulVec, halfAngle_mulVec, dotProduct_smul, m_dot]; simp

/-- The Möbius strip: over the point with the angle `θ` stands the line in `ℝ²` with the angle
`θ/2`. -/
def moebius : VBundle.{0, 0} ℝ Circle := proj halfAngle halfAngle_mul

/-- `ℝ^(l+1) → (Möbius strip) ⊕ ℝ^l` over `e(t)`: the first number is the coordinate for the
basis vector `m(t)`. -/
def moebiusL (l : ℕ) (t : I) : (Fin (l + 1) → ℝ) ≃ₗ[ℝ] fix (halfAngle (e t)) × (Fin l → ℝ) where
  toFun v := (⟨v 0 • m t, by rw [mem_fix, halfAngle_mulVec, dotProduct_smul, m_dot]; simp⟩,
    fun i => v i.succ)
  map_add' v w := Prod.ext (Subtype.ext (add_smul _ _ _)) rfl
  map_smul' a v := Prod.ext (Subtype.ext (mul_smul _ _ _)) rfl
  invFun y := Fin.cons (m t ⬝ᵥ y.1.1) y.2
  left_inv v := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · change m t ⬝ᵥ (v 0 • m t) = v 0
      rw [dotProduct_smul, m_dot]; simp
    · simp
  right_inv y := Prod.ext (Subtype.ext (by
    have := y.1.2
    rw [mem_fix, halfAngle_mulVec] at this
    simpa using this)) (by simp)

/-- For the sum of the Möbius strip and the trivial bundle of rank `l` the matrix `g` is diagonal
with the entries `-1, 1, …, 1`. -/
def moebiusGlue (l : ℕ) : Glue (moebius.sum (trivial ℝ Circle l)) (l + 1) where
  L := moebiusL l
  cont := sum_continuous_iff.2
    ⟨proj_continuous_iff.2 ⟨e.continuous.comp continuous_fst,
      ((continuous_apply 0).comp continuous_snd).smul (m_cont.comp continuous_fst)⟩,
    trivial_continuous_iff.2 ⟨e.continuous.comp continuous_fst,
      continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd⟩⟩
  g := one 0 (-1)
  det := by rw [det_one']; norm_num
  ends v := by
    have key : ∀ {x y : Circle} (h : x = y) (a : fix (halfAngle x)) (b : fix (halfAngle y))
        (c d : Fin l → ℝ), a.1 = b.1 → c = d →
        (⟨x, (a, c)⟩ : (moebius.sum (trivial ℝ Circle l)).Total) = ⟨y, (b, d)⟩ := by
      rintro x _ rfl a b c _ h rfl
      rw [Subtype.ext h]
    have h0 : (one 0 (-1) *ᵥ v : Fin (l + 1) → ℝ) 0 = -v 0 := by
      simp [MatrixPaths.one, mulVec_diagonal]
    have h1 : ∀ i : Fin l, (one 0 (-1) *ᵥ v : Fin (l + 1) → ℝ) i.succ = v i.succ := fun i => by
      simp [MatrixPaths.one, mulVec_diagonal]
    refine key e_ends _ _ _ _ ?_ (funext fun i => (h1 i).symm)
    change v 0 • m 1 = (one 0 (-1) *ᵥ v : Fin (l + 1) → ℝ) 0 • m 0
    rw [h0]
    ext i
    fin_cases i <;> simp [m]

lemma glue_rank (G : Glue E k) : E.HasRank k := fun x => by
  obtain ⟨t, rfl⟩ := e_surj x
  rw [← (G.L t).finrank_eq]; exact Module.finrank_fin_fun K

/-- x.top.bundles.circle.solution (a): complex bundles over the circle are trivial. -/
theorem complex_trivial (hk : 1 ≤ k) (E : VBundle.{0, v} ℂ Circle) (hE : E.HasRank k) :
    Isom E (trivial ℂ Circle k) :=
  (exists_glue E hE).elim fun G => isom_complex hk G (trivialGlue ℂ k)

/-- x.top.bundles.circle.solution (b): there are exactly two real bundles of the rank `k ≥ 1`, the
trivial one and the sum of the Möbius strip and the trivial bundle of rank `k - 1`. -/
theorem real_two (hk : 1 ≤ k) :
    (trivial ℝ Circle k).HasRank k ∧ (moebius.sum (trivial ℝ Circle (k - 1))).HasRank k ∧
      ¬ Isom (trivial ℝ Circle k) (moebius.sum (trivial ℝ Circle (k - 1))) ∧
      ∀ E : VBundle.{0, v} ℝ Circle, E.HasRank k →
        Isom E (trivial ℝ Circle k) ∨ Isom E (moebius.sum (trivial ℝ Circle (k - 1))) := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have dT : 0 < (trivialGlue ℝ (l + 1)).g.det := by simp [trivialGlue]
  have dM : ¬ 0 < (moebiusGlue l).g.det := by
    change ¬ 0 < (one 0 (-1) : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ).det
    rw [det_one']; norm_num
  refine ⟨trivial_hasRank _, glue_rank (moebiusGlue l), fun h => ?_, fun E hE => ?_⟩
  · exact dM (((isom_real hk _ _).1 h).1 dT)
  · obtain ⟨G⟩ := exists_glue E hE
    by_cases h : 0 < G.g.det
    · exact Or.inl ((isom_real hk G (trivialGlue ℝ (l + 1))).2 (iff_of_true h dT))
    · exact Or.inr ((isom_real hk G (moebiusGlue l)).2 (iff_of_false h dM))

/-- x.top.bundles.circle.solution, both parts. -/
theorem solution (hk : 1 ≤ k) :
    (∀ E : VBundle.{0, v} ℂ Circle, E.HasRank k → Isom E (trivial ℂ Circle k)) ∧
    (trivial ℝ Circle k).HasRank k ∧ (moebius.sum (trivial ℝ Circle (k - 1))).HasRank k ∧
      ¬ Isom (trivial ℝ Circle k) (moebius.sum (trivial ℝ Circle (k - 1))) ∧
      ∀ E : VBundle.{0, v} ℝ Circle, E.HasRank k →
        Isom E (trivial ℝ Circle k) ∨ Isom E (moebius.sum (trivial ℝ Circle (k - 1))) :=
  ⟨complex_trivial hk, real_two hk⟩

end Arche.Lessons.VectorBundles.Circle
