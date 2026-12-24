import Arche.Lessons.GeoPlane.Form
import Arche.Lessons.Hyperbolic.AnglesTangent

/-! Poincaré's theorem for a triangle in the hyperbolic plane. -/

noncomputable section
namespace Arche.Lessons.GeoPlane.PoincareHyperbolic
open Set Metric Topology Real Reflect UpperHalfPlane Form
open Arche.Lessons.Hyperbolic Arche.Lessons.Hyperbolic.Parallels
open Triangles.Corner

variable (A : Fin 3 → ℍ)

def side (i : Fin 3) : V := cro (vec (A (i+1))) (vec (A (i+2)))
def wt (i : Fin 3) (x : V) : ℝ := L (side A i) x
def vol : ℝ := wt A 0 (vec (A 0))
/-- The hyperbolic sine of the length of the side `i`. -/
def sn (i : Fin 3) : ℝ := sinh (HalfPlane.distance (A (i+1)) (A (i+2)))
/-- The unit normal of the line of the side `i`, on the side of the corner `i`. -/
def nor (i : Fin 3) : V := (SignType.sign (vol A) / (2 * sn A i) : ℝ) • side A i
def ht (i : Fin 3) (x : V) : ℝ := L (nor A i) x

lemma ht_eq (i : Fin 3) (x : V) : ht A i x = SignType.sign (vol A) / (2 * sn A i) * wt A i x := by
  rw [ht, nor, L_comm, L_smul, L_comm, wt]

lemma wt_point (x : V) : wt A 0 x • vec (A 0) + wt A 1 x • vec (A 1) + wt A 2 x • vec (A 2) = vol A • x := by
  refine extV ?_ ?_ ?_ <;> simp [wt, vol, side, L, cro_apply] <;> ring

lemma dual (n : V) : L n (vec (A 0)) • side A 0 + L n (vec (A 1)) • side A 1 + L n (vec (A 2)) • side A 2 =
    vol A • n := by
  refine extV ?_ ?_ ?_ <;> simp [wt, vol, side, L, cro_apply] <;> ring

lemma sum_rot {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) (i : Fin 3) :
    f 0 + f 1 + f 2 = f i + f (i+1) + f (i+2) := by
  fin_cases i <;> simp <;> abel

lemma wt_corner (i : Fin 3) : wt A i (vec (A i)) = vol A ∧ wt A i (vec (A (i+1))) = 0 ∧
    wt A i (vec (A (i+2))) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> fin_cases i <;> simp [wt, vol, side, L, cro_apply] <;> ring

/-- The sides of the half planes, as in `Triangles`. -/
lemma wt_det (i : Fin 3) (z : ℍ) : wt A i (vec z) =
    Triangles.det (pt (A (i+1))) (pt (A (i+2))) (pt z) / ((A (i+1)).im * (A (i+2)).im * z.im) := by
  have := (A (i+1)).im_pos
  have := (A (i+2)).im_pos
  have := z.im_pos
  simp only [wt, side, L, cro_apply, vec_apply, Triangles.det, Triangles.q0, Triangles.q1, Triangles.q2]
  field_simp; ring

variable {A}
variable (T : AnglesTangent.Noncollinear (A 0) (A 1) (A 2))
include T

lemma vol_ne : vol A ≠ 0 := by
  have h := Triangles.det_ne (fun h => T ((Triangles.collinear_inner _ _ _).mp h))
  rw [vol, wt_det]
  have := (A 0).im_pos
  have := (A (0+1)).im_pos
  have := (A (0+2)).im_pos
  refine div_ne_zero ?_ (by positivity)
  rw [← Triangles.det_rot]at h
  exact h

lemma sn_pos (i : Fin 3) : 0 < sn A i := by
  have p := Laws.proper_of_noncollinear T
  refine sinh_pos_iff.mpr ?_
  fin_cases i
  · exact Laws.positiveSide (Laws.cycle p)
  · exact Laws.positiveSide (Laws.cycle (Laws.cycle p))
  · exact Laws.positiveSide p

lemma sign_sq : ((SignType.sign (vol A) : ℝ))^2 = 1 := by
  rcases lt_or_gt_of_ne (vol_ne T) with h | h
  · rw [sign_neg h]; norm_num
  · rw [sign_pos h]; norm_num

lemma sign_vol : (SignType.sign (vol A) : ℝ) * vol A = |vol A| := by
  rcases lt_or_gt_of_ne (vol_ne T) with h | h
  · rw [sign_neg h, abs_of_neg h]; norm_num
  · rw [sign_pos h, abs_of_pos h]; norm_num

lemma ht_zero {i : Fin 3} {x : V} : ht A i x = 0 ↔ wt A i x = 0 := by
  have s := sn_pos T i
  have h : (SignType.sign (vol A) / (2 * sn A i) : ℝ) ≠ 0 :=
    div_ne_zero (fun k => by have := sign_sq T; rw [k] at this; norm_num at this) (by positivity)
  rw [ht_eq, mul_eq_zero, or_iff_right h]

lemma ht_wt (i : Fin 3) (x : V) : 2 * sn A i * ht A i x / |vol A| = wt A i x / vol A := by
  have a := vol_ne T
  have b := sn_pos T i
  have c := abs_pos.mpr a
  rw [div_eq_div_iff c.ne' a, ht_eq, ← sign_vol T]; field_simp

lemma nor_one (i : Fin 3) : L (nor A i) (nor A i) = 1 := by
  have b := sn_pos T i
  have e : L (side A i) (side A i) = 4 * sn A i^2 := by
    have : ∀ a b : V, L (cro a b) (cro a b) = -4 * (L a a * L b b - L a b^2) := fun a b => by
      simp only [L, cro_apply]; ring
    rw [side, this, vec_one, vec_one, vec_law, sn, sinh_sq]; ring
  rw [nor, L_smul, L_comm, L_smul, e]
  have := sign_sq T
  field_simp; linear_combination 4 * this

/-- The product of two normals is minus the cosine of the angle between the sides. -/
lemma nor_next (i : Fin 3) :
    L (nor A i) (nor A (i+1)) = -cos (Laws.angle (A (i+2+1)) (A (i+2+2)) (A (i+2))) := by
  have a := sn_pos T i
  have b := sn_pos T (i+1)
  have s := sign_sq T
  have e1 : i+2+1 = i := by fin_cases i <;> rfl
  have e2 : i+2+2 = i+1 := by fin_cases i <;> rfl
  have e3 : i+1+1 = i+2 := by fin_cases i <;> rfl
  have e4 : i+1+2 = i := by fin_cases i <;> rfl
  have cs := Laws.cosine (A i) (A (i+1)) (A (i+2))
  have c : L (side A i) (side A (i+1)) =
      -4 * (sn A i * sn A (i+1) * cos (Laws.angle (A i) (A (i+1)) (A (i+2)))) := by
    rw [side, side, e3, e4, cro_cro, vec_one, vec_law, vec_law, vec_law, cs, sn, sn, e3, e4,
      Laws.symmetry (A (i+2)) (A (i+1))]
    ring
  rw [e1, e2, nor, nor, L_smul, L_comm, L_smul, L_comm, c]
  field_simp
  linear_combination -4 * cos (Laws.angle (A i) (A (i+1)) (A (i+2))) * s

omit T in
lemma ht_reflect (i j : Fin 3) (x : V) :
    ht A j (flipV (nor A i) x) = ht A j x - 2 * L (nor A i) (nor A j) * ht A i x := by
  rw [flipV, ht, L_sub, L_smul, L_comm (nor A j) (nor A i)]; unfold ht; ring

lemma ht_comb (c : Fin 3 → ℝ) (i : Fin 3) :
    2 * sn A i * ht A i (∑ k, c k • vec (A k)) = c i * |vol A| := by
  have e : wt A i (∑ k, c k • vec (A k)) = c i * vol A := by
    rw [Fin.sum_univ_three, sum_rot (fun k => c k • vec (A k)) i, wt, L_add, L_add, L_smul, L_smul, L_smul]
    have := wt_corner A i
    unfold wt at this
    rw [this.1, this.2.1, this.2.2]; ring
  have := ht_wt T i (∑ k, c k • vec (A k))
  rwa [e, mul_div_cancel_right₀ _ (vol_ne T), div_eq_iff (abs_pos.mpr (vol_ne T)).ne'] at this

/-- The coordinates of a vector. -/
lemma comb (x : V) (h : ∀ i, 0 ≤ ht A i x) : ∃ c : Fin 3 → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • vec (A i) := by
  refine ⟨fun i => wt A i x / vol A, fun i => ?_, ?_⟩
  · change 0 ≤ wt A i x / vol A
    have := sn_pos T i
    rw [← ht_wt T]; exact div_nonneg (mul_nonneg (by positivity) (h i)) (abs_nonneg _)
  · refine smul_right_injective V (vol_ne T) ?_
    simp only [Finset.smul_sum, smul_smul, mul_div_cancel₀ _ (vol_ne T)]
    rw [Fin.sum_univ_three, wt_point]

lemma zero_of (x : V) (h : ∀ i, ht A i x = 0) : x = 0 := by
  have k := wt_point A x
  rw [(ht_zero T).mp (h 0), (ht_zero T).mp (h 1), (ht_zero T).mp (h 2)] at k
  simp only [zero_smul, add_zero] at k
  exact (smul_eq_zero.mp k.symm).resolve_left (vol_ne T)

omit T in
/-- A combination of the corners with coefficients `≥ 0` lies in the cone over the plane. -/
lemma cone (c : Fin 3 → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ∑ i, c i^2 ≤ -L (∑ i, c i • vec (A i)) (∑ i, c i • vec (A i)) := by
  have e : -L (∑ i, c i • vec (A i)) (∑ i, c i • vec (A i)) = c 0^2 + c 1^2 + c 2^2 +
      2*(c 0*c 1*cosh (dist (A 0) (A 1)) + c 1*c 2*cosh (dist (A 1) (A 2)) + c 2*c 0*cosh (dist (A 2) (A 0))) := by
    have h : ∀ (p q r : ℝ) (x y z : V), L (p • x + q • y + r • z) (p • x + q • y + r • z) =
        p^2*L x x + q^2*L y y + r^2*L z z + 2*(p*q*L x y + q*r*L y z + r*p*L z x) := fun p q r x y z => by
      simp [L]; ring
    rw [Fin.sum_univ_three, h, vec_one, vec_one, vec_one, vec_dist, vec_dist, vec_dist]; ring
  rw [e, Fin.sum_univ_three]
  have := mul_nonneg (mul_nonneg (hc 0) (hc 1)) (cosh_pos (dist (A 0) (A 1))).le
  have := mul_nonneg (mul_nonneg (hc 1) (hc 2)) (cosh_pos (dist (A 1) (A 2))).le
  have := mul_nonneg (mul_nonneg (hc 2) (hc 0)) (cosh_pos (dist (A 2) (A 0))).le
  linarith

omit T in
lemma cone_pos (c : Fin 3 → ℝ) (hc : ∀ i, 0 ≤ c i) (h : ∃ i, 0 < c i) :
    0 < (∑ i, c i • vec (A i)) 2 ∧ L (∑ i, c i • vec (A i)) (∑ i, c i • vec (A i)) < 0 := by
  obtain ⟨k, hk⟩ := h
  constructor
  · rw [Finset.sum_apply]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hc i) (vec_pos _).le) ⟨k, Finset.mem_univ k, mul_pos hk (vec_pos _)⟩
  · have := cone (A := A) c hc
    have p : 0 < ∑ i, c i^2 := Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨k, Finset.mem_univ k, by positivity⟩
    linarith

/-- The set of the vectors over the triangle. -/
def K (A : Fin 3 → ℍ) : Set V := {x | (∀ i, 0 ≤ ht A i x) ∧ 0 < ∑ i, ht A i x}

lemma K_cone {x : V} (hx : x ∈ K A) : 0 < x 2 ∧ L x x < 0 := by
  obtain ⟨c, hc, e⟩ := comb T x hx.1
  rw [e]
  refine cone_pos c hc ?_
  by_contra! h
  have : x = 0 := by rw [e]; exact Finset.sum_eq_zero fun i _ => by rw [le_antisymm (h i) (hc i), zero_smul]
  have p := hx.2
  simp [this, ht, L_zero] at p

omit T in
lemma ht_point {x : V} (h : 0 < x 2 ∧ L x x < 0) (i : Fin 3) :
    ht A i (vec (toPoint x)) = (√(-L x x))⁻¹ * ht A i x := by
  rw [vec_point h.1 h.2, ht, L_smul]; rfl

/-- The triangle is the image of a convex set. -/
lemma path : IsPathConnected {z : ℍ | ∀ i, 0 ≤ ht A i (vec z)} := by
  have lin : ∀ i (p q : ℝ) (x y : V), ht A i (p • x + q • y) = p * ht A i x + q * ht A i y := by
    intro i p q x y; rw [ht, L_add, L_smul, L_smul]; rfl
  have conv : Convex ℝ (K A) := by
    intro x hx y hy p q hp hq hpq
    refine ⟨fun i => ?_, ?_⟩
    · rw [lin]; exact add_nonneg (mul_nonneg hp (hx.1 i)) (mul_nonneg hq (hy.1 i))
    · simp only [lin, Finset.sum_add_distrib, ← Finset.mul_sum]
      rcases hp.eq_or_lt with h | h
      · rw [← h] at hpq ⊢
        have : q = 1 := by linarith
        rw [this]; linarith [hy.2]
      · exact add_pos_of_pos_of_nonneg (mul_pos h hx.2) (mul_nonneg hq hy.2.le)
  have inK : ∀ z : ℍ, (∀ i, 0 ≤ ht A i (vec z)) → vec z ∈ K A := fun z h => by
    refine ⟨h, lt_of_le_of_ne (Finset.sum_nonneg fun i _ => h i) fun k => ?_⟩
    have := zero_of T (vec z) fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h i).mp k.symm i (Finset.mem_univ i)
    have p := vec_pos z
    rw [this] at p; exact lt_irrefl _ p
  have nonempty : (K A).Nonempty := by
    refine ⟨vec (A 0), inK _ fun i => ?_⟩
    have := ht_comb T (Pi.single 0 1) i
    rw [show ∑ k, (Pi.single 0 1 : Fin 3 → ℝ) k • vec (A k) = vec (A 0) by simp] at this
    have s := sn_pos T i
    refine nonneg_of_mul_nonneg_right (this ▸ mul_nonneg ?_ (abs_nonneg _)) (by positivity : 0 < 2 * sn A i)
    fin_cases i <;> simp
  have im : {z : ℍ | ∀ i, 0 ≤ ht A i (vec z)} = toPoint '' K A := by
    ext z
    constructor
    · exact fun hz => ⟨vec z, inK z hz, point_vec z⟩
    · rintro ⟨x, hx, rfl⟩ i
      rw [ht_point (K_cone T hx)]
      exact mul_nonneg (by positivity) (hx.1 i)
  rw [im]
  exact (conv.isPathConnected nonempty).image' (point_cont.mono fun x hx => K_cone T hx)

omit T in
lemma vec_cont : Continuous vec := by
  refine continuous_pi fun i => ?_
  have ne : ∀ z : ℍ, z.im ≠ 0 := fun z => z.im_pos.ne'
  have r := UpperHalfPlane.continuous_re
  have m := UpperHalfPlane.continuous_im
  fin_cases i
  · exact ((r.pow 2).add (m.pow 2)).div m ne
  · exact r.div m ne
  · exact continuous_const.div m ne

/-- The triangle lies in a disc around a corner. -/
lemma compact : IsCompact {z : ℍ | ∀ i, 0 ≤ ht A i (vec z)} := by
  let R := ∑ i, cosh (dist (A i) (A 0))
  refine (isCompact_closedBall (A 0) R).of_isClosed_subset ?_ fun z hz => ?_
  · rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const ((L_cont _).comp (vec_cont))
  · obtain ⟨c, hc, e⟩ := comb T (vec z) hz
    have b := cone (A := A) c hc
    rw [← e, vec_one, neg_neg] at b
    have le : ∀ i, c i ≤ 1 := fun i => by
      have := (Finset.single_le_sum (fun i _ => sq_nonneg (c i)) (Finset.mem_univ i)).trans b
      exact (sq_le_one_iff₀ (hc i)).mp this
    have d : cosh (dist z (A 0)) = ∑ i, c i * cosh (dist (A i) (A 0)) := by
      have : L (vec (A 0)) (vec z) = ∑ i, c i * L (vec (A 0)) (vec (A i)) := by
        nth_rw 1 [e]; rw [Fin.sum_univ_three, Fin.sum_univ_three, L_add, L_add, L_smul, L_smul, L_smul]
      rw [vec_dist, dist_comm] at this
      rw [← neg_neg (cosh _), this, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [vec_dist, dist_comm]; ring
    rw [mem_closedBall]
    calc dist z (A 0) ≤ sinh (dist z (A 0)) := self_le_sinh_iff.mpr dist_nonneg
      _ ≤ cosh (dist z (A 0)) := (sinh_lt_cosh _).le
      _ ≤ R := by
        rw [d]; exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (cosh_pos _).le (le i)

/-- The triangle with the reflections in the lines of its sides. -/
def data (N : Fin 3 → ℕ) (hN : ∀ k, 2 ≤ N k)
    (ang : ∀ k, Laws.angle (A (k+1)) (A (k+2)) (A k) = π / N k) : Data ℍ (cox N hN) where
  φ i z := ht A i (vec z)
  s i := mir (nor A i) (nor_one T i)
  cont i := (L_cont _).comp (vec_cont)
  two i j h := by rw [cox_apply h]; exact hN _
  neg i x := by
    change ht A i (vec (mirror _ x)) = _
    rw [vec_mirror (nor_one T i), ht_reflect, nor_one T]; ring
  mix i j h x := by
    change ht A j (vec (mirror _ x)) = _
    rw [vec_mirror (nor_one T i), ht_reflect, cox_apply h]
    have next : ∀ i, L (nor A i) (nor A (i+1)) = -cos (π / N (i+2)) := fun i => by rw [nor_next T, ang]
    have cs : ∀ i j : Fin 3, i ≠ j → (j = i+1 ∧ third i j = i+2) ∨ (i = j+1 ∧ third i j = j+2) := by decide
    rcases cs i j h with ⟨rfl, e⟩ | ⟨rfl, e⟩
    · rw [e, next]; ring
    · rw [e, L_comm, next]; ring
  fix i x h := vec_inj (by
    change vec (mirror _ x) = _
    change L _ _ = 0 at h
    rw [vec_mirror (nor_one T i), flipV, h]; simp)
  invol i x := mirror_mirror (nor_one T i) x
  sep i j h := by
    have cs : ∀ i j : Fin 3, i ≠ j → (third i j = i+1 ∨ third i j = i+2) ∧ (third i j = j+1 ∨ third i j = j+2) ∧
      ∀ l, l = i ∨ l = j ∨ l = third i j := by decide
    obtain ⟨a, b, c⟩ := cs i j h
    have zero : ∀ i k : Fin 3, k = i+1 ∨ k = i+2 → ht A i (vec (A k)) = 0 := by
      rintro i k (rfl | rfl)
      · exact (ht_zero T).mpr (wt_corner A i).2.1
      · exact (ht_zero T).mpr (wt_corner A i).2.2
    refine ⟨A (third i j), zero i _ a, zero j _ b, fun x y hi hj hd => ?_⟩
    set P := vec (A (third i j)) with hP
    -- the products with the corner agree
    have pr : L P (vec x) = L P (vec y) := by
      rw [L_comm, vec_dist, hd, ← vec_dist, L_comm]
    set v : V := vec x - vec y with hv
    have sub : ∀ l, ht A l (vec x) = ht A l (vec y) → wt A l v = 0 := fun l e => (ht_zero T).mp (by
      rw [ht, hv, L_sub]; exact sub_eq_zero.mpr e)
    have wi := sub i hi
    have wj := sub j hj
    have pv : L P v = 0 := by rw [hv, L_sub, pr, sub_self]
    have k := wt_point A v
    have only : ∀ f : Fin 3 → V, f i = 0 → f j = 0 → f 0 + f 1 + f 2 = f (third i j) := by
      intro f fi fj
      have : ∀ i j : Fin 3, i ≠ j → (i = 0 ∧ j = 1 ∧ third i j = 2) ∨ (i = 1 ∧ j = 0 ∧ third i j = 2) ∨
        (i = 0 ∧ j = 2 ∧ third i j = 1) ∨ (i = 2 ∧ j = 0 ∧ third i j = 1) ∨
        (i = 1 ∧ j = 2 ∧ third i j = 0) ∨ (i = 2 ∧ j = 1 ∧ third i j = 0) := by decide
      rcases this i j h with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
        rw [c] <;> rw [a] at fi <;> rw [b] at fj <;> rw [fi, fj] <;> simp
    rw [only (fun k => wt A k v • vec (A k)) (by simp only [wi, zero_smul]) (by simp only [wj, zero_smul])] at k
    have z := congrArg (L P) k
    rw [L_smul, L_smul, pv, mul_zero, ← hP, hP, vec_one] at z
    have z : wt A (third i j) v = 0 := by linarith
    rw [z, zero_smul] at k
    exact vec_inj (sub_eq_zero.mp ((smul_eq_zero.mp k.symm).resolve_left (vol_ne T)))
  compact := compact T
  path := path T
  side i := by
    refine ⟨A (i+1), fun k => ?_, (ht_zero T).mpr (wt_corner A i).2.1⟩
    have := ht_comb T (Pi.single (i+1) 1) k
    rw [show ∑ k, (Pi.single (i+1) 1 : Fin 3 → ℝ) k • vec (A k) = vec (A (i+1)) by
      rw [Finset.sum_eq_single (i+1)] <;> simp +contextual] at this
    have s := sn_pos T k
    refine nonneg_of_mul_nonneg_right (this ▸ mul_nonneg ?_ (abs_nonneg _)) (by positivity : 0 < 2 * sn A k)
    by_cases h : k = i+1
    · subst h; simp
    · simp [h]
  inner := by
    refine ⟨toPoint (∑ i, (1:ℝ) • vec (A i)), fun i => ?_⟩
    have c := cone_pos (A := A) (fun _ => 1) (fun _ => zero_le_one) ⟨0, one_pos⟩
    rw [ht_point c]
    have q : 0 < -L (∑ i, (1:ℝ) • vec (A i)) (∑ i, (1:ℝ) • vec (A i)) := by linarith [c.2]
    refine mul_pos (by positivity) ?_
    have := ht_comb T (fun _ => 1) i
    have p : 0 < 2 * sn A i * ht A i (∑ i, (1:ℝ) • vec (A i)) := by
      rw [this, one_mul]; exact abs_pos.mpr (vol_ne T)
    have s := sn_pos T i
    exact pos_of_mul_pos_right p (by positivity)
  corner x := by
    by_contra! h
    have := vec_pos x
    rw [zero_of T _ h] at this
    exact lt_irrefl _ this

/-- Near a point of the line of a side there are points on the other side of it. -/
lemma thin (i : Fin 3) (z : ℍ) (hz : ht A i (vec z) = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ y ∈ ball z ε, ht A i (vec y) < 0 := by
  have U : IsOpen {x : V | 0 < x 2 ∧ L x x < 0} := by
    change IsOpen ({x : V | 0 < x 2} ∩ {x : V | L x x < 0})
    exact (isOpen_lt continuous_const (by fun_prop : Continuous fun x : V => x 2)).inter
      (isOpen_lt (by unfold L; fun_prop : Continuous fun x : V => L x x) continuous_const)
  have mem : vec z ∈ {x : V | 0 < x 2 ∧ L x x < 0} := ⟨vec_pos z, by rw [vec_one]; norm_num⟩
  let f : ℝ → V := fun t => vec z - t • nor A i
  have cf : ContinuousAt f 0 := by fun_prop
  have f0 : f 0 = vec z := by simp [f]
  have near : ∀ᶠ t in 𝓝 (0:ℝ), f t ∈ {x : V | 0 < x 2 ∧ L x x < 0} :=
    cf.preimage_mem_nhds (by rw [f0]; exact U.mem_nhds mem)
  have cp : ContinuousAt toPoint (f 0) := by rw [f0]; exact point_cont.continuousAt (U.mem_nhds mem)
  have near' : ∀ᶠ t in 𝓝 (0:ℝ), toPoint (f t) ∈ ball z ε :=
    (ContinuousAt.comp (f := f) cp cf).preimage_mem_nhds (by
      change ball z ε ∈ 𝓝 (toPoint (f 0))
      rw [f0, point_vec]; exact ball_mem_nhds _ hε)
  obtain ⟨t, ⟨h1, h2⟩, h3⟩ := ((Filter.Eventually.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ))) (near.and near')).and
    self_mem_nhdsWithin).exists
  refine ⟨toPoint (f t), h2, ?_⟩
  rw [ht_point h1]
  have q : 0 < -L (f t) (f t) := by linarith [h1.2]
  refine mul_neg_of_pos_of_neg (by positivity) ?_
  simp only [f]
  rw [ht, L_sub, L_smul, nor_one T]
  change L (nor A i) (vec z) = 0 at hz
  rw [hz]
  have : 0 < t := h3
  linarith

/-- The reflection in the line of a side. -/
lemma mirror_side {s : ℍ → ℍ} {m : Set ℍ} (i : Fin 3) (h : IsMirror s m) (h1 : A (i+1) ∈ m) (h2 : A (i+2) ∈ m) :
    (∀ z, s z = mirror (nor A i) z) ∧ m = {z | ht A i (vec z) = 0} := by
  obtain ⟨n, hn, mem, e⟩ := normal h
  have d := dual A n
  rw [sum_rot (fun k => L n (vec (A k)) • side A k) i, (mem _).mp h1, (mem _).mp h2, zero_smul, zero_smul,
    add_zero, add_zero] at d
  have v := vol_ne T
  have sp := sn_pos T i
  have s2 := sign_sq T
  obtain ⟨k, hk⟩ : ∃ k : ℝ, n = k • nor A i := by
    refine ⟨L n (vec (A i)) / vol A * (2 * sn A i) * SignType.sign (vol A), smul_right_injective V v ?_⟩
    change vol A • n = vol A • _
    rw [← d, nor, smul_smul, smul_smul]
    congr 1
    field_simp; rw [s2, mul_one]
  have k2 : k^2 = 1 := by
    rw [hk, L_smul, L_comm, L_smul, nor_one T] at hn; linarith
  have fl : ∀ x, flipV n x = flipV (nor A i) x := fun x => by
    rw [flipV, flipV, hk, L_comm, L_smul, L_comm, smul_smul]
    congr 2; linear_combination 2 * L (nor A i) x * k2
  refine ⟨fun z => by rw [e, mirror, mirror, fl], ?_⟩
  ext z
  rw [mem, hk, L_comm, L_smul, L_comm]
  have : k ≠ 0 := fun h => by rw [h] at k2; norm_num at k2
  exact mul_eq_zero.trans (or_iff_right this)

/-- The half plane of a side that contains the opposite corner. -/
lemma mem_half {z : ℍ} (i : Fin 3) : 0 ≤ ht A i (vec z) ↔
    z ∈ Triangles.half (pt (A (i+1))) (pt (A (i+2))) (pt (A i)) := by
  change _ ↔ 0 ≤ Triangles.det (pt (A (i+1))) (pt (A (i+2))) (pt (A i)) *
    Triangles.det (pt (A (i+1))) (pt (A (i+2))) (pt z)
  have a := sn_pos T i
  have v := abs_pos.mpr (vol_ne T)
  have b1 := (A (i+1)).im_pos
  have b2 := (A (i+2)).im_pos
  have b3 := (A i).im_pos
  have b4 := z.im_pos
  have e := ht_wt T i (vec z)
  have w1 := (wt_corner A i).1
  rw [wt_det] at w1 e
  generalize Triangles.det (pt (A (i+1))) (pt (A (i+2))) (pt (A i)) = D at *
  generalize Triangles.det (pt (A (i+1))) (pt (A (i+2))) (pt z) = E at *
  have q : ht A i (vec z) * (2 * sn A i * |vol A| * ((A (i+1)).im * (A (i+2)).im)^2 * (A i).im * z.im) = D * E := by
    have v' := vol_ne T
    rw [div_eq_div_iff v.ne' v', div_mul_eq_mul_div, eq_div_iff (by positivity)] at e
    have w2 : D = vol A * ((A (i+1)).im * (A (i+2)).im * (A i).im) := by
      rw [← w1]; field_simp
    rw [w2]
    have av : |vol A| * |vol A| = vol A * vol A := abs_mul_abs_self _
    apply mul_right_cancel₀ v'
    linear_combination (|vol A| * ((A (i+1)).im * (A (i+2)).im) * (A i).im) * e +
      E * ((A (i+1)).im * (A (i+2)).im) * (A i).im * av
  rw [← q]
  exact ⟨fun h => mul_nonneg h (by positivity), fun h => nonneg_of_mul_nonneg_left h (by positivity)⟩

lemma mem_tri {z : ℍ} : (∀ i, 0 ≤ ht A i (vec z)) ↔ z ∈ Triangles.tri (pt (A 0)) (pt (A 1)) (pt (A 2)) := by
  simp only [mem_half T]
  constructor
  · exact fun h => ⟨⟨h 0, h 1⟩, h 2⟩
  · rintro ⟨⟨h0, h1⟩, h2⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- Poincaré's theorem in the hyperbolic plane. The corners are `A 0`, `A 1`, `A 2`, the line `m i`
goes through the two corners other than `A i`, `s i` is the reflection in it, and the angle at `A k`
is `π / N k`. -/
theorem poincare (N : Fin 3 → ℕ) (hN : ∀ k, 2 ≤ N k)
    (ang : ∀ k, Laws.angle (A (k+1)) (A (k+2)) (A k) = π / N k)
    (s : Fin 3 → ℍ ≃ᵢ ℍ) (m : Fin 3 → Set ℍ) (hs : ∀ i, IsMirror (s i) (m i))
    (h1 : ∀ i, A (i+1) ∈ m i) (h2 : ∀ i, A (i+2) ∈ m i) :
    Tiles (Triangles.tri (pt (A 0)) (pt (A 1)) (pt (A 2))) s m (cox N hN) := by
  have : SimplyConnectedSpace ℍ := inferInstance
  have R := (data T N hN ang).tiles (thin T)
  have e1 : (data T N hN ang).tri = Triangles.tri (pt (A 0)) (pt (A 1)) (pt (A 2)) := by
    ext x; exact mem_tri T
  have e2 : (fun i => {x | (data T N hN ang).φ i x = 0}) = m :=
    funext fun i => (mirror_side T i (hs i) (h1 i) (h2 i)).2.symm
  have e3 : (data T N hN ang).s = s := funext fun i => IsometryEquiv.ext fun z =>
    ((mirror_side T i (hs i) (h1 i) (h2 i)).1 z).symm
  rw [e1, e2, e3] at R
  exact R

end Arche.Lessons.GeoPlane.PoincareHyperbolic
