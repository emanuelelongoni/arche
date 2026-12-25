import Arche.Lessons.GroupProofs.Homomorphisms.AgreementAndTwistedDifference
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic

/-!
# The symmetries of a regular polygon and the permutations of its corners

The dihedral group is the group of the isometries of the plane that permute the corners of the
regular `n`-gon. The corner map is an isomorphism `D₃ → S₃`, proved by a faithful action and a count
and again by normal forms; for `n ≥ 4` it is injective and not surjective.
-/

namespace Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners

open Equiv ComplexConjugate

/-! ### The polygon and its symmetry group -/

/-- The corner `v_k = (sin (2πk/n), cos (2πk/n))` of the regular `n`-gon, in the plane `ℂ`. -/
noncomputable def corner (n : ℕ) (k : ZMod n) : ℂ :=
  ⟨Real.sin (2 * Real.pi * (k.val / n)), Real.cos (2 * Real.pi * (k.val / n))⟩

/-- `D_n`: the isometries of the plane that map the set of the `n` corners onto itself. -/
def Dih (n : ℕ) : Subgroup (ℂ ≃ᵢ ℂ) where
  carrier := {g | g '' Set.range (corner n) = Set.range (corner n)}
  one_mem' := by
    change (fun z : ℂ => z) '' _ = _
    exact Set.image_id' _
  mul_mem' := by
    intro g h hg hh
    change (fun z => g (h z)) '' _ = _
    rw [← Set.image_image g h, show h '' _ = _ from hh, show g '' _ = _ from hg]
  inv_mem' := by
    intro g hg
    change g.symm '' _ = _
    conv_lhs => rw [← show g '' Set.range (corner n) = _ from hg]
    rw [Set.image_image]
    simp

variable {n : ℕ} [NeZero n]

theorem corner_eq (k : ZMod n) : corner n k = Complex.I * (ZMod.toCircle (-k) : ℂ) := by
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, ZMod.toCircle_eq_circleExp, Circle.coe_exp]
  unfold corner
  generalize 2 * Real.pi * ((k.val : ℝ) / n) = θ
  apply Complex.ext
  · simp [Complex.exp_ofReal_mul_I_im]
  · simp [Complex.exp_ofReal_mul_I_re]

theorem corner_injective : Function.Injective (corner n) := by
  intro j k h
  rw [corner_eq, corner_eq] at h
  exact neg_injective (ZMod.injective_toCircle
    (Subtype.coe_injective (mul_left_cancel₀ Complex.I_ne_zero h)))

omit [NeZero n] in
theorem exists_corner (g : Dih n) (k : ZMod n) : ∃ j, corner n j = (g : ℂ ≃ᵢ ℂ) (corner n k) := by
  have h : (g : ℂ ≃ᵢ ℂ) (corner n k) ∈ (g : ℂ ≃ᵢ ℂ) '' Set.range (corner n) := ⟨_, ⟨k, rfl⟩, rfl⟩
  rwa [show (g : ℂ ≃ᵢ ℂ) '' Set.range (corner n) = Set.range (corner n) from g.2] at h

/-- The map that sends a symmetry to the permutation of the corners it causes; it is a homomorphism
because doing `h` and then `g` moves each corner as `g ∘ h` does. -/
noncomputable def cornerMap (n : ℕ) [NeZero n] : Dih n →* Perm (ZMod n) :=
  MonoidHom.toHomPerm
    { toFun := fun g k => (exists_corner g k).choose
      map_one' := funext fun k => corner_injective (exists_corner 1 k).choose_spec
      map_mul' := fun g h => funext fun k => corner_injective (by
        change corner n (exists_corner (g * h) k).choose =
          corner n (exists_corner g (exists_corner h k).choose).choose
        rw [(exists_corner (g * h) k).choose_spec, (exists_corner g _).choose_spec,
          (exists_corner h k).choose_spec]
        rfl) }

theorem cornerMap_spec (g : Dih n) (k : ZMod n) :
    corner n (cornerMap n g k) = (g : ℂ ≃ᵢ ℂ) (corner n k) := (exists_corner g k).choose_spec

theorem cornerMap_eq {g : Dih n} {k j : ZMod n} (h : (g : ℂ ≃ᵢ ℂ) (corner n k) = corner n j) :
    cornerMap n g k = j := corner_injective ((cornerMap_spec g k).trans h)

/-! ### The rotation and the reflection -/

omit [NeZero n] in
theorem mem_Dih {g : ℂ ≃ᵢ ℂ} (e : Perm (ZMod n)) (h : ∀ k, g (corner n k) = corner n (e k)) :
    g ∈ Dih n := by
  change g '' _ = _
  rw [← Set.range_comp, show g ∘ corner n = corner n ∘ e from funext h, e.surjective.range_comp]

/-- The rotation about `0` with `v_k ↦ v_{k+1}`. -/
noncomputable def rotPlane (n : ℕ) [NeZero n] : ℂ ≃ᵢ ℂ :=
  (rotation (ZMod.toCircle (-1 : ZMod n))).toIsometryEquiv

/-- The reflection in the vertical axis, `(x, y) ↦ (-x, y)`. -/
noncomputable def reflPlane : ℂ ≃ᵢ ℂ :=
  (Complex.conjLIE.trans (LinearIsometryEquiv.neg ℝ)).toIsometryEquiv

theorem rotPlane_corner (k : ZMod n) : rotPlane n (corner n k) = corner n (k + 1) := by
  change (ZMod.toCircle (-1 : ZMod n) : ℂ) * corner n k = _
  rw [corner_eq, corner_eq, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]
  ring

theorem reflPlane_corner (k : ZMod n) : reflPlane (corner n k) = corner n (-k) := by
  change -conj (corner n k) = _
  rw [corner_eq, corner_eq, map_mul, Complex.conj_I, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv]
  ring

noncomputable def rot (n : ℕ) [NeZero n] : Dih n :=
  ⟨rotPlane n, mem_Dih (Equiv.addRight 1) rotPlane_corner⟩

noncomputable def refl (n : ℕ) [NeZero n] : Dih n :=
  ⟨reflPlane, mem_Dih (Equiv.neg _) reflPlane_corner⟩

theorem cornerMap_rot (k : ZMod n) : cornerMap n (rot n) k = k + 1 :=
  cornerMap_eq (rotPlane_corner k)

theorem cornerMap_refl (k : ZMod n) : cornerMap n (refl n) k = -k :=
  cornerMap_eq (reflPlane_corner k)

theorem cornerMap_rot_pow (m : ℕ) (k : ZMod n) : cornerMap n (rot n ^ m) k = k + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', map_mul, Perm.mul_apply, ih, cornerMap_rot]
    push_cast
    ring

/-! ### A symmetry that fixes every corner is the identity -/

omit [NeZero n] in
/-- Three different points of the unit circle are not on one line. -/
theorem det_ne_zero {p q r : ℂ} (hp : p.re ^ 2 + p.im ^ 2 = 1) (hq : q.re ^ 2 + q.im ^ 2 = 1)
    (hr : r.re ^ 2 + r.im ^ 2 = 1) (hpq : q ≠ p) (hpr : r ≠ p) (hqr : q ≠ r) :
    (q.re - p.re) * (r.im - p.im) - (q.im - p.im) * (r.re - p.re) ≠ 0 := by
  have pos {z w : ℂ} (h : z ≠ w) : (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 ≠ 0 := by
    intro h0
    refine h (Complex.ext ?_ ?_) <;> nlinarith [sq_nonneg (z.re - w.re), sq_nonneg (z.im - w.im)]
  intro hD
  have h1 : (q.re - p.re) ^ 2 + (q.im - p.im) ^ 2 =
      -2 * (p.re * (q.re - p.re) + p.im * (q.im - p.im)) := by linear_combination hq - hp
  have h2 : (r.re - p.re) ^ 2 + (r.im - p.im) ^ 2 =
      -2 * (p.re * (r.re - p.re) + p.im * (r.im - p.im)) := by linear_combination hr - hp
  -- with `d = q - p` and `e = r - p` parallel, `|e|² = d · e = |d|²`, so `d = e`
  have h3 : (r.re - p.re) ^ 2 + (r.im - p.im) ^ 2 =
      (q.re - p.re) * (r.re - p.re) + (q.im - p.im) * (r.im - p.im) := by
    refine mul_left_cancel₀ (pos hpq) ?_
    linear_combination ((q.re - p.re) ^ 2 + (q.im - p.im) ^ 2) * h2 -
      ((q.re - p.re) * (r.re - p.re) + (q.im - p.im) * (r.im - p.im)) * h1 -
      2 * (p.im * (q.re - p.re) - p.re * (q.im - p.im)) * hD
  have h4 : (q.re - p.re) ^ 2 + (q.im - p.im) ^ 2 =
      (q.re - p.re) * (r.re - p.re) + (q.im - p.im) * (r.im - p.im) := by
    refine mul_left_cancel₀ (pos hpr) ?_
    linear_combination ((r.re - p.re) ^ 2 + (r.im - p.im) ^ 2) * h1 -
      ((q.re - p.re) * (r.re - p.re) + (q.im - p.im) * (r.im - p.im)) * h2 +
      2 * (p.im * (r.re - p.re) - p.re * (r.im - p.im)) * hD
  exact pos hqr (by linear_combination h3 + h4)

omit [NeZero n] in
/-- A point of the plane is determined by its distances from three points not on one line. -/
theorem eq_of_three_distances {p q r z w : ℂ}
    (hD : (q.re - p.re) * (r.im - p.im) - (q.im - p.im) * (r.re - p.re) ≠ 0)
    (hp : dist z p = dist w p) (hq : dist z q = dist w q) (hr : dist z r = dist w r) : z = w := by
  have sq {a : ℂ} (h : dist z a = dist w a) :
      (z.re - a.re) ^ 2 + (z.im - a.im) ^ 2 = (w.re - a.re) ^ 2 + (w.im - a.im) ^ 2 := by
    rw [Complex.dist_eq_re_im, Complex.dist_eq_re_im] at h
    exact (Real.sqrt_inj (by positivity) (by positivity)).mp h
  have h1 := sq hp
  have h2 := sq hq
  have h3 := sq hr
  refine Complex.ext (mul_left_cancel₀ hD ?_) (mul_left_cancel₀ hD ?_)
  · linear_combination (1 / 2) * (h1 - h2) * (r.im - p.im) - (1 / 2) * (h1 - h3) * (q.im - p.im)
  · linear_combination (1 / 2) * (h1 - h3) * (q.re - p.re) - (1 / 2) * (h1 - h2) * (r.re - p.re)

omit [NeZero n] in
theorem corner_on_circle (k : ZMod n) : (corner n k).re ^ 2 + (corner n k).im ^ 2 = 1 :=
  Real.sin_sq_add_cos_sq _

omit [NeZero n] in
theorem small_ne (hn : 3 ≤ n) : (1 : ZMod n) ≠ 0 ∧ (2 : ZMod n) ≠ 0 := by
  constructor
  · intro h
    have : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd one_pos this
    omega
  · intro h
    have : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd two_pos this
    omega

/-- An isometry that fixes the corners `v₀, v₁, v₂` is the identity. -/
theorem eq_one_of_fixes (hn : 3 ≤ n) (g : Dih n) (h0 : cornerMap n g 0 = 0)
    (h1 : cornerMap n g 1 = 1) (h2 : cornerMap n g 2 = 2) : g = 1 := by
  obtain ⟨n1, n2⟩ := small_ne hn
  have n12 : (1 : ZMod n) ≠ 2 := by
    intro h
    exact n1 (by linear_combination -h)
  have fix {k : ZMod n} (hk : cornerMap n g k = k) (z : ℂ) :
      dist ((g : ℂ ≃ᵢ ℂ) z) (corner n k) = dist z (corner n k) := by
    have := cornerMap_spec g k
    rw [hk] at this
    conv_lhs => rw [this]
    exact (g : ℂ ≃ᵢ ℂ).isometry.dist_eq _ _
  refine Subtype.ext (IsometryEquiv.ext fun z => ?_)
  exact eq_of_three_distances
    (det_ne_zero (corner_on_circle 0) (corner_on_circle 1) (corner_on_circle 2)
      (corner_injective.ne n1) (corner_injective.ne n2) (corner_injective.ne n12))
    (fix h0 z) (fix h1 z) (fix h2 z)

/-- The corner map is injective: its kernel is trivial. -/
theorem cornerMap_injective (hn : 3 ≤ n) : Function.Injective (cornerMap n) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  exact eq_one_of_fixes hn g (by rw [hg]; rfl) (by rw [hg]; rfl) (by rw [hg]; rfl)

/-! ### The normal form `s ^ i * r ^ k` and the order `2n` (the facts cited from the definition) -/

/-- Corners at the distance of `v₀` and `v₁` are neighbours. -/
theorem neighbours {x : ZMod n}
    (h : ‖(ZMod.toCircle x : ℂ) - 1‖ = ‖(ZMod.toCircle (1 : ZMod n) : ℂ) - 1‖) :
    x = 1 ∨ x = -1 := by
  have unit (y : ZMod n) : (ZMod.toCircle y : ℂ).re ^ 2 + (ZMod.toCircle y : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe (ZMod.toCircle y)
    rw [Complex.normSq_apply] at this
    linear_combination this
  have hx := unit x
  have h1 := unit 1
  have hs : (‖(ZMod.toCircle x : ℂ) - 1‖) ^ 2 = ‖(ZMod.toCircle (1 : ZMod n) : ℂ) - 1‖ ^ 2 := by
    rw [h]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply] at hs
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at hs
  have hre : (ZMod.toCircle x : ℂ).re = (ZMod.toCircle (1 : ZMod n) : ℂ).re := by
    linear_combination (-1 / 2) * hs + (1 / 2) * hx - (1 / 2) * h1
  have him : (ZMod.toCircle x : ℂ).im ^ 2 = (ZMod.toCircle (1 : ZMod n) : ℂ).im ^ 2 := by
    rw [hre] at hx
    linear_combination hx - h1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with him | him
  · exact Or.inl (ZMod.injective_toCircle (Circle.ext (Complex.ext hre him)))
  · refine Or.inr (ZMod.injective_toCircle (Circle.ext (Complex.ext ?_ ?_)))
    · rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.conj_re, hre]
    · rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.conj_im, him]

theorem dist_corner (j k : ZMod n) :
    dist (corner n j) (corner n k) = ‖(ZMod.toCircle (k - j) : ℂ) - 1‖ := by
  have h : corner n j - corner n k =
      Complex.I * (ZMod.toCircle (-k) : ℂ) * ((ZMod.toCircle (k - j) : ℂ) - 1) := by
    rw [corner_eq, corner_eq, show -j = -k + (k - j) by ring, AddChar.map_add_eq_mul,
      Circle.coe_mul]
    ring
  rw [dist_eq_norm, h, norm_mul, norm_mul, Complex.norm_I, Circle.norm_coe, one_mul, one_mul]

/-- A symmetry carries neighbours to neighbours. -/
theorem cornerMap_succ (g : Dih n) (k : ZMod n) :
    cornerMap n g (k + 1) = cornerMap n g k + 1 ∨ cornerMap n g (k + 1) = cornerMap n g k - 1 := by
  have h : dist (corner n (cornerMap n g k)) (corner n (cornerMap n g (k + 1))) =
      dist (corner n k) (corner n (k + 1)) := by
    rw [cornerMap_spec, cornerMap_spec]
    exact (g : ℂ ≃ᵢ ℂ).isometry.dist_eq _ _
  rw [dist_corner, dist_corner, add_sub_cancel_left] at h
  rcases neighbours h with h | h
  · exact Or.inl (by linear_combination h)
  · exact Or.inr (by linear_combination h)

/-- Two symmetries that agree at `v₀` and `v₁` are equal. -/
theorem eq_of_agree (hn : 3 ≤ n) (g h : Dih n) (h0 : cornerMap n g 0 = cornerMap n h 0)
    (h1 : cornerMap n g 1 = cornerMap n h 1) : g = h := by
  have inv {k : ZMod n} (hk : cornerMap n g k = cornerMap n h k) :
      cornerMap n (h⁻¹ * g) k = k := by
    rw [map_mul, Perm.mul_apply, hk, map_inv]
    exact Equiv.symm_apply_apply _ _
  have f0 := inv h0
  have f1 := inv h1
  have f2 : cornerMap n (h⁻¹ * g) 2 = 2 := by
    have := cornerMap_succ (h⁻¹ * g) 1
    rw [f1, one_add_one_eq_two, sub_self] at this
    rcases this with h2 | h2
    · exact h2
    · exact absurd ((cornerMap n (h⁻¹ * g)).injective (h2.trans f0.symm)) (small_ne hn).2
  exact (inv_mul_eq_one.mp (eq_one_of_fixes hn _ f0 f1 f2)).symm

set_option linter.unusedSimpArgs false in
/-- Every symmetry is `s ^ i * r ^ k` for exactly one `i < 2` and one `k < n`. -/
theorem normal_form_bijective (hn : 3 ≤ n) :
    Function.Bijective (fun p : Fin 2 × Fin n => refl n ^ (p.1 : ℕ) * rot n ^ (p.2 : ℕ)) := by
  have v0 (k : ℕ) (x : ZMod n) : cornerMap n (refl n ^ 0 * rot n ^ k) x = x + k := by
    rw [pow_zero, one_mul, cornerMap_rot_pow]
  have v1 (k : ℕ) (x : ZMod n) : cornerMap n (refl n ^ 1 * rot n ^ k) x = -(x + k) := by
    rw [pow_one, map_mul, Perm.mul_apply, cornerMap_rot_pow, cornerMap_refl]
  have cast_inj {k l : Fin n} (h : ((k : ℕ) : ZMod n) = ((l : ℕ) : ZMod n)) : k = l := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt k.2, Nat.mod_eq_of_lt l.2] at h
    exact Fin.ext h
  constructor
  · rintro ⟨i, k⟩ ⟨j, l⟩ h
    have hx (x : ZMod n) := DFunLike.congr_fun (congrArg (cornerMap n) h) x
    have h0 := hx 0
    have h1 := hx 1
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one,
      v0, v1] at h0 h1
    · rw [cast_inj (k := k) (l := l) (by linear_combination h0)]
    · exact absurd (by linear_combination h1 - h0) (small_ne hn).2
    · exact absurd (by linear_combination h0 - h1) (small_ne hn).2
    · rw [cast_inj (k := k) (l := l) (by linear_combination -h0)]
  · intro g
    rcases cornerMap_succ g 0 with h | h <;> rw [zero_add] at h
    · refine ⟨(0, ⟨(cornerMap n g 0).val, ZMod.val_lt _⟩), eq_of_agree hn _ _ ?_ ?_⟩
      · refine (v0 _ _).trans ?_
        rw [ZMod.natCast_zmod_val, zero_add]
      · refine (v0 _ _).trans ?_
        rw [ZMod.natCast_zmod_val, h, add_comm]
    · refine ⟨(1, ⟨(-cornerMap n g 0).val, ZMod.val_lt _⟩), eq_of_agree hn _ _ ?_ ?_⟩
      · refine (v1 _ _).trans ?_
        rw [ZMod.natCast_zmod_val]
        ring
      · refine (v1 _ _).trans ?_
        rw [ZMod.natCast_zmod_val, h]
        ring

/-- `D_n` has `2n` elements. -/
theorem card_Dih (hn : 3 ≤ n) : Nat.card (Dih n) = 2 * n := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (normal_form_bijective hn)), Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- The relations `r ^ n = e`, `s ^ 2 = e` and `s r s⁻¹ = r⁻¹`. -/
theorem relations (hn : 3 ≤ n) :
    rot n ^ n = 1 ∧ refl n ^ 2 = 1 ∧ refl n * rot n * (refl n)⁻¹ = (rot n)⁻¹ := by
  have hs : refl n ^ 2 = 1 := by
    refine cornerMap_injective hn (Equiv.ext fun k => ?_)
    rw [pow_two, map_mul, Perm.mul_apply, cornerMap_refl, cornerMap_refl, neg_neg, map_one]
    rfl
  refine ⟨?_, hs, ?_⟩
  · refine cornerMap_injective hn (Equiv.ext fun k => ?_)
    rw [cornerMap_rot_pow, ZMod.natCast_self, add_zero, map_one]
    rfl
  · rw [eq_inv_iff_mul_eq_one, inv_eq_of_mul_eq_one_left (by rw [← pow_two]; exact hs)]
    refine cornerMap_injective hn (Equiv.ext fun k => ?_)
    simp only [map_mul, Perm.mul_apply, cornerMap_refl, cornerMap_rot, map_one, Perm.one_apply]
    ring

/-- For the triangle, with the corners `0, 1, 2` standing for `1, 2, 3`: `r` acts as `(1 2 3)`. -/
theorem cornerMap_rot_three : cornerMap 3 (rot 3) = c[(0 : ZMod 3), 1, 2] := by
  refine Equiv.ext fun k => ?_
  rw [cornerMap_rot]
  revert k
  decide

/-- `s` acts as `(2 3)`. -/
theorem cornerMap_refl_three : cornerMap 3 (refl 3) = swap (1 : ZMod 3) 2 := by
  refine Equiv.ext fun k => ?_
  rw [cornerMap_refl]
  revert k
  decide

/-! ### The two proofs -/

/-- `grp.homs.d3-is-s3.proof-faithful-action-and-count`. The corner map is a homomorphism with trivial
kernel, since a symmetry that fixes three corners is the identity; for `n = 3` the orders `6` and `3!`
agree, so it is an isomorphism, and for `n ≥ 4` we have `2n < n!`. The corners `1, 2, 3` of the
triangle are `0, 1, 2` here. -/
theorem polygon_corner_maps :
    ((∀ g k, corner 3 (cornerMap 3 g k) = (g : ℂ ≃ᵢ ℂ) (corner 3 k)) ∧
      Nat.card (Dih 3) = 6 ∧
      orderOf (rot 3) = 3 ∧ orderOf (refl 3) = 2 ∧
      refl 3 * rot 3 * (refl 3)⁻¹ = (rot 3)⁻¹ ∧
      Function.Bijective (cornerMap 3) ∧
      (∀ g : Dih 3, ∃! p : Fin 2 × Fin 3, refl 3 ^ (p.1 : ℕ) * rot 3 ^ (p.2 : ℕ) = g) ∧
      ∀ i k : ℕ, cornerMap 3 (refl 3 ^ i * rot 3 ^ k) =
        swap (1 : ZMod 3) 2 ^ i * c[(0 : ZMod 3), 1, 2] ^ k) ∧
    ∀ (n : ℕ) [NeZero n], 4 ≤ n →
      (∀ g k, corner n (cornerMap n g k) = (g : ℂ ≃ᵢ ℂ) (corner n k)) ∧
      Nat.card (Dih n) = 2 * n ∧ 2 * n < n.factorial ∧
      Function.Injective (cornerMap n) ∧ ¬ Function.Surjective (cornerMap n) ∧
      ¬ Nonempty (Dih n ≃* Perm (Fin n)) := by
  constructor
  · obtain ⟨hr, hs, hrel⟩ := relations (n := 3) le_rfl
    have inj : Function.Injective (cornerMap 3) := cornerMap_injective le_rfl
    have hcard : Nat.card (Dih 3) = 6 := card_Dih le_rfl
    have : Finite (Dih 3) := Nat.finite_of_card_ne_zero (by omega)
    refine ⟨cornerMap_spec, hcard, ?_, ?_, hrel, ?_, (normal_form_bijective le_rfl).existsUnique,
      fun i k => ?_⟩
    · have ne : rot 3 ≠ 1 := by
        intro h
        have := cornerMap_rot (n := 3) 0
        rw [h, map_one (cornerMap 3), Perm.one_apply] at this
        exact absurd this (by decide)
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact orderOf_eq_prime hr ne
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      refine orderOf_eq_prime hs fun h => ?_
      have := cornerMap_refl (n := 3) 1
      rw [h, map_one (cornerMap 3), Perm.one_apply] at this
      exact absurd this (by decide)
    · refine (Nat.bijective_iff_injective_and_card _).mpr ⟨inj, ?_⟩
      rw [hcard, Nat.card_perm, Nat.card_zmod]
      rfl
    · rw [map_mul, map_pow, map_pow, cornerMap_refl_three, cornerMap_rot_three]
  · intro n _ hn
    have hn3 : 3 ≤ n := by omega
    have hlt : 2 * n < n.factorial := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have h1 : (m + 3) * ((m + 2) * (m + 1)) ≤ (m + 3).factorial := by
        rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.le_mul_of_pos_right _ (Nat.factorial_pos m)))
      have h2 : 3 * 2 ≤ (m + 2) * (m + 1) := Nat.mul_le_mul (by omega) (by omega)
      have h3 := Nat.mul_le_mul_left (m + 3) h2
      omega
    have hcard := card_Dih hn3
    refine ⟨cornerMap_spec, hcard, hlt, cornerMap_injective hn3, fun hsurj => ?_, ?_⟩
    · have : Finite (Dih n) := Nat.finite_of_card_ne_zero (by omega)
      have := Nat.card_le_card_of_surjective _ hsurj
      rw [hcard, Nat.card_perm, Nat.card_zmod] at this
      omega
    · rintro ⟨e⟩
      have := Nat.card_congr e.toEquiv
      rw [hcard, Nat.card_perm, Nat.card_fin] at this
      omega

section Relations

variable {K : Type*} [Group K]

/-- From `s ^ 2 = e` and `s r s⁻¹ = r⁻¹`: `r ^ k s ^ j = s ^ j r ^ ((-1) ^ j k)`. -/
theorem move_past {s r : K} (hrel : s * r * s⁻¹ = r⁻¹) (j : ℕ) (k : ℤ) :
    r ^ k * s ^ j = s ^ j * r ^ ((-1) ^ j * k) := by
  have one (k : ℤ) : r ^ k * s = s * r ^ (-k) := by
    have h : s * r ^ (-k) * s⁻¹ = r ^ k := by
      rw [← conj_zpow, hrel, inv_zpow, zpow_neg, inv_inv]
    rw [← h, inv_mul_cancel_right]
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, one, ← mul_assoc]
    congr 2
    ring

/-- The product formula `(s ^ i r ^ k)(s ^ j r ^ l) = s ^ (i + j) r ^ ((-1) ^ j k + l)`. -/
theorem product_formula {s r : K} (hrel : s * r * s⁻¹ = r⁻¹) (i j : ℕ) (k l : ℤ) :
    (s ^ i * r ^ k) * (s ^ j * r ^ l) = s ^ (i + j) * r ^ ((-1) ^ j * k + l) := by
  calc (s ^ i * r ^ k) * (s ^ j * r ^ l) = s ^ i * (r ^ k * s ^ j) * r ^ l := by group
    _ = s ^ (i + j) * r ^ ((-1) ^ j * k + l) := by
      rw [move_past hrel, pow_add, zpow_add]
      group

/-- The exponent of `s` may be read modulo `2` and that of `r` modulo `3`. -/
theorem reduce {s r : K} (hs : s ^ 2 = 1) (hr : r ^ 3 = 1) (i : ℕ) (k : ℤ) :
    s ^ i * r ^ k = s ^ (i % 2) * r ^ (k % 3).toNat := by
  have h1 : s ^ i = s ^ (i % 2) := by
    conv_lhs => rw [← Nat.div_add_mod i 2, pow_add, pow_mul, hs, one_pow, one_mul]
  have h2 : r ^ k = r ^ (k % 3).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by norm_num))]
    conv_lhs => rw [← Int.mul_ediv_add_emod k 3, zpow_add, zpow_mul,
      show r ^ (3 : ℤ) = 1 by exact_mod_cast hr, one_zpow, one_mul]
  rw [h1, h2]

end Relations

/-- `grp.homs.d3-is-s3.proof-normal-form-and-relation`. The permutations `σ = (2 3)` and
`ρ = (1 2 3)` satisfy the relations of `s` and `r`, so one product formula serves both groups and
`s ^ i r ^ k ↦ σ ^ i ρ ^ k` is a homomorphism `ψ`; its six values are all of `S₃`; and `ψ` is the
corner map, because the two agree at `r` and `s`. The corners `1, 2, 3` are `0, 1, 2` here. -/
theorem triangle_by_normal_form :
    (∀ g k, corner 3 (cornerMap 3 g k) = (g : ℂ ≃ᵢ ℂ) (corner 3 k)) ∧
    cornerMap 3 (rot 3) = c[(0 : ZMod 3), 1, 2] ∧ cornerMap 3 (refl 3) = swap (1 : ZMod 3) 2 ∧
    Function.Bijective (cornerMap 3) ∧
    (∀ g : Dih 3, ∃! p : Fin 2 × Fin 3, refl 3 ^ (p.1 : ℕ) * rot 3 ^ (p.2 : ℕ) = g) ∧
    ∀ i k : ℕ, cornerMap 3 (refl 3 ^ i * rot 3 ^ k) =
      swap (1 : ZMod 3) 2 ^ i * c[(0 : ZMod 3), 1, 2] ^ k := by
  obtain ⟨hr, hs, hrel⟩ := relations (n := 3) le_rfl
  have nf := normal_form_bijective (n := 3) le_rfl
  set σ : Perm (ZMod 3) := swap 1 2 with hσ
  set ρ : Perm (ZMod 3) := c[0, 1, 2] with hρ
  -- the same three equations in `S₃`
  have hσ2 : σ ^ 2 = 1 := by rw [hσ]; decide
  have hρ3 : ρ ^ 3 = 1 := by rw [hρ]; decide
  have hσρ : σ * ρ * σ⁻¹ = ρ⁻¹ := by rw [hσ, hρ]; decide
  -- the map on normal forms
  let E := Equiv.ofBijective _ nf
  let F : Dih 3 → Perm (ZMod 3) := fun g => σ ^ ((E.symm g).1 : ℕ) * ρ ^ ((E.symm g).2 : ℕ)
  have F_value (i : ℕ) (k : ℤ) : F (refl 3 ^ i * rot 3 ^ k) = σ ^ i * ρ ^ k := by
    have h2 : (k % 3).toNat < 3 := by omega
    have h : refl 3 ^ i * rot 3 ^ k = E (⟨i % 2, Nat.mod_lt _ two_pos⟩, ⟨(k % 3).toNat, h2⟩) :=
      reduce hs hr i k
    rw [reduce hσ2 hρ3 i k, h]
    change σ ^ ((E.symm (E _)).1 : ℕ) * ρ ^ ((E.symm (E _)).2 : ℕ) = _
    rw [E.symm_apply_apply]
  have form (g : Dih 3) : ∃ (i : ℕ) (k : ℤ), refl 3 ^ i * rot 3 ^ k = g := by
    obtain ⟨p, hp⟩ := nf.surjective g
    exact ⟨p.1, (p.2 : ℕ), by rw [zpow_natCast]; exact hp⟩
  let ψ : Dih 3 →* Perm (ZMod 3) := MonoidHom.mk' F (by
    intro g h
    obtain ⟨i, k, rfl⟩ := form g
    obtain ⟨j, l, rfl⟩ := form h
    rw [product_formula hrel, F_value, F_value, F_value, product_formula hσρ])
  have ψ_value (i : ℕ) (k : ℤ) : ψ (refl 3 ^ i * rot 3 ^ k) = σ ^ i * ρ ^ k := F_value i k
  -- its six values are distinct and are all of `S₃`
  have six : Function.Bijective
      (fun p : Fin 2 × Fin 3 => σ ^ (p.1 : ℕ) * ρ ^ (p.2 : ℕ)) := by
    rw [hσ, hρ]
    decide
  have ψ_bij : Function.Bijective ψ := six.comp E.symm.bijective
  -- it is the map on corners
  have eq : cornerMap 3 = ψ := by
    obtain ⟨S, hS⟩ :=
      (AgreementAndTwistedDifference.determined_by_agreement_subgroup (cornerMap 3) ψ).1
    have mem (g : Dih 3) : g ∈ S ↔ cornerMap 3 g = ψ g := by
      rw [← SetLike.mem_coe, hS]
      rfl
    have hrS : rot 3 ∈ S := (mem _).mpr (by
      have := ψ_value 0 1
      rw [pow_zero, one_mul, zpow_one, pow_zero, one_mul, zpow_one] at this
      rw [this, cornerMap_rot_three])
    have hsS : refl 3 ∈ S := (mem _).mpr (by
      have := ψ_value 1 0
      rw [pow_one, zpow_zero, mul_one, pow_one, zpow_zero, mul_one] at this
      rw [this, cornerMap_refl_three])
    refine MonoidHom.ext fun g => (mem g).mp ?_
    obtain ⟨i, k, rfl⟩ := form g
    exact S.mul_mem (S.pow_mem hsS i) (S.zpow_mem hrS k)
  refine ⟨cornerMap_spec, cornerMap_rot_three, cornerMap_refl_three, eq ▸ ψ_bij, nf.existsUnique,
    fun i k => ?_⟩
  rw [eq]
  exact_mod_cast ψ_value i k

end Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners
