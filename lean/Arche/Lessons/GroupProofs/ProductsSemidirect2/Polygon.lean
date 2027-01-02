import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
The dihedral group `D_n` as the symmetry group of a regular polygon. The plane is `ℂ`, and the
vertices are `v_k = ζ ^ k` with `ζ = exp(2πi/n)`. The coordinates of `grp.zoo.dn`, where
`v_k = (sin 2πk/n, cos 2πk/n)`, become these when the point `(a, b)` is read as `b + ai`.
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsSemidirect2.Polygon

variable (n : ℕ)

/-- The vertices of the regular `n`-gon. -/
def vertices : Set ℂ := {z | z ^ n = 1}

/-- `D_n`: the isometries of the plane that map the set of vertices of the `n`-gon onto itself. -/
def D : Subgroup (ℂ ≃ᵢ ℂ) where
  carrier := {g | g '' vertices n = vertices n}
  one_mem' := Set.image_id _
  mul_mem' {g h} hg hh := by
    change (fun z => g (h z)) '' vertices n = vertices n
    rw [← Set.image_image, hh, hg]
  inv_mem' {g} hg := by
    change g.symm '' vertices n = vertices n
    conv_lhs => rw [← show g '' vertices n = vertices n from hg]
    rw [← Set.image_comp, g.symm_comp_self, Set.image_id]

variable {n}

theorem mem_D {g : ℂ ≃ᵢ ℂ} : g ∈ D n ↔ g '' vertices n = vertices n := Iff.rfl

variable [NeZero n]

variable (n) in
/-- `ζ = exp(2πi/n)`. -/
noncomputable def ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

theorem hζ : IsPrimitiveRoot (ζ n) n := Complex.isPrimitiveRoot_exp n (NeZero.ne n)

/-- The vertex with label `k`. -/
noncomputable def v (k : ZMod n) : ℂ := ζ n ^ k.val

theorem v_natCast (k : ℕ) : v (k : ZMod n) = ζ n ^ k := by
  rw [v, ZMod.val_natCast, ← pow_mod_orderOf (ζ n) k, ← hζ.eq_orderOf]

omit [NeZero n] in
theorem v_zero : v (0 : ZMod n) = 1 := by rw [v, ZMod.val_zero, pow_zero]

theorem v_add (j k : ZMod n) : v (j + k) = v j * v k := by
  rw [← ZMod.natCast_zmod_val j, ← ZMod.natCast_zmod_val k, ← Nat.cast_add, v_natCast, v_natCast,
    v_natCast, pow_add]

theorem v_injective : Function.Injective (v (n := n)) := fun j k h =>
  ZMod.val_injective n (hζ.pow_inj (ZMod.val_lt j) (ZMod.val_lt k) h)

theorem range_v : Set.range (v (n := n)) = vertices n := by
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    change (ζ n ^ k.val) ^ n = 1
    rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  · intro hz
    obtain ⟨i, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    exact ⟨i, v_natCast i⟩

theorem norm_v (k : ZMod n) : ‖v k‖ = 1 := by
  rw [v, norm_pow, hζ.norm'_eq_one (NeZero.ne n), one_pow]

theorem v_neg (k : ZMod n) : v (-k) = (starRingEnd ℂ) (v k) := by
  have h : v (-k) * v k = 1 := by rw [← v_add, neg_add_cancel, v_zero]
  rw [eq_inv_of_mul_eq_one_left h, Complex.inv_eq_conj (norm_v k)]

/-- The rotation `z ↦ v_k z`. -/
noncomputable def rot (k : ZMod n) : ℂ ≃ᵢ ℂ :=
  (rotation ⟨v k, mem_sphere_zero_iff_norm.2 (norm_v k)⟩).toIsometryEquiv

/-- The reflection `z ↦ z̄`, in the axis through `v_0`. -/
noncomputable def ref : ℂ ≃ᵢ ℂ := Complex.conjLIE.toIsometryEquiv

theorem rot_apply (k : ZMod n) (z : ℂ) : rot k z = v k * z := rfl

theorem ref_apply (z : ℂ) : ref z = (starRingEnd ℂ) z := rfl

theorem rot_v (k x : ZMod n) : rot k (v x) = v (x + k) := by rw [rot_apply, ← v_add, add_comm]

theorem ref_v (x : ZMod n) : ref (v x) = v (-x) := by rw [ref_apply, v_neg]

theorem rot_mem (k : ZMod n) : rot k ∈ D n := by
  rw [mem_D, ← range_v, ← Set.range_comp]
  have : rot k ∘ v = v ∘ Equiv.addRight k := funext fun x => rot_v k x
  rw [this, EquivLike.range_comp]

theorem ref_mem : ref ∈ D n := by
  rw [mem_D, ← range_v, ← Set.range_comp]
  have : ref ∘ v (n := n) = v ∘ Equiv.neg (ZMod n) := funext fun x => ref_v x
  rw [this, EquivLike.range_comp]

omit [NeZero n] in
/-- A symmetry fixes the centre: it is an affine map, and the centre is the mean of the vertices. -/
theorem map_centre (hn : 2 ≤ n) {g : ℂ ≃ᵢ ℂ} (hg : g ∈ D n) : g 0 = 0 := by
  have : NeZero n := ⟨by omega⟩
  let A := g.toRealAffineIsometryEquiv
  have hA (z : ℂ) : g z = A.linearIsometryEquiv z + g 0 := by
    have := A.map_vadd 0 z
    simpa [A] using this
  have sum0 : ∑ k : ZMod n, v k = 0 := by
    have one : v (1 : ZMod n) ≠ 1 := by
      intro h
      have : Fact (1 < n) := ⟨hn⟩
      exact one_ne_zero (v_injective (h.trans v_zero.symm))
    have shift : v (1 : ZMod n) * ∑ k : ZMod n, v k = ∑ k : ZMod n, v k := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.addLeft 1) _ _ fun k => (v_add 1 k).symm
    have : (v (1 : ZMod n) - 1) * ∑ k : ZMod n, v k = 0 := by rw [sub_mul, shift, one_mul, sub_self]
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 one)
  have perm (k : ZMod n) : ∃ j : ZMod n, v j = g (v k) := by
    have : g (v k) ∈ vertices n := by
      rw [← mem_D.1 hg]; exact ⟨_, by rw [← range_v]; exact ⟨k, rfl⟩, rfl⟩
    rwa [← range_v] at this
  choose σ hσ using perm
  have inj : Function.Injective σ := fun i j h =>
    v_injective (g.injective (by rw [← hσ, ← hσ, h]))
  have sumg : ∑ k : ZMod n, g (v k) = 0 := by
    rw [← sum0]
    exact Fintype.sum_bijective σ (Finite.injective_iff_bijective.1 inj) _ _ fun k => (hσ k).symm
  rw [Finset.sum_congr rfl fun k _ => hA (v k)] at sumg
  rw [Finset.sum_add_distrib, ← map_sum, sum0, map_zero, zero_add, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul] at sumg
  exact (mul_eq_zero.1 sumg).resolve_left (Nat.cast_ne_zero.2 (NeZero.ne n))

/-- Every symmetry is a rotation `z ↦ v_k z` or a reflection `z ↦ v_k z̄`. -/
theorem forms (hn : 2 ≤ n) {g : ℂ ≃ᵢ ℂ} (hg : g ∈ D n) :
    ∃ k : ZMod n, g = rot k ∨ g = rot k * ref := by
  have g0 := map_centre hn hg
  let L := g.toRealLinearIsometryEquivOfMapZero g0
  have hL (z : ℂ) : L z = g z := rfl
  obtain ⟨k, hk⟩ : g 1 ∈ Set.range (v (n := n)) := by
    rw [range_v, ← mem_D.1 hg]
    exact ⟨1, one_pow n, rfl⟩
  obtain ⟨a, ha | ha⟩ := linear_isometry_complex L
  · have : v k = a := by rw [hk, ← hL, ha, rotation_apply, mul_one]
    exact ⟨k, Or.inl (IsometryEquiv.ext fun z => by rw [← hL, ha, rotation_apply, rot_apply, this])⟩
  · have key (z : ℂ) : g z = a * (starRingEnd ℂ) z := by rw [← hL, ha]; rfl
    have : v k = a := by rw [hk, key, map_one, mul_one]
    refine ⟨k, Or.inr (IsometryEquiv.ext fun z => ?_)⟩
    rw [key, ← this]; rfl

/-- `r` and `s` in `D_n`. On the labels `r` is `x ↦ x + 1` and `s` is `x ↦ -x`. -/
noncomputable def r : D n := ⟨rot 1, rot_mem 1⟩

@[inherit_doc r]
noncomputable def s : D n := ⟨ref, ref_mem⟩

theorem r_v (x : ZMod n) : (r : D n).1 (v x) = v (x + 1) := rot_v 1 x

theorem s_v (x : ZMod n) : (s : D n).1 (v x) = v (-x) := ref_v x

/-- For `n ≥ 3` a symmetry is determined by what it does to the vertices. -/
theorem ext_v (hn : 3 ≤ n) {g h : D n} (e : ∀ x : ZMod n, g.1 (v x) = h.1 (v x)) :
    g = h := by
  have one : v (1 : ZMod n) ≠ v (-1) := fun h => by
    have : Fact (2 < n) := ⟨hn⟩
    exact ZMod.neg_one_ne_one (v_injective h).symm
  have aux (i j : ZMod n) (e : ∀ x : ZMod n, rot i (v x) = (rot j * ref) (v x)) : False := by
    have h (x : ZMod n) : v (x + i) = v (-x + j) := by
      rw [← rot_v, ← rot_v, e, ← ref_v]; rfl
    have ij : i = j := by simpa using v_injective (h 0)
    subst ij
    exact one (congrArg v (add_right_cancel (v_injective (h 1))))
  obtain ⟨i, hi⟩ := forms (by omega) g.2
  obtain ⟨j, hj⟩ := forms (by omega) h.2
  have h0 := e 0
  refine Subtype.ext ?_
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> rw [hi, hj] at e h0 ⊢
  · rw [rot_v, rot_v, zero_add, zero_add] at h0
    rw [v_injective h0]
  · exact (aux i j e).elim
  · exact (aux j i fun x => (e x).symm).elim
  · change rot i (ref (v 0)) = rot j (ref (v 0)) at h0
    rw [ref_v, rot_v, rot_v, neg_zero, zero_add, zero_add] at h0
    rw [v_injective h0]

/-- `|D_n| = 2n`, the count of `grp.zoo.dn-order`. -/
theorem card_D (hn : 3 ≤ n) : Nat.card (D n) = 2 * n := by
  let f : ZMod n ⊕ ZMod n → D n
    | .inl k => ⟨rot k, rot_mem k⟩
    | .inr k => ⟨rot k, rot_mem k⟩ * s
  have h0l (k : ZMod n) : (f (.inl k)).1 (v (0 : ZMod n)) = v k := by
    change rot k (v (0 : ZMod n)) = _; rw [rot_v, zero_add]
  have h0r (k : ZMod n) : (f (.inr k)).1 (v (0 : ZMod n)) = v k := by
    change rot k (ref (v (0 : ZMod n))) = _; rw [ref_v, rot_v, neg_zero, zero_add]
  have h1l (k : ZMod n) : (f (.inl k)).1 (v (1 : ZMod n)) = v (1 + k) := rot_v k 1
  have h1r (k : ZMod n) : (f (.inr k)).1 (v (1 : ZMod n)) = v (-1 + k) := by
    change rot k (ref (v (1 : ZMod n))) = _; rw [ref_v, rot_v]
  have : Fact (2 < n) := ⟨hn⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro (i | i) (j | j) e
      · rw [v_injective ((h0l i).symm.trans ((congrArg (fun g : D n => g.1 (v (0 : ZMod n))) e).trans (h0l j)))]
      · have ij := v_injective ((h0l i).symm.trans
          ((congrArg (fun g : D n => g.1 (v (0 : ZMod n))) e).trans (h0r j)))
        have := v_injective ((h1l i).symm.trans
          ((congrArg (fun g : D n => g.1 (v (1 : ZMod n))) e).trans (h1r j)))
        rw [ij] at this
        exact (ZMod.neg_one_ne_one (add_right_cancel this).symm).elim
      · have ij := v_injective ((h0r i).symm.trans
          ((congrArg (fun g : D n => g.1 (v (0 : ZMod n))) e).trans (h0l j)))
        have := v_injective ((h1r i).symm.trans
          ((congrArg (fun g : D n => g.1 (v (1 : ZMod n))) e).trans (h1l j)))
        rw [ij] at this
        exact (ZMod.neg_one_ne_one (add_right_cancel this)).elim
      · rw [v_injective ((h0r i).symm.trans ((congrArg (fun g : D n => g.1 (v (0 : ZMod n))) e).trans (h0r j)))]
    · intro g
      obtain ⟨k, h | h⟩ := forms (by omega) g.2
      · exact ⟨.inl k, Subtype.ext h.symm⟩
      · exact ⟨.inr k, Subtype.ext h.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_sum, Nat.card_zmod, two_mul]

/-- On the labels `r ^ k` is `x ↦ x + k`. -/
theorem pow_v (k : ℕ) (x : ZMod n) : ((r : D n) ^ k).1 (v x) = v (x + (k : ZMod n)) := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, add_zero]; rfl
  | succ k ih =>
    rw [pow_succ']
    change (r : D n).1 (((r : D n) ^ k).1 (v x)) = _
    rw [ih, r_v, Nat.cast_succ, add_assoc]

theorem s_ne_one (hn : 3 ≤ n) : (s : D n) ≠ 1 := fun h => by
  have : Fact (2 < n) := ⟨hn⟩
  have e : v (1 : ZMod n) = v (-1 : ZMod n) := by rw [← s_v, h]; rfl
  exact ZMod.neg_one_ne_one (v_injective e).symm

/-- The three relations of `r` and `s`. -/
theorem relations (hn : 3 ≤ n) :
    (r : D n) ^ n = 1 ∧ (s : D n) * s = 1 ∧ (s : D n) * r * s⁻¹ = r⁻¹ := by
  have ss : (s : D n) * s = 1 := ext_v hn fun x => by
    change (s : D n).1 ((s : D n).1 (v x)) = v x
    rw [s_v, s_v, neg_neg]
  refine ⟨ext_v hn fun x => ?_, ss, ?_⟩
  · rw [pow_v, ZMod.natCast_self, add_zero]; rfl
  · rw [eq_inv_iff_mul_eq_one, ← eq_inv_of_mul_eq_one_left ss]
    refine ext_v hn fun x => ?_
    change (s : D n).1 ((r : D n).1 ((s : D n).1 ((r : D n).1 (v x)))) = v x
    rw [r_v, s_v, r_v, s_v]
    congr 1; abel

end Arche.Lessons.GroupProofs.ProductsSemidirect2.Polygon
