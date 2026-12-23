import Mathlib
import Arche.Lessons.Spectral.Orthogonal

/-! Paths in the orthogonal group, for the last step of grp.lie.polar.proof. -/

noncomputable section
namespace Arche.Lessons.LieGroups.Rotations
open Matrix Submodule
open scoped Topology RealInnerProductSpace

variable {n : ℕ}

/-- The group `O(n)`. -/
abbrev O (n : ℕ) := unitaryGroup (Fin n) ℝ
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The matrix of `x ↦ ⟪v, x⟫ u`. -/
def ten (u v : E n) : M n := vecMulVec u.ofLp v.ofLp

lemma ten_mul (a b c d : E n) : ten a b * ten c d = ⟪b, c⟫ • ten a d := by
  ext i j
  simp only [ten, Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma ten_star (a b : E n) : star (ten a b) = ten b a := by
  ext i j
  simp [ten, vecMulVec_apply, mul_comm]

lemma ten_act (u v x : E n) : toEuclideanLin (ten u v) x = ⟪v, x⟫ • u := by
  ext i
  change ∑ k, u i * v k * x k = (∑ k, x k * v k) * u i
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The rotation by the angle `t` in the plane of `u` and `v`. -/
def rotM (u v : E n) (t : ℝ) : M n :=
  1 + (Real.cos t - 1) • (ten u u + ten v v) + Real.sin t • (ten v u - ten u v)

lemma rotM_star (u v : E n) (t : ℝ) : star (rotM u v t) = rotM u v (-t) := by
  simp only [rotM, star_add, star_smul, star_sub, ten_star, star_one, star_trivial, Real.cos_neg,
    Real.sin_neg]
  module

lemma rotM_mul {u v : E n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u, v⟫ = 0) (s t : ℝ) :
    rotM u v s * rotM u v t = rotM u v (s + t) := by
  have uu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have vv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have h' : ⟪v, u⟫ = 0 := by rw [real_inner_comm, h]
  simp only [rotM, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, ten_mul, uu,
    vv, h, h', one_mul, mul_one, Real.cos_add, Real.sin_add]
  module

/-- The rotation as an element of `O(n)`. -/
def rot {u v : E n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u, v⟫ = 0) (t : ℝ) : O n :=
  ⟨rotM u v t, by
    rw [mem_unitaryGroup_iff, rotM_star, rotM_mul hu hv h, add_neg_cancel]
    simp [rotM]⟩

/-- The angle of a rotation can go to `0`. -/
lemma rot_joined {u v : E n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u, v⟫ = 0) (t : ℝ) :
    Joined (rot hu hv h t) 1 := by
  have c : Continuous (rot hu hv h) := by
    refine Continuous.subtype_mk ?_ _
    unfold rotM
    exact (continuous_const.add ((Real.continuous_cos.sub continuous_const).smul
      continuous_const)).add (Real.continuous_sin.smul continuous_const)
  have z : rot hu hv h 0 = 1 := Subtype.ext (by change rotM u v 0 = 1; simp [rotM])
  rw [← z]
  exact (PathConnectedSpace.joined t 0).map c

/-- The reflection that maps `u` to `-u`. -/
def refl {u : E n} (hu : ‖u‖ = 1) : O n := ⟨1 - (2 : ℝ) • ten u u, by
  have uu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  rw [mem_unitaryGroup_iff]
  simp only [star_sub, star_smul, ten_star, star_one, star_trivial, mul_sub, sub_mul,
    smul_mul_assoc, mul_smul_comm, ten_mul, uu, one_mul, mul_one]
  module⟩

/-- Two orthogonal reflections make a rotation by `π`. -/
lemma refl_mul {u v : E n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u, v⟫ = 0) :
    refl hu * refl hv = rot hu hv h Real.pi := by
  refine Subtype.ext ?_
  change (1 - (2 : ℝ) • ten u u) * (1 - (2 : ℝ) • ten v v) = rotM u v Real.pi
  simp only [rotM, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, ten_mul, h, one_mul, mul_one,
    Real.cos_pi, Real.sin_pi]
  module

lemma refl_sq {u : E n} (hu : ‖u‖ = 1) : refl hu * refl hu = 1 := by
  have uu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  refine Subtype.ext ?_
  change (1 - (2 : ℝ) • ten u u) * (1 - (2 : ℝ) • ten u u) = 1
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, ten_mul, uu, one_mul, mul_one]
  module

lemma refl_det {u : E n} (hu : ‖u‖ = 1) : (refl hu).val.det = -1 := by
  have uu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have e : (refl hu).val = 1 + vecMulVec ((-2 : ℝ) • u.ofLp) u.ofLp := by
    change 1 - (2 : ℝ) • ten u u = _
    ext i j
    simp [ten, vecMulVec_apply]; ring
  rw [e, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]
  have : u.ofLp ⬝ᵥ u.ofLp = 1 := uu
  rw [dotProduct_smul, this]; norm_num

/-- The action on the column vectors. -/
def act (g : O n) : E n →ₗ[ℝ] E n := toEuclideanLin g.val

lemma act_mul (g h : O n) (x : E n) : act (g * h) x = act g (act h x) := by
  apply (WithLp.equiv 2 (Fin n → ℝ)).injective
  change (g.val * h.val) *ᵥ _ = g.val *ᵥ (h.val *ᵥ _)
  rw [mulVec_mulVec]

lemma act_one (x : E n) : act 1 x = x := by
  apply (WithLp.equiv 2 (Fin n → ℝ)).injective
  exact one_mulVec _

lemma act_inj {g h : O n} (e : act g = act h) : g = h :=
  Subtype.ext (toEuclideanLin.injective e)

lemma act_rot {u v : E n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u, v⟫ = 0) (t : ℝ) (x : E n) :
    act (rot hu hv h t) x = x + (Real.cos t - 1) • (⟪u, x⟫ • u + ⟪v, x⟫ • v) +
      Real.sin t • (⟪u, x⟫ • v - ⟪v, x⟫ • u) := by
  change toEuclideanLin (rotM u v t) x = _
  simp only [rotM, map_add, map_smul, map_sub, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, ten_act]
  congr 2
  exact act_one x

lemma act_refl {u : E n} (hu : ‖u‖ = 1) (x : E n) :
    act (refl hu) x = x - (2 : ℝ) • ⟪u, x⟫ • u := by
  change toEuclideanLin (1 - (2 : ℝ) • ten u u) x = _
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, ten_act]
  congr 1
  exact act_one x

/-- `f` is joined to the identity, perhaps after one reflection in a vector of `U`. -/
def Good (f : O n) (U : Submodule ℝ (E n)) : Prop :=
  Joined f 1 ∨ ∃ u, ∃ hu : ‖u‖ = 1, u ∈ U ∧ ∃ a, Joined a 1 ∧ f = a * refl hu

/-- For orthogonal subspaces the reflections are paired to rotations by `π`. -/
lemma Good.mul {f g : O n} {U W : Submodule ℝ (E n)} (hf : Good f U) (hg : Good g W)
    (h : W ≤ Uᗮ) : Good (f * g) (U ⊔ W) := by
  have pr {a b : O n} (ha : Joined a 1) (hb : Joined b 1) : Joined (a * b) 1 := by
    simpa using ha.mul hb
  rcases hf with hf | ⟨u, hu, mu, a, ha, rfl⟩
  · rcases hg with hg | ⟨v, hv, mv, b, hb, rfl⟩
    · exact .inl (pr hf hg)
    · exact .inr ⟨v, hv, Submodule.mem_sup_right mv, f * b, pr hf hb, (mul_assoc _ _ _).symm⟩
  · have cj {b : O n} (hb : Joined b 1) : Joined (refl hu * b * refl hu) 1 := by
      have := ((Joined.refl (refl hu)).mul hb).mul (Joined.refl (refl hu))
      rwa [mul_one, refl_sq] at this
    rcases hg with hg | ⟨v, hv, mv, b, hb, rfl⟩
    · refine .inr ⟨u, hu, Submodule.mem_sup_left mu, a * (refl hu * g * refl hu), pr ha (cj hg), ?_⟩
      simp only [mul_assoc, refl_sq, mul_one]
    · left
      have uv : ⟪u, v⟫ = 0 := (mem_orthogonal _ _).mp (h mv) u mu
      have e : a * refl hu * (b * refl hv) =
          a * (refl hu * b * refl hu) * (refl hu * refl hv) := by
        have s := refl_sq hu
        calc _ = a * refl hu * b * (refl hu * refl hu) * refl hv := by
              rw [s, mul_one]; simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc]
      rw [e, refl_mul hu hv uv]
      exact pr (pr ha (cj hb)) (rot_joined hu hv uv _)

/-- `T` on `U` with the identity on the orthogonal complement is such an element. -/
def Part (T : E n →ₗ[ℝ] E n) (U : Submodule ℝ (E n)) : Prop :=
  ∃ f, Good f U ∧ (∀ x ∈ U, act f x = T x) ∧ ∀ x ∈ Uᗮ, act f x = x

lemma Part.join {T : E n →ₗ[ℝ] E n} {U W : Submodule ℝ (E n)} (hU : Part T U) (hW : Part T W)
    (h : W ≤ Uᗮ) (st : ∀ x ∈ W, T x ∈ W) : Part T (U ⊔ W) := by
  obtain ⟨f, gf, f1, f2⟩ := hU
  obtain ⟨g, gg, g1, g2⟩ := hW
  refine ⟨f * g, gf.mul gg h, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp hx
    have hy' : y ∈ Wᗮ := (mem_orthogonal' _ _).mpr fun w hw => (mem_orthogonal _ _).mp (h hw) y hy
    rw [act_mul, map_add, map_add, g2 y hy', g1 z hz, f1 y hy, f2 _ (h (st z hz)), map_add]
  · rw [act_mul, g2 x (orthogonal_le le_sup_right hx), f2 x (orthogonal_le le_sup_left hx)]

lemma part_line {T : E n →ₗ[ℝ] E n} {e : E n} (he : ‖e‖ = 1) (h : T e = e ∨ T e = -e) :
    Part T (span ℝ {e}) := by
  have ee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rcases h with h | h
  · refine ⟨1, .inl (Joined.refl _), fun x hx => ?_, fun x _ => act_one x⟩
    obtain ⟨r, rfl⟩ := mem_span_singleton.mp hx
    rw [act_one, map_smul, h]
  · refine ⟨refl he, .inr ⟨e, he, mem_span_singleton_self e, 1, Joined.refl _, (one_mul _).symm⟩,
      fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨r, rfl⟩ := mem_span_singleton.mp hx
      rw [map_smul, map_smul, h, act_refl, ee]; module
    · rw [act_refl, (mem_orthogonal _ _).mp hx e (mem_span_singleton_self e)]; simp

open Spectral.Orthogonal in
/-- The normal form of an orthogonal matrix gives a product of rotations and reflections. -/
lemma part_blocks (T : E n →ₗ[ℝ] E n) {U : Submodule ℝ (E n)} (b : Blocks T U) :
    Part T U ∧ ∀ x ∈ U, T x ∈ U := by
  induction b with
  | empty =>
    refine ⟨⟨1, .inl (Joined.refl _), fun x hx => ?_, fun x _ => act_one x⟩, fun x hx => ?_⟩
    · rw [(mem_bot ℝ).mp hx, map_zero, map_zero]
    · rw [(mem_bot ℝ).mp hx, map_zero]; exact zero_mem _
  | @lines U m e h =>
    have nm (i : Fin m) : ‖(e i : E n)‖ = 1 := e.orthonormal.1 i
    have or {i j : Fin m} (hij : i ≠ j) : ⟪(e i : E n), (e j : E n)⟫ = 0 := e.orthonormal.2 hij
    have key (s : Finset (Fin m)) :
        Part T (span ℝ ((fun i => (e i : E n)) '' s)) := by
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.coe_empty, Set.image_empty, span_empty]
        refine ⟨1, .inl (Joined.refl _), fun x hx => ?_, fun x _ => act_one x⟩
        rw [(mem_bot ℝ).mp hx, map_zero, map_zero]
      | insert i s hi ih =>
        rw [Finset.coe_insert, Set.image_insert_eq, span_insert, sup_comm]
        refine ih.join (part_line (nm i) (h i)) ?_ fun x hx => ?_
        · rw [span_le, Set.singleton_subset_iff]
          refine (mem_orthogonal _ _).mpr fun u hu => ?_
          induction hu using span_induction with
          | mem u hu =>
            obtain ⟨j, hj, rfl⟩ := hu
            exact or fun e => hi (e ▸ hj)
          | zero => exact inner_zero_left _
          | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
          | smul r a _ ha => rw [real_inner_smul_left, ha, mul_zero]
        · obtain ⟨r, rfl⟩ := mem_span_singleton.mp hx
          rw [map_smul]
          refine smul_mem _ _ ?_
          rcases h i with h | h <;> rw [h]
          · exact mem_span_singleton_self _
          · exact neg_mem (mem_span_singleton_self _)
    have all : span ℝ ((fun i => (e i : E n)) '' (Finset.univ : Finset (Fin m))) = U := by
      rw [Finset.coe_univ, Set.image_univ]
      have := congrArg (map U.subtype) e.toBasis.span_eq
      rw [map_span, Submodule.map_top, range_subtype, ← Set.range_comp] at this
      simpa [Function.comp_def] using this
    have st (x) (hx : x ∈ U) : T x ∈ U := by
      rw [← all] at hx
      induction hx using span_induction with
      | mem u hu =>
        obtain ⟨j, -, rfl⟩ := hu
        rcases h j with h | h <;> rw [h]
        · exact (e j).2
        · exact neg_mem (e j).2
      | zero => rw [map_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul r a _ ha => rw [map_smul]; exact smul_mem _ _ ha
    exact ⟨all ▸ key Finset.univ, st⟩
  | @plane U e t hx hy =>
    have n0 : ‖(e 0 : E n)‖ = 1 := e.orthonormal.1 0
    have n1 : ‖(e 1 : E n)‖ = 1 := e.orthonormal.1 1
    have o : ⟪(e 0 : E n), (e 1 : E n)⟫ = 0 := e.orthonormal.2 (by decide)
    have i0 : ⟪(e 0 : E n), (e 0 : E n)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, n0, one_pow]
    have i1 : ⟪(e 1 : E n), (e 1 : E n)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, n1, one_pow]
    have o' : ⟪(e 1 : E n), (e 0 : E n)⟫ = 0 := by rw [real_inner_comm, o]
    have form (x) (hx : x ∈ U) : ∃ a b : ℝ, x = a • (e 0 : E n) + b • (e 1 : E n) := by
      have := congrArg Subtype.val (e.sum_repr ⟨x, hx⟩)
      rw [Fin.sum_univ_two] at this
      exact ⟨_, _, this.symm⟩
    refine ⟨⟨rot n0 n1 o t, .inl (rot_joined n0 n1 o t), fun x mx => ?_, fun x mx => ?_⟩,
      fun x mx => ?_⟩
    · obtain ⟨a, b, rfl⟩ := form x mx
      rw [act_rot, map_add, map_smul, map_smul, hx, hy]
      simp only [inner_add_right, real_inner_smul_right, i0, i1, o, o']
      module
    · rw [act_rot, (mem_orthogonal _ _).mp mx _ (e 0).2, (mem_orthogonal _ _).mp mx _ (e 1).2]
      simp
    · obtain ⟨a, b, rfl⟩ := form x mx
      rw [map_add, map_smul, map_smul, hx, hy]
      have m0 := (e 0).2
      have m1 := (e 1).2
      exact add_mem (smul_mem _ _ (add_mem (smul_mem _ _ m0) (smul_mem _ _ m1)))
        (smul_mem _ _ (add_mem (smul_mem _ _ m0) (smul_mem _ _ m1)))
  | join a b h iha ihb =>
    refine ⟨iha.1.join ihb.1 h ihb.2, fun x hx => ?_⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp hx
    rw [map_add]
    exact add_mem (Submodule.mem_sup_left (iha.2 y hy)) (Submodule.mem_sup_right (ihb.2 z hz))

lemma det_pm (g : O n) : g.val.det = 1 ∨ g.val.det = -1 := by
  have := congrArg det (mem_unitaryGroup_iff.mp g.2)
  rw [det_mul, det_one, star_eq_conjTranspose, det_conjTranspose, star_trivial] at this
  exact mul_self_eq_one_iff.mp this

lemma det_cont : Continuous fun g : O n => g.val.det :=
  Continuous.matrix_det continuous_subtypeVal

/-- The determinant is constant along a path. -/
lemma det_joined {g h : O n} (j : Joined g h) : g.val.det = h.val.det := by
  obtain ⟨γ⟩ := j
  have c : Continuous fun t => (γ t).val.det := det_cont.comp γ.continuous
  by_contra ne
  have z : (0 : ℝ) ∈ Set.range fun t => (γ t).val.det := by
    have pc := isPreconnected_range c
    have a : g.val.det ∈ Set.range fun t => (γ t).val.det := ⟨0, by simp⟩
    have b : h.val.det ∈ Set.range fun t => (γ t).val.det := ⟨1, by simp⟩
    rcases det_pm g with hg | hg <;> rcases det_pm h with hh | hh
    · exact absurd (hg.trans hh.symm) ne
    · exact pc.Icc_subset b a ⟨by rw [hh]; norm_num, by rw [hg]; norm_num⟩
    · exact pc.Icc_subset a b ⟨by rw [hg]; norm_num, by rw [hh]; norm_num⟩
    · exact absurd (hg.trans hh.symm) ne
  obtain ⟨t, ht⟩ := z
  rcases det_pm (γ t) with h | h <;> · have := ht.symm.trans h; norm_num at this

/-- An orthogonal matrix with the determinant `1` is joined to the identity: it is composed of
rotations of planes, and their angles go to `0`. -/
theorem special (g : O n) (h : g.val.det = 1) : Joined g 1 := by
  have ad : LinearMap.adjoint (act g) * act g = 1 := by
    have e : LinearMap.adjoint (act g) = toEuclideanLin g.valᴴ :=
      (toEuclideanLin_conjTranspose_eq_adjoint _).symm
    rw [e]
    refine LinearMap.ext fun x => ?_
    apply (WithLp.equiv 2 (Fin n → ℝ)).injective
    change g.valᴴ *ᵥ (g.val *ᵥ _) = _
    rw [mulVec_mulVec]
    have o : g.valᴴ * g.val = 1 := mem_unitaryGroup_iff'.mp g.2
    rw [o]; exact one_mulVec _
  obtain ⟨⟨f, gf, hf, -⟩, -⟩ := part_blocks (act g) (Spectral.Orthogonal.orthogonalForm _ ad)
  have e : f = g := act_inj (LinearMap.ext fun x => hf x trivial)
  subst e
  rcases gf with j | ⟨u, hu, -, a, ja, rfl⟩
  · exact j
  · exfalso
    have d := det_joined ja
    change (a.val * (refl hu).val).det = 1 at h
    rw [det_mul, refl_det, d] at h
    change det (1 : M n) * -1 = 1 at h
    rw [det_one] at h; norm_num at h

/-- Two orthogonal matrices are joined exactly if they have the same determinant. -/
theorem joined_iff (g h : O n) : Joined g h ↔ g.val.det = h.val.det := by
  refine ⟨det_joined, fun e => ?_⟩
  have d : (g * h⁻¹).val.det = 1 := by
    change (g.val * star h.val).det = 1
    rw [det_mul, e, ← det_mul, mem_unitaryGroup_iff.mp h.2, det_one]
  simpa using (special _ d).mul (Joined.refl h)

end Arche.Lessons.LieGroups.Rotations
