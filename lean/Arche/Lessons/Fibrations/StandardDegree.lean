import Arche.Lessons.Fibrations.DegreeMap
import Arche.Lessons.Fibrations.SinglePiece

/-! The standard piece is not in the kernel of the degree, and its class generates `π_n(S^n)`. For
Steps 2 to 4 of top.fibrations.pi-n.proof. -/

namespace Arche.Lessons.Fibrations.StandardDegree
open Set Topology Metric Shared Boundary Normalise AffineApproximation Pieces LinearPieces
open SplitPieces SinglePiece DegreeMap
open scoped unitInterval Topology.Homotopy ContDiff
noncomputable section

variable {n : ℕ} {e : Std (n + 1)} (J : Frame e)

/-- The standard map `ι`: the ball with the radius `1/2` in the middle of the cube is enlarged to
the sphere without `e`. -/
def std : Ω^ (Fin (n + 1)) (Std (n + 1)) e := loop J (stdOk (i := ()))

lemma loop_std {ι : Type*} (i : ι) : loop J (stdOk (i := i)) = std J :=
  GenLoop.ext _ _ fun x => congrArg (dir J) (by simp [vec])

/-- Step 2. The class of the standard map generates `π_n(S^n)`. -/
theorem generated (x : π_ (n + 1) (Std (n + 1)) e) : x ∈ Subgroup.zpowers (cl (std J)) := by
  induction x using Quotient.inductionOn with
  | h f => ?_
  obtain ⟨s, B, hB, h, hf⟩ := linearPieces J f
  change cl f ∈ _
  rw [hf]
  refine generate J _ (fun i B p d h => ?_) s.card s B (fun p => real p)
    ⟨fun p hp => (hB p hp).1, fun p hp k => ?_⟩ h rfl
  · have := single J (d.inj i (Finset.mem_singleton_self i))
      (d.inside i (Finset.mem_singleton_self i)) (i := i) (p := p i) (B := B i) (by
        refine ⟨fun _ => h.cont i, fun x j hj k hk _ _ =>
          (Finset.mem_singleton.1 hj).trans (Finset.mem_singleton.1 hk).symm, fun x hx j hj => ?_⟩
        exact h.off x hx i (Finset.mem_singleton_self i))
    have e1 : loop J h = loop J (s := {i}) (b := fun _ => piece (B i) (p i)) (by
        refine ⟨fun _ => h.cont i, fun x j hj k hk _ _ =>
          (Finset.mem_singleton.1 hj).trans (Finset.mem_singleton.1 hk).symm, fun x hx j hj => ?_⟩
        exact h.off x hx i (Finset.mem_singleton_self i)) :=
      GenLoop.ext _ _ fun x => congrArg (dir J) (by simp [vec])
    rw [e1]
    rw [loop_std] at this
    rcases this with h2 | h2
    · rw [h2]
      exact Subgroup.mem_zpowers _
    · rw [h2]
      exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)
  · have h1 := (hB p hp).2
    constructor
    · exact lt_of_le_of_ne (p k).2.1 fun h0 => h1 ⟨k, .inl (Subtype.ext h0.symm)⟩
    · exact lt_of_le_of_ne (p k).2.2 fun h0 => h1 ⟨k, .inr (Subtype.ext h0)⟩

/-- The coordinates `x` and `2 t` of a point `(t, x)`. -/
def coords : T (n + 1) →ₗ[ℝ] V (n + 1) × ℝ where
  toFun y := (WithLp.toLp 2 fun i => y i.succ, 2 * y 0)
  map_add' y z := Prod.ext rfl (by simp [mul_add])
  map_smul' c y := Prod.ext rfl (by simp; ring)

/-- The linear part of the map with which the cone of `ι` is compared. -/
def lin : T (n + 1) →L[ℝ] T (n + 1) :=
  (J.1 : (V (n + 1) × ℝ) →L[ℝ] T (n + 1)).comp coords.toContinuousLinearMap

lemma lin_apply (y : T (n + 1)) :
    lin J y = J.1 (WithLp.toLp 2 fun i => y i.succ, 2 * y 0) := rfl

/-- The middle of the cube. -/
def centre : T (n + 1) := WithLp.toLp 2 fun _ => 1 / 2

lemma lin_zero {y : T (n + 1)} (h : lin J y = 0) : y = 0 := by
  have h1 := (map_eq_zero_iff _ J.1.injective).1 ((lin_apply J y).symm.trans h)
  refine PiLp.ext fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · have : 2 * y 0 = 0 := congrArg Prod.snd h1
    change y 0 = 0
    linarith
  · exact congrArg (fun z : V (n + 1) × ℝ => z.1 i) h1

lemma lin_det : (lin J).det ≠ 0 := by
  intro h
  have := LinearMap.bot_lt_ker_of_det_eq_zero h
  refine this.ne' ((LinearMap.ker_eq_bot').2 fun y hy => lin_zero J hy)

lemma centre_mem {y : T (n + 1)} (h : ∀ i, y i = 1 / 2) (i) : y i ∈ Ioo (0 : ℝ) 1 := by
  rw [h]
  norm_num

/-- The degree of the affine map is a sign. -/
lemma affine_deg : Degree.Degree.deg (fun y => lin J (y - centre)) (Big (n + 1)) 0 ≠ 0 := by
  have z (y : T (n + 1)) : lin J (y - centre) = 0 ↔ y = centre :=
    ⟨fun h => sub_eq_zero.1 (lin_zero J h), fun h => by rw [h, sub_self, map_zero]⟩
  have f (y : T (n + 1)) : fderiv ℝ (fun y => lin J (y - centre)) y = lin J := by
    have := (lin J).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const centre)
    rw [ContinuousLinearMap.comp_id] at this
    exact this.fderiv
  have c : centre ∈ Big (n + 1) := mem_big (centre_mem fun _ => rfl)
  have := (Degree.Degree.regular (g := fun y => lin J (y - centre)) (by fun_prop)
    (good (by fun_prop) fun y h i => by rw [(z y).1 h]; exact centre_mem (fun _ => rfl) i)
    fun y _ _ => by rw [f]; exact lin_det J).2
  rw [this]
  have s : {y ∈ Big (n + 1) | lin J (y - centre) = 0} = {centre} := by
    ext y
    simp only [mem_ofPred_eq, z, mem_singleton_iff]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ c, h⟩⟩
  rw [s, finsum_mem_singleton, f]
  rcases lt_or_gt_of_ne (lin_det J) with h | h
  · rw [sign_neg h]
    decide
  · rw [sign_pos h]
    decide

/-- Step 3. The class of `ι` has a degree different from `0`. -/
theorem num_std : num (std J) ≠ 0 := by
  have := constant (G := fun z : I × T (n + 1) => (1 - (z.1 : ℝ)) • cone (std J) e z.2 +
    (z.1 : ℝ) • lin J (z.2 - centre)) (by have := cone_continuous (std J); fun_prop) ?_
  · have e0 (y) : (1 - ((0 : I) : ℝ)) • cone (std J) e y + ((0 : I) : ℝ) • lin J (y - centre) =
      cone (std J) e y := by simp
    have e1 (y) : (1 - ((1 : I) : ℝ)) • cone (std J) e y + ((1 : I) : ℝ) • lin J (y - centre) =
      lin J (y - centre) := by simp
    simp only [e0, e1] at this
    rw [num, this]
    exact affine_deg J
  intro s y h
  have s0 := s.2.1
  have s1 := s.2.2
  let a : V (n + 1) := WithLp.toLp 2 fun i => (y - centre : T (n + 1)) i.succ
  obtain ⟨L, hL⟩ : ∃ L, L = J.1 := ⟨_, rfl⟩
  have J2 : L (0, 1) = e := by rw [hL]; exact J.2
  have hlin : lin J (y - centre) = L (a, 2 * (y 0 - 1 / 2)) := by rw [hL]; rfl
  have ha (h0 : a = 0) (i : Fin (n + 1)) : y i.succ = 1 / 2 :=
    sub_eq_zero.1 (congrArg (fun v : V (n + 1) => v i) h0 : (y - centre : T (n + 1)) i.succ = 0)
  let x : Fin (n + 1) → I := fun i => near (y i.succ)
  change (1 - (s : ℝ)) • ((1 - (near (y 0) : ℝ)) • (std J x : T (n + 1)) +
    (near (y 0) : ℝ) • (e : T (n + 1))) + (s : ℝ) • lin J (y - centre) = 0 at h
  have c0 := (near (y 0)).2.1
  have c1 := (near (y 0)).2.2
  -- where `ι` has the value `e`
  have out (hx : std J x = e) (ne : a ≠ 0) : False := by
    rw [hx, ← add_smul, sub_add_cancel, one_smul, hlin, ← J2, ← map_smul, ← map_smul,
      ← map_add] at h
    have h1 := (map_eq_zero_iff _ L.injective).1 h
    have h2 : (1 - (s : ℝ)) • (0 : V (n + 1)) + (s : ℝ) • a = 0 := congrArg Prod.fst h1
    have h3 : (1 - (s : ℝ)) * 1 + (s : ℝ) * (2 * (y 0 - 1 / 2)) = 0 := congrArg Prod.snd h1
    rw [smul_zero, zero_add] at h2
    rcases smul_eq_zero.1 h2 with h2 | h2
    · rw [h2] at h3
      norm_num at h3
    · exact ne h2
  by_cases hb : x ∈ Cube.boundary (Fin (n + 1))
  · refine (out (GenLoop.boundary _ x hb) fun h0 => ?_).elim
    obtain ⟨i, hi⟩ := hb
    have : (x i : ℝ) = 1 / 2 := by
      change (near (y i.succ) : ℝ) = 1 / 2
      rw [near_in (by rw [ha h0 i]; norm_num), ha h0 i]
    rcases hi with hi | hi <;> rw [hi] at this <;> norm_num at this
  have tail (i : Fin (n + 1)) : (x i : ℝ) = y i.succ := by
    refine near_in ?_
    by_contra h0
    refine hb ⟨i, ?_⟩
    rw [mem_Icc, not_and_or, not_le, not_le] at h0
    exact h0.imp (fun h => near_low h.le) fun h => near_high h.le
  let v : V (n + 1) := piece ((1 / 2 : ℝ)⁻¹ • act 1) mid x
  have hv : v = (2 : ℝ) • a := by
    refine PiLp.ext fun i => ?_
    change (1 / 2 : ℝ)⁻¹ * ((1 : Matrix _ _ ℝ).mulVec (real x - mid)) i = 2 * (y i.succ - 1 / 2)
    rw [Matrix.one_mulVec, ← tail i]
    change (1 / 2 : ℝ)⁻¹ * ((x i : ℝ) - 1 / 2) = 2 * ((x i : ℝ) - 1 / 2)
    norm_num
  have hstd : std J x = dir J (vec {()} fun _ => v) := rfl
  have key : a = 0 ∧ y 0 = 1 / 2 := by
    by_cases ha0 : a = 0
    · refine ⟨ha0, ?_⟩
      have hv0 : v = 0 := by rw [hv, ha0, smul_zero]
      have hz : vec {()} (fun _ => v) = -(0, 1) := by
        simp [vec, hv0, wt]
        norm_num
      have hx : (std J x : T (n + 1)) = -(e : T (n + 1)) := by
        rw [hstd, hz, dir, map_neg, J.2, nor_val e (neg_ne_zero.2 (std_ne e)), norm_neg, norm_std,
          inv_one, one_smul]
      rw [hx, hlin, ha0, ← J2, ← map_neg, ← map_smul, ← map_smul, ← map_add, ← map_smul,
        ← map_smul, ← map_add] at h
      have h1 := congrArg Prod.snd ((map_eq_zero_iff _ L.injective).1 h)
      change (1 - (s : ℝ)) * ((1 - (near (y 0) : ℝ)) * -1 + (near (y 0) : ℝ) * 1) +
        (s : ℝ) * (2 * (y 0 - 1 / 2)) = 0 at h1
      -- both terms have the sign of `y 0 - 1/2`
      have mono : 0 < (y 0 - 1 / 2) → 0 < (near (y 0) : ℝ) - 1 / 2 := fun h => by
        rcases le_total 1 (y 0) with h' | h'
        · rw [near_high h']
          norm_num
        · rwa [near_in ⟨by linarith, h'⟩]
      have mono' : (y 0 - 1 / 2) < 0 → (near (y 0) : ℝ) - 1 / 2 < 0 := fun h => by
        rcases le_total (y 0) 0 with h' | h'
        · rw [near_low h']
          norm_num
        · rwa [near_in ⟨h', by linarith⟩]
      rcases lt_trichotomy (y 0 - 1 / 2) 0 with h2 | h2 | h2
      · have := mono' h2
        rcases s0.eq_or_lt with h3 | h3
        · rw [← h3] at h1
          linarith
        · have := mul_pos h3 (neg_pos.2 h2)
          have := mul_nonneg (sub_nonneg.2 s1) (neg_nonneg.2 (mono' h2).le)
          linarith
      · linarith
      · have := mono h2
        rcases s0.eq_or_lt with h3 | h3
        · rw [← h3] at h1
          linarith
        · have := mul_pos h3 h2
          have := mul_nonneg (sub_nonneg.2 s1) (mono h2).le
          linarith
    · exfalso
      rcases le_or_gt 1 ‖v‖ with h1 | h1
      · refine out ?_ ha0
        rw [hstd, vec_none fun _ _ => h1, dir_up J one_pos]
      · have hw : 0 < wt v := by rw [wt_pos h1]; linarith
        have al : Alone {()} fun _ : Unit => v := fun _ _ _ _ _ _ => rfl
        have hz := vec_one al (Finset.mem_singleton_self ()) h1
        have hne := vec_ne al
        have hJ : J.1 (vec {()} fun _ => v) ≠ 0 := fun h => hne ((map_eq_zero_iff _ J.1.injective).1 h)
        have hx : (std J x : T (n + 1)) = ‖J.1 (vec {()} fun _ => v)‖⁻¹ •
            L ((2 * wt v) • v, 1 - 2 * wt v) := by
          rw [hL, hstd, dir, nor_val e hJ, hz]
        have hμ : 0 < ‖J.1 (vec {()} fun _ => v)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hJ)
        generalize ‖J.1 (vec {()} fun _ => v)‖⁻¹ = μ at hx hμ
        have h' := h
        rw [hx, hlin, ← J2, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_smul,
          ← map_smul, ← map_add] at h
        have h1 : (1 - (s : ℝ)) • ((1 - (near (y 0) : ℝ)) • μ • (2 * wt v) • v +
            (near (y 0) : ℝ) • (0 : V (n + 1))) + (s : ℝ) • a = 0 :=
          congrArg Prod.fst ((map_eq_zero_iff _ L.injective).1 h)
        rw [hv, smul_zero, add_zero, smul_smul, smul_smul, smul_smul, smul_smul, ← add_smul,
          ← hv] at h1
        have h2 := (smul_eq_zero.1 h1).resolve_right ha0
        have p1 : 0 ≤ (1 - (s : ℝ)) * (1 - (near (y 0) : ℝ)) :=
          mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 c1)
        have p2 : 0 < μ * (2 * wt v) * 2 := by positivity
        have p3 := mul_nonneg p1 p2.le
        have hs : (s : ℝ) = 0 := by nlinarith
        rw [hs, zero_smul, add_zero, sub_zero, one_smul] at h'
        have hc : (near (y 0) : ℝ) = 1 := by
          rw [hs] at h2
          have : (1 - (near (y 0) : ℝ)) * (μ * (2 * wt v) * 2) = 0 := by linarith
          have := (mul_eq_zero.1 this).resolve_right p2.ne'
          linarith
        rw [hc, sub_self, zero_smul, one_smul, zero_add] at h'
        exact std_ne e h'
  exact centre_mem fun i => Fin.cases key.2 (ha key.1) i

/-- No power of `[ι]` with an exponent different from `0` is trivial. -/
theorem std_infinite (k : ℤ) (h : cl (std J) ^ k = 1) : k = 0 := by
  have h1 := congrArg (hom e) h
  rw [map_zpow, map_one, hom_cl, ← ofAdd_zsmul] at h1
  have h2 : k * num (std J) = 0 := congrArg Multiplicative.toAdd h1
  exact (mul_eq_zero.1 h2).resolve_right (num_std J)

end
end Arche.Lessons.Fibrations.StandardDegree
