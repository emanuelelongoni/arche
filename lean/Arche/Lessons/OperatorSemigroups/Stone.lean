import Arche.Lessons.OperatorSemigroups.Dissipative
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! `ana.semigroups.stone.proof`: unitary groups and self-adjoint operators. -/

open Filter Topology Set Complex
noncomputable section
set_option linter.unusedSectionVars false
namespace Arche.Lessons.OperatorSemigroups.Stone
open Basic Arche.Lessons.OperatorSemigroups.Semigroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `D(A)` is the set of all `y` for which there is `z` with `⟨A x, y⟩ = ⟨x, z⟩` for all
`x ∈ D(A)`, and `z = A y` for these `y`. -/
structure SelfAdj (A : H →ₗ.[ℂ] H) : Prop where
  dom : ∀ y, y ∈ A.domain ↔ ∃ z, ∀ x : A.domain, inner ℂ (A x) y = inner ℂ (x : H) z
  val : ∀ (y : A.domain) (z : H), (∀ x : A.domain, inner ℂ (A x) (y : H) = inner ℂ (x : H) z) →
    z = A y

def Symm (A : H →ₗ.[ℂ] H) : Prop :=
  ∀ x y : A.domain, inner ℂ (A x) (y : H) = inner ℂ (x : H) (A y)

lemma SelfAdj.symm {A : H →ₗ.[ℂ] H} (h : SelfAdj A) : Symm A := fun x y => by
  obtain ⟨z, hz⟩ := (h.dom y).1 y.2
  rw [hz x, h.val y z hz]

/-- A unitary group. -/
@[ext] structure UnitaryGroup (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  U : ℝ → H ≃ₗᵢ[ℂ] H
  add : ∀ s t x, U (s + t) x = U s (U t x)
  cont : ∀ x, Tendsto (fun t => U t x) (𝓝 0) (𝓝 x)

namespace UnitaryGroup
variable (U : UnitaryGroup H)

lemma zero (x : H) : U.U 0 x = x :=
  (U.U 0).injective (by rw [← U.add, add_zero])

/-- The contraction semigroup `U t`, `t ≥ 0`. -/
def pos : ContractionSemigroup ℂ H where
  T t := (U.U t).toContinuousLinearEquiv.toContinuousLinearMap
  zero := ContinuousLinearMap.ext U.zero
  add := fun _ _ x => U.add _ _ x
  contr := fun _ x => ((U.U _).norm_map x).le
  cont := fun x => (U.cont x).mono_left nhdsWithin_le_nhds

lemma pos_apply (t : ℝ) (x : H) : U.pos.T t x = U.U t x := rfl

/-- The group `U (-t)`. -/
def rev : UnitaryGroup H where
  U t := U.U (-t)
  add := fun s t x => by rw [neg_add, U.add]
  cont := fun x => (U.cont x).comp (by simpa using (continuous_neg (G := ℝ)).tendsto 0)

/-- `(U (-t) x - x) / t = - U (-t) ((U t x - x) / t)`. -/
lemma gen_rev {x y : H} (h : HasGen U.pos x y) : HasGen U.rev.pos x (-y) := by
  have h1 := tendsto_T U.rev.pos (u := fun t : ℝ => t) (l := 𝓝[>] 0)
    (tendsto_id.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with t ht using le_of_lt ht) le_rfl h
  rw [T_zero] at h1
  refine h1.neg.congr fun t => ?_
  have e : U.rev.pos.T t (U.pos.T t x) = x := by
    change U.U (-t) (U.U t x) = x
    rw [← U.add, neg_add_cancel, U.zero]
  rw [(U.rev.pos.T t).map_smul_of_tower, map_sub, e, ← smul_neg, neg_sub]

end UnitaryGroup

/-! ### Step 1: two equations -/

section
variable {A : H →ₗ.[ℂ] H}

/-- `‖(A ± i) x‖² = ‖A x‖² + ‖x‖²` for symmetric `A`; here `c = ± i`. -/
lemma norm_sq (h : Symm A) {c : ℂ} (hc : c = I ∨ c = -I) (x : A.domain) :
    ‖A x + c • (x : H)‖ ^ 2 = ‖A x‖ ^ 2 + ‖(x : H)‖ ^ 2 := by
  have real : (inner ℂ (A x) (x : H)).im = 0 := by
    have := inner_conj_symm (𝕜 := ℂ) (A x) (x : H)
    rw [← h x x] at this
    exact Complex.conj_eq_iff_im.1 this
  have n : ‖c‖ = 1 := by rcases hc with rfl | rfl <;> simp
  rw [@norm_add_sq ℂ, inner_smul_right, norm_smul, n]
  have : RCLike.re (c * inner ℂ (A x) (x : H)) = 0 := by
    rcases hc with rfl | rfl <;> simp [Complex.mul_re, real]
  rw [this]; ring

lemma selfAdj_closed (h : SelfAdj A) : ClosedOp A := by
  intro u x y hx hy
  have k (z : A.domain) : inner ℂ (A z) x = inner ℂ (z : H) y :=
    tendsto_nhds_unique (Tendsto.inner (𝕜 := ℂ) tendsto_const_nhds hx)
      ((Tendsto.inner (𝕜 := ℂ) tendsto_const_nhds hy).congr fun n => (h.symm z (u n)).symm)
  have hd := (h.dom x).2 ⟨y, k⟩
  exact ⟨hd, (h.val ⟨x, hd⟩ y k).symm⟩

/-- `A + c`, `c = ± i`, is surjective for self-adjoint `A`: its image is closed, and a vector
orthogonal to it is zero. -/
lemma selfAdj_surj [CompleteSpace H] (h : SelfAdj A) {c : ℂ} (hc : c = I ∨ c = -I) :
    Function.Surjective fun x : A.domain => A x + c • (x : H) := by
  let L : A.domain →ₗ[ℂ] H := A.toFun + c • A.domain.subtype
  have hL (x : A.domain) : L x = A x + c • (x : H) := rfl
  have low (x : A.domain) : ‖(x : H)‖ ≤ ‖L x‖ := by
    have := norm_sq h.symm hc x
    rw [← hL] at this
    exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖A x‖]) (norm_nonneg _)
  have closed : IsClosed (LinearMap.range L : Set H) := by
    refine isClosed_of_closure_subset fun y hy => ?_
    obtain ⟨w, hw, lim⟩ := mem_closure_iff_seq_limit.1 hy
    choose u hu using hw
    have cau : CauchySeq fun n => (u n : H) := by
      refine Metric.cauchySeq_iff.2 fun ε hε => ?_
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 lim.cauchySeq ε hε
      refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
      rw [dist_eq_norm, dist_eq_norm, ← hu, ← hu, ← map_sub]
      exact low (u m - u n)
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete cau
    obtain ⟨hd, e⟩ := selfAdj_closed h u x (y - c • x) hx
      ((lim.sub (hx.const_smul c)).congr fun n => by rw [← hu, hL]; abel)
    exact ⟨⟨x, hd⟩, by rw [hL, e]; simp⟩
  have orth : (LinearMap.range L)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    rw [Submodule.mem_orthogonal] at hy
    have k (x : A.domain) : inner ℂ (A x) y = inner ℂ (x : H) (c • y) := by
      have := hy _ ⟨x, rfl⟩
      rw [hL, inner_add_left, inner_smul_left] at this
      rw [inner_smul_right, eq_neg_of_add_eq_zero_left this]
      rcases hc with rfl | rfl <;> simp
    have hd := (h.dom y).2 ⟨_, k⟩
    have e := h.val ⟨y, hd⟩ _ k
    have s := h.symm ⟨y, hd⟩ ⟨y, hd⟩
    rw [← e, inner_smul_left, inner_smul_right] at s
    have : inner ℂ y y = 0 := by
      have h2 : (starRingEnd ℂ c - c) * inner ℂ y y = 0 := by rw [sub_mul]; exact sub_eq_zero.2 s
      refine (mul_eq_zero.1 h2).resolve_left ?_
      rcases hc with rfl | rfl
      · norm_num [Complex.ext_iff]
      · norm_num [Complex.ext_iff]
    exact inner_self_eq_zero.1 this
  have : CompleteSpace (LinearMap.range L) := closed.completeSpace_coe
  exact LinearMap.range_eq_top.1 ((Submodule.orthogonal_eq_bot_iff).1 orth)

lemma selfAdj_of_surj (h : Symm A)
    (p : Function.Surjective fun x : A.domain => A x + I • (x : H))
    (m : Function.Surjective fun x : A.domain => A x + (-I) • (x : H)) : SelfAdj A := by
  have key (y z : H) (hz : ∀ x : A.domain, inner ℂ (A x) y = inner ℂ (x : H) z) :
      ∃ hd : y ∈ A.domain, z = A ⟨y, hd⟩ := by
    obtain ⟨w, hw⟩ := m (z + (-I) • y)
    simp only at hw
    have e : y = w := by
      refine ext_inner_left ℂ fun v => ?_
      obtain ⟨x, rfl⟩ := p v
      simp only
      have h1 : inner ℂ (A x + I • (x : H)) y = inner ℂ (x : H) (z + (-I) • y) := by
        rw [inner_add_left, inner_add_right, hz x, inner_smul_left, inner_smul_right]; simp
      have h2 : inner ℂ (A x + I • (x : H)) (w : H) = inner ℂ (x : H) (A w + (-I) • (w : H)) := by
        rw [inner_add_left, inner_add_right, h x w, inner_smul_left, inner_smul_right]; simp
      rw [h1, h2, hw]
    subst e
    exact ⟨w.2, (add_right_cancel hw).symm⟩
  exact ⟨fun y => ⟨fun hy => ⟨A ⟨y, hy⟩, fun x => h x ⟨y, hy⟩⟩, fun ⟨z, hz⟩ => (key y z hz).1⟩,
    fun y z hz => (key y z hz).2⟩

/-- Step 1. -/
theorem selfAdj_iff [CompleteSpace H] (_ : Dense (A.domain : Set H)) (h : Symm A) :
    SelfAdj A ↔ (Function.Surjective fun x : A.domain => A x + I • (x : H)) ∧
      Function.Surjective fun x : A.domain => A x + (-I) • (x : H) :=
  ⟨fun k => ⟨selfAdj_surj k (.inl rfl), selfAdj_surj k (.inr rfl)⟩,
    fun k => selfAdj_of_surj h k.1 k.2⟩
end

/-! ### Step 2: from the group to the operator -/

lemma generator_unique_value {S : ContractionSemigroup ℂ H} {x y : H} (h : HasGen S x y) :
    ∃ hx : x ∈ (generator S).domain, generator S ⟨x, hx⟩ = y :=
  ⟨⟨y, h⟩, (generator_spec S _).unique h⟩

/-- `⟨B x, y⟩ + ⟨x, B y⟩ = 0`: differentiate `⟨U t x, U t y⟩ = ⟨x, y⟩` at `0`. -/
lemma skew (U : UnitaryGroup H) {x y x' y' : H} (hx : HasGen U.pos x x')
    (hy : HasGen U.pos y y') : inner ℂ x y' + inner ℂ x' y = 0 := by
  have h := (orbit_deriv hx le_rfl).inner ℂ (orbit_deriv hy le_rfl)
  simp only [T_zero] at h
  have k : HasDerivWithinAt (fun t => inner ℂ (U.pos.T t x) (U.pos.T t y)) 0 (Ici (0 : ℝ)) 0 := by
    have : (fun t => inner ℂ (U.pos.T t x) (U.pos.T t y)) = fun _ => inner ℂ x y := by
      ext t; exact (U.U t).inner_map_map x y
    rw [this]; exact hasDerivWithinAt_const _ _ _
  exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h k

lemma I_smul_neg_I_smul (B : H →ₗ.[ℂ] H) : I • ((-I) • B) = B := by
  rw [smul_smul]; simp

lemma neg_I_smul_I_smul (B : H →ₗ.[ℂ] H) : (-I) • (I • B) = B := by
  rw [smul_smul]; simp

lemma group_selfAdj [CompleteSpace H] (U : UnitaryGroup H) :
    SelfAdj ((-I) • generator U.pos) := by
  set B := generator U.pos
  have val (x : B.domain) : ((-I) • B) x = (-I) • B x := rfl
  have symm : Symm ((-I) • B) := fun x y => by
    have := skew U (generator_spec _ x) (generator_spec _ y)
    change inner ℂ ((-I) • B x) (y : H) = inner ℂ (x : H) ((-I) • B y)
    rw [inner_smul_left, inner_smul_right, eq_neg_of_add_eq_zero_left this]; simp; rfl
  refine selfAdj_of_surj symm (fun y => ?_) (fun y => ?_)
  · obtain ⟨x, hx⟩ := (isResolvent U.pos one_pos).bijective.2 ((-I) • y)
    refine ⟨x, ?_⟩
    change (-I) • B x + I • (x : H) = y
    have : I • ((1 : ℝ) • (x : H) - B x) = I • ((-I) • y) := congrArg _ hx
    rw [smul_smul, one_smul, smul_sub] at this
    simp only [mul_neg, I_mul_I, neg_neg, one_smul] at this
    rw [← this, neg_smul]; abel
  · obtain ⟨x, hx⟩ := (isResolvent U.rev.pos one_pos).bijective.2 (I • y)
    have hg := UnitaryGroup.gen_rev U.rev (generator_spec _ x)
    have hr : HasGen U.pos x (-(generator U.rev.pos x)) := by
      refine Tendsto.congr (fun t => ?_) hg
      simp [UnitaryGroup.pos_apply, UnitaryGroup.rev]
    obtain ⟨hd, e⟩ := generator_unique_value hr
    refine ⟨⟨x, hd⟩, ?_⟩
    change (-I) • B ⟨x, hd⟩ + (-I) • (x : H) = y
    have : (-I) • ((1 : ℝ) • (x : H) - generator U.rev.pos x) = (-I) • (I • y) := congrArg _ hx
    rw [smul_smul, one_smul, smul_sub] at this
    simp only [neg_mul, I_mul_I, neg_neg, one_smul] at this
    rw [e, ← this, smul_neg]; abel

/-! ### Step 3: from the operator to the group -/

section
variable [CompleteSpace H]

/-- If `S'` runs backwards, then `S t (S' t x) = x`: the function `s ↦ S (t - s) (S' (t - s) x)`
has the derivative zero for `x` in the domain. -/
lemma inverse {S S' : ContractionSemigroup ℂ H} (h : ∀ x y, HasGen S' x y → HasGen S x (-y))
    {t : ℝ} (ht : 0 ≤ t) (x : H) : S.T t (S'.T t x) = x := by
  have key (x y) (hx : HasGen S' x y) : S.T t (S'.T t x) = x := by
    have := ftc ht (f := fun s => S.T (t - s) (S'.T (t - s) x)) (f' := fun _ => 0)
      (fun s hs => by
        have a : HasDerivWithinAt (fun r : ℝ => t - r) (-1) (Icc 0 t) s := by
          simpa using ((hasDerivAt_id s).const_sub t).hasDerivWithinAt
        have d := (orbit_deriv hx (sub_nonneg.2 hs.2)).scomp s a fun r hr => sub_nonneg.2 hr.2
        have := prod_deriv hs d (h _ _ (HasGen.map hx (sub_nonneg.2 hs.2)))
        simpa [Function.comp_def] using this) continuousOn_const
    simp only [intervalIntegral.integral_zero, sub_self, sub_zero, T_zero] at this
    exact (sub_eq_zero.1 this.symm).symm
  exact congrFun (((S.T t).continuous.comp (S'.T t).continuous).ext_on (domain_dense S')
    continuous_id fun x hx => key x _ hx.choose_spec) x

variable {S S' : ContractionSemigroup ℂ H} (h : ∀ x y, HasGen S' x y → HasGen S x (-y))
  (h' : ∀ x y, HasGen S x y → HasGen S' x (-y))

/-- `S (max t 0) ∘ S' (max (-t) 0)`: `S t` for `t ≥ 0` and `S' (-t)` for `t ≤ 0`. -/
def W (S S' : ContractionSemigroup ℂ H) (t : ℝ) : H →L[ℂ] H :=
  (S.T (max t 0)).comp (S'.T (max (-t) 0))

include h in
lemma cancel {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (x : H) :
    S.T (a + c) (S'.T (c + b) x) = S.T a (S'.T b x) := by
  rw [S.add ha hc, S'.add hc hb, inverse h hc]

include h in
/-- `S a (S' b x)` depends on `a - b` only. -/
lemma depends {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (e : a - b = a' - b') (x : H) : S.T a (S'.T b x) = S.T a' (S'.T b' x) := by
  rcases le_total a a' with k | k
  · have := cancel h ha hb (sub_nonneg.2 k) x
    rw [← this]; congr 2 <;> [ring; (congr 2; linarith)]
  · have := cancel h ha' hb' (sub_nonneg.2 k) x
    rw [← this]; congr 2 <;> [ring; (congr 2; linarith)]

include h h' in
lemma commute {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : H) :
    S'.T b (S.T a x) = S.T a (S'.T b x) := by
  rcases le_total a b with k | k
  · obtain ⟨c, rfl⟩ := exists_add_of_le k
    have hc : 0 ≤ c := by linarith
    have : S'.T (a + c) (S.T a x) = S'.T c x := by rw [add_comm, S'.add hc ha, inverse h' ha]
    rw [this, S'.add ha hc, inverse h ha]
  · obtain ⟨c, rfl⟩ := exists_add_of_le k
    have hc : 0 ≤ c := by linarith
    rw [S.add hb hc, inverse h' hb, add_comm, S.add hc hb, inverse h hb]

include h h' in
lemma W_add (s t : ℝ) (x : H) : W S S' (s + t) x = W S S' s (W S S' t x) := by
  have m (r : ℝ) : 0 ≤ max r 0 := le_max_right _ _
  have d (r : ℝ) : max r 0 - max (-r) 0 = r := by
    rcases le_total r 0 with k | k
    · rw [max_eq_right k, max_eq_left (by linarith)]; ring
    · rw [max_eq_left k, max_eq_right (by linarith)]; ring
  change S.T _ (S'.T _ x) = S.T _ (S'.T _ (S.T _ (S'.T _ x)))
  rw [commute h h' (m t) (m (-s)), ← S.add (m s) (m t), ← S'.add (m (-s)) (m (-t))]
  exact depends h (m _) (m _) (add_nonneg (m _) (m _)) (add_nonneg (m _) (m _))
    (by linarith [d s, d t, d (s + t)]) x

lemma W_zero (x : H) : W S S' 0 x = x := by simp [W, T_zero]

lemma W_contr (t : ℝ) (x : H) : ‖W S S' t x‖ ≤ ‖x‖ :=
  (S.contr (le_max_right _ _) _).trans (S'.contr (le_max_right _ _) _)

/-- The unitary group composed of `S` and `S'`. Both `W t` and `W (-t)` are contractions. -/
def group (h : ∀ x y, HasGen S' x y → HasGen S x (-y))
    (h' : ∀ x y, HasGen S x y → HasGen S' x (-y)) : UnitaryGroup H where
  U t :=
    { toFun := W S S' t
      invFun := W S S' (-t)
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun x => by rw [← W_add h h', neg_add_cancel, W_zero]
      right_inv := fun x => by rw [← W_add h h', add_neg_cancel, W_zero]
      norm_map' := fun x => le_antisymm (W_contr t x) (by
        have := W_contr (S := S) (S' := S') (-t) (W S S' t x)
        rwa [← W_add h h', neg_add_cancel, W_zero] at this) }
  add := W_add h h'
  cont := fun x => by
    have a : Tendsto (fun t : ℝ => max (-t) 0) (𝓝 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => max (-t) 0 := by fun_prop
      simpa using this.tendsto 0
    have b : Tendsto (fun t : ℝ => max t 0) (𝓝 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => max t 0 := by fun_prop
      simpa using this.tendsto 0
    have p (f : ℝ → ℝ) : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ max (f t) 0 :=
      Eventually.of_forall fun _ => le_max_right _ _
    have := tendsto_T S b (p fun t => t) le_rfl
      (tendsto_T S' a (p fun t => -t) le_rfl (tendsto_const_nhds (x := x)))
    rw [T_zero, T_zero] at this
    exact this

lemma generator_congr {S S' : ContractionSemigroup ℂ H} (h : ∀ t : ℝ, 0 ≤ t → S.T t = S'.T t) :
    generator S = generator S' := by
  refine LinearPMap.eq_of_eq_graph (SetLike.ext fun p => ?_)
  obtain ⟨x, y⟩ := p
  rw [mem_graph, mem_graph]
  refine tendsto_congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [h t (le_of_lt ht)]

lemma group_generator : generator (group h h').pos = generator S :=
  generator_congr fun t ht => ContinuousLinearMap.ext fun x => by
    change S.T (max t 0) (S'.T (max (-t) 0) x) = _
    rw [max_eq_left ht, max_eq_right (by linarith), T_zero]

/-- Two unitary groups with the same generator are equal. -/
lemma group_unique {U V : UnitaryGroup H} (e : generator U.pos = generator V.pos) : U = V := by
  have k (t : ℝ) (ht : 0 ≤ t) (x : H) : U.U t x = V.U t x :=
    congrArg (fun B : H →L[ℂ] H => B x) (unique e ht)
  ext t x
  rcases le_total 0 t with ht | ht
  · exact k t ht x
  · refine (U.U (-t)).injective ?_
    rw [← U.add, neg_add_cancel, U.zero, k (-t) (by linarith), ← V.add, neg_add_cancel, V.zero]

lemma generates {A : H →ₗ.[ℂ] H} (dense : Dense (A.domain : Set H)) (hA : SelfAdj A) {c : ℂ}
    (hc : c = I ∨ c = -I) : ∃ S : ContractionSemigroup ℂ H, generator S = c • A := by
  refine (Dissipative.dissipative (c • A) dense).2 ⟨fun x => ?_, fun y => ?_⟩
  · change RCLike.re (inner ℂ (c • A x) (x : H)) ≤ 0
    have real : (inner ℂ (A x) (x : H)).im = 0 := by
      have := inner_conj_symm (𝕜 := ℂ) (A x) (x : H)
      rw [← hA.symm x x] at this
      exact Complex.conj_eq_iff_im.1 this
    rw [inner_smul_left]
    rcases hc with rfl | rfl <;> simp [Complex.mul_re, real]
  · obtain ⟨x, hx⟩ := selfAdj_surj hA hc (c • y)
    refine ⟨x, ?_⟩
    change (x : H) - c • A x = y
    have := congrArg (fun z => (-c) • z) hx
    simp only [smul_add, smul_smul] at this
    have e : -c * c = 1 := by rcases hc with rfl | rfl <;> simp
    rw [e, one_smul, one_smul] at this
    rw [← this, neg_smul]; abel
end

/-- `ana.semigroups.stone.proof` (Stone), parts (a) and (b). -/
theorem stone [CompleteSpace H] :
    (∀ U : UnitaryGroup H, ∃! A : H →ₗ.[ℂ] H,
      (Dense (A.domain : Set H) ∧ SelfAdj A) ∧ generator U.pos = I • A) ∧
    ∀ A : H →ₗ.[ℂ] H, Dense (A.domain : Set H) → SelfAdj A →
      ∃! U : UnitaryGroup H, generator U.pos = I • A := by
  refine ⟨fun U => ⟨(-I) • generator U.pos, ⟨⟨domain_dense U.pos, group_selfAdj U⟩,
    (I_smul_neg_I_smul _).symm⟩, fun A hA => ?_⟩, fun A dense hA => ?_⟩
  · rw [hA.2, neg_I_smul_I_smul]
  · obtain ⟨S, hS⟩ := generates dense hA (.inl rfl)
    obtain ⟨S', hS'⟩ := generates dense hA (.inr rfl)
    have h (x y) (hx : HasGen S' x y) : HasGen S x (-y) := by
      rw [← mem_graph, hS', LinearPMap.mem_graph_iff] at hx
      obtain ⟨z, rfl, rfl⟩ := hx
      rw [← mem_graph, hS, LinearPMap.mem_graph_iff]
      exact ⟨z, rfl, by change I • A z = -((-I) • A z); simp⟩
    have h' (x y) (hx : HasGen S x y) : HasGen S' x (-y) := by
      rw [← mem_graph, hS, LinearPMap.mem_graph_iff] at hx
      obtain ⟨z, rfl, rfl⟩ := hx
      rw [← mem_graph, hS', LinearPMap.mem_graph_iff]
      exact ⟨z, rfl, by change (-I) • A z = -(I • A z); simp⟩
    have e : generator (group h h').pos = I • A := (group_generator h h').trans hS
    exact ⟨group h h', e, fun V hV => group_unique (hV.trans e.symm)⟩

end Arche.Lessons.OperatorSemigroups.Stone
