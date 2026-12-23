import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.LocallyConvex.WeakDual
import Arche.Lessons.Duality.Separation
import Arche.Lessons.Duality.Alaoglu

noncomputable section
open Set Filter Topology
namespace Arche.Lessons.Duality.KreinMilman

section Faces
variable {X : Type*} [AddCommGroup X] [Module ℝ X] {K F E : Set X}

/-- `e` is an extreme point of `K`. -/
def Extreme (K : Set X) (e : X) : Prop :=
  e ∈ K ∧ ∀ x ∈ K, ∀ y ∈ K, e = (1/2:ℝ) • (x+y) → x = e ∧ y = e

/-- An extreme point is not a proper combination of two different points either. -/
lemma Extreme.proper (hv : Convex ℝ K) {e x y : X} (he : Extreme K e) (hx : x ∈ K) (hy : y ∈ K)
    {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (h : e = s • x + (1-s) • y) : x = e ∧ y = e := by
  let d := min s (1-s)
  have dp : 0 < d := lt_min h0 (sub_pos.mpr h1)
  have ds : d ≤ s := min_le_left _ _
  have dt : d ≤ 1-s := min_le_right _ _
  have hu : e + d • (x-y) ∈ K := by
    have := hv hx hy (show 0 ≤ s+d by linarith) (show 0 ≤ 1-s-d by linarith) (by ring)
    convert this using 1
    rw [h]; module
  have hw : e - d • (x-y) ∈ K := by
    have := hv hx hy (show 0 ≤ s-d by linarith) (show 0 ≤ 1-s+d by linarith) (by ring)
    convert this using 1
    rw [h]; module
  have z := (he.2 _ hu _ hw (by module)).1
  have xy : x = y := sub_eq_zero.mp ((smul_eq_zero.mp (add_eq_left.mp z)).resolve_left dp.ne')
  subst xy
  have : e = x := by rw [h]; module
  exact ⟨this.symm, this.symm⟩

variable [TopologicalSpace X]

/-- `F` is a face of `K`. -/
structure Face (K F : Set X) : Prop where
  nonempty : F.Nonempty
  closed : IsClosed F
  convex : Convex ℝ F
  sub : F ⊆ K
  half : ∀ x ∈ K, ∀ y ∈ K, (1/2:ℝ) • (x+y) ∈ F → x ∈ F ∧ y ∈ F

lemma Face.trans (h : Face F E) (hF : Face K F) : Face K E where
  nonempty := h.nonempty
  closed := h.closed
  convex := h.convex
  sub := h.sub.trans hF.sub
  half x hx y hy hm :=
    have q := hF.half x hx y hy (h.sub hm)
    h.half x q.1 y q.2 hm

/-- The points where `f` takes its maximum form a face. -/
lemma face_max (hc : IsCompact F) (cl : IsClosed F) (hv : Convex ℝ F) (ne : F.Nonempty)
    (f : X →L[ℝ] ℝ) : Face F {x | x ∈ F ∧ ∀ y ∈ F, f y ≤ f x} where
  nonempty := by
    obtain ⟨m,hm,h⟩ := hc.exists_isMaxOn ne f.continuous.continuousOn
    exact ⟨m,hm,fun y hy => h hy⟩
  closed := by
    simp only [ofPred_and, ofPred_forall]
    exact cl.inter (isClosed_biInter fun y _ => isClosed_le continuous_const f.continuous)
  convex := by
    intro x hx y hy a b ha hb s
    refine ⟨hv hx.1 hy.1 ha hb s, fun z hz => ?_⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc f z = a * f z + b * f z := by rw [← add_mul, s, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hx.2 z hz) ha)
        (mul_le_mul_of_nonneg_left (hy.2 z hz) hb)
  sub _ h := h.1
  half x hx y hy h := by
    have a := h.2 x hx
    have b := h.2 y hy
    rw [map_smul, map_add, smul_eq_mul] at a b
    exact ⟨⟨hx, fun z hz => by
      have := h.2 z hz; rw [map_smul, map_add, smul_eq_mul] at this; linarith⟩,
      ⟨hy, fun z hz => by
      have := h.2 z hz; rw [map_smul, map_add, smul_eq_mul] at this; linarith⟩⟩

/-- The intersection of a chain of faces of a compact set is a face. -/
lemma face_chain (hc : IsCompact K) {c : Set (Set X)} (hf : ∀ F ∈ c, Face K F)
    (chain : IsChain (· ⊆ ·) c) (ne : c.Nonempty) : Face K (⋂₀ c) where
  nonempty := by
    let : Nonempty c := ne.to_subtype
    exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
      (fun F hF G hG => (chain.total hF hG).elim (fun h => ⟨F,hF,Subset.rfl,h⟩)
        fun h => ⟨G,hG,h,Subset.rfl⟩)
      (fun F h => (hf F h).nonempty) (fun F h => hc.of_isClosed_subset (hf F h).closed (hf F h).sub)
      (fun F h => (hf F h).closed)
  closed := isClosed_sInter fun F h => (hf F h).closed
  convex := convex_sInter fun F h => (hf F h).convex
  sub := by
    obtain ⟨F,h⟩ := ne
    exact (sInter_subset_of_mem h).trans (hf F h).sub
  half x hx y hy h :=
    ⟨fun F hF => ((hf F hF).half x hx y hy (h F hF)).1,
      fun F hF => ((hf F hF).half x hx y hy (h F hF)).2⟩

variable {ι : Type*} {p : SeminormFamily ℝ X ι}

/-- Step 1. Every face of `K` contains an extreme point of `K`. -/
lemma extreme_in_face (hp : WithSeminorms p) (sep : ∀ x : X, x ≠ 0 → ∃ i, p i x ≠ 0)
    (hc : IsCompact K) (hF : Face K F) : ∃ e ∈ F, Extreme K e := by
  have := hp.T1_of_separating sep
  obtain ⟨F₀,sub,face,least⟩ := zorn_superset_nonempty {F | Face K F}
    (fun c hf chain ne => ⟨⋂₀ c, face_chain hc hf chain ne, fun _ h => sInter_subset_of_mem h⟩) F hF
  have face : Face K F₀ := face
  obtain ⟨x,hx⟩ := face.nonempty
  have single : ∀ y ∈ F₀, y = x := by
    intro y hy
    by_contra hne
    obtain ⟨f,c,c',h1,h,h2⟩ := Separation.separate_compact hp (convex_singleton x)
      (convex_singleton y) (by simpa using Ne.symm hne) (singleton_nonempty x)
      (singleton_nonempty y) isCompact_singleton isClosed_singleton
    have lt : f x < f y := ((h1 x rfl).trans_lt h).trans_le (h2 y rfl)
    have m := face_max (hc.of_isClosed_subset face.closed face.sub) face.closed face.convex
      face.nonempty f
    have := least (m.trans face) m.sub hx
    exact (this.2 y hy).not_gt lt
  refine ⟨x, sub hx, face.sub hx, fun y hy z hz h => ?_⟩
  have := face.half y hy z hz (h ▸ hx)
  exact ⟨single y this.1, single z this.2⟩

/-- Step 2, part (a). -/
lemma krein_milman_a (hp : WithSeminorms p) (sep : ∀ x : X, x ≠ 0 → ∃ i, p i x ≠ 0)
    (ne : K.Nonempty) (hc : IsCompact K) (hv : Convex ℝ K) :
    K = closure (convexHull ℝ {e | Extreme K e}) ∧ ∃ e, Extreme K e := by
  have := hp.isTopologicalAddGroup
  have := hp.continuousSMul
  have := hp.T1_of_separating sep
  have whole : Face K K := ⟨ne, hc.isClosed, hv, Subset.rfl, fun _ hx _ hy _ => ⟨hx,hy⟩⟩
  obtain ⟨e₀,_,he₀⟩ := extreme_in_face hp sep hc whole
  refine ⟨Subset.antisymm (fun x hx => ?_)
    (closure_minimal (convexHull_min (fun _ h => h.1) hv) hc.isClosed), e₀, he₀⟩
  by_contra hn
  set C := closure (convexHull ℝ {e | Extreme K e})
  have inC (e) (he : Extreme K e) : e ∈ C := subset_closure (subset_convexHull ℝ _ he)
  obtain ⟨f,c,c',h1,h,h2⟩ := Separation.separate_compact hp (convex_singleton x)
    (convex_convexHull ℝ {e | Extreme K e}).closure (by simpa using hn) (singleton_nonempty x)
    ⟨e₀, inC _ he₀⟩ isCompact_singleton isClosed_closure
  -- `-f` is larger at `x` than on `C`
  obtain ⟨e,he,hK⟩ := extreme_in_face hp sep hc (face_max hc hc.isClosed hv ne (-f))
  have a : -f x ≤ -f e := he.2 x hx
  have b := h2 e (inC e hK)
  have d := h1 x rfl
  linarith

end Faces

section WeakStar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The weak-star topology is defined by the seminorms `f ↦ |f x|`. -/
lemma weakStar_seminorms : WithSeminorms (WeakDual.pairing ℝ E).toSeminormFamily :=
  LinearMap.IsWeak.withSeminorms (WeakDual.pairing ℝ E)

lemma weakStar_separating (f : WeakDual ℝ E) (hf : f ≠ 0) :
    ∃ x : E, (WeakDual.pairing ℝ E).toSeminormFamily x f ≠ 0 := by
  by_contra! h
  exact hf (DFunLike.ext _ _ fun x => norm_eq_zero.mp (h x))

end WeakStar

section Means
variable {T : Type*} [TopologicalSpace T] [CompactSpace T]

/-- The set `P` of the positive linear functions with `φ(1) = 1`, in the weak-star topology. -/
def P (T : Type*) [TopologicalSpace T] [CompactSpace T] : Set (WeakDual ℝ C(T,ℝ)) :=
  {φ | φ 1 = 1 ∧ ∀ f : C(T,ℝ), 0 ≤ f → 0 ≤ φ f}

/-- A positive linear function with `φ(1) = 1` is bounded by the maximum norm. -/
lemma mean_bound (φ : C(T,ℝ) →ₗ[ℝ] ℝ) (one : φ 1 = 1) (pos : ∀ f, 0 ≤ f → 0 ≤ φ f)
    (f : C(T,ℝ)) : |φ f| ≤ ‖f‖ := by
  have le (t : T) := abs_le.mp ((Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm t))
  have a := pos (‖f‖ • 1 + f) (fun t => by
    have := le t
    change 0 ≤ ‖f‖ * 1 + f t
    linarith)
  have b := pos (‖f‖ • 1 - f) (fun t => by
    have := le t
    change 0 ≤ ‖f‖ * 1 - f t
    linarith)
  rw [map_add, map_smul, one, smul_eq_mul] at a
  rw [map_sub, map_smul, one, smul_eq_mul] at b
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma P_compact : IsCompact (P T) := by
  apply Alaoglu.compact.of_isClosed_subset
  · simp only [P, ofPred_and, ofPred_forall]
    exact (isClosed_eq (WeakDual.continuous_eval continuous_id _) continuous_const).inter
      (isClosed_iInter fun f => isClosed_iInter fun _ =>
        isClosed_le continuous_const (WeakDual.continuous_eval continuous_id _))
  · intro φ hφ
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [one_mul]
    exact mean_bound (WeakDual.toStrongDual φ).toLinearMap hφ.1 hφ.2 f

lemma P_convex : Convex ℝ (P T) := by
  intro φ hφ ψ hψ a b ha hb s
  constructor
  · change a * φ 1 + b * ψ 1 = 1
    rw [hφ.1, hψ.1, mul_one, mul_one, s]
  · intro f hf
    exact add_nonneg (mul_nonneg ha (hφ.2 f hf)) (mul_nonneg hb (hψ.2 f hf))

/-- The linear function `f ↦ φ(h f)`. -/
def times (φ : WeakDual ℝ C(T,ℝ)) (h : C(T,ℝ)) : WeakDual ℝ C(T,ℝ) :=
  StrongDual.toWeakDual ((WeakDual.toStrongDual φ).comp (ContinuousLinearMap.mul ℝ C(T,ℝ) h))

lemma times_apply (φ : WeakDual ℝ C(T,ℝ)) (h f : C(T,ℝ)) : times φ h f = φ (h*f) := rfl

/-- Adding a constant and multiplying by a number moves `h` between `0` and `1`. -/
lemma rescale (h : C(T,ℝ)) : ∃ (k : C(T,ℝ)) (a b : ℝ), 0 < a ∧ (∀ t, 0 < k t ∧ k t < 1) ∧
    h = a • k + b • 1 := by
  let c := ‖h‖+1
  have cp : 0 < c := by positivity
  refine ⟨(2*c)⁻¹ • (h + c • 1), 2*c, -c, by positivity, fun t => ?_, ?_⟩
  · have := abs_le.mp ((Real.norm_eq_abs _).symm.trans_le (h.norm_coe_le_norm t))
    simp only [add_apply, smul_apply, one_apply, smul_eq_mul, mul_one]
    constructor
    · exact mul_pos (by positivity) (by unfold c; linarith)
    · rw [inv_mul_lt_iff₀ (by positivity)]
      unfold c; linarith
  · rw [smul_smul, mul_inv_cancel₀ (by positivity)]
    module

/-- A function with positive values has a positive mean, since it has a positive minimum. -/
lemma mean_pos [Nonempty T] {φ : WeakDual ℝ C(T,ℝ)} (hφ : φ ∈ P T) {g : C(T,ℝ)}
    (hg : ∀ t, 0 < g t) : 0 < φ g := by
  obtain ⟨m,_,hm⟩ := isCompact_univ.exists_isMinOn univ_nonempty g.continuous.continuousOn
  have := hφ.2 (g - g m • 1) (fun t => by
    have : g m ≤ g t := hm (mem_univ t)
    simpa using this)
  rw [map_sub, map_smul, hφ.1, smul_eq_mul, mul_one] at this
  linarith [hg m]

/-- Step 3. An extreme point is multiplicative, first for `0 < h < 1`. -/
lemma multiplicative [Nonempty T] {φ : WeakDual ℝ C(T,ℝ)} (hφ : Extreme (P T) φ)
    (h f : C(T,ℝ)) : φ (h*f) = φ h * φ f := by
  have special (h : C(T,ℝ)) (hh : ∀ t, 0 < h t ∧ h t < 1) (f) : φ (h*f) = φ h * φ f := by
    let s := φ h
    have s0 : 0 < s := mean_pos hφ.1 fun t => (hh t).1
    have s1 : 0 < 1-s := by
      have := mean_pos hφ.1 (g := 1-h) fun t => sub_pos.mpr (hh t).2
      rwa [map_sub, hφ.1.1] at this
    have m1 : s⁻¹ • times φ h ∈ P T := by
      refine ⟨?_, fun f hf => mul_nonneg (inv_nonneg.mpr s0.le) (hφ.1.2 _ fun t =>
        mul_nonneg (hh t).1.le (hf t))⟩
      change s⁻¹ * φ (h*1) = 1
      rw [mul_one]
      exact inv_mul_cancel₀ s0.ne'
    have m2 : (1-s)⁻¹ • times φ (1-h) ∈ P T := by
      refine ⟨?_, fun f hf => mul_nonneg (inv_nonneg.mpr s1.le) (hφ.1.2 _ fun t =>
        mul_nonneg (sub_pos.mpr (hh t).2).le (hf t))⟩
      change (1-s)⁻¹ * φ ((1-h)*1) = 1
      rw [mul_one, map_sub, hφ.1.1]
      exact inv_mul_cancel₀ s1.ne'
    have sum : φ = s • (s⁻¹ • times φ h) + (1-s) • ((1-s)⁻¹ • times φ (1-h)) := by
      rw [smul_smul, smul_smul, mul_inv_cancel₀ s0.ne', mul_inv_cancel₀ s1.ne', one_smul, one_smul]
      apply DFunLike.ext
      intro f
      change φ f = φ (h*f) + φ ((1-h)*f)
      rw [← map_add]
      congr 1
      ring
    have e := (hφ.proper P_convex m1 m2 s0 (by linarith) sum).1
    have e' : s⁻¹ * φ (h*f) = φ f := congrArg (fun ψ : WeakDual ℝ C(T,ℝ) => ψ f) e
    rw [← e', ← mul_assoc, mul_inv_cancel₀ s0.ne', one_mul]
  obtain ⟨k,a,b,_,hk,rfl⟩ := rescale h
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, map_add, map_add, map_smul, map_smul,
    map_smul, map_smul, special k hk, hφ.1.1]
  simp only [smul_eq_mul]
  ring

/-- Step 3. An extreme point is an evaluation. -/
lemma extreme_eval [Nonempty T] {φ : WeakDual ℝ C(T,ℝ)} (hφ : Extreme (P T) φ) :
    ∃ t, ∀ f : C(T,ℝ), φ f = f t := by
  have zero : ∃ t, ∀ f : C(T,ℝ), φ f = 0 → f t = 0 := by
    by_contra! h
    choose f hf hft using h
    obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun t => {x | f t x ≠ 0})
      (fun t => isOpen_ne_fun (f t).continuous continuous_const)
      (fun t _ => mem_iUnion.mpr ⟨t,hft t⟩)
    let g : C(T,ℝ) := ∑ t ∈ s, f t * f t
    have gp (x) : 0 < g x := by
      obtain ⟨t,ht,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
      have : g x = ∑ t ∈ s, f t x * f t x := by simp [g]
      rw [this]
      exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨t,ht,mul_self_pos.mpr hx⟩
    have g0 : φ g = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun t _ => by rw [multiplicative hφ, hf, zero_mul]
    exact (mean_pos hφ.1 gp).ne' g0
  obtain ⟨t,ht⟩ := zero
  refine ⟨t, fun f => ?_⟩
  have := ht (f - φ f • 1) (by rw [map_sub, map_smul, hφ.1.1, smul_eq_mul, mul_one, sub_self])
  simp only [sub_apply, smul_apply, one_apply, smul_eq_mul, mul_one] at this
  linarith

/-- Step 3, converse. An evaluation is an extreme point. -/
lemma eval_extreme {φ : WeakDual ℝ C(T,ℝ)} {t : T} (h : ∀ f : C(T,ℝ), φ f = f t) :
    Extreme (P T) φ := by
  refine ⟨⟨h 1, fun f hf => by rw [h]; exact hf t⟩, fun φ₁ h₁ φ₂ h₂ e => ?_⟩
  have e' (f : C(T,ℝ)) : f t = (1/2) * (φ₁ f + φ₂ f) := by
    rw [← h, e]
    rfl
  have key (f : C(T,ℝ)) (hf : 0 ≤ f) (ht : f t = 0) : φ₁ f = 0 ∧ φ₂ f = 0 := by
    have := e' f
    have a := h₁.2 f hf
    have b := h₂.2 f hf
    constructor <;> linarith
  have val (ψ : WeakDual ℝ C(T,ℝ)) (hψ : ψ ∈ P T)
      (k : ∀ f : C(T,ℝ), 0 ≤ f → f t = 0 → ψ f = 0) : ψ = φ := by
    apply DFunLike.ext
    intro f
    let g : C(T,ℝ) := f - f t • 1
    let m : C(T,ℝ) := ⟨fun x => |g x|, g.continuous.abs⟩
    have m0 := k m (fun x => abs_nonneg _) (by simp [m, g])
    have a := hψ.2 (m-g) (fun x => sub_nonneg.mpr (le_abs_self (g x)))
    have b := hψ.2 (m+g) (fun x => by
      change 0 ≤ |g x| + g x
      linarith [neg_abs_le (g x)])
    rw [map_sub, m0] at a
    rw [map_add, m0] at b
    have g0 : ψ g = 0 := by linarith
    rw [map_sub, map_smul, hψ.1, smul_eq_mul, mul_one] at g0
    rw [h]
    linarith
  exact ⟨val φ₁ h₁ fun f a b => (key f a b).1, val φ₂ h₂ fun f a b => (key f a b).2⟩

/-- Each linear `φ` as in part (b) is continuous, so it is an element of `P`. -/
lemma mem_of_linear (φ : C(T,ℝ) →ₗ[ℝ] ℝ) (one : φ 1 = 1) (pos : ∀ f, 0 ≤ f → 0 ≤ φ f) :
    ∃ ψ ∈ P T, ∀ f, ψ f = φ f :=
  ⟨StrongDual.toWeakDual (φ.mkContinuous 1 fun f => by simpa using mean_bound φ one pos f),
    ⟨one,pos⟩, fun _ => rfl⟩

end Means

/-- ana.duality.krein-milman.proof. (a) A compact convex set is the closed convex hull of its
extreme points. (b) The positive normalised linear functions on `C(T)` form a compact convex set,
and its extreme points are the evaluations. -/
theorem krein_milman :
    (∀ {X ι : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
      {p : SeminormFamily ℝ X ι}, WithSeminorms p → (∀ x : X, x ≠ 0 → ∃ i, p i x ≠ 0) →
      ∀ K : Set X, K.Nonempty → IsCompact K → Convex ℝ K →
        K = closure (convexHull ℝ {e | Extreme K e}) ∧ ∃ e, Extreme K e) ∧
    (∀ (T : Type*) [TopologicalSpace T] [CompactSpace T] [T2Space T] [Nonempty T],
      (∀ φ : C(T,ℝ) →ₗ[ℝ] ℝ, φ 1 = 1 → (∀ f, 0 ≤ f → 0 ≤ φ f) → ∃ ψ ∈ P T, ∀ f, ψ f = φ f) ∧
      IsCompact (P T) ∧ Convex ℝ (P T) ∧
      ∀ φ, Extreme (P T) φ ↔ ∃ t, ∀ f : C(T,ℝ), φ f = f t) :=
  ⟨fun hp sep _ ne hc hv => krein_milman_a hp sep ne hc hv,
    fun _ => ⟨mem_of_linear, P_compact, P_convex, fun _ =>
      ⟨extreme_eval, fun ⟨_,h⟩ => eval_extreme h⟩⟩⟩

end Arche.Lessons.Duality.KreinMilman
