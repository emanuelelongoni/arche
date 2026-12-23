import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Complex.Basic
import Arche.Lessons.Duality.Extension
import Arche.Lessons.Duality.KreinMilman

noncomputable section
open Set Filter Topology Metric
namespace Arche.Lessons.Duality.StoneWeierstrassExtreme

open KreinMilman

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {A : Set C(X,ℝ)}

/-- `A` contains the constants, and sums and products of its elements. -/
structure Closed (A : Set C(X,ℝ)) : Prop where
  const : ∀ c : ℝ, ContinuousMap.const X c ∈ A
  add : ∀ f ∈ A, ∀ g ∈ A, f + g ∈ A
  mul : ∀ f ∈ A, ∀ g ∈ A, f * g ∈ A

omit [CompactSpace X] in
lemma Closed.smul (h : Closed A) (c : ℝ) {f : C(X,ℝ)} (hf : f ∈ A) : c • f ∈ A := by
  have := h.mul _ (h.const c) f hf
  exact this

/-- The closure has the same properties as `A`. -/
lemma Closed.closure (h : Closed A) : Closed (closure A) where
  const c := subset_closure (h.const c)
  add _ hf _ hg := map_mem_closure₂ continuous_add hf hg h.add
  mul _ hf _ hg := map_mem_closure₂ continuous_mul hf hg h.mul

def Closed.space (h : Closed A) : Submodule ℝ C(X,ℝ) where
  carrier := A
  add_mem' hf hg := h.add _ hf _ hg
  zero_mem' := h.const 0
  smul_mem' c _ hf := h.smul c hf

section Dual
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm of an element of the dual space with the weak-star topology. -/
def N (φ : WeakDual ℝ E) : ℝ := ‖WeakDual.toStrongDual φ‖

lemma N_zero : N (0 : WeakDual ℝ E) = 0 := norm_zero (E := StrongDual ℝ E)

lemma N_add (φ ψ : WeakDual ℝ E) : N (φ + ψ) ≤ N φ + N ψ :=
  norm_add_le (WeakDual.toStrongDual φ) (WeakDual.toStrongDual ψ)

lemma N_smul {c : ℝ} (hc : 0 ≤ c) (φ : WeakDual ℝ E) : N (c • φ) = c * N φ :=
  (norm_smul c (WeakDual.toStrongDual φ)).trans (by rw [Real.norm_of_nonneg hc]; rfl)

lemma N_pos {φ : WeakDual ℝ E} (h : φ ≠ 0) : 0 < N φ :=
  norm_pos_iff.mpr fun z : WeakDual.toStrongDual φ = 0 =>
    h (DFunLike.ext _ _ fun x => congrArg (fun ψ : E →L[ℝ] ℝ => ψ x) z)

lemma le_N (φ : WeakDual ℝ E) {f : E} (hf : ‖f‖ ≤ 1) : φ f ≤ N φ :=
  (le_abs_self _).trans (((WeakDual.toStrongDual φ).le_of_opNorm_le_of_le le_rfl hf).trans_eq
    (mul_one _))

/-- A bound on the unit ball bounds the norm. -/
lemma N_le {ψ : WeakDual ℝ E} {c : ℝ} (h : ∀ f : E, ‖f‖ ≤ 1 → ψ f ≤ c) : N ψ ≤ c := by
  have hc : 0 ≤ c := by simpa using h 0 (by simp)
  apply (WeakDual.toStrongDual ψ).opNorm_le_bound hc
  intro f
  change ‖ψ f‖ ≤ _
  rcases eq_or_ne f 0 with rfl|hf
  · simp
  have hn : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have unit : ‖‖f‖⁻¹ • f‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have a := h _ unit
  have b := h (-(‖f‖⁻¹ • f)) (by rwa [norm_neg])
  rw [map_neg] at b
  rw [map_smul, smul_eq_mul] at a b
  rw [Real.norm_eq_abs, ← div_le_iff₀ hn, div_eq_inv_mul]
  rw [← abs_of_pos (inv_pos.mpr hn), ← abs_mul]
  exact abs_le.mpr ⟨by linarith, a⟩

variable {A : Set E}

/-- The set `M` of the linear functions of norm at most `1` that vanish on `A`. -/
def M (A : Set E) : Set (WeakDual ℝ E) := {φ | N φ ≤ 1 ∧ ∀ a ∈ A, φ a = 0}

lemma M_compact : IsCompact (M A) := by
  have : M A = {φ | ‖WeakDual.toStrongDual φ‖ ≤ 1} ∩ ⋂ a ∈ A, {φ | φ a = 0} := by
    ext φ
    simp [M, N]
  rw [this]
  exact Alaoglu.compact.inter_right (isClosed_biInter fun a _ =>
    isClosed_eq (WeakDual.continuous_eval continuous_id _) continuous_const)

lemma M_convex : Convex ℝ (M A) := by
  intro φ hφ ψ hψ a b ha hb s
  constructor
  · apply (N_add _ _).trans
    rw [N_smul ha, N_smul hb]
    nlinarith [hφ.1, hψ.1]
  · intro f hf
    change a * φ f + b * ψ f = 0
    rw [hφ.2 f hf, hψ.2 f hf, mul_zero, mul_zero, add_zero]

lemma M_zero : (0 : WeakDual ℝ E) ∈ M A := ⟨N_zero.trans_le zero_le_one, fun _ _ => rfl⟩

/-- A multiple of norm `1` of a function that vanishes on `A` belongs to `M`. -/
lemma M_unit {φ : WeakDual ℝ E} (h0 : 0 < N φ) (h : ∀ a ∈ A, φ a = 0) : (N φ)⁻¹ • φ ∈ M A := by
  constructor
  · rw [N_smul (inv_nonneg.mpr h0.le), inv_mul_cancel₀ h0.ne']
  · intro a ha
    change (N φ)⁻¹ * φ a = 0
    rw [h a ha, mul_zero]

/-- Step 1, the extreme point: if `M` has an element other than `0`, it has an extreme point of
norm `1`, by the theorem of Krein and Milman. -/
lemma extreme_unit {ψ : WeakDual ℝ E} (hψ : ψ ∈ M A) (hne : ψ ≠ 0) :
    ∃ φ, Extreme (M A) φ ∧ φ ≠ 0 ∧ N φ = 1 := by
  have : T1Space (WeakDual ℝ E) := weakStar_seminorms.T1_of_separating weakStar_separating
  obtain ⟨hull,_⟩ := krein_milman_a weakStar_seminorms weakStar_separating ⟨_,M_zero⟩
    (M_compact (A := A)) M_convex
  obtain ⟨φ,hφ,h0⟩ : ∃ φ, Extreme (M A) φ ∧ φ ≠ 0 := by
    by_contra! all
    have sub : closure (convexHull ℝ {e | Extreme (M A) e}) ⊆ {0} :=
      closure_minimal (convexHull_min (fun e he => all e he) (convex_singleton 0))
        isClosed_singleton
    exact hne (sub (hull ▸ hψ))
  refine ⟨φ, hφ, h0, le_antisymm hφ.1.1 (le_of_not_gt fun lt => ?_)⟩
  -- otherwise `φ` lies strictly between `0` and a multiple in `M`
  have r0 := N_pos h0
  exact h0 (hφ.proper M_convex (M_unit r0 hφ.1.2) M_zero r0 lt (by
    rw [smul_smul, mul_inv_cancel₀ r0.ne', one_smul, smul_zero, add_zero])).2.symm

end Dual

/-- Step 1, the extension: `a + t f ↦ t δ` with the distance `δ` of `f` from `A`. -/
lemma exists_nonzero (h : Closed A) (cl : IsClosed A) {f : C(X,ℝ)} (hf : f ∉ A) :
    ∃ φ ∈ M A, φ ≠ 0 := by
  let δ := infDist f A
  have ne : A.Nonempty := ⟨_, h.const 0⟩
  have hδ : 0 < δ := (cl.notMem_iff_infDist_pos ne).mp hf
  let g : C(X,ℝ) →ₗ.[ℝ] ℝ := ⟨h.space, 0⟩
  let G := g.supSpanSingleton f δ hf
  have val (a : C(X,ℝ)) (ha : a ∈ A) (t : ℝ) (m : a + t • f ∈ G.domain) :
      G ⟨a + t • f, m⟩ = t * δ := by
    have := LinearPMap.supSpanSingleton_apply_mk g f δ hf a ha t
    simpa [g] using this
  have bd (x : G.domain) : |G x| ≤ 1 * ‖(x : C(X,ℝ))‖ := by
    obtain ⟨x,m⟩ := x
    obtain ⟨a,ha,y,hy,rfl⟩ := Submodule.mem_sup.mp m
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [val a ha, one_mul, abs_mul, abs_of_pos hδ]
    rcases eq_or_ne t 0 with rfl|ht
    · simp
    · have near := infDist_le_dist_of_mem (x := f) (h.smul (-t⁻¹) ha)
      calc |t| * δ ≤ |t| * dist f (-t⁻¹ • a) := mul_le_mul_of_nonneg_left near (abs_nonneg t)
        _ = ‖a + t • f‖ := by
          rw [dist_eq_norm, ← Real.norm_eq_abs, ← norm_smul, smul_sub, smul_smul]
          congr 1
          rw [mul_neg, mul_inv_cancel₀ ht]
          module
  obtain ⟨F,hF,norm⟩ := Extension.real_continuous G.domain zero_le_one G.toFun bd
  have mem (a : C(X,ℝ)) (ha : a ∈ A) (t : ℝ) : a + t • f ∈ G.domain :=
    Submodule.add_mem_sup ha (Submodule.smul_mem _ t (Submodule.mem_span_singleton_self f))
  have at' (a : C(X,ℝ)) (ha : a ∈ A) (t : ℝ) : F (a + t • f) = t * δ :=
    (hF ⟨_, mem a ha t⟩).trans (val a ha t _)
  refine ⟨StrongDual.toWeakDual F, ⟨norm, fun a ha => ?_⟩, fun z => ?_⟩
  · have := at' a ha 0
    rwa [zero_smul, add_zero, zero_mul] at this
  · have := at' 0 (h.const 0) 1
    rw [one_smul, zero_add, one_mul] at this
    have z' : F f = 0 := congrArg (fun ψ : WeakDual ℝ C(X,ℝ) => ψ f) z
    linarith

/-- Step 2 for `0 < h < 1`: the two parts have norms with the sum `1`. -/
lemma constant_special (hA : Closed A) {φ : WeakDual ℝ C(X,ℝ)} (hφ : Extreme (M A) φ)
    (h0 : φ ≠ 0) (n1 : N φ = 1) {h : C(X,ℝ)} (hh : h ∈ A)
    (range : ∀ x, 0 < h x ∧ h x < 1) : ∃ s : ℝ, ∀ f, φ (h * f) = s * φ f := by
  let φ₁ := times φ h
  let φ₂ := times φ (1-h)
  have hh' : 1 - h ∈ A := by
    have := hA.add _ (hA.const 1) _ (hA.smul (-1) hh)
    rwa [neg_one_smul, ← sub_eq_add_neg] at this
  have sum : φ = φ₁ + φ₂ := by
    apply DFunLike.ext
    intro f
    change φ f = φ (h*f) + φ ((1-h)*f)
    rw [← map_add]
    congr 1
    ring
  have joint (f g : C(X,ℝ)) (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) : φ₁ f + φ₂ g ≤ 1 := by
    have small : ‖h*f + (1-h)*g‖ ≤ 1 := by
      apply (ContinuousMap.norm_le _ zero_le_one).mpr
      intro x
      have a := (f.norm_coe_le_norm x).trans hf
      have b := (g.norm_coe_le_norm x).trans hg
      rw [Real.norm_eq_abs] at a b ⊢
      have r := range x
      change |h x * f x + (1 - h x) * g x| ≤ 1
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_pos r.1, abs_of_pos (sub_pos.mpr r.2)]
      nlinarith
    calc φ₁ f + φ₂ g = φ (h*f + (1-h)*g) := (map_add φ _ _).symm
      _ ≤ 1 := (le_N φ small).trans_eq n1
  have norms : N φ₁ + N φ₂ = 1 := by
    apply le_antisymm
    · have a (g : C(X,ℝ)) (hg : ‖g‖ ≤ 1) : N φ₁ ≤ 1 - φ₂ g :=
        N_le fun f hf => by linarith [joint f g hf hg]
      have b : N φ₂ ≤ 1 - N φ₁ :=
        N_le fun g hg => by linarith [a g hg]
      linarith
    · rw [← n1, sum]
      exact N_add _ _
  -- `k` is invertible, so `f ↦ φ(k f)` is not zero
  have nonzero (k : C(X,ℝ)) (hk : ∀ x, 0 < k x) : 0 < N (times φ k) := by
    apply N_pos
    intro z
    apply h0
    apply DFunLike.ext
    intro f
    let inv : C(X,ℝ) := ⟨fun x => (k x)⁻¹, k.continuous.inv₀ fun x => (hk x).ne'⟩
    have : k * (inv * f) = f := by
      ext x
      exact mul_inv_cancel_left₀ (hk x).ne' (f x)
    have z' : φ (k * (inv * f)) = 0 := congrArg (fun ψ : WeakDual ℝ C(X,ℝ) => ψ (inv*f)) z
    rwa [this] at z'
  have p1 : 0 < N φ₁ := nonzero h fun x => (range x).1
  have p2 : 0 < N φ₂ := nonzero (1-h) fun x => sub_pos.mpr (range x).2
  have inM (k : C(X,ℝ)) (hk : k ∈ A) (pos : 0 < N (times φ k)) :
      (N (times φ k))⁻¹ • times φ k ∈ M A :=
    M_unit pos fun a ha => hφ.1.2 _ (hA.mul k hk a ha)
  have e := (hφ.proper M_convex (inM h hh p1) (inM (1-h) hh' p2) p1 (by linarith) (by
    rw [show 1 - N φ₁ = N φ₂ by linarith, smul_smul, smul_smul, mul_inv_cancel₀ p1.ne',
      mul_inv_cancel₀ p2.ne', one_smul, one_smul]
    exact sum)).1
  refine ⟨N φ₁, fun f => ?_⟩
  have e' : (N φ₁)⁻¹ * φ (h*f) = φ f := congrArg (fun ψ : WeakDual ℝ C(X,ℝ) => ψ f) e
  rw [← e', ← mul_assoc, mul_inv_cancel₀ p1.ne', one_mul]

/-- Step 2. For each `h ∈ A` there is `s` with `φ((h - s) f) = 0` for all `f`. -/
lemma constant (hA : Closed A) {φ : WeakDual ℝ C(X,ℝ)} (hφ : Extreme (M A) φ)
    (h0 : φ ≠ 0) (n1 : N φ = 1) {h : C(X,ℝ)} (hh : h ∈ A) :
    ∃ s : ℝ, ∀ f, φ ((h - ContinuousMap.const X s) * f) = 0 := by
  obtain ⟨k,a,b,ha,hk,e⟩ := rescale h
  have kA : k ∈ A := by
    have : k = a⁻¹ • (h + ContinuousMap.const X (-b)) := by
      ext x
      rw [e]
      change k x = a⁻¹ * (a * k x + b * 1 + -b)
      field_simp
      ring
    rw [this]
    exact hA.smul _ (hA.add _ hh _ (hA.const _))
  obtain ⟨s,hs⟩ := constant_special hA hφ h0 n1 kA hk
  refine ⟨a*s+b, fun f => ?_⟩
  have : (h - ContinuousMap.const X (a*s+b)) * f = a • (k*f) - (a*s) • f := by
    ext x
    rw [e]
    change (a * k x + b * 1 - (a*s+b)) * f x = a * (k x * f x) - a*s*f x
    ring
  rw [this, map_sub, map_smul, map_smul, hs, smul_eq_mul, smul_eq_mul]
  ring

/-- The ideal `J` of all `g` with `φ(g f) = 0` for all `f`. -/
def J (φ : WeakDual ℝ C(X,ℝ)) : Set C(X,ℝ) := {g | ∀ f, φ (g*f) = 0}

lemma J_closed (φ : WeakDual ℝ C(X,ℝ)) : IsClosed (J φ) := by
  simp only [J, ofPred_forall]
  exact isClosed_iInter fun f => isClosed_eq
    ((WeakDual.toStrongDual φ).continuous.comp (continuous_id.mul continuous_const))
    continuous_const

/-- Step 3. A function that vanishes at the common zeros of `J` belongs to `J`. -/
lemma mem_J (φ : WeakDual ℝ C(X,ℝ)) (f : C(X,ℝ))
    (hf : ∀ x, (∀ g ∈ J φ, g x = 0) → f x = 0) : f ∈ J φ := by
  rw [← (J_closed φ).closure_eq, Metric.mem_closure_iff]
  intro ε he
  let U := {x | |f x| < ε/2}
  have oU : IsOpen U := isOpen_lt f.continuous.abs continuous_const
  have cU : IsCompact Uᶜ := oU.isClosed_compl.isCompact
  -- finitely many elements of `J` have no common zero outside `U`
  obtain ⟨s,hs⟩ := cU.elim_finite_subcover (fun g : J φ => {x | g.1 x ≠ 0})
    (fun g => isOpen_ne_fun g.1.continuous continuous_const) (by
      intro x hx
      by_contra hn
      apply hx
      have : f x = 0 := hf x fun g hg => by
        by_contra hne
        exact hn (mem_iUnion.mpr ⟨⟨g,hg⟩,hne⟩)
      change |f x| < ε/2
      rw [this, abs_zero]
      exact half_pos he)
  let g : C(X,ℝ) := ∑ i ∈ s, i.1 * i.1
  have gv (x) : g x = ∑ i ∈ s, i.1 x * i.1 x := by simp [g]
  have g0 (x) : 0 ≤ g x := by
    rw [gv]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have gJ (k : C(X,ℝ)) : g * k ∈ J φ := by
    intro q
    rw [mul_assoc, Finset.sum_mul, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [mul_assoc]; exact i.2 _
  -- a positive minimum of `g` outside `U`
  obtain ⟨m,hm,gm⟩ : ∃ m > 0, ∀ x ∈ Uᶜ, m ≤ g x := by
    rcases (Uᶜ).eq_empty_or_nonempty with h|h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨y,hy,hmin⟩ := cU.exists_isMinOn h g.continuous.continuousOn
      refine ⟨g y, ?_, fun x hx => hmin hx⟩
      obtain ⟨i,hi,hne⟩ := mem_iUnion₂.mp (hs hy)
      rw [gv]
      exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,hi,mul_self_pos.mpr hne⟩
  let η := m * (ε/2) / (‖f‖+1)
  have hη : 0 < η := by positivity
  have den (x) : 0 < g x + η := by linarith [g0 x]
  let k : C(X,ℝ) := ⟨fun x => f x / (g x + η),
    f.continuous.div (g.continuous.add continuous_const) fun x => (den x).ne'⟩
  refine ⟨g*k, gJ k, lt_of_le_of_lt ?_ (half_lt_self he)⟩
  apply (ContinuousMap.dist_le (half_pos he).le).mpr
  intro x
  have diff : f x - (g*k) x = η / (g x + η) * f x := by
    change f x - g x * (f x / (g x + η)) = _
    have := (den x).ne'
    field_simp
    ring
  rw [Real.dist_eq, diff, abs_mul, abs_of_pos (div_pos hη (den x))]
  by_cases hx : x ∈ U
  · have : η / (g x + η) ≤ 1 := (div_le_one (den x)).mpr (by linarith [g0 x])
    exact (mul_le_of_le_one_left (abs_nonneg _) this).trans (le_of_lt hx)
  · have fx : |f x| ≤ ‖f‖ := f.norm_coe_le_norm x
    have gx := gm x hx
    rw [div_mul_eq_mul_div, div_le_iff₀ (den x)]
    calc η * |f x| ≤ η * (‖f‖+1) := mul_le_mul_of_nonneg_left (by linarith) hη.le
      _ = ε/2 * m := by unfold η; field_simp
      _ ≤ ε/2 * (g x + η) := mul_le_mul_of_nonneg_left (by linarith) (half_pos he).le

/-- Steps 1 to 3. A closed `A` that separates the points is the whole space. -/
lemma everything (hA : Closed A) (cl : IsClosed A)
    (sep : ∀ x y, x ≠ y → ∃ f ∈ A, f x ≠ f y) (f : C(X,ℝ)) : f ∈ A := by
  by_contra hf
  obtain ⟨_,hψ,hne⟩ := exists_nonzero hA cl hf
  obtain ⟨φ,hφ,h0,n1⟩ := extreme_unit hψ hne
  -- `J` has at most one common zero
  have one (x y : X) (hx : ∀ g ∈ J φ, g x = 0) (hy : ∀ g ∈ J φ, g y = 0) : x = y := by
    by_contra hne
    obtain ⟨h,hh,hxy⟩ := sep x y hne
    obtain ⟨s,hs⟩ := constant hA hφ h0 n1 hh
    have a : h x - s = 0 := hx _ hs
    have b : h y - s = 0 := hy _ hs
    exact hxy (by linarith)
  apply h0
  apply DFunLike.ext
  intro f
  change φ f = 0
  by_cases ex : ∃ p, ∀ g ∈ J φ, g p = 0
  · obtain ⟨p,hp⟩ := ex
    have a := mem_J φ (f - f p • 1) (fun x hx => by
      rw [one x p hx hp]
      change f p - f p * 1 = 0
      ring) 1
    have b : φ 1 = 0 := hφ.1.2 _ (hA.const 1)
    rwa [mul_one, map_sub, map_smul, b, smul_zero, sub_zero] at a
  · have a := mem_J φ f (fun x hx => (ex ⟨x,hx⟩).elim) 1
    rwa [mul_one] at a

/-- Part (a). -/
lemma real (hA : Closed A) (sep : ∀ x y, x ≠ y → ∃ f ∈ A, f x ≠ f y) (f : C(X,ℝ))
    {ε : ℝ} (he : 0 < ε) : ∃ g ∈ A, ∀ x, |f x - g x| ≤ ε := by
  have := everything hA.closure isClosed_closure (fun x y hxy =>
    (sep x y hxy).imp fun f h => ⟨subset_closure h.1, h.2⟩) f
  obtain ⟨g,hg,h⟩ := Metric.mem_closure_iff.mp this ε he
  exact ⟨g, hg, fun x => (ContinuousMap.dist_apply_le_dist x).trans h.le⟩

/-- A real function as a complex one. -/
def up (g : C(X,ℝ)) : C(X,ℂ) := ⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩

/-- Step 4, part (b): the real functions in `A` satisfy the assumptions of (a). -/
lemma complex {A : Set C(X,ℂ)} (const : ∀ c : ℂ, ContinuousMap.const X c ∈ A)
    (add : ∀ f ∈ A, ∀ g ∈ A, f + g ∈ A) (mul : ∀ f ∈ A, ∀ g ∈ A, f * g ∈ A)
    (conj : ∀ f ∈ A, star f ∈ A) (sep : ∀ x y, x ≠ y → ∃ f ∈ A, f x ≠ f y) (f : C(X,ℂ))
    {ε : ℝ} (he : 0 < ε) : ∃ g ∈ A, ∀ x, ‖f x - g x‖ ≤ ε := by
  let R : Set C(X,ℝ) := {g | up g ∈ A}
  let re (f : C(X,ℂ)) : C(X,ℝ) := ⟨fun x => (f x).re, Complex.continuous_re.comp f.continuous⟩
  let im (f : C(X,ℂ)) : C(X,ℝ) := ⟨fun x => (f x).im, Complex.continuous_im.comp f.continuous⟩
  have hR : Closed R := by
    refine ⟨fun c => const c, fun g hg k hk => ?_, fun g hg k hk => ?_⟩
    · have : up (g+k) = up g + up k := by ext x; exact Complex.ofReal_add _ _
      change up (g+k) ∈ A
      rw [this]
      exact add _ hg _ hk
    · have : up (g*k) = up g * up k := by ext x; exact Complex.ofReal_mul _ _
      change up (g*k) ∈ A
      rw [this]
      exact mul _ hg _ hk
  have hre (f) (hf : f ∈ A) : re f ∈ R := by
    have : up (re f) = ContinuousMap.const X (1/2) * (f + star f) := by
      ext x
      change ((f x).re : ℂ) = 1/2 * (f x + (starRingEnd ℂ) (f x))
      rw [Complex.add_conj]
      push_cast
      ring
    change up (re f) ∈ A
    rw [this]
    exact mul _ (const _) _ (add _ hf _ (conj f hf))
  have him (f) (hf : f ∈ A) : im f ∈ R := by
    have : up (im f) = ContinuousMap.const X (1/(2*Complex.I)) *
        (f + ContinuousMap.const X (-1) * star f) := by
      ext x
      change ((f x).im : ℂ) = 1/(2*Complex.I) * (f x + (-1) * (starRingEnd ℂ) (f x))
      rw [neg_one_mul, ← sub_eq_add_neg, Complex.sub_conj]
      have := Complex.I_ne_zero
      push_cast
      field_simp
    change up (im f) ∈ A
    rw [this]
    exact mul _ (const _) _ (add _ hf _ (mul _ (const _) _ (conj f hf)))
  have sepR : ∀ x y, x ≠ y → ∃ g ∈ R, g x ≠ g y := by
    intro x y hxy
    obtain ⟨f,hf,hne⟩ := sep x y hxy
    by_cases h : (f x).re = (f y).re
    · exact ⟨im f, him f hf, fun h' => hne (Complex.ext h h')⟩
    · exact ⟨re f, hre f hf, h⟩
  obtain ⟨g,hg,a⟩ := real hR sepR (re f) (half_pos he)
  obtain ⟨k,hk,b⟩ := real hR sepR (im f) (half_pos he)
  refine ⟨up g + ContinuousMap.const X Complex.I * up k, add _ hg _ (mul _ (const _) _ hk),
    fun x => ?_⟩
  have d : f x - (up g + ContinuousMap.const X Complex.I * up k) x =
      ((re f x - g x : ℝ) : ℂ) + Complex.I * ((im f x - k x : ℝ) : ℂ) := by
    change f x - ((g x : ℂ) + Complex.I * (k x : ℂ)) =
      (((f x).re - g x : ℝ) : ℂ) + Complex.I * (((f x).im - k x : ℝ) : ℂ)
    conv_lhs => rw [← Complex.re_add_im (f x)]
    push_cast
    ring
  rw [d]
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
  exact (add_le_add (a x) (b x)).trans_eq (add_halves ε)

/-- top.compact.stone-weierstrass.proof-by-extreme-points. De Branges' proof of both parts of the
theorem of Stone and Weierstrass on a compact space. -/
theorem stone_weierstrass (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    (∀ A : Set C(X,ℝ), (∀ c : ℝ, ContinuousMap.const X c ∈ A) →
      (∀ f ∈ A, ∀ g ∈ A, f + g ∈ A ∧ f * g ∈ A) → (∀ x y, x ≠ y → ∃ f ∈ A, f x ≠ f y) →
      ∀ f : C(X,ℝ), ∀ ε > 0, ∃ g ∈ A, ∀ x, |f x - g x| ≤ ε) ∧
    (∀ A : Set C(X,ℂ), (∀ c : ℂ, ContinuousMap.const X c ∈ A) →
      (∀ f ∈ A, ∀ g ∈ A, f + g ∈ A ∧ f * g ∈ A) → (∀ f ∈ A, star f ∈ A) →
      (∀ x y, x ≠ y → ∃ f ∈ A, f x ≠ f y) →
      ∀ f : C(X,ℂ), ∀ ε > (0:ℝ), ∃ g ∈ A, ∀ x, ‖f x - g x‖ ≤ ε) :=
  ⟨fun _ c op sep f _ he => real ⟨c, fun f hf g hg => (op f hf g hg).1,
      fun f hf g hg => (op f hf g hg).2⟩ sep f he,
    fun _ c op conj sep f _ he => complex c (fun f hf g hg => (op f hf g hg).1)
      (fun f hf g hg => (op f hf g hg).2) conj sep f he⟩

end Arche.Lessons.Duality.StoneWeierstrassExtreme
