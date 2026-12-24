import Arche.Lessons.GeoRiemannRoch.RiemannRoch

/-! Steps 1 and 2 of `geo.riemann-roch.serre.proof`: the pairing of families of local functions with
meromorphic forms by residues. -/

open Set Topology Filter Complex Metric Module
open scoped Manifold
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.GeoRiemannRoch.Pairing
open Shared Lift Laurent PrincipalParts Residues Mero Arche.Lessons.GeoRiemannRoch.Finite Poles Spaces
  Effective Canonical RiemannRoch

/-- The families `(r_x)` of functions that are meromorphic at `x`, and holomorphic at `x` for all but
finitely many `x`. The function `r_x` is written in the coordinate of the chart at `x`. -/
def Fam (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] : Submodule ℂ (X → ℂ → ℂ) where
  carrier := {r | (∀ x, MeromorphicAt (r x) (pt x)) ∧
    {x | ¬ 0 ≤ meromorphicOrderAt (r x) (pt x)}.Finite}
  zero_mem' := ⟨fun _ => MeromorphicAt.const 0 _, by
    convert finite_empty using 1; ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
    exact (analyticAt_const (v := (0:ℂ))).meromorphicOrderAt_nonneg⟩
  add_mem' := fun {r t} ⟨r1, r2⟩ ⟨t1, t2⟩ => ⟨fun x => (r1 x).add (t1 x), (r2.union t2).subset
    fun x hx => by
      by_contra k
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at k
      exact hx ((le_min k.1 k.2).trans (meromorphicOrderAt_add (r1 x) (t1 x)))⟩
  smul_mem' := fun c r ⟨r1, r2⟩ => ⟨fun x => (MeromorphicAt.const c _).mul (r1 x), r2.subset
    fun x hx k => hx (by
      have : meromorphicOrderAt ((c • r) x) (pt x) = _ :=
        meromorphicOrderAt_mul (MeromorphicAt.const c (pt x)) (r1 x)
      rw [this]
      exact add_nonneg (analyticAt_const (v := c)).meromorphicOrderAt_nonneg k)⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- `R(D)` -/
def RD (D : X →₀ ℤ) : Submodule ℂ (X → ℂ → ℂ) where
  carrier := {r | r ∈ Fam X ∧ ∀ x, ((-D x : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (r x) (pt x)}
  zero_mem' := ⟨zero_mem _, fun x => by
    rw [show meromorphicOrderAt ((0 : X → ℂ → ℂ) x) (pt x) = ⊤ from
      meromorphicOrderAt_eq_top_iff.2 (.of_forall fun _ => rfl)]; exact le_top⟩
  add_mem' := fun {r t} ⟨r1, r2⟩ ⟨t1, t2⟩ => ⟨add_mem r1 t1, fun x =>
    (le_min (r2 x) (t2 x)).trans (meromorphicOrderAt_add (r1.1 x) (t1.1 x))⟩
  smul_mem' := fun c r ⟨r1, r2⟩ => ⟨Submodule.smul_mem _ c r1, fun x => by
    have : meromorphicOrderAt ((c • r) x) (pt x) = _ :=
      meromorphicOrderAt_mul (MeromorphicAt.const c (pt x)) (r1.1 x)
    rw [this]
    exact (r2 x).trans (le_add_of_nonneg_left (analyticAt_const (v := c)).meromorphicOrderAt_nonneg)⟩

/-- The family of the restrictions. -/
def rest : (Chart X → ℂ → ℂ) →ₗ[ℂ] (X → ℂ → ℂ) where
  toFun s x := s (ph x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `M`, as a space of families. -/
def MM (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] : Submodule ℂ (X → ℂ → ℂ) :=
  (Mer X 0).map rest

/-- `H¹(D) = R / (R(D) + M)` -/
abbrev H1 (D : X →₀ ℤ) := Fam X ⧸ (RD D ⊔ MM X).comap (Fam X).subtype

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] [ConnectedSpace X]

lemma neg_fin {k : ℤ} {s : Chart X → ℂ → ℂ} (hs : s ∈ Mer X k) : {x | ¬ 0 ≤ ord s x}.Finite := by
  by_cases h : s = 0
  · convert finite_empty using 1; ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not, h]
    rw [show ord (0 : Chart X → ℂ → ℂ) x = ⊤ from
      meromorphicOrderAt_eq_top_iff.2 (.of_forall fun _ => rfl)]; exact le_top
  · refine (fin_ord hs h).subset fun x hx k => hx ?_
    rw [← WithTop.coe_untop₀_of_ne_top (ne_top hs h x), k]; rfl

lemma rest_mem {s : Chart X → ℂ → ℂ} (hs : s ∈ Mer X 0) : rest s ∈ Fam X :=
  ⟨fun x => hs.1.1 _ _ (pt_mem x), neg_fin hs⟩

/-- The term `Res_x (r_x ω)`. -/
def term (r : X → ℂ → ℂ) (w : Chart X → ℂ → ℂ) (x : X) : ℂ :=
  res (fun z => r x z * w (ph x) z) (pt x)

lemma term_zero {a b : ℂ → ℂ} {p : ℂ} (ha : MeromorphicAt a p) (hb : MeromorphicAt b p)
    (h : 0 ≤ meromorphicOrderAt a p + meromorphicOrderAt b p) : res (fun z => a z * b z) p = 0 := by
  rw [← meromorphicOrderAt_mul ha hb, (ha.mul hb).meromorphicOrderAt_nonneg_iff] at h
  obtain ⟨g, hg, e⟩ := h
  exact (res_congr e).trans (res_analytic hg)

/-- The sum has only finitely many terms that are not `0`. -/
lemma term_fin {r : X → ℂ → ℂ} {w : Chart X → ℂ → ℂ} (hr : r ∈ Fam X) (hw : w ∈ Mer X 1) :
    (Function.support (term r w)).Finite := by
  refine (hr.2.union (neg_fin hw)).subset fun x hx => ?_
  by_contra k
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at k
  refine hx (term_zero (hr.1 x) (hw.1.1 _ _ (pt_mem x)) ?_)
  exact add_nonneg k.1 k.2

/-- `⟨r, ω⟩ = ∑ Res_x (r_x ω)` -/
def pair : Fam X →ₗ[ℂ] Mer X 1 →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun r w => ∑ᶠ x, term r.1 w.1 x)
    (fun r t w => by
      rw [← finsum_add_distrib (term_fin r.2 w.2) (term_fin t.2 w.2)]
      refine finsum_congr fun x => ?_
      have hw := w.2.1.1 _ _ (pt_mem x)
      have := res_lin (mero_diff ((r.2.1 x).mul hw)) (mero_diff ((t.2.1 x).mul hw)) 1 1
      simp only [one_mul] at this
      refine Eq.trans (congrArg (res · (pt x)) ?_) this
      ext z; change (r.1 x z + t.1 x z) * _ = _; simp only [Pi.mul_apply]; ring)
    (fun c r w => by
      rw [smul_eq_mul, ← smul_eq_mul, smul_finsum]
      refine finsum_congr fun x => ?_
      have hw := w.2.1.1 _ _ (pt_mem x)
      have := res_lin (mero_diff ((r.2.1 x).mul hw)) (mero_diff ((r.2.1 x).mul hw)) c 0
      simp only [zero_mul, add_zero] at this
      refine Eq.trans (congrArg (res · (pt x)) ?_) this
      ext z; change (c * r.1 x z) * _ = _; simp only [Pi.mul_apply]; ring)
    (fun r w v => by
      rw [← finsum_add_distrib (term_fin r.2 w.2) (term_fin r.2 v.2)]
      refine finsum_congr fun x => ?_
      have h := fun w : Mer X 1 => mero_diff ((r.2.1 x).mul (w.2.1.1 _ _ (pt_mem x)))
      have := res_lin (h w) (h v) 1 1
      simp only [one_mul] at this
      refine Eq.trans (congrArg (res · (pt x)) ?_) this
      ext z; change r.1 x z * (w.1 (ph x) z + v.1 (ph x) z) = _; simp only [Pi.mul_apply]; ring)
    (fun c r w => by
      rw [smul_eq_mul, ← smul_eq_mul, smul_finsum]
      refine finsum_congr fun x => ?_
      have h := fun w : Mer X 1 => mero_diff ((r.2.1 x).mul (w.2.1.1 _ _ (pt_mem x)))
      have := res_lin (h w) (h w) c 0
      simp only [zero_mul, add_zero] at this
      refine Eq.trans (congrArg (res · (pt x)) ?_) this
      ext z; change r.1 x z * (c * w.1 (ph x) z) = _; simp only [Pi.mul_apply]; ring)

lemma pair_apply (r : Fam X) (w : Mer X 1) : pair r w = ∑ᶠ x, term r.1 w.1 x := rfl

/-- **Step 1**, for `R(D)`. -/
lemma pair_RD {D : X →₀ ℤ} (r : Fam X) (hr : r.1 ∈ RD D) (w : Mer X 1) (hw : w.1 ∈ I' D) :
    pair r w = 0 := by
  rw [pair_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
  refine term_zero (r.2.1 x) (w.2.1.1 _ _ (pt_mem x)) ?_
  have h1 := hr.2 x
  have h2 := hw.2 x
  rw [_root_.neg_apply, neg_neg] at h2
  change _ ≤ meromorphicOrderAt (w.1 (ph x)) (pt x) at h2
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← WithTop.coe_add, neg_add_cancel]; rfl

/-- **Step 1**, for `M`: the sum of the residues of `f ω` is `0`. -/
lemma pair_M {f : Chart X → ℂ → ℂ} (hf : f ∈ Mer X 0) (w : Mer X 1) :
    pair ⟨rest f, rest_mem hf⟩ w = 0 := by
  have m := Mero.prod_mem hf w.2
  have m' : prod f w.1 ∈ Mer X 1 := by simpa using m
  have h := neg_fin m'
  have t : ∀ x, term (rest f) w.1 x = res (prod f w.1 (ph x)) (pt x) := fun x =>
    (res_congr (prod_near hf w.2 (pt_mem x))).symm
  rw [pair_apply]
  simp only [t]
  rw [finsum_eq_sum_of_support_subset (s := h.toFinset)]
  · exact res_zero m' fun x hx => by simpa using hx
  · intro x hx
    by_contra k
    have k : 0 ≤ ord (prod f w.1) x := by simpa using k
    obtain ⟨g, hg, e⟩ := ((m'.1.1 _ _ (pt_mem x)).meromorphicOrderAt_nonneg_iff).1 k
    exact hx ((res_congr e).trans (res_analytic hg))

open Classical in
/-- The family that is `b` at `x` and `0` elsewhere. -/
def single (x : X) (b : ℂ → ℂ) (y : X) : ℂ → ℂ := if y = x then b else 0

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] [ConnectedSpace X] in
lemma single_self (x : X) (b : ℂ → ℂ) : single x b x = b := by classical exact ite_eq_left rfl
omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] [ConnectedSpace X] in
lemma single_ne {x y : X} (h : y ≠ x) (b : ℂ → ℂ) : single x b y = 0 := by
  classical exact ite_eq_right h

lemma single_mem {x : X} {b : ℂ → ℂ} (hb : MeromorphicAt b (pt x)) : single x b ∈ Fam X := by
  constructor
  · intro y
    by_cases h : y = x
    · subst h; rwa [single_self]
    · rw [single_ne h]; exact MeromorphicAt.const 0 _
  · refine (finite_singleton x).subset fun y hy => ?_
    by_contra h
    refine hy ?_
    rw [single_ne h]
    exact (analyticAt_const (v := (0:ℂ))).meromorphicOrderAt_nonneg

/-- **Step 2**. -/
lemma step_two {E : X →₀ ℤ} (w : Mer X 1) (h : ∀ r : Fam X, r.1 ∈ RD E → pair r w = 0) :
    w.1 ∈ I' E := by
  refine ⟨w.2, fun x => ?_⟩
  rw [_root_.neg_apply, neg_neg]
  by_contra k
  rw [not_le] at k
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt k)
  rw [← hm] at k
  have k : m < E x := by exact_mod_cast k
  have mb := pow_mero (pt x) (-m-1)
  have p := h ⟨single x fun z => (z - pt x)^(-m-1), single_mem mb⟩ ⟨single_mem mb, fun y => by
    by_cases e : y = x
    · subst e
      change _ ≤ meromorphicOrderAt (single y _ y) (pt y)
      rw [single_self, pow_order]; exact WithTop.coe_le_coe.2 (by omega)
    · change _ ≤ meromorphicOrderAt (single x _ y) (pt y)
      rw [single_ne e, show meromorphicOrderAt (0 : ℂ → ℂ) (pt y) = ⊤ from
        meromorphicOrderAt_eq_top_iff.2 (.of_forall fun _ => rfl)]; exact le_top⟩
  rw [pair_apply, finsum_eq_single _ x fun y hy => by
    simp only [term, single_ne hy]
    exact (res_congr (.of_forall fun z => by simp)).trans
      (res_analytic (analyticAt_const (v := (0:ℂ))))] at p
  have c : cf (w.1 (ph x)) (pt x) m = 0 := by
    rw [← p, cf]
    change _ = res (fun z => single x _ x z * _) _
    rw [single_self]; congr 1; ext z; ring
  have := (cf_ord (w.2.1.1 _ _ (pt_mem x)) hm.le).1 c
  change _ ≤ ord w.1 x at this
  rw [← hm] at this
  have : m + 1 ≤ m := by exact_mod_cast this
  omega

end Arche.Lessons.GeoRiemannRoch.Pairing
