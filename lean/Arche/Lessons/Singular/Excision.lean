import Mathlib
import Arche.Lessons.Singular.Homotopy
import Arche.Lessons.Singular.Small

/-! top.singular.excision.proof, Step 6 (spheres) and the certificate for all parts. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Singular.Excision
open Pairs Chains Arche.Lessons.Singular.Small Arche.Lessons.Singular.Homotopy Function
open scoped ContinuousMap
universe u v w
variable {R : Type v} [CommRing R]

/-! ### The spheres and their equators -/
abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-- The unit sphere of `ℝⁿ`, of dimension `n - 1`. -/
abbrev Sph (n : ℕ) : Set (Eu n) := Metric.sphere 0 1

variable {n : ℕ}
/-- The point with the height `h` over `y`. -/
def cn (h : ℝ) (y : Eu n) : Eu (n+1) := WithLp.toLp 2 (Fin.cons h y.ofLp : Fin (n+1) → ℝ)
/-- The coordinates without the height. -/
def tl (x : Eu (n+1)) : Eu n := WithLp.toLp 2 (fun i => x.ofLp i.succ)

lemma continuous_cn : Continuous fun p : ℝ × Eu n => cn p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · exact continuous_fst
  · simp only [Fin.cons_succ]; fun_prop
lemma continuous_tl : Continuous (tl (n := n)) := by
  unfold tl; fun_prop

lemma cn_tl (x : Eu (n+1)) : cn (x.ofLp 0) (tl x) = x := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [cn,tl]
@[simp] lemma tl_cn (h : ℝ) (y : Eu n) : tl (cn h y) = y := by ext i; simp [cn,tl]
lemma smul_cn (c h : ℝ) (y : Eu n) : c • cn h y = cn (c * h) (c • y) := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [cn]
lemma tl_smul (c : ℝ) (x : Eu (n+1)) : tl (c • x) = c • tl x := by ext i; simp [tl]
lemma norm_cn (h : ℝ) (y : Eu n) : ‖cn h y‖^2 = h^2 + ‖y‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  simp [cn]

/-- The north pole. -/
def north (n : ℕ) : Eu (n+1) := cn 1 0
lemma norm_north : ‖north n‖ = 1 := by
  have := norm_cn (n := n) 1 0
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,north]
  rw [norm_zero] at this
  rw [this]; norm_num
def pole (n : ℕ) : Sph (n+1) := ⟨north n,by simp [norm_north]⟩

/-- A point of the sphere without height coordinates is a pole. -/
lemma tl_ne (x : Sph (n+1)) (h : x ≠ pole n) (g : x ≠ -pole n) : tl x.1 ≠ 0 := by
  intro e
  have hx := norm_cn (x.1.ofLp 0) (tl x.1)
  rw [cn_tl,mem_sphere_zero_iff_norm.mp x.2,e,norm_zero] at hx
  have : (x.1.ofLp 0 - 1) * (x.1.ofLp 0 + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with u|u
  · apply h
    apply Subtype.ext
    rw [← cn_tl x.1,e,sub_eq_zero.mp u]
    rfl
  · apply g
    apply Subtype.ext
    rw [← cn_tl x.1,e,eq_neg_of_add_eq_zero_left u]
    change _ = -cn 1 0
    have := smul_cn (-1) 1 (0 : Eu n)
    rw [neg_one_smul] at this
    rw [this,smul_zero,mul_one]

lemma ne_of_tl (x : Sph (n+1)) (h : tl x.1 ≠ 0) : x ≠ pole n ∧ x ≠ -pole n := by
  constructor <;> rintro rfl <;> apply h
  · exact tl_cn _ _
  · change tl (-cn 1 0) = 0
    rw [← neg_one_smul ℝ,tl_smul,tl_cn,smul_zero]

/-- The sphere without the north and the south pole. -/
abbrev Up (n : ℕ) : Set (Sph (n+1)) := {pole n}ᶜ
abbrev Lo (n : ℕ) : Set (Sph (n+1)) := {-pole n}ᶜ

/-- Dividing by the norm. -/
def unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : {x : E // x ≠ 0}) :
    Metric.sphere (0:E) 1 :=
  ⟨‖x.1‖⁻¹ • x.1,by simp [norm_smul,norm_ne_zero_iff.mpr x.2]⟩
lemma continuous_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (unit (E := E)) :=
  Continuous.subtype_mk ((continuous_subtypeVal.norm.inv₀ fun x => norm_ne_zero_iff.mpr x.2).smul
    continuous_subtypeVal) _

/-- The equator is a deformation retract of the sphere without the poles. -/
def equator (n : ℕ) : Sph n ≃ₕ ↥(Up n ∩ Lo n) where
  toFun := ⟨fun y => ⟨⟨cn 0 y.1,by
      have := norm_cn 0 y.1
      rw [mem_sphere_zero_iff_norm.mp y.2] at this
      rw [mem_sphere_zero_iff_norm]
      nlinarith [norm_nonneg (cn 0 y.1)]⟩,ne_of_tl _ (by
        rw [tl_cn]; exact norm_ne_zero_iff.mp (by simp))⟩,by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact continuous_cn.comp (continuous_const.prodMk continuous_subtypeVal)⟩
  invFun := ⟨fun x => unit ⟨tl x.1.1,tl_ne _ x.2.1 x.2.2⟩,continuous_unit.comp
      (Continuous.subtype_mk (continuous_tl.comp
        (continuous_subtypeVal.comp continuous_subtypeVal)) _)⟩
  left_inv := by
    convert ContinuousMap.Homotopic.refl _
    ext y : 2
    simp [unit]
  right_inv := by
    -- Move the height to `0` and divide by the norm.
    have nz (p : unitInterval × ↥(Up n ∩ Lo n)) :
        cn ((p.1:ℝ) * p.2.1.1.ofLp 0) (tl p.2.1.1) ≠ 0 := fun h => by
      apply tl_ne _ p.2.2.1 p.2.2.2
      rw [← tl_cn ((p.1:ℝ) * p.2.1.1.ofLp 0) (tl p.2.1.1),h]
      ext i; simp [tl]
    exact ⟨{
      toFun := fun p => ⟨unit ⟨_,nz p⟩,ne_of_tl _ (by
        change tl (_ • _) ≠ 0
        rw [tl_smul,tl_cn]
        exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (nz p)))
          (tl_ne _ p.2.2.1 p.2.2.2))⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_unit.comp (Continuous.subtype_mk ?_ _)) _
        refine continuous_cn.comp (Continuous.prodMk ?_ ?_)
        · fun_prop
        · exact continuous_tl.comp (by fun_prop)
      map_zero_left := fun x => by
        apply Subtype.ext; apply Subtype.ext
        have e : ‖cn 0 (tl x.1.1)‖ = ‖tl x.1.1‖ := by
          have := norm_cn 0 (tl x.1.1)
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),this]; ring
        simp [unit,smul_cn,e]
      map_one_left := fun x => by
        apply Subtype.ext; apply Subtype.ext
        simp [unit,cn_tl] }⟩

/-- A space that is homeomorphic to a nonempty convex set has no reduced homology. -/
lemma zero_of_convex {X : Type u} [TopologicalSpace X] {E : Type u} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {Q : Set E}
    (hQ : Convex ℝ Q) (x : Q) (e : X ≃ₜ Q) (k : ℕ) : Subsingleton (HRed R X k) := by
  have := Homotopy.partC (R := R) x (convex_contract hQ x) k
  exact (partB_red (R := R) e.toHomotopyEquiv k).1.subsingleton

/-- The sphere without a point is homeomorphic to `ℝⁿ`, by the stereographic projection. -/
lemma punctured (v : Sph (n+1)) (k : ℕ) : Subsingleton (HRed R ↥({v}ᶜ : Set (Sph (n+1))) k) := by
  have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  let s := stereographic hv
  have e₁ : ({v}ᶜ : Set (Sph (n+1))) = s.source := (stereographic_source hv).symm
  let e := (Homeomorph.setCongr e₁).trans (s.toHomeomorphSourceTarget.trans
    ((Homeomorph.setCongr (stereographic_target hv)).trans (Homeomorph.Set.univ _)))
  exact zero_of_convex (Q := {x | x ∈ (Submodule.span ℝ {v.1})ᗮ})
    (Submodule.convex _) ⟨0,Submodule.zero_mem _⟩ e k

/-- Homology of the empty sphere: `R` in the degree `-1`. -/
lemma empty_sphere {X : Type u} [TopologicalSpace X] [IsEmpty X] :
    Nonempty (HRed R X 0 ≃ₗ[R] R) ∧ ∀ k, k ≠ 0 → Subsingleton (HRed R X k) := by
  have no (k : ℕ) : IsEmpty C(Δ (k+1),X) := ⟨fun σ => isEmptyElim (σ (corner 0))⟩
  constructor
  · let c : C(Δ 0,X) →₀ R := Finsupp.single ⟨fun t => isEmptyElim t,by fun_prop⟩ 1
    have every (z : C(Δ 0,X) →₀ R) : z = z ⟨fun t => isEmptyElim t,by fun_prop⟩ • c := by
      ext σ
      rw [show σ = ⟨fun t => isEmptyElim t,by fun_prop⟩ from
        ContinuousMap.ext fun t => isEmptyElim t]
      simp [c]
    let g : HRed R X 0 := cls (z := c) trivial
    refine ⟨(LinearEquiv.ofBijective ((LinearMap.id : R →ₗ[R] R).smulRight g) ⟨?_,?_⟩).symm⟩
    · apply (injective_iff_map_eq_zero _).mpr
      intro r hr
      have hr : cls (P := all (Sing R X)) (Q := none _) (z := r • c) trivial = 0 := hr
      obtain ⟨x,_,q,hq,e⟩ := mem_B.mp ((cls_zero _).mp hr)
      have := no 0
      have hx : x = (0 : (Sing R X).M 1) := Subsingleton.elim (α := C(Δ (0+1),X) →₀ R) x 0
      rw [hx,mem_none.mp hq,map_zero,add_zero] at e
      have e : (0 : C(Δ 0,X) →₀ R) = r • c := e
      have := congrArg (fun z : C(Δ 0,X) →₀ R => z ⟨fun t => isEmptyElim t,by fun_prop⟩) e
      simpa [c] using this.symm
    · intro y
      obtain ⟨z,hz,rfl⟩ := rep y
      exact ⟨_,cls_congr (Q := none (Sing R X)) (P := Pairs.all (Sing R X)) (k := 0) trivial hz
        (every z).symm⟩
  · intro k hk
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    refine ⟨fun x y => ?_⟩
    obtain ⟨z,hz,rfl⟩ := rep x
    obtain ⟨w,hw,rfl⟩ := rep y
    have := no k
    exact cls_congr _ _ (Subsingleton.elim (α := C(Δ (k+1),X) →₀ R) _ _)

/-- The sequence of Mayer and Vietoris for the two punctured spheres. -/
lemma suspend (n k : ℕ) : Nonempty (HRed R (Sph (n+1)) (k+1) ≃ₗ[R] HRed R (Sph n) k) := by
  have cover : interior (Up n) ∪ interior (Lo n) = Set.univ := by
    rw [isOpen_compl_singleton.interior_eq,isOpen_compl_singleton.interior_eq,← Set.compl_inter,
      Set.compl_univ_iff]
    refine Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton.mpr fun h => ?_)
    have h : north n = -north n := congrArg Subtype.val h
    have := norm_north (n := n)
    have h : (2:ℝ) • north n = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h]
      exact neg_add_cancel _
    rw [(smul_eq_zero.mp h).resolve_left two_ne_zero,norm_zero] at this
    exact zero_ne_one this
  obtain ⟨δ,_,h₂,h₃,_⟩ := partD (R := R) cover true
  have := punctured (R := R) (pole n)
  have := punctured (R := R) (-pole n)
  have b : Bijective (δ k) := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨y,rfl⟩ := (h₂ k x).mp hx
      rw [show y = 0 from Subsingleton.elim (α := HRed R ↥(Up n) _ × HRed R ↥(Lo n) _) _ _,map_zero]
    · intro x
      exact (h₃ k x).mp (Subsingleton.elim (α := HRed R ↥(Up n) _ × HRed R ↥(Lo n) _) _ _)
  exact ⟨(LinearEquiv.ofBijective _ b).trans
    (LinearEquiv.ofBijective _ (partB_red (R := R) (equator n) k)).symm⟩

/-- A nonempty space has no reduced homology in the degree `-1`. -/
lemma low {X : Type u} [TopologicalSpace X] (x : X) : Subsingleton (HRed R X 0) := by
  suffices ∀ y : HRed R X 0, y = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro y
  obtain ⟨z,hz,rfl⟩ := rep y
  refine (cls_zero _).mpr (Submodule.mem_sup_left ?_)
  refine supported_into (T := Set.univ) (f := LinearMap.id) (fun σ _ => ?_) z
    (by rw [Finsupp.supported_univ]; trivial)
  refine ⟨Finsupp.single (ContinuousMap.const _ x) 1,trivial,?_⟩
  change bd R X 0 _ = _
  rw [bd_single,Fin.sum_univ_one]
  simp only [Fin.val_zero,pow_zero,one_smul,LinearMap.id_apply]
  congr 1
  exact ContinuousMap.ext fun t => isEmptyElim t

/-- top.singular.excision.proof, Step 6, for the sphere of the dimension `n - 1`: its reduced
homology is `R` in the degree `n - 1` and `0` otherwise. -/
theorem sphere : ∀ n : ℕ, Nonempty (HRed R (Sph n) n ≃ₗ[R] R) ∧
    ∀ k, k ≠ n → Subsingleton (HRed R (Sph n) k) := by
  intro n
  induction n with
  | zero =>
    have : IsEmpty (Sph 0) := ⟨fun x => by
      have := mem_sphere_zero_iff_norm.mp x.2
      rw [Subsingleton.elim x.1 0,norm_zero] at this
      exact zero_ne_one this⟩
    exact empty_sphere
  | succ n ih =>
    refine ⟨⟨(suspend n n).some.trans ih.1.some⟩,fun k hk => ?_⟩
    cases k with
    | zero => exact low (pole n)
    | succ k =>
      have := ih.2 k (by omega)
      exact (suspend (R := R) n k).some.injective.subsingleton

/-- A pair `(X,A)` with a convex `X` and an `A` that is homotopy equivalent to a sphere. -/
lemma sphere_pair {X : Type} [TopologicalSpace X] (hX : ∀ k, Subsingleton (HRed R X k))
    {A : Set X} (e : A ≃ₕ Sph n) :
    Nonempty (HRel R X A n ≃ₗ[R] R) ∧ ∀ k, k ≠ n → Subsingleton (HRel R X A k) := by
  obtain ⟨δ,_,_,h₂,h₃,_⟩ := pairSequence (R := R) A (none _) (none _) (none_le _)
    (into_none _ _) (sub_bij_red A)
  have b (k) : Bijective (δ k) := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨y,rfl⟩ := (h₂ k x).mp hx
      rw [Subsingleton.elim y 0,map_zero]
    · exact fun x => (h₃ k x).mp (Subsingleton.elim _ _)
  let f k := (LinearEquiv.ofBijective _ (b k)).trans
    (LinearEquiv.ofBijective _ (partB_red (R := R) e k))
  refine ⟨⟨(f n).trans (sphere n).1.some⟩,fun k hk => ?_⟩
  have := (sphere (R := R) n).2 k hk
  exact (f k).injective.subsingleton

/-- The unit ball `D^n`. -/
abbrev Ball (n : ℕ) : Set (Eu n) := Metric.closedBall 0 1

lemma ball_pair (n : ℕ) : Nonempty (HRel R (Ball n) (Subtype.val ⁻¹' Sph n) n ≃ₗ[R] R) ∧
    ∀ k, k ≠ n → Subsingleton (HRel R (Ball n) (Subtype.val ⁻¹' Sph n) k) := by
  refine sphere_pair (fun k => zero_of_convex (convex_closedBall _ _) ⟨0,by simp⟩ (.refl _) k)
    (Homeomorph.toHomotopyEquiv ?_)
  exact { toFun := fun x => ⟨x.1.1,x.2⟩
          invFun := fun x => ⟨⟨x.1,Metric.sphere_subset_closedBall x.2⟩,x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }

/-- The sphere is a deformation retract of `ℝⁿ` without the origin. -/
def radial (n : ℕ) : ↥({0}ᶜ : Set (Eu n)) ≃ₕ Sph n where
  toFun := ⟨unit,continuous_unit⟩
  invFun := ⟨fun x => ⟨x.1,norm_ne_zero_iff.mp (by simp)⟩,by fun_prop⟩
  left_inv := by
    have pos (p : unitInterval × ↥({0}ᶜ : Set (Eu n))) :
        0 < (1 - (p.1:ℝ)) * ‖p.2.1‖⁻¹ + p.1 := by
      have h : 0 < ‖p.2.1‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr p.2.2)
      have h₀ := p.1.2.1
      have h₁ := p.1.2.2
      by_cases e : (p.1:ℝ) = 0
      · simp [e] at h ⊢; exact h
      · have : 0 < (p.1:ℝ) := lt_of_le_of_ne h₀ (Ne.symm e)
        have := mul_nonneg (sub_nonneg.mpr h₁) h.le
        linarith
    exact ⟨{
      toFun := fun p => ⟨((1 - (p.1:ℝ)) * ‖p.2.1‖⁻¹ + p.1) • p.2.1,
        smul_ne_zero (pos p).ne' p.2.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have c : Continuous fun p : unitInterval × ↥({0}ᶜ : Set (Eu n)) => ‖p.2.1‖⁻¹ :=
          (continuous_norm.comp (continuous_subtypeVal.comp continuous_snd)).inv₀ fun p => norm_ne_zero_iff.mpr p.2.2
        fun_prop
      map_zero_left := fun x => by apply Subtype.ext; simp; rfl
      map_one_left := fun x => by apply Subtype.ext; simp }⟩
  right_inv := by
    convert ContinuousMap.Homotopic.refl _
    ext y : 2
    change y.1 = ‖y.1‖⁻¹ • y.1
    rw [mem_sphere_zero_iff_norm.mp y.2,inv_one,one_smul]

lemma space_pair (n : ℕ) : Nonempty (HRel R (Eu n) {0}ᶜ n ≃ₗ[R] R) ∧
    ∀ k, k ≠ n → Subsingleton (HRel R (Eu n) {0}ᶜ k) :=
  sphere_pair (fun k => zero_of_convex (convex_univ (𝕜 := ℝ) (E := Eu n)) ⟨0,trivial⟩
    (Homeomorph.Set.univ _).symm k) (radial n)

/-- The connecting map of a pair or a triple: the class of `z`, whose boundary is a chain `y` in
`A`, goes to the class of `y`. -/
def Rule {X : Type u} [TopologicalSpace X] {A : Set X} {Q₀ : Sub (Sing R A)}
    (δ : ∀ k, H (all _) (within R A) (k+1) →ₗ[R] H (all _) Q₀ k) : Prop :=
  ∀ k (z : (Sing R X).M (k+1)) (hz : z ∈ Z (all _) (within R A) (k+1)) (y : (Sing R A).M k)
    (hy : y ∈ Z (all _) Q₀ k), (push R (val A)).f k y = (Sing R X).d k z → δ k (cls hz) = cls hy

/-- top.singular.excision.proof. In the index `k` the homology has the degree `k - 1`; `HB R X r`
is the ordinary homology for `r = false` and the reduced homology for `r = true`.

(a) The sequence of a pair, for ordinary and reduced homology, and the sequence of a triple.
(b) Small simplices. (c) Excision. (d) The sequence of Mayer and Vietoris. (e) Spheres. -/
theorem certificate (R : Type v) [CommRing R] :
    (∀ (X : Type u) [TopologicalSpace X] (A : Set X) (r : Bool),
      ∃ δ : ∀ k, H (all _) (within R A) (k+1) →ₗ[R] HB R A r k, Rule δ ∧
        (∀ k, Exact (mapB R (val A) r k) (inc (le_refl (all _)) (base_le A r) k)) ∧
        (∀ k, Exact (inc (le_refl (all _)) (base_le A r) (k+1)) (δ k)) ∧
        (∀ k, Exact (δ k) (mapB R (val A) r k)) ∧
        Surjective (inc (le_refl (all _)) (base_le (R := R) A r) 0)) ∧
    (∀ (X : Type u) [TopologicalSpace X] (A B : Set X) (h : B ⊆ A),
      ∃ δ : ∀ k, H (all _) (within R A) (k+1) →ₗ[R] H (all (Sing R A)) (within R (val A ⁻¹' B)) k,
        Rule δ ∧
        (∀ k, Exact (map (push R (val A)) (into_all _ (all _))
          (push_into (val A) (Set.mapsTo_preimage _ B)) k)
          (inc (le_refl (all _)) (within_mono h) k)) ∧
        (∀ k, Exact (inc (le_refl (all _)) (within_mono h) (k+1)) (δ k)) ∧
        (∀ k, Exact (δ k) (map (push R (val A)) (into_all _ (all _))
          (push_into (val A) (Set.mapsTo_preimage _ B)) k)) ∧
        Surjective (inc (le_refl (all _)) (within_mono (R := R) h) 0)) ∧
    (∀ (X : Type u) [TopologicalSpace X] (𝒰 : Set (Set X)), (⋃ U ∈ 𝒰, interior U) = Set.univ →
      ∀ r k, Bijective (inc (le_all (small R 𝒰)) (le_refl (base R X r)) k)) ∧
    (∀ (X : Type u) [TopologicalSpace X] (Z A : Set X), Z ⊆ A → closure Z ⊆ interior A →
      ∀ n, Bijective (mapRel R (val Zᶜ) (A := val Zᶜ ⁻¹' A) (Set.mapsTo_preimage _ A) n)) ∧
    (∀ (X : Type u) [TopologicalSpace X] (U V : Set X), interior U ∪ interior V = Set.univ →
      ∀ r, ∃ δ : ∀ k, HB R X r (k+1) →ₗ[R] HB R ↥(U ∩ V) r k,
        (∀ k, Exact (diffs R U V r k) (sums R U V r k)) ∧
        (∀ k, Exact (sums R U V r (k+1)) (δ k)) ∧
        (∀ k, Exact (δ k) (diffs R U V r k)) ∧ Surjective (sums R U V r 0)) ∧
    (∀ n : ℕ,
      (Nonempty (HRed R (Sph (n+1)) (n+1) ≃ₗ[R] R) ∧
        ∀ k, k ≠ n+1 → Subsingleton (HRed R (Sph (n+1)) k)) ∧
      (Nonempty (HRel R (Ball n) (Subtype.val ⁻¹' Sph n) n ≃ₗ[R] R) ∧
        ∀ k, k ≠ n → Subsingleton (HRel R (Ball n) (Subtype.val ⁻¹' Sph n) k)) ∧
      (Nonempty (HRel R (Eu n) {0}ᶜ n ≃ₗ[R] R) ∧
        ∀ k, k ≠ n → Subsingleton (HRel R (Eu n) {0}ᶜ k))) := by
  refine ⟨fun X _ A r => pairSequence A _ _ _ _ (sub_base A r),fun X _ A B h =>
    pairSequence A _ _ (within_mono h) _
      (sub_bij (Set.mapsTo_preimage _ B) fun x hx => ⟨h hx,hx⟩),?_,
    fun X _ Z A _ h n => partC h n,fun X _ U V h r => partD h r,
    fun n => ⟨sphere (n+1),ball_pair n,space_pair n⟩⟩
  intro X _ 𝒰 h r k
  refine partB (fun x => ?_) r k
  simpa using (h ▸ Set.mem_univ x : x ∈ ⋃ U ∈ 𝒰, interior U)
end Arche.Lessons.Singular.Excision
