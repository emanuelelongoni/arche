import Arche.Lessons.CharacteristicClasses.Cochains
import Arche.Lessons.Singular.Excision

/-! Cohomology of pairs of spaces, with the long exact sequences, homotopy invariance, excision,
the sequence of Mayer and Vietoris, and the cohomology of a point and of `(ℝᵐ, ℝᵐ ∖ 0)`
(top.singular.cohomology.proof, Steps 1, 2 and 5).

As in `Arche.Lessons.Singular.Chains` the index `k` counts corners, so cochains of degree `n` have
the index `n+1`. The cochains of the index `0` are functions on the one simplex without corners,
which lies in every subset; so they are `0` in the complex of any pair. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.CharacteristicClasses.Relative
open Function Arche.Lessons.Singular Arche.Lessons.Singular.Pairs Arche.Lessons.Singular.Chains
open Arche.Lessons.CharacteristicClasses.Cochains hiding rep
open Arche.Lessons.Singular.Small (within_mono within_small incl)
universe u v w

variable {R : Type v} [CommRing R]

/-! ### Cochains that vanish on a subcomplex -/
section algebra
variable {C : Cx.{u} R} {D : Cx.{w} R}

/-- Linear maps `f : C_k → R` that vanish on `Q`, with `δ f = f ∘ ∂`. -/
def Ch (C : Cx.{u} R) (Q : Sub C) : Co.{max u v} R where
  M k := {f : C.M k →ₗ[R] R // f ∈ (Q.S k).dualAnnihilator}
  δ k := ((C.d k).lcomp R R ∘ₗ (Q.S k).dualAnnihilator.subtype).codRestrict
    (Q.S (k+1)).dualAnnihilator fun f => (Submodule.mem_dualAnnihilator _).mpr fun x hx =>
      (Submodule.mem_dualAnnihilator _).mp f.2 _ (Q.cl k x hx)
  δδ k f := Subtype.ext (LinearMap.ext fun x => by
    change f.1 (C.d k (C.d (k+1) x)) = 0
    rw [C.dd,map_zero])

/-- A cochain on `C / Q`. -/
def mk {Q : Sub C} {k : ℕ} (f : C.M k →ₗ[R] R) (h : ∀ x ∈ Q.S k, f x = 0) : (Ch C Q).M k :=
  ⟨f,(Submodule.mem_dualAnnihilator _).mpr h⟩
/-- The linear map of a cochain. -/
def fn {Q : Sub C} {k : ℕ} (f : (Ch C Q).M k) : C.M k →ₗ[R] R := f.1
@[simp] lemma fn_mk {Q : Sub C} {k : ℕ} (f : C.M k →ₗ[R] R) (h : ∀ x ∈ Q.S k, f x = 0) :
    fn (mk (Q := Q) f h) = f := rfl
lemma fn_add {Q : Sub C} {k : ℕ} (f g : (Ch C Q).M k) : fn (f + g) = fn f + fn g := rfl
lemma fn_smul {Q : Sub C} {k : ℕ} (r : R) (f : (Ch C Q).M k) : fn (r • f) = r • fn f := rfl
lemma fn_zero {Q : Sub C} {k : ℕ} : fn (0 : (Ch C Q).M k) = 0 := rfl
lemma van {Q : Sub C} {k : ℕ} (f : (Ch C Q).M k) {x} (h : x ∈ Q.S k) : fn f x = 0 :=
  (Submodule.mem_dualAnnihilator _).mp f.2 x h
lemma δ_apply {Q : Sub C} {k : ℕ} (f : (Ch C Q).M k) (x) :
    fn ((Ch C Q).δ k f) x = fn f (C.d k x) := rfl
lemma ch_ext {Q : Sub C} {k : ℕ} {f g : (Ch C Q).M k} (h : ∀ x, fn f x = fn g x) : f = g :=
  Subtype.ext (LinearMap.ext h)

/-- The map `φ^*` of a map of pairs. -/
def chmap (φ : Hom C D) {Q : Sub C} {Q' : Sub D} (h : Into φ Q Q') : CoHom (Ch D Q') (Ch C Q) where
  f k := ((φ.f k).lcomp R R ∘ₗ (Q'.S k).dualAnnihilator.subtype).codRestrict
    (Q.S k).dualAnnihilator fun f => (Submodule.mem_dualAnnihilator _).mpr fun x hx => van f (h k x hx)
  comm k f := ch_ext fun x => congrArg (fn f) (φ.comm k x).symm

@[simp] lemma chmap_apply (φ : Hom C D) {Q : Sub C} {Q' : Sub D} (h : Into φ Q Q') {k}
    (f : (Ch D Q').M k) (x) : fn ((chmap φ h).f k f) x = fn f (φ.f k x) := rfl

/-- `ψ^* f - φ^* f = δ(f ∘ P) + (δ f) ∘ P`. -/
theorem ch_homotopic (f g : Hom C D) {Q : Sub C} {Q' : Sub D} (hf : Into f Q Q') (hg : Into g Q Q')
    (h : ∀ k, C.M k →ₗ[R] D.M (k+1)) (h₀ : ∀ x, D.d 0 (h 0 x) = g.f 0 x - f.f 0 x)
    (h₁ : ∀ k x, D.d (k+1) (h (k+1) x) + h k (C.d k x) = g.f (k+1) x - f.f (k+1) x)
    (q : ∀ k, ∀ x ∈ Q.S k, h k x ∈ Q'.S (k+1)) (k : ℕ) :
    hm (chmap f hf) k = hm (chmap g hg) k := by
  let H (k) : (Ch D Q').M (k+1) →ₗ[R] (Ch C Q).M k :=
    ((h k).lcomp R R ∘ₗ (Q'.S (k+1)).dualAnnihilator.subtype).codRestrict
      (Q.S k).dualAnnihilator fun f => (Submodule.mem_dualAnnihilator _).mpr fun x hx =>
        van f (q k x hx)
  refine hm_homotopic _ _ H (fun a => ch_ext fun x => ?_) (fun k a => ch_ext fun x => ?_) k
  · change fn a (g.f 0 x) - fn a (f.f 0 x) = fn a (D.d 0 (h 0 x))
    rw [h₀,map_sub]
  · change fn a (g.f (k+1) x) - fn a (f.f (k+1) x) =
      fn a (h k (C.d k x)) + fn a (D.d (k+1) (h (k+1) x))
    rw [← map_add,add_comm (h k _),h₁,map_sub]

/-- The quotient complex `C / Q`. -/
def quot (C : Cx.{u} R) (Q : Sub C) : Cx.{u} R where
  M k := C.M k ⧸ Q.S k
  d k := Submodule.mapQ _ _ (C.d k) (Q.cl k)
  dd k x := by
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      change Submodule.Quotient.mk (C.d k (C.d (k+1) x)) = 0
      rw [C.dd]; rfl

/-- Step 1. If `C / Q` is a complex of projective modules without homology, then the cochains
that vanish on `Q` have no cohomology. -/
theorem acyclic (Q : Sub C) (P : ∀ k, Module.Projective R (C.M k ⧸ Q.S k))
    (h : ∀ k, ∀ z ∈ Z (all C) Q k, z ∈ Pairs.B (all C) Q k) (k : ℕ) (x : HH (Ch C Q) k) : x = 0 := by
  have : ∀ k, Module.Projective R ((quot C Q).M k) := P
  have fill (k) (z : C.M k) (hz : z ∈ Z (all C) Q k) :
      ∃ y, (quot C Q).d k y = Submodule.Quotient.mk z := by
    obtain ⟨y,_,q,hq,e⟩ := mem_B.mp (h k z hz)
    refine ⟨Submodule.Quotient.mk y,(Submodule.Quotient.eq _).mpr ?_⟩
    rw [← e]
    convert Submodule.neg_mem _ hq using 1
    abel
  obtain ⟨d₀,d₁⟩ := dual_exact (E := quot C Q) (fun x => by
      induction x using Submodule.Quotient.induction_on with
      | _ x => exact fill 0 x trivial) (fun k x hx => by
      induction x using Submodule.Quotient.induction_on with
      | _ x => exact fill (k+1) x ⟨trivial,(Submodule.Quotient.mk_eq_zero (Q.S k)).mp hx⟩)
  obtain ⟨f,hf,rfl⟩ := Cochains.rep x
  let F : (quot C Q).M k →ₗ[R] R := (Q.S k).liftQ (fn f) fun x hx => van f hx
  have hF : F ∘ₗ (quot C Q).d k = 0 := LinearMap.ext fun x => by
    induction x using Submodule.Quotient.induction_on with
    | _ x => exact LinearMap.congr_fun (congrArg Subtype.val hf) x
  refine (cl_zero _).mpr ?_
  cases k with
  | zero =>
    refine (Submodule.mem_bot R).mpr (ch_ext fun x => ?_)
    exact LinearMap.congr_fun (d₀ F hF) (Submodule.Quotient.mk x)
  | succ k =>
    obtain ⟨g,hg⟩ := d₁ k F hF
    refine ⟨mk (g ∘ₗ (Q.S k).mkQ) fun x hx => ?_,ch_ext fun x => ?_⟩
    · exact (congrArg g ((Submodule.Quotient.mk_eq_zero (Q.S k)).mpr hx)).trans (map_zero g)
    · exact LinearMap.congr_fun hg (Submodule.Quotient.mk x)

/-- If the homology of `P / Q₀` is that of `C / Q₀`, then `C / P` has no homology. -/
lemma no_homology {P Q₀ : Sub C} (l : Q₀ ≤ P)
    (h : ∀ k, Bijective (inc (le_all P) (le_refl Q₀) k)) :
    ∀ k, ∀ z ∈ Z (all C) P k, z ∈ Pairs.B (all C) P k := by
  intro k z hz
  apply (cls_zero hz).mp
  have red (y : H (all C) Q₀ k) : inc (le_refl (all C)) l k y = 0 := by
    obtain ⟨x,rfl⟩ := (h k).2 y
    exact (exact_mid (le_all P) l k _).mpr ⟨x,rfl⟩
  cases k with
  | zero => obtain ⟨y,hy⟩ := end_surj l (cls hz); rw [← hy]; exact red y
  | succ k =>
    have : con (le_all P) l k (cls hz) = 0 := (h k).1 (by
      rw [map_zero]; exact (exact_left (le_all P) l k _).mpr ⟨_,rfl⟩)
    obtain ⟨y,hy⟩ := (exact_right (le_all P) l k _).mp this
    rw [← hy]; exact red y

/-- Step 5. Suppose that `[z]` generates the homology of `C / Q` freely, and that it lies in degree
`m`. Then the evaluation at `z` is an isomorphism of the cohomology in degree `m` with `R`, and
there is no other cohomology. -/
theorem one_rel (Q : Sub C) (P : ∀ k, Module.Projective R (C.M k ⧸ Q.S k)) (m : ℕ) {z : C.M m}
    (hz : z ∈ Z (all C) Q m) (gen : ∀ x : H (all C) Q m, ∃ r : R, x = r • cls hz)
    (free : ∀ r : R, r • cls hz = 0 → r = 0) (o : ∀ k, k ≠ m → Subsingleton (H (all C) Q k)) :
    (∃ E : HH (Ch C Q) m ≃ₗ[R] R, ∀ (f : (Ch C Q).M m) (hf : (Ch C Q).δ m f = 0),
      E (cl hf) = fn f z) ∧ ∀ k, k ≠ m → ∀ x : HH (Ch C Q) k, x = 0 := by
  have : ∀ k, Module.Projective R ((quot C Q).M k) := P
  let q (k) (x : C.M k) : (quot C Q).M k := Submodule.Quotient.mk x
  have qs (k) (x : (quot C Q).M k) : ∃ y, q k y = x := Submodule.Quotient.mk_surjective _ x
  have toZ {k} {x : C.M k} (h : q k x ∈ Z (all (quot C Q)) (none _) k) : x ∈ Z (all C) Q k := by
    cases k with
    | zero => trivial
    | succ k => exact ⟨trivial,(Submodule.Quotient.mk_eq_zero (Q.S k)).mp ((Submodule.mem_bot R).mp h.2)⟩
  have ofZ {k} {x : C.M k} (h : x ∈ Z (all C) Q k) : q k x ∈ Z (all (quot C Q)) (none _) k := by
    cases k with
    | zero => trivial
    | succ k => exact ⟨trivial,(Submodule.mem_bot R).mpr ((Submodule.Quotient.mk_eq_zero (Q.S k)).mpr h.2)⟩
  have ofB {k} {x : C.M k} (h : x ∈ Pairs.B (all C) Q k) :
      q k x ∈ Pairs.B (all (quot C Q)) (none _) k := by
    obtain ⟨y,_,a,ha,e⟩ := mem_B.mp h
    refine mem_B.mpr ⟨q _ y,trivial,0,Submodule.zero_mem _,?_⟩
    rw [add_zero]
    refine (Submodule.Quotient.eq (Q.S k)).mpr ?_
    rw [← e,sub_add_cancel_left]
    exact Submodule.neg_mem _ ha
  have toB {k} {x : C.M k} (h : q k x ∈ Pairs.B (all (quot C Q)) (none _) k) :
      x ∈ Pairs.B (all C) Q k := by
    obtain ⟨y,_,a,ha,e⟩ := mem_B.mp h
    obtain ⟨y,rfl⟩ := qs _ y
    rw [(Submodule.mem_bot R).mp ha,add_zero] at e
    have e := (Submodule.Quotient.eq (Q.S k)).mp e
    exact mem_B.mpr ⟨y,trivial,x - C.d k y,by rw [← neg_sub]; exact Submodule.neg_mem _ e,by abel⟩
  obtain ⟨d₀,d₁,f₁,hf₁,e₁⟩ := one_homology (E := quot C Q) m (q m z) (ofZ hz)
    (fun x hx => by
      obtain ⟨x,rfl⟩ := qs _ x
      obtain ⟨r,hr⟩ := gen (cls (toZ hx))
      exact ⟨r,ofB (x := x - r • z) ((cls_eq (toZ hx) (Submodule.smul_mem _ r hz)).mp hr)⟩)
    (fun r hr => free r ((cls_zero (Submodule.smul_mem _ r hz)).mpr (toB (x := r • z) hr)))
    (fun k hk x hx => by
      obtain ⟨x,rfl⟩ := qs _ x
      have := o k hk
      exact ofB ((cls_zero (toZ hx)).mp (Subsingleton.elim _ _)))
  -- a cocycle with the value `0` at `z` is a coboundary
  have zero (k) (f : (Ch C Q).M k) (hf : (Ch C Q).δ k f = 0)
      (h : ∀ F : (quot C Q).M k →ₗ[R] R, (∀ x, F (q k x) = fn f x) → F (zz m (q m z) k) = 0) :
      cl hf = 0 := by
    let F : (quot C Q).M k →ₗ[R] R := (Q.S k).liftQ (fn f) fun x hx => van f hx
    have hF : F ∘ₗ (quot C Q).d k = 0 := LinearMap.ext fun x => by
      obtain ⟨x,rfl⟩ := qs _ x
      exact LinearMap.congr_fun (congrArg fn hf) x
    have h := h F fun _ => rfl
    refine (cl_zero _).mpr ?_
    cases k with
    | zero =>
      refine (Submodule.mem_bot R).mpr (ch_ext fun x => ?_)
      exact LinearMap.congr_fun (d₀ F hF h) (Submodule.Quotient.mk x)
    | succ k =>
      obtain ⟨g,hg⟩ := d₁ k F hF h
      refine ⟨mk (g ∘ₗ (Q.S k).mkQ) fun x hx => ?_,ch_ext fun x => ?_⟩
      · exact (congrArg g ((Submodule.Quotient.mk_eq_zero (Q.S k)).mpr hx)).trans (map_zero g)
      · exact LinearMap.congr_fun hg (Submodule.Quotient.mk x)
  constructor
  · -- the evaluation at `z`
    let E₀ : LinearMap.ker ((Ch C Q).δ m) →ₗ[R] R :=
      { toFun := fun f => fn f.1 z, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let E : HH (Ch C Q) m →ₗ[R] R := Submodule.liftQ _ E₀ fun f hf => by
      have hf : f.1 ∈ Bd (Ch C Q) m := hf
      change fn f.1 z = 0
      cases m with
      | zero => rw [(Submodule.mem_bot R).mp hf]; rfl
      | succ m => obtain ⟨g,hg⟩ := hf; rw [← hg]; exact van g hz.2
    refine ⟨LinearEquiv.ofBijective E ⟨?_,fun r => ?_⟩,fun _ _ => rfl⟩
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨f,hf,rfl⟩ := Cochains.rep x
      exact zero m f hf fun F hF => by rw [zz_self,hF]; exact hx
    · let f : (Ch C Q).M m := mk (r • (f₁ ∘ₗ (Q.S m).mkQ)) fun x hx => by
        change r • f₁ (Submodule.Quotient.mk x) = 0
        rw [(Submodule.Quotient.mk_eq_zero (Q.S m)).mpr hx]
        exact (congrArg _ (map_zero f₁)).trans (smul_zero r)
      have hf : (Ch C Q).δ m f = 0 := ch_ext fun x => by
        change r • f₁ ((quot C Q).d m (q _ x)) = 0
        rw [show f₁ ((quot C Q).d m (q _ x)) = 0 from LinearMap.congr_fun hf₁ _,smul_zero]
      refine ⟨cl hf,?_⟩
      change r • f₁ (q m z) = r
      rw [e₁,smul_eq_mul,mul_one]
  · intro k hk x
    obtain ⟨f,hf,rfl⟩ := Cochains.rep x
    exact zero k f hf fun F _ => by rw [zz_ne _ _ (Ne.symm hk),map_zero]
end algebra

/-! ### Cochains on simplices -/
section spaces
variable {X : Type u} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]

/-- The value of a cochain on a simplex. -/
def ev {Q : Sub (Sing R X)} {k : ℕ} (f : (Ch (Sing R X) Q).M k) (σ : C(Δ k,X)) : R :=
  fn f (Finsupp.single σ (1:R) : C(Δ k,X) →₀ R)

section ev
variable {Q : Sub (Sing R X)} {k : ℕ}
@[simp] lemma ev_add (f g : (Ch (Sing R X) Q).M k) (σ) : ev (f + g) σ = ev f σ + ev g σ := rfl
@[simp] lemma ev_smul (r : R) (f : (Ch (Sing R X) Q).M k) (σ) : ev (r • f) σ = r * ev f σ := rfl
@[simp] lemma ev_zero (σ) : ev (0 : (Ch (Sing R X) Q).M k) σ = 0 := rfl

/-- Two cochains with the same values on simplices agree. -/
lemma cc_ext {f g : (Ch (Sing R X) Q).M k} (h : ∀ σ : C(Δ k,X), ev f σ = ev g σ) : f = g :=
  ch_ext (hom_ext (f := fn f) (g := fn g) h)

/-- `δ f = f ∘ ∂` on a simplex. -/
lemma ev_δ (f : (Ch (Sing R X) Q).M k) (σ : C(Δ (k+1),X)) :
    ev ((Ch (Sing R X) Q).δ k f) σ = ∑ i : Fin (k+1), (-1 : R)^(i:ℕ) * ev f (σ.comp (face i)) := by
  refine (congrArg (fn f) (bd_single (R := R) σ)).trans ((map_sum (fn f) _ _).trans ?_)
  exact Finset.sum_congr rfl fun i _ => map_smul (fn f) _ _

lemma ev_push (φ : C(X,Y)) {Q' : Sub (Sing R Y)} (h : Into (push R φ) Q Q')
    (f : (Ch (Sing R Y) Q').M k) (σ : C(Δ k,X)) :
    ev ((chmap (push R φ) h).f k f) σ = ev f (φ.comp σ) := congrArg (fn f) (psh_single φ σ)
@[simp] lemma ev_id {Q' : Sub (Sing R X)} (h : Into (Hom.id _) Q Q')
    (f : (Ch (Sing R X) Q').M k) (σ : C(Δ k,X)) : ev ((chmap (Hom.id _) h).f k f) σ = ev f σ := rfl

variable {T : ∀ k, Set C(Δ k,X)} {h : ∀ k, ∀ σ ∈ T (k+1), ∀ i, σ.comp (face i) ∈ T k}
lemma fam_van {f : (C(Δ k,X) →₀ R) →ₗ[R] R}
    (hf : ∀ σ ∈ T k, f (Finsupp.single σ 1) = 0) : ∀ x ∈ (fam R T h).S k, f x = 0 := fun x hx =>
  (Submodule.mem_bot R).mp (supported_into (f := f) (S := ⊥)
    (fun σ hσ => (Submodule.mem_bot R).mpr (hf σ hσ)) x hx)
lemma ev_van (f : (Ch (Sing R X) (fam R T h)).M k) {σ : C(Δ k,X)} (hσ : σ ∈ T k) : ev f σ = 0 :=
  van f (Finsupp.single_mem_supported R _ hσ)

variable (T h) in
/-- A function on the simplices that is `0` on `T`, as a cochain. -/
def fun' (φ : C(Δ k,X) → R) (hφ : ∀ σ ∈ T k, φ σ = 0) : (Ch (Sing R X) (fam R T h)).M k :=
  mk (Finsupp.linearCombination R φ) (fam_van fun σ hσ => by simp [hφ σ hσ])
@[simp] lemma ev_fun' (φ : C(Δ k,X) → R) (hφ : ∀ σ ∈ T k, φ σ = 0) (σ) :
    ev (fun' T h φ hφ) σ = φ σ := by
  refine (Finsupp.linearCombination_single R (1:R) σ (v := φ)).trans (one_smul _ _)

/-- The chains modulo those on a family of simplices are free on the other simplices. -/
lemma fam_projective (T : ∀ k, Set C(Δ k,X)) (h) (k : ℕ) :
    Module.Projective R ((Sing R X).M k ⧸ (fam R T h).S k) := by
  classical
  let r : (C(Δ k,X) →₀ R) →ₗ[R] (C(Δ k,X) →₀ R) :=
    Finsupp.linearCombination R fun σ => if σ ∈ T k then 0 else Finsupp.single σ 1
  have key : Finsupp.supported R R (T k) ≤ LinearMap.ker r := fun x hx =>
    (Submodule.mem_bot R).mp (supported_into (T := T k) (f := r) (S := ⊥)
      (fun σ hσ => (Submodule.mem_bot R).mpr (by simp [r,hσ])) x hx)
  change Module.Projective R ((C(Δ k,X) →₀ R) ⧸ Finsupp.supported R R (T k))
  refine Module.Projective.of_split (M := C(Δ k,X) →₀ R) ((Finsupp.supported R R (T k)).liftQ r key)
    (Finsupp.supported R R (T k)).mkQ ?_
  apply Submodule.linearMap_qext
  refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
  change (Submodule.Quotient.mk (r (Finsupp.single σ 1)) : (C(Δ k,X) →₀ R) ⧸
    Finsupp.supported R R (T k)) = Submodule.Quotient.mk (Finsupp.single σ 1)
  by_cases hσ : σ ∈ T k
  · have e : r (Finsupp.single σ 1) = 0 := by simp [r,hσ]
    rw [e]
    exact ((Submodule.Quotient.mk_eq_zero _).mpr (Finsupp.single_mem_supported R _ hσ)).symm
  · have e : r (Finsupp.single σ 1) = Finsupp.single σ 1 := by simp [r,hσ]
    rw [e]
end ev

/-- `Hom(C(X)/C^𝒰(X), R)` has no cohomology. -/
theorem small_acyclic {𝒰 : Set (Set X)} (h : ∀ x, ∃ U ∈ 𝒰, x ∈ interior U) (k : ℕ)
    (x : HH (Ch (Sing R X) (Small.small R 𝒰)) k) : x = 0 :=
  acyclic _ (fun k => fam_projective _ _ k)
    (no_homology (none_le _) (Small.partB h true)) k x

variable (R X) in
/-- `C^n(X,A)`, with the index `n+1`. -/
abbrev CC (A : Set X) : Co.{max u v} R := Ch (Sing R X) (within R A)

variable (R X) in
/-- The cohomology `H^n(X,A)`. -/
abbrev HC (A : Set X) (n : ℕ) := HH (CC R X A) (n+1)

lemma ev_in {A : Set X} {k} (f : (CC R X A).M k) {σ : C(Δ k,X)} (h : ∀ t, σ t ∈ A) : ev f σ = 0 :=
  ev_van (T := fun _ => {σ | ∀ t, σ t ∈ A}) f h
/-- A function on the simplices that is `0` on those in `A`, as a cochain. -/
def coc (A : Set X) {k : ℕ} (φ : C(Δ k,X) → R) (hφ : ∀ σ, (∀ t, σ t ∈ A) → φ σ = 0) :
    (CC R X A).M k := fun' (fun _ => {σ | ∀ t, σ t ∈ A}) _ φ hφ
@[simp] lemma ev_coc {A : Set X} {k : ℕ} (φ : C(Δ k,X) → R) (hφ) (σ) :
    ev (coc A φ hφ) σ = φ σ := ev_fun' φ hφ σ

variable (R) in
/-- `φ^*` for a map of pairs. -/
abbrev pull (φ : C(X,Y)) {A : Set X} {B : Set Y} (h : Set.MapsTo φ A B) (n : ℕ) :
    HC R Y B n →ₗ[R] HC R X A n := hm (chmap (push R φ) (push_into φ h)) (n+1)

/-- In the lowest index a cochain of a pair is `0`. -/
lemma low_zero {A : Set X} (f : (CC R X A).M 0) : f = 0 :=
  cc_ext fun _ => ev_in f fun t => isEmptyElim t

/-- Homotopic maps of pairs. -/
theorem homotopic {f g : C(X,Y)} {A : Set X} {B : Set Y} (F : f.Homotopy g)
    (hF : ∀ t, ∀ a ∈ A, F (t,a) ∈ B) (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B) (n : ℕ) :
    pull R f hf n = pull R g hg n :=
  ch_homotopic _ _ _ _ (Homotopy.P R F.toContinuousMap) (Homotopy.P_bd₀ F)
    (fun _ => Homotopy.P_bd F) (Homotopy.P_into _ hF) _

/-! ### Extension by zero -/
open Classical in
/-- A function on the simplices of `A`, extended by `0`. -/
def ext {A : Set X} {k : ℕ} (φ : C(Δ k,A) → R) (σ : C(Δ k,X)) : R :=
  if h : ∀ t, σ t ∈ A then φ ⟨fun t => ⟨σ t,h t⟩,by fun_prop⟩ else 0
lemma ext_in {A : Set X} {k : ℕ} (φ : C(Δ k,A) → R) (σ : C(Δ k,A)) :
    ext φ ((val A).comp σ) = φ σ := dite_eq_left fun t => (σ t).2
lemma ext_out {A : Set X} {k : ℕ} (φ : C(Δ k,A) → R) {σ : C(Δ k,X)}
    (h : ¬ ∀ t, σ t ∈ A) : ext φ σ = 0 := dite_eq_right h
/-- A simplex in `A`, as a simplex of the space `A`. -/
lemma lift {A : Set X} {k : ℕ} {σ : C(Δ k,X)} (h : ∀ t, σ t ∈ A) :
    ∃ τ : C(Δ k,A), (val A).comp τ = σ := ⟨⟨fun t => ⟨σ t,h t⟩,by fun_prop⟩,rfl⟩

/-- The short exact sequence of a restriction to a subset `S`: the cochains that vanish on `P`,
on `Q`, and those of the space `S`, if `P` consists of `Q` and of the simplices in `S`. -/
theorem short_restrict {S : Set X} {P Q : ∀ k, Set C(Δ k,X)} {T : ∀ k, Set C(Δ k,S)} {hP hQ hT}
    (l : ∀ k σ, σ ∈ P k ↔ σ ∈ Q k ∨ ∀ t, σ t ∈ S)
    (e : ∀ k (τ : C(Δ k,S)), τ ∈ T k ↔ (val S).comp τ ∈ Q k)
    (i₁ : Into (Hom.id (Sing R X)) (fam R Q hQ) (fam R P hP))
    (i₂ : Into (push R (val S)) (fam R T hT) (fam R Q hQ)) :
    Short (chmap (Hom.id _) i₁) (chmap (push R (val S)) i₂) where
  inj k f g h := cc_ext fun σ => by
    simpa only [ev_id] using congrArg (fun f => ev f σ) h
  ex k f := by
    constructor
    · intro h
      refine ⟨fun' P hP (ev f) fun σ hσ => ?_,cc_ext fun σ => (ev_id _ _ _).trans (ev_fun' _ _ σ)⟩
      rcases (l k σ).mp hσ with hσ|hσ
      · exact ev_van f hσ
      · obtain ⟨τ,rfl⟩ := lift hσ
        rw [← ev_push _ i₂,h,ev_zero]
    · rintro ⟨g,rfl⟩
      refine cc_ext fun τ => ?_
      rw [ev_push,ev_id,ev_zero]
      exact ev_van g ((l k _).mpr (.inr fun t => (τ t).2))
  surj k g := by
    refine ⟨fun' Q hQ (ext (ev g)) fun σ hσ => ?_,cc_ext fun τ => ?_⟩
    · by_cases h : ∀ t, σ t ∈ S
      · obtain ⟨τ,rfl⟩ := lift h
        rw [ext_in]
        exact ev_van g ((e k τ).mpr hσ)
      · exact ext_out _ h
    · rw [ev_push,ev_fun',ext_in]

/-- The restriction `C(X,A) → C(X,B)` for `B ⊆ A`. -/
abbrev wider {A B : Set X} (h : B ⊆ A) : CoHom (CC R X A) (CC R X B) :=
  chmap (Hom.id _) (fun k => within_mono h k)

/-- `0 → C(X,A) → C(X,B) → C(A,B) → 0`. -/
theorem short_triple {A B : Set X} (h : B ⊆ A) : Short (wider (R := R) h)
    (chmap (push R (val A)) (push_into (A := val A ⁻¹' B) (B := B) (val A) fun _ h => h)) :=
  short_restrict (S := A) (P := fun _ => {σ | ∀ t, σ t ∈ A}) (Q := fun _ => {σ | ∀ t, σ t ∈ B})
    (T := fun _ => {σ | ∀ t, σ t ∈ val A ⁻¹' B})
    (fun _ _ => ⟨.inr,fun g => g.elim (fun g t => h (g t)) id⟩) (fun _ _ => Iff.rfl) _ _

lemma small_mem {A B : Set X} {k} (σ : C(Δ k,X)) :
    (k = 0 ∨ ∃ U ∈ ({A,B} : Set (Set X)), ∀ t, σ t ∈ U) ↔ (∀ t, σ t ∈ A) ∨ ∀ t, σ t ∈ B := by
  constructor
  · rintro (rfl|⟨U,rfl|rfl,h⟩)
    · exact .inl fun t => isEmptyElim t
    · exact .inl h
    · exact .inr h
  · rintro (h|h)
    · exact .inr ⟨A,Or.inl rfl,h⟩
    · exact .inr ⟨B,Or.inr rfl,h⟩

/-- Excision. -/
theorem excision {Z A : Set X} (hZ : closure Z ⊆ interior A) (n : ℕ) :
    Bijective (pull R (val Zᶜ) (A := val Zᶜ ⁻¹' A) (B := A) (fun _ h => h) n) := by
  have cover : ∀ x, ∃ U ∈ ({A,Zᶜ} : Set (Set X)), x ∈ interior U := by
    intro x
    by_cases h : x ∈ closure Z
    · exact ⟨A,Or.inl rfl,hZ h⟩
    · exact ⟨Zᶜ,Or.inr rfl,by rwa [interior_compl]⟩
  have s := short_restrict (R := R) (S := Zᶜ)
    (P := fun k => {σ | k = 0 ∨ ∃ U ∈ ({A,Zᶜ} : Set (Set X)), ∀ t, σ t ∈ U})
    (Q := fun _ => {σ | ∀ t, σ t ∈ A}) (T := fun _ => {σ | ∀ t, σ t ∈ val Zᶜ ⁻¹' A})
    (hP := fun k σ h i => (small_mem _).mpr (((small_mem _).mp h).imp
      (fun h t => h (face i t)) fun h t => h (face i t)))
    (hQ := (fun _ _ h i t => h (face i t))) (hT := (fun _ _ h i t => h (face i t)))
    (fun k σ => small_mem σ) (fun _ _ => Iff.rfl)
    (fun k => within_small (U := A) (𝒰 := {A,Zᶜ}) (Or.inl rfl) k) (push_into (val Zᶜ) fun _ h => h)
  exact s.bij_right (small_acyclic cover) (n+1)

/-! ### Mayer and Vietoris -/
section mv
variable (U V : Set X)

variable (R) in
/-- The restriction to a subset `S`, without a condition. -/
abbrev res (S : Set X) : CoHom (CC R X ∅) (CC R S ∅) :=
  chmap (push R (val S)) (push_into _ (Set.mapsTo_empty _ _))
variable (R) in
/-- The restriction from `S` to a smaller set `S'`. -/
abbrev res' {S S' : Set X} (h : S' ⊆ S) : CoHom (CC R S ∅) (CC R S' ∅) :=
  chmap (push R (incl h)) (push_into _ (Set.mapsTo_empty _ _))

variable (R) in
/-- `C(U) ⊕ C(V)`. -/
def Two : Co.{max u v} R where
  M k := (CC R U ∅).M k × (CC R V ∅).M k
  δ k := ((CC R U ∅).δ k).prodMap ((CC R V ∅).δ k)
  δδ k x := Prod.ext ((CC R U ∅).δδ k x.1) ((CC R V ∅).δδ k x.2)

variable (R) in
/-- `(f,g) ↦ f - g` on `U ∩ V`. -/
def differ : CoHom (Two R U V) (CC R ↥(U ∩ V) ∅) where
  f k := ((res' R Set.inter_subset_left).f k).coprod (-(res' R Set.inter_subset_right).f k)
  comm k x := by
    change (CC R ↥(U ∩ V) ∅).δ k ((res' R Set.inter_subset_left).f k x.1 + -(res' R _).f k x.2) =
      (res' R _).f (k+1) ((CC R U ∅).δ k x.1) + -(res' R _).f (k+1) ((CC R V ∅).δ k x.2)
    rw [map_add,map_neg,CoHom.comm,CoHom.comm]

variable (R) in
/-- `Hom(C^𝒰(X), R)` for `𝒰 = {U,V}`: pairs of cochains that agree on `U ∩ V`. -/
def Glue : Co.{max u v} R where
  M k := LinearMap.ker ((differ R U V).f k)
  δ k := ((Two R U V).δ k).restrict fun x h => by
    change (differ R U V).f (k+1) _ = 0
    rw [← (differ R U V).comm,show (differ R U V).f k x = 0 from h,map_zero]
  δδ k x := Subtype.ext ((Two R U V).δδ k x.1)

def glueIn : CoHom (Glue R U V) (Two R U V) := ⟨fun _ => Submodule.subtype _,fun _ _ => rfl⟩

/-- The restrictions of a cochain to `U` and to `V`. -/
def both : CoHom (CC R X ∅) (Glue R U V) where
  f k := (((res R U).f k).prod ((res R V).f k)).codRestrict _ fun f => by
    change (res' R _).f k ((res R U).f k f) + -(res' R _).f k ((res R V).f k f) = 0
    rw [add_neg_eq_zero]
    exact cc_ext fun σ => by rw [ev_push,ev_push,ev_push,ev_push]; rfl
  comm k f := Subtype.ext (Prod.ext ((res R U).comm k f) ((res R V).comm k f))

variable {U V}
/-- `0 → Hom(C(X)/C^𝒰(X)) → Hom(C(X)) → Hom(C^𝒰(X)) → 0` is exact. -/
theorem short_glue : Short (chmap (Hom.id _) (Q := within R ∅) (Q' := Small.small R {U,V})
    fun k => (within_mono (Set.empty_subset U) k).trans
      (within_small (U := U) (𝒰 := {U,V}) (Or.inl rfl) k)) (both (R := R) U V) where
  inj k f g h := cc_ext fun σ => (ev_id _ f σ).symm.trans
    ((congrArg (fun f => ev f σ) h).trans (ev_id _ g σ))
  ex k f := by
    constructor
    · intro h
      refine ⟨fun' _ _ (ev f) fun σ hσ => ?_,cc_ext fun σ => (ev_id _ _ _).trans (ev_fun' _ _ σ)⟩
      have h₁ : (res R U).f k f = 0 := congrArg (fun p => p.1.1) h
      have h₂ : (res R V).f k f = 0 := congrArg (fun p => p.1.2) h
      rcases (small_mem σ).mp hσ with hσ|hσ
      · obtain ⟨τ,rfl⟩ := lift hσ
        rw [← ev_push _ (push_into (val U) (Set.mapsTo_empty _ _)),h₁,ev_zero]
      · obtain ⟨τ,rfl⟩ := lift hσ
        rw [← ev_push _ (push_into (val V) (Set.mapsTo_empty _ _)),h₂,ev_zero]
    · rintro ⟨g,rfl⟩
      refine Subtype.ext (Prod.ext (cc_ext fun τ => ?_) (cc_ext fun τ => ?_))
      · exact (ev_push _ _ _ τ).trans (ev_van g ((small_mem _).mpr (.inl fun t => (τ t).2)))
      · exact (ev_push _ _ _ τ).trans (ev_van g ((small_mem _).mpr (.inr fun t => (τ t).2)))
  surj k g := by
    classical
    obtain ⟨⟨a,b⟩,hg⟩ := g
    have hg : (res' R Set.inter_subset_left).f k a = (res' R Set.inter_subset_right).f k b :=
      add_neg_eq_zero.mp hg
    let f : C(Δ k,X) → R := fun σ => if ∀ t, σ t ∈ U then ext (ev a) σ else ext (ev b) σ
    have f₁ (τ : C(Δ k,U)) : f ((val U).comp τ) = ev a τ :=
      (ite_eq_left (fun t => (τ t).2)).trans (ext_in _ _)
    have f₂ (τ : C(Δ k,V)) : f ((val V).comp τ) = ev b τ := by
      by_cases h : ∀ t, ((val V).comp τ) t ∈ U
      · let ν : C(Δ k,↥(U ∩ V)) := ⟨fun t => ⟨(τ t).1,h t,(τ t).2⟩,by fun_prop⟩
        have := congrArg (fun f => ev f ν) hg
        simp only [ev_push] at this
        exact (f₁ ((incl Set.inter_subset_left).comp ν)).trans this
      · exact (ite_eq_right h).trans (ext_in _ _)
    refine ⟨coc ∅ f fun σ hσ => ?_,Subtype.ext (Prod.ext (cc_ext fun τ => ?_) (cc_ext fun τ => ?_))⟩
    · obtain ⟨τ,rfl⟩ := lift (A := U) (σ := σ) fun t => (hσ t).elim
      rw [f₁]
      exact ev_in a fun t => hσ t
    · exact (ev_push _ _ _ τ).trans ((ev_coc _ _ _).trans (f₁ τ))
    · exact (ev_push _ _ _ τ).trans ((ev_coc _ _ _).trans (f₂ τ))

/-- `0 → Hom(C^𝒰(X)) → C(U) ⊕ C(V) → C(U ∩ V) → 0` is exact. -/
theorem short_mv : Short (glueIn (R := R) U V) (differ R U V) where
  inj k := Subtype.val_injective
  ex k x := ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.2⟩
  surj k g := by
    let S : Set U := val U ⁻¹' V
    let e : C(S,↥(U ∩ V)) := ⟨fun x => ⟨x.1.1,x.1.2,x.2⟩,by fun_prop⟩
    let f : (CC R U ∅).M k := coc ∅ (ext (A := S) fun σ => ev g (e.comp σ)) fun σ hσ => by
      obtain ⟨τ,rfl⟩ := lift (A := S) (σ := σ) fun t => (hσ t).elim
      rw [ext_in]
      exact ev_in g fun t => hσ t
    refine ⟨(f,0),?_⟩
    change (res' R _).f k f + -(res' R _).f k 0 = g
    rw [map_zero,neg_zero,add_zero]
    refine cc_ext fun σ => ?_
    rw [ev_push,ev_coc]
    let τ : C(Δ k,S) := ⟨fun t => ⟨⟨(σ t).1,(σ t).2.1⟩,(σ t).2.2⟩,by fun_prop⟩
    exact ext_in (A := S) _ τ

/-- The restriction `x ↦ (x|_U, x|_V)`. -/
def toBoth (R : Type v) [CommRing R] (U V : Set X) (n : ℕ) :
    HC R X ∅ n →ₗ[R] HC R U ∅ n × HC R V ∅ n := (hm (res R U) (n+1)).prod (hm (res R V) (n+1))
/-- `(x,y) ↦ x|_{U ∩ V} - y|_{U ∩ V}`. -/
def minus (R : Type v) [CommRing R] (U V : Set X) (n : ℕ) :
    HC R U ∅ n × HC R V ∅ n →ₗ[R] HC R ↥(U ∩ V) ∅ n :=
  (hm (res' R Set.inter_subset_left) (n+1)).coprod (-hm (res' R Set.inter_subset_right) (n+1))

/-- `a`, `b` on `U`, `V` have the difference `c` on `U ∩ V`, and `w` on `X` restricts to `δa`, `δb`. -/
def Lifts {k : ℕ} (c : (CC R ↥(U ∩ V) ∅).M k) (a : (CC R U ∅).M k) (b : (CC R V ∅).M k)
    (w : (CC R X ∅).M (k+1)) : Prop :=
  (res' R Set.inter_subset_left).f k a - (res' R Set.inter_subset_right).f k b = c ∧
  (res R U).f (k+1) w = (CC R U ∅).δ k a ∧ (res R V).f (k+1) w = (CC R V ∅).δ k b

lemma cover_two (hU : IsOpen U) (hV : IsOpen V) (h : U ∪ V = Set.univ) (x : X) :
    ∃ W ∈ ({U,V} : Set (Set X)), x ∈ interior W := by
  rcases (h ▸ Set.mem_univ x : x ∈ U ∪ V) with h|h
  · exact ⟨U,Or.inl rfl,by rwa [hU.interior_eq]⟩
  · exact ⟨V,Or.inr rfl,by rwa [hV.interior_eq]⟩

variable (R U V) in
/-- The cohomology of the sum of two complexes. -/
def prodMap' (k) : HH (Two R U V) k →ₗ[R] HH (CC R U ∅) k × HH (CC R V ∅) k :=
  (hm (⟨fun _ => LinearMap.fst R _ _,fun _ _ => rfl⟩ : CoHom (Two R U V) (CC R U ∅)) k).prod
    (hm (⟨fun _ => LinearMap.snd R _ _,fun _ _ => rfl⟩ : CoHom (Two R U V) (CC R V ∅)) k)
variable (U V) in
lemma prodMap'_bij (k) : Bijective (prodMap' R U V k) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨⟨a,b⟩,hz,rfl⟩ := Cochains.rep x
    have h₁ : a ∈ Bd (CC R U ∅) k := (cl_zero (congrArg Prod.fst hz)).mp (congrArg Prod.fst hx)
    have h₂ : b ∈ Bd (CC R V ∅) k := (cl_zero (congrArg Prod.snd hz)).mp (congrArg Prod.snd hx)
    refine (cl_zero _).mpr ?_
    cases k with
    | zero =>
      have h₁ : a = 0 := (Submodule.mem_bot R).mp h₁
      have h₂ : b = 0 := (Submodule.mem_bot R).mp h₂
      subst h₁ h₂
      exact Submodule.zero_mem _
    | succ k =>
      obtain ⟨a',ha⟩ := h₁
      obtain ⟨b',hb⟩ := h₂
      exact ⟨(a',b'),Prod.ext ha hb⟩
  · rintro ⟨x,y⟩
    obtain ⟨a,ha,rfl⟩ := Cochains.rep x
    obtain ⟨b,hb,rfl⟩ := Cochains.rep y
    exact ⟨cl (A := Two R U V) (z := (a,b)) (Prod.ext ha hb),rfl⟩

/-- Every cocycle on `U ∩ V` can be lifted as in `Lifts`. -/
theorem exists_lifts (hU : IsOpen U) (hV : IsOpen V) (h : U ∪ V = Set.univ) (n)
    (c : (CC R ↥(U ∩ V) ∅).M (n+1)) (hc : (CC R ↥(U ∩ V) ∅).δ (n+1) c = 0) :
      ∃ a b w, (CC R X ∅).δ (n+2) w = 0 ∧ Lifts (U := U) (V := V) c a b w := by
  have g (k) : Bijective (hm (both (R := R) U V) k) :=
    short_glue.bij_right (small_acyclic (cover_two hU hV h)) k
  obtain ⟨⟨a,b⟩,y,hab,hy,hy'⟩ := (short_mv (R := R) (U := U) (V := V)).pull (n+1) c hc
  obtain ⟨x,hx⟩ := (g (n+2)).2 (cl hy')
  obtain ⟨w,hw,rfl⟩ := Cochains.rep x
  obtain ⟨⟨⟨a',b'⟩,ht⟩,hd⟩ := (cl_eq (hm_coc (both U V) hw) hy').mp hx
  have hd₁ : (CC R U ∅).δ (n+1) a' = (res R U).f (n+2) w - y.1.1 := congrArg (fun p => p.1.1) hd
  have hd₂ : (CC R V ∅).δ (n+1) b' = (res R V).f (n+2) w - y.1.2 := congrArg (fun p => p.1.2) hd
  have hy₁ : y.1.1 = (CC R U ∅).δ (n+1) a := congrArg Prod.fst hy
  have hy₂ : y.1.2 = (CC R V ∅).δ (n+1) b := congrArg Prod.snd hy
  have ht : (res' R Set.inter_subset_left).f _ a' + -(res' R Set.inter_subset_right).f _ b' = 0 := ht
  have hab : (res' R Set.inter_subset_left).f _ a + -(res' R Set.inter_subset_right).f _ b = c := hab
  refine ⟨a + a',b + b',w,hw,?_,?_,?_⟩
  · rw [map_add,map_add,← hab,add_sub_add_comm,sub_eq_add_neg _ ((res' R _).f _ b'),ht,add_zero,
      sub_eq_add_neg]
  · rw [map_add,hd₁,hy₁]; abel
  · rw [map_add,hd₂,hy₂]; abel

section transfer
variable {G₁ G₂ G₃ G₄ G₅ : Type*} [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup G₃]
  [AddCommGroup G₄] [AddCommGroup G₅] [Module R G₁] [Module R G₂] [Module R G₃] [Module R G₄]
  [Module R G₅]
lemma transfer₀ {α : G₁ →ₗ[R] G₂} (hα : Bijective α) (D : G₅ →ₗ[R] G₂) :
    ∃ D' : G₅ →ₗ[R] G₁, (∀ y x, D' y = x ↔ D y = α x) ∧ ∀ y, D' y = 0 ↔ D y = 0 :=
  ⟨(LinearEquiv.ofBijective α hα).symm.toLinearMap ∘ₗ D,
    fun _ _ => LinearEquiv.symm_apply_eq (LinearEquiv.ofBijective α hα),
    fun _ => LinearEquiv.map_eq_zero_iff (LinearEquiv.ofBijective α hα).symm⟩
lemma transfer₁ {α : G₁ →ₗ[R] G₂} (hα : Surjective α) {i : G₂ →ₗ[R] G₃} {d : G₃ →ₗ[R] G₅}
    {P : G₃ →ₗ[R] G₄} (hP : Bijective P) {a : G₁ →ₗ[R] G₄} {m : G₄ →ₗ[R] G₅}
    (ha : ∀ x, a x = P (i (α x))) (hm : ∀ t, m (P t) = d t) (ex : Exact i d) : Exact a m := by
  intro x
  obtain ⟨x,rfl⟩ := hP.2 x
  rw [hm,ex x]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨y,rfl⟩ := hα y
    exact ⟨y,ha y⟩
  · rintro ⟨y,hy⟩
    exact ⟨_,hP.1 ((ha y).symm.trans hy)⟩
lemma transfer₂ {d : G₃ →ₗ[R] G₅} {P : G₃ →ₗ[R] G₄} (hP : Surjective P) {m : G₄ →ₗ[R] G₅}
    {D : G₅ →ₗ[R] G₂} {D' : G₅ →ₗ[R] G₁} (hm : ∀ t, m (P t) = d t) (hD : ∀ y, D' y = 0 ↔ D y = 0)
    (ex : Exact d D) : Exact m D' := by
  intro x
  rw [hD,ex x]
  constructor
  · rintro ⟨y,rfl⟩; exact ⟨P y,hm y⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨y,rfl⟩ := hP y
    exact ⟨y,(hm y).symm⟩
lemma transfer₃ {α : G₁ →ₗ[R] G₂} {i : G₂ →ₗ[R] G₃} {P : G₃ →ₗ[R] G₄} (hP : Injective P)
    {a : G₁ →ₗ[R] G₄} {D : G₅ →ₗ[R] G₂} {D' : G₅ →ₗ[R] G₁} (ha : ∀ x, a x = P (i (α x)))
    (hD : ∀ y x, D' y = x ↔ D y = α x) (ex : Exact D i) : Exact D' a := by
  intro x
  rw [ha,LinearMap.map_eq_zero_iff _ hP,ex]
  exact exists_congr fun y => (hD y x).symm
end transfer

variable (R U V) in
/-- The two restrictions, for each index. -/
def both' (k : ℕ) : HH (CC R X ∅) k →ₗ[R] HH (CC R U ∅) k × HH (CC R V ∅) k :=
  (hm (res R U) k).prod (hm (res R V) k)
variable (R U V) in
/-- The difference on `U ∩ V`, for each index. -/
def minus' (k : ℕ) : HH (CC R U ∅) k × HH (CC R V ∅) k →ₗ[R] HH (CC R ↥(U ∩ V) ∅) k :=
  (hm (res' R Set.inter_subset_left) k).coprod (-hm (res' R Set.inter_subset_right) k)
lemma both_eq (k) (x) : both' R U V k x =
    prodMap' R U V k (hm (glueIn U V) k (hm (both U V) k x)) := by
  obtain ⟨z,hz,rfl⟩ := Cochains.rep x; rfl
lemma minus_eq (k) (x) : minus' R U V k (prodMap' R U V k x) = hm (differ R U V) k x := by
  obtain ⟨z,hz,rfl⟩ := Cochains.rep x; rfl

/-- The sequence of Mayer and Vietoris for each index. -/
theorem mvLong (hU : IsOpen U) (hV : IsOpen V) (h : U ∪ V = Set.univ) :
    ∃ D : ∀ k, HH (CC R ↥(U ∩ V) ∅) k →ₗ[R] HH (CC R X ∅) (k+1),
      (∀ k c a b w (hc : (CC R ↥(U ∩ V) ∅).δ k c = 0) (hw : (CC R X ∅).δ (k+1) w = 0),
        Lifts c a b w → D k (cl hc) = cl hw) ∧
      (∀ k, Exact (both' R U V k) (minus' R U V k)) ∧ (∀ k, Exact (minus' R U V k) (D k)) ∧
      (∀ k, Exact (D k) (both' R U V (k+1))) := by
  have g (k) : Bijective (hm (both (R := R) U V) k) :=
    short_glue.bij_right (small_acyclic (cover_two hU hV h)) k
  obtain ⟨D,rule,e₁,e₂,e₃,_⟩ := (short_mv (R := R) (U := U) (V := V)).long
  choose D' D₁ D₀ using fun k => transfer₀ (g (k+1)) (D k)
  refine ⟨D',?_,fun k => transfer₁ (g k).2 (prodMap'_bij U V k) (both_eq k) (minus_eq k) (e₁ k),
    fun k => transfer₂ (prodMap'_bij U V k).2 (minus_eq k) (D₀ k) (e₂ k),
    fun k => transfer₃ (prodMap'_bij U V (k+1)).1 (both_eq (k+1)) (D₁ k) (e₃ k)⟩
  intro k c a b w hc hw l
  refine (D₁ k _ _).mpr ?_
  obtain ⟨rfl,l₁,l₂⟩ := l
  have t : (differ R U V).f k (a,b) = (res' R Set.inter_subset_left).f _ a -
      (res' R Set.inter_subset_right).f _ b := (sub_eq_add_neg _ _).symm
  have hc' : (CC R ↥(U ∩ V) ∅).δ k ((differ R U V).f k (a,b)) = 0 := by rw [t]; exact hc
  rw [cl_congr hc hc' t.symm]
  have l : (glueIn (R := R) U V).f (k+1) ((both U V).f (k+1) w) = (Two R U V).δ k (a,b) :=
    Prod.ext l₁ l₂
  exact rule k (a,b) _ hc' l (hm_coc (both U V) hw)

/-- The sequence of Mayer and Vietoris. -/
theorem mayerVietoris (hU : IsOpen U) (hV : IsOpen V) (h : U ∪ V = Set.univ) :
    ∃ D : ∀ n, HC R ↥(U ∩ V) ∅ n →ₗ[R] HC R X ∅ (n+1),
      (∀ n c a b w (hc : (CC R ↥(U ∩ V) ∅).δ (n+1) c = 0) (hw : (CC R X ∅).δ (n+1+1) w = 0),
        Lifts c a b w → D n (cl hc) = cl hw) ∧
      (∀ n, Exact (toBoth R U V n) (minus R U V n)) ∧ (∀ n, Exact (minus R U V n) (D n)) ∧
      (∀ n, Exact (D n) (toBoth R U V (n+1))) ∧ Injective (toBoth R U V 0) := by
  obtain ⟨D,rule,e₁,e₂,e₃⟩ := mvLong (R := R) hU hV h
  refine ⟨fun n => D (n+1),fun n => rule (n+1),fun n => e₁ (n+1),fun n => e₂ (n+1),
    fun n => e₃ (n+1),(injective_iff_map_eq_zero _).mpr fun x hx => ?_⟩
  obtain ⟨y,rfl⟩ := (e₃ 0 x).mp hx
  obtain ⟨c,hc,rfl⟩ := Cochains.rep y
  rw [show cl hc = 0 from (cl_zero hc).mpr (by rw [low_zero c]; exact Submodule.zero_mem _),map_zero]
end mv

/-- The long exact sequence for `B ⊆ A ⊆ X`, with its rule. -/
theorem sequence {A B : Set X} (h : B ⊆ A) :
    ∃ D : ∀ n, HC R A (val A ⁻¹' B) n →ₗ[R] HC R X A (n+1),
      (∀ n (f : (CC R X B).M (n+1)) (w : (CC R X A).M (n+2))
        (hf : (CC R A (val A ⁻¹' B)).δ (n+1) ((chmap (push R (val A)) (push_into (A := val A ⁻¹' B) (B := B)
          (val A) fun _ h => h)).f (n+1) f) = 0) (hw : (CC R X A).δ (n+2) w = 0),
        (wider h).f (n+2) w = (CC R X B).δ (n+1) f → D n (cl hf) = cl hw) ∧
      (∀ n, Exact (hm (wider h) (n+1)) (pull R (val A) (A := val A ⁻¹' B) (B := B) (fun _ h => h) n)) ∧
      (∀ n, Exact (pull R (val A) (A := val A ⁻¹' B) (B := B) (fun _ h => h) n) (D n)) ∧
      (∀ n, Exact (D n) (hm (wider h) (n+2))) ∧ Injective (hm (wider (R := R) h) 1) := by
  obtain ⟨D,rule,e₁,e₂,e₃,_⟩ := (short_triple (R := R) h).long
  refine ⟨fun n => D (n+1),fun n f w hf hw e => rule _ f w hf e hw,fun n => e₁ _,fun n => e₂ _,
    fun n => e₃ _,(injective_iff_map_eq_zero _).mpr fun x hx => ?_⟩
  obtain ⟨y,rfl⟩ := (e₃ 0 x).mp hx
  obtain ⟨c,hc,rfl⟩ := Cochains.rep y
  rw [show cl hc = 0 from (cl_zero hc).mpr (by rw [low_zero c]; exact Submodule.zero_mem _),map_zero]

/-! ### Step 5: a point and `(ℝᵐ, ℝᵐ ∖ 0)` -/
/-- `H^0 = R` and `H^n = 0` for `n ≥ 1`, since `δ` is `0` or an isomorphism in turn. -/
theorem point [Unique X] : (∃ E : HC R X ∅ 0 ≃ₗ[R] R, ∀ (f : (CC R X ∅).M 1) (hf : (CC R X ∅).δ 1 f = 0),
      E (cl hf) = ev f (ContinuousMap.const _ default)) ∧
    ∀ n (x : HC R X ∅ (n+1)), x = 0 := by
  let c (k : ℕ) : C(Δ k,X) := ContinuousMap.const _ default
  have uniq {k : ℕ} (σ : C(Δ k,X)) : σ = c k := ContinuousMap.ext fun _ => Subsingleton.elim _ _
  have dc (k : ℕ) (f : (CC R X ∅).M k) : ev ((CC R X ∅).δ k f) (c (k+1)) = if Even k then ev f (c k) else 0 := by
    rw [ev_δ]
    simp only [fun i => uniq ((c (k+1)).comp (face i)),← Finset.sum_mul]
    rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : R)^i),neg_one_geom_sum]
    by_cases e : Even k <;> simp [e,Nat.even_add_one]
  let K (k : ℕ) (r : R) : (CC R X ∅).M (k+1) := coc ∅ (fun _ => r) fun σ hσ => (hσ (corner 0)).elim
  have hK (k r) : ev (K k r) (c _) = r := ev_coc _ _ _
  have eq {k} {f g : (CC R X ∅).M k} (h : ev f (c k) = ev g (c k)) : f = g :=
    cc_ext fun σ => by rw [uniq σ,h]
  constructor
  · let E₀ : LinearMap.ker ((CC R X ∅).δ 1) →ₗ[R] R :=
      { toFun := fun f => ev f.1 (c 1), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let E : HC R X ∅ 0 →ₗ[R] R := Submodule.liftQ _ E₀ fun f hf => by
      obtain ⟨g,hg⟩ := (show f.1 ∈ Bd (CC R X ∅) 1 from hf)
      change ev f.1 (c 1) = 0
      rw [← hg,low_zero g,map_zero,ev_zero]
    refine ⟨LinearEquiv.ofBijective E ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_,fun r => ?_⟩,
      fun _ _ => rfl⟩
    · obtain ⟨f,hf,rfl⟩ := Cochains.rep x
      exact (cl_zero hf).mpr (by rw [show f = 0 from eq hx]; exact Submodule.zero_mem _)
    · have h : (CC R X ∅).δ 1 (K 0 r) = 0 := eq (by rw [dc]; rfl)
      exact ⟨cl h,hK 0 r⟩
  · intro n x
    obtain ⟨f,hf,rfl⟩ := Cochains.rep x
    refine (cl_zero hf).mpr ?_
    by_cases e : Even n
    · -- `δ` is injective here
      have := congrArg (fun f => ev f (c (n+3))) hf
      rw [dc,ite_eq_left (by simpa [Nat.even_add_one] using e)] at this
      rw [show f = 0 from eq this]; exact Submodule.zero_mem _
    · refine ⟨K n (ev f (c _)),eq ?_⟩
      rw [dc,ite_eq_left (by simpa [Nat.even_add_one] using e),hK]

/-- A pair with one homology module `R`. The isomorphism is the value at a generator. -/
theorem one_pair {A : Set X} {m : ℕ} {z} (hz : z ∈ Z (all (Sing R X)) (within R A) (m+1))
    (gen : ∀ x : HRel R X A m, ∃ r : R, x = r • cls hz) (free : ∀ r : R, r • cls hz = 0 → r = 0)
    (o : ∀ k, k ≠ m → Subsingleton (HRel R X A k)) :
    (∃ E : HC R X A m ≃ₗ[R] R, ∀ (f : (CC R X A).M (m+1)) (hf : (CC R X A).δ (m+1) f = 0),
      E (cl hf) = fn f z) ∧ ∀ k, k ≠ m → ∀ x : HC R X A k, x = 0 := by
  obtain ⟨a,b⟩ := one_rel (within R A) (fun k => fam_projective _ _ k) (m+1) hz gen free (by
    rintro (_|k) hk
    · refine ⟨fun x y => ?_⟩
      obtain ⟨x,hx,rfl⟩ := rep x
      obtain ⟨y,hy,rfl⟩ := rep y
      refine (cls_eq hx hy).mpr (mem_B.mpr ⟨0,trivial,x - y,?_,by rw [map_zero,zero_add]⟩)
      have : Finsupp.supported R R (Set.univ : Set C(Δ 0,X)) ≤ (within R A).S 0 :=
        Finsupp.supported_mono fun _ _ t => isEmptyElim t
      exact this (by rw [Finsupp.supported_univ]; trivial)
    · exact o k fun h => hk (by rw [h]))
  exact ⟨a,fun k hk => b (k+1) fun h => hk (by omega)⟩

/-- top.singular.cohomology (e): the pair `(ℝᵐ, ℝᵐ ∖ 0)`. -/
theorem euclid (R : Type v) [CommRing R] (m : ℕ) : Nonempty (HC R (Excision.Eu m) {0}ᶜ m ≃ₗ[R] R) ∧
    ∀ n, n ≠ m → ∀ x : HC R (Excision.Eu m) {0}ᶜ n, x = 0 := by
  obtain ⟨⟨e⟩,o⟩ := Excision.space_pair (R := R) m
  obtain ⟨z,hz,h⟩ := rep (e.symm 1)
  have hr (r : R) : e (r • cls hz) = r := by rw [map_smul,← h,e.apply_symm_apply,smul_eq_mul,mul_one]
  obtain ⟨⟨E,_⟩,b⟩ := one_pair hz (fun x => ⟨e x,e.injective (hr _).symm⟩)
    (fun r h => by rw [← hr r,h,map_zero]) o
  exact ⟨⟨E⟩,b⟩
end spaces
end Arche.Lessons.CharacteristicClasses.Relative
