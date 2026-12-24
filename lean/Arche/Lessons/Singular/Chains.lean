import Mathlib
import Arche.Lessons.Singular.Pairs

/-! Singular chains, the homology of a pair and reduced homology (top.singular.homology), and
chains of affine simplices in a convex set.

`Δ k` is the simplex with `k` corners, so its classical dimension is `k - 1`. The simplex `Δ 0` is
empty, so each space has exactly one singular simplex with `0` corners. Hence the module with the
index `0` is `R`, and the boundary from index `1` to index `0` is the augmentation. The complex
`Sing R X` is the complex of reduced homology. The homology of `X` itself is that of the pair
`(X, ∅)`, since the chains of `∅` are the module `R` of index `0`. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Singular.Chains
open Pairs Function
universe u v w

/-- The simplex with `k` corners: nonnegative coordinates with the sum `1`. -/
def splx (k : ℕ) : Set (Fin k → ℝ) := {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1}
abbrev Δ (k : ℕ) := ↥(splx k)

lemma convex_splx (k : ℕ) : Convex ℝ (splx k) := by
  intro s hs t ht a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hs.1 i)) (mul_nonneg hb (ht.1 i)),?_⟩
  simp [Finset.sum_add_distrib,← Finset.mul_sum,hs.2,ht.2,hab]

lemma le_one {k : ℕ} (t : Δ k) (i : Fin k) : t.1 i ≤ 1 :=
  t.2.2 ▸ Finset.single_le_sum (fun j _ => t.2.1 j) (Finset.mem_univ i)

instance (k : ℕ) : CompactSpace (Δ k) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_univ_pi (fun _ : Fin k => isCompact_Icc (a := (0:ℝ)) (b := 1))).of_isClosed_subset
  · have : splx k = (⋂ i, {t | 0 ≤ t i}) ∩ {t | ∑ i, t i = 1} := by ext; simp [splx]
    rw [this]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · exact fun t ht i _ => ⟨ht.1 i,le_one ⟨t,ht⟩ i⟩

instance : IsEmpty (Δ 0) := ⟨fun t => by simpa using t.2.2⟩

/-- The corner `e_i`. -/
def corner {k : ℕ} (i : Fin k) : Δ k :=
  ⟨Pi.single i 1,fun j => by by_cases h : j = i <;> simp [h],by simp⟩

section affine
variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {Q : Set E} (hQ : Convex ℝ Q) {k l : ℕ}

/-- The affine simplex `[w_0, …]` in a convex set. -/
def aff (w : Fin k → Q) : C(Δ k, Q) where
  toFun t := ⟨∑ i, t.1 i • (w i).1,hQ.sum_mem (fun i _ => t.2.1 i) t.2.2 (fun i _ => (w i).2)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtypeVal).smul continuous_const

/-- An affine map sends an affine simplex to the simplex of the images of the corners. -/
lemma aff_aff (w : Fin k → Q) (v : Fin l → Δ k) :
    (aff hQ w).comp (aff (convex_splx k) v) = aff hQ (fun j => aff hQ w (v j)) := by
  ext t
  simp only [ContinuousMap.comp_apply,aff,ContinuousMap.coe_mk,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Finset.sum_smul,Finset.smul_sum,mul_smul]
  exact Finset.sum_comm

lemma aff_corner (w : Fin k → Q) (i : Fin k) : aff hQ w (corner i) = w i := by
  apply Subtype.ext
  simp [aff,corner,Pi.single_apply]
end affine

lemma aff_id (k : ℕ) : aff (convex_splx k) corner = ContinuousMap.id (Δ k) := by
  ext t i
  simp [aff,corner,Pi.single_apply]

/-- The face map `δ_i`, which leaves out the corner `e_i`. -/
def face {k : ℕ} (i : Fin (k+1)) : C(Δ k, Δ (k+1)) :=
  aff (convex_splx _) (fun j => corner (i.succAbove j))

lemma aff_face {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {Q : Set E} (hQ : Convex ℝ Q) {k : ℕ} (w : Fin (k+1) → Q)
    (i : Fin (k+1)) : (aff hQ w).comp (face i) = aff hQ (w ∘ i.succAbove) := by
  rw [face,aff_aff]
  simp only [aff_corner]
  rfl

/-! ### Formal affine chains: lists of corners -/
variable (R : Type v) [CommRing R]

/-- The boundary of a list of corners. -/
def td (E : Type u) (k : ℕ) : ((Fin (k+1) → E) →₀ R) →ₗ[R] ((Fin k → E) →₀ R) :=
  Finsupp.linearCombination R
    fun w => ∑ i : Fin (k+1), (-1 : R)^(i:ℕ) • Finsupp.single (w ∘ i.succAbove) 1

/-- `b · [w_0, …] = [b, w_0, …]`. -/
def cone {E : Type u} (b : E) (k : ℕ) : ((Fin k → E) →₀ R) →ₗ[R] ((Fin (k+1) → E) →₀ R) :=
  Finsupp.lmapDomain R R (fun w => (Fin.cons b w : Fin (k+1) → E))

section
variable {R} {E : Type u} {k : ℕ}

@[simp] lemma td_single (w : Fin (k+1) → E) : td R E k (Finsupp.single w 1) =
    ∑ i : Fin (k+1), (-1 : R)^(i:ℕ) • Finsupp.single (w ∘ i.succAbove) 1 := by
  simp [td]

@[simp] lemma cone_single (b : E) (w : Fin k → E) :
    cone R b k (Finsupp.single w 1) = Finsupp.single (Fin.cons b w : Fin (k+1) → E) 1 := by
  simp [cone]

/-- Linear maps on chains agree if they agree on simplices. -/
lemma hom_ext {α : Type*} {M : Type*} [AddCommGroup M] [Module R M] {f g : (α →₀ R) →ₗ[R] M}
    (h : ∀ a, f (Finsupp.single a 1) = g (Finsupp.single a 1)) (x : α →₀ R) : f x = g x :=
  LinearMap.congr_fun (Finsupp.lhom_ext' fun a => LinearMap.ext_ring (h a)) x

/-- In the lowest degree `∂(b · c) = c`. -/
lemma td_cone₀ (b : E) (c : (Fin 0 → E) →₀ R) : td R E 0 (cone R b 0 c) = c := by
  refine hom_ext (f := td R E 0 ∘ₗ cone R b 0) (g := LinearMap.id) (fun w => ?_) c
  simp only [LinearMap.comp_apply,cone_single,td_single,LinearMap.id_apply]
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero,pow_zero,one_smul]
  congr 1

/-- `∂(b · c) = c - b · ∂c`. For chains of points `b · ∂c` is `ε(c)[b]`. -/
lemma td_cone (b : E) (c : (Fin (k+1) → E) →₀ R) :
    td R E (k+1) (cone R b (k+1) c) = c - cone R b k (td R E k c) := by
  refine hom_ext (f := td R E (k+1) ∘ₗ cone R b (k+1))
    (g := LinearMap.id - cone R b k ∘ₗ td R E k) (fun w => ?_) c
  simp only [LinearMap.comp_apply,cone_single,td_single,LinearMap.id_apply,LinearMap.sub_apply,
    map_sum,map_smul]
  rw [Fin.sum_univ_succ,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  · simp only [Fin.val_zero,pow_zero,one_smul]
    congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_succ,pow_succ,mul_neg_one,neg_smul]
    congr 3
    ext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp

lemma tdd : ∀ (k : ℕ) (c : (Fin (k+2) → E) →₀ R), td R E k (td R E (k+1) c) = 0 := by
  have red (k : ℕ) (h : ∀ (b : E) (c : (Fin (k+1) → E) →₀ R),
      td R E k (td R E (k+1) (cone R b (k+1) c)) = 0) (c) : td R E k (td R E (k+1) c) = 0 := by
    refine hom_ext (f := td R E k ∘ₗ td R E (k+1)) (g := 0) (fun w => ?_) c
    have := h (w 0) (Finsupp.single (Fin.tail w) 1)
    rwa [cone_single,Fin.cons_self_tail] at this
  intro k
  induction k with
  | zero => exact red 0 fun b c => by rw [td_cone,map_sub,td_cone₀,sub_self]
  | succ k ih =>
    exact red _ fun b c => by rw [td_cone,map_sub,td_cone,ih,map_zero,sub_zero,sub_self]
end

/-- The complex of the lists of points of `E`. -/
def Tup (E : Type u) : Cx.{max u v} R := ⟨fun k => (Fin k → E) →₀ R,td R E,tdd⟩

/-! ### Singular chains -/
variable (X : Type u) [TopologicalSpace X]

/-- The boundary `∂σ = Σ (-1)^i σ ∘ δ_i`. -/
def bd (k : ℕ) : (C(Δ (k+1),X) →₀ R) →ₗ[R] (C(Δ k,X) →₀ R) :=
  Finsupp.linearCombination R
    fun σ => ∑ i : Fin (k+1), (-1 : R)^(i:ℕ) • Finsupp.single (σ.comp (face i)) 1

variable {X} {Y : Type w} [TopologicalSpace Y] {R}

@[simp] lemma bd_single {k : ℕ} (σ : C(Δ (k+1),X)) : bd R X k (Finsupp.single σ 1) =
    ∑ i : Fin (k+1), (-1 : R)^(i:ℕ) • Finsupp.single (σ.comp (face i)) 1 := by
  simp [bd]

variable (R) in
/-- `f_#` on chains with `k` corners. -/
def psh (f : C(X,Y)) (k : ℕ) : (C(Δ k,X) →₀ R) →ₗ[R] (C(Δ k,Y) →₀ R) :=
  Finsupp.lmapDomain R R (fun σ => f.comp σ)

@[simp] lemma psh_single (f : C(X,Y)) {k : ℕ} (σ : C(Δ k,X)) :
    psh R f k (Finsupp.single σ 1) = Finsupp.single (f.comp σ) 1 := by simp [psh]

lemma psh_bd (f : C(X,Y)) (k : ℕ) (x) : bd R Y k (psh R f (k+1) x) = psh R f k (bd R X k x) := by
  refine hom_ext (f := bd R Y k ∘ₗ psh R f (k+1)) (g := psh R f k ∘ₗ bd R X k) (fun σ => ?_) x
  simp only [LinearMap.comp_apply,psh_single,bd_single,map_sum,map_smul,ContinuousMap.comp_assoc]

section
variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {Q : Set E} (hQ : Convex ℝ Q)

variable (R) in
/-- A list of corners gives an affine simplex. -/
def real (k : ℕ) : ((Fin k → Q) →₀ R) →ₗ[R] (C(Δ k,Q) →₀ R) :=
  Finsupp.lmapDomain R R (aff hQ)

@[simp] lemma real_single {k : ℕ} (w : Fin k → Q) :
    real R hQ k (Finsupp.single w 1) = Finsupp.single (aff hQ w) 1 := by simp [real]

lemma real_bd (k : ℕ) (x) : bd R Q k (real R hQ (k+1) x) = real R hQ k (td R Q k x) := by
  refine hom_ext (f := bd R Q k ∘ₗ real R hQ (k+1)) (g := real R hQ k ∘ₗ td R Q k) (fun σ => ?_) x
  simp only [LinearMap.comp_apply,real_single,bd_single,td_single,map_sum,map_smul,aff_face]
end

/-- Every singular simplex is the image of the identity `[e_0, …]`. -/
lemma single_eq {k : ℕ} (σ : C(Δ k,X)) : (Finsupp.single σ 1 : C(Δ k,X) →₀ R) =
    psh R σ k (real R (convex_splx k) k (Finsupp.single corner 1)) := by
  rw [real_single,psh_single,aff_id,ContinuousMap.comp_id]

lemma bdd (k : ℕ) (x) : bd R X k (bd R X (k+1) x) = 0 := by
  refine hom_ext (f := bd R X k ∘ₗ bd R X (k+1)) (g := 0) (fun σ => ?_) x
  simp only [LinearMap.comp_apply,LinearMap.zero_apply]
  rw [single_eq,psh_bd,psh_bd,real_bd,real_bd,tdd,map_zero,map_zero]

variable (R X) in
/-- The complex of singular chains, with the augmentation. -/
def Sing : Cx.{max u v} R := ⟨fun k => C(Δ k,X) →₀ R,bd R X,bdd⟩

variable (R) in
/-- `f_#` as a map of complexes. -/
def push (f : C(X,Y)) : Hom (Sing R X) (Sing R Y) := ⟨psh R f,psh_bd f⟩

/-- A linear map of chains sends the chains on a set of simplices into a submodule if the
simplices go there. -/
lemma supported_into {α M : Type*} [AddCommGroup M] [Module R M] {T : Set α}
    {f : (α →₀ R) →ₗ[R] M} {S : Submodule R M} (h : ∀ a ∈ T, f (Finsupp.single a 1) ∈ S) :
    ∀ x ∈ Finsupp.supported R R T, f x ∈ S := by
  intro x hx
  rw [Finsupp.supported_eq_span_single] at hx
  refine (Submodule.span_le (p := S.comap f)).mpr ?_ hx
  rintro _ ⟨a,ha,rfl⟩
  exact h a ha

variable (R) in
/-- The subcomplex of a set of simplices that is closed under faces. -/
def fam (T : ∀ k, Set C(Δ k,X)) (h : ∀ k, ∀ σ ∈ T (k+1), ∀ i, σ.comp (face i) ∈ T k) :
    Sub (Sing R X) where
  S k := Finsupp.supported R R (T k)
  cl k := supported_into (f := bd R X k) fun σ hσ => by
    rw [bd_single]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Finsupp.single_mem_supported R _ (h k σ hσ i))

variable (R) in
/-- The chains `C(A)` of a subset `A`. -/
def within (A : Set X) : Sub (Sing R X) :=
  fam R (fun _ => {σ | ∀ t, σ t ∈ A}) (fun _ _ h i t => h (face i t))

variable (R X) in
/-- The homology `H_n(X,A)` of a pair. -/
abbrev HRel (A : Set X) (n : ℕ) := H (all (Sing R X)) (within R A) (n+1)

variable (R X) in
/-- The homology `H_n(X)`: the pair with the empty set. -/
abbrev HAbs (n : ℕ) := HRel R X ∅ n

variable (R X) in
/-- The reduced homology in the degree `k - 1`. -/
abbrev HRed (k : ℕ) := H (all (Sing R X)) (none (Sing R X)) k

/-- `f_#` maps the simplices in `A` to simplices in `B`. -/
lemma push_into (f : C(X,Y)) {A : Set X} {B : Set Y} (h : Set.MapsTo f A B) :
    Into (push R f) (within R A) (within R B) := fun k =>
  supported_into (f := psh R f k) fun σ hσ => by
    rw [psh_single]; exact Finsupp.single_mem_supported R _ fun t => h (hσ t)

lemma into_all {C : Cx.{u} R} {D : Cx.{w} R} (f : Hom C D) (P : Sub C) : Into f P (all D) :=
  fun _ _ _ => trivial
lemma into_none {C : Cx.{u} R} {D : Cx.{w} R} (f : Hom C D) (P : Sub D) : Into f (none C) P :=
  fun k x h => by rw [(Submodule.mem_bot R).mp h, map_zero]; exact Submodule.zero_mem _

variable (R) in
/-- `f_* : H_n(X,A) → H_n(Y,B)`. -/
abbrev mapRel (f : C(X,Y)) {A : Set X} {B : Set Y} (h : Set.MapsTo f A B) (n : ℕ) :
    HRel R X A n →ₗ[R] HRel R Y B n := map (push R f) (into_all _ _) (push_into f h) (n+1)

variable (R) in
/-- `f_* : H_n(X) → H_n(Y)`. -/
abbrev mapAbs (f : C(X,Y)) (n : ℕ) : HAbs R X n →ₗ[R] HAbs R Y n :=
  mapRel R f (Set.mapsTo_empty f ∅) n

variable (R) in
/-- `f_*` on reduced homology. -/
abbrev mapRed (f : C(X,Y)) (k : ℕ) : HRed R X k →ₗ[R] HRed R Y k :=
  map (push R f) (into_all _ _) (into_none _ _) k

lemma push_comp {W : Type*} [TopologicalSpace W] (g : C(Y,W)) (f : C(X,Y)) (k : ℕ) (x) :
    (push R g).f k ((push R f).f k x) = (push R (g.comp f)).f k x := by
  refine hom_ext (f := psh R g k ∘ₗ psh R f k) (g := psh R (g.comp f) k) (fun σ => ?_) x
  simp only [LinearMap.comp_apply,psh_single,ContinuousMap.comp_assoc]

lemma push_id (k : ℕ) (x) : (push R (ContinuousMap.id X)).f k x = x := by
  refine hom_ext (f := psh R (ContinuousMap.id X) k) (g := LinearMap.id) (fun σ => ?_) x
  simp only [psh_single,ContinuousMap.id_comp,LinearMap.id_apply]

/-- The inclusion of a subset. -/
abbrev val (S : Set X) : C(S,X) := ⟨Subtype.val,continuous_subtypeVal⟩

lemma val_into (S : Set X) : Into (push R (val S)) (all _) (within R S) := by
  intro k x _
  refine supported_into (T := Set.univ) (f := psh R (val S) k) (fun σ _ => ?_) x
    (by rw [Finsupp.supported_univ]; trivial)
  rw [psh_single]
  exact Finsupp.single_mem_supported R _ fun t => (σ t).2

lemma val_inj (S : Set X) (k : ℕ) : Injective ((push R (val S)).f k) :=
  Finsupp.mapDomain_injective fun σ τ h => by
    ext t
    exact congrArg (fun f : C(Δ k,X) => f t) h

lemma val_surj {S B : Set X} {A : Set S} (h : ∀ x ∈ B, ∃ g : x ∈ S, (⟨x,g⟩ : S) ∈ A) (k : ℕ)
    (y) (hy : y ∈ (within R B).S k) :
    ∃ x ∈ (within R A).S k, (push R (val S)).f k x = y := by
  refine supported_into (f := LinearMap.id)
    (S := ((within R A).S k).map ((push R (val S)).f k)) (fun σ hσ => ?_) y hy
  refine ⟨Finsupp.single ⟨fun t => ⟨σ t,(h _ (hσ t)).1⟩,by fun_prop⟩ 1,
    Finsupp.single_mem_supported R _ fun t => (h _ (hσ t)).2,?_⟩
  change psh R _ k _ = _
  rw [psh_single]
  rfl

lemma val_onto {S : Set X} (k : ℕ) (y) (hy : y ∈ (within R S).S k) :
    ∃ x ∈ (all (Sing R S)).S k, (push R (val S)).f k x = y :=
  (val_surj (A := Set.univ) (fun _ h => ⟨h,trivial⟩) k y hy).imp fun _ h => ⟨trivial,h.2⟩

/-- The chains of the space `S` and its subset `A` are the chains of `X` in `S` and in `B`,
if `B` is the image of `A`. -/
theorem sub_bij {S B : Set X} {A : Set S} (g : Set.MapsTo (val S) A B)
    (h : ∀ x ∈ B, ∃ g : x ∈ S, (⟨x,g⟩ : S) ∈ A) (k : ℕ) : Bijective
    (map (push R (val S)) (val_into S) (push_into (A := A) (B := B) _ g) k) :=
  bij_of_image _ _ _ (val_inj S) val_onto (val_surj h) k

/-- The same for reduced homology. -/
theorem sub_bij_red (S : Set X) (k : ℕ) : Bijective
    (map (push R (val S)) (val_into S) (into_none _ (none _)) k) :=
  bij_of_image _ _ _ (val_inj S) val_onto
    (fun _ y hy => ⟨0,Submodule.zero_mem _,by rw [map_zero,(Submodule.mem_bot R).mp hy]⟩) k
end Arche.Lessons.Singular.Chains
