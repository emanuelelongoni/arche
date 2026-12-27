import Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners1.Groups

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners1.Wedge
open Arche.Lessons.Singular Pairs Chains Space Theta
open Arche.Lessons.SimplicialCohomology Shared CupFormula Universal TorusProducts
open Arche.Lessons.Simplicial.Chains (Complex word)
open scoped ContinuousMap
set_option maxHeartbeats 800000
variable {V : Type} [Fintype V] [LinearOrder V] (K : Complex V)
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev SC (X : Type) [TopologicalSpace X] (k : ℕ) := C(Δ k,X) →₀ ℚ
abbrev Co (X : Type) [TopologicalSpace X] (k : ℕ) := SC X k →ₗ[ℚ] ℚ
def Closed {k} (f : Co X k) := ∀ z, f (bd ℚ X k z) = 0

lemma empty_chain {k : ℕ} {x : SC X (k+1)} (hx : x ∈ (within ℚ (∅ : Set X)).S (k+1)) :
    x = 0 := by
  change x ∈ Finsupp.supported ℚ ℚ {σ : C(Δ (k+1),X) | ∀ t, σ t ∈ (∅ : Set X)} at hx
  ext σ
  by_contra h
  exact (show ∀ t, σ t ∈ (∅ : Set X) from hx (Finsupp.mem_support_iff.mpr h)) (corner 0)

def evalH {k : ℕ} (f : Co X (k+1)) (hf : Closed f) : HAbs ℚ X k →ₗ[ℚ] ℚ :=
  Submodule.liftQ _ (f.comp (Z (all (Sing ℚ X)) (within ℚ ∅) (k+1)).subtype) (by
    intro z hz
    obtain ⟨x,_,q,hq,e⟩ := mem_B.mp hz
    change f z.val = 0
    have hq0 : q = 0 := empty_chain hq
    rw [hq0,add_zero] at e
    exact (congrArg f (show z.val = bd ℚ X (k+1) x from e.symm)).trans (hf x))

lemma extendH {k : ℕ} (f : HAbs ℚ X k →ₗ[ℚ] ℚ) :
    ∃ a : Co X (k+1), ∃ h : Closed a, evalH a h = f := by
  let P := Z (all (Sing ℚ X)) (within ℚ ∅) (k+1)
  obtain ⟨a,ha⟩ := LinearMap.exists_extend
    (f.comp ((B (all (Sing ℚ X)) (within ℚ ∅) (k+1)).comap P.subtype).mkQ)
  have value (z : SC X (k+1)) (hz : z ∈ P) : a z = f (cls hz) :=
    LinearMap.congr_fun ha ⟨z,hz⟩
  have h : Closed (X := X) (k := k+1) a := by
    intro z
    have hz : bd ℚ X (k+1) z ∈ P := by
      refine ⟨trivial,?_⟩
      change bd ℚ X k (bd ℚ X (k+1) z) ∈ (within ℚ (∅ : Set X)).S k
      rw [bdd]
      exact Submodule.zero_mem _
    refine (value _ hz).trans ?_
    rw [(cls_zero hz).mpr (mem_B.mpr ⟨z,trivial,0,Submodule.zero_mem _,add_zero _⟩),map_zero]
  refine ⟨a,h,LinearMap.ext fun y => ?_⟩
  obtain ⟨z,hz,rfl⟩ := rep y
  exact value z hz

def cp (a b : Co X 2) : Co X 3 := Finsupp.linearCombination ℚ fun σ =>
  a (Finsupp.single (σ.comp (face 2)) 1) * b (Finsupp.single (σ.comp (face 0)) 1)

lemma cp_single (a b : Co X 2) (σ : C(Δ 3,X)) : cp a b (Finsupp.single σ 1) =
    a (Finsupp.single (σ.comp (face 2)) 1) * b (Finsupp.single (σ.comp (face 0)) 1) := by
  simp [cp]

lemma faces (σ : C(Δ 4,X)) (i j : Fin 4) (k l : Fin 3)
    (h : i.succAbove ∘ k.succAbove = j.succAbove ∘ l.succAbove) :
    (σ.comp (face i)).comp (face k) = (σ.comp (face j)).comp (face l) := by
  rw [ContinuousMap.comp_assoc,ContinuousMap.comp_assoc]
  congr 1
  unfold face
  rw [aff_aff,aff_aff]
  simp only [aff_corner]
  congr 1
  exact congrArg (fun g : Fin 2 → Fin 4 => corner ∘ g) h

lemma cocycle {a : Co X 2} (ha : Closed a) (σ : C(Δ 3,X)) :
    a (Finsupp.single (σ.comp (face 0)) 1) - a (Finsupp.single (σ.comp (face 1)) 1) +
    a (Finsupp.single (σ.comp (face 2)) 1) = 0 := by
  simpa [bd_single,Fin.sum_univ_succ,sub_eq_add_neg,add_assoc] using ha (Finsupp.single σ 1)

lemma cp_closed {a b : Co X 2} (ha : Closed a) (hb : Closed b) : Closed (cp a b) := by
  intro x
  refine hom_ext (f := (cp a b).comp (bd ℚ X 3)) (g := 0) (fun σ => ?_) x
  simp only [LinearMap.comp_apply,bd_single,Fin.sum_univ_succ,map_add,map_smul,
    cp_single,LinearMap.zero_apply,Fin.val_zero,Fin.val_succ,Fin.sum_univ_zero,map_zero]
  have h := cocycle ha (σ.comp (face 3))
  have g := cocycle hb (σ.comp (face 0))
  rw [show (0 : Fin 1).succ.succ.succ = 3 from rfl,show (0 : Fin 2).succ.succ = 2 from rfl,show (0 : Fin 3).succ = 1 from rfl]
  rw [faces σ 0 3 2 0 (by decide),faces σ 1 3 2 1 (by decide),faces σ 2 3 2 2 (by decide),
    faces σ 1 0 0 0 (by decide),faces σ 2 0 0 1 (by decide),faces σ 3 0 0 2 (by decide)]
  rw [faces σ 0 3 2 0 (by decide)]
  rw [faces σ 0 3 2 0 (by decide)] at g
  simp only [smul_eq_mul]
  linear_combination b (Finsupp.single ((σ.comp (face 0)).comp (face 0)) 1) * h -
    a (Finsupp.single ((σ.comp (face 3)).comp (face 2)) 1) * g

def pull (p : C(X,Y)) (a : Co Y 2) := a.comp (psh ℚ p 2)

lemma pull_closed (p : C(X,Y)) {a : Co Y 2} (ha : Closed a) : Closed (pull p a) := by
  intro z
  rw [pull,LinearMap.comp_apply,← psh_bd]
  exact ha _

lemma natural (p : C(X,Y)) {a b : Co Y 2} (ha : Closed a) (hb : Closed b) (z : HAbs ℚ X 2) :
    evalH (cp a b) (cp_closed ha hb) (mapAbs ℚ p 2 z) =
    evalH (cp (pull p a) (pull p b)) (cp_closed (pull_closed p ha) (pull_closed p hb)) z := by
  obtain ⟨x,hx,rfl⟩ := rep z
  refine hom_ext (f := (cp a b).comp (psh ℚ p 3)) (g := cp (pull p a) (pull p b)) (fun σ => ?_) x
  simp only [LinearMap.comp_apply,psh_single,cp_single,pull,ContinuousMap.comp_assoc]

def realise (k : ℕ) : (chains ℚ K).X k →ₗ[ℚ] SC (sp K) (k+1) := by
  let F := psh ℚ (val (sp K)) (k+1)
  let G := (θ ℚ V (k+1)).comp (Arche.Lessons.Simplicial.Chains.C ℚ K (k+1)).subtype
  have rg (x : (chains ℚ K).X k) : G x ∈ LinearMap.range F := by
    obtain ⟨y,_,hy⟩ := val_onto (k+1) _ (θ_into (R := ℚ) K (k+1) _ x.property)
    exact ⟨y,hy⟩
  exact (LinearEquiv.ofInjective F (val_inj (sp K) _)).symm.toLinearMap.comp
    (G.codRestrict _ rg)

lemma realise_val (k : ℕ) (x : (chains ℚ K).X k) :
    psh ℚ (val (sp K)) (k+1) (realise K k x) = θ ℚ V (k+1) x.val := by
  exact congrArg Subtype.val ((LinearEquiv.ofInjective (psh ℚ (val (sp K)) (k+1))
    (val_inj (sp K) _)).apply_symm_apply _)

lemma realise_bd (k : ℕ) (x : (chains ℚ K).X (k+1)) :
    bd ℚ (sp K) (k+1) (realise K (k+1) x) = realise K k ((chains ℚ K).bd k x) := by
  apply (show Function.Injective (psh ℚ (val (sp K)) (k+1)) from val_inj _ _)
  rw [← psh_bd,realise_val,realise_val,bd_val,θ_bd]

def restr {k} (a : Co (sp K) (k+1)) (ha : Closed a) : (chains ℚ K).ZC k :=
  ⟨a.comp (realise K k), Cx.mem_ZC.mpr fun x => by
    rw [LinearMap.comp_apply,← realise_bd]
    exact ha _⟩

/-- Ordered simplices are realised with the same front and back edges. -/
lemma on_face {k : ℕ} (l : List V) (hl : l.length = k+1) (hk : l.toFinset ∈ K.faces)
    (h : l.Pairwise (· < ·)) (σ : C(Δ (k+1),sp K))
    (w : Fin (k+1) → V) (hw : List.ofFn w = l)
    (e : (val (sp K)).comp σ = ray w) :
    realise K k (sx ℚ l hl hk) = Finsupp.single σ 1 := by
  have inc : StrictMono w := List.pairwise_ofFn.mp (hw.symm ▸ h)
  apply (show Function.Injective (psh ℚ (val (sp K)) (k+1)) from val_inj _ _)
  rw [realise_val,psh_single,e]
  change θ ℚ V (k+1) (word ℚ l) = _
  rw [← hw,θ_list w inc]

lemma compare {a b : Co (sp K) 2} (ha : Closed a) (hb : Closed b) :
    Cx.ccl (restr K (cp a b) (cp_closed ha hb)) =
    prod (ofOrder K) (show 1+1=2 from rfl) (Cx.ccl (restr K a ha)) (Cx.ccl (restr K b hb)) := by
  rw [prod_ccl]
  apply congrArg Cx.ccl
  apply Subtype.ext
  apply (ofOrder K).ext
  intro l hl hk h
  obtain ⟨i,j,k,rfl⟩ := List.length_eq_three.mp hl
  change [i,j,k].Pairwise (· < ·) at h
  let w : Fin 3 → V := ![i,j,k]
  have hw : List.ofFn w = [i,j,k] := rfl
  have goes (p) : ray w p ∈ sp K := by
    apply K.down hk
    intro v hv
    obtain ⟨u,rfl⟩ := ray_supp w p hv
    rw [← hw,List.mem_toFinset,List.mem_ofFn]
    exact ⟨u,rfl⟩
  let σ : C(Δ 3,sp K) := ⟨fun p => ⟨ray w p, goes p⟩,(ray w).continuous.subtype_mk goes⟩
  have e : (val (sp K)).comp σ = ray w := rfl
  have edge (u : Fin 3) : (val (sp K)).comp (σ.comp (face u)) = ray (w ∘ u.succAbove) := by
    rw [← ContinuousMap.comp_assoc,e,ray,aff_face]; rfl
  have ij : [i,j].Pairwise (· < ·) := by simp at h ⊢; tauto
  have jk : [j,k].Pairwise (· < ·) := by simp at h ⊢; tauto
  change cp a b (realise K 2 (sx ℚ [i,j,k] rfl hk)) =
    cup (ofOrder K) (show 1+1=2 from rfl) (a.comp (realise K 1)) (b.comp (realise K 1)) _
  rw [on_face K _ _ hk h σ w hw e,cp_single,cup_triangle _ _ _ _ _ _ hk h,
    LinearMap.comp_apply,LinearMap.comp_apply,
    on_face K _ _ _ ij _ _ rfl (edge 2),on_face K _ _ _ jk _ _ rfl (edge 0)]

def iso (k : ℕ) : (chains ℚ K).H k ≃ₗ[ℚ] HAbs ℚ (sp K) k :=
  (bridge ℚ K k).symm.trans (Simplicial.partA_abs (R := ℚ) K k).choose

lemma pairing_eq {k : ℕ} {a : Co (sp K) (k+2)} (ha : Closed a) :
    pairing (chains ℚ K) (k+1) (Cx.ccl (restr K a ha)) =
      (evalH a ha).comp (iso K (k+1)).toLinearMap := by
  apply LinearMap.ext
  intro y
  obtain ⟨z,rfl⟩ := Cx.hcl_onto y
  have hz : (chains ℚ K).bd k z.val = 0 := z.property
  have hz' : z.val.val ∈ Arche.Lessons.Simplicial.Chains.Z ℚ K false (k+2) :=
    ⟨z.val.property,congrArg Subtype.val hz⟩
  have hy : realise K (k+1) z.val ∈ Z (all (Sing ℚ (sp K))) (within ℚ ∅) (k+2) := by
    refine ⟨trivial,?_⟩
    change bd ℚ (sp K) (k+1) (realise K (k+1) z.val) ∈ (within ℚ (∅ : Set (sp K))).S (k+1)
    rw [realise_bd,hz,map_zero]
    exact Submodule.zero_mem _
  have eq : iso K (k+1) (Cx.hcl z) = cls hy :=
    (Simplicial.partA_abs (R := ℚ) K (k+1)).choose_spec _ hz' _ hy (realise_val K (k+1) z.val)
  rw [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,eq]
  rfl

/-- Every degree-one class is represented on singular edges. -/
lemma lift_one (x : (chains ℚ K).HC 1) :
    ∃ a : Co (sp K) 2, ∃ ha : Closed a, Cx.ccl (restr K a ha) = x := by
  obtain ⟨a,ha,h⟩ := extendH ((pairing _ 1 x).comp (iso K 1).symm.toLinearMap)
  refine ⟨a,ha,pairing_inj _ 1 ?_⟩
  rw [pairing_eq K (k := 0) ha,h]
  exact LinearMap.ext fun y => congrArg (pairing _ 1 x) ((iso K 1).symm_apply_apply y)

/-- Detection of a product by its values on singular two-cycles. -/
lemma detect {a b : Co (sp K) 2} (ha : Closed a) (hb : Closed b) :
    prod (ofOrder K) (show 1+1=2 from rfl) (Cx.ccl (restr K a ha)) (Cx.ccl (restr K b hb)) = 0 ↔
    evalH (cp a b) (cp_closed ha hb) = 0 := by
  rw [← compare K ha hb,← (pairing_inj (chains ℚ K) 2).eq_iff,map_zero,
    pairing_eq K (k := 1) (cp_closed ha hb)]
  constructor
  · intro h
    refine LinearMap.ext fun y => ?_
    obtain ⟨x,rfl⟩ := (iso K 2).surjective y
    exact LinearMap.congr_fun h x
  · intro h
    rw [h,LinearMap.zero_comp]

lemma obstruction : ¬ Nonempty (sp torus ≃ₕ sp bouquet) := by
  rintro ⟨e⟩
  obtain ⟨x,y,hxy⟩ := Torus.torus_bouquet.2.1
  obtain ⟨a,ha,rfl⟩ := lift_one torus x
  obtain ⟨b,hb,rfl⟩ := lift_one torus y
  apply hxy (ofOrder torus)
  apply (detect torus ha hb).mpr
  apply LinearMap.ext
  intro z
  obtain ⟨w,rfl⟩ := (Homotopy.partB (R := ℚ) e.symm 2).surjective z
  rw [natural _ ha hb, (detect bouquet (pull_closed _ ha) (pull_closed _ hb)).mp
    (product_bouquet ℚ _ _ _)]
  rfl

theorem certificate : Groups.Claim ∧ (¬ Nonempty (sp torus ≃ₜ sp bouquet)) ∧
    ¬ Nonempty (sp torus ≃ₕ sp bouquet) :=
  ⟨Groups.homology,fun ⟨e⟩ => obstruction ⟨e.toHomotopyEquiv⟩,obstruction⟩

end Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners1.Wedge
