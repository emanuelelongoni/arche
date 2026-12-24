import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.CompleteLatticeIntervals

namespace Arche.Lessons.Homomorphisms.CorrespondenceRoutes
open Subgroup QuotientGroup
open scoped Pointwise
variable {G Q I : Type*} [Group G] [Group Q] (f : G →* Q)

theorem preimageTest (L : Subgroup Q) :
    ∃ P : Subgroup G, (P : Set G) = f ⁻¹' (L : Set Q) ∧ f.ker ≤ P ∧
      (∀ a ∈ P, a • (f.ker : Set G) ⊆ P) ∧ (L.Normal → P.Normal) := by
  -- s1
  let P : Subgroup G := {
    carrier := f ⁻¹' (L : Set Q)
    one_mem' := by change f 1 ∈ L; rw [map_one]; exact L.one_mem
    mul_mem' := fun {x y} hx hy => by change f (x*y) ∈ L; rw [map_mul]; exact L.mul_mem hx hy
    inv_mem' := fun {x} hx => by change f x⁻¹ ∈ L; rw [map_inv]; exact L.inv_mem hx }
  refine ⟨P,rfl,?_,?_,?_⟩
  -- s2
  · intro k hk
    change f k ∈ L
    rw [MonoidHom.mem_ker.mp hk]
    exact L.one_mem
  · rintro a ha _ ⟨k,hk,rfl⟩
    change f (a*k) ∈ L
    rw [map_mul,MonoidHom.mem_ker.mp hk,mul_one]
    exact ha
  -- s3
  · intro n
    constructor
    intro x hx g
    change f (g*x*g⁻¹) ∈ L
    rw [map_mul,map_mul,map_inv]
    exact n.conj_mem _ hx _

theorem push (A : Subgroup G) :
    ∃ D : Subgroup Q, (D : Set Q) = f '' (A : Set G) ∧ D ≤ f.range ∧
      (A.Normal → (D.subgroupOf f.range).Normal ∧ (Function.Surjective f → D.Normal)) := by
  -- s1
  let D : Subgroup Q := {
    carrier := f '' (A : Set G)
    one_mem' := ⟨1,A.one_mem,map_one f⟩
    mul_mem' := by rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩; exact ⟨_,A.mul_mem ha hb,map_mul f a b⟩
    inv_mem' := by rintro _ ⟨a,ha,rfl⟩; exact ⟨_,A.inv_mem ha,map_inv f a⟩ }
  refine ⟨D,rfl,fun _ ⟨a,_,e⟩ => ⟨a,e⟩,fun n => ?_⟩
  -- s2
  have conj : ∀ x ∈ D, ∀ y ∈ f.range, y*x*y⁻¹ ∈ D := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨g,rfl⟩
    exact ⟨_,n.conj_mem a ha g,by rw [map_mul,map_mul,map_inv]⟩
  -- s3
  exact ⟨⟨fun x hx y => conj x hx y y.property⟩,fun onto => ⟨fun x hx y => conj x hx y (onto y)⟩⟩

theorem fibers (X : Set G) (Y : Set Q) (A : Subgroup G) :
    f ⁻¹' (f '' X) = X * (f.ker : Set G) ∧ X * (f.ker : Set G) = (f.ker : Set G) * X ∧
    f '' (f ⁻¹' Y) = Y ∩ Set.range f ∧
    ((∃ Z : Set Q, (A : Set G) = f ⁻¹' Z) ↔ f.ker ≤ A) ∧
    (f.ker ≤ A ↔ A = (A.map f).comap f) ∧
    ((A.map f).comap f : Set G) = (A : Set G) * (f.ker : Set G) ∧
    (A.map f).comap f = A ⊔ f.ker := by
  -- s1
  have prod (S : Set G) : f ⁻¹' (f '' S) = S * (f.ker : Set G) := by
    ext x
    constructor
    · rintro ⟨a,ha,e⟩
      exact ⟨a,ha,a⁻¹*x,MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,e,inv_mul_cancel]),
        mul_inv_cancel_left _ _⟩
    · rintro ⟨a,ha,k,hk,rfl⟩
      exact ⟨a,ha,by rw [map_mul,MonoidHom.mem_ker.mp hk,mul_one]⟩
  refine ⟨prod X,?_,Set.image_preimage_eq_inter_range,?_⟩
  · ext x
    constructor
    · rintro ⟨a,ha,k,hk,rfl⟩
      exact ⟨_,(inferInstance : f.ker.Normal).conj_mem k hk a,a,ha,inv_mul_cancel_right _ _⟩
    · rintro ⟨k,hk,a,ha,rfl⟩
      exact ⟨a,ha,_,(inferInstance : f.ker.Normal).conj_mem k hk a⁻¹,by simp [mul_assoc]⟩
  -- s2 above is the set identity. s3
  have cycle : (∃ Z : Set Q, (A : Set G) = f ⁻¹' Z) → f.ker ≤ A := by
    rintro ⟨Z,h⟩ k hk
    have one : (1 : G) ∈ (A : Set G) := A.one_mem
    change k ∈ (A : Set G)
    rw [h,Set.mem_preimage] at one ⊢
    rwa [MonoidHom.mem_ker.mp hk,← map_one f]
  have fixed (h : f.ker ≤ A) : A = (A.map f).comap f := by
    apply SetLike.coe_injective
    rw [show ((A.map f).comap f : Set G) = _ from prod A]
    exact Set.Subset.antisymm (fun a ha => ⟨a,ha,1,f.ker.one_mem,mul_one _⟩)
      (by rintro _ ⟨a,ha,k,hk,rfl⟩; exact A.mul_mem ha (h hk))
  have back (h : A = (A.map f).comap f) : ∃ Z : Set Q, (A : Set G) = f ⁻¹' Z :=
    ⟨A.map f,congrArg SetLike.coe h⟩
  refine ⟨⟨cycle,back ∘ fixed⟩,⟨fixed,cycle ∘ back⟩,prod A,?_⟩
  -- s4
  apply le_antisymm
  · intro x hx
    change x ∈ f ⁻¹' (f '' (A : Set G)) at hx
    rw [prod] at hx
    obtain ⟨a,ha,k,hk,rfl⟩ := hx
    exact (A ⊔ f.ker).mul_mem ((show A ≤ A ⊔ f.ker from le_sup_left) ha) ((show f.ker ≤ A ⊔ f.ker from le_sup_right) hk)
  · exact sup_le (fun a ha => ⟨a,ha,rfl⟩)
      (fun k hk => ⟨1,A.one_mem,(map_one f).trans (MonoidHom.mem_ker.mp hk).symm⟩)

abbrev Above (N : Subgroup G) := Set.Ici N

local instance (N : Subgroup G) : CompleteLattice (Above N) where
  sInf S := ⟨sInf (Subtype.val '' S),show N ≤ _ from le_sInf fun _ ⟨x,_,e⟩ => e ▸ x.property⟩
  sSup S := ⟨N ⊔ sSup (Subtype.val '' S),show N ≤ _ from le_sup_left⟩
  isGLB_sInf _ := .of_image Subtype.coe_le_coe (isGLB_sInf _)
  isLUB_sSup S := by
    constructor
    · intro x hx
      change x.val ≤ N ⊔ sSup (Subtype.val '' S)
      exact le_sup_of_le_right (le_sSup ⟨x,hx,rfl⟩)
    · intro x hx
      change N ⊔ sSup (Subtype.val '' S) ≤ x.val
      refine sup_le x.property (sSup_le ?_)
      rintro _ ⟨y,hy,rfl⟩
      exact hx hy
  le_top := fun _ => le_top
  bot_le := fun x => x.property

theorem interval (N : Subgroup G) :
    (∀ F : I → Above N, (⨅ i, F i).val = ⨅ i, (F i).val) ∧
    (∀ [Nonempty I] (F : I → Above N), (⨆ i, F i).val = closure (⋃ i, ((F i).val : Set G))) ∧
    (⊤ : Above N).val = ⊤ ∧ (⊥ : Above N).val = N := by
  refine ⟨?_,?_,rfl,rfl⟩ -- s3: endpoints
  -- s1
  · intro F
    let D : Above N := ⟨⨅ i, (F i).val,show N ≤ _ from le_iInf fun i => (F i).property⟩
    exact le_antisymm (le_iInf fun i => show (⨅ i, F i) ≤ F i from iInf_le F i)
      (show D ≤ iInf F from le_iInf fun i => iInf_le (fun j => (F j).val) i)
  -- s2
  · intro ne F
    obtain ⟨i⟩ := ne
    let J : Above N := ⟨closure (⋃ j, ((F j).val : Set G)),by
      intro x hx
      exact Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨i,(F i).property hx⟩)⟩
    refine le_antisymm (show iSup F ≤ J from iSup_le fun j _ hx =>
      Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨j,hx⟩)) ((Subgroup.closure_le _).mpr ?_)
    intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    exact (show (F j).val ≤ (iSup F).val from le_iSup F j) hj

private theorem forward {P R : Type*} [PartialOrder P] [PartialOrder R]
    (e : P ≃o R) (S : Set P) (u : P) (hu : IsLUB S u) : IsLUB (e '' S) (e u) := by
  -- s1
  have ub (v : P) : v ∈ upperBounds S ↔ e v ∈ upperBounds (e '' S) :=
    ⟨fun h _ ⟨_,hx,eq⟩ => eq ▸ e.monotone (h hx),
      fun h x hx => e.le_iff_le.mp (h ⟨x,hx,rfl⟩)⟩
  -- s2
  refine ⟨(ub u).mp hu.1,?_⟩
  intro y hy
  obtain ⟨v,rfl⟩ := e.surjective y
  exact e.monotone (hu.2 ((ub v).mpr hy))

private theorem both {P R : Type*} [PartialOrder P] [PartialOrder R]
    (e : P ≃o R) (S : Set P) (u : P) : IsLUB S u ↔ IsLUB (e '' S) (e u) := by
  -- s3
  refine ⟨forward e S u,fun h => ?_⟩
  simpa [Set.image_image] using forward e.symm _ _ h

theorem bounds {P R : Type*} [PartialOrder P] [PartialOrder R] :
    (∀ (e : P ≃o R) S u, (IsLUB S u ↔ IsLUB (e '' S) (e u)) ∧
      (IsGLB S u ↔ IsGLB (e '' S) (e u))) ∧
    (∀ (N : Subgroup G) (e : Above N ≃o Subgroup Q),
      (∀ F : I → Above N, e (iInf F) = ⨅ i, e (F i)) ∧
      (∀ F : I → Above N, e (iSup F) = ⨆ i, e (F i)) ∧ e ⊥ = ⊥ ∧ e ⊤ = ⊤) := by
  -- s4
  refine ⟨fun e S u => ⟨both e S u,both e.dual S u⟩,?_⟩
  -- s5: interval identifies these operations with intersection and generated union.
  intro N e
  refine ⟨fun F => ?_,fun F => ?_,?_,?_⟩
  · have h : IsGLB (e '' Set.range F) (e (iInf F)) :=
      (both e.dual _ _).mp (isGLB_iInf (f := F))
    rw [← Set.range_comp] at h
    exact h.unique (isGLB_iInf (f := e ∘ F))
  · have h := forward e _ _ (isLUB_iSup (f := F))
    rw [← Set.range_comp] at h
    exact h.unique (isLUB_iSup (f := e ∘ F))
  · have h := forward e _ _ isLUB_empty
    rw [Set.image_empty] at h
    exact h.unique isLUB_empty
  · have h : IsGLB (e '' ∅) (e ⊤) := forward e.dual _ _ isLUB_empty
    rw [Set.image_empty] at h
    exact h.unique isGLB_empty

private theorem adj :
    (∀ A B, Subgroup.map f A ≤ B ↔ A ≤ B.comap f) ∧
    Monotone (Subgroup.map f) ∧ Monotone (Subgroup.comap f) ∧
    (∀ A : Subgroup G, A ≤ (A.map f).comap f) ∧ (∀ B : Subgroup Q, (B.comap f).map f ≤ B) := by
  -- s1
  have gc (A : Subgroup G) (B : Subgroup Q) : A.map f ≤ B ↔ A ≤ B.comap f := by
    constructor
    · exact fun h x hx => h ⟨x,hx,rfl⟩
    · rintro h _ ⟨x,hx,rfl⟩
      exact h hx
  -- s2
  have unit (A : Subgroup G) := (gc A (A.map f)).mp le_rfl
  have counit (B : Subgroup Q) := (gc (B.comap f) B).mpr le_rfl
  exact ⟨gc,fun _ _ h => (gc _ _).mpr (h.trans (unit _)),
    fun _ _ h => (gc _ _).mp ((counit _).trans h),unit,counit⟩

-- s3
private def induced (e : G ≃* Q) : Subgroup G ≃o Subgroup Q where
  toFun := Subgroup.map e.toMonoidHom
  invFun := Subgroup.comap e.toMonoidHom
  left_inv A := by
    ext x
    exact ⟨fun ⟨a,ha,h⟩ => (e.injective h) ▸ ha,fun h => ⟨x,h,rfl⟩⟩
  right_inv B := by
    ext y
    exact ⟨fun ⟨_,h,eq⟩ => eq ▸ h,fun h => ⟨e.symm y,show e (e.symm y) ∈ B by simpa,
      e.apply_symm_apply y⟩⟩
  map_rel_iff' {A B} := by
    refine ⟨?_,fun h => (adj e.toMonoidHom).2.1 h⟩
    intro h x hx
    obtain ⟨a,ha,eq⟩ := h (show e x ∈ A.map e.toMonoidHom from ⟨x,hx,rfl⟩)
    exact (e.injective eq) ▸ ha

theorem subgroupMaps :
    (∀ A B, Subgroup.map f A ≤ B ↔ A ≤ B.comap f) ∧
    Monotone (Subgroup.map f) ∧ Monotone (Subgroup.comap f) ∧
    (∀ A : Subgroup G, A ≤ (A.map f).comap f) ∧ (∀ B : Subgroup Q, (B.comap f).map f ≤ B) ∧
    (∀ e : G ≃* Q, ∃ E : Subgroup G ≃o Subgroup Q, (∀ A, E A = A.map e.toMonoidHom) ∧
      ∀ B, E.symm B = B.comap e.toMonoidHom ∧ E.symm B = B.map e.symm.toMonoidHom) ∧
    (∃ T : MulAut G → Subgroup G ≃o Subgroup G, (∀ a A, T a A = A.map a.toMonoidHom) ∧
      (∀ a b A, T (a*b) A = T a (T b A)) ∧ (∀ A, T 1 A = A) ∧
      ∀ g A, (T (MulAut.conj g) A : Set G) = (fun x => g*x*g⁻¹) '' (A : Set G)) := by
  obtain ⟨a,b,c,d,h⟩ := adj f
  refine ⟨a,b,c,d,h,fun e => ⟨induced e,fun _ => rfl,fun B => ⟨rfl,?_⟩⟩,?_⟩
  · ext x
    change e x ∈ B ↔ _
    exact ⟨fun hx => ⟨e x,hx,e.symm_apply_apply x⟩,by
      rintro ⟨y,hy,rfl⟩
      exact (e.apply_symm_apply y).symm ▸ hy⟩
  -- s4
  · refine ⟨fun a => induced a,fun _ _ => rfl,fun a b A => ?_,fun A => ?_,fun _ _ => rfl⟩
    · exact (Subgroup.map_map A a.toMonoidHom b.toMonoidHom).symm
    · exact Subgroup.map_id A

private theorem sat (A : Subgroup G) (h : f.ker ≤ A) : (A.map f).comap f = A :=
  ((fibers f ∅ ∅ A).2.2.2.2.1.mp h).symm

private theorem ontoImage (s : Function.Surjective f) (B : Subgroup Q) :
    (B.comap f).map f = B := by
  apply SetLike.coe_injective
  change f '' (f ⁻¹' (B : Set Q)) = B
  rw [Set.image_preimage_eq_inter_range,Set.range_eq_univ.mpr s,Set.inter_univ]

-- s1–s4
private def formulasIso (s : Function.Surjective f) : Above f.ker ≃o Subgroup Q where
  toFun A := A.val.map f
  invFun B := ⟨B.comap f,show f.ker ≤ _ from fun k hk => by
    change f k ∈ B
    rw [MonoidHom.mem_ker.mp hk]
    exact B.one_mem⟩
  left_inv A := Subtype.ext (sat f _ A.property)
  right_inv := ontoImage f s
  map_rel_iff' {A B} := by
    change A.val.map f ≤ B.val.map f ↔ A.val ≤ B.val
    rw [(adj f).1,sat f _ B.property]

-- Coset criterion, in either ambient group.
private theorem cosets (s : Function.Surjective f) (A : Subgroup G) (B : Subgroup Q)
    (h : B.comap f = A) :
    ∃ E : G ⧸ A ≃ Q ⧸ B, ∀ x : G, E x = (f x : Q ⧸ B) := by
  have eq (x y : G) : (x : G ⧸ A) = y ↔ (f x : Q ⧸ B) = f y := by
    rw [QuotientGroup.eq,QuotientGroup.eq,← map_inv,← map_mul,← h]
    rfl
  let F : G ⧸ A → Q ⧸ B := Quotient.lift (fun x => (f x : Q ⧸ B))
    (fun x y p => (eq x y).mp (Quotient.sound p))
  refine ⟨Equiv.ofBijective F ⟨?_,?_⟩,fun _ => rfl⟩
  · exact fun x y => Quotient.inductionOn₂ x y fun a b => (eq a b).mpr
  · exact fun z => Quotient.inductionOn z fun y => by
      obtain ⟨x,rfl⟩ := s y
      exact ⟨x,rfl⟩

-- Third isomorphism by successive projections when f is a restricted
-- quotient map. In general this is the first isomorphism for the composite.
private theorem first (s : Function.Surjective f) (A : Subgroup G) (B : Subgroup Q)
    [A.Normal] [B.Normal] (h : B.comap f = A) :
    ∃ E : G ⧸ A ≃* Q ⧸ B, ∀ x : G, E x = (f x : Q ⧸ B) := by
  let c := (mk' B).comp f
  have k : c.ker = A := by
    rw [← h]
    exact Subgroup.ext fun x => QuotientGroup.eq_one_iff (f x)
  refine ⟨(quotientMulEquivOfEq k.symm).trans
    (quotientKerEquivOfSurjective c ((mk'_surjective B).comp s)),fun x => ?_⟩
  simp only [MulEquiv.trans_apply,quotientMulEquivOfEq_mk]
  rfl

def Relative (A : Subgroup G) (B : Subgroup Q) : Prop :=
  (∃ E : G ⧸ A ≃ Q ⧸ B, ∀ x : G, E x = (f x : Q ⧸ B)) ∧
  (A.Normal ↔ B.Normal) ∧
  (∀ [A.Normal] [B.Normal], ∃ E : G ⧸ A ≃* Q ⧸ B, ∀ x : G, E x = (f x : Q ⧸ B))

private theorem relative (s : Function.Surjective f) (A : Subgroup G) (B : Subgroup Q)
    (h : B.comap f = A) : Relative f A B := by
  -- s7, s8 (projection s4, s5)
  have im : A.map f = B := h ▸ ontoImage f s B
  exact ⟨cosets f s A B h,⟨fun n => im ▸ n.map f s,fun n => h ▸ n.comap f⟩,
    first f s A B h⟩

def Pairs (N : Subgroup G) : Prop :=
  ∀ H K : Subgroup G, N ≤ H → H ≤ K →
    Relative (f.subgroupMap K) (H.subgroupOf K) ((H.map f).subgroupOf (K.map f))

private theorem restrictPairs (N : Subgroup G)
    (round : ∀ H : Subgroup G, N ≤ H → (H.map f).comap f = H) : Pairs f N := by
  intro H K h _
  apply relative _ (f.subgroupMap_surjective K)
  exact congrArg (fun D : Subgroup G => D.subgroupOf K) (round H h)

private theorem ratio (H K : Subgroup G) [Finite K] (h : H ≤ K) :
    H.relIndex K = Nat.card K / Nat.card H := by
  change (H.subgroupOf K).index = _
  rw [Subgroup.index_eq_card_div,Nat.card_congr (subgroupOfEquivOfLe h).toEquiv]

def LatticePart (N : Subgroup G) (ι : Type*) : Prop :=
  ∃ e : Above N ≃o Subgroup Q, (∀ A, e A = A.val.map f) ∧
    (∀ B, (e.symm B).val = B.comap f) ∧
    (∀ A B, A < B ↔ e A < e B) ∧
    (∀ F : ι → Above N, e (iInf F) = ⨅ i, e (F i)) ∧
    (∀ F : ι → Above N, e (iSup F) = ⨆ i, e (F i)) ∧
    (∀ F : ι → Above N, (⨅ i, (F i).val).map f = ⨅ i, (F i).val.map f) ∧
    (∀ [Nonempty ι] (F : ι → Above N), (closure (⋃ i, ((F i).val : Set G))).map f =
      closure (⋃ i, ((F i).val.map f : Set Q)))

-- The last two clauses above: read the bounds as intersections and generated subgroups.
private theorem concrete (N : Subgroup G) (ι : Type*) (e : Above N ≃o Subgroup Q)
    (a : ∀ A, e A = A.val.map f) (m : ∀ F : ι → Above N, e (iInf F) = ⨅ i, e (F i))
    (j : ∀ F : ι → Above N, e (iSup F) = ⨆ i, e (F i)) :
    (∀ F : ι → Above N, (⨅ i, (F i).val).map f = ⨅ i, (F i).val.map f) ∧
    (∀ [Nonempty ι] (F : ι → Above N), (closure (⋃ i, ((F i).val : Set G))).map f =
      closure (⋃ i, ((F i).val.map f : Set Q))) := by
  constructor
  · intro F
    have h := m F
    rw [a,(interval N).1] at h
    simpa only [a] using h
  · intro _ F
    have h := j F
    rw [a,(interval N).2.1,Subgroup.iSup_eq_closure] at h
    simpa only [a] using h

private theorem latticePart (N : Subgroup G) (ι : Type*) (e : Above N ≃o Subgroup Q)
    (a : ∀ A, e A = A.val.map f) (b : ∀ B, (e.symm B).val = B.comap f) :
    LatticePart f N ι := by
  -- s5–s6, or transport s4
  have t := (bounds (I := ι) (P := ℕ) (R := ℕ)).2 N e
  refine ⟨e,a,b,fun A B => ?_,t.1,t.2.1,concrete f N ι e a t.1 t.2.1⟩
  rw [lt_iff_le_and_ne,lt_iff_le_and_ne]
  exact and_congr e.le_iff_le.symm (not_congr e.injective.eq_iff.symm)

def Special (N : Subgroup G) : Prop :=
  (∀ H : Subgroup G, N ≤ H →
    Nonempty ((H ⧸ N.subgroupOf H) ≃ (H.map f)) ∧
    (Finite H → Nat.card (H.map f) = Nat.card H / Nat.card N) ∧
    (H.Normal ↔ (H.map f).Normal)) ∧
  (∀ B : Subgroup Q, B.Normal → (B.comap f).Normal ∧ (B.comap f).map f = B)

private theorem normTop {X : Type*} [Group X] (A : Subgroup X) :
      (A.subgroupOf ⊤).Normal ↔ A.Normal := by
    rw [normal_subgroupOf_iff le_top]
    exact ⟨fun c => ⟨fun a ha g => c a g ha trivial⟩,fun n a g ha _ => n.conj_mem a ha g⟩

private theorem special (s : Function.Surjective f) (N : Subgroup G) (k : f.ker = N)
    (p : Pairs f N) : Special f N := by
  -- s9 or transport s7
  refine ⟨fun H h => ?_,fun B n => ⟨n.comap f,ontoImage f s B⟩⟩
  have triv : (N.map f).subgroupOf (H.map f) = ⊥ := by
    rw [← k,Subgroup.map_ker_self,bot_subgroupOf]
  obtain ⟨e,_⟩ := (p N H le_rfl h).1
  rw [triv] at e
  let size := e.trans quotientBot.toEquiv
  refine ⟨⟨size⟩,fun fin => (Nat.card_congr size).symm.trans (ratio N H h),?_⟩
  have t := (p H ⊤ h le_top).2.1
  rwa [map_top_of_surjective f s,normTop,normTop] at t

theorem formulas (s : Function.Surjective f) (ι : Type*) :
    LatticePart f f.ker ι ∧ Pairs f f.ker ∧ Special f f.ker := by
  have p := restrictPairs f _ (sat f)
  exact ⟨latticePart f _ ι (formulasIso f s) (fun _ => rfl) (fun _ => rfl),
    p,special f s _ rfl p⟩

variable (N : Subgroup G) [N.Normal]

theorem projection (ι : Type*) :
    LatticePart (mk' N) N ι ∧
    (∀ B : Subgroup (G ⧸ N), ∀ x : G, x ∈ B.comap (mk' N) ↔
      ∃ a : G, mk' N a ∈ B ∧ a⁻¹*x ∈ N) ∧
    Pairs (mk' N) N ∧ Special (mk' N) N ∧
    (Finite G → ∀ H K : Subgroup G, N ≤ H → H ≤ K →
      Nat.card (H.map (mk' N)) = Nat.card H / Nat.card N ∧
      H.relIndex K = Nat.card K / Nat.card H ∧
      H.relIndex K = (Nat.card K / Nat.card N) / (Nat.card H / Nat.card N) ∧
      H.relIndex K = (H.map (mk' N)).relIndex (K.map (mk' N))) := by
  -- s1–s3
  have l := (formulas (mk' N) (mk'_surjective N) ι).1
  rw [ker_mk'] at l
  have p := restrictPairs (mk' N) N (fun H h => sat _ _ (by rwa [ker_mk']))
  have sp := special _ (mk'_surjective N) N (ker_mk' N) p
  refine ⟨l,?_,p,sp,?_⟩
  · intro B x
    exact ⟨fun h => ⟨x,h,by simp⟩,fun ⟨a,ha,h⟩ =>
      show mk' N x ∈ B from (show mk' N a = mk' N x from QuotientGroup.eq.mpr h) ▸ ha⟩
  -- s4; s5 is the relative third isomorphism in p
  intro fin H K h i
  have size (D : Subgroup G) (d : N ≤ D) :=
    (sp.1 D d).2.1 inferInstance
  obtain ⟨e,_⟩ := (p H K h i).1
  have ind : H.relIndex K = (H.map (mk' N)).relIndex (K.map (mk' N)) := Nat.card_congr e
  refine ⟨size H h,ratio _ _ i,ind.trans ?_,ind⟩
  rw [ratio _ _ (map_mono i),size K (h.trans i),size H h]

-- Quotient correspondence independently of the surjection formulas.
private theorem recover (H : Subgroup G) (h : N ≤ H) :
    (H.map (mk' N)).comap (mk' N) = H := by
  ext x
  constructor
  · rintro ⟨a,ha,e⟩
    have d : a⁻¹*x ∈ N := QuotientGroup.eq.mp e
    simpa using H.mul_mem ha (h d)
  · exact fun hx => ⟨x,hx,rfl⟩

def pull (B : Subgroup (G ⧸ N)) : Above N :=
  ⟨B.comap (mk' N),show N ≤ _ by
    have h := (mk' N).ker_le_comap B
    rwa [ker_mk'] at h⟩

private def quotientOrder : Above N ≃o Subgroup (G ⧸ N) where
  toFun A := A.val.map (mk' N)
  invFun := pull N
  left_inv A := Subtype.ext (recover N _ A.property)
  right_inv := ontoImage _ (mk'_surjective N)
  map_rel_iff' {A B} := by
    change A.val.map (mk' N) ≤ B.val.map (mk' N) ↔ A.val ≤ B.val
    rw [(adj _).1,recover N _ B.property]

theorem transport (s : Function.Surjective f) (ι : Type*) :
    LatticePart f f.ker ι ∧ Pairs f f.ker ∧ Special f f.ker := by
  -- s1–s3
  let q := mk' f.ker
  let e := quotientKerEquivOfSurjective f s
  have act (H : Subgroup G) : (H.map q).map e.toMonoidHom = H.map f := by
    rw [Subgroup.map_map]
    rfl
  let t := (quotientOrder f.ker).trans (induced e)
  -- s4
  refine ⟨latticePart f _ ι t (fun A => act A.val) (fun _ => rfl),?_⟩
  suffices p : Pairs f f.ker from ⟨p,special f s _ rfl p⟩ -- s7
  intro H K h i
  -- s5
  let b := (e.subgroupMap (K.map q)).trans (MulEquiv.subgroupCongr (act K))
  let A := (H.map q).subgroupOf (K.map q)
  let B := (H.map f).subgroupOf (K.map f)
  have pre : B.comap b.toMonoidHom = A := by
    ext x
    change e x.val ∈ H.map f ↔ x.val ∈ H.map q
    rw [← act H]
    exact ⟨fun ⟨y,hy,eq⟩ => (e.injective eq) ▸ hy,fun hx => ⟨_,hx,rfl⟩⟩
  have r := restrictPairs q _ (recover f.ker) H K h i
  obtain ⟨u,hu⟩ := r.1
  obtain ⟨v,hv⟩ := cosets b.toMonoidHom b.surjective A B pre
  refine ⟨⟨u.trans v,fun x => (congrArg v (hu x)).trans (hv _)⟩,r.2.1.trans ?_,?_⟩
  -- s6
  · have im : A.map b.toMonoidHom = B := pre ▸ ontoImage _ b.surjective B
    have rev : B.map b.symm.toMonoidHom = A := by
      exact (Subgroup.map_equiv_eq_comap_symm b.symm B).trans pre
    change A.Normal ↔ B.Normal
    exact ⟨fun n => im ▸ n.map b.toMonoidHom b.surjective,
      fun n => rev ▸ n.map b.symm.toMonoidHom b.symm.surjective⟩
  · intro hn bn
    let _ : A.Normal := r.2.1.mp hn
    obtain ⟨U,hU⟩ := r.2.2
    obtain ⟨V,hV⟩ := first b.toMonoidHom b.surjective A B pre
    exact ⟨U.trans V,fun x => (congrArg V (hU x)).trans (hV _)⟩

-- Map words forward, and lift each letter to lift a word.
private theorem words (S : Set G) : (closure S).map f = closure (f '' S) := by
  apply le_antisymm
  · rintro _ ⟨a,ha,rfl⟩
    induction ha using Subgroup.closure_induction with
    | mem x hx => exact Subgroup.subset_closure ⟨_,hx,rfl⟩
    | one => rw [map_one]; exact one_mem _
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    | inv x _ hx => rw [map_inv]; exact inv_mem hx
  · intro y hy
    induction hy using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a,ha,rfl⟩ := hx
      exact ⟨_,Subgroup.subset_closure ha,rfl⟩
    | one => exact ⟨1,one_mem _,map_one f⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a,ha,rfl⟩ := hx
      obtain ⟨b,hb,rfl⟩ := hy
      exact ⟨_,mul_mem ha hb,map_mul f a b⟩
    | inv x _ hx =>
      obtain ⟨a,ha,rfl⟩ := hx
      exact ⟨_,inv_mem ha,map_inv f a⟩

theorem direct (ι : Type*) :
    LatticePart (mk' N) N ι ∧
    (∀ F : ι → Subgroup (G ⧸ N), pull N (iInf F) = ⨅ i, pull N (F i)) ∧
    (∀ F : ι → Subgroup (G ⧸ N), pull N (iSup F) = ⨆ i, pull N (F i)) := by
  let e := quotientOrder N
  -- s1: universal membership also covers the empty family
  have meet (F : ι → Subgroup (G ⧸ N)) : pull N (iInf F) = ⨅ i, pull N (F i) := by
    apply Subtype.ext
    rw [(interval N).1]
    ext x
    change mk' N x ∈ iInf F ↔ _
    rw [mem_iInf,mem_iInf]
    rfl
  -- s2
  have join (F : ι → Subgroup (G ⧸ N)) : pull N (iSup F) = ⨆ i, pull N (F i) := by
    cases isEmpty_or_nonempty ι with
    | inl empty =>
      rw [iSup_of_empty,iSup_of_empty]
      apply Subtype.ext
      exact ker_mk' N
    | inr ne =>
      let J := ⨆ i, pull N (F i)
      have im : J.val.map (mk' N) = iSup F := by
        unfold J
        rw [(interval N).2.1,words,Subgroup.iSup_eq_closure,Set.image_iUnion]
        congr 1
        exact congrArg Set.iUnion (funext fun i =>
          congrArg SetLike.coe (ontoImage _ (mk'_surjective N) (F i)))
      rw [← im]
      exact Subtype.ext (recover N _ J.property)
  -- s3: apply the inverse to compare the two sides
  have meets (F : ι → Above N) : e (iInf F) = ⨅ i, e (F i) := by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    exact (by simpa only [e.symm_apply_apply] using
      (show e.symm (⨅ i, e (F i)) = ⨅ i, e.symm (e (F i)) from meet _).symm)
  have joins (F : ι → Above N) : e (iSup F) = ⨆ i, e (F i) := by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    exact (by simpa only [e.symm_apply_apply] using
      (show e.symm (⨆ i, e (F i)) = ⨆ i, e.symm (e (F i)) from join _).symm)
  exact ⟨⟨e,fun _ => rfl,fun _ => rfl,fun _ _ => e.lt_iff_lt.symm,meets,joins,
    concrete _ N ι e (fun _ => rfl) meets joins⟩,meet,join⟩

private theorem conjEq (A : Subgroup G) (n : A.Normal) (g : G) :
    A.map (MulAut.conj g).toMonoidHom = A := by
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact n.conj_mem a ha g
  · intro hx
    exact ⟨_,n.conj_mem x hx g⁻¹,by
      change g * (g⁻¹*x*(g⁻¹)⁻¹) * g⁻¹ = x
      simp [mul_assoc]⟩

theorem allBounds (ι : Type*) :
    (∀ F : ι → Above N, (iInf F).val = ⨅ i, (F i).val) ∧
    (∀ [Nonempty ι] (F : ι → Above N), (iSup F).val = closure (⋃ i, ((F i).val : Set G))) ∧
    (⊤ : Above N).val = ⊤ ∧ (⊥ : Above N).val = N ∧
    LatticePart (mk' N) N ι ∧
    ∀ H : Subgroup G, N ≤ H →
      (∃ E : G ⧸ H ≃ (G ⧸ N) ⧸ H.map (mk' N), ∀ x : G, E x = (mk' N x : (G ⧸ N) ⧸ H.map (mk' N))) ∧
      (H.Normal ↔ (H.map (mk' N)).Normal) := by
  -- s1, s2
  obtain ⟨a,b,c,d⟩ := interval (I := ι) N
  refine ⟨a,b,c,d,latticePart _ N ι (quotientOrder N) (fun _ => rfl) (fun _ => rfl),?_⟩
  -- s3
  intro H h
  let q := mk' N
  refine ⟨cosets _ (mk'_surjective N) _ _ (recover N H h),?_⟩
  have act (g : G) : (H.map (MulAut.conj g).toMonoidHom).map q =
      (H.map q).map (MulAut.conj (q g)).toMonoidHom := by
    rw [Subgroup.map_map,Subgroup.map_map]
    rfl
  constructor
  · intro n
    constructor
    intro x hx y
    obtain ⟨g,rfl⟩ := mk'_surjective N y
    have eq := act g
    rw [conjEq H n] at eq
    exact (show (H.map q).map (MulAut.conj (q g)).toMonoidHom ≤ H.map q from eq.ge) ⟨x,hx,rfl⟩
  · intro n
    constructor
    intro x hx g
    let D := H.map (MulAut.conj g).toMonoidHom
    have sub : N ≤ D := (conjEq N inferInstance g).ge.trans (map_mono h)
    have im : D.map q = H.map q := (act g).trans (conjEq _ n _)
    have eq : D = H := (recover N D sub).symm.trans
      ((congrArg (Subgroup.comap q) im).trans (recover N H h))
    exact eq.le (show g*x*g⁻¹ ∈ D from ⟨x,hx,rfl⟩)

end Arche.Lessons.Homomorphisms.CorrespondenceRoutes
