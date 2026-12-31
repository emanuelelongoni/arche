import Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Centres
import Arche.Lessons.Astra.GrpCrystalPatterns1.Folding

/-! Glide axes and the finite subgroups of GL₂(ℤ) up to conjugacy. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Thirteen
open Set
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared
open Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Shared
open Catalogue Marks

section MatrixBase


abbrev GL2 := Matrix.GeneralLinearGroup (Fin 2) ℤ
abbrev Z := Fin 2 → ℤ
abbrev V := Fin 2 → ℝ

def onZ : GL2 ≃* (Z ≃ₗ[ℤ] Z) :=
  Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ Z)

def onR : GL2 →* (V ≃ₗ[ℝ] V) :=
  ((Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ V)).toMonoidHom).comp
      (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ))

def embed : Z →+ V where
  toFun v i := (v i : ℝ)
  map_zero' := by ext; simp
  map_add' v w := by ext; simp

def ints : AddSubgroup V := embed.range

lemma embed_apply (v : Z) (i : Fin 2) : embed v i = (v i : ℝ) := rfl
lemma embed_inj : Function.Injective embed := by
  intro v w h
  funext i
  exact_mod_cast (show (v i:ℝ) = w i from congrFun h i)

lemma embed_basis (i : Fin 2) : embed (Pi.single i 1) = Pi.single i 1 := by
  ext j
  simp [embed_apply,Pi.single_apply,apply_ite]

lemma onR_mulVec (g : GL2) (x : V) :
    onR g x = Matrix.mulVec (g.val.map (Int.castRingHom ℝ)) x := rfl

lemma onR_embed (g : GL2) (v : Z) : onR g (embed v) = embed (onZ g v) := by
  change _ = embed (g.val.mulVec v)
  rw [onR_mulVec]
  ext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,embed_apply]

lemma faithful : Function.Injective onR := by
  intro g h e
  apply onZ.injective
  ext1 v
  apply embed_inj
  rw [← onR_embed,← onR_embed,e]

lemma preserves_ints (g : GL2) {v : V} (h : v ∈ ints) : onR g v ∈ ints := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨_,(onR_embed _ _).symm⟩

lemma product (g h : GL2) (v : V) : onR (g*h) v = onR g (onR h v) := by
  rw [map_mul]; rfl

lemma inv_apply (g : GL2) (v : V) : onR g⁻¹ (onR g v) = v := by
  rw [← product,inv_mul_cancel,map_one]; rfl

lemma apply_inv (g : GL2) (v : V) : onR g (onR g⁻¹ v) = v := by
  rw [← product,mul_inv_cancel,map_one]; rfl

/-- An invertible real linear map is integral unimodular exactly when
it carries the integer lattice onto itself. -/
theorem integral (T : V ≃ₗ[ℝ] V) (w : ∀ x, T x ∈ ints ↔ x ∈ ints) :
    ∃ U : GL2, onR U = T := by
  have im (v : Z) : ∃ z, embed z = T (embed v) := (w _).mpr ⟨v,rfl⟩
  choose f hf using im
  let l : Z →+ Z :=
    { toFun := f
      map_zero' := embed_inj (by simp [hf])
      map_add' a b := embed_inj (by simp only [hf,map_add]) }
  have bij : Function.Bijective l := by
    refine ⟨fun a b e => embed_inj (T.injective ?_),fun y => ?_⟩
    · rw [← hf,← hf,show f a = f b from e]
    · have h : T.symm (embed y) ∈ ints := (w _).mp (by rw [T.apply_symm_apply]; exact ⟨y,rfl⟩)
      obtain ⟨x,hx⟩ := h
      exact ⟨x,embed_inj (show embed (f x) = embed y by rw [hf,hx,T.apply_symm_apply])⟩
  let E : Z ≃ₗ[ℤ] Z := (AddEquiv.ofBijective l bij).toIntLinearEquiv
  refine ⟨onZ.symm E,LinearEquiv.toLinearMap_injective ((Pi.basisFun ℝ (Fin 2)).ext ?_)⟩
  intro i
  change onR (onZ.symm E) _ = T _
  rw [Pi.basisFun_apply,← embed_basis,onR_embed,onZ.apply_symm_apply]
  exact hf _
variable {Γ Δ : Group2} {G H : Subgroup GL2} {g h U : GL2} {F : V ≃ₗ[ℝ] ℂ}

def Conjugate (G H : Subgroup GL2) : Prop :=
  ∃ U : GL2, ∀ g, g ∈ G ↔ U*g*U⁻¹ ∈ H

/-- As actual permutations of the real plane, with integral shifts. -/
def Maps (G : Subgroup GL2) : Subgroup (Equiv.Perm V) where
  carrier := {f | ∃ g ∈ G, ∃ v ∈ ints, ∀ x, f x = v + onR g x}
  one_mem' := ⟨1,one_mem _,0,zero_mem _,fun x => by rw [map_one,zero_add]; rfl⟩
  mul_mem' {f j} e t := by
    obtain ⟨g,mg,v,mv,a⟩ := e
    obtain ⟨h,mh,w,mw,b⟩ := t
    refine ⟨g*h,mul_mem mg mh,_,add_mem mv (preserves_ints g mw),fun x => ?_⟩
    change f (j x) = _
    rw [a,b,map_add,product,add_assoc]
  inv_mem' {f} e := by
    obtain ⟨g,mg,v,mv,a⟩ := e
    refine ⟨g⁻¹,inv_mem mg,_,neg_mem (preserves_ints g⁻¹ mv),fun x => ?_⟩
    apply f.injective
    rw [show f (f⁻¹ x) = x from f.apply_symm_apply x,a,map_add,map_neg,apply_inv,apply_inv,add_neg_cancel_left]

lemma Conjugate.refl (G : Subgroup GL2) : Conjugate G G :=
  ⟨1,by simp⟩

lemma Conjugate.inv {U : GL2} (p : ∀ g, g ∈ G ↔ U*g*U⁻¹ ∈ H) (h : GL2) :
    h ∈ H ↔ U⁻¹*h*(U⁻¹)⁻¹ ∈ G := by
  rw [p,show U*(U⁻¹*h*(U⁻¹)⁻¹)*U⁻¹ = h by group]

lemma Conjugate.symm (p : Conjugate G H) : Conjugate H G :=
  p.elim fun U u => ⟨U⁻¹,Conjugate.inv u⟩

lemma Conjugate.trans {K : Subgroup GL2} (p : Conjugate G H) (q : Conjugate H K) :
    Conjugate G K := by
  obtain ⟨U,u⟩ := p
  obtain ⟨W,w⟩ := q
  exact ⟨W*U,fun g => by rw [u,w,show W*(U*g*U⁻¹)*W⁻¹ = W*U*g*(W*U)⁻¹ by group]⟩

lemma mapped {B C : Type} [Group B] [Group C] {S : Subgroup B} {D : Subgroup C}
    (l : B ≃* C) (a : ∀ b ∈ S, l b ∈ D) (b : ∀ c ∈ D, l.symm c ∈ S) :
    S.map l.toMonoidHom = D := by
  ext c
  constructor
  · rintro ⟨v,m,rfl⟩; exact a v m
  · exact fun m => ⟨_,b c m,l.apply_symm_apply c⟩

lemma maps_mono (p : ∀ g, g ∈ G ↔ U*g*U⁻¹ ∈ H)
    (f : Equiv.Perm V) (m : f ∈ Maps G) :
    (onR U).toEquiv.permCongrHom f ∈ Maps H := by
  obtain ⟨g,mg,v,mv,e⟩ := m
  refine ⟨_,(p _).mp mg,_,preserves_ints U mv,fun x => ?_⟩
  change onR U (f ((onR U).symm x)) = _
  rw [e,map_add,product,product,map_inv]
  rfl

theorem maps_iso (p : Conjugate G H) : Nonempty (Maps G ≃* Maps H) := by
  obtain ⟨U,w⟩ := p
  let l := (onR U).toEquiv.permCongrHom
  have eq : (Maps G).map l.toMonoidHom = Maps H := by
    refine mapped l (maps_mono w) (fun f m => ?_)
    have d := maps_mono (Conjugate.inv w) f m
    rw [map_inv] at d
    exact d
  rw [← eq]
  exact ⟨l.subgroupMap _⟩

def Through (Γ : Group2) (z : ℂ) :=
  ∀ A ∈ pointGroup Γ, ∃ y ∈ Γ, lin y = A ∧ y z = z

def Common (Γ : Group2) := ∃ z, Through Γ z

def Matches (F : V ≃ₗ[ℝ] ℂ) (A : Orth) (g : GL2) :=
  ∀ x, A (F x) = F (onR g x)

structure Realizes (G : Subgroup GL2) (Γ : Group2) (F : V ≃ₗ[ℝ] ℂ) (z : ℂ) : Prop where
  lat : ∀ v, F v ∈ lattice Γ ↔ v ∈ ints
  there : ∀ g ∈ G, ∃ A ∈ pointGroup Γ, Matches F A g
  back : ∀ A ∈ pointGroup Γ, ∃ g ∈ G, Matches F A g
  through : Through Γ z

def perm : Motion →* Equiv.Perm ℂ where
  toFun g := g.toEquiv
  map_mul' _ _ := rfl
  map_one' := rfl

lemma perm_inj : Function.Injective perm := by
  intro g h e
  ext1 z
  exact DFunLike.congr_fun e z

variable {z : ℂ}

theorem realizes_iso (e : Realizes G Γ F z) : Nonempty (Maps G ≃* Γ) := by
  let T := F.toEquiv.trans (Equiv.addLeft z)
  have tx (x : V) : T x = z + F x := rfl
  have eq : (Maps G).map T.permCongrHom.toMonoidHom = Γ.map perm := by
    refine mapped T.permCongrHom (fun f mf => ?_) (fun j mj => ?_)
    · obtain ⟨g,mg,w,mw,hf⟩ := mf
      obtain ⟨A,mA,u⟩ := e.there g mg
      obtain ⟨y,my,ly,fy⟩ := e.through A mA
      refine ⟨_,mul_mem (mem_lattice.mp ((e.lat w).mpr mw)) my,?_⟩
      ext1 b
      obtain ⟨x,rfl⟩ := T.surjective b
      change (tr (F w) * y) (T x) = T (f (T.symm (T x)))
      have d := Count.sub_map y (z+F x) z
      rw [fy,ly,add_sub_cancel_left,u] at d
      rw [T.symm_apply_apply,hf,tx,tx,Count.mul_app',tr_apply,sub_eq_iff_eq_add.mp d,map_add]
      abel
    · obtain ⟨y,my,rfl⟩ := mj
      obtain ⟨g,mg,u⟩ := e.back (lin y) ⟨y,my,rfl⟩
      obtain ⟨j,mj,lj,fj⟩ := e.through (lin y) ⟨y,my,rfl⟩
      obtain ⟨v,mv,d⟩ := (fibre mj lj.symm).mp my
      obtain ⟨w,rfl⟩ := F.surjective v
      refine ⟨g,mg,w,(e.lat w).mp mv,fun x => ?_⟩
      change T.symm (y (T x)) = _
      apply T.injective
      have q := Count.sub_map y (z+F x) z
      rw [add_sub_cancel_left,u] at q
      rw [T.apply_symm_apply,tx,tx,sub_eq_iff_eq_add.mp q,d,Count.mul_app',tr_apply,fj,map_add]
      abel
  have i : Nonempty (Maps G ≃* Γ.map perm) := by
    rw [← eq]; exact ⟨T.permCongrHom.subgroupMap _⟩
  exact i.map fun u => u.trans (Γ.equivMapOfInjective perm perm_inj).symm

lemma conjugated {W : V ≃ₗ[ℝ] ℂ} {s : ℂ} (e : Realizes G Γ F z) (d : Realizes H Δ W s)
    {φ : Γ ≃* Δ} (E : Linear.Extension φ)
    (u : ∀ x, W (onR U x) = E.F (F x)) (g : GL2) :
    g ∈ G ↔ U*g*U⁻¹ ∈ H := by
  constructor
  · intro mg
    obtain ⟨A,⟨a,ma,rfl⟩,v⟩ := e.there g mg
    let j : Γ := ⟨a,ma⟩
    obtain ⟨k,mk,w⟩ := d.back (lin (φ j:Motion)) ⟨_,(φ j).2,rfl⟩
    suffices k = U*g*U⁻¹ from this ▸ mk
    apply faithful
    ext1 x
    obtain ⟨y,rfl⟩ := (onR U).surjective x
    apply W.injective
    rw [← w,u,← E.acts,show lin (j:Motion) = lin a from rfl,v,product,product,inv_apply,u]
  · intro mg
    obtain ⟨B,⟨b,mb,rfl⟩,w⟩ := d.there _ mg
    obtain ⟨j,hj⟩ := φ.surjective ⟨b,mb⟩
    obtain ⟨k,mk,v⟩ := e.back (lin (j:Motion)) ⟨_,j.2,rfl⟩
    suffices k = g from this ▸ mk
    apply faithful
    ext1 x
    apply F.injective
    apply E.F.injective
    rw [← v,E.acts,hj,← u,show lin ((⟨b,mb⟩ : Δ):Motion) = lin b from rfl,w,
      product,product,inv_apply,u]

theorem rigid {W : V ≃ₗ[ℝ] ℂ} {s : ℂ} (e : Realizes G Γ F z) (d : Realizes H Δ W s)
    (a : Net Γ) (b : Net Δ) (i : Iso Γ Δ) : Conjugate G H := by
  obtain ⟨φ⟩ := i
  obtain ⟨E⟩ := Linear.extension a.crystal b.crystal φ
  let T := (F.trans E.F).trans W.symm
  have act (x : V) : W (T x) = E.F (F x) := W.apply_symm_apply _
  have ok (x : V) : T x ∈ ints ↔ x ∈ ints := by
    rw [← d.lat,act,E.lat,e.lat]
  obtain ⟨U,hu⟩ := integral T ok
  exact ⟨U,conjugated e d E (by rw [hu]; exact act)⟩

end MatrixBase

section MetricCopy

variable {Γ Δ : Group2} {G H : Subgroup GL2} {g h U : GL2} {F : V ≃ₗ[ℝ] ℂ}

/-- The diagonal embedding with all G-images as coordinates induces
exactly the sum of the translates of the ordinary scalar product. -/
def allImages (G : Subgroup GL2) : V →ₗ[ℝ] EuclideanSpace ℝ (G × Fin 2) where
  toFun x := WithLp.toLp 2 (fun i : G × Fin 2 => onR i.1.val x i.2)
  map_add' x y := by ext i; simp
  map_smul' t x := by ext i; simp

lemma allImages_val (G : Subgroup GL2) (x : V) (i : G × Fin 2) :
    allImages G x i = onR i.1.val x i.2 := rfl

lemma copy_inj (G : Subgroup GL2) : Function.Injective (allImages G) := by
  intro x y e
  funext i
  have r := congrArg (fun w : EuclideanSpace ℝ (G × Fin 2) => w (1,i)) e
  simp only [allImages_val,Subgroup.coe_one,map_one] at r
  exact r

lemma fixed_norm (G : Subgroup GL2) [Fintype G] (g : G) (x : V) :
    ‖allImages G (onR g.val x)‖ = ‖allImages G x‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  congr 1
  let f (h : G) := ∑ i : Fin 2, ‖onR h.val x i‖ ^ 2
  have r := Equiv.sum_comp (Equiv.mulRight g) f
  change (∑ h : G, f (h*g)) = ∑ h : G, f h at r
  simpa only [allImages_val,f,Subgroup.coe_mul,product] using r

lemma metric_basis (G : Subgroup GL2) [Finite G] :
    ∃ F : V ≃ₗ[ℝ] ℂ, ∀ g ∈ G, ∀ x, ‖F (onR g x)‖ = ‖F x‖ := by
  let := Fintype.ofFinite G
  let T := LinearEquiv.ofInjective (allImages G) (copy_inj G)
  have dim : Module.finrank ℝ (LinearMap.range (allImages G)) = 2 := by
    rw [← T.finrank_eq,Module.finrank_pi,Fintype.card_fin]
  let I := (stdOrthonormalBasis ℝ (LinearMap.range (allImages G))).equiv
    Complex.orthonormalBasisOneI (finCongr dim)
  refine ⟨T.trans I.toLinearEquiv,fun g m x => ?_⟩
  change ‖I (T (onR g x))‖ = ‖I (T x)‖
  rw [I.norm_map,I.norm_map]
  exact fixed_norm G ⟨g,m⟩ x

lemma action_orth (p : ∀ x, ‖F (onR g x)‖ = ‖F x‖) : ∃ A : Orth, Matches F A g := by
  let T := (F.symm.trans (onR g)).trans F
  have n (z : ℂ) : ‖T z‖ = ‖z‖ := by
    obtain ⟨x,rfl⟩ := F.surjective z
    simpa [T] using p x
  let A : Orth := { T with norm_map' := n }
  refine ⟨A,fun x => ?_⟩
  change F (onR g (F.symm (F x))) = _
  rw [F.symm_apply_apply]

def grid (F : V ≃ₗ[ℝ] ℂ) : AddSubgroup ℂ := ints.map F.toAddEquiv.toAddMonoidHom

lemma grid_iff (F : V ≃ₗ[ℝ] ℂ) (v : V) : F v ∈ grid F ↔ v ∈ ints := by
  constructor
  · rintro ⟨u,mu,e⟩
    rwa [← F.injective (show F u = F v from e)]
  · exact fun m => ⟨v,m,rfl⟩

lemma grid_action {A : Orth} (u : Matches F A g) {v : ℂ} (m : v ∈ grid F) :
    A v ∈ grid F := by
  obtain ⟨x,rfl⟩ := F.surjective v
  rw [u,grid_iff]
  exact preserves_ints g ((grid_iff F x).mp m)

lemma inverse_match {A : Orth} (u : Matches F A g) : Matches F A⁻¹ g⁻¹ := by
  intro x
  apply A.injective
  rw [apply_inv_self',u,apply_inv]

def motionGroup (G : Subgroup GL2) (F : V ≃ₗ[ℝ] ℂ) : Group2 where
  carrier := {a | a 0 ∈ grid F ∧ ∃ g ∈ G, Matches F (lin a) g}
  one_mem' := ⟨zero_mem _,1,one_mem _,fun v => by rw [map_one,map_one]; rfl⟩
  mul_mem' {a b} u v := by
    obtain ⟨m,g,mg,p⟩ := u
    obtain ⟨k,h,mh,q⟩ := v
    refine ⟨by rw [mul_zero']; exact add_mem m (grid_action p k),g*h,mul_mem mg mh,fun x => ?_⟩
    rw [map_mul,mul_app,q,p,product]
  inv_mem' {a} u := by
    obtain ⟨m,g,mg,p⟩ := u
    refine ⟨?_,g⁻¹,inv_mem mg,?_⟩
    · rw [inv_zero']; exact neg_mem (grid_action (inverse_match p) m)
    · rw [map_inv]; exact inverse_match p

lemma basis_grid (F : V ≃ₗ[ℝ] ℂ) :
    ∃ p ∈ grid F, ∃ q ∈ grid F, D p q ≠ 0 := by
  let b := (Pi.basisFun ℝ (Fin 2)).map F
  have m (i : Fin 2) : b i ∈ grid F := by
    change F ((Pi.basisFun ℝ (Fin 2)) i) ∈ grid F
    rw [grid_iff,Pi.basisFun_apply]
    exact ⟨_,embed_basis i⟩
  have li := b.linearIndependent
  rw [show (b : Fin 2 → ℂ) = ![b 0,b 1] by ext i; fin_cases i <;> rfl] at li
  exact ⟨_,m 0,_,m 1,D_ne_iff.mp li⟩

lemma grid_gap (F : V ≃ₗ[ℝ] ℂ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ grid F, z ≠ 0 → ε ≤ ‖z‖ := by
  obtain ⟨ε,pos,h⟩ := Metric.continuous_iff.mp (show Continuous F.symm from F.symm.toContinuousLinearEquiv.continuous) 0 1 one_pos
  refine ⟨ε,pos,fun z mz nz => le_of_not_gt (fun l => nz ?_)⟩
  have a : ‖F.symm z‖ < 1 := by simpa using h z (show dist z 0 < ε by simpa using l)
  obtain ⟨v,mv,rfl⟩ := mz
  change F v ≠ 0 at nz
  change ‖F.symm (F v)‖ < 1 at a
  rw [F.symm_apply_apply] at a
  obtain ⟨w,rfl⟩ := mv
  have zero : w = 0 := by
    ext i
    have d := (norm_le_pi_norm (embed w) i).trans_lt a
    rw [embed_apply,Real.norm_eq_abs,abs_lt] at d
    norm_cast at d
    change w i = 0
    omega
  change F (embed w) = 0
  rw [zero,map_zero,map_zero]

theorem realize (G : Subgroup GL2) [Finite G] :
    ∃ (Γ : Group2) (F : V ≃ₗ[ℝ] ℂ), Net Γ ∧ Realizes G Γ F 0 := by
  obtain ⟨F,u⟩ := metric_basis G
  let Γ := motionGroup G F
  have lat : lattice Γ = grid F := by
    ext z
    constructor
    · intro m
      have l : tr z 0 ∈ grid F := (show tr z ∈ Γ from m).1
      simpa using l
    · intro m
      exact ⟨by simpa using m,1,one_mem _,fun v => by rw [lin_tr,map_one]; rfl⟩
  refine ⟨Γ,F,⟨by rw [lat]; exact basis_grid F,by rw [lat]; exact grid_gap F⟩,
    fun v => by rw [lat,grid_iff], fun g mg => ?_,?_,?_⟩
  · obtain ⟨A,h⟩ := action_orth (u g mg)
    have m : mot A ∈ Γ := ⟨by rw [mot_zero]; exact zero_mem _,g,mg,by rwa [lin_mot]⟩
    exact ⟨A,⟨_,m,lin_mot _⟩,h⟩
  · rintro A ⟨a,ma,rfl⟩
    exact ma.2
  · rintro A ⟨a,ma,rfl⟩
    exact ⟨mot (lin a),⟨by rw [mot_zero]; exact zero_mem _,by rw [lin_mot]; exact ma.2⟩,
      lin_mot _,mot_zero _⟩
variable {Γ Δ : Group2} {G H : Subgroup GL2} {g h U : GL2} {F : V ≃ₗ[ℝ] ℂ}

lemma lattice_coordinates (h : Net Γ) :
    ∃ F : V ≃ₗ[ℝ] ℂ, ∀ v, F v ∈ lattice Γ ↔ v ∈ ints := by
  obtain ⟨b,hb⟩ := lattice_basis h.crystal
  let F := b.equivFun.symm
  have act (v : Z) : F (embed v) = v 0 • b 0 + v 1 • b 1 := by
    unfold F
    rw [Module.Basis.equivFun_symm_apply,Fin.sum_univ_two]
    simp only [embed_apply,Int.cast_smul_eq_zsmul]
  refine ⟨F,fun v => ?_⟩
  rw [hb,show Set.range b = {b 0,b 1} by ext; simp [Fin.exists_fin_two,eq_comm],
    Submodule.mem_span_pair]
  constructor
  · rintro ⟨r,s,e⟩
    exact ⟨![r,s],F.injective ((act ![r,s]).trans e)⟩
  · rintro ⟨w,rfl⟩
    exact ⟨_,_,(act w).symm⟩

def matrices (Γ : Group2) (F : V ≃ₗ[ℝ] ℂ) : Subgroup GL2 where
  carrier := {g | ∃ A ∈ pointGroup Γ, Matches F A g}
  one_mem' := ⟨1,one_mem _,fun v => by rw [map_one]; rfl⟩
  mul_mem' {g h} ug uh := by
    obtain ⟨A,mA,u⟩ := ug
    obtain ⟨B,mB,w⟩ := uh
    exact ⟨_,mul_mem mA mB,fun x => by rw [mul_app,w,u,product]⟩
  inv_mem' {g} ug := by
    obtain ⟨A,m,u⟩ := ug
    exact ⟨_,inv_mem m,inverse_match u⟩

lemma finite_matrices (h : Net Γ) (F : V ≃ₗ[ℝ] ℂ) : Finite (matrices Γ F) := by
  have := h.parts
  have m (g : matrices Γ F) : ∃ A : pointGroup Γ, Matches F A g.val := by
    obtain ⟨A,m,u⟩ := g.property
    exact ⟨⟨A,m⟩,u⟩
  choose f mf using m
  refine Finite.of_injective f (fun g j e => Subtype.ext (faithful ?_))
  ext1 x
  apply F.injective
  rw [← mf,← mf,e]

theorem from_common (h : Net Γ) (c : Common Γ) :
    ∃ (G : Subgroup GL2) (F : V ≃ₗ[ℝ] ℂ) (z : ℂ), Finite G ∧ Realizes G Γ F z := by
  obtain ⟨z,atZ⟩ := c
  obtain ⟨F,l⟩ := lattice_coordinates h
  refine ⟨matrices Γ F,F,z,finite_matrices h F,l,fun g m => m,fun A m => ?_,atZ⟩
  let T := (F.trans A.toLinearEquiv).trans F.symm
  have eq (x : V) : F (T x) = A (F x) := F.apply_symm_apply _
  have ok (x : V) : T x ∈ ints ↔ x ∈ ints := by
    rw [← l,eq,← l]
    refine ⟨fun p => ?_,pointGroup_maps m⟩
    have := pointGroup_maps (inv_mem m) p
    rwa [inv_apply_self'] at this
  obtain ⟨g,p⟩ := integral T ok
  have a : Matches F A g := fun x => by rw [p,eq]
  exact ⟨g,⟨A,m,a⟩,a⟩

end MetricCopy

section Selection
open Lattices Rows Point Models Twos Arche.Lessons.Astra.GrpCrystalPatterns1.Positive Arche.Lessons.Astra.GrpCrystalPatterns1.Negative
variable {Γ Δ : Group2} {G H : Subgroup GL2} {g h U : GL2} {F : V ≃ₗ[ℝ] ℂ}

lemma common_of_iso (h : Net Γ) (k : Net Δ) (i : Iso Γ Δ) (m : Common Γ) : Common Δ := by
  obtain ⟨z,t⟩ := m
  obtain ⟨T⟩ := Affine.transport h.crystal k.crystal i
  obtain ⟨E⟩ := Linear.extension h.crystal k.crystal T.φ
  refine ⟨T.f z,fun A ma => ?_⟩
  obtain ⟨g,fg⟩ := Rows.back T.φ ma
  obtain ⟨a,ma,ea,fa⟩ := t (lin (g:Motion)) ⟨_,g.property,rfl⟩
  let j : Γ := ⟨a,ma⟩
  exact ⟨_,(T.φ j).property,((same_iff E j g).mpr ea).trans fg,
    by rw [← T.equivariant,show (j:Motion) = a from rfl,fa]⟩

lemma base_zero {b n} (e : Fits b n) : Common (Base b n) := by
  refine ⟨0,fun A m => ?_⟩
  rw [base_point e] at m
  exact ⟨_,mot_base e m,lin_mot _,mot_zero _⟩

lemma full_zero {b n σ} (e : Admissible b n σ 0) : Common (Full b n σ 0) := by
  refine ⟨0,fun A m => ?_⟩
  have y := rev_point b n σ 0
  rcases two_halves y e.neg (full_point e).1 m with t|⟨B,h,rfl⟩
  · exact ⟨_,base_le _ _ _ _ (mot_base e.fits t),lin_mot _,mot_zero _⟩
  · exact ⟨_,mul_mem (base_le _ _ _ _ (mot_base e.fits h)) (rev_mem b n σ 0),
      by rw [map_mul,lin_mot,lin_mirror],by rw [Count.mul_app',mirror_zero,mot_zero]⟩

lemma lifts_all (m : Common Γ) : AllLift Γ := by
  obtain ⟨z,t⟩ := m
  intro A h s
  obtain ⟨g,mg,e,f⟩ := t A h
  exact (Centres.fixes s).mpr ⟨g,mg,e,z,f⟩

lemma no_p4g : ¬Common Row.p4g.group := by
  rintro ⟨z,t⟩
  obtain ⟨y,my,e,f⟩ := t κ (rev_point .square 4 κ c)
  obtain ⟨r,mr,u,w⟩ := t (R 4) (rot_point .square 4 κ c)
  have mz : z - R 4 z ∈ L .square := by
    have d := Count.mk_eq.mp (Count.same_lin
      (base_le _ _ κ c (rot_base .square 4)) mr ((lin_ρ 4).trans u.symm) z)
    rw [full_lattice p4g_data,w] at d
    exact d
  exact Centres.p4g_off z ((Peaks.at_top p4g_data).mpr mz)
    ⟨y,my,by rw [e,κ_sign],f⟩

/-- All the kinds with a full point stabilizer. -/
def included : Kind → Bool
  | .pos .p1 | .pos .p2 | .pos .p3 | .pos .p4 | .pos .p6 | .pm | .cm
  | .mixed .pmm | .mixed .cmm | .mixed .p3m1 | .mixed .p31m | .mixed .p4m
  | .mixed .p6m => true
  | .pg | .mixed .pmg | .mixed .pgg | .mixed .p4g => false

theorem point_test (k : Kind) : Common k.group ↔ included k = true := by
  cases k with
  | pos d =>
    have u : included (.pos d) = true := by cases d <;> rfl
    exact iff_of_true (base_zero (fits d)) u
  | pm =>
    change Common pm ↔ _
    rw [pm_eq]
    exact iff_of_true (full_zero (kappa_zero (.plain .square))) rfl
  | cm =>
    change Common cm ↔ _
    rw [cm_eq]
    exact iff_of_true (full_zero (kappa_zero (.plain .centred))) rfl
  | pg =>
    change Common pg ↔ _
    rw [pg_eq]
    exact iff_of_false (fun h => miss_κ glide (by norm_num)
      (lifts_all h κ (rev_point _ _ _ _) κ_sign)) (by decide)
  | mixed r =>
    cases r
    · exact iff_of_true (full_zero (kappa_zero .twoSq)) rfl
    · exact iff_of_false (fun h => missing (lifts_all h)) (by decide)
    · exact iff_of_false (fun h => neither ⟨κ,κ_sign,lifts_all h κ
        (rev_point .square 2 κ c) κ_sign⟩) (by decide)
    · exact iff_of_true (full_zero (kappa_zero .twoCe)) rfl
    · exact iff_of_true (full_zero (data .p3m1)) rfl
    · exact iff_of_true (full_zero (kappa_zero .three)) rfl
    · exact iff_of_true (full_zero (kappa_zero .four)) rfl
    · exact iff_of_false no_p4g (by decide)
    · exact iff_of_true (full_zero (kappa_zero .six)) rfl

end Selection

section Counting

variable {Γ Δ : Group2} {G H : Subgroup GL2} {g h U : GL2} {F : V ≃ₗ[ℝ] ℂ}

abbrev FiniteGroup := {G : Subgroup GL2 // Finite G}
abbrev Index := {k : Kind // included k = true}

def classes : Setoid FiniteGroup where
  r G H := Conjugate G.val H.val
  iseqv := ⟨fun _ => Conjugate.refl _,fun h => h.symm,fun h k => h.trans k⟩

lemma arises (h : Net Γ) :
    Common Γ ↔ ∃ G : FiniteGroup, Nonempty (Maps G.val ≃* Γ) := by
  constructor
  · intro p
    obtain ⟨G,F,z,m,e⟩ := from_common h p
    exact ⟨⟨G,m⟩,realizes_iso e⟩
  · rintro ⟨⟨G,m⟩,⟨φ⟩⟩
    obtain ⟨Δ,W,k,e⟩ := realize G
    obtain ⟨ψ⟩ := realizes_iso e
    exact common_of_iso k h ⟨ψ.symm.trans φ⟩ ⟨0,e.through⟩

theorem iff_iso (G H : FiniteGroup) :
    Conjugate G.val H.val ↔ Nonempty (Maps G.val ≃* Maps H.val) := by
  have := G.property
  have := H.property
  refine ⟨maps_iso,?_⟩
  rintro ⟨φ⟩
  obtain ⟨Γ,F,h,e⟩ := realize G.val
  obtain ⟨Δ,W,k,d⟩ := realize H.val
  obtain ⟨i⟩ := realizes_iso e
  obtain ⟨j⟩ := realizes_iso d
  exact rigid e d h k ⟨(i.symm.trans φ).trans j⟩

lemma key_unique {s t : Index} (h : Iso s.val.group t.val.group) : s = t := by
  have m := (Transfer.invariant (crystal _) (crystal _) h).1
  rw [Table.compute,Table.compute] at m
  rcases Table.compare_rows _ _ (congrArg Table.sample m) with eq|⟨_,u⟩|⟨u,_⟩
  · exact Subtype.ext eq
  · have := t.property; rw [u] at this; cases this
  · have := s.property; rw [u] at this; cases this

lemma label (G : FiniteGroup) : ∃ k : Index, Nonempty (Maps G.val ≃* k.val.group) := by
  have := G.property
  obtain ⟨Γ,F,h,e⟩ := realize G.val
  obtain ⟨k,i⟩ := Catalogue.classify h.crystal
  have m := common_of_iso h (Net.of_crystal (crystal k)) i ⟨0,e.through⟩
  obtain ⟨φ⟩ := realizes_iso e
  exact ⟨⟨k,(point_test k).mp m⟩,i.map φ.trans⟩

def key (G : FiniteGroup) : Index := (label G).choose

lemma key_spec (G : FiniteGroup) : Nonempty (Maps G.val ≃* (key G).val.group) :=
  (label G).choose_spec

lemma key_iff (G H : FiniteGroup) : key G = key H ↔ Conjugate G.val H.val := by
  rw [iff_iso]
  constructor
  · intro h
    have d := key_spec G
    rw [h] at d
    obtain ⟨i⟩ := d
    obtain ⟨j⟩ := key_spec H
    exact ⟨i.trans j.symm⟩
  · rintro ⟨φ⟩
    obtain ⟨i⟩ := key_spec G
    obtain ⟨j⟩ := key_spec H
    exact key_unique ⟨(i.symm.trans φ).trans j⟩

lemma key_onto (k : Index) : ∃ G, key G = k := by
  obtain ⟨G,⟨i⟩⟩ := (arises (Net.of_crystal (crystal k.val))).mp
    ((point_test _).mpr k.property)
  obtain ⟨j⟩ := key_spec G
  exact ⟨G,key_unique ⟨j.symm.trans i⟩⟩

def bijection : Quotient classes ≃ Index := by
  let f : Quotient classes → Index := Quotient.lift key (fun a b => (key_iff a b).mpr)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro a b
    induction a using Quotient.inductionOn with
    | _ G =>
      induction b using Quotient.inductionOn with
      | _ H => exact fun d => Quotient.sound ((key_iff G H).mp d)
  · intro k
    obtain ⟨G,h⟩ := key_onto k
    exact ⟨Quotient.mk _ G,h⟩

set_option maxHeartbeats 900000 in
theorem thirteen : Nat.card (Quotient classes) = 13 := by
  rw [Nat.card_congr bijection,Nat.card_eq_fintype_card]
  decide

end Counting

section Glides
open Catalogue Marks Lattices Rows Models Arche.Lessons.Astra.GrpCrystalPatterns1.Positive Arche.Lessons.Astra.GrpCrystalPatterns1.Negative

def Glide (g : Motion) := dt (lin g) = -1 ∧ ∀ z, g z ≠ z

/-- On its axis a glide acts by exactly half the translation of its square. -/
def axis (g : Motion) : Set ℂ := {z | 2*(g z - z) = (g^2) 0}
def mirrorLine (Γ : Group2) (S : Set ℂ) :=
  ∃ h ∈ Γ, dt (lin h) = -1 ∧ ∃ z, h z = z ∧ {w | h w = w} = S

lemma horizontal {g : Motion} (l : lin g = κ) (z : ℂ) :
    z ∈ axis g ↔ 2*z.im = (g 0).im := by
  change 2*(g z - z) = (g^2) 0 ↔ _
  rw [apply_eq g z,pow_two,mul_zero',l,κ_apply,κ_apply,Complex.ext_iff]
  norm_num
  constructor
  · intro h; linarith [h.2]
  · intro h; constructor <;> linarith

theorem between : ∃ g ∈ cm, Glide g ∧ axis g = {z | z.im = 1/4} ∧ ¬mirrorLine cm (axis g) := by
  rw [cm_eq]
  let g := mirrorLift κ c
  have lg : lin g = κ := lin_mirror _ _
  have mg : g ∈ Full .centred 1 κ 0 := by
    refine (full_iff (kappa_zero (.plain .centred))).mpr (Or.inr ?_)
    rw [lg,refl_sq κ_sign,Cong,show g 0 = c from mirror_zero _ _,sub_zero]
    exact ⟨one_mem _,ce_c⟩
  have eq : axis g = {z | z.im = 1/4} := by
    ext z
    rw [horizontal lg,show g 0 = c from mirror_zero _ _,mem_ofPred_eq]
    norm_num [c]; constructor <;> intro h <;> linarith
  refine ⟨g,mg,⟨by rw [lg,κ_sign],fun z h => ?_⟩,eq,?_⟩
  · have d := congrArg Complex.re h
    norm_num [g,mirror_apply,c] at d
  · rintro ⟨y,my,sy,z,f,ey⟩
    let a : Mirror (Full .centred 1 κ 0) := ⟨y,my,sy,z,f⟩
    obtain ⟨j,hj⟩ := GrpCrystalPatterns1.Parallel.cm_axis a
    have u : lin y = κ := (GrpCrystalPatterns1.Parallel.pure a).1
    have t : z.im = 1/4 := (show z ∈ axis g by rw [← ey]; exact f) |>
      fun m => show z ∈ {z : ℂ | z.im = 1/4} from eq ▸ m
    rw [apply_eq y z,u,show y 0 = (j:ℂ)*Complex.I from hj,κ_apply] at f
    have d := congrArg Complex.im f
    simp [t] at d
    exact Residues.half_nonint j (by linarith)

theorem every (g : Motion) (mg : g ∈ pm) (s : dt (lin g) = -1) :
    mirrorLine pm (axis g) := by
  rw [pm_eq] at mg ⊢
  have e := kappa_zero (.plain .square)
  have l := only_κ e mg s
  have v := (rev_class e mg s).2
  rw [Cong,sub_zero] at v
  obtain ⟨_,j,_,hj⟩ := Residues.sq_coord v
  let y := mirrorLift κ ((j:ℂ)*Complex.I)
  have m : y ∈ Full .square 1 κ 0 := by
    refine (full_iff e).mpr (Or.inr ?_)
    rw [show lin y = κ from lin_mirror _ _,refl_sq κ_sign,Cong,
      show y 0 = (j:ℂ)*Complex.I from mirror_zero _ _,sub_zero]
    exact ⟨one_mem _,mul_int sqI j⟩
  have fix (z : ℂ) : y z = z ↔ 2*z.im = j := by
    rw [show y = mirrorLift κ _ from rfl,mirror_apply,κ_apply,Complex.ext_iff]
    simp; constructor <;> intro h <;> linarith
  refine ⟨y,m,by rw [show lin y = κ from lin_mirror _ _,κ_sign],(j:ℂ)*Complex.I/2,
    (fix _).mpr (by simp; ring),?_⟩
  ext z
  rw [horizontal l,hj,mem_ofPred_eq,fix]

end Glides


/-- The excluded kinds are pg, pmg, pgg and p4g. The quotient is of
finite subgroups of actual integral 2-by-2 matrices. Maps acts on ℝ². -/
theorem certificate :
    (∃ g ∈ cm, Glide g ∧ axis g = {z | z.im = 1/4} ∧ ¬mirrorLine cm (axis g)) ∧
    (∀ g ∈ pm, dt (lin g) = -1 → mirrorLine pm (axis g)) ∧
    (∀ G : FiniteGroup, ∃ (Γ : Group2) (F : V ≃ₗ[ℝ] ℂ),
      Net Γ ∧ Realizes G.val Γ F 0 ∧ Nonempty (Maps G.val ≃* Γ)) ∧
    (∀ Γ, Net Γ → (Common Γ ↔ ∃ G : FiniteGroup, Nonempty (Maps G.val ≃* Γ))) ∧
    (∀ k : Kind, Common k.group ↔ included k = true) ∧
    (∀ G H : FiniteGroup, Conjugate G.val H.val ↔ Nonempty (Maps G.val ≃* Maps H.val)) ∧
    Nonempty (Quotient classes ≃ Index) ∧ Nat.card (Quotient classes) = 13 := by
  refine ⟨between,every,fun G => ?_,fun _ => arises,point_test,iff_iso,⟨bijection⟩,thirteen⟩
  have := G.property
  obtain ⟨Γ,F,h,e⟩ := realize G.val
  exact ⟨Γ,F,h,e,realizes_iso e⟩

end Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Thirteen
