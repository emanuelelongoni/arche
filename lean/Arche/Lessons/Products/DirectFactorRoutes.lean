import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

namespace Arche.Lessons.Products.DirectFactorRoutes

variable {G : Type*} [Group G] (A B : Subgroup G)

def splits := Disjoint A B ∧ ∀ g : G, ∃ a : A, ∃ b : B, a.val * b.val = g

-- Multiplication for two normal factors, used for projection and for the shear.
private theorem multiplication (ha : A.Normal) (hb : B.Normal) (c : splits A B) :
    ∃ e : A × B ≃* G, ∀ a b, e (a,b) = a.val * b.val := by
  have bij : A.IsComplement' B :=
    Subgroup.isComplement'_of_disjoint_and_mul_eq_univ c.1
      (Set.eq_univ_iff_forall.mpr fun g => by
        obtain ⟨a,b,h⟩ := c.2 g
        exact ⟨_,a.property,_,b.property,h⟩)
  let f : A × B → G := fun p => p.1.val * p.2.val
  refine ⟨{ toEquiv := Equiv.ofBijective f bij, map_mul' := ?_ }, fun _ _ => rfl⟩
  intro p q
  change f _ = f p * f q
  have h := Subgroup.commute_of_normal_of_disjoint A B ha hb c.1 _ _ q.1.property p.2.property
  simp only [f, Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, mul_assoc]
  rw [← mul_assoc q.1.val, h.eq, mul_assoc]

def Ret (A : Subgroup G) := {r : G →* A // ∀ n : A, r n.val = n}
def NC (A : Subgroup G) := {K : Subgroup G // K.Normal ∧ splits A K}

theorem kernelRoute (ha : A.Normal) :
    let D := ∃ K : Subgroup G, A.Normal ∧ K.Normal ∧ splits A K
    (D ↔ Nonempty (Ret A)) ∧ (Nonempty (Ret A) ↔ Nonempty (NC A)) ∧
    ∃ e : Ret A ≃ NC A, (∀ r, (e r).val = r.val.ker) ∧
      ∀ K (n : A) (k : K.val), (e.symm K).val (n.val * k.val) = n := by
  classical
  -- s1. Project along the other direct factor.
  have s1 (K : NC A) : ∃ r : Ret A, r.val.ker = K.val ∧
      ∀ (n : A) (k : K.val), r.val (n.val * k.val) = n := by
    obtain ⟨e,he⟩ := multiplication A K.val ha K.property.1 K.property.2
    let r := (MonoidHom.fst A K.val).comp e.symm.toMonoidHom
    have coord (n : A) (k : K.val) : r (n.val * k.val) = n := by
      rw [← he]
      exact congrArg Prod.fst (e.symm_apply_apply (n,k))
    refine ⟨⟨r,fun n => by simpa using coord n 1⟩,?_,coord⟩
    ext x
    change r x = 1 ↔ x ∈ K.val
    constructor
    · obtain ⟨n,k,rfl⟩ := K.property.2.2 x
      rw [coord]
      rintro rfl
      simp
    · intro hx
      simpa using coord 1 ⟨x,hx⟩
  choose proj hp using s1
  -- s2, s3. Neither uses normality of A.
  have s2 (r : Ret A) : r.val.ker.Normal ∧ Disjoint A r.val.ker := by
    refine ⟨inferInstance,disjoint_iff.mpr (bot_unique ?_)⟩
    intro x hx
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val ((r.property ⟨x,hx.1⟩).symm.trans hx.2))
  have s3 (r : Ret A) (x : G) : ∃ n : A, ∃ k : r.val.ker, n.val * k.val = x := by
    refine ⟨r.val x,⟨(r.val x).val⁻¹ * x,?_⟩,mul_inv_cancel_left _ _⟩
    change r.val ((r.val x).val⁻¹ * x) = 1
    rw [map_mul,map_inv,r.property,inv_mul_cancel]
  -- s4, s5. A normal complement gives the other normal factor.
  let ker : Ret A → NC A := fun r => ⟨_,(s2 r).1,(s2 r).2,s3 r⟩
  have s5 (K : NC A) : ∃ L : Subgroup G, A.Normal ∧ L.Normal ∧ splits A L :=
    ⟨K.val,ha,K.property⟩
  -- s6. Both maps invert each other on every factorisation.
  have back (r : Ret A) : proj (ker r) = r := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    obtain ⟨n,k,rfl⟩ := s3 r x
    rw [(hp (ker r)).2 n k,map_mul,r.property,show r.val k.val = 1 from k.property,mul_one]
  let e : Ret A ≃ NC A := ⟨ker,proj,back,fun K => Subtype.ext (hp K).1⟩
  exact ⟨⟨fun ⟨K,_,h⟩ => ⟨proj ⟨K,h⟩⟩,fun ⟨r⟩ => s5 (ker r)⟩,
    ⟨Nonempty.map ker,Nonempty.map proj⟩,e,fun _ => rfl,fun K => (hp K).2⟩

#print axioms kernelRoute

theorem quotientRoute (N : Subgroup G) [N.Normal] (r : G →* N) (fix : ∀ n : N, r n.val = n) :
    (∃ e : G ≃* N × (G ⧸ N), ∀ g, e g = (r g, QuotientGroup.mk' N g)) ∧
    N.Normal ∧ r.ker.Normal ∧ splits N r.ker := by
  -- s1
  let q := QuotientGroup.mk' N
  let θ := r.prod q
  have bij : Function.Bijective θ := by
    constructor
    -- s2
    · apply (MonoidHom.ker_eq_bot_iff θ).mp
      apply bot_unique
      intro g hg
      have eq : (r g, q g) = (1,1) := hg
      have inN : g ∈ N := (QuotientGroup.eq_one_iff _).mp (congrArg Prod.snd eq)
      have one : r g = 1 := congrArg Prod.fst eq
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val ((fix ⟨g,inN⟩).symm.trans one))
    -- s3
    · rintro ⟨n,c⟩
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N c
      let m : N := n*(r x)⁻¹
      refine ⟨(m : G)*x,Prod.ext ?_ ?_⟩
      · change r ((m : G)*x) = n
        rw [map_mul,fix m]
        exact inv_mul_cancel_right n (r x)
      · change q ((m : G)*x) = q x
        have qm : q (m : G) = 1 := (QuotientGroup.eq_one_iff _).mpr m.property
        rw [map_mul,qm,one_mul]

  let e := MulEquiv.ofBijective θ bij
  -- s4. Pull the axes back, including their intersection and factorisation.
  have axis (x : G) : x ∈ N ↔ (e x).2 = 1 := (QuotientGroup.eq_one_iff x).symm
  have other (x : G) : x ∈ r.ker ↔ (e x).1 = 1 := Iff.rfl
  have first : N = (MonoidHom.snd N (G ⧸ N)).ker.comap e.toMonoidHom :=
    Subgroup.ext axis
  have second : r.ker = (MonoidHom.fst N (G ⧸ N)).ker.comap e.toMonoidHom :=
    Subgroup.ext other
  refine ⟨⟨e,fun _ => rfl⟩,?_,?_,disjoint_iff.mpr (bot_unique ?_),?_⟩
  · exact first.symm ▸ (inferInstance : ((MonoidHom.snd N (G ⧸ N)).ker.comap e.toMonoidHom).Normal)
  · exact second.symm ▸ (inferInstance : ((MonoidHom.fst N (G ⧸ N)).ker.comap e.toMonoidHom).Normal)
  · intro x hx
    apply Subgroup.mem_bot.mpr
    apply e.injective
    rw [map_one]
    exact Prod.ext ((other x).mp hx.2) ((axis x).mp hx.1)
  · intro x
    obtain ⟨a,ha⟩ := e.surjective ((e x).1,1)
    obtain ⟨b,hb⟩ := e.surjective (1,(e x).2)
    refine ⟨⟨a,(axis a).mpr (by rw [ha])⟩,⟨b,(other b).mpr (by rw [hb])⟩,?_⟩
    apply e.injective
    change e (a*b) = _
    rw [map_mul,ha,hb]
    ext <;> simp

#print axioms quotientRoute

open SemidirectProduct
variable {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N)
local notation "S" => N ⋊[φ] H
local notation "ιN" => (inl : N →* S)
local notation "ιH" => (inr : H →* S)

private theorem baseNormal : (ιN).range.Normal := by
  rw [range_inl_eq_ker_rightHom]
  infer_instance

private theorem normalFromFactors (c : splits A B)
    (comm : ∀ a : A, ∀ b : B, Commute a.val b.val) : B.Normal := by
  constructor
  intro x hx g
  obtain ⟨a,b,rfl⟩ := c.2 g
  let y : B := b * ⟨x,hx⟩ * b⁻¹
  rw [show a.val*b.val*x*(a.val*b.val)⁻¹ = a.val*y.val*a.val⁻¹ by
        change _ = a.val*(b.val*x*b.val⁻¹)*a.val⁻¹
        group, (comm a y).eq, mul_inv_cancel_right]
  exact y.property

theorem standardRoute :
    let T := ∀ h n, φ h n = n
    let D := ∀ x y : S, x*y = ⟨x.left*y.left,x.right*y.right⟩
    let C := ∀ h n, Commute (ιH h) (ιN n)
    (T ↔ D) ∧ (T ↔ C) ∧ (C ↔ (ιH).range.Normal) ∧
    (T → ∃ e : N × H ≃* S, ∀ p, e p = ⟨p.1,p.2⟩) := by
  intro T D C
  have s1 : D ↔ T := by
    constructor
    · intro rule h n
      have eq := congrArg left (rule (ιH h) (ιN n))
      change 1 * φ h n = 1 * n at eq
      simpa only [one_mul] using eq
    · intro t x y
      exact SemidirectProduct.ext (congrArg (x.left * ·) (t x.right y.left)) rfl
  have s2 (t : T) : C := by
    intro h n
    show ιH h * ιN n = ιN n * ιH h
    rw [← mk_eq_inl_mul_inr]
    exact SemidirectProduct.ext ((one_mul _).trans (t h n)) (mul_one h)
  have c : splits (ιN).range (ιH).range := by
    refine ⟨disjoint_iff.mpr (bot_unique ?_),fun x =>
      ⟨⟨_,⟨x.left,rfl⟩⟩,⟨_,⟨x.right,rfl⟩⟩,inl_left_mul_inr_right x⟩⟩
    rintro _ ⟨⟨n,rfl⟩,⟨h,eq⟩⟩
    have hn : n = 1 := congrArg left eq.symm
    exact Subgroup.mem_bot.mpr (SemidirectProduct.ext hn rfl)
  have s3 (comm : C) : (ιH).range.Normal := by
    apply normalFromFactors _ _ c
    rintro ⟨_,n,rfl⟩ ⟨_,h,rfl⟩
    exact (comm h n).symm
  have s4 (hn : (ιH).range.Normal) : C := fun h n =>
    (Subgroup.commute_of_normal_of_disjoint _ _ (baseNormal φ) hn c.1 _ _ ⟨n,rfl⟩ ⟨h,rfl⟩).symm
  have s5 (comm : C) : T := by
    intro h n
    apply (inl_injective (φ := φ))
    rw [inl_aut, map_inv, (comm h n).eq, mul_inv_cancel_right]
  -- s6
  refine ⟨s1.symm,⟨s2,s5⟩,⟨s3,s4⟩,fun t => ?_⟩
  exact ⟨{ toFun := fun p => ⟨p.1,p.2⟩
           invFun := fun x => (x.left,x.right)
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl
           map_mul' := fun p q => (s1.mpr t ⟨p.1,p.2⟩ ⟨q.1,q.2⟩).symm },fun _ => rfl⟩

#print axioms standardRoute

section Shear
variable (t : H →* N) (inner : ∀ h n, φ h n = t h * n * (t h)⁻¹)

-- s1
def sectionMap : H →* S where
  toFun h := ⟨(t h)⁻¹,h⟩
  map_one' := SemidirectProduct.ext (by change (t 1)⁻¹=1; rw [map_one,inv_one]) rfl
  map_mul' h k := by
    apply SemidirectProduct.ext
    · change (t (h*k))⁻¹=(t h)⁻¹*φ h (t k)⁻¹
      rw [inner,map_mul,mul_inv_rev]
      group
    · rfl


def sheared : Prop :=
  ∃ K : Subgroup S, (∀ x : S, x ∈ K ↔ ∃ h, (⟨(t h)⁻¹,h⟩ : S) = x) ∧
    K.Normal ∧ splits (ιN).range K ∧
    (∀ x ∈ K, ∀ n, Commute x (ιN n)) ∧
    ∃ θ : S ≃* N × H, (∀ x, θ x = (x.left * t x.right,x.right)) ∧
      ∀ x, x ∈ K ↔ (θ x).1 = 1

include inner in
private theorem shearCore : sheared φ t := by
  let s := sectionMap φ t inner
  let K := s.range
  have s1 : Function.Injective s := fun _ _ h => congrArg right h
  have s2 (x : S) (hx : x ∈ K) (n : N) : Commute x (ιN n) := by
    obtain ⟨h,rfl⟩ := hx
    show s h * ιN n = ιN n * s h
    apply SemidirectProduct.ext
    · change (t h)⁻¹*φ h n=n*φ 1 (t h)⁻¹
      rw [inner,map_one]
      change (t h)⁻¹*(t h*n*(t h)⁻¹)=n*(t h)⁻¹
      group
    · exact (mul_one h).trans (one_mul h).symm
  have coord (n : N) (h : H) : ιN n * s h = (⟨n*(t h)⁻¹,h⟩ : S) := by
    apply SemidirectProduct.ext
    · change n * φ 1 (t h)⁻¹ = n*(t h)⁻¹
      rw [map_one]
      rfl
    · exact one_mul _
  have s3 : splits (ιN).range K := by
    refine ⟨disjoint_iff.mpr (bot_unique ?_),?_⟩
    · rintro _ ⟨⟨n,eq⟩,⟨h,rfl⟩⟩
      have hh : 1 = h := congrArg right eq
      subst h
      exact Subgroup.mem_bot.mpr (map_one s)
    · intro x
      refine ⟨⟨_,⟨x.left*t x.right,rfl⟩⟩,⟨_,⟨x.right,rfl⟩⟩,?_⟩
      change ιN (x.left*t x.right) * s x.right = x
      rw [coord,mul_inv_cancel_right]
  have s4 : K.Normal := by
    apply normalFromFactors _ _ s3
    rintro ⟨_,n,rfl⟩ k
    exact (s2 _ k.property n).symm
  -- s5. Transport multiplication through the two range isomorphisms.
  obtain ⟨e,he⟩ := multiplication _ _ (baseNormal φ) s4 s3
  let a := MonoidHom.ofInjective (f := ιN) inl_injective
  let b := MonoidHom.ofInjective (f := s) s1
  let μ := (a.prodCongr b).trans e
  have formula (x : S) : μ.symm x = (x.left*t x.right,x.right) := by
    apply μ.injective
    rw [MulEquiv.apply_symm_apply]
    change x = e (a (x.left*t x.right),b x.right)
    rw [he]
    change x = ιN (x.left*t x.right) * s x.right
    rw [coord,mul_inv_cancel_right]
  refine ⟨K,fun _ => Iff.rfl,s4,s3,s2,μ.symm,formula,?_⟩
  intro x
  rw [formula]
  constructor
  · rintro ⟨h,rfl⟩
    exact inv_mul_cancel _
  · intro hx
    exact ⟨x.right,SemidirectProduct.ext (eq_inv_of_mul_eq_one_left hx).symm rfl⟩
end Shear

theorem shearRoute :
    (∀ t : H →* N, (∀ h n, φ h n = t h * n * (t h)⁻¹) → sheared φ t) ∧
    (∃ θ : N ⋊[MulAut.conj] N ≃* N × N, ∀ x, θ x = (x.left*x.right,x.right)) ∧
    (Subgroup.center N = ⊥ → (∀ h, φ h ∈ (MulAut.conj : N →* MulAut N).range) →
      ∃ t : H →* N, (∀ h n, φ h n = t h * n * (t h)⁻¹) ∧ sheared φ t) := by
  refine ⟨shearCore φ,?_,?_⟩
  · -- s6
    obtain ⟨_,_,_,_,_,θ,hθ,_⟩ := shearCore MulAut.conj (MonoidHom.id N) (fun _ _ => rfl)
    exact ⟨θ,hθ⟩
  · -- s7. Invert conjugation onto its image.
    intro hz hi
    let c : N →* MulAut N := MulAut.conj
    have inj : Function.Injective c := by
      apply (MonoidHom.ker_eq_bot_iff c).mp
      apply bot_unique
      intro x hx
      rw [← hz,Subgroup.mem_center_iff]
      intro y
      have h : c x = 1 := hx
      have eq : x*y*x⁻¹ = y := DFunLike.congr_fun h y
      exact ((mul_inv_eq_iff_eq_mul).mp eq).symm
    let e := MonoidHom.ofInjective (f := c) inj
    let f := φ.codRestrict c.range hi
    let t := e.symm.toMonoidHom.comp f
    have rule (h : H) (n : N) : φ h n = t h * n * (t h)⁻¹ :=
      (congrArg (fun z : c.range => z.val n) (e.apply_symm_apply (f h))).symm
    exact ⟨t,rule,shearCore φ t rule⟩

#print axioms shearRoute
end Arche.Lessons.Products.DirectFactorRoutes
