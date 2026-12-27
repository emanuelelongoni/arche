import Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Classes
import Arche.Lessons.VectorBundles.Complement
noncomputable section
namespace Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Splitting
open Classes
open Arche.Lessons.VectorBundles.Shared Arche.Lessons.VectorBundles.Shared.VBundle
open Arche.Lessons.VectorBundles.Projections Arche.Lessons.VectorBundles.Complement
open Arche.Lessons.VectorBundles.Cocycles Matrix Function
open scoped Matrix.Norms.L2Operator
variable {K X : Type} [RCLike K] [TopologicalSpace X] {N k : ℕ}

lemma nested (p q : C(X,Matrix (Fin N) (Fin N) K))
    (hp : ∀ x, p x * p x = p x) (hq : ∀ x, q x * q x = q x)
    (pq : ∀ x, p x * q x = q x) (qp : ∀ x, q x * p x = q x) :
    ∃ Q : VBundle.{0,0} K X, Isom ((proj q hq).sum Q) (proj p hp) := by
  let r : C(X,Matrix (Fin N) (Fin N) K) := ⟨fun x => p x - q x,p.continuous.sub q.continuous⟩
  have hr (x) : r x * r x = r x := by
    change (p x-q x)*(p x-q x)=p x-q x
    rw [sub_mul,mul_sub,mul_sub,hp,hq,pq,qp,sub_self,sub_zero]
  have qr (x) : q x * r x = 0 := by
    change q x * (p x-q x) = 0
    rw [mul_sub,qp,hq,sub_self]
  have pr (x) : p x * r x = r x := by
    change p x * (p x-q x) = p x-q x
    rw [mul_sub,hp,pq]
  have fixed {A B : Matrix (Fin N) (Fin N) K} (e : A*B=B) (v : fix B) : A *ᵥ v.val = v.val := by
    calc
      _ = A *ᵥ (B *ᵥ v.val) := congrArg _ (mem_fix.mp v.property).symm
      _ = v.val := by rw [mulVec_mulVec,e]; exact v.property
  let add : Hom ((proj q hq).sum (proj r hr)) (proj p hp) :=
    { lin := fun x => ((fix (q x)).subtype.coprod (fix (r x)).subtype).codRestrict (fix (p x))
        (by rintro ⟨v,w⟩; change p x *ᵥ (v.val+w.val) = v.val+w.val
            rw [mulVec_add,fixed (pq x),fixed (pr x)])
      cont := by
        have h := sum_continuous_iff (E := proj q hq) (F := proj r hr) |>.mp continuous_id
        exact proj_continuous_iff.mpr ⟨VBundle.cont_base _,
          (proj_continuous_iff.mp h.1).2.add (proj_continuous_iff.mp h.2).2⟩ }
  refine ⟨proj r hr,isom_of_bijective add fun x => ?_⟩
  have first (v : fix (q x)) (w : fix (r x)) : q x *ᵥ (v.val+w.val) = v.val := by
    have hw : q x *ᵥ w.val = 0 := by
      calc
        _ = q x *ᵥ (r x *ᵥ w.val) := congrArg _ (mem_fix.mp w.property).symm
        _ = 0 := by rw [mulVec_mulVec,qr,zero_mulVec]
    rw [mulVec_add,hw,add_zero]; exact v.property
  constructor
  · rintro ⟨v,w⟩ ⟨v',w'⟩ h
    have hh : v.val+w.val = v'.val+w'.val := congrArg Subtype.val h
    have e : v.val = v'.val := by rw [← first v w,hh]; exact first v' w'
    rw [e] at hh
    exact Prod.ext (Subtype.ext e) (Subtype.ext (add_left_cancel hh))
  · intro v
    refine ⟨(⟨q x *ᵥ v.val,by rw [mem_fix,mulVec_mulVec,hq]⟩,
      ⟨r x *ᵥ v.val,by rw [mem_fix,mulVec_mulVec,hr]⟩),Subtype.ext ?_⟩
    change q x *ᵥ v.val + (p x-q x) *ᵥ v.val = v.val
    rw [sub_mulVec,add_sub_cancel]; exact v.property

lemma split [CompactSpace X] [T2Space X] {E L : VBundle.{0,0} K X}
    (he : E.HasRank (k+1)) (hl : L.HasRank 1) (i : Hom L E) (hi : ∀ x, Injective (i.lin x)) :
    ∃ Q : VBundle.{0,0} K X, Q.HasRank k ∧ Isom E (L.sum Q) := by
  obtain ⟨N,f,hf⟩ := exists_embedding E
  let u : Hom L (VBundle.trivial K X N) := ⟨fun x => (f.lin x).comp (i.lin x),f.cont.comp i.cont⟩
  obtain ⟨cp,g,_⟩ := isom_orth f hf
  obtain ⟨cq,j,_⟩ := isom_orth u (fun x => (hf x).comp (hi x))
  let p : C(X, Matrix (Fin N) (Fin N) K) := ⟨_,cp⟩
  let q : C(X, Matrix (Fin N) (Fin N) K) := ⟨_,cq⟩
  have hp (x) : p x * p x = p x := (orth_spec _).1
  have hq (x) : q x * q x = q x := (orth_spec _).1
  have pq (x) : p x * q x = q x := by
    apply ext_iff_mulVec.mpr
    intro v
    rw [← mulVec_mulVec,← mem_fix]
    have sub : fix (q x) ≤ fix (p x) := by
      rw [show fix (q x) = LinearMap.range (u.lin x) from (orth_spec _).2.2,
          show fix (p x) = LinearMap.range (f.lin x) from (orth_spec _).2.2]
      exact LinearMap.range_comp_le_range _ _
    apply sub
    rw [mem_fix,mulVec_mulVec,hq]
  have qp (x) : q x * p x = q x := by
    have e := congrArg Matrix.conjTranspose (pq x)
    rw [conjTranspose_mul,show (p x)ᴴ=p x from (orth_spec _).2.1,
      show (q x)ᴴ=q x from (orth_spec _).2.1] at e
    exact e
  obtain ⟨Q,hQ⟩ := nested p q hp hq pq qp
  have eq : Isom E (L.sum Q) :=
    (Isom.trans ⟨g⟩ hQ.symm).trans (Isom.sum ⟨j.symm⟩ (Isom.refl Q))
  refine ⟨Q,fun x => ?_,eq⟩
  have h := eq.hasRank he x
  change Module.finrank K (L.Fib x × Q.Fib x) = k+1 at h
  rw [Module.finrank_prod,hl x] at h
  omega

open Arche.Lessons.CharacteristicClasses.Relative
open Arche.Lessons.CharacteristicClasses.ProductPS
open Arche.Lessons.CharacteristicClasses.Power
variable {R : Type} [CommRing R] {d : ℕ}

def Lines (K R : Type) [RCLike K] [CommRing R] (d : ℕ) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {n : ℕ}
    (E : VBundle.{0,0} K X), E.HasRank (n+1) →
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P) (_ : T2Space P)
      (π : C(P,X)) (a : HC R P ∅ d) (L : VBundle.{0,0} K P) (i : Hom L (E.pull π)),
      Free π a (n+1) ∧ L.HasRank 1 ∧ ∀ x, Injective (i.lin x)

/-- All ordinary degrees, including odd degrees for complex bundles. -/
structure Rule (K R : Type) [RCLike K] [CommRing R] where
  apply : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X],
    VBundle.{0,0} K X → Coeff R X 1
  iso : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {A B : VBundle.{0,0} K X},
    Isom A B → apply A = apply B
  natural : ∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (f : C(Y,X)) (A : VBundle.{0,0} K X),
    apply (A.pull f) = pullCoeff f (apply A)
  sum : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (A B : VBundle.{0,0} K X),
    apply (A.sum B) = convolution (apply A) (apply B)

theorem determine [CompactSpace X] [T2Space X] (data : Lines K R d)
    (c c' : Rule K R) (hl : ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
      (A : VBundle.{0,0} K Y), A.HasRank 1 → c.apply A = c'.apply A)
    (E : VBundle.{0,0} K X) (he : E.HasRank (k+1)) : c.apply E = c'.apply E := by
  induction k generalizing X with
  | zero => exact hl E he
  | succ k ih =>
    obtain ⟨P,t,u,v,π,a,L,i,fr,hL,hi⟩ := data E he
    obtain ⟨Q,hQ,eq⟩ := split (he.pull π) hL i hi
    have e : pullCoeff π (c.apply E) = pullCoeff π (c'.apply E) := by
      rw [← c.natural,← c'.natural,c.iso eq,c'.iso eq,c.sum,c'.sum,hl L hL,ih Q hQ]
    exact funext fun n => inject fr _ (congrFun e n)
end Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Splitting
