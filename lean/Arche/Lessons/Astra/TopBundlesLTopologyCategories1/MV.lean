import Arche.Lessons.CharacteristicClasses.Power
noncomputable section
namespace Arche.Lessons.Astra.TopBundlesLTopologyCategories1.MV
open Arche.Lessons.CharacteristicClasses
open Function Arche.Lessons.Singular Arche.Lessons.Singular.Pairs Arche.Lessons.Singular.Chains
open Arche.Lessons.CharacteristicClasses.Cochains hiding rep
open Arche.Lessons.CharacteristicClasses.Relative
open Arche.Lessons.CharacteristicClasses.Cup hiding one
open Arche.Lessons.CharacteristicClasses.Cohomology
variable {R : Type} [CommRing R] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {n d i k : ℕ} {U V : Set Y}


structure Cover (U V : Set Y) : Prop where
  left : IsOpen U
  right : IsOpen V
  full : U ∪ V = Set.univ

theorem Cover.pre (c : Cover U V) (π : C(X,Y)) : Cover (π ⁻¹' U) (π ⁻¹' V) :=
  ⟨c.left.preimage π.continuous,c.right.preimage π.continuous,by
    rw [← Set.preimage_union,c.full,Set.preimage_univ]⟩

def overMap (π : C(X,Y)) (U : Set Y) : C(π ⁻¹' U,U) :=
  ⟨fun z => ⟨π z.1,z.2⟩,by fun_prop⟩

abbrev D (R : Type) [CommRing R] (c : Cover U V) :=
  (mayerVietoris (R := R) c.left c.right c.full).choose

abbrev cp (R : Type) [CommRing R] (π : C(X,Y)) : CoHom (CC R Y ∅) (CC R X ∅) :=
  chmap (push R π) (push_into π (Set.mapsTo_empty _ _))

set_option maxHeartbeats 1000000 in
lemma natural (c : Cover U V) (π : C(X,Y)) (b : HC R ↥(U ∩ V) ∅ n) :
    D R (c.pre π) n (hm (cp R (overMap π (U ∩ V))) (n+1) b) =
      hm (cp R π) (n+2) (D R c n b) := by
  have s := (mayerVietoris (R := R) c.left c.right c.full).choose_spec.1
  have e := c.pre π
  have t := (mayerVietoris (R := R) e.left e.right e.full).choose_spec.1
  obtain ⟨g,hg,rfl⟩ := Cochains.rep b
  obtain ⟨a,b,w,hw,h⟩ := exists_lifts c.left c.right c.full n g hg
  change _ = hm _ _ ((mayerVietoris (R := R) c.left c.right c.full).choose n (cl hg))
  rw [s n g a b w hg hw h]
  refine t n _ ((cp R (overMap π U)).f _ a) ((cp R (overMap π V)).f _ b) _
    (hm_coc (cp R (overMap π (U ∩ V))) hg) (hm_coc (cp R π) hw) ⟨?_,?_,?_⟩
  · rw [← h.1,map_sub]
    congr 1 <;> apply cc_ext <;> intro σ <;> unfold cp res' <;>
      erw [ev_push,ev_push,ev_push,ev_push] <;> rfl
  · rw [CoHom.comm,← h.2.1]
    apply cc_ext
    intro σ
    simp only [cp,res,ev_push]
    rfl
  · rw [CoHom.comm,← h.2.2]
    apply cc_ext
    intro σ
    simp only [cp,res,ev_push]
    rfl

open Power

private lemma timesLift {m : ℕ} (e : n + d = m) (e' : n+1+d=m+1)
    {x : (CC R ↥(U ∩ V) ∅).M (n+1)} {a : (CC R U ∅).M (n+1)}
    {b : (CC R V ∅).M (n+1)} {w : (CC R Y ∅).M (n+2)}
    (h : Lifts x a b w) {g : (CC R Y ∅).M (d+1)} (hg : (CC R Y ∅).δ _ g = 0) :
    Lifts (mul e x ((res R (U ∩ V)).f _ g))
      (mul e a ((res R U).f _ g)) (mul e b ((res R V).f _ g)) (mul e' w g) := by
  refine ⟨?_,?_,?_⟩
  · rw [← h.1]
    unfold mul
    rw [Cross.cup_sub_left]
    congr 1 <;> apply cc_ext <;> intro σ <;> simp only [ev_push,ev_cup] <;> rfl
  · rw [δ_mul e e' a (hm_coc _ hg),← h.2.1]
    exact pull_mul e' _ _ _ _
  · rw [δ_mul e e' b (hm_coc _ hg),← h.2.2]
    exact pull_mul e' _ _ _ _

lemma times {m : ℕ} (c : Cover U V) (e : n + d = m) (e' : n+1+d=m+1)
    (z : HC R ↥(U ∩ V) ∅ n) (y : HC R Y ∅ d) :
    D R c m (ab e z (rest R (U ∩ V) _ y)) = ab e' (D R c n z) y := by
  obtain ⟨x,hx,rfl⟩ := Cochains.rep z
  obtain ⟨g,hg,rfl⟩ := Cochains.rep y
  obtain ⟨a,b,w,hw,h⟩ := exists_lifts c.left c.right c.full n x hx
  have rule := (mayerVietoris (R := R) c.left c.right c.full).choose_spec.1
  unfold D ab
  rw [rule n x a b w hx hw h,rest_cl,prod_mul _ _ _ hx,prod_mul _ _ _ hw]
  exact rule _ _ _ _ _ _ _ (timesLift e e' h hg)

/-- Coordinates of cohomology classes with negative degree terms forced to zero. -/
def coords (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (d k n : ℕ) :
    Submodule R (∀ i : Fin k, HC R X ∅ (n-d*i)) where
  carrier := {b | ∀ i : Fin k, n < d*i → b i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {a b} ha hb i hi => by rw [Pi.add_apply,ha i hi,hb i hi,add_zero]
  smul_mem' := fun r a ha i hi => by rw [Pi.smul_apply,ha i hi,smul_zero]

abbrev W (R : Type) [CommRing R] (d k : ℕ) (X : Type) [TopologicalSpace X] (n : ℕ) := coords R X d k n

variable (R d k U V)

def rMap (n : ℕ) : W R d k Y n →ₗ[R] W R d k U n where
  toFun b := ⟨fun i => rest R U _ (b.val i),fun i hi => by dsimp only; rw [b.property i hi,map_zero]⟩
  map_add' x y := Subtype.ext (funext fun i => map_add (rest R U _) (x.val i) (y.val i))
  map_smul' r x := Subtype.ext (funext fun i => map_smul (rest R U _) r (x.val i))

def both (n : ℕ) := (rMap R d k U n).prod (rMap R d k V n)

def diff (n : ℕ) : (W R d k U n × W R d k V n) →ₗ[R] W R d k ↥(U ∩ V) n where
  toFun b := ⟨fun i => minus R U V _ (b.1.val i,b.2.val i),fun i hi => by
    dsimp only
    rw [b.1.property i hi,b.2.property i hi]
    exact map_zero _⟩
  map_add' x y := Subtype.ext (funext fun i =>
    map_add (minus R U V _) (x.1.val i,x.2.val i) (y.1.val i,y.2.val i))
  map_smul' r x := Subtype.ext (funext fun i =>
    map_smul (minus R U V _) r (x.1.val i,x.2.val i))

variable {U V} (c : Cover U V)

def shifted (n q : ℕ) : HC R ↥(U ∩ V) ∅ (n-q) →ₗ[R] HC R Y ∅ (n+1-q) :=
  if h : q ≤ n then (show n-q+1 = n+1-q by omega) ▸ D R c (n-q) else 0

def boundary (n : ℕ) : W R d k ↥(U ∩ V) n →ₗ[R] W R d k Y (n+1) where
  toFun b := ⟨fun i => shifted R c n (d*i) (b.val i),fun i hi => by
    dsimp only
    rw [b.property i (by omega),map_zero]⟩
  map_add' x y := Subtype.ext (funext fun i => map_add (shifted R c n _) (x.val i) (y.val i))
  map_smul' r x := Subtype.ext (funext fun i => map_smul (shifted R c n _) r (x.val i))

include c in
lemma firstExact (n : ℕ) : Exact (both R d k U V n) (diff R d k U V n) := by
  have ex := (mayerVietoris (R := R) c.left c.right c.full).choose_spec.2.1
  intro x
  constructor
  · intro h
    have aux (i : Fin k) : ∃ y : HC R Y ∅ (n-d*i),
        (n < d*i → y = 0) ∧ toBoth R U V _ y = (x.1.val i,x.2.val i) := by
      by_cases hi : n < d*i
      · exact ⟨0,fun _ => rfl,by rw [x.1.property i hi,x.2.property i hi,map_zero];rfl⟩
      obtain ⟨y,hy⟩ := (ex _ (x.1.val i,x.2.val i)).mp (congrFun (congrArg Subtype.val h) i)
      exact ⟨y,fun z => (hi z).elim,hy⟩
    choose y hy eq using aux
    exact ⟨⟨y,hy⟩,Prod.ext (Subtype.ext (funext fun i => congrArg Prod.fst (eq i)))
      (Subtype.ext (funext fun i => congrArg Prod.snd (eq i)))⟩
  · rintro ⟨y,rfl⟩
    exact Subtype.ext (funext fun i => (ex _).apply_apply_eq_zero (y.val i))

lemma shift_exact (n q : ℕ) (h : q ≤ n) :
    Exact (minus R U V (n-q)) (shifted R c n q) ∧
    Exact (shifted R c n q) (toBoth R U V (n+1-q)) := by
  have s := (mayerVietoris (R := R) c.left c.right c.full).choose_spec.2.2
  unfold shifted
  rw [dite_eq_left h]
  suffices aux : ∀ m (e : n-q+1 = m),
      let f : HC R ↥(U ∩ V) ∅ (n-q) →ₗ[R] HC R Y ∅ m := e ▸ D R c (n-q)
      Exact (minus R U V (n-q)) f ∧ Exact f (toBoth R U V m) from aux _ (by omega)
  rintro _ rfl
  exact ⟨s.1 _,s.2.1 _⟩

lemma secondExact (n : ℕ) : Exact (diff R d k U V n) (boundary R d k c n) := by
  intro x
  constructor
  · intro h
    have aux (i : Fin k) : ∃ y : HC R U ∅ (n-d*i) × HC R V ∅ (n-d*i),
        (n < d*i → y = 0) ∧ minus R U V _ y = x.val i := by
      by_cases hi : n < d*i
      · exact ⟨0,fun _ => rfl,by rw [x.property i hi,map_zero]⟩
      obtain ⟨y,hy⟩ := ((shift_exact R c _ _ (le_of_not_gt hi)).1 (x.val i)).mp
        (congrFun (congrArg Subtype.val h) i)
      exact ⟨y,fun z => (hi z).elim,hy⟩
    choose y hy eq using aux
    exact ⟨(⟨fun i => (y i).1,fun i h => congrArg Prod.fst (hy i h)⟩,
      ⟨fun i => (y i).2,fun i h => congrArg Prod.snd (hy i h)⟩),Subtype.ext (funext eq)⟩
  · rintro ⟨y,rfl⟩
    refine Subtype.ext (funext fun i => ?_)
    change shifted R c n (d*i) _ = 0
    by_cases hi : d*i ≤ n
    · exact (shift_exact R c _ _ hi).1.apply_apply_eq_zero (y.1.val i,y.2.val i)
    · rw [shifted,dite_eq_right hi]; rfl

lemma thirdExact (n : ℕ) : Exact (boundary R d k c n) (both R d k U V (n+1)) := by
  intro x
  have inj := (mayerVietoris (R := R) c.left c.right c.full).choose_spec.2.2.2.2
  constructor
  · intro h
    have aux (i : Fin k) : ∃ y : HC R ↥(U ∩ V) ∅ (n-d*i),
        (n < d*i → y = 0) ∧ shifted R c n (d*i) y = x.val i := by
      have eq : toBoth R U V _ (x.val i) = 0 := Prod.ext
        (congrFun (congrArg (fun y => y.1.val) h) i) (congrFun (congrArg (fun y => y.2.val) h) i)
      by_cases hi : n < d*i
      · have j : Injective (toBoth R U V (n+1-d*i)) := by rw [show n+1-d*i=0 by omega]; exact inj
        exact ⟨0,fun _ => rfl, by rw [map_zero];exact j ((map_zero _).trans eq.symm)⟩
      obtain ⟨y,hy⟩ := ((shift_exact R c _ _ (le_of_not_gt hi)).2 (x.val i)).mp eq
      exact ⟨y,fun z => (hi z).elim,hy⟩
    choose y hy eq using aux
    exact ⟨⟨y,hy⟩,Subtype.ext (funext eq)⟩
  · rintro ⟨y,rfl⟩
    have eq (i : Fin k) : toBoth R U V _ (shifted R c n (d*i) (y.val i)) = 0 := by
      by_cases hi : d*i ≤ n
      · exact (shift_exact R c _ _ hi).2.apply_apply_eq_zero _
      · rw [y.property i (lt_of_not_ge hi),map_zero,map_zero]
    exact Prod.ext (Subtype.ext (funext fun i => congrArg Prod.fst (eq i)))
      (Subtype.ext (funext fun i => congrArg Prod.snd (eq i)))

include c in
lemma degreeZero : Injective (both R d k U V 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  refine Subtype.ext (funext fun i => ?_)
  have inj := (mayerVietoris (R := R) c.left c.right c.full).choose_spec.2.2.2.2
  have j : Injective (toBoth R U V (0-d*i)) := by rw [Nat.zero_sub]; exact inj
  apply j
  rw [show (0 : W R d k Y 0).val i = 0 from rfl,map_zero]
  exact Prod.ext (congrFun (congrArg (fun y => y.1.val) h) i)
    (congrFun (congrArg (fun y => y.2.val) h) i)

end Arche.Lessons.Astra.TopBundlesLTopologyCategories1.MV
