import Arche.Developments.BoatInThePainting.Claim4
import Arche.Developments.OffThePaper.Claim1
import Arche.Lessons.ProjectivePlanes.Pascal

namespace Arche.Lessons.Astra.TreatisesNew.Horizon

open Module
open scoped LinearAlgebra.Projectivization
open Arche.Developments.BoatInThePainting.Claim4
open Arche.Developments.OffThePaper.Claim1
open Arche.Lessons.First.G1Infinity
open Arche.Lessons.First.G1Infinity.CrossRatio (IsPt finrank_sup eq_sup)

variable {K : Type*} [Field K]
abbrev V (K : Type*) := Fin 3 → K

/-- Deleting any one corner leaves three independent representatives.
An invertible linear map of K³ is the matrix in the standard coordinates. -/
theorem corners (p q : Fin (2+2) → ℙ K (V K)) (hp : IsFrame p) (hq : IsFrame q) :
    ∃ T : V K ≃ₗ[K] V K, (∀ i, AffineMaps.pmap T (p i) = q i) ∧
      ∀ S : V K ≃ₗ[K] V K, (∀ i, AffineMaps.pmap S (p i) = q i) →
        ∃ c : K, c ≠ 0 ∧ ∀ x, S x = c • T x := by
  have dim : finrank K (V K) = 2+1 := by simp [V]
  obtain ⟨b,hb,h⟩ := exists_good dim hp
  obtain ⟨d,hd,h'⟩ := exists_good dim hq
  let T := b.equiv d (Equiv.refl _)
  have he : ∀ i, T (b i) = d i := by simp [T]
  have ht := maps_of_good hb h hd h' he
  exact ⟨T,ht,fun S hS => unique_up_to_factor dim dim hp hq hS ht⟩

/-- The projective lines are exactly the equations with nonzero coefficients.
Interchanging the coefficient triple and the point preserves incidence. -/
theorem duality (x y z : V K) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    (∃ L : Set (ℙ K (V K)), Dimension.HasDim L 1 ∧
      Projectivization.mk K x hx ∈ L ∧ Projectivization.mk K y hy ∈ L ∧
      Projectivization.mk K z hz ∈ L) ↔
    ∃ p : ℙ K (V K), p ∈ line x ∧ p ∈ line y ∧ p ∈ line z := by
  have flip {u v : V K} (hu : u ≠ 0) (hv : v ≠ 0) :
      Projectivization.mk K u hu ∈ line v ↔ Projectivization.mk K v hv ∈ line u := by
    rw [mem_line hu, mem_line hv, mul_comm (v 0), mul_comm (v 1), mul_comm (v 2)]
  constructor
  · rintro ⟨L,hL,h1,h2,h3⟩
    obtain ⟨u,hu,rfl⟩ := exists_line hL
    exact ⟨_,(flip hx hu).mp h1,(flip hy hu).mp h2,(flip hz hu).mp h3⟩
  · rintro ⟨p,h1,h2,h3⟩
    obtain ⟨u,hu,rfl⟩ := IsPt.exists p
    exact ⟨_,line_hasDim hu,(flip hu hx).mp h1,(flip hu hy).mp h2,(flip hu hz).mp h3⟩

section Desargues
variable {W : Type*} [AddCommGroup W] [Module K W]

/-- Side AB and the corresponding side A'B' are lines and are distinct. -/
def Sides (A B A' B' : ℙ K W) : Prop :=
  A ≠ B ∧ A' ≠ B' ∧ A.submodule ⊔ B.submodule ≠ A'.submodule ⊔ B'.submodule

def Meet (A B A' B' X : ℙ K W) : Prop :=
  X.submodule ≤ A.submodule ⊔ B.submodule ∧ X.submodule ≤ A'.submodule ⊔ B'.submodule

private lemma Sides.inter (hW : finrank K W = 3) {A B A' B' : ℙ K W}
    (h : Sides A B A' B') : ∃! X, Meet A B A' B' X :=
  meet hW (finrank_sup h.1) (finrank_sup h.2.1) h.2.2

private lemma shared {A B : ℙ K W} (hne : A ≠ B) {v : W}
    (ha : v ∈ A.submodule) (hb : v ∈ B.submodule) : v = 0 := by
  by_contra hn
  let P := Projectivization.mk K v hn
  have h : IsPt P v := ⟨hn,rfl⟩
  have e (X : ℙ K W) (hx : v ∈ X.submodule) : P = X := by
    apply Projectivization.submodule_injective
    exact Submodule.eq_of_le_of_finrank_eq ((h.le_iff _).2 hx)
      (P.finrank_submodule.trans X.finrank_submodule.symm)
  exact hne ((e A ha).symm.trans (e B hb))

private lemma sidePoint {A B A' B' X : ℙ K W} (h : Sides A B A' B')
    (hx : Meet A B A' B' X) {a b a' b' : W} (ha : a ∈ A.submodule)
    (hb : b ∈ B.submodule) (ha' : a' ∈ A'.submodule) (hb' : b' ∈ B'.submodule)
    (e : a+a' = b+b') (hn : a+a' ≠ 0) : IsPt X (a-b) := by
  have ne : a-b ≠ 0 := by
    intro he
    have hab := sub_eq_zero.mp he
    have hab' : a' = b' := add_left_cancel (hab ▸ e : b+a' = b+b')
    exact hn (by rw [shared h.1 ha (hab.symm ▸ hb),shared h.2.1 ha' (hab'.symm ▸ hb'),zero_add])
  refine ⟨ne,Desargues.common_unique (finrank_sup h.1) (finrank_sup h.2.1)
    h.2.2 hx.1 hx.2 ?_ ?_⟩
  · rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
    exact Submodule.mem_sup.mpr ⟨a,ha,-b,B.submodule.neg_mem hb, (sub_eq_add_neg a b).symm⟩
  · rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
    exact Submodule.mem_sup.mpr ⟨-a',A'.submodule.neg_mem ha',b',hb',
      by linear_combination (norm := module) -e⟩

/-- Allows a centre equal to a corner, or matching corners that coincide.
When all three intersections are different, represent O by three sums.
Either summand can be zero. Their differences telescope. -/
theorem triangles (hW : finrank K W = 3) (O A A' B B' C C' : ℙ K W)
    (ha : ∃ L : Submodule K W, finrank K L = 2 ∧ O.submodule ≤ L ∧
      A.submodule ≤ L ∧ A'.submodule ≤ L)
    (hb : ∃ M : Submodule K W, finrank K M = 2 ∧ O.submodule ≤ M ∧
      B.submodule ≤ M ∧ B'.submodule ≤ M)
    (hc : ∃ N : Submodule K W, finrank K N = 2 ∧ O.submodule ≤ N ∧
      C.submodule ≤ N ∧ C'.submodule ≤ N)
    (ab : Sides A B A' B') (bc : Sides B C B' C') (ca : Sides C A C' A') :
    (∃! X, Meet A B A' B' X) ∧ (∃! Y, Meet B C B' C' Y) ∧ (∃! Z, Meet C A C' A' Z) ∧
    ∀ X Y Z, Meet A B A' B' X → Meet B C B' C' Y → Meet C A C' A' Z →
      ∃ L : Submodule K W, finrank K L = 2 ∧ X.submodule ≤ L ∧ Y.submodule ≤ L ∧ Z.submodule ≤ L := by
  refine ⟨ab.inter hW,bc.inter hW,ca.inter hW,?_⟩
  intro X Y Z hx hy hz
  by_cases xy : X = Y
  · subst Y
    by_cases xz : X = Z
    · subst Z; exact ⟨_,finrank_sup ab.1,hx.1,hx.1,hx.1⟩
    exact ⟨_,finrank_sup xz,le_sup_left,le_sup_left,le_sup_right⟩
  refine ⟨_,finrank_sup xy,le_sup_left,le_sup_right,?_⟩
  by_cases xz : X = Z
  · subst Z; exact le_sup_left
  by_cases yz : Y = Z
  · subst Z; exact le_sup_right
  have aa : A ≠ A' := by
    rintro rfl
    exact xz (((ab.inter hW).unique hx ⟨le_sup_left,le_sup_left⟩).trans
      ((ca.inter hW).unique ⟨le_sup_right,le_sup_right⟩ hz))
  have bb : B ≠ B' := by
    rintro rfl
    exact xy (((ab.inter hW).unique hx ⟨le_sup_right,le_sup_right⟩).trans
      ((bc.inter hW).unique ⟨le_sup_left,le_sup_left⟩ hy))
  have cc : C ≠ C' := by
    rintro rfl
    exact yz (((bc.inter hW).unique hy ⟨le_sup_right,le_sup_right⟩).trans
      ((ca.inter hW).unique ⟨le_sup_left,le_sup_left⟩ hz))
  obtain ⟨o,ho⟩ := IsPt.exists O
  obtain ⟨L,hl,ol,al,al'⟩ := ha
  obtain ⟨M,hm,om,bm,bm'⟩ := hb
  obtain ⟨N,hn,on',cn,cn'⟩ := hc
  rw [eq_sup hl al al' aa, ho.le_iff, Submodule.mem_sup] at ol
  rw [eq_sup hm bm bm' bb, ho.le_iff, Submodule.mem_sup] at om
  rw [eq_sup hn cn cn' cc, ho.le_iff, Submodule.mem_sup] at on'
  obtain ⟨a,ha,a',ha',ea⟩ := ol
  obtain ⟨b,hb,b',hb',eb⟩ := om
  obtain ⟨c,hc,c',hc',ec⟩ := on'
  have r := sidePoint ab hx ha hb ha' hb' (ea.trans eb.symm) (by rw [ea]; exact ho.ne_zero)
  have p := sidePoint bc hy hb hc hb' hc' (eb.trans ec.symm) (by rw [eb]; exact ho.ne_zero)
  have q := sidePoint ca hz hc ha hc' ha' (ec.trans ea.symm) (by rw [ec]; exact ho.ne_zero)
  exact (q.le_sup_iff r p).2 ⟨-1,-1,by module⟩
end Desargues

section Pascal
open Arche.Lessons.ProjectivePlanes.Pascal (Apart hexagon join)
open QuadraticMap
local notation "Plane" => ℙ ℝ (V ℝ)

private noncomputable def circle : QuadraticForm ℝ (V ℝ) :=
  QuadraticMap.proj 0 0 + QuadraticMap.proj 1 1 - QuadraticMap.proj 2 2

private lemma circle_eq (p : V ℝ) :
    circle p = p 0 ^ 2 + p 1 ^ 2 - p 2 ^ 2 := by simp [circle,pow_two]

private lemma smooth {p : V ℝ} (hn : p ≠ 0) : circle.polarBilin p ≠ 0 := by
  intro he
  have vanish (x : V ℝ) : polar circle p x = 0 := LinearMap.congr_fun he x
  have u := vanish ![1,0,0]
  have v := vanish ![0,1,0]
  have w := vanish ![0,0,1]
  simp [polar,circle_eq] at u v w
  apply hn
  ext i
  fin_cases i <;> simp <;> linarith

private lemma irreducibleCircle :
    ¬ ∃ l m : V ℝ →ₗ[ℝ] ℝ, ∀ x, circle x = l x * m x := by
  rintro ⟨l,m,h⟩
  have inj : Function.Injective (l.prod m) := by
    intro x y he
    have e : l (x-y) = 0 ∧ m (x-y) = 0 := by
      rw [map_sub,map_sub,sub_eq_zero,sub_eq_zero]
      exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
    by_contra hn
    apply smooth (sub_ne_zero.mpr hn)
    ext z
    change polar circle (x-y) _ = 0
    simp [polar,h,map_add,e.1,e.2]
  have := LinearMap.finrank_le_finrank_of_injective inj
  norm_num [V] at this

private lemma distinct {p q : Plane} (h : p ≠ q) : Apart p.rep q.rep := by
  intro c e
  have hu : IsPt p p.rep := ⟨p.rep_ne_zero,p.mk_rep.symm⟩
  have hv : IsPt q q.rep := ⟨q.rep_ne_zero,q.mk_rep.symm⟩
  exact h ((show IsPt p (c • q.rep) from e ▸ hu).of_smul.eq hv)

def OnCircle (p : Plane) := p.rep 0 ^ 2 + p.rep 1 ^ 2 = p.rep 2 ^ 2

private lemma onCircle {p : Plane} (h : OnCircle p) : circle p.rep = 0 :=
  (circle_eq _).trans (sub_eq_zero.mpr h)

private lemma joined {p q x : Plane}
    (h : x.submodule ≤ p.submodule ⊔ q.submodule) : join p.rep q.rep x.rep := by
  have rep (r : Plane) : IsPt r r.rep := ⟨r.rep_ne_zero,r.mk_rep.symm⟩
  obtain ⟨a,b,e⟩ := ((rep x).le_sup_iff (rep p) (rep q)).mp h
  exact ⟨a,b,e.symm⟩

/-- After putting p at the exceptional point [0:0:1], a line through
p and q has only p and q on the conic. -/
private lemma third {p q x : Plane} (hp : OnCircle p) (hq : OnCircle q)
    (hx : OnCircle x) (qp : q ≠ p) (xp : x ≠ p) (xq : x ≠ q)
    (h : x.submodule ≤ p.submodule ⊔ q.submodule) : False := by
  obtain ⟨a,b,e⟩ := joined h
  have ha : a ≠ 0 := by
    intro ha
    rw [ha,zero_smul,zero_add] at e
    exact distinct xq b e
  have hb : b ≠ 0 := by
    intro hb
    rw [hb,zero_smul,add_zero] at e
    exact distinct xp a e
  obtain ⟨T,h0,h1,curve⟩ := Arche.Lessons.ProjectivePlanes.Pascal.normal circle p.rep
    p.rep_ne_zero (onCircle hp) (smooth p.rep_ne_zero) irreducibleCircle
  have h2 : T p.rep 2 ≠ 0 := by
    intro h2
    exact p.rep_ne_zero (T.injective (by rw [map_zero]; ext i; fin_cases i <;> assumption))
  obtain ⟨t,s,hs,eq⟩ := Arche.Lessons.ProjectivePlanes.Pascal.affine T p.rep p.rep_ne_zero
    h0 h1 q.rep (distinct qp) (curve _ (onCircle hq))
  have g := curve _ (onCircle hx)
  rw [e,map_add,map_smul,map_smul,eq] at g
  simp [Arche.Lessons.ProjectivePlanes.Pascal.Q, Arche.Lessons.ProjectivePlanes.Pascal.pt,
    h0,h1] at g
  have ne : a*b*s*T p.rep 2 ≠ 0 := by exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hs) h2
  apply ne
  linear_combination g

private lemma opposite {p q r s : Plane} (hp : OnCircle p) (hq : OnCircle q)
    (hr : OnCircle r) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (rs : r ≠ s) :
    ∃! X, Meet p q r s X := by
  apply Sides.inter (by simp [V])
  refine ⟨pq,rs,fun e => third hp hq hr pq.symm pr.symm qr.symm ?_⟩
  rw [e]
  exact le_sup_left

/-- Pascal on the real circle in homogeneous coordinates. Each of the
opposite sides meets in a unique point, and one nonzero linear form
vanishes on all three points, including intersections at infinity. -/
theorem pascal (u : Fin 6 → Plane) (inj : Function.Injective u) (h : ∀ i, OnCircle (u i)) :
    (∃! X, Meet (u 0) (u 1) (u 3) (u 4) X) ∧
    (∃! Y, Meet (u 1) (u 2) (u 4) (u 5) Y) ∧
    (∃! Z, Meet (u 2) (u 3) (u 0) (u 5) Z) ∧
    ∃ L : V ℝ →ₗ[ℝ] ℝ, L ≠ 0 ∧ ∀ X,
      Meet (u 0) (u 1) (u 3) (u 4) X ∨ Meet (u 1) (u 2) (u 4) (u 5) X ∨
      Meet (u 2) (u 3) (u 0) (u 5) X → L X.rep = 0 := by
  refine ⟨opposite (h 0) (h 1) (h 3) ?_ ?_ ?_ ?_,opposite (h 1) (h 2) (h 4) ?_ ?_ ?_ ?_,
    opposite (h 2) (h 3) (h 0) ?_ ?_ ?_ ?_,?_⟩
  all_goals try exact inj.ne (by decide)
  have f := hexagon circle (u 0).rep (u 1).rep (u 2).rep (u 3).rep (u 4).rep (u 5).rep
    (u 0).rep_ne_zero (smooth (u 0).rep_ne_zero) irreducibleCircle
  have g (i) := onCircle (h i)
  obtain ⟨L,hn,hl⟩ := f (by simp [g]) (by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.pairwise_nil, and_true, forall_eq_or_imp, forall_eq]
    repeat' first | constructor | exact distinct (inj.ne (by decide)))
  refine ⟨L,hn,fun X e => hl _ X.rep_ne_zero ?_⟩
  exact e.imp (fun a => ⟨joined a.1,joined a.2⟩)
    (Or.imp (fun a => ⟨joined a.1,joined a.2⟩) (fun a => ⟨joined a.1,joined a.2⟩))

end Pascal
end Arche.Lessons.Astra.TreatisesNew.Horizon
