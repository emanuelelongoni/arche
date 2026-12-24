import Mathlib
namespace Arche.Lessons.ProjectivePlanes.Pascal
open Polynomial
variable {K : Type*} [Field K]
-- Put p₁=(0:0:1), Q=xz-y². The other vertices are (1:t:t²).
abbrev Pt (K : Type*) := Fin 3 → K
def Q (p : Pt K) := p 0*p 2-p 1^2
def ray (a : K) (p : Pt K) := p 1-a*p 0
def chord (a b : K) (p : Pt K) := p 2-(a+b)*p 1+a*b*p 0
def pt (t : K) : Pt K := ![1,t,t^2]
lemma restrictLine (a b t : K) :
    ray a (pt t) = t-a ∧ chord a b (pt t) = (t-a)*(t-b) := by
  simp [ray,chord,pt]; ring

lemma charts (p : Pt K) (hp : p ≠ 0) (h : Q p = 0) :
    (p 0 = 0 ∧ p 1 = 0 ∧ p 2 ≠ 0) ∨ ∃ t, p 0 ≠ 0 ∧ p 1 = t*p 0 ∧ p 2 = t^2*p 0 := by
  unfold Q at h
  by_cases hx : p 0 = 0
  · have hy : p 1 = 0 := by simpa [hx] using h
    exact .inl ⟨hx,hy,fun hz => hp (by ext i; fin_cases i <;> simp [hx,hy,hz])⟩
  · exact .inr ⟨p 1/p 0,hx,by field_simp,by field_simp; linear_combination h⟩

def first (a b c d e : K) (p : Pt K) := ray a p*chord b c p*chord d e p
def second (a b c d e : K) (p : Pt K) := chord a b p*chord c d p*ray e p
noncomputable def pull (a b c d e : K) := (X-C a)*(X-C b)*(X-C c)*(X-C d)*(X-C e)
lemma restrictions (a b c d e t : K) :
    first a b c d e (pt t) = (pull a b c d e).eval t ∧
    second a b c d e (pt t) = (pull a b c d e).eval t := by
  simp only [eval_mul,eval_sub,eval_X,eval_C,first,second,pull,(restrictLine _ _ _).2,show ∀ x, ray x (pt t) = t-x from
    fun x => (restrictLine x x t).1]
  constructor <;> ring

lemma seventh [Infinite K] (a b c d e : K) (nd : [a,b,c,d,e].Nodup) :
    ∃ k : K, k ≠ 0 ∧ pull a b c d e - C k * pull a b c d e = 0 := by
  classical
  obtain ⟨r,hr⟩ := Infinite.exists_notMem_finset [a,b,c,d,e].toFinset
  let P := pull a b c d e
  have nr : P.eval r ≠ 0 := by
    simp [P,pull,sub_eq_zero] at *
    tauto
  let k := first a b c d e (pt r) / second a b c d e (pt r)
  have hk : k = P.eval r / P.eval r := by
    unfold k
    rw [(restrictions a b c d e r).1,(restrictions a b c d e r).2]
  refine ⟨k,by rw [hk]; exact div_ne_zero nr nr,?_⟩
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ [r,a,b,c,d,e].toFinset
  · intro t ht
    simp at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
    · simp [hk,div_self nr]
    all_goals simp [pull]
  · have nd' : [r,a,b,c,d,e].Nodup := List.nodup_cons.mpr ⟨by simpa using hr,nd⟩
    rw [List.toFinset_card_of_nodup nd']
    change _ < 6
    unfold pull
    compute_degree!

-- Before cancellation work over a polynomial ring so x remains a non-zero-divisor.
-- Replacing xz by y² changes each scaled chord by Q.
section
variable {R : Type*} [CommRing R]
def U (x y a : R) := y-a*x
def D (x y z a b : R) := z-(a+b)*y+a*b*x
lemma substitute (x y z a b : R) :
    x*D x y z a b = (x*z-y^2)+U x y a*U x y b := by
  unfold U D; ring

lemma scaled (x y z a b c d e : R) :
    x^3*(U x y a*D x y z b c*D x y z d e-D x y z a b*D x y z c d*U x y e) =
    x^3*((x*z-y^2)*((c-a)*D x y z d e+(e-c)*D x y z a b)) := by
  let A := U x y a
  let B := U x y b
  let C' := U x y c
  let D' := U x y d
  let E := U x y e
  let q := x*z-y^2
  have reduce :
      x^3*(A*D x y z b c*D x y z d e-D x y z a b*D x y z c d*E) =
      x*(A*(x*D x y z b c)*(x*D x y z d e)-(x*D x y z a b)*(x*D x y z c d)*E) := by ring
  rw [reduce,substitute,substitute,substitute,substitute]
  have remainder : A*(B*C')*(D'*E) - (A*B)*(C'*D')*E = 0 := by ring
  have quotient :
      A*(q+B*C')*(q+D'*E)-(q+A*B)*(q+C'*D')*E =
      q*(A*(q+B*C'+D'*E)-(q+A*B+C'*D')*E) := by linear_combination remainder
  rw [quotient]
  simp only [A,B,C',D',E,U,D,q]
  ring

lemma cancelX (x y z a b c d e : K) :
    U x y a*D x y z b c*D x y z d e-D x y z a b*D x y z c d*U x y e =
    (x*z-y^2)*((c-a)*D x y z d e+(e-c)*D x y z a b) := by
  have h := scaled X (C y) (C z) (C a) (C b) (C c) (C d) (C e)
  have f := mul_left_cancel₀ (pow_ne_zero 3 (X_ne_zero (R:=K))) h
  simpa [U,D,mul_comm z x] using congrArg (Polynomial.eval x) f
end

def m (a b c d e : K) (p : Pt K) :=
  (c-a)*chord d e p+(e-c)*chord a b p

lemma factor [Infinite K] (a b c d e : K) (nd : [a,b,c,d,e].Nodup) :
    ∃ k : K, k ≠ 0 ∧ ∀ p, first a b c d e p-k*second a b c d e p = Q p*m a b c d e p := by
  obtain ⟨k,nk,h⟩ := seventh a b c d e nd
  have np : pull a b c d e ≠ 0 := by unfold pull; repeat' first | apply mul_ne_zero | apply X_sub_C_ne_zero
  have one : k = 1 := by
    apply C_injective (R:=K)
    rw [map_one]
    exact mul_right_cancel₀ np (by rw [one_mul]; exact (sub_eq_zero.mp h).symm)
  refine ⟨k,nk,fun p => ?_⟩
  rw [one,one_mul]
  exact cancelX (p 0) (p 1) (p 2) a b c d e

/-- geo.projective.pascal.proof. A single nonzero linear equation for all opposite intersections. -/
theorem pascal [Infinite K] (a b c d e : K) (nd : [a,b,c,d,e].Nodup) :
    ∃ L : Pt K →ₗ[K] K, L ≠ 0 ∧ ∀ p ≠ 0,
    ((ray a p = 0 ∧ chord c d p = 0) ∨ (chord a b p = 0 ∧ chord d e p = 0) ∨
    (chord b c p = 0 ∧ ray e p = 0)) → L p = 0 := by
  obtain ⟨k,_,fac⟩ := factor a b c d e nd
  let L : Pt K →ₗ[K] K :=
    { toFun := m a b c d e
      map_add' := by intros; simp [m,chord]; ring
      map_smul' := by intros; simp [m,chord]; ring }
  simp at nd
  refine ⟨L,?_,?_⟩
  · intro z
    have h := DFunLike.congr_fun z ![0,0,1]
    simp [L,m,chord] at h
    exact nd.1.2.2.2 (by linear_combination -h)
  intro p hp pair
  have zero : Q p*m a b c d e p = 0 := by
    rw [← fac]
    rcases pair with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩ <;> simp [first,second,u,v]
  apply (mul_eq_zero.mp zero).resolve_left
  intro h
  rcases charts p hp h with ⟨x,y,z⟩|⟨t,x,y,z⟩
  · simp [chord,x,y,z] at pair
  have ch (u v : K) : chord u v p = (t-u)*(t-v)*p 0 := by
    rw [chord,y,z]; ring
  have ra (u : K) : ray u p = (t-u)*p 0 := by rw [ray,y]; ring
  simp [ch,ra,x,sub_eq_zero] at pair
  grind

open LinearMap Module Submodule QuadraticMap
def q (a b c s t : K) := a*s^2+b*s*t+c*t^2
abbrev Plane (K : Type*) := Fin 3 → K

lemma coordinates (Q : QuadraticForm K (Plane K)) (p : Plane K) (np : p ≠ 0)
    (hp : Q p = 0) (smooth : Q.polarBilin p ≠ 0) :
    ∃ (E : Plane K ≃ₗ[K] Plane K) (a b c : K), E ![0,0,1] = p ∧
      ∀ x : Plane K, Q (E x) = x 0*x 2 + q a b c (x 0) (x 1) := by
  let L := Q.polarBilin p
  have lp : L p = 0 := by change polar Q p p = 0; rw [Q.polar_self,hp,smul_zero]
  obtain ⟨w,hw⟩ : ∃ w, L w ≠ 0 := by
    by_contra! h
    exact smooth (LinearMap.ext h)
  let u := (L w)⁻¹ • w
  have lu : L u = 1 := by simp [u,hw]
  have outside : ¬ LinearMap.ker L ≤ K ∙ p := by
    intro h
    have d := Submodule.finrank_mono h
    rw [finrank_span_singleton np] at d
    have r := L.finrank_range_add_finrank_ker
    have s := (LinearMap.range L).finrank_le
    simp at r s
    omega
  obtain ⟨v,hv,nv⟩ := Set.not_subset.mp outside
  have lv : L v = 0 := hv
  let F : Plane K →ₗ[K] Plane K :=
    { toFun := fun x => x 0 • u + x 1 • v + x 2 • p
      map_add' := by intros; simp [add_smul]; abel
      map_smul' := by intros; simp [smul_add,mul_smul] }
  have inj : Function.Injective F := by
    rw [← ker_eq_bot,eq_bot_iff]
    intro x hx
    have z : x 0 • u + x 1 • v + x 2 • p = 0 := hx
    have h0 := congrArg L z
    simp [lu,lv,lp] at h0
    rw [h0,zero_smul,zero_add] at z
    have h1 : x 1 = 0 := by
      by_contra n
      apply nv
      change v ∈ K ∙ p
      rw [mem_span_singleton]
      refine ⟨(x 1)⁻¹ * (-x 2),?_⟩
      rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_left z,inv_smul_smul₀ n]
    rw [h1,zero_smul,zero_add] at z
    have h2 := (smul_eq_zero.mp z).resolve_right np
    change x = 0
    ext i; fin_cases i <;> simp [h0,h1,h2]
  refine ⟨LinearEquiv.ofInjectiveEndo F inj,Q u,polar Q u v,Q v,?_,?_⟩
  · change F ![0,0,1] = p
    simp [F]
  intro x
  change Q (x 0 • u + x 1 • v + x 2 • p) = _
  change polar Q p u = 1 at lu
  change polar Q p v = 0 at lv
  rw [add_comm,QuadraticMap.map_add Q,QuadraticMap.map_add Q (x 0 • u)]
  simp only [Q.map_smul,Q.polar_smul_left,Q.polar_add_right,Q.polar_smul_right,
    lu,lv,hp,smul_eq_mul,q]
  ring


lemma normal (F : QuadraticForm K (Pt K)) (p : Pt K) (np : p ≠ 0)
    (hp : F p = 0) (smooth : F.polarBilin p ≠ 0)
    (irr : ¬ ∃ l m : Pt K →ₗ[K] K, ∀ x, F x = l x*m x) :
    ∃ E : Pt K ≃ₗ[K] Pt K, (E p) 0 = 0 ∧ (E p) 1 = 0 ∧
      ∀ x, F x = 0 → Q (E x) = 0 := by
  obtain ⟨B,a,b,c,bp,eq⟩ := coordinates F p np hp smooth
  have nc : c ≠ 0 := by
    rintro rfl
    let l (i : Fin 3) : Pt K →ₗ[K] K := (LinearMap.proj i).comp B.symm.toLinearMap
    apply irr
    refine ⟨l 0,l 2 + a • l 0 + b • l 1,?_⟩
    intro w
    obtain ⟨x,rfl⟩ := B.surjective w
    simp [eq,l,q]; ring
  let G : Pt K →ₗ[K] Pt K :=
    { toFun := fun x => ![x 0,x 1,-(x 2+a*x 0+b*x 1)/c]
      map_add' := by intros; ext i; fin_cases i <;> simp; ring
      map_smul' := by intros; ext i; fin_cases i <;> simp; ring }
  have inj : Function.Injective G := by
    intro x y h
    have e : x 0 = y 0 := congrFun h 0
    have f : x 1 = y 1 := congrFun h 1
    have g := congrFun h 2
    simp [G,e,f,div_left_inj₀ nc] at g
    ext i; fin_cases i <;> assumption
  refine ⟨B.symm.trans (LinearEquiv.ofInjectiveEndo G inj),?_,?_,?_⟩
  · rw [← bp]; simp [LinearEquiv.ofInjectiveEndo,G]
  · rw [← bp]; simp [LinearEquiv.ofInjectiveEndo,G]
  intro w
  obtain ⟨x,rfl⟩ := B.surjective w
  rw [eq]
  intro h
  change Q (G (B.symm (B x))) = 0
  rw [B.symm_apply_apply]
  simp [Q,G]
  field_simp
  unfold q at h
  linear_combination -h

def join (a b x : Pt K) := ∃ i j : K, x = i • a + j • b
def Apart (x y : Pt K) := ∀ k : K, x ≠ k • y

lemma affine (E : Pt K ≃ₗ[K] Pt K) (p : Pt K) (np : p ≠ 0)
    (h0 : E p 0 = 0) (h1 : E p 1 = 0) (x : Pt K) (hx : Apart x p)
    (h : Q (E x) = 0) : ∃ t : K, ∃ s ≠ (0:K), E x = s • pt t := by
  have nx : E x ≠ 0 := by simpa using hx 0
  rcases charts _ nx h with ⟨a,b,_⟩|⟨t,n,y,z⟩
  · have nz : E p 2 ≠ 0 := by
      intro c
      exact (map_ne_zero_iff E E.injective).mpr np (by ext i; fin_cases i <;> simp [h0,h1,c])
    exfalso
    apply hx (E x 2/E p 2)
    apply E.injective
    rw [map_smul]
    ext i; fin_cases i <;> simp [h0,h1,a,b,nz]
  · exact ⟨t,_,n,by ext i; fin_cases i <;> simp [pt,y,z,mul_comm]⟩

set_option maxHeartbeats 600000 in
/-- geo.projective.pascal.proof for arbitrary vertices, with joins expressed by spans. -/
theorem hexagon [Infinite K] (F : QuadraticForm K (Pt K)) (p A B C D E : Pt K)
    (np : p ≠ 0) (smooth : F.polarBilin p ≠ 0)
    (irr : ¬ ∃ l m : Pt K →ₗ[K] K, ∀ x, F x = l x*m x)
    (onF : ∀ x ∈ [A,B,C,D,E,p], F x = 0)
    (distinct : [A,B,C,D,E,p].Pairwise Apart) :
    ∃ L : Pt K →ₗ[K] K, L ≠ 0 ∧ ∀ x ≠ 0,
      ((join p A x ∧ join C D x) ∨ (join A B x ∧ join D E x) ∨
      (join B C x ∧ join p E x)) → L x = 0 := by
  obtain ⟨T,h0,h1,curve⟩ := normal F p np (onF p (by simp)) smooth irr
  simp at distinct
  have get := affine T p np h0 h1
  obtain ⟨a,sA,nA,eA⟩ := get A (by tauto) (curve _ (onF _ (by simp)))
  obtain ⟨b,sB,nB,eB⟩ := get B (by tauto) (curve _ (onF _ (by simp)))
  obtain ⟨c,sC,nC,eC⟩ := get C (by tauto) (curve _ (onF _ (by simp)))
  obtain ⟨d,sD,nD,eD⟩ := get D (by tauto) (curve _ (onF _ (by simp)))
  obtain ⟨e,sE,nE,eE⟩ := get E (by tauto) (curve _ (onF _ (by simp)))
  have diff {u v : Pt K} {s t a b : K} (h : Apart u v) (nt : t ≠ 0)
      (hu : T u = s • pt a) (hv : T v = t • pt b) : a ≠ b := by
    rintro rfl
    apply h (s/t)
    apply T.injective
    rw [map_smul,hu,hv,smul_smul,div_mul_cancel₀ _ nt]
  have nd : [a,b,c,d,e].Nodup := by
    simp
    exact ⟨⟨diff distinct.1.1 nB eA eB,
      diff distinct.1.2.1 nC eA eC,
      diff distinct.1.2.2.1 nD eA eD,
      diff distinct.1.2.2.2.1 nE eA eE⟩,
      ⟨diff distinct.2.1.1 nC eB eC,
      diff distinct.2.1.2.1 nD eB eD,
      diff distinct.2.1.2.2.1 nE eB eE⟩,
      ⟨diff distinct.2.2.1.1 nD eC eD,
      diff distinct.2.2.1.2.1 nE eC eE⟩,
      diff distinct.2.2.2.1.1 nE eD eE⟩
  obtain ⟨L,nL,inc⟩ := pascal a b c d e nd
  refine ⟨L.comp T.toLinearMap,fun z => nL (LinearMap.ext fun y => ?_),?_⟩
  · obtain ⟨x,rfl⟩ := T.surjective y
    exact DFunLike.congr_fun z x
  intro x nx pair
  apply inc (T x) (by simpa using nx)
  have R {u : Pt K} {s a : K} (hu : T u = s • pt a) (j : join p u x) :
      ray a (T x) = 0 := by
    obtain ⟨i,k,rfl⟩ := j
    simp [ray,hu,h0,h1,pt]; ring
  have S {u v : Pt K} {s t a b : K} (hu : T u = s • pt a) (hv : T v = t • pt b)
      (j : join u v x) : chord a b (T x) = 0 := by
    obtain ⟨i,k,rfl⟩ := j
    simp [chord,hu,hv,pt]; ring
  rcases pair with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · exact .inl ⟨R eA u,S eC eD v⟩
  · exact .inr (.inl ⟨S eA eB u,S eD eE v⟩)
  · exact .inr (.inr ⟨S eB eC u,R eE v⟩)
end Arche.Lessons.ProjectivePlanes.Pascal
