import Mathlib
namespace Arche.Lessons.ProjectivePlanes.FivePoints
open LinearMap Module
variable {K : Type*} [Field K]
-- Use a projective frame with the first two points on a trisecant if there is one.
-- First three independent points are coordinate vertices. The fourth is (1,1,t)
-- with t = 0 or 1, and the fifth is (u,v,1).
abbrev Quad (K : Type*) := Fin 6 → K
def eval (x y z : K) (q : Quad K) :=
  q 0*x^2 + q 1*y^2 + q 2*z^2 + q 3*x*y + q 4*x*z + q 5*y*z

def conditions (t u v : K) : Quad K →ₗ[K] (Fin 5 → K) where
  toFun q := ![q 0,q 1,q 2,eval 1 1 t q,eval u v 1 q]
  map_add' := by intros; ext i; fin_cases i <;> simp [eval] <;> ring
  map_smul' := by intros; ext i; fin_cases i <;> simp [eval] <;> ring

lemma existence (t u v : K) : ∃ q ≠ 0, conditions t u v q = 0 := by
  have h : ker (conditions t u v) ≠ ⊥ :=
    ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨q,hq,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨q,hn,hq⟩

lemma equations {q : Quad K} {t u v : K} (h : conditions t u v q = 0) :
    q 0 = 0 ∧ q 1 = 0 ∧ q 2 = 0 ∧ q 3 + q 4*t + q 5*t = 0 ∧
    q 3*u*v + q 4*u + q 5*v = 0 := by
  have a : q 0 = 0 := congrFun h 0
  have b : q 1 = 0 := congrFun h 1
  have c : q 2 = 0 := congrFun h 2
  have d : eval 1 1 t q = 0 := congrFun h 3
  have e : eval u v 1 q = 0 := congrFun h 4
  exact ⟨a,b,c,by simpa [eval,a,b,c] using d,by simpa [eval,a,b,c] using e⟩

-- On z=0 the restriction is just q₃xy. Its third zero leaves z(q₄x+q₅y).
lemma residual {q : Quad K} {u v : K} (h : conditions 0 u v q = 0) :
    q = ![0,0,0,0,q 4,q 5] ∧ q 4*u + q 5*v = 0 := by
  obtain ⟨a,b,c,d,e⟩ := equations h
  simp at d
  exact ⟨by ext i; fin_cases i <;> simp [a,b,c,d],by simpa [d] using e⟩

lemma thirdZero {q : Quad K} {u v : K} (h : conditions 1 u v q = 0)
    (diff : u ≠ v) (r : q 3 = 0) : q = 0 := by
  obtain ⟨a,b,c,d,e⟩ := equations h
  have f : q 4 = 0 := (mul_eq_zero.mp (show q 4*(u-v)=0 by
    linear_combination e - v*d + (v-u*v)*r)).resolve_right (sub_ne_zero.mpr diff)
  simp [r,f] at d
  ext i; fin_cases i <;> simp [a,b,c,r,f,d]

/-- geo.projective.five-points.proof in coordinates adapted to the two incidence cases. -/
theorem five (t u v : K) (cases : (t = 0 ∧ (u ≠ 0 ∨ v ≠ 0)) ∨ (t = 1 ∧ u ≠ v)) :
    (∃ q ≠ 0, conditions t u v q = 0) ∧
    ∀ q p, q ≠ 0 → p ≠ 0 → conditions t u v q = 0 → conditions t u v p = 0 →
      ∃ k : K, p = k • q := by
  refine ⟨existence t u v, ?_⟩
  intro q p nq _ h g
  rcases cases with ⟨rfl,ne⟩ | ⟨rfl,ne⟩
  · obtain ⟨a,b⟩ := residual h
    obtain ⟨c,d⟩ := residual g
    have cross : p 4*q 5 - p 5*q 4 = 0 := by
      rcases ne with hu|hv
      · apply (mul_eq_zero.mp (show (p 4*q 5 - p 5*q 4)*u=0 by
          linear_combination q 5*d - p 5*b)).resolve_right hu
      · apply (mul_eq_zero.mp (show (p 4*q 5 - p 5*q 4)*v=0 by
          linear_combination p 4*b - q 4*d)).resolve_right hv
    by_cases hn : q 4 = 0
    · have hm : q 5 ≠ 0 := by
        intro hz
        apply nq
        rw [a,hn,hz]
        ext i; fin_cases i <;> rfl
      refine ⟨p 5/q 5, ?_⟩
      rw [a,c]
      ext i; fin_cases i <;> simp <;> field_simp; linear_combination cross
    · refine ⟨p 4/q 4, ?_⟩
      rw [a,c]
      ext i; fin_cases i <;> simp <;> field_simp; linear_combination -cross
  · have hn : q 3 ≠ 0 := fun hz => nq (thirdZero h ne hz)
    let k := p 3/q 3
    have hR : conditions 1 u v (p - k • q) = 0 := by simp [g,h]
    exact ⟨k, sub_eq_zero.mp (thirdZero hR ne (by simp [k,hn]))⟩
abbrev P (K : Type*) := Fin 3 → K
def On (a b c : P K) := ∃ i j : K, c = i • a + j • b
def Apart (a b : P K) := ∀ i : K, a ≠ i • b
def axes (a b c : P K) : P K →ₗ[K] P K where
  toFun x := x 0 • a + x 1 • b + x 2 • c
  map_add' := by intros; simp [add_smul]; abel
  map_smul' := by intros; simp [smul_add,mul_smul]

lemma frame (a b c : P K) (na : a ≠ 0) (nb : Apart b a) (nc : ¬ On a b c) :
    ∃ T : P K ≃ₗ[K] P K, T a = ![1,0,0] ∧ T b = ![0,1,0] ∧ T c = ![0,0,1] := by
  have inj : Function.Injective (axes a b c) := by
    rw [← ker_eq_bot,eq_bot_iff]
    intro x hx
    have z : x 0 • a + x 1 • b + x 2 • c = 0 := hx
    have h2 : x 2 = 0 := by
      by_contra n
      apply nc
      refine ⟨-(x 2)⁻¹*x 0,-(x 2)⁻¹*x 1,?_⟩
      rw [mul_smul,mul_smul,← smul_add,eq_neg_of_add_eq_zero_left z,neg_smul,
        smul_neg,neg_neg,inv_smul_smul₀ n]
    rw [h2,zero_smul,add_zero] at z
    have h1 : x 1 = 0 := by
      by_contra n
      apply nb (-(x 1)⁻¹*x 0)
      rw [mul_smul,eq_neg_of_add_eq_zero_left z,neg_smul,smul_neg,neg_neg,inv_smul_smul₀ n]
    rw [h1,zero_smul,add_zero] at z
    have h0 := (smul_eq_zero.mp z).resolve_right na
    change x = 0
    ext i; fin_cases i <;> assumption
  let E := LinearEquiv.ofInjectiveEndo (axes a b c) inj
  refine ⟨E.symm,?_,?_,?_⟩
  all_goals rw [LinearEquiv.symm_apply_eq]; simp [E,LinearEquiv.ofInjectiveEndo,axes]

lemma diagonal (r : P K) (nr : ∀ i, r i ≠ 0) :
    ∃ D : P K ≃ₗ[K] P K, ∀ x i, D x i = x i/r i := by
  let f : P K →ₗ[K] P K :=
    { toFun := fun x i => x i/r i
      map_add' := by intros; ext; simp [add_div]
      map_smul' := by intros; ext; simp [mul_div_assoc] }
  have inj : Function.Injective f := by
    intro x y h
    ext i
    exact (div_left_inj₀ (nr i)).mp (congrFun h i)
  exact ⟨LinearEquiv.ofInjectiveEndo f inj,fun _ _ => rfl⟩

open scoped Classical
def order (S : Finset (P K)) (a b c d e : P K) := S = {a,b,c,d,e}

lemma arrange (S : Finset (P K)) (size : S.card = 5)
    (four : ∀ a b c d e, order S a b c d e → On a b d → ¬ On a b c) :
    ∃ a b c d e, order S a b c d e ∧ ¬ On a b c ∧ ¬ On a b e ∧
      (On a b d ∨ (¬ On a b d ∧ ¬ On b c d ∧ ¬ On a c d ∧ ¬ On c d e)) := by
  by_cases h : ∃ a b c d e, order S a b c d e ∧ On a b d
  · obtain ⟨a,b,c,d,e,o,r⟩ := h
    exact ⟨a,b,c,d,e,o,four _ _ _ _ _ o r,four a b e d c
      (by unfold order at *; rw [o]; ext; simp [or_comm,or_left_comm]) r,.inl r⟩
  push Not at h
  obtain ⟨a,T,_,rfl,ht⟩ := Finset.card_eq_succ.mp size
  obtain ⟨b,U,_,rfl,hu⟩ := Finset.card_eq_succ.mp ht
  obtain ⟨c,d,e,_,_,_,rfl⟩ := Finset.card_eq_three.mp hu
  refine ⟨a,b,c,d,e,rfl,h a b d c e ?_,h a b c e d ?_,
    .inr ⟨h a b c d e rfl,h b c a d e ?_,h a c b d e ?_,h c d a e b ?_⟩⟩
  all_goals unfold order; ext; simp [or_comm,or_left_comm]

-- The two axes and the third vertex need only be specified up to scale.
def Fits (S : Finset (P K)) (T : P K ≃ₗ[K] P K) (q : Quad K) :=
  ∀ p ∈ S, eval (T p 0) (T p 1) (T p 2) q = 0

set_option maxHeartbeats 600000 in
/-- geo.projective.five-points.proof. Produce a frame and prove existence and
uniqueness of the six coefficients in that frame. -/
theorem arbitrary (S : Finset (P K)) (size : S.card = 5)
    (nz : ∀ x ∈ S, x ≠ 0)
    (distinct : ∀ a b c d e, order S a b c d e → Apart b a)
    (four : ∀ a b c d e, order S a b c d e → On a b d → ¬ On a b c) :
    ∃ T : P K ≃ₗ[K] P K, (∃ q ≠ 0, Fits S T q) ∧
      ∀ q p, q ≠ 0 → p ≠ 0 → Fits S T q → Fits S T p → ∃ k : K, p = k • q := by
  obtain ⟨a,b,c,d,e,o,nc,ne,caseD⟩ := arrange S size four
  have ab := distinct _ _ _ _ _ o
  have ce := distinct c e a b d (by unfold order at *; rw [o]; ext; simp [or_comm,or_left_comm])
  have da := distinct a d b c e (by unfold order at *; rw [o]; ext; simp [or_left_comm])
  have db := distinct b d a c e (by unfold order at *; rw [o]; ext; simp [or_left_comm])
  unfold order at o
  obtain ⟨T,ha,hb,hc⟩ := frame a b c (nz a (by simp [o])) ab nc
  have coord (p : P K) : On a b p ↔ T p 2 = 0 := by
    constructor
    · rintro ⟨i,j,rfl⟩; simp [ha,hb]
    intro h
    refine ⟨T p 0,T p 1,T.injective ?_⟩
    rw [map_add,map_smul,map_smul,ha,hb]
    ext i; fin_cases i <;> simp [h]
  have ez := mt (coord e).mpr ne
  have dx : T d 0 ≠ 0 := by
    intro h
    rcases caseD with u|u
    · apply db (T d 1); apply T.injective
      rw [map_smul,hb]; ext i; fin_cases i <;> simp [h,(coord d).mp u]
    · apply u.2.1
      refine ⟨T d 1,T d 2,T.injective ?_⟩
      rw [map_add,map_smul,map_smul,hb,hc]; ext i; fin_cases i <;> simp [h]
  have dy : T d 1 ≠ 0 := by
    intro h
    rcases caseD with u|u
    · apply da (T d 0); apply T.injective
      rw [map_smul,ha]; ext i; fin_cases i <;> simp [h,(coord d).mp u]
    · apply u.2.2.1
      refine ⟨T d 0,T d 2,T.injective ?_⟩
      rw [map_add,map_smul,map_smul,ha,hc]; ext i; fin_cases i <;> simp [h]
  let r : P K := ![T d 0,T d 1,if T d 2 = 0 then 1 else T d 2]
  have nr : ∀ i, r i ≠ 0 := by intro i; fin_cases i <;> simp [r,dx,dy]; split <;> simp_all
  obtain ⟨D,hD⟩ := diagonal r nr
  let L := T.trans D
  have aL (i) : L a i = ![1,0,0] i / r i := by simp [L,hD,ha]
  have bL (i) : L b i = ![0,1,0] i / r i := by simp [L,hD,hb]
  have cL (i) : L c i = ![0,0,1] i / r i := by simp [L,hD,hc]
  have d0 : L d 0 = 1 := by simp [L,hD,r,dx]
  have d1 : L d 1 = 1 := by simp [L,hD,r,dy]
  have en : L e 2 ≠ 0 := by simp [L,hD,ez,nr]
  let u := L e 0/L e 2
  let v := L e 1/L e 2
  have cases : (L d 2 = 0 ∧ (u ≠ 0 ∨ v ≠ 0)) ∨ (L d 2 = 1 ∧ u ≠ v) := by
    rcases caseD with h|⟨h,_,_,m⟩
    · refine .inl ⟨by simp [L,hD,(coord d).mp h],?_⟩
      by_contra! z
      simp [u,v,en] at z
      apply ce (L e 2*r 2)
      apply L.injective
      rw [map_smul]; ext i; fin_cases i <;> simp [cL,z.1,z.2,nr]
    · have h2 : L d 2 = 1 := by simp [L,hD,r,mt (coord d).mpr h]
      refine .inr ⟨h2,fun eq => m ?_⟩
      have uv := (div_left_inj₀ en).mp eq
      refine ⟨(L e 2-L e 0)*r 2,L e 0,L.injective ?_⟩
      rw [map_add,map_smul,map_smul]
      ext i; fin_cases i <;> simp [cL,d0,d1,h2,uv,nr]
  have equiv (q : Quad K) : Fits S L q ↔ conditions (L d 2) u v q = 0 := by
    have last : eval (L e 0) (L e 1) (L e 2) q = 0 ↔ eval u v 1 q = 0 := by
      unfold eval u v
      field_simp
      simp
    simp only [Fits,o,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq,aL,bL,cL,d0,d1,last]
    simp [eval,nr]
    constructor
    · rintro ⟨a',b',c',d',e'⟩
      simp [a',b',c'] at d' e'
      ext i; fin_cases i <;> simp [conditions,eval,a',b',c'] <;> assumption
    · intro h
      obtain ⟨a',b',c',d',e'⟩ := equations h
      simp [a',b',c',d',e']
  obtain ⟨⟨q,nq,hq⟩,uniq⟩ := five _ _ _ cases
  exact ⟨L,⟨q,nq,(equiv q).mpr hq⟩,fun x y nx ny hx hy =>
    uniq x y nx ny ((equiv x).mp hx) ((equiv y).mp hy)⟩
end Arche.Lessons.ProjectivePlanes.FivePoints
