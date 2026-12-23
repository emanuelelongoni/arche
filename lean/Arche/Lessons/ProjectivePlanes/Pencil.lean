import Mathlib
namespace Arche.Lessons.ProjectivePlanes.Pencil
open Module LinearMap Submodule
variable {K : Type*} [Field K]
-- a,b,c the coordinate points and d=(1,1,1). Coefficients in order
-- x²,y²,z²,xy,xz,yz. The three vertex evaluations kill the squares.
abbrev Quad (K : Type*) := Fin 6 → K
def V (K : Type*) [Field K] : Submodule K (Quad K) where
  carrier := {q | q 0 = 0 ∧ q 1 = 0 ∧ q 2 = 0 ∧ q 3 + q 4 + q 5 = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro p q ⟨a,b,c,d⟩ ⟨e,f,g,h⟩
    simp [a,b,c,e,f,g]
    linear_combination d+h
  smul_mem' := by
    rintro k p ⟨a,b,c,d⟩
    simp [a,b,c]
    linear_combination k*d
-- z(x-y), y(x-z), x(y-z)
def A : V K := ⟨![0,0,0,0,1,-1],by simp [V]⟩
def B : V K := ⟨![0,0,0,1,0,-1],by simp [V]⟩
def C : V K := ⟨![0,0,0,1,-1,0],by simp [V]⟩

def atE : V K →ₗ[K] K := (LinearMap.proj 3).comp (V K).subtype

lemma fifth : ker (atE (K:=K)) = K ∙ A := by
  ext q
  rw [mem_span_singleton]
  constructor
  · intro h
    have e : q.val 3 = 0 := h
    obtain ⟨a,b,c,d⟩ := q.property
    have f : q.val 5 = -q.val 4 := by linear_combination d-e
    refine ⟨q.val 4, Subtype.ext ?_⟩
    change q.val 4 • (![0,0,0,0,1,-1] : Quad K) = q.val
    ext i; fin_cases i <;> simp [a,b,c,e,f]
  · rintro ⟨k,rfl⟩
    rw [mem_ker,map_smul,show atE (A (K:=K)) = 0 from rfl,smul_zero]

lemma dimBound : finrank K (V K) ≤ 2 := by
  have h := (atE (K:=K)).finrank_range_add_finrank_ker
  rw [fifth] at h
  have a := (LinearMap.range (atE (K:=K))).finrank_le
  rw [Module.finrank_self] at a
  have b := finrank_span_le_card (R:=K) ({A} : Set (V K))
  simp at b
  omega

/-- x.geo.projective.pencil.solution. Evaluation at e=(1,1,0) separates the products. -/
theorem pencil : finrank K (V K) = 2 ∧
    LinearIndependent K ![A (K:=K),B] ∧
    (∀ q : V K, ∃ l m : K, q = l • A + m • B) ∧
    ∃ l m : K, C (K:=K) = l • A + m • B := by
  have bound := dimBound (K:=K)
  have independent : LinearIndependent K ![A (K:=K),B] := by
    rw [Fintype.linearIndependent_iff]
    intro g h i
    rw [Fin.sum_univ_two] at h
    have hb := congrArg (atE (K:=K)) h
    simp [show atE (A (K:=K)) = 0 from rfl,show atE (B (K:=K)) = 1 from rfl] at hb
    have ha := congrArg (fun q : V K => q.val 4) h
    simp [hb,A] at ha
    fin_cases i <;> assumption
  have low := independent.fintype_card_le_finrank
  simp at low
  have dim : finrank K (V K) = 2 := le_antisymm bound low
  have all : ∀ q : V K, ∃ l m : K, q = l • A + m • B := by
    intro q
    let basis := basisOfLinearIndependentOfCardEqFinrank independent (by simp [dim])
    have h := basis.sum_repr q
    rw [Fin.sum_univ_two] at h
    exact ⟨basis.repr q 0,basis.repr q 1,by simpa [basis] using h.symm⟩
  exact ⟨dim,independent,all,all C⟩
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

def eval (x : P K) (q : Quad K) :=
  q 0*x 0^2+q 1*x 1^2+q 2*x 2^2+q 3*x 0*x 1+q 4*x 0*x 2+q 5*x 1*x 2

def through (T : P K ≃ₗ[K] P K) (a b c d : P K) (q : Quad K) :=
  eval (T a) q = 0 ∧ eval (T b) q = 0 ∧ eval (T c) q = 0 ∧ eval (T d) q = 0

lemma adapt (a b c d : P K) (na : a ≠ 0) (nb : ¬ On a c b)
    (nc : ¬ On a b c) (h : ¬ On b c d) (i : ¬ On a c d) (j : ¬ On a b d) :
    ∃ T : P K ≃ₗ[K] P K, (∀ q, through T a b c d q ↔ q ∈ V K) ∧
      (T a 1 = 0 ∧ T a 2 = 0) ∧ (T b 0 = 0 ∧ T b 2 = 0) ∧
      (T c 0 = 0 ∧ T c 1 = 0) ∧ T d = ![1,1,1] := by
  have ba : Apart b a := fun k e => nb ⟨k,0,by simp [e]⟩
  obtain ⟨T,ha,hb,hc⟩ := frame a b c na ba nc
  have n : ∀ l, T d l ≠ 0 := by
    intro l
    fin_cases l
    · intro z
      apply h
      refine ⟨T d 1,T d 2,T.injective ?_⟩
      rw [map_add,map_smul,map_smul,hb,hc]
      ext k; fin_cases k <;> simp_all
    · intro z
      apply i
      refine ⟨T d 0,T d 2,T.injective ?_⟩
      rw [map_add,map_smul,map_smul,ha,hc]
      ext k; fin_cases k <;> simp_all
    · intro z
      apply j
      refine ⟨T d 0,T d 1,T.injective ?_⟩
      rw [map_add,map_smul,map_smul,ha,hb]
      ext k; fin_cases k <;> simp_all
  obtain ⟨D,f⟩ := diagonal _ n
  have hd : D (T d) = ![1,1,1] := by ext k; fin_cases k <;> simp [f,n]
  refine ⟨T.trans D,?_,by simp [f,ha],by simp [f,hb],by simp [f,hc],hd⟩
  intro q
  simp [through,eval,f,ha,hb,hc,n,V]
  intro u v w; simp [u,v,w]

/-- x.geo.projective.pencil.solution. In the constructed frame the line products
are z(x-y), y(x-z), x(y-z), with arbitrary nonzero choices of scale. -/
theorem four (a b c d : P K) (na : a ≠ 0) (nb : ¬ On a c b)
    (nc : ¬ On a b c) (h : ¬ On b c d) (i : ¬ On a c d) (j : ¬ On a b d) :
    ∃ T : P K ≃ₗ[K] P K,
      (T a 1 = 0 ∧ T a 2 = 0) ∧ (T b 0 = 0 ∧ T b 2 = 0) ∧
      (T c 0 = 0 ∧ T c 1 = 0) ∧ T d = ![1,1,1] ∧
      (∀ q, through T a b c d q ↔ q ∈ V K) ∧ finrank K (V K) = 2 ∧
      LinearIndependent K ![A (K:=K),B] ∧
      ∀ r s : K, r ≠ 0 → s ≠ 0 →
      (∀ q, through T a b c d q ↔ ∃ l m : K, q = l • (r • (A (K:=K)).val) + m • (s • (B (K:=K)).val)) ∧
      (∀ t : K, ∃ l m : K, t • (C (K:=K)).val = l • (r • (A (K:=K)).val) + m • (s • (B (K:=K)).val)) := by
  obtain ⟨T,eq,ha,hb,hc,hd⟩ := adapt a b c d na nb nc h i j
  obtain ⟨dim,ind,all,_⟩ := pencil (K:=K)
  refine ⟨T,ha,hb,hc,hd,eq,dim,ind,?_⟩
  intro r s nr ns
  have span (q : V K) : ∃ l m : K, q.val = l • (r • (A (K:=K)).val) + m • (s • (B (K:=K)).val) := by
    obtain ⟨u,v,e⟩ := all q
    refine ⟨u/r,v/s,?_⟩
    rw [smul_smul,smul_smul,div_mul_cancel₀ _ nr,div_mul_cancel₀ _ ns,e]
    rfl
  refine ⟨?_,fun t => span (t • C)⟩
  intro q
  rw [eq]
  constructor
  · exact fun hq => span ⟨q,hq⟩
  · rintro ⟨l,m,rfl⟩
    exact (l • (r • A) + m • (s • B) : V K).property
end Arche.Lessons.ProjectivePlanes.Pencil
