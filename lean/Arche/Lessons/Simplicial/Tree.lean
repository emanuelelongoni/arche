import Mathlib
import Arche.Lessons.Simplicial.Euler
import Arche.Lessons.Simplicial.Chains

noncomputable section
namespace Arche.Lessons.Simplicial.Tree
open Arche.Lessons.Simplicial.Chains
open SimpleGraph LinearMap
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V}

abbrev Edge (G : SimpleGraph V) := {e : V × V // e.1 < e.2 ∧ G.Adj e.1 e.2}
abbrev vec (I : Type) := I → ℚ
abbrev unitVec {I : Type} [Fintype I] := Pi.basisFun ℚ I
def d₁ (G : SimpleGraph V) : vec (Edge G) →ₗ[ℚ] vec V :=
  unitVec.constr ℚ (fun e => unitVec e.val.2 - unitVec e.val.1)

lemma col (e : Edge G) : d₁ G (unitVec e) = unitVec e.val.2 - unitVec e.val.1 :=
  Module.Basis.constr_basis _ _ _ _

def joins (e : Edge G) (a b : V) := e.val = (a,b) ∨ e.val = (b,a)
lemma nextEdge {z : vec (Edge G)} (hz : d₁ G z = 0)
    {e : Edge G} (he : z e ≠ 0) {a b : V} (hab : joins e a b) :
    ∃ t : Edge G, t ≠ e ∧ z t ≠ 0 ∧ (t.val.1 = a ∨ t.val.2 = a) := by
  by_contra! no
  have g := congrArg (fun x : vec V => x a) hz
  change d₁ G z a = 0 at g
  rw [← unitVec.sum_repr z,map_sum,Finset.sum_apply,Finset.sum_eq_single e] at g
  · rw [map_smul,col] at g
    have ne := e.property.1.ne
    rcases hab with h|h
    · simp [h] at ne
      simp [h,ne] at g
      exact he g
    · simp [h] at ne
      simp [h,Ne.symm ne] at g
      exact he g
  · intro t _ h
    by_cases q : z t = 0
    · simp [q]
    have n := no t h q
    rw [map_smul,col]
    simp [Ne.symm n.1,Ne.symm n.2]
  · simp

lemma walk (tree : G.IsTree) {z : vec (Edge G)} (hz : d₁ G z = 0)
    (n : ℕ) {e : Edge G} (he : z e ≠ 0) {a b : V} (hab : joins e a b) :
    ∃ (u : V) (p : G.Walk a u), p.IsPath ∧ p.snd ≠ b ∧ p.length = n+1 := by
  obtain ⟨t,ht,hn,hi⟩ := nextEdge hz he hab
  obtain ⟨c,hadj,hj⟩ : ∃ c, G.Adj a c ∧ joins t c a := by
    rcases hi with h|h
    · exact ⟨t.val.2,h ▸ t.property.2,.inr (Prod.ext h rfl)⟩
    · exact ⟨t.val.1,h ▸ t.property.2.symm,.inl (Prod.ext rfl h)⟩
  have cb : c ≠ b := by
    rintro rfl
    apply ht
    apply Subtype.ext
    have h := e.property.1
    have g := t.property.1
    rcases hab with h₁|h₁ <;> rcases hj with h₂|h₂ <;> rw [h₁] at h <;> rw [h₂] at g <;>
      first | exact h₂.trans h₁.symm | exact (lt_asymm h g).elim
  cases n with
  | zero =>
    exact ⟨c,.cons hadj .nil,Walk.IsPath.nil.cons (by simp [hadj.ne]),by rwa [Walk.snd_cons],rfl⟩
  | succ n =>
    obtain ⟨u,p,hp,hq,hl⟩ := walk tree hz n hn hj
    have fresh : a ∉ p.support := fun m =>
      hq (tree.isAcyclic.eq_snd_of_adj_start hp hadj.symm m).symm
    exact ⟨u,.cons hadj p,hp.cons fresh,by rwa [Walk.snd_cons],by simp [hl]⟩
termination_by n

/-- x.top.simplicial.tree.solution. No nonzero rational edge cycle on a finite tree. -/
theorem noCycles (tree : G.IsTree) : Function.Injective (d₁ G) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  funext e
  by_contra he
  obtain ⟨u,p,hp,_,h⟩ := walk tree hz (Nat.card V) he (a := e.val.1) (b := e.val.2) (.inl rfl)
  have := hp.length_lt_natCard
  omega

def aug (V : Type) [Fintype V] : vec V →ₗ[ℚ] ℚ := unitVec.constr ℚ (fun _ => 1)
omit [LinearOrder V] in
@[simp] lemma augVec (x : V) : aug V (unitVec x) = 1 := Module.Basis.constr_basis _ _ _ _

lemma edgeImage {a b : V} (h : G.Adj a b) :
    ∃ e : Edge G, joins e a b ∧ ∃ r : ℚ, d₁ G (r • unitVec e) = unitVec b - unitVec a := by
  rcases h.ne.lt_or_gt with l|l
  · exact ⟨⟨(a,b),l,h⟩,.inl rfl,1,by rw [one_smul,col]⟩
  · exact ⟨⟨(b,a),l,h.symm⟩,.inr rfl,-1,by rw [neg_one_smul,map_neg,col,neg_sub]⟩

lemma connected (tree : G.IsTree) (x : vec V) :
    aug V x = 0 ↔ ∃ z, d₁ G z = x := by
  obtain ⟨a⟩ := tree.connected.nonempty
  have path (b : V) : unitVec b - unitVec a ∈ LinearMap.range (d₁ G) := by
    obtain ⟨p⟩ := tree.connected a b
    clear x
    induction p with
    | nil => simp
    | @cons u v w h p ih =>
      obtain ⟨e,_,r,g⟩ := edgeImage h
      rw [← sub_add_sub_cancel (unitVec w) (unitVec v) (unitVec u)]
      exact Submodule.add_mem _ ih ⟨_,g⟩
  constructor
  · intro h
    change x ∈ LinearMap.range (d₁ G)
    have eq : x - aug V x • unitVec a = ∑ i, unitVec.repr x i • (unitVec i - unitVec a) := by
      simp only [smul_sub,Finset.sum_sub_distrib,Module.Basis.sum_repr]
      congr 1
      conv => lhs; enter [1,2]; rw [← unitVec.sum_repr x]
      simp only [map_sum,map_smul,augVec,smul_eq_mul,mul_one,Finset.sum_smul]
    rw [h,zero_smul,sub_zero] at eq
    rw [eq]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (path i))
  · rintro ⟨z,rfl⟩
    rw [← unitVec.sum_repr z,map_sum,map_sum]
    simp only [map_smul,col,map_sub,augVec,sub_self,smul_zero,Finset.sum_const_zero]

lemma zeroTrace {I : Type} [Fintype I] (u : vec I →ₗ[ℚ] vec I)
    (h : ∀ i, u (unitVec i) i = 0) : trace ℚ _ u = 0 := by
  rw [trace_eq_matrix_trace ℚ unitVec,Matrix.trace]
  apply Finset.sum_eq_zero
  intro i _
  rw [Matrix.diag_apply,toMatrix_apply,Pi.basisFun_repr]
  exact h i

omit [LinearOrder V] in
/-- x.top.simplicial.tree.solution. Connectedness and the edge kernel give
L = 1. The diagonal argument of Lefschetz forces a preserved simplex. -/
theorem fixed (tree : G.IsTree) (f : V → V) (hf : ∀ a b, G.Adj a b → G.Adj (f a) (f b)) :
    (∃ x, f x = x) ∨ ∃ a b, G.Adj a b ∧ f a = b ∧ f b = a := by
  let := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have inj := noCycles tree
  obtain ⟨a⟩ := tree.connected.nonempty
  have onto : Function.Surjective (aug V) := fun r => ⟨r • unitVec a,by rw [map_smul,augVec,smul_eq_mul,mul_one]⟩
  let v : vec V →ₗ[ℚ] vec V := unitVec.constr ℚ (fun x => unitVec (f x))
  have vv (x : V) : v (unitVec x) = unitVec (f x) := Module.Basis.constr_basis _ _ _ _
  have g : (aug V).comp v = aug V := by
    apply unitVec.ext
    intro x
    rw [comp_apply,vv,augVec,augVec]
  have liftE (e : Edge G) : ∃ t : Edge G, joins t (f e.val.1) (f e.val.2) ∧
      ∃ r : ℚ, d₁ G (r • unitVec t) = unitVec (f e.val.2) - unitVec (f e.val.1) :=
    edgeImage (hf _ _ e.property.2)
  choose t ht using liftE
  choose r hr using fun e => (ht e).2
  let u : vec (Edge G) →ₗ[ℚ] vec (Edge G) := unitVec.constr ℚ (fun e => r e • unitVec (t e))
  have uu (e : Edge G) : u (unitVec e) = r e • unitVec (t e) := Module.Basis.constr_basis _ _ _ _
  have comm : v.comp (d₁ G) = (d₁ G).comp u := by
    apply unitVec.ext
    intro e
    rw [comp_apply,comp_apply,col,map_sub,vv,vv,uu,hr]
  have lefschetz := (Arche.Lessons.Simplicial.Euler.splitTrace (d₁ G) (aug V) inj onto
    (connected tree) u v LinearMap.id (fun x => DFunLike.congr_fun comm x)
    (fun x => DFunLike.congr_fun g x)).1
  have L : trace ℚ _ v - trace ℚ _ u = 1 := by rw [lefschetz]; simp
  by_contra! no
  have tv := zeroTrace v (fun x => by rw [vv]; simp [Ne.symm (no.1 x)])
  have tu := zeroTrace u (fun e => by
    have ne : e ≠ t e := by
      intro he
      have j := (ht e).1
      rw [← he] at j
      rcases j with h|h
      · exact no.1 _ (congrArg Prod.fst h).symm
      · exact no.2 _ _ e.property.2 (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm
    rw [uu]
    simp [ne])
  simp [tv,tu] at L
end Arche.Lessons.Simplicial.Tree
