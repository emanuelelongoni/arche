import Arche.Lessons.LieAlgebras.Sl2
import Arche.Lessons.LieRepresentations.Sl3
import Arche.Lessons.LieRepresentations.Weyl

set_option linter.unusedSectionVars false
namespace Arche.Lessons.LieRepresentations.Highest
open LieModule Module Sl3
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]

/-- v is 0 or has the weight (a,b). -/
def Weight (v : V) (a b : ℂ) : Prop := ⁅h₁,v⁆ = a • v ∧ ⁅h₂,v⁆ = b • v

/-- v is a vector of highest weight with the weight (a,b). -/
def IsHighest (v : V) (a b : ℂ) : Prop :=
  v ≠ 0 ∧ Weight v a b ∧ ⁅e₁,v⁆ = 0 ∧ ⁅e₂,v⁆ = 0

/-! ### Step 1. Raising and lowering -/
lemma shift {y : L} {c d : ℂ} (h1 : ⁅h₁,y⁆ = c • y) (h2 : ⁅h₂,y⁆ = d • y) {v : V} {a b : ℂ}
    (w : Weight v a b) : Weight ⁅y,v⁆ (a+c) (b+d) := by
  constructor
  · rw [leibniz_lie,h1,w.1,smul_lie,lie_smul]; module
  · rw [leibniz_lie,h2,w.2,smul_lie,lie_smul]; module

lemma raise₁ {v : V} {a b : ℂ} (w : Weight v a b) : Weight ⁅e₁,v⁆ (a+2) (b-1) := shift h₁e₁ h₂e₁ w
lemma raise₂ {v : V} {a b : ℂ} (w : Weight v a b) : Weight ⁅e₂,v⁆ (a-1) (b+2) := shift h₁e₂ h₂e₂ w
lemma lower₁ {v : V} {a b : ℂ} (w : Weight v a b) : Weight ⁅f₁,v⁆ (a-2) (b+1) := shift h₁f₁ h₂f₁ w
lemma lower₂ {v : V} {a b : ℂ} (w : Weight v a b) : Weight ⁅f₂,v⁆ (a+1) (b-2) := shift h₁f₂ h₂f₂ w

/-! ### Step 2. Part (a) -/
section PartA
variable [FiniteDimensional ℂ V]

/-- h₁ and h₂ commute, so they have a common eigenvector. -/
lemma common [Nontrivial V] : ∃ (v : V) (a b : ℂ), v ≠ 0 ∧ Weight v a b := by
  obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue (toEnd ℂ L V h₁)
  let S := (toEnd ℂ L V h₁).eigenspace a
  have st : ∀ x ∈ S, toEnd ℂ L V h₂ x ∈ S := by
    intro x hx
    have hx : ⁅h₁,x⁆ = a • x := Module.End.mem_eigenspace_iff.mp hx
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅h₁,⁅h₂,x⁆⁆ = a • ⁅h₂,x⁆
    rw [leibniz_lie,h₁h₂,zero_lie,zero_add,hx,lie_smul]
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr ha
  obtain ⟨b,hb⟩ := Module.End.exists_eigenvalue ((toEnd ℂ L V h₂).restrict st)
  obtain ⟨x,hx,nx⟩ := hb.exists_hasEigenvector
  refine ⟨x.val,a,b,fun z => nx (Subtype.ext z),Module.End.mem_eigenspace_iff.mp x.property,?_⟩
  exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx)

variable (V) in
/-- There are finitely many weights. -/
lemma finite_weights : {p : ℂ × ℂ | ∃ v : V, v ≠ 0 ∧ Weight v p.1 p.2}.Finite := by
  apply ((toEnd ℂ L V h₁).finite_hasEigenvalue.prod (toEnd ℂ L V h₂).finite_hasEigenvalue).subset
  rintro ⟨a,b⟩ ⟨v,nv,w⟩
  exact ⟨Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr w.1,nv⟩,
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr w.2,nv⟩⟩

/-- A weight whose level a+b has the largest real part belongs to a vector of highest weight. -/
lemma exists_highest [Nontrivial V] : ∃ (v : V) (a b : ℂ), IsHighest v a b := by
  obtain ⟨u,c,d,nu,wu⟩ := common (V := V)
  obtain ⟨⟨a,b⟩,⟨v,nv,w⟩,top⟩ := Set.exists_max_image _ (fun p : ℂ × ℂ => (p.1+p.2).re)
    (finite_weights V) ⟨(c,d),u,nu,wu⟩
  refine ⟨v,a,b,nv,w,?_,?_⟩
  · by_contra n
    have t := top (a+2,b-1) ⟨_,n,raise₁ w⟩
    simp at t
    linarith
  · by_contra n
    have t := top (a-1,b+2) ⟨_,n,raise₂ w⟩
    simp at t
    linarith

/-- h_i, e_i, f_i satisfy the relations of sl₂(ℂ), so the weights are natural numbers. -/
lemma natural {v : V} {a b : ℂ} (hv : IsHighest v a b) : (∃ m : ℕ, a = m) ∧ ∃ n : ℕ, b = n := by
  obtain ⟨nv,w,k1,k2⟩ := hv
  constructor
  · obtain ⟨m,hm,-⟩ := LieAlgebras.Sl2.ladder (toEnd ℂ L V h₁) (toEnd ℂ L V e₁) (toEnd ℂ L V f₁)
      (fun x => by
        change ⁅h₁,⁅f₁,x⁆⁆ = ⁅f₁,⁅h₁,x⁆⁆ + (-2:ℂ) • ⁅f₁,x⁆
        rw [leibniz_lie,h₁f₁,smul_lie,add_comm])
      (fun x => by
        change ⁅e₁,⁅f₁,x⁆⁆ = ⁅f₁,⁅e₁,x⁆⁆ + ⁅h₁,x⁆
        rw [leibniz_lie,e₁f₁,add_comm]) w.1 k1 nv
    exact ⟨m,hm⟩
  · obtain ⟨m,hm,-⟩ := LieAlgebras.Sl2.ladder (toEnd ℂ L V h₂) (toEnd ℂ L V e₂) (toEnd ℂ L V f₂)
      (fun x => by
        change ⁅h₂,⁅f₂,x⁆⁆ = ⁅f₂,⁅h₂,x⁆⁆ + (-2:ℂ) • ⁅f₂,x⁆
        rw [leibniz_lie,h₂f₂,smul_lie,add_comm])
      (fun x => by
        change ⁅e₂,⁅f₂,x⁆⁆ = ⁅f₂,⁅e₂,x⁆⁆ + ⁅h₂,x⁆
        rw [leibniz_lie,e₂f₂,add_comm]) w.2 k2 nv
    exact ⟨m,hm⟩
end PartA

/-! ### Step 3. The generated subspace is invariant -/
/-- The vector that arises from v by applying f₁ (for `true`) and f₂ (for `false`) in the
order of a list. -/
def word (v : V) : List Bool → V
  | [] => v
  | true :: l => ⁅f₁,word v l⁆
  | false :: l => ⁅f₂,word v l⁆

/-- The span W of all these vectors. -/
def spanW (v : V) : Submodule ℂ V := Submodule.span ℂ (Set.range (word v))
lemma word_mem (v : V) (l) : word v l ∈ spanW v := Submodule.subset_span ⟨l,rfl⟩

/-- Each such vector is 0 or has a weight; with k letters the level is a+b-k. -/
lemma word_weight {v : V} {a b : ℂ} (w : Weight v a b) (l : List Bool) :
    ∃ c d : ℂ, Weight (word v l) c d ∧ c+d = a+b-l.length := by
  induction l with
  | nil => exact ⟨a,b,w,by simp⟩
  | cons i l ih =>
    obtain ⟨c,d,q,s⟩ := ih
    cases i
    · exact ⟨_,_,lower₂ q,by push_cast [List.length_cons]; linear_combination s⟩
    · exact ⟨_,_,lower₁ q,by push_cast [List.length_cons]; linear_combination s⟩

lemma stable_of (v : V) (y : L) (t : ∀ l, ⁅y,word v l⁆ ∈ spanW v) : ∀ x ∈ spanW v, ⁅y,x⁆ ∈ spanW v := by
  have q : spanW v ≤ (spanW v).comap (toEnd ℂ L V y) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    exact t l
  exact q

lemma stable_f₁ (v : V) : ∀ x ∈ spanW v, ⁅f₁,x⁆ ∈ spanW v :=
  stable_of v f₁ fun l => word_mem v (true :: l)
lemma stable_f₂ (v : V) : ∀ x ∈ spanW v, ⁅f₂,x⁆ ∈ spanW v :=
  stable_of v f₂ fun l => word_mem v (false :: l)

/-- e_i w ∈ W by induction on the number of letters, from [e_i,f_i] = h_i and [e_i,f_j] = 0. -/
lemma stable_e {v : V} {a b : ℂ} (hv : IsHighest v a b) (l : List Bool) :
    ⁅e₁,word v l⁆ ∈ spanW v ∧ ⁅e₂,word v l⁆ ∈ spanW v := by
  induction l with
  | nil =>
    change ⁅e₁,v⁆ ∈ _ ∧ ⁅e₂,v⁆ ∈ _
    rw [hv.2.2.1,hv.2.2.2]; exact ⟨Submodule.zero_mem _,Submodule.zero_mem _⟩
  | cons i l ih =>
    obtain ⟨c,d,q,-⟩ := word_weight hv.2.1 l
    cases i
    · constructor
      · rw [word,leibniz_lie,e₁f₂,zero_lie,zero_add]
        exact stable_f₂ v _ ih.1
      · rw [word,leibniz_lie,e₂f₂,q.2]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (word_mem v l)) (stable_f₂ v _ ih.2)
    · constructor
      · rw [word,leibniz_lie,e₁f₁,q.1]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (word_mem v l)) (stable_f₁ v _ ih.1)
      · rw [word,leibniz_lie,e₂f₁,zero_lie,zero_add]
        exact stable_f₁ v _ ih.2

/-- Step 3. W as an invariant subspace. -/
def gen {v : V} {a b : ℂ} (hv : IsHighest v a b) : LieSubmodule ℂ L V :=
  ofStable (spanW v) (by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro y (rfl | rfl | rfl | rfl | rfl | rfl)
    · apply stable_of; intro l
      obtain ⟨c,d,q,-⟩ := word_weight hv.2.1 l
      rw [q.1]; exact Submodule.smul_mem _ _ (word_mem v l)
    · apply stable_of; intro l
      obtain ⟨c,d,q,-⟩ := word_weight hv.2.1 l
      rw [q.2]; exact Submodule.smul_mem _ _ (word_mem v l)
    · exact stable_of v _ fun l => (stable_e hv l).1
    · exact stable_of v _ fun l => (stable_e hv l).2
    · exact stable_f₁ v
    · exact stable_f₂ v)

lemma gen_sub {v : V} {a b : ℂ} (hv : IsHighest v a b) : (gen hv).toSubmodule = spanW v := rfl
lemma mem_gen {v : V} {a b : ℂ} (hv : IsHighest v a b) : v ∈ gen hv := word_mem v []

/-- An invariant subspace that contains v contains W: v generates W. -/
lemma gen_le {v : V} {a b : ℂ} (hv : IsHighest v a b) (N : LieSubmodule ℂ L V) (m : v ∈ N) :
    gen hv ≤ N := by
  change spanW v ≤ N.toSubmodule
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  induction l with
  | nil => exact m
  | cons i l ih => cases i <;> exact N.lie_mem ih

lemma gen_ne {v : V} {a b : ℂ} (hv : IsHighest v a b) : gen hv ≠ ⊥ := by
  intro z
  have m := mem_gen hv
  rw [z] at m
  exact hv.1 ((LieSubmodule.mem_bot _).mp m)

/-! ### The levels of W -/
/-- The span of the vectors with k letters. -/
def layer (v : V) (k : ℕ) : Submodule ℂ V := Submodule.span ℂ (word v '' {l | l.length = k})

/-- A vector with a weight in W has the level a+b-k for some k ≥ 0, and it is a combination of
the vectors with k letters. -/
lemma levels {v u : V} {a b c d : ℂ} (w : Weight v a b) (hu : u ∈ spanW v) (nu : u ≠ 0)
    (wu : Weight u c d) : ∃ k : ℕ, c+d = a+b-k ∧ u ∈ layer v k := by
  let T := toEnd ℂ L V h₁ + toEnd ℂ L V h₂
  have Tw {x : V} {p q : ℂ} (wx : Weight x p q) : T x = (p+q) • x := by
    change ⁅h₁,x⁆ + ⁅h₂,x⁆ = _
    rw [wx.1,wx.2,add_smul]
  have le (k : ℕ) : layer v k ≤ T.eigenspace (a+b-k) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,hl,rfl⟩
    obtain ⟨p,q,wl,s⟩ := word_weight w l
    apply Module.End.mem_eigenspace_iff.mpr
    rw [Tw wl,s,show l.length = k from hl]
  have ind : iSupIndep fun k : ℕ => T.eigenspace (a+b-k) :=
    T.eigenspaces_iSupIndep.comp fun i j h => Nat.cast_injective (R := ℂ) (sub_right_inj.mp h)
  have all : u ∈ ⨆ k, layer v k := by
    have q : spanW v ≤ ⨆ k, layer v k := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l,rfl⟩
      exact Submodule.mem_iSup_of_mem l.length (Submodule.subset_span ⟨l,rfl,rfl⟩)
    exact q hu
  obtain ⟨g,hg,hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp ..).mp all
  rw [Finsupp.sum] at hs
  have zero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp ind g.support
    (fun k => (a+b-k-(c+d)) • g k)
    (fun k _ => Submodule.smul_mem _ _ (le k (hg k))) (by
      have t := Tw wu
      rw [← hs,map_sum,Finset.smul_sum] at t
      rw [← sub_eq_zero.mpr t,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [Module.End.mem_eigenspace_iff.mp (le k (hg k)),← sub_smul])
  have val (k) (hk : k ∈ g.support) : c+d = a+b-k := by
    have t := (smul_eq_zero.mp (zero k hk)).resolve_right (Finsupp.mem_support_iff.mp hk)
    linear_combination -t
  have ne : g.support.Nonempty := by
    by_contra e
    rw [Finset.not_nonempty_iff_eq_empty] at e
    rw [e,Finset.sum_empty] at hs
    exact nu hs.symm
  obtain ⟨k,hk⟩ := ne
  refine ⟨k,val k hk,?_⟩
  have single : g.support = {k} := by
    ext j
    rw [Finset.mem_singleton]
    refine ⟨fun hj => ?_,fun e => e ▸ hk⟩
    exact Nat.cast_injective (R := ℂ) (sub_right_inj.mp ((val j hj).symm.trans (val k hk)))
  rw [← hs,single,Finset.sum_singleton]
  exact hg k

/-- The vectors of the level a+b in W are the multiples of v. -/
lemma top_level {v u : V} (hu : u ∈ layer v 0) : ∃ c : ℂ, u = c • v := by
  have q : layer v 0 = Submodule.span ℂ {v} := by
    rw [layer]
    congr 1
    ext x
    constructor
    · rintro ⟨l,hl,rfl⟩
      rw [List.eq_nil_of_length_eq_zero hl]; rfl
    · rintro rfl
      exact ⟨[],rfl,rfl⟩
  rw [q] at hu
  obtain ⟨c,h⟩ := Submodule.mem_span_singleton.mp hu
  exact ⟨c,h.symm⟩

variable [FiniteDimensional ℂ V]
/-! ### Step 5. W is irreducible -/
lemma irreducible {v : V} {a b : ℂ} (hv : IsHighest v a b) : IsIrreducible ℂ L (gen hv) := by
  -- the theorem of Weyl
  classical
  obtain ⟨ι,_,S,irr,span,sub,ind⟩ := Weyl.splits (V := V) noSolvable _ (gen hv) rfl
  obtain ⟨w,hw,sum⟩ := span v (mem_gen hv)
  -- each part w_i of v satisfies the equations of a vector of the weight (a,b)
  have eqs (y : L) (r : ℂ) (hy : ⁅y,v⁆ = r • v) (i : ι) : ⁅y,w i⁆ = r • w i := by
    apply sub_eq_zero.mp
    apply ind (fun i => ⁅y,w i⁆ - r • w i)
    · exact fun i => (S i).sub_mem ((S i).lie_mem (hw i)) ((S i).smul_mem r (hw i))
    · rw [Finset.sum_sub_distrib,← lie_sum,← Finset.smul_sum,sum,hy,sub_self]
  -- one of them is not 0
  obtain ⟨i,ni⟩ : ∃ i, w i ≠ 0 := by
    by_contra c
    push Not at c
    exact hv.1 (by rw [← sum]; exact Finset.sum_eq_zero fun i _ => c i)
  have le : S i ≤ gen hv := by
    intro x hx
    have t := sub (Pi.single i x) (fun j => by
      by_cases q : j = i
      · subst j; rw [Pi.single_eq_same]; exact hx
      · rw [Pi.single_eq_of_ne q]; exact (S j).zero_mem)
    rwa [Finset.sum_pi_single',ite_eq_left (Finset.mem_univ i)] at t
  -- so it is a multiple of v, and v lies in W_i
  have wi : Weight (w i) a b := ⟨eqs h₁ a hv.2.1.1 i,eqs h₂ b hv.2.1.2 i⟩
  obtain ⟨k,hk,m⟩ := levels hv.2.1 (le (hw i)) ni wi
  obtain rfl : k = 0 := by
    have : (k:ℂ) = 0 := by linear_combination hk
    exact_mod_cast this
  obtain ⟨c,hc⟩ := top_level m
  have nc : c ≠ 0 := fun z => ni (by rw [hc,z,zero_smul])
  have vi : v ∈ S i := by
    apply ((S i).toSubmodule.smul_mem_iff nc).mp
    rw [← hc]; exact hw i
  have eq : S i = gen hv := le_antisymm le (gen_le hv _ vi)
  exact eq ▸ irr i

/-! ### Step 6. Other vectors of highest weight in W -/
lemma unique {v u : V} {a b c d : ℂ} (hv : IsHighest v a b) (hu : IsHighest u c d)
    (m : u ∈ gen hv) : ∃ r : ℂ, u = r • v := by
  have := irreducible hv
  -- u generates W as well
  have eq : gen hu = gen hv := Maps.eq_of_le (gen_le hu _ m) (gen_ne hu)
  have m' : v ∈ gen hu := by rw [eq]; exact mem_gen hv
  obtain ⟨k,hk,q⟩ := levels hv.2.1 m hu.1 hu.2.1
  obtain ⟨j,hj,-⟩ := levels hu.2.1 m' hv.1 hv.2.1
  obtain rfl : k = 0 := by
    have : ((k+j:ℕ):ℂ) = 0 := by push_cast; linear_combination hk+hj
    have : k+j = 0 := by exact_mod_cast this
    omega
  exact top_level q

/-- ring.lie-representations.highest.proof. Parts (a) and (b). -/
theorem highest [Nontrivial V] :
    (∃ (v : V) (a b : ℂ), IsHighest v a b) ∧
    (∀ (v : V) (a b : ℂ), IsHighest v a b → (∃ m : ℕ, a = m) ∧ ∃ n : ℕ, b = n) ∧
    (∀ (v : V) (a b : ℂ), IsHighest v a b → ∃ W : LieSubmodule ℂ L V,
      W.toSubmodule = Submodule.span ℂ (Set.range (word v)) ∧ IsIrreducible ℂ L W ∧
      ∀ (u : V) (c d : ℂ), u ∈ W → IsHighest u c d → ∃ r : ℂ, u = r • v) :=
  ⟨exists_highest,fun _ _ _ h => natural h,fun _ _ _ h =>
    ⟨gen h,gen_sub h,irreducible h,fun _ _ _ m hu => unique h hu m⟩⟩
end
end Arche.Lessons.LieRepresentations.Highest
