import Mathlib
import Arche.Lessons.Matchings.Flow

namespace Arche.Lessons.Matchings.Menger
open Finset Arche.Lessons.Matchings.Flow
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (s t : V)
local notation "W" => V × Bool
local notation "N" => ((Fintype.card V : ℤ) + 1)

def edge (x y : W) := x.2 = true ∧ y.2 = false ∧ x.1 ≠ t ∧ y.1 ≠ s ∧ G.Adj x.1 y.1
def gate (x y : W) := x.2 = false ∧ y.2 = true ∧ x.1 ≠ s ∧ x.1 ≠ t ∧ x.1 = y.1
def capacity (x y : W) : ℤ := if edge G s t x y then N else if gate s t x y then 1 else 0
local notation "C" => capacity G s t
local notation "a₀" => (s,true)
local notation "b₀" => (t,false)

omit [DecidableEq V] in
lemma nonneg (x y : W) : 0 ≤ C x y := by unfold capacity; split_ifs <;> omega

-- Ordinary simple paths, indexed by endpoint and set of internal vertices.
def add (s x : V) (p : Finset V) := if x = s then p else insert x p

inductive Path : V → Finset V → Prop
  | start : Path s ∅
  | next {x y p} : Path x p → G.Adj x y → x ≠ t → y ≠ s → y ∉ p →
      Path y (add s x p)

inductive Pack : ℕ → Finset V → Prop
  | nil : Pack 0 ∅
  | cons {k p u} : Path G s t t p → Pack k u → Disjoint p u → Pack (k+1) (p ∪ u)

def Separates (D : Finset V) :=
  s ∉ D ∧ t ∉ D ∧ ∀ p, Path G s t t p → ∃ v ∈ p, v ∈ D

omit [Fintype V] in
lemma easy {k u} (h : Pack G s t k u) (D) (hd : Separates G s t D) : k ≤ D.card := by
  suffices k ≤ (u ∩ D).card from this.trans (card_le_card inter_subset_right)
  induction h with
  | nil => simp
  | @cons k p u path _ dis ih =>
    obtain ⟨v,hv,m⟩ := hd.2.2 p path
    have lt : u ∩ D ⊂ (p ∪ u) ∩ D :=
      ⟨inter_subset_inter subset_union_right Subset.rfl,fun h' =>
        disjoint_left.mp dis hv (mem_inter.mp (h' (mem_inter.mpr ⟨mem_union_left _ hv,m⟩))).1⟩
    exact lt_of_le_of_lt ih (card_lt_card lt)

-- At a minus point the last vertex has not yet used its passage.
def used (z : W) (p : Finset V) := if z.2 then add s z.1 p else p

variable (F : (V × Bool) → (V × Bool) → ℤ)
def traceTo (S : Finset W) (z : W) (g : W → W → ℤ) :=
  ∃ p, Path G s t z.1 p ∧ ∀ v ∈ used s z p,
    (v,false) ∈ S ∧ 0 < F (v,false) (v,true) ∧ g (v,false) (v,true) = 0

def effect (S : Finset W) (z : W) :=
  ∃ g, traceTo G s t F S z g ∧ Bounds F g ∧
    (∀ i j, j ∉ S → g i j = F i j) ∧
    ∀ i, net g i = net F i - (if i = a₀ then 1 else 0) + (if i = z then 1 else 0)

lemma step (hf : Bounds C F) (S : Finset W) (x y : W) (hx : x ∈ S) (hy : y ∉ S)
    (pos : 0 < F x y) (h : effect G s t F S x) : effect G s t F (insert y S) y := by
  obtain ⟨g,⟨p,hp,hv⟩,b,u,n⟩ := h
  have eq := u x y hy
  have bd : Bounds F (bump g x y (-1)) := by
    intro i j
    rw [bump]
    split
    · next e =>
        obtain ⟨rfl,rfl⟩ := e
        omega
    simpa using b i j
  refine ⟨bump g x y (-1),?_,bd,?_,?_⟩
  · have cp := (hf x y).2
    have old : ∀ v ∈ used s x p, (v,false) ∈ insert y S ∧ 0 < F (v,false) (v,true) ∧
        bump g x y (-1) (v,false) (v,true) = 0 := by
      intro v m
      obtain ⟨l,r,z⟩ := hv v m
      have := (bd (v,false) (v,true)).1
      refine ⟨mem_insert_of_mem l,r,?_⟩
      unfold bump at *
      split_ifs at * <;> omega
    unfold capacity at cp
    split at cp
    · next e =>
        obtain ⟨xt,yf,nt,ns,adj⟩ := e
        have fresh : y.1 ∉ p := by
          intro m
          have l := (hv y.1 (by simp [used,xt,add]; split <;> simp [m])).1
          rw [← yf] at l
          exact hy l
        refine ⟨_,.next hp adj nt ns fresh,?_⟩
        simpa [used,xt,yf] using old
    split at cp
    · next e =>
        obtain ⟨xf,yt,ns,nt,same⟩ := e
        have ex : (x.1,false) = x := Prod.ext rfl xf.symm
        have ey : (x.1,true) = y := Prod.ext same yt.symm
        refine ⟨p,same ▸ hp,?_⟩
        simp only [used,yt,ite_true,← same,add,ite_eq_right ns]
        intro v m
        rcases mem_insert.mp m with rfl | m
        · rw [ex,ey]
          exact ⟨mem_insert_of_mem hx,pos,by simp [bump,eq]; omega⟩
        exact old v (by simpa [used,xf] using m)
    omega
  · intro i j m
    rw [bump,u i j (by grind)]
    grind
  · intro i
    rw [shift,n]
    split_ifs <;> omega

lemma extract (hf : Feasible a₀ b₀ C F) (k : ℕ) (val : net F a₀ = k) :
    ∃ u, Pack G s t k u ∧ ∀ v ∈ u, 0 < F (v,false) (v,true) := by
  induction k generalizing F with
  | zero => exact ⟨∅,.nil,by simp⟩
  | succ k ih =>
    have start : effect G s t F {a₀} a₀ :=
      ⟨F,⟨∅,.start,by simp [used,add]⟩,fun i j => ⟨(hf.1 i j).1,le_rfl⟩,
        fun _ _ _ => rfl,fun _ => by simp⟩
    have mono : ∀ S T : Finset W, S ⊆ T → ∀ z, effect G s t F S z → effect G s t F T z := by
      rintro S T h z ⟨g,⟨p,hp,hv⟩,b,u,n⟩
      exact ⟨g,⟨p,hp,fun v m => ⟨h (hv v m).1,(hv v m).2⟩⟩,b,
        fun i j m => u i j (mt (@h j) m),n⟩
    obtain ⟨S,hs,hp,closed⟩ := explore a₀ (fun x y => 0 < F x y) _ start mono (step G s t F hf.1)
    have ht : b₀ ∈ S := by
      by_contra ht
      have l : net F a₀ ≤ 0 := by
        rw [balance hf (show Cut a₀ b₀ S from ⟨hs,ht⟩)]
        apply sum_nonpos
        intro x hx
        apply sum_nonpos
        intro y hy
        exact sub_nonpos.mpr ((le_of_not_gt (mt (closed x hx y) (mem_compl.mp hy))).trans
          (hf.1 y x).1)
      omega
    obtain ⟨g,⟨p,path,hv⟩,b,_,n⟩ := hp b₀ ht
    have hg : Feasible a₀ b₀ C g :=
      ⟨fun i j => ⟨(b i j).1,(b i j).2.trans (hf.1 i j).2⟩,
        fun i a d => by simp [n,hf.2 i a d,a,d]⟩
    obtain ⟨u,pack,hu⟩ := ih g hg (by simp [n,val])
    have dis : Disjoint p u := by
      apply disjoint_left.mpr
      intro v m l
      exact (hu v l).ne' (hv v m).2.2
    exact ⟨_,.cons path pack dis,fun v m => (mem_union.mp m).elim
      (fun l => (hv v l).2.1) (fun l => (hu v l).trans_le (b _ _).2)⟩

def blocked (S : Finset W) := univ.filter fun v : V =>
  v ≠ s ∧ v ≠ t ∧ (v,false) ∈ S ∧ (v,true) ∉ S

def ClosedEdges (S : Finset W) := ∀ x ∈ S, ∀ y, edge G s t x y → y ∈ S

lemma count (S : Finset W) (h : ClosedEdges G s t S) :
    cap C S = ((blocked s t S).card : ℤ) := by
  let f (v : V) := (v,false)
  have inj : Function.Injective f := fun _ _ e => (Prod.mk.inj e).1
  let T := (blocked s t S).image f
  have sub : T ⊆ S := by
    intro x hx
    obtain ⟨v,m,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp m).2.2.2.1
  have row : ∀ x ∈ S, (∑ y ∈ Sᶜ, C x y) = if x ∈ T then 1 else 0 := by
    intro x hx
    have onlyGate (y : W) (hy : y ∈ Sᶜ) : C x y = if gate s t x y then 1 else 0 :=
      ite_eq_right (mt (h x hx y) (mem_compl.mp hy))
    rw [sum_congr rfl onlyGate]
    by_cases m : x ∈ T
    · obtain ⟨v,mv,rfl⟩ := mem_image.mp m
      obtain ⟨a,b,_,d⟩ := (mem_filter.mp mv).2
      rw [sum_eq_single_of_mem (v,true) (mem_compl.mpr d),ite_eq_left m]
      · simp [gate,f,a,b]
      intro y _ ne
      exact ite_eq_right fun e => ne (Prod.ext e.2.2.2.2.symm e.2.1)
    rw [ite_eq_right m]
    refine sum_eq_zero fun y hy => ite_eq_right fun e => m ?_
    obtain ⟨a,b,c,d,l⟩ := e
    exact mem_image.mpr ⟨x.1,mem_filter.mpr ⟨mem_univ _,c,d,
      by rwa [← a,Prod.mk.eta],by rw [l,← b,Prod.mk.eta]; exact mem_compl.mp hy⟩,Prod.ext rfl a.symm⟩
  unfold cap
  rw [sum_congr rfl row,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
  simp [T,card_image_of_injective _ inj]

lemma separates (ne : s ≠ t) (S : Finset W) (hs : Cut a₀ b₀ S) (h : ClosedEdges G s t S) :
    Separates G s t (blocked s t S) := by
  refine ⟨by simp [blocked],by simp [blocked],?_⟩
  have reach : ∀ x p, Path G s t x p → (∀ v ∈ p, v ∉ blocked s t S) →
      x = s ∨ (x,false) ∈ S := by
    intro x p path
    induction path with
    | start => exact fun _ => .inl rfl
    | @next x y p _ adj nt ns _ ih =>
      intro avoid
      have inside : (x,true) ∈ S := by
        by_cases e : x = s
        · exact e.symm ▸ hs.1
        simp only [add,ite_eq_right e] at avoid
        have m := (ih fun v hv => avoid v (mem_insert_of_mem hv)).resolve_left e
        by_contra out
        exact avoid x (mem_insert_self ..) (mem_filter.mpr ⟨mem_univ _,e,nt,m,out⟩)
      exact .inr (h _ inside _ ⟨rfl,rfl,nt,ns,adj⟩)
  intro p path
  by_contra! avoid
  exact hs.2 ((reach t p path avoid).resolve_left ne.symm)

/-- comb.order.menger.proof. Matching extrema for internally disjoint paths and vertex cuts. -/
theorem menger (ne : s ≠ t) (na : ¬ G.Adj s t) :
    ∃ k u D, Pack G s t k u ∧ Separates G s t D ∧ k = D.card ∧
      (∀ j v, Pack G s t j v → j ≤ k) ∧ ∀ T, Separates G s t T → D.card ≤ T.card := by
  obtain ⟨g,S,hg,hs,val,_,_,minimal⟩ :=
    maxFlow (s := a₀) (t := b₀) (by simp) (nonneg G s t)
  have nn (T : Finset W) : 0 ≤ cap C T :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => nonneg G s t x y
  let k := (cap C S).toNat
  have ek : net g a₀ = k := by rw [val,Int.toNat_of_nonneg (nn S)]
  obtain ⟨u,pack,_⟩ := extract G s t g hg k ek
  let T := univ.filter fun x : W => x = a₀ ∨ (x.2 = false ∧ x.1 ≠ t)
  have ct : Cut a₀ b₀ T := by simp [T,Cut]
  have small : ClosedEdges G s t T := by
    intro x hx y e
    have eq := (mem_filter.mp hx).2.resolve_right (fun m => by have := m.1; simp [e.1] at this)
    subst x
    refine mem_filter.mpr ⟨mem_univ _,.inr ⟨e.2.1,?_⟩⟩
    intro l
    exact na (l ▸ (show G.Adj s y.1 from e.2.2.2.2))
  have lt : cap C S < N := by
    apply lt_of_le_of_lt (minimal T ct)
    rw [count G s t T small]
    have := card_le_univ (blocked s t T)
    omega
  have closed : ClosedEdges G s t S := by
    intro x hx y e
    by_contra out
    have l : C x y ≤ cap C S :=
      (single_le_sum (f := C x) (fun j _ => nonneg G s t x j) (mem_compl.mpr out)).trans
        (single_le_sum (f := fun i => ∑ j ∈ Sᶜ, C i j)
          (fun i _ => sum_nonneg fun j _ => nonneg G s t i j) hx)
    rw [capacity,ite_eq_left e] at l
    exact lt.not_ge l
  have sep := separates G s t ne S hs closed
  have size : k = (blocked s t S).card := by
    rw [val,count G s t S closed] at ek
    omega
  exact ⟨k,u,_,pack,sep,size,fun j v p => (easy G s t p _ sep).trans_eq size.symm,
    fun D h => size ▸ easy G s t pack D h⟩

end
end Arche.Lessons.Matchings.Menger
