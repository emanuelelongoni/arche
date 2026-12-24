import Mathlib
import Arche.Lessons.Graphs.Basic
import Arche.Lessons.Exterior.CauchyBinet

import Arche.Lessons.Graphs.Pitman
open SimpleGraph Matrix Finset
open scoped Classical
noncomputable section
namespace Arche.Lessons.Graphs.MatrixTree
open Arche.Lessons.Exterior.CauchyBinet
variable {V R : Type} [CommRing R] {n m : ℕ}

def inc (r x y : Fin n → V) : Matrix (Fin n) (Fin n) R :=
  of fun i j => (if r i = x j then 1 else 0) - (if r i = y j then 1 else 0)

structure Rows (o : V) (r : Fin n → V) : Prop where
  inj : Function.Injective r
  ne : ∀ i, r i ≠ o
  all : ∀ v, v ≠ o → ∃ i, r i = v

lemma unitMinor [Fintype V] (G : SimpleGraph V) (t : G.IsTree)
    (o : V) (r x y : Fin n → V) (hr : Rows o r)
    (h : Function.Injective fun j => s(x j,y j))
    (adj : ∀ j, G.Adj (x j) (y j)) :
    (inc r x y : Matrix _ _ R).det ^ 2 = 1 := by
  induction n generalizing V with
  | zero => simp
  | succ n ih =>
    have : Nontrivial V := ⟨_,_,hr.ne 0⟩
    obtain ⟨l,hl,d⟩ : ∃ l, l ≠ o ∧ G.degree l = 1 := by
      obtain ⟨u,v,ne,du,dv⟩ := t.exists_ne_and_degree_eq_one
      by_cases e : u = o
      · exact ⟨v,e ▸ ne.symm,dv⟩
      exact ⟨u,e,du⟩
    obtain ⟨i,hi⟩ := hr.all l hl
    obtain ⟨a,ha,hu⟩ := degree_eq_one_iff_existsUnique_adj.mp d
    have card : Fintype.card V = n+1+1 := by
      let f : Option (Fin (n+1)) → V := fun z => z.elim o r
      have bf : Function.Bijective f := by
        constructor
        · rintro (_|i) (_|j) <;> simp [f,hr.ne,Ne.symm (hr.ne _),hr.inj.eq_iff]
        · intro v
          by_cases e : v = o
          · exact ⟨none,e.symm⟩
          obtain ⟨k,hk⟩ := hr.all v e
          exact ⟨some k,hk⟩
      simpa using (Fintype.card_congr (Equiv.ofBijective f bf)).symm
    let edges : Fin (n+1) → G.edgeSet := fun j => ⟨s(x j,y j),adj j⟩
    have onto : Function.Surjective edges := by
      apply (Fintype.bijective_iff_injective_and_card edges).mpr _ |>.2
      refine ⟨fun j k e => h (congrArg Subtype.val e),?_⟩
      have c := t.card_edgeFinset
      rw [edgeFinset_card] at c
      rw [Fintype.card_fin]; omega
    obtain ⟨j,hj⟩ := onto ⟨s(l,a),ha⟩
    have ej : s(x j,y j) = s(l,a) := congrArg Subtype.val hj
    have other (k) (hk : k ≠ j) : x k ≠ l ∧ y k ≠ l := by
      constructor
      · intro e
        have b := hu _ (e ▸ adj k)
        exact hk (h (show s(x k,y k) = s(x j,y j) by rw [ej,e,b]))
      · intro e
        have b := hu _ (e ▸ (adj k).symm)
        exact hk (h (show s(x k,y k) = s(x j,y j) by rw [ej,e,b,Sym2.eq_swap]))
    let U := {v : V // v ≠ l}
    let r' : Fin n → U := fun k => ⟨r (i.succAbove k), fun e =>
      i.succAbove_ne k (hr.inj (e.trans hi.symm))⟩
    let x' : Fin n → U := fun k => ⟨_,(other _ (j.succAbove_ne k)).1⟩
    let y' : Fin n → U := fun k => ⟨_,(other _ (j.succAbove_ne k)).2⟩
    have rows : Rows (⟨o,hl.symm⟩ : U) r' := by
      refine ⟨fun u v e => Fin.succAbove_right_injective (hr.inj (congrArg Subtype.val e)),
        fun k e => hr.ne _ (congrArg Subtype.val e),?_⟩
      intro v hv
      obtain ⟨k,hk⟩ := hr.all v.val (fun e => hv (Subtype.ext e))
      obtain ⟨p,hp⟩ := Fin.exists_succAbove_eq (show k ≠ i by
        rintro rfl; exact v.property (hk.symm.trans hi))
      exact ⟨p,Subtype.ext ((congrArg r hp).trans hk)⟩
    have inj : Function.Injective fun k => s(x' k,y' k) := by
      intro u v e
      apply Fin.succAbove_right_injective (p := j)
      apply h
      exact congrArg (Sym2.map (Subtype.val : U → V)) e
    have sub := ih (V := U) (G.induce {l}ᶜ)
      ⟨t.connected.induce_compl_singleton_of_degree_eq_one d,t.2.induce _⟩
      _ r' x' y' rows inj (fun k => adj _)
    let A : Matrix (Fin (n+1)) (Fin (n+1)) R := inc r x y
    have minor : A.submatrix i.succAbove j.succAbove = inc r' x' y' := by
      ext u v
      simp [A,inc,U,r',x',y']
    change A.det ^ 2 = _
    rw [det_succ_row A i, sum_eq_single j, mul_pow, minor, sub, mul_one, mul_pow,
      ← pow_mul, mul_comm _ 2, pow_mul, neg_sq, one_pow, one_pow, one_mul]
    · rcases Sym2.eq_iff.mp ej with ⟨p,q⟩|⟨p,q⟩ <;> simp [A,inc,hi,p,q,ha.ne]
    · intro k _ hk
      simp [A,inc,hi,(other k hk).1.symm,(other k hk).2.symm]
    · simp

lemma zeroMinor (G : SimpleGraph V) (t : ¬ G.Connected)
    (o : V) (r x y : Fin n → V) (hr : Rows o r)
    (adj : ∀ j, G.Adj (x j) (y j)) :
    (inc r x y : Matrix _ _ R).det = 0 := by
  obtain ⟨v,hv⟩ : ∃ v, ¬ G.Reachable o v := by
    by_contra! h
    have : Nonempty V := ⟨o⟩
    exact t ⟨fun u v => (h u).symm.trans (h v)⟩
  obtain ⟨i,hi⟩ := hr.all v (by rintro rfl; exact hv Reachable.rfl)
  let c : Fin n → R := fun k => if G.Reachable v (r k) then 1 else 0
  have s (z : V) : (∑ k, c k * (if r k = z then 1 else 0)) =
      if G.Reachable v z then 1 else 0 := by
    by_cases hz : z = o
    · subst z; simp [hr.ne,show ¬ G.Reachable v o from fun h => hv h.symm]
    obtain ⟨u,rfl⟩ := hr.all z hz
    simp [hr.inj.eq_iff,c]
  let A : Matrix (Fin n) (Fin n) R := inc r x y
  have rows : (∑ k, c k • A k) = 0 := by
    funext j
    rw [Finset.sum_apply]
    have eq : G.Reachable v (x j) ↔ G.Reachable v (y j) :=
      ⟨fun h => h.trans (adj j).reachable,fun h => h.trans (adj j).reachable.symm⟩
    simp only [Pi.smul_apply,smul_eq_mul,A,inc,of_apply,mul_sub,sum_sub_distrib,s,eq,
      sub_self,Pi.zero_apply]
  have h := det_updateRow_sum A i c
  rw [rows,det_eq_zero_of_row_eq_zero i (by simp), show c i = 1 by
    simp [c,hi,Reachable.rfl],one_smul] at h
  exact h.symm


variable [Fintype V]
def lap (w : Sym2 V → R) : Matrix V V R :=
  of fun u v => if u = v then ∑ z, if u = z then 0 else w s(u,z) else -w s(u,v)

def trees (w : Sym2 V → R) : R :=
  ∑ T : {G : SimpleGraph V // G.IsTree}, ∏ e ∈ T.val.edgeFinset, w e

structure Pairs (x y : Fin m → V) : Prop where
  ne : ∀ j, x j ≠ y j
  inj : Function.Injective fun j => s(x j,y j)
  all : ∀ u v : V, u ≠ v → ∃ j, s(x j,y j) = s(u,v)

lemma enumerate (V : Type) [Fintype V] : ∃ m, ∃ x y : Fin m → V, Pairs x y := by
  let E := (⊤ : SimpleGraph V).edgeSet
  let e := (Fintype.equivFin E).symm
  have rep (i) : ∃ u v, s(u,v) = (e i).val := by
    generalize (e i).val = z
    induction z using Sym2.ind with | _ u v => exact ⟨u,v,rfl⟩
  choose x y h using rep
  refine ⟨_,x,y,fun i => ?_,fun i j a => e.injective (Subtype.ext
    ((h i).symm.trans (a.trans (h j)))),fun u v huv => ?_⟩
  · have a : s(x i,y i) ∈ (⊤ : SimpleGraph V).edgeSet := h i ▸ (e i).property
    simpa using a
  · obtain ⟨i,hi⟩ := e.surjective ⟨s(u,v),by simp [E,huv]⟩
    exact ⟨i,(h i).trans (congrArg Subtype.val hi)⟩

def B (x y : Fin m → V) : Matrix V (Fin m) R :=
  of fun u j => (if u = x j then 1 else 0) - (if u = y j then 1 else 0)

lemma factor (x y : Fin m → V) (p : Pairs x y) (w : Sym2 V → R) :
    lap w = B (R := R) x y * diagonal (fun j => w s(x j,y j)) * (B (R := R) x y)ᵀ := by
  let D := B (R := R) x y * diagonal (fun j => w s(x j,y j)) * (B (R := R) x y)ᵀ
  have off (u v : V) (h : u ≠ v) : D u v = -w s(u,v) := by
    obtain ⟨i,hi⟩ := p.all u v h
    unfold D
    rw [Matrix.mul_apply,sum_eq_single i]
    · rw [mul_diagonal,transpose_apply,hi]
      rcases Sym2.eq_iff.mp hi with ⟨a,b⟩|⟨a,b⟩ <;> simp [B,a,b,h,h.symm]
    · intro j _ hj
      have ne : s(x j,y j) ≠ s(u,v) := fun e => hj (p.inj (e.trans hi.symm))
      rw [Ne,Sym2.eq_iff] at ne
      rw [mul_diagonal, transpose_apply]
      simp only [B,of_apply]
      split_ifs <;> simp
      all_goals grind
    · simp
  ext u v
  by_cases h : u = v
  · subst v
    have z : ∑ v, D u v = 0 := by
      simp only [D, Matrix.mul_apply, transpose_apply]
      rw [sum_comm]
      apply sum_eq_zero
      intro i _
      rw [← mul_sum]
      simp [B,sum_sub_distrib]
    rw [← add_sum_erase _ _ (mem_univ u)] at z
    change lap w u u = D u u
    rw [eq_neg_of_add_eq_zero_left z]
    simp only [lap, of_apply, ite_true, ← sum_neg_distrib]
    rw [← add_sum_erase _ _ (mem_univ u), ite_eq_left rfl, zero_add]
    exact sum_congr rfl fun v hv => by simp [off u v (ne_of_mem_erase hv).symm,
      (ne_of_mem_erase hv).symm]
  · exact (ite_eq_right h).trans (off u v h).symm

def graph (x y : Fin m → V) (s : Sets n m) :=
  fromEdgeSet (Set.range fun j => s(x (idx s j),y (idx s j)))

lemma edgeImage (x y : Fin m → V) (p : Pairs x y) (s : Sets n m) :
    (graph x y s).edgeFinset = univ.image (fun j => s(x (idx s j),y (idx s j))) := by
  ext e
  rw [mem_edgeFinset, graph,edgeSet_fromEdgeSet]
  simp only [Set.mem_sdiff,Set.mem_range,mem_image,mem_univ,true_and]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  obtain ⟨j,rfl⟩ := h
  simp [Sym2.diagSet,p.ne]

lemma graphImage (x y : Fin m → V) (p : Pairs x y) (s : Sets n m) :
    (graph x y s).edgeFinset = s.val.image (fun j => s(x j,y j)) := by
  rw [edgeImage x y p,← rangeIdx s,image_image]
  rfl

lemma covers (x y : Fin m → V) (p : Pairs x y) (G : SimpleGraph V)
    (c : G.edgeFinset.card = n) : ∃ s : Sets n m, graph x y s = G := by
  let f := fun j => s(x j,y j)
  let a := univ.filter fun j => f j ∈ G.edgeFinset
  have ha : a.image f = G.edgeFinset := by
    ext z
    constructor
    · intro hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hj).2
    · induction z using Sym2.ind with
      | _ u v =>
        intro h
        obtain ⟨j,hj⟩ := p.all u v ((G.mem_edgeSet.mp (mem_edgeFinset.mp h)).ne)
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,by unfold f; rw [hj]; exact h⟩,hj⟩
  have ca : a.card = n := by rw [← card_image_of_injective a (show Function.Injective f from p.inj),ha,c]
  refine ⟨⟨a,ca⟩,?_⟩
  apply edgeSet_injective
  ext z
  rw [← mem_edgeFinset,← mem_edgeFinset,graphImage x y p]
  exact Iff.of_eq (congrArg (z ∈ ·) ha)

/-- comb.graphs.matrix-tree.proof-by-cauchy-binet. The rows list all vertices except o.
The columns may have either orientation since each minor occurs twice. -/
theorem matrixTree (w : Sym2 V → R) (o : V) (r : Fin n → V) (hr : Rows o r)
    (hc : Fintype.card V = n+1) : ((lap w).submatrix r r).det = trees w := by
  obtain ⟨m,x,y,p⟩ := enumerate V
  let A := B (R := R) x y
  let W := diagonal fun j => w s(x j,y j)
  let F (s : Sets n m) := (graph x y s).IsTree
  let P (s : Sets n m) := ∏ e ∈ (graph x y s).edgeFinset, w e
  rw [factor x y p]
  change ((A * W * Aᵀ).submatrix r r).det = _
  rw [submatrix_mul _ _ r id r Function.bijective_id, expansion]
  unfold minors
  trans ∑ s : Sets n m, if F s then P s else 0
  · apply sum_congr rfl
    intro s _
    let u := x ∘ idx s
    let v := y ∘ idx s
    let C : Matrix (Fin n) (Fin n) R := inc r u v
    have left : ((A * W).submatrix r id).submatrix id (idx s) =
        C * diagonal (fun j => w s(u j,v j)) := by
      ext i j
      simp [W,mul_diagonal,A,B,C,inc,u,v]
    have right : (Aᵀ.submatrix id r).submatrix (idx s) id = Cᵀ := rfl
    have inj : Function.Injective fun j => s(u j,v j) := p.inj.comp (idx s).injective
    have adj (j) : (graph x y s).Adj (u j) (v j) :=
      (fromEdgeSet_adj _).mpr ⟨⟨j,rfl⟩,p.ne _⟩
    have prod : P s = ∏ j, w s(u j,v j) := by
      unfold P
      rw [edgeImage x y p]
      exact prod_image (f := w) (s := univ) inj.injOn
    rw [left,right,det_mul,det_diagonal,det_transpose,← prod,
      mul_right_comm, ← sq]
    split_ifs with h
    · rw [show C.det ^ 2 = 1 from unitMinor _ h o r u v hr inj adj,one_mul]
    · have nc : ¬ (graph x y s).Connected := by
        intro c
        apply h
        refine isTree_iff_connected_and_card.mpr ⟨c,?_⟩
        rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,hc,← edgeFinset_card,
          graphImage x y p,card_image_of_injective _ p.inj,s.property]
      rw [show C.det = 0 from zeroMinor _ nc o r u v hr adj,zero_pow (by decide),zero_mul]
  rw [← sum_filter]
  unfold trees
  apply sum_bij (fun s hs => ⟨graph x y s,(mem_filter.mp hs).2⟩)
  · intros; exact mem_univ _
  · intro s _ t _ e
    have he : graph x y s = graph x y t := congrArg Subtype.val e
    have eq := congrArg (fun G : SimpleGraph V => G.edgeFinset) he
    simp only [graphImage x y p] at eq
    exact Subtype.ext (Finset.image_injective p.inj eq)
  · intro T _
    obtain ⟨s,hs⟩ := covers x y p T.val
      (show T.val.edgeFinset.card = n by have := T.property.card_edgeFinset; omega)
    exact ⟨s,mem_filter.mpr ⟨mem_univ _,show (graph x y s).IsTree from hs.symm ▸ T.property⟩,
      Subtype.ext hs⟩
  · intros; rfl


-- Deletion and contraction. Orient each tree toward the surviving endpoint j.
-- A parent records which end of an edge is closer to j.
namespace Contraction
open Arche.Lessons.Graphs.Pitman

def parents (o : V) := univ.filter fun f : V → V => Good f ∧ ∀ x, f x = x ↔ x = o

lemma memParents {f : V → V} {v : V} :
    f ∈ parents v ↔ Good f ∧ ∀ x, f x = x ↔ x = v := by simp [parents]

def weight (w : Sym2 V → R) (o x y : V) := if x = o then 1 else w s(x,y)

lemma byParents (w : Sym2 V → R) (o : V) :
    trees w = ∑ f ∈ parents o, ∏ x, weight w o x (f x) := by
  symm
  unfold trees
  have tr (f : V → V) (hf : f ∈ parents o) : (underlying f).IsTree :=
    rooted (mem_filter.mp hf).2.1 o (mem_filter.mp hf).2.2
  apply sum_bij (fun f hf => ⟨underlying f,tr f hf⟩)
  · intros; exact mem_univ _
  · intro f hf g hg e
    exact uniqueParent (mem_filter.mp hf).2.1
      (fun x hx => ((mem_filter.mp hg).2.2 x).mpr (((mem_filter.mp hf).2.2 x).mp hx))
      (show underlying f = underlying g from congrArg Subtype.val e).le
  · intro T _
    obtain ⟨f,h,fix,e⟩ := orient T.val T.property o
    exact ⟨f,mem_filter.mpr ⟨mem_univ _,h,fix⟩,Subtype.ext e⟩
  · intro f hf
    obtain ⟨h,fix⟩ := (mem_filter.mp hf).2
    have inj : Set.InjOn (fun x => s(x,f x)) (active f) := by
      intro u hu v _ e
      rcases Sym2.eq_iff.mp e with b|⟨b,c⟩
      · exact b.1
      exact (noTwo h (mem_filter.mp hu).2 (by rw [c]; exact b.symm)).elim
    change _ = ∏ e ∈ (underlying f).edgeFinset, w e
    rw [undEdges,prod_image inj,active,prod_filter]
    simp [weight,fix]

variable {o : V} {r : Fin m → V} (hr : Rows o r)
include hr in
lemma splitSum (F : V → R) : ∑ v, F v = F o + ∑ i, F (r i) := by
  rw [← add_sum_erase _ _ (mem_univ o)]
  congr 1
  symm
  apply sum_bij (fun i _ => r i)
  · exact fun i _ => mem_erase.mpr ⟨hr.ne i,mem_univ _⟩
  · exact fun _ _ _ _ e => hr.inj e
  · intro v hv
    obtain ⟨i,e⟩ := hr.all v (ne_of_mem_erase hv)
    exact ⟨i,mem_univ _,e⟩
  · intros; rfl

def merge (w : Sym2 V → R) (o : V) (r : Fin m → V) (j : Fin m) : Sym2 (Fin m) → R :=
  Sym2.lift ⟨fun a b => w s(r a,r b) + (if a = j then w s(o,r b) else 0)
    + (if b = j then w s(o,r a) else 0),by
      intro a b; dsimp; rw [Sym2.eq_swap]; ring⟩

def omitEdge (w : Sym2 V → R) (o v : V) (e : Sym2 V) := if e = s(o,v) then 0 else w e

include hr in
lemma diagonalEntry (w : Sym2 V → R) (i : Fin m) :
    lap w (r i) (r i) = w s(o,r i) + ∑ k, if i = k then 0 else w s(r i,r k) := by
  simp only [lap, of_apply,ite_true]
  rw [splitSum hr,ite_eq_right (hr.ne i),Sym2.eq_swap]
  simp [hr.inj.eq_iff]

include hr in
lemma smallerMinor (w : Sym2 V → R) (i j k : Fin m) (hi : i ≠ j) (hk : k ≠ j) :
    lap w (r i) (r k) = lap (merge w o r j) i k := by
  by_cases e : i = k
  · subst k
    rw [diagonalEntry hr]
    simp only [lap,of_apply,ite_true,merge,Sym2.lift_mk,ite_eq_right hi,add_zero]
    rw [← add_sum_erase _ _ (mem_univ j),← add_sum_erase _ (fun z =>
      if i = z then (0:R) else w s(r i,r z) + if z = j then w s(o,r i) else 0) (mem_univ j)]
    simp only [ite_eq_right hi,ite_true]
    rw [← add_assoc,add_comm (w s(r i,r j))]
    congr 1
    exact sum_congr rfl fun z hz => by simp [ne_of_mem_erase hz]
  · simp [lap,hr.inj.eq_iff,e,merge,hi,hk]

lemma detStep {r : Fin (n+1) → V} (hr : Rows o r) (w : Sym2 V → R) (j : Fin (n+1)) :
    ((lap w).submatrix r r).det =
      ((lap (omitEdge w o (r j))).submatrix r r).det +
      w s(o,r j) * ((lap (merge w o r j)).submatrix j.succAbove j.succAbove).det := by
  let A := (lap w).submatrix r r
  let D := (lap (omitEdge w o (r j))).submatrix r r
  have diff (i k) : D i k = A i k - if i = j ∧ k = j then w s(o,r j) else 0 := by
    change lap _ (r i) (r k) = lap _ (r i) (r k) - _
    by_cases h : i = k
    · subst k
      rw [diagonalEntry hr,diagonalEntry hr]
      simp only [omitEdge,Sym2.eq_iff,hr.ne,hr.inj.eq_iff,Ne.symm (hr.ne _)]
      by_cases e : i = j <;> simp [e]
    simp [lap,omitEdge,hr.inj.eq_iff,h,hr.ne]
    grind
  have sub : A.submatrix j.succAbove j.succAbove =
      (lap (merge w o r j)).submatrix j.succAbove j.succAbove := by
    ext a b; exact smallerMinor hr w _ _ _ (j.succAbove_ne a) (j.succAbove_ne b)
  let u := fun k => if k = j then w s(o,r j) else 0
  have e : A = D.updateRow j (D j + u) := by
    ext i k
    by_cases h : i = j <;> simp [h,diff,u]
  change A.det = D.det + _
  rw [e,det_updateRow_add,updateRow_eq_self,det_succ_row (D.updateRow j u) j,sum_eq_single j]
  · have eq : (D.updateRow j u).submatrix j.succAbove j.succAbove =
        A.submatrix j.succAbove j.succAbove := by
      ext a b; simp [Fin.succAbove_ne,diff]
    rw [eq,sub,← two_mul, pow_mul]
    simp [u]
  · intro k _ h; simp [u,h]
  · simp

def options (o : V) (r : Fin m → V) (j : Fin m) (h : Fin m → Fin m) (i : Fin m) :=
  if i ≠ j ∧ h i = j then {r (h i),o} else ({r (h i)} : Finset V)

omit [Fintype V] in
include hr in
lemma localSum (w : Sym2 V → R) (j : Fin m) (h : Fin m → Fin m) (i : Fin m) :
    weight (merge w o r j) j i (h i) =
    ∑ y ∈ options o r j h i, weight w (r j) (r i) y := by
  by_cases a : i = j
  · subst i; simp [options,weight]
  by_cases b : h i = j
  · simp [weight,options,a,b,hr.ne,hr.inj.eq_iff,merge,Sym2.eq_swap]
  simp [weight,options,a,b,hr.inj.eq_iff,merge]

omit [Fintype V] in
include hr in
lemma projection (j : Fin m) : ∃ q : V → Fin m, q o = j ∧ ∀ i, q (r i) = i := by
  have : Nonempty (Fin m) := ⟨j⟩
  refine ⟨Function.update (Function.invFun r) o j,by simp,fun i => ?_⟩
  rw [Function.update_of_ne (hr.ne i),Function.leftInverse_invFun hr.inj]

variable {q : V → Fin m} {j : Fin m} (qo : q o = j) (qr : ∀ i, q (r i) = i)

def lifts (o : V) (r : Fin m → V) (j : Fin m) (f : V → V) (h : Fin m → Fin m) :=
  f o = r j ∧ ∀ i, f (r i) ∈ options o r j h i

include hr qo qr in
lemma collapse {f : V → V} (hf : f ∈ parents (r j)) (fo : f o = r j) :
    (q ∘ f ∘ r) ∈ parents j ∧ lifts o r j f (q ∘ f ∘ r) := by
  obtain ⟨good,fix⟩ := (mem_filter.mp hf).2
  let h := q ∘ f ∘ r
  have hj : h j = j := by simp [h,(fix _).mpr rfl,qr]
  have fx (i) : h i = i ↔ i = j := by
    refine ⟨fun e => ?_,by rintro rfl; exact hj⟩
    by_cases b : f (r i) = o
    · simpa [h,b,qo] using e.symm
    obtain ⟨k,hk⟩ := hr.all _ b
    have ki : k = i := by simpa [h,← hk,qr] using e
    exact hr.inj ((fix _).mp (by rw [← hk,ki]))
  refine ⟨memParents.mpr ⟨?_,fx⟩,fo,?_⟩
  · intro P base step i
    have aux := good (fun v => P (q v)) (by
      intro v hv; rw [(fix _).mp hv,qr]; exact base _ hj) (by
      intro v hv ih
      by_cases b : v = o
      · rw [b,qo]; exact base _ hj
      obtain ⟨k,rfl⟩ := hr.all _ b
      rw [qr]
      exact step k (mt (fx k).mp (fun e => hv ((fix _).mpr (congrArg r e)))) ih)
    simpa [qr] using aux (r i)
  · intro i
    by_cases b : f (r i) = o
    · have a : i ≠ j := by rintro rfl; exact hr.ne _ (((fix _).mpr rfl).symm.trans b)
      simp [options,b,qo,a]
    obtain ⟨k,hk⟩ := hr.all _ b
    simp [options,← hk,qr]
    split <;> simp

include hr qo qr in
lemma expand {f : V → V} {h : Fin m → Fin m} (hh : h ∈ parents j)
    (hl : lifts o r j f h) : f ∈ parents (r j) ∧ q ∘ f ∘ r = h := by
  obtain ⟨good,fix⟩ := memParents.mp hh
  have hj : h j = j := (fix _).mpr rfl
  have fj : f (r j) = r j := by simpa [options,hj] using hl.2 j
  have opt (i) : f (r i) = r (h i) ∨ f (r i) = o ∧ h i = j := by
    have e := hl.2 i
    unfold options at e
    split at e <;> simp at e <;> grind
  have eq (i) : q (f (r i)) = h i := by
    rcases opt i with a|⟨a,b⟩
    · rw [a,qr]
    rw [a,qo,b]
  have fx (i) (ne : h i ≠ i) : f (r i) ≠ r i := by
    intro e; exact ne ((eq i).symm.trans (by rw [e,qr]))
  refine ⟨mem_filter.mpr ⟨mem_univ _,?_,?_⟩,funext eq⟩
  · intro P base step v
    have po : P o := step o (by rw [hl.1]; exact hr.ne _) (by rw [hl.1]; exact base _ fj)
    by_cases b : v = o
    · exact b.symm ▸ po
    obtain ⟨i,rfl⟩ := hr.all _ b
    apply good (fun k => P (r k)) _ _ i
    · intro k hk; rw [(fix k).mp hk]; exact base _ fj
    intro k hk ih
    apply step _ (fx k hk)
    rcases opt k with a|a
    · rwa [a]
    rw [a.1]; exact po
  · intro v
    refine ⟨fun e => ?_,by rintro rfl; exact fj⟩
    by_cases b : v = o
    · rw [b] at e ⊢; exact e.symm.trans hl.1
    obtain ⟨i,rfl⟩ := hr.all _ b
    exact congrArg r ((fix _).mp (by by_contra ne; exact fx _ ne e))

include hr in
lemma coefficient (w : Sym2 V → R) (j : Fin m) :
    (∑ f ∈ parents (r j) with f o = r j, ∏ x, weight w (r j) x (f x)) =
    w s(o,r j) * trees (merge w o r j) := by
  obtain ⟨q,qo,qr⟩ := projection hr j
  rw [byParents _ j]
  simp_rw [localSum hr w j,prod_univ_sum]
  rw [sum_sigma',mul_sum]
  apply sum_bij (fun f _ => ⟨q ∘ f ∘ r,f ∘ r⟩)
  · intro f hf
    obtain ⟨a,b⟩ := mem_filter.mp hf
    obtain ⟨h,_,c⟩ := collapse hr qo qr a b
    exact mem_sigma.mpr ⟨h,Fintype.mem_piFinset.mpr c⟩
  · intro f hf g hg e
    have eq : f ∘ r = g ∘ r := by simpa using congrArg (fun z => z.2) e
    funext x
    by_cases h : x = o
    · subst x; exact (mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm
    obtain ⟨i,rfl⟩ := hr.all _ h
    exact congrFun eq i
  · rintro ⟨h,u⟩ hu
    obtain ⟨hh,b⟩ := mem_sigma.mp hu
    let f := fun x => if x = o then r j else u (q x)
    have fo : f o = r j := by simp [f]
    have eq : f ∘ r = u := by ext i; simp [f,hr.ne,qr]
    have hl : lifts o r j f h := ⟨fo,fun i => by
      rw [show f (r i) = u i from congrFun eq i]
      exact Fintype.mem_piFinset.mp b i⟩
    obtain ⟨a,c⟩ := expand hr qo qr hh hl
    exact ⟨f,mem_filter.mpr ⟨a,fo⟩,by rw [c,eq]⟩
  · intro f hf
    rw [← mul_prod_erase _ _ (mem_univ o)]
    have b := (mem_filter.mp hf).2
    rw [b,show weight w (r j) o (r j) = w s(o,r j) from ite_eq_right (hr.ne j).symm]
    congr 1
    symm
    apply prod_bij (fun i _ => r i)
    · exact fun i _ => mem_erase.mpr ⟨hr.ne i,mem_univ _⟩
    · exact fun _ _ _ _ e => hr.inj e
    · intro v hv
      obtain ⟨i,e⟩ := hr.all v (ne_of_mem_erase hv)
      exact ⟨i,mem_univ _,e⟩
    · intros; rfl

include hr in
lemma treeStep (w : Sym2 V → R) (j : Fin m) :
    trees w = trees (omitEdge w o (r j)) + w s(o,r j) * trees (merge w o r j) := by
  rw [← coefficient hr,byParents w (r j),byParents (omitEdge w o (r j)) (r j),
    ← sum_filter_add_sum_filter_not (parents (r j)) (fun f => f o = r j),add_comm]
  congr 1
  rw [sum_filter]
  apply sum_congr rfl
  intro f _
  by_cases b : f o = r j
  · rw [ite_eq_right (not_not.mpr b)]
    symm
    apply prod_eq_zero (mem_univ o)
    simp [weight,omitEdge,b,(hr.ne j).symm]
  rw [ite_eq_left b]
  apply prod_congr rfl
  intro x _
  by_cases e : x = r j
  · simp [weight,e]
  have ne : s(x,f x) ≠ s(o,r j) := by rw [Ne,Sym2.eq_iff]; grind
  simp [weight,omitEdge,ne]

include hr in
lemma isolated (w : Sym2 V → R) (j : Fin m) (zero : ∀ i, w s(o,r i) = 0) :
    ((lap w).submatrix r r).det = trees w := by
  have : Nontrivial V := ⟨_,_,hr.ne j⟩
  have z : trees w = 0 := by
    apply sum_eq_zero
    intro T _
    obtain ⟨v,hv⟩ := T.property.connected.preconnected.exists_adj_of_nontrivial o
    obtain ⟨i,rfl⟩ := hr.all v hv.ne.symm
    exact prod_eq_zero (mem_edgeFinset.mpr hv) (zero i)
  let A := (lap w).submatrix r r
  have rows : (∑ k, (1:R) • Aᵀ k) = 0 := by
    funext i
    rw [Finset.sum_apply]
    simp only [one_smul,transpose_apply,A,submatrix_apply,Pi.zero_apply]
    rw [← add_sum_erase _ _ (mem_univ i),diagonalEntry hr,zero,zero_add,
      ← add_sum_erase _ _ (mem_univ i),ite_eq_left rfl,zero_add]
    apply eq_neg_iff_add_eq_zero.mp
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro k hk
    simp [lap,hr.inj.eq_iff,(ne_of_mem_erase hk).symm]
  have h := det_updateRow_sum Aᵀ j (fun _ => (1:R))
  rw [rows,det_eq_zero_of_row_eq_zero j (by simp),one_smul,det_transpose] at h
  exact h.symm.trans z.symm

/-- comb.graphs.matrix-tree.proof-by-contraction. Induct on the minor size, then
remove incident weights one at a time until the omitted vertex is isolated. -/
theorem matrixTreeByContraction (w : Sym2 V → R) (o : V) (r : Fin n → V)
    (hr : Rows o r) : ((lap w).submatrix r r).det = trees w := by
  induction n generalizing V with
  | zero =>
    have e (x : V) : x = o := by
      by_contra b
      obtain ⟨i,_⟩ := hr.all x b
      exact Fin.elim0 i
    have : Subsingleton V := ⟨fun x y => (e x).trans (e y).symm⟩
    have p : parents o = {id} := by
      ext f
      have hf : f = id := Subsingleton.elim _ _
      subst f
      rw [memParents]
      exact iff_of_true ⟨fun _ h _ x => h x rfl,fun x => iff_of_true rfl (e x)⟩
        (mem_singleton_self _)
    rw [byParents w o,p,sum_singleton]
    have h : ∀ x, weight w o x x = 1 := fun x => ite_eq_left (e x)
    simp [h]
  | succ n ih =>
    suffices ∀ s : Finset (Fin (n+1)), ∀ u : Sym2 V → R,
        (∀ i ∉ s, u s(o,r i) = 0) → ((lap u).submatrix r r).det = trees u from
      this univ w (by simp)
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun u hu => isolated hr u 0 (fun i => hu i (notMem_empty _))
    | @insert j s hj recu =>
      intro u hu
      have rows : Rows j j.succAbove :=
        ⟨Fin.succAbove_right_injective,j.succAbove_ne,fun _ e => Fin.exists_succAbove_eq e⟩
      have d := ih (merge u o r j) j j.succAbove rows
      have z := recu (omitEdge u o (r j)) (by
        intro i hi
        by_cases b : i = j
        · subst i; simp [omitEdge]
        simp [omitEdge,hu i (by simp [b,hi])])
      rw [detStep hr u j,treeStep hr u j,z,d]


end Contraction

/-- comb.graphs.matrix-tree.proof-by-cauchy-binet and comb.graphs.matrix-tree.proof-by-contraction.
At zero-one weights the surviving monomials count precisely the spanning trees. -/
theorem spanning (G : SimpleGraph V) :
    trees (fun e => if e ∈ G.edgeSet then (1:R) else 0) =
      Nat.card {T : {H : SimpleGraph V // H.IsTree} // T.val ≤ G} := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,← nsmul_one,← sum_const, sum_filter]
  unfold trees
  apply sum_congr rfl
  intro T _
  by_cases h : T.val ≤ G
  · rw [ite_eq_left h]
    apply prod_eq_one
    intro e he
    exact ite_eq_left (edgeSet_mono h (mem_edgeFinset.mp he))
  · rw [ite_eq_right h]
    have ex : ∃ x y, T.val.Adj x y ∧ ¬ G.Adj x y := by
      by_contra! a; exact h (fun x y => a x y)
    obtain ⟨x,y,a,b⟩ := ex
    apply prod_eq_zero (show s(x,y) ∈ T.val.edgeFinset from mem_edgeFinset.mpr a)
    exact ite_eq_right (show s(x,y) ∉ G.edgeSet from b)

end Arche.Lessons.Graphs.MatrixTree
