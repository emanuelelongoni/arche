import Mathlib
open Finset Classical
namespace Arche.Lessons.GraphSpectra.CancellingCycles
variable {R : Type} [CommRing R] {C F T : Type}

/-- comb.graphs.matrix-tree.proof-by-cancelling-cycles, sign of a selected cycle. -/
theorem cycleSign (l : ℕ) (hl : 1 ≤ l) :
    (-1:R)^(l-1) * (-1:R)^l = -1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [add_comm, Nat.add_sub_cancel, pow_succ, ← mul_assoc, ← mul_pow]
  simp

/-- comb.graphs.matrix-tree.proof-by-cancelling-cycles, step 2 over any ring. -/
theorem cancel (s : Finset C) :
    ∑ t ∈ s.powerset, (-1:R)^t.card = if s = ∅ then 1 else 0 := by
  classical
  have h := Finset.prod_one_add (f := fun _ : C => (-1:R)) s
  rw [show (∑ t ∈ s.powerset, (-1:R)^t.card) = ∏ _ ∈ s, (1 + (-1:R)) by
    simpa using h.symm]
  by_cases hs : s = ∅
  · simp [hs]
  · simp [hs, zero_pow (Finset.card_ne_zero.mpr (ne_empty_iff_nonempty.mp hs))]

open Function Equiv Equiv.Perm SimpleGraph Matrix
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {f : V → V}

-- The maximal selection follows f on every cycle and fixes everything else.
def allCycles (f : V → V) : Perm V :=
  Equiv.ofBijective (fun x => if x ∈ periodicPts f then f x else x)
    (Finite.injective_iff_bijective.mp (by
      intro x y e
      have b := bijOn_periodicPts (f := f)
      dsimp at e
      split_ifs at e with hx hy hy
      · exact b.injOn hx hy e
      · exact (hy (e ▸ b.mapsTo hx)).elim
      · exact (hx (e.symm ▸ b.mapsTo hy)).elim
      · exact e))

lemma follows (σ : Perm V) :
    (∀ x ∈ σ.supportFinset, σ x = f x) ↔ σ.cycleFactorsFinset ⊆ (allCycles f).cycleFactorsFinset := by
  constructor
  · intro h c hc
    refine mem_cycleFactorsFinset_iff.mpr ⟨(mem_cycleFactorsFinset_iff.mp hc).1,fun x hx => ?_⟩
    have xs := mem_cycleFactorsFinset_supportFinset_le hc hx
    have it (n : ℕ) : f^[n] x = (⇑σ)^[n] x ∧ (⇑σ)^[n] x ∈ σ.supportFinset := by
      induction n with
      | zero => exact ⟨rfl,xs⟩
      | succ n ih =>
        rw [iterate_succ_apply',iterate_succ_apply',ih.1,← h _ ih.2]
        exact ⟨rfl,by simpa using ih.2⟩
    obtain ⟨n,hn,en⟩ := σ.injective.mem_periodicPts x
    have xp : x ∈ periodicPts f := ⟨n,hn,(it n).1.trans en⟩
    rw [(mem_cycleFactorsFinset_iff.mp hc).2 x hx,h x xs]
    exact (ite_eq_left xp).symm
  · intro sub x hx
    have hc := sub (cycleOf_mem_cycleFactorsFinset_iff.mpr hx)
    have e := (mem_cycleFactorsFinset_iff.mp hc).2 x (by simpa using hx)
    rw [cycleOf_apply_self] at e
    change σ x = if x ∈ periodicPts f then f x else x at e
    split at e
    · exact e
    · exact (mem_supportFinset_iff.mp hx e).elim

lemma selection (f : V → V) :
    (∑ σ : Perm V with ∀ x ∈ σ.supportFinset, σ x = f x,
      (-1:R)^σ.cycleFactorsFinset.card) = if allCycles f = 1 then 1 else 0 := by
  trans ∑ t ∈ (allCycles f).cycleFactorsFinset.powerset, (-1:R)^t.card
  swap
  · simp only [cancel,cycleFactorsFinset_eq_empty_iff]
  apply sum_bij (fun σ _ => σ.cycleFactorsFinset)
  · exact fun σ h => mem_powerset.mpr ((follows σ).mp (mem_filter.mp h).2)
  · exact fun _ _ _ _ e => cycleFactorsFinset_injective e
  · intro s hs
    have sub := mem_powerset.mp hs
    have d := (cycleFactorsFinset_pairwise_disjoint (allCycles f)).mono (show
        (s : Set (Perm V)) ⊆ ↑(allCycles f).cycleFactorsFinset from sub)
    let σ := s.noncommProd id (d.mono' fun _ _ => Disjoint.commute)
    have e : σ.cycleFactorsFinset = s := cycleFactorsFinset_eq_finset.mpr
      ⟨fun _ h => (mem_cycleFactorsFinset_iff.mp (sub h)).1,d,rfl⟩
    exact ⟨σ,mem_filter.mpr ⟨mem_univ _,(follows σ).mpr (e.symm ▸ sub)⟩,e⟩
  · intros; rfl

-- Tree orientation and edge bookkeeping adapted from Graphs.Pitman and
-- Graphs.MatrixTree.byParents, kept local to make this certificate standalone.
def Good (f : V → V) : Prop :=
  ∀ P : V → Prop, (∀ v, f v = v → P v) → (∀ v, f v ≠ v → P (f v) → P v) → ∀ v, P v
def active (f : V → V) := univ.filter fun a => f a ≠ a
omit [Fintype V] [DecidableEq V] in
lemma noTwo (h : Good f) {v : V} (ne : f v ≠ v) : f (f v) ≠ v := by
  intro b
  have a := h (fun x => x ≠ v ∧ x ≠ f v) (by intro x hx; grind) (by intro x hx ih; grind)
  exact (a v).1 rfl

def underlying (f : V → V) : SimpleGraph V := fromEdgeSet (↑((active f).image fun x => s(x,f x)))

lemma undEdges (f : V → V) :
    (underlying f).edgeFinset = (active f).image fun x => s(x,f x) := by
  ext e
  rw [mem_edgeFinset,underlying,edgeSet_fromEdgeSet,Set.mem_sdiff,mem_coe]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  simp [Sym2.diagSet,Ne.symm (mem_filter.mp hv).2]

lemma undCard (h : Good f) : (underlying f).edgeFinset.card = (active f).card := by
  rw [undEdges,card_image_of_injOn]
  intro u hu v hv e
  rcases Sym2.eq_iff.mp e with b|⟨b,c⟩
  · exact b.1
  exact (noTwo h (mem_filter.mp hu).2 (by rw [c]; exact b.symm)).elim

lemma parentEdge {x : V} (hx : f x ≠ x) : (underlying f).Adj x (f x) := by
  rw [← mem_edgeSet,← mem_edgeFinset,undEdges]
  exact mem_image.mpr ⟨x,by simp [active,hx],rfl⟩

lemma rooted (h : Good f) (o : V) (fix : ∀ x, f x = x ↔ x = o) :
    (underlying f).IsTree := by
  have : Nonempty V := ⟨o⟩
  have reach := h (fun x => (underlying f).Reachable x o)
    (fun x hx => (fix x).mp hx ▸ Reachable.rfl)
    (fun x hx ih => (parentEdge hx).reachable.trans ih)
  refine isTree_iff_connected_and_card.mpr ⟨⟨fun x y => (reach x).trans (reach y).symm⟩,?_⟩
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← edgeFinset_card,undCard h]
  have e : active f = univ.erase o := by ext x; simp [active,fix]
  rw [e,card_erase_add_one (mem_univ _),card_univ]

lemma orient (T : SimpleGraph V) (ht : T.IsTree) (o : V) :
    ∃ f : V → V, Good f ∧ (∀ x, f x = x ↔ x = o) ∧ underlying f = T := by
  have ex (x : V) : ∃ y, (x = o → y = x) ∧
      (x ≠ o → T.Adj x y ∧ T.dist y o < T.dist x o) := by
    obtain ⟨p,hp⟩ := ht.connected.exists_walk_length_eq_dist x o
    cases p with
    | nil => exact ⟨_,fun _ => rfl,fun h => (h rfl).elim⟩
    | cons a p =>
      by_cases b : x = o
      · exact ⟨x,fun _ => rfl,fun h => (h b).elim⟩
      exact ⟨_,fun e => (b e).elim,fun _ => ⟨a,by
        rw [← hp,Walk.length_cons]; exact Nat.lt_succ_of_le (dist_le p)⟩⟩
  choose f hf using ex
  have fix (x) : f x = x ↔ x = o :=
    ⟨fun h => by by_contra b; exact ((hf x).2 b).1.ne h.symm,(hf x).1⟩
  have good : Good f := by
    intro P base step x
    induction x using WellFounded.induction (measure (fun v => T.dist v o)).wf with
    | h x ih =>
      by_cases e : x = o
      · exact base x ((fix x).mpr e)
      exact step x (mt (fix x).mp e) (ih _ ((hf x).2 e).2)
  refine ⟨f,good,fix,?_⟩
  have le : underlying f ≤ T := by
      intro x y a
      rw [← mem_edgeSet,← mem_edgeFinset,undEdges] at a
      obtain ⟨v,hv,e⟩ := mem_image.mp a
      rw [← mem_edgeSet,← e]
      exact ((hf v).2 (mt (fix v).mpr (mem_filter.mp hv).2)).1
  exact le.antisymm ((isTree_iff_minimal_connected.mp ht).2 (rooted good o fix).connected le)

lemma uniqueParent {g : V → V} (h : Good f) (base : ∀ x, f x = x → g x = x)
    (e : underlying f ≤ underlying g) : f = g := by
  funext x
  apply h (fun v => f v = g v) (fun v hv => hv.trans (base v hv).symm) _ x
  intro v hv ih
  have a := e (parentEdge hv)
  rw [← mem_edgeSet,← mem_edgeFinset,undEdges] at a
  obtain ⟨z,_,hz⟩ := mem_image.mp a
  rcases Sym2.eq_iff.mp hz with ⟨rfl,b⟩|⟨b,c⟩
  · exact b.symm
  exact (noTwo h hv (ih.trans (b ▸ c))).elim

def lap (w : Sym2 V → R) : Matrix V V R :=
  of fun u v => if u = v then ∑ z, if u = z then 0 else w s(u,z) else -w s(u,v)

def trees (w : Sym2 V → R) : R :=
  ∑ T : {G : SimpleGraph V // G.IsTree}, ∏ e ∈ T.val.edgeFinset, w e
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

omit [DecidableEq V] in
lemma acyclic : allCycles f = 1 ↔ Good f := by
  constructor
  · intro h P base step x
    obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => f^[k] x)
    have aux (a b : ℕ) (lt : a < b) (eq : f^[a] x = f^[b] x) : P x := by
      have per : f^[a] x ∈ periodicPts f := ⟨b-a,by omega,by
        change f^[b-a] (f^[a] x) = _
        rw [← iterate_add_apply,Nat.sub_add_cancel lt.le,eq]⟩
      have fix : f (f^[a] x) = f^[a] x := (ite_eq_left per).symm.trans (Equiv.congr_fun h _)
      have back (k : ℕ) (p : P (f^[k] x)) : P x := by
        induction k with
        | zero => exact p
        | succ k ih =>
          apply ih
          rw [iterate_succ_apply'] at p
          exact (Classical.em _).elim (base _) (fun hn => step _ hn p)
      exact back a (base _ fix)
    exact (lt_or_gt_of_ne ne).elim (fun l => aux i j l e) (fun l => aux j i l e.symm)
  · intro h
    ext x
    apply h (fun y => allCycles f y = y) _ _ x
    · intro y hy
      change (if y ∈ periodicPts f then f y else y) = y
      simp [hy]
    · intro y ne ih
      change (if y ∈ periodicPts f then f y else y) = y
      split
      · rename_i p
        have a : allCycles f y = f y := ite_eq_left p
        exact ((allCycles f).injective (ih.trans a.symm))
      · rfl

def choices (o x : V) := univ.filter fun y => y = x ↔ x = o
def term (w : Sym2 V → R) (o x z y : V) :=
  if z = x then weight w o x y else if z = y then -weight w o x y else 0
def pinned (L : Matrix V V R) (o : V) :=
  Matrix.of fun x z => if x = o then (if x = z then 1 else 0) else L x z

lemma entry (w : Sym2 V → R) (o x z : V) :
    pinned (lap w) o x z = ∑ y ∈ choices o x, term w o x z y := by
  simp only [pinned,of_apply,lap,choices,sum_filter,term,weight]
  by_cases a : x = o
  · subst x
    by_cases b : z = o <;> simp [b,eq_comm]; grind
  by_cases b : z = x
  · subst z; simp [a,eq_comm]
  rw [ite_eq_right a,ite_eq_right (Ne.symm b)]
  rw [sum_eq_single z]
  · simp [a,b]
  · intro y _ hy; simp [b,hy.symm]
  · simp

lemma signed (w : Sym2 V → R) (o : V) (σ : Perm V) (f : V → V) :
    (↑(↑(sign σ) : ℤ) : R) * ∏ x, term w o x (σ x) (f x) =
    if ∀ x ∈ σ.supportFinset, σ x = f x then
      (-1:R)^σ.cycleFactorsFinset.card * ∏ x, weight w o x (f x) else 0 := by
  split
  · rename_i h
    have e (x) : term w o x (σ x) (f x) =
        (if x ∈ σ.supportFinset then (-1:R) else 1) * weight w o x (f x) := by
      by_cases a : σ x = x
      · simp [term,a]
      · simp [term,h x (mem_supportFinset_iff.mpr a),show f x ≠ x by rw [← h x (mem_supportFinset_iff.mpr a)]; exact a]
    simp_rw [e,prod_mul_distrib]
    rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const,← mul_assoc,
      sign_of_cycleType,sum_cycleType,pow_add]
    simp [cycleType]
    rw [mul_right_comm _ _ ((-1:R)^σ.supportFinset.card),← mul_pow]; simp
  · rename_i hn
    push Not at hn
    obtain ⟨x,hx,ne⟩ := hn
    rw [prod_eq_zero (mem_univ x) (by simp [term,mem_supportFinset_iff.mp hx,ne]),mul_zero]

theorem expansion (w : Sym2 V → R) (o : V) : (pinned (lap w) o).det = trees w := by
  rw [← det_transpose,det_apply']
  simp_rw [transpose_apply,entry,prod_univ_sum,mul_sum]
  rw [sum_comm,byParents w o]
  simp_rw [signed,← sum_filter,← sum_mul,selection,ite_mul,one_mul,zero_mul]
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext f
  simp [Fintype.mem_piFinset,choices,parents,acyclic,and_comm]

/-- comb.graphs.matrix-tree.proof-by-cancelling-cycles. A unit root row
leaves exactly the principal minor, including the empty determinant. -/
theorem matrixTree {n : ℕ} (w : Sym2 (Fin (n+1)) → R) (o : Fin (n+1)) :
    ((lap w).submatrix o.succAbove o.succAbove).det = trees w := by
  rw [← expansion w o,det_succ_row _ o,sum_eq_single o]
  · have e : (pinned (lap w) o).submatrix o.succAbove o.succAbove =
        (lap w).submatrix o.succAbove o.succAbove := by
      ext; simp [pinned,Fin.succAbove_ne]
    rw [e,pow_add,← mul_pow]
    simp [pinned]
  · intro j _ hj; simp [pinned,Ne.symm hj]
  · simp

-- The indicator specialization, as in Graphs.MatrixTree.spanning.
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

/-- comb.graphs.matrix-tree.proof-by-cancelling-cycles, unweighted count. -/
theorem graphCount {n : ℕ} (G : SimpleGraph (Fin (n+1))) [DecidableRel G.Adj]
    (o : Fin (n+1)) :
    ((G.lapMatrix R).submatrix o.succAbove o.succAbove).det =
      (Nat.card {T : {H : SimpleGraph (Fin (n+1)) // H.IsTree} // T.val ≤ G} : R) := by
  rw [← spanning,← matrixTree _ o]
  suffices G.lapMatrix R = lap (fun e => if e ∈ G.edgeSet then (1:R) else 0) by rw [this]; congr 2; ext; simp [lap]
  ext x y
  by_cases h : x = y
  · subst y
    have e (z) : (if x = z then (0:R) else if s(x,z) ∈ G.edgeSet then 1 else 0) =
        if G.Adj x z then 1 else 0 := by
      by_cases a : x = z <;> simp [a]
    simp only [lap,of_apply,ite_true,e]
    simp [lapMatrix,degMatrix,adjMatrix_apply,
      show univ.filter (G.Adj x) = G.neighborFinset x by ext; simp]
  · simp [lap,lapMatrix,degMatrix,adjMatrix_apply,h]
end
end Arche.Lessons.GraphSpectra.CancellingCycles
