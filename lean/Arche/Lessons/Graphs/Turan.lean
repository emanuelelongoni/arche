import Mathlib
import Arche.Lessons.Graphs.Basic
import Arche.Lessons.FiniteChance.IndependentSet
open SimpleGraph Finset
namespace Arche.Lessons.Graphs.Turan
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {r : ℕ}

lemma small (G : SimpleGraph V) (hn : Fintype.card V ≤ r) :
    #G.edgeFinset ≤ turanNumber (Fintype.card V) r := by
  unfold turanNumber
  have e := (turanGraph_eq_top (n := Fintype.card V) (r := r)).mpr (.inr hn)
  have f : #(turanGraph (Fintype.card V) r).edgeFinset =
      #(⊤ : SimpleGraph (Fin (Fintype.card V))).edgeFinset := by
    simp only [← Set.ncard_coe_finset,coe_edgeFinset,e]
  rw [f,card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
  exact card_edgeFinset_le_card_choose_two

lemma compareBalanced (n q s : ℕ) (hr : 0 < r) (hs : s < r) (en : n = s + q*r) :
    2*turanNumber n r + n*(2*q+1) = n^2 + r*q*(q+1) := by
  subst n
  induction q with
  | zero =>
    simp only [zero_mul,add_zero,mul_zero,zero_add,mul_one]
    rw [turanNumber_eq,Nat.mod_eq_of_lt hs, Nat.choose_two_right]
    by_cases hz : s = 0
    · simp [hz]
    have d := Nat.two_dvd_mul_sub_one s
    have h2 := Nat.mul_div_cancel' d
    simp only [tsub_self,zero_mul,Nat.zero_div,zero_add]
    nlinarith [Nat.sub_add_cancel (show 1 ≤ s from by omega)]
  | succ q ih =>
    rw [Nat.succ_mul q r,← add_assoc,turanNumber_add]
    have ch : 2*r.choose 2 = r*(r-1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one r)
    have er : r - 1 + 1 = r := Nat.sub_add_cancel hr
    generalize r - 1 = b at ch er ⊢
    subst r
    nlinarith only [ih,ch]

lemma line (e q : ℕ) (he : 0 < e) (_hq : 0 < q) :
    2*(q:ℝ)+1 ≤ e + (q:ℝ)*(q+1)*(1/e) := by
  have pos : 0 < (e:ℝ) := by positivity
  rw [← mul_div_assoc,mul_one,← sub_le_iff_le_add',le_div_iff₀ pos]
  rcases Nat.lt_or_ge q e with h|h
  · have a : (q:ℝ)+1 ≤ e := by exact_mod_cast h
    nlinarith
  · have a : (e:ℝ) ≤ q := by exact_mod_cast h
    nlinarith

/-- comb.graphs.turan.proof-by-random-order, complement and integer secant. -/
theorem randomOrder (hr : 0 < r) (cf : G.CliqueFree (r+1)) :
    #G.edgeFinset ≤ turanNumber (Fintype.card V) r := by
  let n := Fintype.card V
  by_cases hn : n ≤ r
  · exact small G hn
  let q := n / r
  have hq : 0 < q := Nat.div_pos (by omega) hr
  obtain ⟨s,ind,avg⟩ := Arche.Lessons.FiniteChance.IndependentSet.bound Gᶜ
  have cl : G.IsNClique s.card s := by
    refine ⟨fun x hx y hy ne => ?_,rfl⟩
    by_contra h
    exact ind x hx y hy ⟨ne,h⟩
  have sr : s.card ≤ r := by
    by_contra! h
    exact cl.not_cliqueFree (cf.mono h)
  let e (x : V) := n - G.degree x
  have lt (x) : G.degree x < n := G.degree_lt_card_verts x
  have eq (x) : (Gᶜ.degree x : ℝ)+1 = e x := by
    norm_cast
    rw [degree_compl]
    unfold e n
    specialize lt x
    unfold n at lt
    omega

  have bound : (∑ x, (1:ℝ)/e x) ≤ r := by
    refine le_trans (b := (s.card : ℝ)) ?_ (by exact_mod_cast sr)
    simp_rw [← eq]
    convert avg using 3; congr! 8
  have total := sum_le_sum (s := univ) (fun x _ => line (e x) q (Nat.sub_pos_of_lt (lt x)) hq)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← mul_sum] at total
  have le : n*(2*q+1) ≤ (∑ x, e x) + q*(q+1)*r := by
    exact_mod_cast total.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left bound (by positivity)) _)
  have hand : (∑ x, e x) + 2 * #G.edgeFinset = n^2 := by
    rw [← G.sum_degrees_eq_twice_card_edges,← sum_add_distrib]
    simp [e, Nat.sub_add_cancel (lt _).le,n,pow_two]
  have bal := compareBalanced n q (n%r) hr (Nat.mod_lt _ hr)
    (by rw [mul_comm q]; exact (Nat.mod_add_div n r).symm)
  change #G.edgeFinset ≤ turanNumber n r
  nlinarith

section Removal
variable [DecidableRel G.Adj]

lemma saturated (h : G.IsTuranMaximal r) (hn : r < Fintype.card V) :
    ∃ A, G.IsNClique r A := by
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq
    (show r+1 ≤ #(@univ V _) by simpa using hn)
  obtain ⟨x,hx,y,hy,ne,na⟩ : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬G.Adj x y := by
    by_contra! a
    exact h.1 S ⟨fun v hv w hw neq => a v hv w hw neq,hs⟩
  have fail := show ¬(G ⊔ edge x y).CliqueFree (r+1) from fun a => ne_of_lt (G.lt_sup_edge _ _ ne na) ((h.le_iff_eq a).mp le_sup_left)
  obtain ⟨T,ht⟩ := not_forall_not.mp fail
  exact ⟨_,ht.erase_of_sup_edge_of_mem (h.1.mem_of_sup_edge_isNClique ht)⟩

lemma degreeSum (x : V) :
    G.degree x = ∑ y : V, if G.Adj x y then 1 else 0 := by
  simp [← card_neighborFinset_eq_degree,neighborFinset_eq_filter]

lemma splitEdges (A : Finset V) (cl : G.IsNClique r A) (cf : G.CliqueFree (r+1)) :
    #G.edgeFinset ≤ #(G.induce (↑A : Set V)ᶜ).edgeFinset +
      (Fintype.card V-r)*(r-1) + r.choose 2 := by
  let B := (↑A : Set V)ᶜ
  let W := (↑A : Set V)
  let _ : Fintype W := Subtype.fintype (fun y => y ∈ W)
  let f (x y : V) : ℕ := if G.Adj x y then 1 else 0
  have split (x : V) : G.degree x = (∑ y : W, f x y) + ∑ y : B, f x y := by
    rw [degreeSum]
    exact (Fintype.sum_subtype_add_sum_subtype (fun y => y ∈ W) (f x)).symm
  have wa : Fintype.card W = r := by rw [← cl.card_eq]; exact Fintype.card_coe _
  have ba : Fintype.card B = Fintype.card V - r := by rw [Fintype.card_compl_set, ← cl.card_eq]; congr 1; exact Fintype.card_coe _
  have outside : (∑ x : B, ∑ y : B, f x y) = 2 * #(G.induce B).edgeFinset := by
    rw [← sum_degrees_eq_twice_card_edges]
    exact sum_congr rfl fun x _ => (degreeSum (G := G.induce B) x).symm
  have inside : (∑ x : W, ∑ y : W, f x y) ≤ 2 * r.choose 2 := by
    have d := (G.induce W).sum_degrees_eq_twice_card_edges
    have b := card_edgeFinset_le_card_choose_two (G := G.induce W)
    rw [wa] at b
    rw [show (∑ x : W, ∑ y : W, f x y) = ∑ x, (G.induce W).degree x from
      sum_congr rfl fun x _ => (degreeSum (G := G.induce W) x).symm,d]
    omega
  have cross (x : B) : (∑ y : W, f x y) ≤ r-1 := by
    have miss : ∃ y : W, ¬ G.Adj x y := by
      by_contra! a
      apply cf (insert x.val A)
      refine ⟨?_,by rw [card_insert_of_notMem x.property,cl.card_eq]⟩
      rw [coe_insert,isClique_insert]
      exact ⟨cl.isClique, fun y hy _ => a ⟨y,hy⟩⟩
    obtain ⟨y,hy⟩ := miss
    rw [← add_sum_erase _ _ (mem_univ y), show f x y = 0 by simp [f,hy],zero_add]
    exact (sum_le_sum (s := univ.erase y) (fun (z : W) _ => show f x z ≤ 1 by unfold f; split <;> simp)).trans
      (by simp [wa])
  have total := sum_le_sum (s := univ) (fun x _ => cross x)
  rw [sum_const,card_univ,ba,smul_eq_mul] at total
  have rev : (∑ x : W, ∑ y : B, f x y) = ∑ y : B, ∑ x : W, f y x := by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp [f,adj_comm]
  have hand := G.sum_degrees_eq_twice_card_edges
  have decomp : (∑ x : W, G.degree x) + (∑ x : B, G.degree x) = ∑ x, G.degree x := by
    exact Fintype.sum_subtype_add_sum_subtype (fun y => y ∈ W) (fun x => G.degree x)
  rw [← decomp] at hand
  simp_rw [split,sum_add_distrib] at hand
  rw [rev,outside] at hand
  change #G.edgeFinset ≤ #(G.induce B).edgeFinset + _ + _
  omega
end Removal

set_option maxHeartbeats 600000 in
/-- comb.graphs.turan.proof-by-induction, removing a saturated clique. -/
theorem removal (hr : 0 < r) (cf : G.CliqueFree (r+1)) :
    #G.edgeFinset ≤ turanNumber (Fintype.card V) r := by
  generalize he : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    subst n
    by_cases hn : Fintype.card V ≤ r
    · exact small G hn
    obtain ⟨H,d,h⟩ := exists_isTuranMaximal (V := V) hr
    obtain ⟨A,cl⟩ := saturated h (by omega)
    let B := (↑A : Set V)ᶜ
    have ba : Fintype.card B = Fintype.card V - r := by
      rw [Fintype.card_compl_set, ← cl.card_eq]
      congr 1
      exact Fintype.card_coe _
    have free : (H.induce B).CliqueFree (r+1) :=
      fun t ht => h.1 _ ((isNClique_induce_iff _ _ _).mp ht)
    have recBound := ih _ (Nat.sub_lt (by omega) hr) free ba
    have step := splitEdges A cl h.1
    have count := turanNumber_add (n := Fintype.card V - r) (r := r)
    rw [Nat.sub_add_cancel (by omega : r ≤ Fintype.card V)] at count
    apply (h.2 cf).trans
    rw [count]
    apply step.trans
    gcongr
    convert recBound using 2
    congr! 5

section Copies
variable [DecidableRel G.Adj]

lemma transitive (h : G.IsTuranMaximal r) {x y z : V}
    (a : ¬G.Adj x y) (b : ¬G.Adj y z) : ¬G.Adj x z := by
  intro edgeXZ
  have noGain (u v : V) (na : ¬G.Adj u v) : G.degree u ≤ G.degree v := by
    have le := h.2 (h.1.replaceVertex u v)
    rw [G.card_edgeFinset_replaceVertex_of_not_adj na] at le
    omega
  have dx := noGain x y a
  have dz := noGain z y (fun e => b e.symm)
  have yx : ¬G.Adj y x := fun e => a e.symm
  have ne : y ≠ x := fun e => b (e.symm ▸ edgeXZ)
  have yz := (G.adj_replaceVertex_iff_of_ne y ne edgeXZ.ne.symm).not.mpr b
  have same : (G.replaceVertex y x).degree y = G.degree y := by
    unfold degree
    congr 1
    ext v
    simp only [mem_neighborFinset]
    by_cases vx : v = x
    · simp [vx,yx,not_adj_replaceVertex_same]
    exact G.adj_replaceVertex_iff_of_ne y ne vx
  have lose : (G.replaceVertex y x).degree z = G.degree z - 1 := by
    rw [degree,degree,← card_singleton x,← card_sdiff_of_subset (by simp [edgeXZ.symm])]
    congr 1
    ext v
    simp only [mem_neighborFinset,mem_sdiff,mem_singleton]
    by_cases vx : v = x
    · simp [vx,replaceVertex,edgeXZ.ne.symm,show ¬G.Adj z y from fun e => b e.symm]
    rw [G.adj_replaceVertex_iff_of_ne y edgeXZ.ne.symm vx]
    simp [vx]
  have pos := (G.degree_pos_iff_exists_adj z).mpr ⟨x,edgeXZ.symm⟩
  have le := h.2 ((h.1.replaceVertex y x).replaceVertex y z)
  rw [card_edgeFinset_replaceVertex_of_not_adj _ yz,
    G.card_edgeFinset_replaceVertex_of_not_adj yx,same,lose] at le
  omega

lemma groupIso (h : G.IsTuranMaximal r) (hn : r < Fintype.card V) :
    Nonempty (G ≃g turanGraph (Fintype.card V) r) := by
  let R : Setoid V := ⟨fun x y => ¬G.Adj x y,
    ⟨by simp,fun a e => a e.symm,fun a b => transitive h a b⟩⟩
  let P := Finpartition.ofSetoid R
  have same (x y : V) : ¬G.Adj x y ↔ P.part x = P.part y := by
    change R.r x y ↔ _
    rw [← Finpartition.mem_part_ofSetoid_iff_rel]
    exact (P.mem_part_iff_part_eq_part (mem_univ y) (mem_univ x)).trans eq_comm
  have upper : #P.parts ≤ r := by
    obtain ⟨S,_,bij⟩ := P.exists_subset_part_bijOn
    have cl : G.IsNClique S.card S := by
      refine ⟨fun x hx y hy ne => ?_,rfl⟩
      by_contra a
      exact ne (bij.injOn hx hy ((same x y).mp a))
    have no := cl.not_cliqueFree
    rw [Finset.card_eq_of_equiv bij.equiv] at no
    by_contra! gt
    exact no (h.1.mono gt)
  have count : #P.parts = r := by
    obtain ⟨A,cl⟩ := saturated h hn
    have inj : Set.InjOn P.part A := fun x hx y hy eq =>
      by_contra fun ne => (same x y).mpr eq (cl.isClique hx hy ne)
    have sub : A.image P.part ⊆ P.parts :=
      image_subset_iff.mpr fun x _ => P.part_mem.mpr (mem_univ x)
    exact le_antisymm upper (by rw [← cl.card_eq,← card_image_of_injOn inj]; exact card_le_card sub)
  have deg (x) : G.degree x = Fintype.card V - #(P.part x) := by
    have part : P.part x = univ.filter (fun y => ¬G.Adj x y) := by
      ext y
      simp only [mem_filter,mem_univ,true_and,same,
        P.mem_part_iff_part_eq_part (mem_univ y) (mem_univ x),eq_comm]
    rw [part,← card_neighborFinset_eq_degree,neighborFinset_eq_filter]
    exact eq_tsub_of_add_eq (card_filter_add_card_filter_not _)
  have balanced : P.IsEquipartition := by
    by_contra bad
    obtain ⟨L,l,S,s,gap⟩ := Finpartition.not_isEquipartition.mp bad
    obtain ⟨x,hx⟩ := P.nonempty_of_mem_parts l
    obtain ⟨y,hy⟩ := P.nonempty_of_mem_parts s
    have px := P.part_eq_of_mem l hx
    have py := P.part_eq_of_mem s hy
    have a : G.Adj y x := by
      by_contra na
      rw [← px,← py,(same y x).mp na] at gap
      omega
    have move := h.2 (h.1.replaceVertex y x)
    rw [G.card_edgeFinset_replaceVertex_of_adj a,deg,deg,py,px] at move
    have := card_le_univ L
    omega
  obtain ⟨f,hf⟩ := balanced.exists_partPreservingEquiv
  refine ⟨(Equiv.subtypeUnivEquiv mem_univ).symm.trans f,?_⟩
  intro x y
  have a := hf ⟨x,mem_univ x⟩ ⟨y,mem_univ y⟩
  rw [← same,count] at a
  rw [turanGraph_adj,← not_iff_not,not_ne_iff]
  exact a.symm
end Copies

/-- comb.graphs.turan.proof-by-copying, including the double replacement. -/
theorem copying (hr : 0 < r) (cf : G.CliqueFree (r+1)) :
    #G.edgeFinset ≤ turanNumber (Fintype.card V) r := by
  rcases le_or_gt (Fintype.card V) r with hn|hn
  · exact small G hn
  obtain ⟨H,d,h⟩ := exists_isTuranMaximal (V := V) hr
  obtain ⟨f⟩ := groupIso h hn
  exact (h.2 cf).trans_eq f.card_edgeFinset_eq
end Arche.Lessons.Graphs.Turan
