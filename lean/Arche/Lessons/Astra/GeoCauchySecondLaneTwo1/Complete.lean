import Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Connected
import Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Support
import Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Cycle

open Set NormedSpace
namespace Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Complete
open Arche.Lessons.GeoCauchy.Shared Arche.Lessons.GeoCauchy.Polygon
open Arche.Lessons.Polytopes.Shared Arche.Lessons.Polytopes.Faces
open Arche.Lessons.Polytopes.Shared2 Arche.Lessons.Polytopes.Football
open Arche.Lessons.Polytopes.Sections Arche.Lessons.Polytopes.TwoDescriptions
open Opening Link

noncomputable section
variable {P : Set E} {x : Vert P}

private lemma pair {α : Type*} {S : Set α} (two : S.ncard = 2) {a : α} (ha : a ∈ S) :
    ∃ b, a ≠ b ∧ S = {a,b} := by
  obtain ⟨b,c,ne,rfl⟩ := Set.ncard_eq_two.mp two
  rcases ha with rfl | ha
  · exact ⟨c,ne,rfl⟩
  rw [Set.mem_singleton_iff.mp ha]
  exact ⟨b,ne.symm,Set.pair_comm _ _⟩

private def ends (x : Vert P) (K : Set E) : Set (Nbr x) := {a | a.val.val ∈ K}

private lemma twoEnds (h : IsPolytope P) {K : Set E} (fk : Facet P K) (hx : x.val ∈ K) :
    (ends x K).ncard = 2 := by
  have hv : x.val ∈ K.extremePoints ℝ := by rw [face_vertices fk.1]; exact ⟨x.property,hx⟩
  refine Eq.trans ?_ ((card_ends h x.property fk.1 hx).trans
    (polygon_vertex (face_polytope h fk.1) fk.2 hv))
  apply Set.ncard_congr (fun a _ => a.val.val)
  · exact fun a ha => ⟨a.val.property,a.property,ha⟩
  · exact fun a b _ _ he => Subtype.ext (Subtype.ext he)
  · rintro y ⟨hy,adj,mem⟩
    exact ⟨⟨⟨y,hy⟩,adj⟩,mem,rfl⟩

private lemma both (h : IsPolytope P) {K : Set E} (fk : Facet P K) (hx : x.val ∈ K)
    {a b : Nbr x} (ne : a ≠ b) (ha : a.val.val ∈ K) (hb : b.val.val ∈ K) :
    ends x K = {a,b} := by
  obtain ⟨c,_,eq⟩ := pair (twoEnds h fk hx) (a := a) ha
  have mem : b ∈ ({a,c} : Set (Nbr x)) := eq ▸ (show b ∈ ends x K from hb)
  rw [show b = c from (mem_insert_iff.mp mem).resolve_left ne.symm]
  exact eq

private lemma same (h : IsPolytope P) (d : dim P = 3) {a b : Nbr x} (ne : a ≠ b)
    {K L : Set E} (fk : Facet P K) (hx : x.val ∈ K) (ha : a.val.val ∈ K) (hb : b.val.val ∈ K)
    (fl : Facet P L) (lx : x.val ∈ L) (la : a.val.val ∈ L) (lb : b.val.val ∈ L) :
    K = L := by
  have sub (A B : Set E) (fa : Facet P A) (ax : x.val ∈ A) (aa : a.val.val ∈ A)
      (ab : b.val.val ∈ A) (fb : Facet P B) (bx : x.val ∈ B) (ba : a.val.val ∈ B)
      (bb : b.val.val ∈ B) : A ⊆ B := by
    have plane := (Support.support h d x a b ne fa ax aa ab).1
    have inc : ({x.val,a.val.val,b.val.val} : Set E) ⊆ B := insert_subset bx (insert_subset ba (singleton_subset_iff.mpr bb))
    intro y hy
    apply mem_of_span h fb.1 bx (fa.1.subset hy)
    exact vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
      (affineSpan_mono ℝ inc (plane hy)) (subset_affineSpan ℝ B bx)
  exact Subset.antisymm (sub _ _ fk hx ha hb fl lx la lb) (sub _ _ fl lx la lb fk hx ha hb)

/-- For each edge at x, its two facets give exactly the two neighbours in the link. -/
private lemma degree (h : IsPolytope P) (d : dim P = 3) (a : Nbr x) :
    ((graph x).neighborSet a).ncard = 2 := by
  have ex (b : Nbr x) (hb : b ∈ (graph x).neighborSet a) :
      ∃ K, Facet P K ∧ x.val ∈ K ∧ a.val.val ∈ K ∧ b.val.val ∈ K := hb.2
  choose H fh xv av bv using ex
  refine Eq.trans ?_ (two_faces h d a.property.2 (dim_segment a.property.1))
  apply Set.ncard_congr H
  · intro b hb
    refine ⟨(fh b hb).1,(fh b hb).2,?_⟩
    obtain ⟨S,_,eq⟩ := face_polytope h (fh b hb).1
    have cv : Convex ℝ (H b hb) := eq.symm ▸ convex_convexHull ℝ S
    exact cv.segment_subset (xv b hb) (av b hb)
  · intro b c hb hc he
    have mem : c ∈ ends x (H b hb) := by
      change c.val.val ∈ H b hb
      rw [he]
      exact bv c hc
    rw [both h (fh b hb) (xv b hb) hb.1 (av b hb) (bv b hb)] at mem
    exact ((mem_insert_iff.mp mem).resolve_left hc.1.symm).symm
  · rintro K ⟨fk,dk,sub⟩
    have hx := sub (left_mem_segment ℝ x.val a.val.val)
    have ha := sub (right_mem_segment ℝ x.val a.val.val)
    obtain ⟨b,ne,eq⟩ := pair (twoEnds h ⟨fk,dk⟩ hx) (a := a) ha
    have hb : b ∈ ends x K := by rw [eq]; simp
    have adj : b ∈ (graph x).neighborSet a := ⟨ne,K,⟨fk,dk⟩,hx,ha,hb⟩
    exact ⟨b,adj,same h d ne (fh b adj) (xv b adj) (av b adj) (bv b adj) ⟨fk,dk⟩ hx ha hb⟩


private def dir (a : Nbr x) := normalize (a.val.val - x.val)

/-- Fix the orientation with one side. -/
private lemma firstSide (h : IsPolytope P) (d : dim P = 3) (x : Vert P)
    (a b : Nbr x) (ab : (graph x).Adj a b) :
    ∃ u v : Nbr x, (graph x).Adj u v ∧
      ∀ w : Nbr x, w ≠ u → w ≠ v → 0 < det (dir u) (dir v) (dir w) := by
  obtain ⟨ne,K,fk,hx,ha,hb⟩ := ab
  obtain ⟨_,s,hs⟩ := Support.support h d x a b ne fk hx ha hb
  have pos (w : Nbr x) (wa : w ≠ a) (wb : w ≠ b) :
      0 < s * det (dir a) (dir b) (dir w) := by
    apply hs _ w.val.property.1
    intro mem
    have m : w ∈ ends x K := mem
    rw [both h fk hx ne ha hb] at m
    exact wb ((mem_insert_iff.mp m).resolve_left wa)
  rcases le_total 0 s with hp|hp
  · refine ⟨a,b,⟨ne,K,fk,hx,ha,hb⟩,fun w wa wb => ?_⟩
    exact pos_of_mul_pos_right (pos w wa wb) hp
  · refine ⟨b,a,⟨ne.symm,K,fk,hx,hb,ha⟩,fun w wb wa => ?_⟩
    rw [det_swap]
    exact pos_of_mul_pos_right (by rw [neg_mul_neg]; exact pos w wa wb) (neg_nonneg.mpr hp)

theorem fan (h : IsPolytope P) (d : dim P = 3) (x : Vert P) : Nonempty (Fan x) := by
  classical
  let : Finite (Vert P) := ((twoDescriptions P).2 h).1.to_subtype
  have hc := Connected.connected h d x
  obtain ⟨a⟩ := hc.nonempty
  have two := fun a : Nbr x => degree h d a
  obtain ⟨b,c,_,eq⟩ := Set.ncard_eq_two.mp (two a)
  have ab : b ∈ (graph x).neighborSet a := by rw [eq]; simp
  obtain ⟨u,v,uv,good⟩ := firstSide h d x a b ab
  obtain ⟨n,e,start,second,hn,inj,covers,adj⟩ := Cycle.cycle (graph x) hc two u v uv
  have lt (i) (hi : i < n) : nxt n i < n := by unfold nxt; split <;> omega
  have ex (i : ℕ) : ∃ K, i < n → Facet P K ∧ x.val ∈ K ∧ (e i).val.val ∈ K ∧
      (e (nxt n i)).val.val ∈ K := by
    by_cases hi : i < n
    · obtain ⟨K,hK⟩ := (adj i hi).2
      exact ⟨K,fun _ => hK⟩
    · exact ⟨∅,fun he => (hi he).elim⟩
  choose H facets using ex
  have supp (i) (hi : i < n) :=
    Support.support h d x (e i) (e (nxt n i)) (adj i hi).1 (facets i hi).1
      (facets i hi).2.1 (facets i hi).2.2.1 (facets i hi).2.2.2
  have only (i) (hi : i < n) (j) (hj : j < n) (hj' : (e j).val.val ∈ H i) :
      j = i ∨ j = nxt n i := by
    obtain ⟨fk,hx,ha,hb⟩ := facets i hi
    have mem : e j ∈ ends x (H i) := hj'
    rw [both h fk hx (adj i hi).1 ha hb] at mem
    exact (mem_insert_iff.mp mem).imp (inj j hj i hi) (fun he => inj j hj _ (lt i hi) he)
  refine ⟨⟨n,hn,fun i => (e i).val,fun i _ => (e i).property,?_,H,facets,?_,
    fun i hi => (supp i hi).1,only,?_⟩⟩
  · intro y hy
    obtain ⟨i,hi,he⟩ := covers ⟨y,hy⟩
    exact ⟨i,hi,congrArg Subtype.val he⟩
  · intro K fk hx
    obtain ⟨p,q,pq,eqK⟩ := Set.ncard_eq_two.mp (twoEnds h fk hx)
    have hp : p ∈ ends x K := by rw [eqK]; simp
    have hq : q ∈ ends x K := by rw [eqK]; simp
    obtain ⟨i,hi,rfl⟩ := covers p
    have qmem : q ∈ (graph x).neighborSet (e i) := ⟨pq,K,fk,hx,hp,hq⟩
    let j := prv n i
    have hj : j < n := by unfold j prv; split <;> omega
    have ji : nxt n j = i := by unfold j nxt prv; split_ifs <;> omega
    have diff : e j ≠ e (nxt n i) := by
      intro he
      have := inj j hj _ (lt i hi) he
      unfold j prv nxt at this
      split_ifs at this <;> omega
    have prev : e j ∈ (graph x).neighborSet (e i) := by
      have edge := (adj j hj).symm
      rw [ji] at edge
      exact edge
    obtain ⟨r,_,er⟩ := pair (two (e i)) prev
    have next : e (nxt n i) ∈ (graph x).neighborSet (e i) := adj i hi
    rw [er] at next qmem
    have nr : e (nxt n i) = r := (mem_insert_iff.mp next).resolve_left diff.symm
    rw [← nr] at qmem
    rcases mem_insert_iff.mp qmem with hqj|hqn
    · obtain ⟨fj,xj,aj,bj⟩ := facets j hj
      rw [ji] at bj
      rw [hqj] at hq pq
      exact ⟨j,hj,same h d pq fj xj bj aj fk hx hp hq⟩
    · have eqn : q = e (nxt n i) := hqn
      rw [eqn] at hq pq
      obtain ⟨fi,xi,ai,bi⟩ := facets i hi
      exact ⟨i,hi,same h d pq fi xi ai bi fk hx hp hq⟩
  · change ∀ i < n, ∀ j < n, j ≠ i → j ≠ nxt n i →
      0 < det (dir (e i)) (dir (e (nxt n i))) (dir (e j))
    intro i
    induction i with
    | zero =>
      intro hi j hj ne ne'
      rw [show nxt n 0 = 1 by unfold nxt; split <;> omega] at ne' ⊢
      rw [start,second]
      apply good
      · rw [← start]; exact fun he => ne (inj j hj 0 hi he)
      · rw [← second]; exact fun he => ne' (inj j hj 1 (by omega) he)
    | succ i ih =>
      intro hi j hj ne ne'
      have hnxt : nxt n i = i+1 := by unfold nxt; split <;> omega
      have notPrev : i ≠ nxt n (i+1) := by unfold nxt; split <;> omega
      have prev := ih (by omega) _ (lt _ hi) (Ne.symm notPrev)
        (by rw [hnxt]; unfold nxt; split <;> omega)
      rw [hnxt,det_cycle] at prev
      obtain ⟨s,hs⟩ := (supp _ hi).2
      have out (k) (hk : k < n) (h1 : k ≠ i+1) (h2 : k ≠ nxt n (i+1)) :
          0 < s * det (dir (e (i+1))) (dir (e (nxt n (i+1)))) (dir (e k)) :=
        hs _ (e k).val.property.1 fun m => h2 ((only _ hi k hk m).resolve_left h1)
      have sp := pos_of_mul_pos_left (out i (by omega) (by omega) notPrev) prev.le
      exact pos_of_mul_pos_right (out j hj ne ne') sp.le


/-- No cyclic ordering is assumed. The construction supplies one at every
vertex and both rigidity conclusions hold for every choice of such orders. -/
theorem certificate {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    (∀ (P : Set E), IsPolytope P → dim P = 3 →
      (∀ x : Vert P, Nonempty (Fan x)) ∧
      ∀ (D : ∀ x : Vert P, Fan x) (f : Vert P → F), Preserves f →
        ((∀ x, ∀ i < (D x).n, dihedral (D x) Subtype.val i ≤ dihedral (D x) f i) →
          RigidPlacement f) ∧ ((∀ x, Allowed (D x) f) → RigidPlacement f)) ∧
    Octahedron.Example :=
  ⟨fun _ h d => ⟨fan h d, noOpening h d⟩, Octahedron.certificate⟩

end
end Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Complete
