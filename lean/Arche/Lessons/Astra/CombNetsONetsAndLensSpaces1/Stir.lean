import Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Puzzle
import Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Ways

/-! Wilson’s second step. The old board and one round meeting it in two successive places. -/

noncomputable section
namespace Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Stir

open Set SimpleGraph Equiv Equiv.Perm MulAction
open Arche.Lessons.GraphMinors (TwoConnected)
open Arche.Lessons.GraphMinors.SharedB
open Arche.Lessons.GraphMinors.Ears Arche.Lessons.PermutationGroups.Jordan
open Shared Blocks Ways Puzzle
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v w : V}


variable {S N K : Set V} {L : Subgroup (Perm V)} [Finite V]

omit [DecidableEq V] in
lemma spare (h : 2 < N.ncard) (x y : V) : ∃ z ∈ N, z ≠ x ∧ z ≠ y := by
  by_contra! hn
  have sub : N ⊆ {x,y} := fun a ha => or_iff_not_imp_left.mpr (hn a ha)
  have bound := Set.ncard_le_ncard sub (Set.toFinite _)
  have := Set.ncard_insert_le x ({y} : Set V)
  rw [Set.ncard_singleton] at this
  omega

/-- Primitivity of the old alternating group, including degree three. A three-cycle
through two points of a part carries the second to any prescribed third point. -/
lemma old_part (h : 2 < N.ncard) (alt : Threes L N) (hs : N ⊆ S)
    (hu : u ∈ N) (hu' : u ∈ K) (hp : Part L S K) (hv : v ∈ K) (hne : v ≠ u) :
    N ⊆ K := by
  intro y hy
  by_cases ey : u = y
  · exact ey ▸ hu'
  by_cases ev : v ∈ N
  · by_cases vy : v = y
    · exact vy ▸ hv
    have act := acts_cyc (hs hu) (hs ev) (hs hy) (alt u hu v ev y hy hne.symm ey vy)
    have h₁ : cyc u v y u ∈ K := by rwa [cyc_fst hne.symm ey]
    have h₂ := hp _ act _ hu' h₁ hv
    rwa [cyc_snd ey vy] at h₂
  · obtain ⟨z,hz,zu,zy⟩ := spare h u y
    have act := acts_cyc (hs hu) (hs hy) (hs hz) (alt u hu y hy z hz ey zu.symm zy.symm)
    have h₁ : cyc u y z v ∈ K := by
      rwa [cyc_other hne (fun e => ev (e ▸ hy)) (fun e => ev (e ▸ hz))]
    have h₂ := hp _ act _ hv h₁ hu'
    rwa [cyc_fst ey zu.symm] at h₂

lemma stir {l : List V} (h : 2 < N.ncard) (alt : Threes L N) (hs : N ⊆ S)
    (hu : u ∈ N) (hu' : u ∈ l) (hd : l.Nodup) (hf : l.formPerm ∈ L)
    (hn : l.formPerm u ∈ N) (hm : l.formPerm u ≠ u)
    (hl : ∀ a ∈ l, a ∈ S) (all : ∀ a ∈ S, a ∈ N ∨ a ∈ l) : Threes L S := by
  have act := acts_round hf hl
  refine jordan_on (hs hu) ⟨_,act,hm⟩ ?_ ?_
  · intro K hp hk v _ hv ne
    have sub := old_part h alt hs hu hk hp hv ne
    have inc := part_cover hp act hd hk (sub hn) hk hu'
    exact fun x hx => (all x hx).elim (fun h => sub h) (inc x)
  · obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := (Set.two_lt_ncard_iff (Set.toFinite _)).mp h
    exact ⟨x,hs hx,y,hs hy,z,hs hz,hxy,hxz,hyz,alt x hx y hy z hz hxy hxz hyz⟩

omit [DecidableEq V] in
/-- Find a way back with at least one internal vertex, all in the old graph. -/
lemma back {H : G.Subgraph} (h : Two H) (hu : u ∈ H.verts) (hv : v ∈ H.verts)
    (ne : u ≠ v) : ∃ (w : V) (b : List V) (p : G.Walk v u),
        p.support = v :: w :: (b ++ [u]) ∧ p.IsPath ∧ ∀ z ∈ p.support, z ∈ H.verts := by
  obtain ⟨z,hz,zu,zv⟩ := spare h.1 u v
  obtain ⟨p,_,hp⟩ := inside (h.2 {u} Set.subsingleton_singleton v hv ne.symm z hz zu) hv
  obtain ⟨w,hw,wu,e⟩ : ∃ w ∈ H.verts, w ≠ u ∧ G.Adj v w := by
    cases p with
    | nil => exact False.elim (zv rfl)
    | @cons _ w _ e p => exact ⟨w,(hp w (by simp)).1,(hp w (by simp)).2,e⟩
  obtain ⟨q,hq,hq'⟩ := inside (h.2 {v} Set.subsingleton_singleton w hw e.ne' u hu ne) hw
  obtain ⟨b,hb⟩ := interior q wu
  refine ⟨w,b,.cons e q,by simp [hb], (Walk.cons_isPath_iff _ _).mpr
    ⟨hq, fun hx => (hq' v hx).2 rfl⟩, ?_⟩
  intro x hx
  rcases List.mem_cons.mp (by simpa using hx : x ∈ v :: q.support) with rfl | hx
  · exact hv
  · exact (hq' _ hx).1

lemma ear_rich {H : G.Subgraph} (h : Rich H) {q : G.Walk u v}
    (hq : IsEar H q) : Rich (H ⊔ q.toSubgraph) := by
  have sub : H.verts ⊆ (H ⊔ q.toSubgraph).verts := by simp
  have n : 4 ≤ (H ⊔ q.toSubgraph).verts.ncard :=
    h.2.1.trans (Set.ncard_le_ncard sub (Set.toFinite _))
  apply rich_of_one (two_ear h.1 hq) n (sub hq.left)
  let N := H.verts \ {u}
  let S := (H ⊔ q.toSubgraph).verts \ {u}
  have ns : N ⊆ S := fun x hx => ⟨sub hx.1,hx.2⟩
  have old := h.2.2 u hq.left
  have n₀ : 2 < N.ncard := by
    rw [show N = _ from rfl, Set.ncard_sdiff_singleton_of_mem hq.left]
    have := h.2.1
    omega
  obtain ⟨a,ha⟩ := interior q hq.ne
  have sa (x) : x ∈ S ↔ x ∈ N ∨ x ∈ a := by
    have clean (hx : x ∈ a) : x ∉ H.verts := by
      have hd := Walk.isPath_def q |>.mp hq.path
      rw [ha] at hd
      simp [List.nodup_append] at hd
      exact hq.inner x (by simp [ha,hx]) (by grind) (by grind)
    have := hq.right
    have := hq.left
    simp [S,N,Subgraph.verts_sup,ha]
    grind
  by_cases empty : a = []
  · have eq : S = N := by ext x; simp [sa,empty]
    change Threes (loops G u) S
    rw [eq]; exact old
  obtain ⟨w,b,p,hp,hpath,within⟩ := back h.1 hq.left hq.right hq.ne
  have hd := Walk.isPath_def p |>.mp hpath
  have hw : w ∈ N := by
    refine ⟨within w (by simp [hp]),?_⟩
    rw [hp] at hd
    simp [List.nodup_append] at hd
    exact hd.2.1.2
  have hv : v ∈ N := ⟨hq.right,hq.ne.symm⟩
  let l := a ++ v :: w :: b
  have allb : ∀ z ∈ v :: w :: b, z ∈ N := by
    intro z hz
    refine ⟨within z (by simp [hp]; simp at hz; tauto),?_⟩
    rw [hp] at hd
    simp [List.nodup_append] at hd
    simp at hz ⊢
    grind
  have hd' : (u :: l).Nodup := by
    have d := Walk.isPath_def q |>.mp hq.path
    rw [ha] at d
    rw [hp] at hd
    have sep : ∀ z ∈ a, z ∉ H.verts := by
      intro z hz
      simp [List.nodup_append] at d
      exact hq.inner z (by simp [ha,hz]) (by grind) (by grind)
    simp [l,List.nodup_append] at d hd ⊢
    simp [N] at allb
    grind
  have cycle := round_mem (q.append p) (l := l)
    (by simp [Walk.support_append,ha,hp,l]) hd'
  have tau : l.formPerm v = w := by
    have d := (List.nodup_cons.mp hd').2
    have e := List.formPerm_eq_of_isRotated d (List.isRotated_append (l := a) (l' := v :: w :: b))
    rw [e]
    exact List.formPerm_apply_head _ _ _ (List.isRotated_append.nodup_iff.mp d)
  apply stir (N := N) (S := S) n₀ old ns hv (by simp [l]) (List.nodup_cons.mp hd').2 cycle
  · rwa [tau]
  · rw [hp] at hd
    simp at hd
    exact tau ▸ Ne.symm hd.1.1
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (sa x).mpr (.inr hx)
    · exact ns (allb x hx)
  · intro x hx
    exact ((sa x).mp hx).imp_right fun h => List.mem_append_left _ h

end Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Stir
