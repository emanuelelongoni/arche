import Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Travel
import Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Avoid

noncomputable section
open Set Topology Filter
open scoped unitInterval
namespace Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Park

open Power Metric Travel Moves

variable {ι : Type} [Finite ι]

def relocate (A : Cc) (p : E) : Cc := {A with c := p}
lemma shift (A : Cc) (p q : E) {e : Home}
    (h : ∀ x ∈ (relocate A p).ring, e x = x + (q-p)) :
    e '' (relocate A p).ring = (relocate A q).ring := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [h x hx]
    change x + (q-p) - q ∈ A.f.ker ∧ ‖x + (q-p) - q‖ = A.r
    rw [show x + (q-p) - q = x - p by abel]
    exact hx
  · intro hy
    have hx : y - (q-p) ∈ (relocate A p).ring := by
      change y - (q-p) - p ∈ A.f.ker ∧ ‖y - (q-p) - p‖ = A.r
      rw [show y - (q-p) - p = y - q by abel]
      exact hy
    exact ⟨_,hx,by rw [h _ hx,sub_add_cancel]⟩

theorem park (A : ι → Cc) (fr : Free A) (i : ι)
    (iso : ∀ j, j ≠ i → ∀ x ∈ (A j).ring, 2 * (A i).r < dist x (A i).c)
    (q : E) (hq : ∀ j, j ≠ i → q ∉ (A j).ring) :
    ∃ (e : Home) (B : Cc), Small e ∧ B.c = q ∧ B.r < 1 ∧
      e '' (A i).ring = B.ring ∧ ∀ j, j ≠ i → e '' (A j).ring = (A j).ring := by
  classical
  let J := {j // j ≠ i}
  let D : J → Cc := fun j => A j.val
  obtain ⟨p,cp,p0,p1,avoids⟩ := Avoid.avoid D (A i).c q (by
    intro j hj
    have l := iso j.val j.property _ hj
    rw [dist_self] at l
    linarith [(A i).pos]) (fun j => hq j.val j.property)
  have dd : Disjoint (range p) (⋃ j, (D j).ring) := by
    rw [disjoint_left]
    rintro _ ⟨t,rfl⟩ h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact avoids t j hj
  obtain ⟨δ,pδ,hδ⟩ := gap (isCompact_range cp)
    (isCompact_iUnion fun j => compactRing (D j)) dd
  let b := min ((A i).r) (min (δ/4) (1/2))
  have pb : 0 < b := lt_min (A i).pos (lt_min (by positivity) (by norm_num))
  have lb : b ≤ (A i).r := min_le_left _ _
  have db : b ≤ δ/2 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith))
  have eb : b < 1 := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num)
  let r (j : ι) (s : Icc b (A i).r) := if j = i then s.val else (A j).r
  have pr (j s) : 0 < r j s := by
    unfold r; split
    · exact pb.trans_le s.2.1
    exact (A j).pos
  have dis (s j k) (hj : j = i) (hk : k ≠ i) :
      Disjoint (sized (A j) (r j s) (pr j s)).ring (sized (A k) (r k s) (pr k s)).ring := by
    subst j
    rw [disjoint_left]
    intro x hx hy
    have hy' : x ∈ (A k).ring := ⟨hy.1,by simpa [sized,r,hk] using hy.2⟩
    have m := iso _ hk _ hy'
    rw [dist_eq_norm] at m
    have eq : ‖x-(A i).c‖ = s.val := by simpa [sized,r] using hx.2
    linarith [s.2.2,(A i).pos]
  let inst : PreconnectedSpace (Icc b (A i).r) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let u : Icc b (A i).r := ⟨_,lb,le_rfl⟩
  let v : Icc b (A i).r := ⟨_,le_rfl,lb⟩
  obtain ⟨e,he,eq⟩ := sweep A r pr (fun j => by unfold r; split <;> fun_prop) (by
    intro s j k hjk
    by_cases hj : j = i
    · exact dis s j k hj (by grind)
    by_cases hk : k = i
    · exact (dis s k j hk hj).symm
    simpa [sized,r,hj,hk] using apart fr j k hjk) u v
  let B := sized (A i) b pb
  let Y := fun t j => if j = i then (relocate B (p t)).ring else (A j).ring
  have start : Carries (rings A) (Y 0) := by
    refine ⟨e,he,fun j => ?_⟩
    by_cases h : j = i
    · subst j; simpa [rings,Y,B,r,sized,relocate,u,v,p0] using eq i
    · simpa [rings,Y,r,sized,h] using eq j


  have trans : Carries (Y 0) (Y 1) := by
    apply travel Y _ 0 1
    intro t
    filter_upwards [cp.continuousAt.eventually
      (ball_mem_nhds (p t) (show 0 < δ/4 by positivity))] with s hs
    rw [dist_eq_norm] at hs
    obtain ⟨m,hm,fix,act⟩ := Moves.move (p t) (p s - p t) δ pδ hs.le
    refine ⟨m 1,⟨m,δ+‖p t‖,hm,?_,rfl⟩,?_⟩
    · intro u x hx
      apply fix
      have l := dist_triangle x (p t) 0
      rw [dist_zero_right,dist_zero_right] at l
      linarith
    intro j
    by_cases hj : j = i
    · simp only [Y,ite_eq_left hj]
      apply shift
      intro x hx
      apply act
      rw [dist_eq_norm]
      exact le_trans (le_of_eq hx.2) db
    · simp only [Y,ite_eq_right hj]
      apply fix_img
      intro x hx
      apply fix
      rw [dist_comm]
      exact hδ _ (mem_range_self _) _ (mem_iUnion.mpr ⟨⟨j,hj⟩,hx⟩)
  obtain ⟨g,hg,eg⟩ := thenGo start trans
  exact ⟨g,relocate B q,hg,rfl,eb,by simpa [rings,Y,p1] using eg i,
    fun j hj => by simpa [rings,Y,hj] using eg j⟩


def ballOf (A : Cc) := closedBall A.c A.r
lemma contains (A : Cc) : A.ring ⊆ ballOf A :=
  fun x hx => mem_closedBall.mpr (by rw [dist_eq_norm]; exact hx.2.le)

def Solved (A : ι → Cc) := ∃ B : ι → Cc, Carries (rings A) (rings B) ∧
  ∀ i j, i ≠ j → Disjoint (ballOf (B i)) (ballOf (B j))

theorem spread (n : ℕ) : ∀ {α : Type} [Finite α], Nat.card α ≤ n →
    ∀ A : α → Cc, Free A → Solved A := by
  classical
  induction n with
  | zero =>
    intro α inst h A _
    have hem : IsEmpty α := by
      by_contra! hn
      have := Nat.card_pos (α := α)
      omega
    exact ⟨A,same _,fun i => isEmptyElim i⟩
  | succ n ih =>
    intro α inst h A fr
    cases isEmpty_or_nonempty α with
    | inl he => exact ⟨A,same _,fun i => isEmptyElim i⟩
    | inr he =>
      obtain ⟨i,hi⟩ := Finite.exists_min (fun i => (A i).r)
      obtain ⟨B,hB,fB,iso⟩ := isolate A fr i hi
      let J := {j // j ≠ i}
      let D : J → Cc := fun j => B j.val
      have small : Nat.card J ≤ n := by
        let ft := Fintype.ofFinite α
        have lt : Nat.card J < Nat.card α := by
          unfold J
          rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
          apply Fintype.card_subtype_lt (x := i)
          simp
        omega
      have freeD : Free D := fun j k hjk => fB _ _ (fun h => hjk (Subtype.ext h))
      obtain ⟨C,⟨e,he,eq⟩,sep⟩ := ih small D freeD
      obtain ⟨L,hl⟩ : ∃ L, ∀ x, L ≤ ‖x‖ → e x = x := by
        obtain ⟨m,L,_,fix,rfl⟩ := he
        exact ⟨L,fix 1⟩
      obtain ⟨K,hk⟩ := (isCompact_iUnion (fun j => (compactRing (D j)).union
        (isCompact_closedBall (C j).c (C j).r))).isBounded.subset_ball 0
      obtain ⟨q,hq⟩ := NormedSpace.exists_lt_norm ℝ E (max L K + 2)
      have ll := le_max_left L K
      have kk := le_max_right L K
      obtain ⟨g,P,hg,hp,rp,eqp,fix⟩ := park B fB i iso q (by
        intro j hj hmem
        have ht := hk (mem_iUnion.mpr ⟨(⟨j,hj⟩ : J),Or.inl hmem⟩)
        rw [mem_ball,dist_zero_right] at ht
        linarith)
      have far (x) (hx : x ∈ ballOf P) : max L K < ‖x‖ := by
        have d := mem_closedBall.mp hx
        rw [hp,dist_comm] at d
        have tr := dist_triangle q x 0
        rw [dist_zero_right,dist_zero_right] at tr
        linarith
      have apartP (j : J) : Disjoint (ballOf P) (ballOf (C j)) := by
        rw [disjoint_left]
        intro x hx hy
        have ht := hk (mem_iUnion.mpr ⟨j,Or.inr hy⟩)
        rw [mem_ball,dist_zero_right] at ht
        linarith [far x hx]
      let Y := fun j => if hj : j ≠ i then C ⟨j,hj⟩ else P
      refine ⟨Y,thenGo hB ⟨_,comp hg he,?_⟩,?_⟩
      · intro j
        change (fun x => e (g x)) '' (B j).ring = (Y j).ring
        rw [← image_image e g]
        by_cases hji : j ≠ i
        · rw [fix j hji]
          simpa [rings,Y,hji,D] using eq ⟨j,hji⟩
        · push Not at hji
          subst j
          rw [eqp]
          simp only [Y,ne_eq,not_true_eq_false,dite_false]
          exact fix_img fun x hx => hl x (ll.trans (far x (contains P hx)).le)
      · intro j k hjk
        unfold Y
        split <;> split
        · exact sep _ _ (fun h => hjk (congrArg Subtype.val h))
        · exact (apartP _).symm
        · exact apartP _
        · grind
end Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Park

