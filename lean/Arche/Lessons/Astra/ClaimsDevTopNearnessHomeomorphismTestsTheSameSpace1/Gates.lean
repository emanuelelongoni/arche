import Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Shared
import Arche.Developments.SameSpace.Claim3

namespace Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Gates

open Shared Arche.Developments.SameSpace.Claim3 Set
open scoped unitInterval

variable {X : Type} [TopologicalSpace X]

abbrev Pieces (p q : X) := ZerothHomotopy {x : X // x ≠ p ∧ x ≠ q}

lemma arc_path {s t : I} {f : I → X} {B : Set X} (hf : Continuous f) (hst : s ≤ t)
    (safe : ∀ u, s ≤ u → u ≤ t → f u ∈ B) : JoinedIn B (f s) (f t) := by
  have h : JoinedIn (Icc (s : ℝ) (t : ℝ)) (s : ℝ) (t : ℝ) :=
    ((convex_Icc (s : ℝ) (t : ℝ)).isPathConnected (nonempty_Icc.mpr (show (s : ℝ) ≤ (t : ℝ) from hst))).joinedIn _
      ⟨le_rfl,hst⟩ _ ⟨hst,le_rfl⟩
  let g : I → I := fun i => ⟨h.somePath i, s.property.1.trans (h.somePath_mem i).1,
    (h.somePath_mem i).2.trans t.property.2⟩
  have hg : Continuous g := h.somePath.continuous.subtype_mk _
  have gs : g 0 = s := Subtype.ext h.somePath.source
  have gt : g 1 = t := Subtype.ext h.somePath.target
  exact ⟨⟨⟨f ∘ g, hf.comp hg⟩, congrArg f gs, congrArg f gt⟩,
    fun i => safe (g i) (h.somePath_mem i).1 (h.somePath_mem i).2⟩

lemma noGate {p : X} (h : ∀ q r : X, q ≠ p → r ≠ p → JoinedIn {x | x ≠ p} q r) :
    ¬ Gate p := by
  apply not_gate_of_walks
  intro q r hq hr _
  obtain ⟨w,hw⟩ := h q r hq hr
  exact ⟨w,⟨w.continuous,w.source,w.target⟩,hw⟩

private lemma start (s : I) : 0 ≤ s := s.property.1
private lemma finish (s : I) : s ≤ 1 := s.property.2

theorem line_preconnected (A : Atlas X line) : PreconnectedSpace X := by
  let i : Edge line := ⟨0,by decide⟩
  have hf : Function.Surjective (A.arc i) := by
    intro x
    obtain ⟨j,t,rfl⟩ := A.onto x
    rw [show j = i from (by decide : ∀ j : Edge line, j = i) j]
    exact ⟨_,rfl⟩
  exact ⟨hf.range_eq ▸ isPreconnected_range (A.cont i)⟩

theorem extra_not_preconnected [T2Space X] (A : Atlas X extra) : ¬ PreconnectedSpace X := by
  let i : Edge extra := ⟨0,by decide⟩
  let j : Edge extra := ⟨1,by decide⟩
  have sep : Disjoint (range (A.arc i)) (range (A.arc j)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s,rfl⟩ ⟨t,h⟩
    rcases (A.eq _ _ _ _).mp h with ⟨e,_⟩|⟨b,c,_,_,e⟩
    · exact (by decide : j ≠ i) e
    · cases b <;> cases c <;> revert e <;> decide
  have cover : univ ⊆ range (A.arc i) ∪ range (A.arc j) := by
    intro x _
    obtain ⟨k,t,rfl⟩ := A.onto x
    rcases (by decide : ∀ k : Edge extra, k = i ∨ k = j) k with e|e
    · exact .inl ⟨t,by rw [e]⟩
    · exact .inr ⟨t,by rw [e]⟩
  intro h
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp (isPreconnected_univ (α := X)) _ _
    (isCompact_range (A.cont i)).isClosed (isCompact_range (A.cont j)).isClosed cover
    (by rw [univ_inter,Set.disjoint_iff_inter_eq_empty.mp sep]) with he|he
  · exact Set.disjoint_left.mp sep (he (mem_univ (A.arc j 0))) (mem_range_self 0)
  · exact Set.disjoint_left.mp sep (mem_range_self 0) (he (mem_univ (A.arc i 0)))

abbrev C : Edge circle := ⟨0, by decide⟩
abbrev T : Edge theta := ⟨0, by decide⟩

lemma circle_onto (A : Atlas X circle) : Function.Surjective (A.arc C) := by
  intro x
  obtain ⟨i,t,rfl⟩ := A.onto x
  rw [show i = C from (by decide : ∀ i : Edge circle, i = C) i]
  exact ⟨_, rfl⟩

lemma loop (A : Atlas X circle) : A.arc C 0 = A.arc C 1 :=
  (A.eq _ _ _ _).mpr (.inr ⟨false,true,rfl,rfl,rfl⟩)

lemma interior {D : Graph} (A : Atlas X D) {i j : Edge D} {s t : I}
    (hs : 0 < s) (ht : s < 1) (e : A.arc i s = A.arc j t) : i = j ∧ s = t := by
  rcases (A.eq _ _ _ _).mp e with h|⟨b,_,rfl,_,_⟩
  · exact h
  · cases b
    · exact (lt_irrefl _ hs).elim
    · exact (lt_irrefl _ ht).elim

lemma circle_miss (A : Atlas X circle) {s t a : I}
    (hs : A.arc C s ≠ A.arc C a) (ht : A.arc C t ≠ A.arc C a)
    (ha : a ≤ s ∨ t ≤ a) {u : I} (hu : s ≤ u) (hv : u ≤ t) : A.arc C u ≠ A.arc C a := by
  rcases hu.eq_or_lt with rfl|h
  · exact hs
  rcases hv.eq_or_lt with rfl|h'
  · exact ht
  intro he
  have eq := (interior A ((start _).trans_lt h) (h'.trans_le (finish _)) he).2
  subst a
  exact ha.elim h.not_ge h'.not_ge

lemma safe_zero (A : Atlas X circle) {a : I} (ha : 0 < a) (ha' : a < 1) :
    A.arc C 0 ≠ A.arc C a := fun e => ha.ne' (interior A ha ha' e.symm).2

theorem circle_gate (A : Atlas X circle) (p : X) : ¬ Gate p := by
  obtain ⟨a,rfl⟩ := circle_onto A p
  apply noGate
  by_cases h : A.arc C 0 = A.arc C a
  · rw [← h]
    suffices ∀ s t : I, s ≤ t → A.arc C s ≠ A.arc C 0 → A.arc C t ≠ A.arc C 0 →
        JoinedIn {x | x ≠ A.arc C 0} (A.arc C s) (A.arc C t) by
      intro x y hx hy
      obtain ⟨s,rfl⟩ := circle_onto A x
      obtain ⟨t,rfl⟩ := circle_onto A y
      rcases le_total s t with le|le
      · exact this s t le hx hy
      · exact (this t s le hy hx).symm
    exact fun _ _ le hs ht => arc_path (A.cont C) le
      fun _ hu hv => circle_miss A hs ht (.inl (start _)) hu hv
  · have connect (x : X) (hx : x ≠ A.arc C a) :
        JoinedIn {z | z ≠ A.arc C a} x (A.arc C 0) := by
      obtain ⟨s,rfl⟩ := circle_onto A x
      rcases le_total s a with le|le
      · exact (arc_path (A.cont C) (start s)
          (B := {z | z ≠ A.arc C a}) fun _ hu hv => circle_miss A h hx (.inr le) hu hv).symm
      · have he : A.arc C 1 ≠ A.arc C a := by rwa [← loop]
        rw [loop]
        exact arc_path (A.cont C) (finish s)
          fun _ hu hv => circle_miss A hx he (.inl le) hu hv
    exact fun x y hx hy => (connect x hx).trans (connect y hy).symm

lemma theta_eq (A : Atlas X theta) (i j : Edge theta) (s t : I) :
    A.arc i s = A.arc j t ↔ s = t ∧ (i = j ∨ s = 0 ∨ s = 1) := by
  have tags : ∀ i j : Edge theta, ∀ b c, tag theta (i,b) = tag theta (j,c) ↔ b = c := by decide
  rw [A.eq]
  constructor
  · rintro (⟨h,e⟩|⟨b,c,rfl,rfl,h⟩)
    · exact ⟨e,.inl h⟩
    · obtain rfl := (tags _ _ _ _).mp h
      cases b
      · exact ⟨rfl,.inr (.inl rfl)⟩
      · exact ⟨rfl,.inr (.inr rfl)⟩
  · rintro ⟨rfl,h|h|h⟩
    · exact .inl ⟨h,rfl⟩
    · exact .inr ⟨false,false,h,h,(tags _ _ _ _).mpr rfl⟩
    · exact .inr ⟨true,true,h,h,(tags _ _ _ _).mpr rfl⟩

lemma left_end (A : Atlas X theta) (i j : Edge theta) : A.arc i 0 = A.arc j 0 :=
  (theta_eq A _ _ _ _).mpr ⟨rfl,.inr (.inl rfl)⟩

lemma right_end (A : Atlas X theta) (i j : Edge theta) : A.arc i 1 = A.arc j 1 :=
  (theta_eq A _ _ _ _).mpr ⟨rfl,.inr (.inr rfl)⟩

theorem theta_gate (A : Atlas X theta) (p : X) : ¬ Gate p := by
  obtain ⟨i,a,rfl⟩ := A.onto p
  apply noGate
  let B := {z | z ≠ A.arc i a}
  have low (j : Edge theta) (t : I) (ht : t < a) : JoinedIn B (A.arc j t) (A.arc T 0) := by
    rw [left_end A T j]
    apply JoinedIn.symm
    apply arc_path (A.cont j) (start t)
    exact fun u _ h e => (h.trans_lt ht).ne ((theta_eq A j i u a).mp e).1
  have high (j : Edge theta) (t : I) (ht : a < t) : JoinedIn B (A.arc j t) (A.arc T 1) := by
    rw [right_end A T j]
    apply arc_path (A.cont j) (finish t)
    exact fun u h _ e => (ht.trans_le h).ne' ((theta_eq A j i u a).mp e).1
  by_cases z : a = 0
  · have go (x : X) (hx : x ≠ A.arc i a) : JoinedIn B x (A.arc T 1) := by
      obtain ⟨j,t,rfl⟩ := A.onto x
      exact high j t (lt_of_le_of_ne (z ▸ start t) (fun e =>
        hx ((theta_eq A _ _ _ _).mpr ⟨e.symm,.inr (.inl (e.symm.trans z))⟩)))
    exact fun x y hx hy => (go x hx).trans (go y hy).symm
  by_cases o : a = 1
  · have go (x : X) (hx : x ≠ A.arc i a) : JoinedIn B x (A.arc T 0) := by
      obtain ⟨j,t,rfl⟩ := A.onto x
      exact low j t (lt_of_le_of_ne (o ▸ finish t) (fun e =>
        hx ((theta_eq A _ _ _ _).mpr ⟨e,.inr (.inr (e.trans o))⟩)))
    exact fun x y hx hy => (go x hx).trans (go y hy).symm
  have other (j : Edge theta) (hj : j ≠ i) (t : I) : A.arc j t ∈ B := by
    intro h
    obtain ⟨rfl,e⟩ := (theta_eq A _ _ _ _).mp h
    exact e.elim hj (fun e => e.elim z o)
  obtain ⟨k,hk⟩ := (by decide : ∀ i : Edge theta, ∃ k : Edge theta, k ≠ i) i
  have bridge : JoinedIn B (A.arc T 0) (A.arc T 1) := by
    rw [left_end A T k,right_end A T k]
    exact arc_path (A.cont k) (start 1) fun t _ _ => other k hk t
  have go (x : X) (hx : x ≠ A.arc i a) : JoinedIn B x (A.arc T 0) := by
    obtain ⟨j,t,rfl⟩ := A.onto x
    rcases lt_trichotomy t a with h|h|h
    · exact low j t h
    · have hj : j ≠ i := fun e => hx ((theta_eq A _ _ _ _).mpr ⟨h,.inl e⟩)
      rw [left_end A T j]
      exact (arc_path (A.cont j) (B := B) (start t) fun u _ _ => other j hj u).symm
    · exact (high j t h).trans bridge.symm
  exact fun x y hx hy => (go x hx).trans (go y hy).symm

lemma circle_ordered (A : Atlas X circle) {a b : I} (hab : a ≤ b) {s t : I} (hst : s ≤ t)
    (hs : A.arc C s ≠ A.arc C a ∧ A.arc C s ≠ A.arc C b)
    (ht : A.arc C t ≠ A.arc C a ∧ A.arc C t ≠ A.arc C b)
    (label : (a < s ∧ s < b) ↔ (a < t ∧ t < b)) :
    JoinedIn {x | x ≠ A.arc C a ∧ x ≠ A.arc C b} (A.arc C s) (A.arc C t) := by
  have direct (ha : a ≤ s ∨ t ≤ a) (hb : b ≤ s ∨ t ≤ b) :
      JoinedIn {x | x ≠ A.arc C a ∧ x ≠ A.arc C b} (A.arc C s) (A.arc C t) :=
    arc_path (A.cont C) hst fun _ hu hv =>
      ⟨circle_miss A hs.1 ht.1 ha hu hv, circle_miss A hs.2 ht.2 hb hu hv⟩
  rcases lt_or_ge s a with l|l
  · rcases le_or_gt t a with ta|ta
    · exact direct (.inr ta) (.inr (ta.trans hab))
    have bt : b < t := lt_of_not_ge fun h => by
      have tb := lt_of_le_of_ne h (fun e => ht.2 (congrArg _ e))
      exact l.not_ge (label.mpr ⟨ta,tb⟩).1.le
    have za := (start s).trans_lt l
    have ob := bt.trans_le (finish t)
    have sa := safe_zero A za (hab.trans_lt ob)
    have sb := safe_zero A (za.trans_le hab) ob
    have lower : JoinedIn {x | x ≠ A.arc C a ∧ x ≠ A.arc C b} (A.arc C 0) (A.arc C s) :=
      arc_path (A.cont C) (start s) fun _ hu hv =>
        ⟨circle_miss A sa hs.1 (.inr l.le) hu hv,
          circle_miss A sb hs.2 (.inr (l.le.trans hab)) hu hv⟩
    rw [loop A] at lower sa sb
    exact lower.symm.trans (arc_path (A.cont C) (B := {x | x ≠ A.arc C a ∧ x ≠ A.arc C b}) (finish t) fun _ hu hv =>
      ⟨circle_miss A ht.1 sa (.inl (hab.trans bt.le)) hu hv,
        circle_miss A ht.2 sb (.inl bt.le) hu hv⟩).symm
  · rcases lt_or_ge s b with lt|ge
    · have as' := lt_of_le_of_ne l (fun e => hs.1 (congrArg _ e.symm))
      exact direct (.inl l) (.inr (label.mp ⟨as',lt⟩).2.le)
    · exact direct (.inl l) (.inl ge)

lemma circle_same (A : Atlas X circle) (a b s t : I)
    (hs : A.arc C s ≠ A.arc C a ∧ A.arc C s ≠ A.arc C b)
    (ht : A.arc C t ≠ A.arc C a ∧ A.arc C t ≠ A.arc C b)
    (label : (min a b < s ∧ s < max a b) ↔ (min a b < t ∧ t < max a b)) :
    JoinedIn {x | x ≠ A.arc C a ∧ x ≠ A.arc C b} (A.arc C s) (A.arc C t) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h] at label
    rcases le_total s t with le|le
    · exact circle_ordered A h le hs ht label
    · exact (circle_ordered A h le ht hs label.symm).symm
  · rw [min_eq_right h,max_eq_left h] at label
    rw [show {x | x ≠ A.arc C a ∧ x ≠ A.arc C b} = {x | x ≠ A.arc C b ∧ x ≠ A.arc C a}
      by ext; exact and_comm]
    rcases le_total s t with le|le
    · exact circle_ordered A h le hs.symm ht.symm label
    · exact (circle_ordered A h le ht.symm hs.symm label.symm).symm

theorem circle_pieces (A : Atlas X circle) (p q : X) :
    Finite (Pieces p q) ∧ Nat.card (Pieces p q) ≤ 2 := by
  classical
  obtain ⟨a,rfl⟩ := circle_onto A p
  obtain ⟨b,rfl⟩ := circle_onto A q
  let Y := {x | x ≠ A.arc C a ∧ x ≠ A.arc C b}
  choose r hr using (ZerothHomotopy.mk_surjective (X := Y))
  choose time et using circle_onto A
  let u (z : ZerothHomotopy Y) := time (r z).val
  let label (z : ZerothHomotopy Y) : Bool := decide (min a b < u z ∧ u z < max a b)
  have hu (z : ZerothHomotopy Y) : A.arc C (u z) = (r z).val := et _
  have mem (z : ZerothHomotopy Y) : A.arc C (u z) ∈ Y := hu z ▸ (r z).property
  have inj : Function.Injective label := by
    intro x y h
    have same := circle_same A a b (u x) (u y) (mem x) (mem y)
      (by simpa only [label, decide_eq_true_eq] using (show label x = true ↔ label y = true by rw [h]))
    rw [hu,hu] at same
    rw [← hr x,← hr y]
    exact ZerothHomotopy.sound same.joined_subtype.somePath
  exact ⟨Finite.of_injective label inj,(Nat.card_le_card_of_injective label inj).trans_eq
    (by simp)⟩

def cut (A : Atlas X theta) := {x | x ≠ A.arc T 0 ∧ x ≠ A.arc T 1}

lemma cut_iff (A : Atlas X theta) (i : Edge theta) (s : I) :
    A.arc i s ∈ cut A ↔ 0 < s ∧ s < 1 := by
  constructor
  · intro h
    exact ⟨lt_of_le_of_ne (start s) fun e => h.1 (e ▸ left_end A i T),
      lt_of_le_of_ne (finish s) fun e => h.2 (by rw [e,right_end A i T])⟩
  · rintro ⟨h,h'⟩
    exact ⟨fun e => h.ne' ((theta_eq A i T s 0).mp e).1,
      fun e => h'.ne ((theta_eq A i T s 1).mp e).1⟩

lemma cut_path (A : Atlas X theta) (i : Edge theta) {s t : I}
    (hs : A.arc i s ∈ cut A) (ht : A.arc i t ∈ cut A) :
    JoinedIn (cut A) (A.arc i s) (A.arc i t) := by
  rw [cut_iff] at hs ht
  rcases le_total s t with h|h
  · exact arc_path (A.cont i) h fun u hu hv =>
      (cut_iff A i u).mpr ⟨hs.1.trans_le hu,hv.trans_lt ht.2⟩
  · apply JoinedIn.symm
    exact arc_path (A.cont i) h fun u hu hv =>
      (cut_iff A i u).mpr ⟨ht.1.trans_le hu,hv.trans_lt hs.2⟩

lemma path_edge [T2Space X] (A : Atlas X theta) (i j : Edge theta) (s t : I)
    (h : JoinedIn (cut A) (A.arc i s) (A.arc j t)) : i = j := by
  let R := range (A.arc i)
  let W := ⋃ k : {k : Edge theta // k ≠ i}, range (A.arc k.val)
  have closed : IsClosed W :=
    isClosed_iUnion_of_finite fun k => (isCompact_range (A.cont k.val)).isClosed
  have cover : univ ⊆ R ∪ W := by
    intro x _
    obtain ⟨k,u,rfl⟩ := A.onto x
    by_cases e : k = i
    · exact .inl ⟨u,by rw [e]⟩
    · exact .inr (mem_iUnion.mpr ⟨⟨k,e⟩,mem_range_self u⟩)
  have sep : range h.somePath ∩ (R ∩ W) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨u,rfl⟩,⟨v,hv⟩,hw⟩
    obtain ⟨k,w,hw⟩ := mem_iUnion.mp hw
    have hm : A.arc i v ∈ cut A := hv.symm ▸ h.somePath_mem u
    obtain ⟨h₀,h₁⟩ := (cut_iff A i v).mp hm
    exact k.property (interior A h₀ h₁ (hv.trans hw.symm)).1.symm
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp (isPreconnected_range h.somePath.continuous)
    R W (isCompact_range (A.cont i)).isClosed closed ((subset_univ _).trans cover) sep with hr|hw
  · obtain ⟨u,hu⟩ := hr (show A.arc j t ∈ range h.somePath from ⟨1,h.somePath.target⟩)
    obtain ⟨h₀,h₁⟩ := (cut_iff A j t).mp h.target_mem
    exact (interior A h₀ h₁ hu.symm).1.symm
  · have hm : A.arc i s ∈ range h.somePath := ⟨0,h.somePath.source⟩
    exact (Set.eq_empty_iff_forall_notMem.mp sep (A.arc i s)
      ⟨hm,mem_range_self s,hw hm⟩).elim

theorem theta_pieces [T2Space X] (A : Atlas X theta) :
    Nat.card (Pieces (A.arc T 0) (A.arc T 1)) = 3 := by
  let u : I := ⟨1/2,by norm_num,by norm_num⟩
  have mid : 0 < u ∧ u < 1 := by
    change (0 : ℝ) < 1/2 ∧ (1 : ℝ)/2 < 1
    norm_num
  let pts (i : Edge theta) : cut A := ⟨A.arc i u,(cut_iff A i u).mpr mid⟩
  let f (i : Edge theta) : ZerothHomotopy (cut A) := ZerothHomotopy.mk (pts i)
  have bij : Function.Bijective f := by
    constructor
    · intro i j eq
      have hj : Joined (pts i) (pts j) := Quotient.exact (s := pathSetoid (cut A)) eq
      exact path_edge A i j u u ((joinedIn_iff_joined (pts i).property (pts j).property).mpr hj)
    · intro z
      obtain ⟨⟨x,hx⟩,rfl⟩ := ZerothHomotopy.mk_surjective z
      obtain ⟨i,t,rfl⟩ := A.onto x
      exact ⟨i,ZerothHomotopy.sound (cut_path A i (pts i).property hx).joined_subtype.somePath⟩
  exact (Nat.card_congr (Equiv.ofBijective f bij).symm).trans (Nat.card_fin _)

end Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Gates
