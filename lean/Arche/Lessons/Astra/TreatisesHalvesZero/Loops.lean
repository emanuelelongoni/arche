import Arche.Lessons.Astra.TreatisesHalvesZero.Shared

namespace Arche.Lessons.Astra.TreatisesHalvesZero.Loops
open Finset Shared

abbrev Bit := ZMod 2
variable {α : Type*} [DecidableEq α]

/-- A forest on all corners with one fewer edge than corners is a spanning tree.
The leaf test is required on every nonempty subforest. -/
structure Primal (S : Surface α) (T : Finset (Finset α)) : Prop where
  edges : T ⊆ S.E
  size : T.card + 1 = S.V.card
  leaf : ∀ A ⊆ T, A.Nonempty → ∃ v ∈ S.V, (A.filter (v ∈ ·)).card = 1

/-- Connectivity of the dual tree is tested by labels constant across its edges. -/
structure Dual (S : Surface α) (D : Finset (Finset α)) : Prop where
  edges : D ⊆ S.E
  size : D.card + 1 = S.F.card
  connected : ∀ f : Finset α → Bit,
    (∀ e ∈ D, ∀ t ∈ S.F, e ⊆ t → ∀ u ∈ S.F, e ⊆ u → f t = f u) →
    ∀ t ∈ S.F, ∀ u ∈ S.F, f t = f u

variable (S : Surface α)
def incidence (a : Finset α → Bit) (v : α) := ∑ e ∈ S.E.filter (v ∈ ·), a e
def Round (a : Finset α → Bit) := ∀ v ∈ S.V, incidence S a v = 0
def border (f : Finset α → Bit) (e : Finset α) := ∑ t ∈ S.F.filter (e ⊆ ·), f t

lemma twoSides {t : Finset α} (ht : t ∈ S.F) (v : α) (hv : v ∈ t) :
    ((S.E.filter (v ∈ ·)).filter (· ⊆ t)).card = 2 := by
  have a : ((S.E.filter (v ∈ ·)).filter (· ⊆ t)) = (powersetCard 2 t).filter (v ∈ ·) := by
    rw [← S.edges ht]
    ext e
    simp [and_comm, and_left_comm]
  have b : (powersetCard 2 t).filter (fun e => v ∉ e) = powersetCard 2 (t.erase v) := by
    ext e
    simp only [mem_filter, mem_powersetCard, Finset.subset_iff, mem_erase]
    grind
  have h := card_filter_add_card_filter_not (s := powersetCard 2 t) (v ∈ ·)
  rw [b, card_powersetCard, card_powersetCard, card_erase_of_mem hv, S.tri _ ht] at h
  rw [a]
  norm_num [Nat.choose] at h
  omega

lemma border_round (f : Finset α → Bit) : Round S (border S f) := by
  intro v _
  unfold incidence border
  simp_rw [sum_filter (s := S.F)]
  rw [sum_comm]
  apply Finset.sum_eq_zero
  intro t ht
  rw [← sum_filter, sum_const]
  by_cases hv : v ∈ t
  · rw [twoSides S ht v hv, CharTwo.two_nsmul]
  · have h : ((S.E.filter (v ∈ ·)).filter (· ⊆ t)) = ∅ := by
      ext e
      simp only [mem_filter, notMem_empty, iff_false]
      exact fun he => hv (he.2 he.1.2)
    rw [h, card_empty, zero_smul]

lemma root_round {r : α} (hr : r ∈ S.V) {a : Finset α → Bit}
    (h : ∀ v ∈ S.V.erase r, incidence S a v = 0) : Round S a := by
  have z : ∑ v ∈ S.V, incidence S a v = 0 := by
    simp only [incidence, sum_filter]
    rw [sum_comm]
    apply Finset.sum_eq_zero
    intro e he
    obtain ⟨hc,t,ht,het⟩ := S.memE.mp he
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (het.trans (S.vertex ht)),
        sum_const, hc, CharTwo.two_nsmul]
  rw [← add_sum_erase _ _ hr, Finset.sum_eq_zero h, add_zero] at z
  intro v hv
  by_cases hvr : v = r
  · exact hvr.symm ▸ z
  exact h v (mem_erase.mpr ⟨hvr,hv⟩)

variable {S} {T D : Finset (Finset α)}

lemma tree_empty (H : Primal S T) {a : Finset α → Bit} (h : Round S a)
    (ht : ∀ e ∈ S.E, e ∉ T → a e = 0) : ∀ e ∈ S.E, a e = 0 := by
  intro e he
  by_contra hn
  let A := S.E.filter (fun i => a i ≠ 0)
  have hA : A ⊆ T := by
    intro i hi
    obtain ⟨hi',hne⟩ := mem_filter.mp hi
    exact of_not_not fun h' => hne (ht i hi' h')
  obtain ⟨v,hv,hv'⟩ := H.leaf A hA ⟨e,mem_filter.mpr ⟨he,hn⟩⟩
  obtain ⟨b,hb⟩ := card_eq_one.mp hv'
  have hb' : b ∈ A.filter (v ∈ ·) := by simp [hb]
  have ha := (mem_filter.mp (mem_filter.mp hb').1).2
  apply ha
  have z := h v hv
  unfold incidence at z
  rw [sum_eq_single_of_mem b (mem_filter.mpr
    ⟨(mem_filter.mp (mem_filter.mp hb').1).1,(mem_filter.mp hb').2⟩)] at z
  · exact z
  · intro j hj hjb
    by_contra hj'
    have hmem : j ∈ A.filter (v ∈ ·) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hj).1,hj'⟩,(mem_filter.mp hj).2⟩
    exact hjb (by simpa [hb] using hmem)

lemma dual_constant (H : Dual S D) {f : Finset α → Bit} (h : ∀ e ∈ D, border S f e = 0) :
    ∀ t ∈ S.F, ∀ u ∈ S.F, f t = f u := by
  apply H.connected f
  intro e he t ht het u hu heu
  by_cases htu : t = u
  · rw [htu]
  obtain ⟨hc,hs⟩ := S.memE.mp (H.edges he)
  have ha : {t,u} = S.F.filter (e ⊆ ·) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [*]
    · rw [S.twice e hc hs]
      simp [htu]
  have z := h e he
  unfold border at z
  rw [← ha, sum_pair htu] at z
  exact sub_eq_zero.mp (by rw [CharTwo.sub_eq_add,z])

lemma border_empty (H : Dual S D) {f : Finset α → Bit} (h : ∀ e ∈ D, border S f e = 0) :
    ∀ e ∈ S.E, border S f e = 0 := by
  intro e he
  obtain ⟨hc,t,ht,het⟩ := S.memE.mp he
  unfold border
  rw [sum_congr rfl (g := fun _ => f t) (fun u hu =>
    dual_constant H h u (mem_filter.mp hu).1 t ht), sum_const,
    S.twice e hc ⟨t,ht,het⟩, CharTwo.two_nsmul]

/-- A square restriction with zero kernel realizes every labeling. -/
lemma solve {X Y : Type*} [DecidableEq X] [DecidableEq Y] (A : Finset X) (B : Finset Y)
    (hc : A.card = B.card) (L : (X → Bit) → Y → Bit)
    (sub : ∀ a b y, L (a - b) y = L a y - L b y)
    (ker : ∀ a, (∀ x, x ∉ A → a x = 0) → (∀ y ∈ B, L a y = 0) → ∀ x ∈ A, a x = 0)
    (u : Y → Bit) : ∃ a, (∀ x, x ∉ A → a x = 0) ∧ ∀ y ∈ B, L a y = u y := by
  let extn (a : A → Bit) (x : X) := if h : x ∈ A then a ⟨x,h⟩ else 0
  let g (a : A → Bit) (y : B) := L (extn a) y
  have hg : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨?_, by simp [hc]⟩
    intro a b hab
    have hz := ker (extn a - extn b) (fun x hx => by simp [extn,hx]) (by
      intro y hy
      rw [sub]
      exact sub_eq_zero.mpr (congrFun hab ⟨y,hy⟩))
    funext x
    simpa [extn, x.property, sub_eq_zero] using hz x x.property
  obtain ⟨a,ha⟩ := hg.2 (fun y => u y)
  exact ⟨extn a, fun x hx => by simp [extn,hx], fun y hy => congrFun ha ⟨y,hy⟩⟩

lemma inc_sub (S : Surface α) (a b : Finset α → Bit) (v : α) :
    incidence S (a-b) v = incidence S a v - incidence S b v := by
  simp [incidence, sum_sub_distrib]

lemma close (H : Primal S T) (u : Finset α → Bit) :
    ∃ a, Round S a ∧ ∀ e, e ∉ T → a e = u e := by
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < S.V.card by rw [← H.size]; omega)
  have hc : T.card = (S.V.erase r).card := by rw [card_erase_of_mem hr, ← H.size]; omega
  obtain ⟨b,hb,hb'⟩ := solve T (S.V.erase r) hc (incidence S) (inc_sub S)
    (fun a ha h v hv => tree_empty H (root_round S hr h) (fun e _ => ha e) v (H.edges hv))
    (incidence S u)
  refine ⟨u - b, root_round S hr ?_, ?_⟩
  · intro v hv
    rw [inc_sub,hb' v hv,sub_self]
  · intro e he
    simp [hb e he]

lemma match_border (H : Dual S D) (u : Finset α → Bit) :
    ∃ f, ∀ e ∈ D, border S f e = u e := by
  obtain ⟨r,hr⟩ := S.inhabited
  have hc : (S.F.erase r).card = D.card := by rw [card_erase_of_mem hr, ← H.size]; omega
  obtain ⟨f,_,h⟩ := solve (S.F.erase r) D hc (border S)
    (by intros; simp [border, sum_sub_distrib]) (by
      intro a ha h t ht
      rw [dual_constant H h t (mem_erase.mp ht).2 r hr, ha r (notMem_erase _ _)]) u
  exact ⟨f,h⟩

def combination (C : Finset (Finset α)) (L : Finset α → Finset α → Bit)
    (c : Finset α → Bit) (e : Finset α) := ∑ d ∈ C, c d * L d e

lemma combine_round {C : Finset (Finset α)} {L : Finset α → Finset α → Bit}
    (h : ∀ d ∈ C, Round S (L d)) (c : Finset α → Bit) : Round S (combination C L c) := by
  intro v hv
  unfold incidence combination
  rw [sum_comm]
  apply Finset.sum_eq_zero
  intro d hd
  rw [← mul_sum, show ∑ e ∈ S.E.filter (v ∈ ·), L d e = 0 from h d hd v hv, mul_zero]

/-- The calm edges index fundamental rounds. A binary combination of them
is a border only with zero coefficients, and every round differs from one
such combination by a border. Values outside the surface are immaterial. -/
theorem halves_loops (H : Primal S T) (G : Dual S D) (dis : Disjoint T D) :
    let C := S.E \ (T ∪ D)
    (C.card : ℤ) = 2 - S.chi ∧
    ∃ L : Finset α → Finset α → Bit,
      (∀ d ∈ C, Round S (L d) ∧ ∀ e ∈ S.E, e ∉ T → L d e = if d = e then 1 else 0) ∧
      (∀ c f, (∀ e ∈ S.E, combination C L c e = border S f e) → ∀ d ∈ C, c d = 0) ∧
      (∀ a, Round S a → ∃ c f, ∀ e ∈ S.E, a e = combination C L c e + border S f e) := by
  let C := S.E \ (T ∪ D)
  have hc : C.card + (T.card + D.card) = S.E.card := by
    rw [← card_union_of_disjoint dis]
    exact card_sdiff_add_card_eq_card (union_subset H.edges G.edges)
  have hsize : (C.card : ℤ) = 2 - S.chi := by
    unfold Surface.chi
    have := H.size
    have := G.size
    omega
  choose L hl hL using fun d : Finset α => close H (fun e => if d = e then 1 else 0)
  have val (c : Finset α → Bit) (e : Finset α) (he : e ∉ T) :
      combination C L c e = if e ∈ C then c e else 0 := by
    unfold combination
    simp_rw [fun d => hL d e he]
    simp
  have zero (c : Finset α → Bit) (e : Finset α) (he : e ∈ D) :
      combination C L c e = 0 := by
    rw [val c e (fun ht => disjoint_left.mp dis ht he)]
    simp [C,he]
  refine ⟨hsize,L,fun d _ => ⟨hl d,fun e _ => hL d e⟩,?_,?_⟩
  · intro c f h d hd
    have hz := border_empty G (f := f) fun e he => (h e (G.edges he)).symm.trans (zero c e he)
    obtain ⟨he,hnot⟩ := mem_sdiff.mp hd
    have ha := (h d he).trans (hz d he)
    rw [val c d (fun ht => hnot (mem_union_left _ ht)),ite_eq_left hd] at ha
    exact ha
  · intro a ha
    obtain ⟨f,hf⟩ := match_border G a
    let c := a - border S f
    have hr : Round S (c - combination C L c) := by
      intro v hv
      unfold c
      rw [inc_sub,inc_sub,ha v hv,border_round S f v hv,
        combine_round (C := C) (L := L) (fun d _ => hl d) _ v hv,sub_self,sub_self]
    have rem := tree_empty H hr (by
      intro e he ht
      rw [Pi.sub_apply]
      by_cases hd : e ∈ D
      · rw [zero c e hd]
        simp [c,hf e hd]
      · rw [val c e ht, ite_eq_left (mem_sdiff.mpr ⟨he,by simp [ht,hd]⟩), sub_self])
    refine ⟨c,f,fun e he => ?_⟩
    exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp (rem e he))

end Arche.Lessons.Astra.TreatisesHalvesZero.Loops
