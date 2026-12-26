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
    simp [and_comm, and_left_comm, and_assoc]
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
  simp_rw [sum_filter (p := fun t => _ ⊆ t)]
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
    · simp [ht,hu,het,heu]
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

end Arche.Lessons.Astra.TreatisesHalvesZero.Loops
