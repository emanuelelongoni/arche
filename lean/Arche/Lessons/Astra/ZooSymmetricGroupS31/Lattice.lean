import Mathlib

namespace Arche.Lessons.Astra.ZooSymmetricGroupS31.Lattice

open Equiv Subgroup
abbrev G := Perm (Fin 3)
abbrev S := Subgroup G
abbrev A := alternatingGroup (Fin 3)
def t : Fin 3 → G := ![swap 1 2, swap 0 2, swap 0 1]
def a : G := [0,1,2].formPerm
def B : Fin 6 → Finset G :=
  ![{1},{1,t 0},{1,t 1},{1,t 2},{1,a,a^2},Finset.univ]
def j : Fin 3 → Fin 6 := ![1,2,3]

def M (i : Fin 6) : S where
  carrier := B i
  one_mem' := (by decide : ∀ i, (1:G) ∈ B i) i
  mul_mem' := (by decide +kernel : ∀ i x y, x ∈ B i → y ∈ B i → x*y ∈ B i) i _ _
  inv_mem' := (by decide +kernel : ∀ i x, x ∈ B i → x⁻¹ ∈ B i) i _

lemma six : Nat.card G = 6 := by rw [Nat.card_perm,Nat.card_fin]; decide
lemma m0 : M 0 = ⊥ := by ext g; change g ∈ B 0 ↔ g = 1; revert g; decide
lemma m5 : M 5 = ⊤ := by ext g; change g ∈ B 5 ↔ True; revert g; decide
lemma m4 : M 4 = A := by ext g; change g ∈ B 4 ↔ g ∈ A; rw [Equiv.Perm.mem_alternatingGroup]; revert g; decide +kernel

lemma order_t (i : Fin 3) : orderOf (t i) = 2 := by
  apply orderOf_eq_prime <;> revert i <;> decide

lemma sCard (i : Fin 6) : Nat.card (M i) = ![1,2,2,2,3,6] i := by
  change Nat.card ↥(B i) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  revert i; decide +kernel

lemma mT (i : Fin 3) : M (j i) = zpowers (t i) := by
  symm
  apply eq_of_le_of_card_ge
  · rw [zpowers_le]; change t i ∈ B (j i); revert i; decide
  · rw [Nat.card_zpowers,order_t,sCard]; revert i; decide

lemma incl (i k : Fin 6) : M i ≤ M k ↔ i = 0 ∨ i = k ∨ k = 5 := by
  change (∀ x, x ∈ B i → x ∈ B k) ↔ _
  revert i k; decide +kernel

lemma inj : Function.Injective M := by
  intro i k he
  have h := (incl _ _).mp he.le
  have h' := (incl _ _).mp he.ge
  omega

lemma a_normal : (M 4).Normal := by
  have e := (M 4).index_mul_card
  rw [sCard,six] at e
  apply normal_of_index_eq_two
  change (M 4).index * 3 = 6 at e
  omega

lemma conjugate (i k : Fin 3) :
    ∃ g : G, (M (j i)).map (MulAut.conj g).toMonoidHom = M (j k) := by
  have he : ∀ i k : Fin 3, ∃ g : G, g * t i * g⁻¹ = t k := by decide +kernel
  obtain ⟨g,hg⟩ := he i k
  refine ⟨g,?_⟩
  rw [mT,mT,MonoidHom.map_zpowers]
  exact congrArg zpowers hg

def ListComplete : Prop := Function.Surjective M

def Claim : Prop :=
  Nat.card S = 6 ∧ Function.Bijective M ∧ M 0 = ⊥ ∧ M 5 = ⊤ ∧ M 4 = A ∧
  (∀ i, M (j i) = zpowers (t i)) ∧ (∀ i, Nat.card (M i) = ![1,2,2,2,3,6] i) ∧
  (∀ i k, M i ≤ M k ↔ i = 0 ∨ i = k ∨ k = 5) ∧
  (∀ H : S, H.Normal ↔ H = ⊥ ∨ H = A ∨ H = ⊤) ∧
  ∀ i k, ∃ g : G, (M (j i)).map (MulAut.conj g).toMonoidHom = M (j k)

lemma finish (cover : ListComplete) (nn : ∀ i, ¬ (M (j i)).Normal) : Claim := by
  have bij : Function.Bijective M := ⟨inj,cover⟩
  refine ⟨(Nat.card_congr (Equiv.ofBijective M bij)).symm.trans (Nat.card_fin 6),
    bij,m0,m5,m4,mT,sCard,incl,?_,conjugate⟩
  intro H
  constructor
  · intro hn
    obtain ⟨i,rfl⟩ := cover H
    rcases (by decide : ∀ i : Fin 6, i = 0 ∨ i = 4 ∨ i = 5 ∨ ∃ k, i = j k) i with
      rfl|rfl|rfl|⟨k,rfl⟩
    · exact .inl m0
    · exact .inr (.inl m4)
    · exact .inr (.inr m5)
    · exact (nn k hn).elim
  · rintro (rfl|rfl|rfl)
    · infer_instance
    · rw [← m4]; exact a_normal
    · infer_instance

lemma by_size : ListComplete := by
  intro H
  have d := H.card_subgroup_dvd_card
  rw [six] at d
  have l := Nat.le_of_dvd (by decide : 0 < 6) d
  have cases : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 ∨ Nat.card H = 6 := by
    generalize Nat.card H = k at *
    interval_cases k <;> revert d <;> decide
  rcases cases with h|h|h|h
  · exact ⟨0,m0.trans (card_eq_one.mp h).symm⟩
  · have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x,hx⟩ := exists_ne (1:H)
    have hd := H.orderOf_dvd_natCard x.property
    rw [h] at hd
    have e := ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left
      (fun he => hx (Subtype.ext (orderOf_eq_one_iff.mp he)))
    have ne : x.val ≠ 1 := fun q => hx (Subtype.ext q)
    obtain ⟨i,hi⟩ := (by decide +kernel : ∀ x : G, x^2 = 1 → x ≠ 1 → ∃ i, t i = x)
      x.val (by rw [← e,pow_orderOf_eq_one]) ne
    refine ⟨j i,?_⟩
    rw [mT,hi]
    exact eq_of_le_of_card_ge (zpowers_le.mpr x.property) (by rw [Nat.card_zpowers,e,h])
  · refine ⟨4,Eq.symm (eq_of_le_of_card_ge ?_ (by rw [sCard,h]; decide))⟩
    intro x hx
    have hd := H.orderOf_dvd_natCard hx
    rw [h] at hd
    exact (by decide +kernel : ∀ x : G, x^3 = 1 → x ∈ B 4) x
      (orderOf_dvd_iff_pow_eq_one.mp hd)
  · exact ⟨5,m5.trans (H.eq_top_of_card_eq (h.trans six.symm)).symm⟩

theorem by_order : Claim := by
  apply finish by_size
  intro i hn
  obtain ⟨k,hk⟩ := (by decide : ∀ i : Fin 3, ∃ k, j i ≠ j k) i
  obtain ⟨g,hg⟩ := conjugate i k
  have e : g ∈ normalizer (M (j i) : Set G) := (le_normalizer_of_normal (K:=⊤) (H:=M (j i))) (mem_top g)
  exact hk (inj ((mem_normalizer_iff_map_conj_eq.mp e).symm.trans hg))

def cycles : Finset G := {a,a^2}
def swaps : Finset G := {t 0,t 1,t 2}

lemma mix {H : S} {i : Fin 3} {g : G} (ht : t i ∈ H) (hg : g ∈ H)
    (hc : g ∈ cycles) : H = ⊤ := by
  have d2 := H.orderOf_dvd_natCard ht
  have d3 := H.orderOf_dvd_natCard hg
  have e : orderOf g = 3 := orderOf_eq_prime
    ((by decide : ∀ g ∈ cycles, g^3 = 1) g hc) ((by decide : ∀ g ∈ cycles, g ≠ 1) g hc)
  rw [order_t] at d2
  rw [e] at d3
  apply H.eq_top_of_card_eq
  exact Nat.dvd_antisymm H.card_subgroup_dvd_card
    (by rw [six]; exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd d2 d3)

lemma pair {H : S} {i k : Fin 3} (hi : t i ∈ H) (hk : t k ∈ H) (ne : i ≠ k) : H = ⊤ :=
  mix hi (H.mul_mem hi hk)
    ((by decide +kernel : ∀ i k : Fin 3, i ≠ k → t i * t k ∈ cycles) i k ne)

lemma by_elements : ListComplete := by
  intro H
  by_cases top : H = ⊤
  · exact ⟨5,m5.trans top.symm⟩
  have all : ∀ g : G, g = 1 ∨ g ∈ cycles ∨ ∃ i, g = t i := by decide +kernel
  by_cases ht : ∃ i, t i ∈ H
  · obtain ⟨i,hi⟩ := ht
    refine ⟨j i,le_antisymm (by rw [mT]; exact zpowers_le.mpr hi) ?_⟩
    intro g hg
    rcases all g with rfl|hc|⟨k,rfl⟩
    · exact one_mem _
    · exact (top (mix hi hg hc)).elim
    · have h : i = k := by_contra fun ne => top (pair hi hg ne)
      rw [← h,mT]; exact mem_zpowers _
  push Not at ht
  by_cases hc : ∃ x ∈ cycles, x ∈ H
  · obtain ⟨x,hx,h⟩ := hc
    refine ⟨4,le_antisymm ?_ ?_⟩
    · intro y hy
      rcases (by decide +kernel : ∀ x ∈ cycles, ∀ y ∈ B 4, y = 1 ∨ y = x ∨ y = x^2)
        x hx y hy with rfl|rfl|rfl
      · exact one_mem _
      · exact h
      · exact H.pow_mem h _
    · intro y hy
      rcases all y with rfl|hy'|⟨k,rfl⟩
      · exact one_mem _
      · exact (by decide : ∀ z ∈ cycles, z ∈ B 4) y hy'
      · exact (ht k hy).elim
  · refine ⟨0,m0.trans (Eq.symm (eq_bot_iff.mpr ?_))⟩
    intro g hg
    rcases all g with rfl|hg'|⟨i,rfl⟩
    · exact one_mem _
    · exact (hc ⟨g,hg',hg⟩).elim
    · exact (ht i hg).elim

-- In a normal subgroup the class of any transposition brings all three
-- transpositions along with the identity.
lemma normal_sizes (H : S) (hn : H.Normal) : Nat.card H = 1 ∨ Nat.card H = 3 ∨ Nat.card H = 6 := by
  have cl : ∀ i : Fin 3, ∀ g : G, g ∈ swaps ↔ ∃ k : G, k * t i * k⁻¹ = g := by decide +kernel
  have cl' : ∀ x ∈ cycles, ∀ g : G, g ∈ cycles ↔ ∃ k : G, k*x*k⁻¹ = g := by decide +kernel
  have U : ∃ T ∈ ({∅,swaps} : Finset (Finset G)), ∀ g ∈ swaps, g ∈ H ↔ g ∈ T := by
    by_cases h : ∃ i, t i ∈ H
    · obtain ⟨i,hi⟩ := h
      refine ⟨swaps,by simp,fun g hg => ⟨fun _ => hg,fun _ => ?_⟩⟩
      obtain ⟨k,rfl⟩ := (cl i g).mp hg
      exact hn.conj_mem _ hi k
    · refine ⟨∅,by simp,fun g hg => ?_⟩
      obtain ⟨i,rfl⟩ := (by decide : ∀ g ∈ swaps, ∃ i, t i = g) g hg
      exact iff_of_false (fun hi => h ⟨i,hi⟩) (by simp)
  have V : ∃ T ∈ ({∅,cycles} : Finset (Finset G)), ∀ g ∈ cycles, g ∈ H ↔ g ∈ T := by
    by_cases h : ∃ x ∈ cycles, x ∈ H
    · obtain ⟨x,hx,hi⟩ := h
      refine ⟨cycles,by simp,fun g hg => ⟨fun _ => hg,fun _ => ?_⟩⟩
      obtain ⟨k,rfl⟩ := (cl' x hx g).mp hg
      exact hn.conj_mem _ hi k
    · exact ⟨∅,by simp,fun g hg => iff_of_false (fun hi => h ⟨g,hg,hi⟩) (by simp)⟩
  obtain ⟨T,ht,tmem⟩ := U
  obtain ⟨C,hc,cmem⟩ := V
  have E : (H : Set G) = ↑(insert 1 (T ∪ C)) := by
    ext g
    simp only [SetLike.mem_coe,Finset.mem_coe,Finset.mem_insert,Finset.mem_union]
    have ts : T ⊆ swaps := by simp at ht; rcases ht with rfl|rfl <;> simp
    have cs : C ⊆ cycles := by simp at hc; rcases hc with rfl|rfl <;> simp
    constructor
    · intro hg
      rcases (by decide : ∀ g : G, g = 1 ∨ g ∈ swaps ∨ g ∈ cycles) g with h|h|h
      · exact .inl h
      · exact .inr (.inl ((tmem g h).mp hg))
      · exact .inr (.inr ((cmem g h).mp hg))
    · rintro (rfl|h|h)
      · exact H.one_mem
      · exact (tmem g (ts h)).mpr h
      · exact (cmem g (cs h)).mpr h
  have e : Nat.card H = (insert 1 (T ∪ C)).card := by
    change (H : Set G).ncard = _
    rw [E, Set.ncard_coe_finset]
  have d := H.card_subgroup_dvd_card
  rw [six,e] at d
  rw [e]
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht hc
  rcases ht with rfl|rfl <;> rcases hc with rfl|rfl <;> revert d <;> decide +kernel

lemma by_classes (i : Fin 3) : ¬ (M (j i)).Normal := by
  intro hn
  have h := normal_sizes _ hn
  rw [sCard] at h
  clear hn
  revert i
  decide +kernel

theorem by_generation : Claim ∧
    (∀ i k : Fin 3, i ≠ k → closure ({t i,t k} : Set G) = ⊤) ∧
    (∀ i : Fin 3, ∀ x ∈ cycles, closure ({t i,x} : Set G) = ⊤) := by
  refine ⟨finish by_elements by_classes,fun i k ne => ?_,fun i x hx => ?_⟩
  · exact pair (subset_closure (by simp)) (subset_closure (by simp)) ne
  · exact mix (i:=i) (subset_closure (by simp)) (subset_closure (by simp)) hx

end Arche.Lessons.Astra.ZooSymmetricGroupS31.Lattice
