import Arche.Lessons.Astra.ClassificationOrdersUpTo1.Four
import Arche.Lessons.Astra.ClassificationOrdersUpTo1.SixLargest

namespace Arche.Lessons.Astra.ClassificationOrdersUpTo1.Assembly
open SixShared

abbrev Tag := Fin 7 ⊕ Bool
abbrev Cy (n : ℕ) := Multiplicative (ZMod n)
def size : Tag → ℕ
  | .inl i => i.val + 1
  | .inr false => 4
  | .inr true => 6

def Matches (G : Type*) [Group G] : Tag → Prop
  | .inl i => Nonempty (G ≃* Cy (i.val+1))
  | .inr false => Nonempty (G ≃* Four.V)
  | .inr true => Nonempty (G ≃* S)

variable {G : Type*} [Group G] {t u : Tag}

lemma invariants (h : Matches G t) : Nat.card G = size t ∧ (Abelian G ↔ t ≠ .inr true) := by
  rcases t with i|(_|_) <;> obtain ⟨e⟩ := h
  · exact ⟨(Nat.card_congr e.toEquiv).trans (Nat.card_zmod _),
      iff_of_true (transport e (fun x y => mul_comm x y)) (by simp)⟩
  · exact ⟨(Nat.card_congr e.toEquiv).trans Four.vcard,
      iff_of_true (transport e (fun x y => mul_comm x y)) (by simp)⟩
  · exact ⟨(Nat.card_congr e.toEquiv).trans cardS,
      iff_of_false (fun a => noncomm (transport e.symm a)) (by simp)⟩

lemma separate (i : Fin 7) (h : Matches G (.inl i)) (k : Matches G (.inr false)) : False := by
  have eq : i.val + 1 = 4 := (invariants h).1.symm.trans (invariants k).1
  change Nonempty (G ≃* Cy (i.val+1)) at h
  rw [eq] at h
  obtain ⟨e⟩ := h
  obtain ⟨f⟩ := k
  exact Four.distinct ⟨e.symm.trans f⟩

lemma uniqueTag (h : Matches G t) (k : Matches G u) : t = u := by
  have eq := (invariants h).1.symm.trans (invariants k).1
  have ab := (invariants h).2.symm.trans (invariants k).2
  rcases t with i|(_|_) <;> rcases u with j|(_|_) <;> simp [size] at eq ab ⊢
  · exact Fin.ext eq
  · exact (separate i h k).elim
  · exact (separate j k h).elim

lemma occurs (t : Tag) : ∃ H : Type, ∃ _ : Group H, Matches H t ∧ Nat.card H = size t := by
  rcases t with i|(_|_)
  · exact ⟨Cy (i.val+1), inferInstance, ⟨MulEquiv.refl _⟩, Nat.card_zmod _⟩
  · exact ⟨Four.V, inferInstance, ⟨MulEquiv.refl _⟩, Four.vcard⟩
  · exact ⟨S, inferInstance, ⟨MulEquiv.refl _⟩, cardS⟩

variable [Finite G]

lemma covers (h : Nat.card G ≤ 7) : ∃ t, Matches G t := by
  have pos := Nat.card_pos (α := G)
  by_cases a : Nat.card G = 4
  · rcases Four.four a with c|v
    · exact ⟨.inl 3, c⟩
    · exact ⟨.inr false, v⟩
  by_cases b : Nat.card G = 6
  · rcases SixLargest.six b with c|s
    · exact ⟨.inl 5, c⟩
    · exact ⟨.inr true, s⟩
  have cyc : IsCyclic G := by
    by_cases one : Nat.card G = 1
    · exact isCyclic_of_orderOf_eq_card (1 : G) (by rw [orderOf_one, one])
    have pr : (Nat.card G).Prime := by
      interval_cases n : Nat.card G <;> first | decide | omega
    have nt : Nontrivial G := by
      by_contra! sub
      have : Nat.card G = 1 := Nat.card_eq_one_iff_unique.mpr ⟨sub, inferInstance⟩
      omega
    obtain ⟨g,hg⟩ := exists_ne (1 : G)
    exact isCyclic_of_orderOf_eq_card g ((pr.eq_one_or_self_of_dvd _ (orderOf_dvd_natCard g)).resolve_left
      (mt orderOf_eq_one_iff.mp hg))
  refine ⟨.inl ⟨Nat.card G - 1, by omega⟩, ?_⟩
  change Nonempty (G ≃* Cy (Nat.card G - 1 + 1))
  rw [Nat.sub_add_cancel pos]
  exact ⟨(zmodCyclicMulEquiv cyc).symm⟩

theorem certificate :
    Nat.card Tag = 9 ∧
    (∀ t, ∃ H : Type, ∃ _ : Group H, Matches H t ∧ Nat.card H = size t) ∧
    (∀ (H : Type*) [Group H] [Finite H], Nat.card H ≤ 7 → ∃! t, Matches H t) ∧
    (∀ (H : Type*) [Group H] (t : Tag), Matches H t → (Abelian H ↔ t ≠ .inr true)) ∧
    (∀ (H : Type*) [Group H] [Finite H], ¬ Abelian H → 6 ≤ Nat.card H) ∧
    ¬ Abelian S ∧ Nat.card S = 6 ∧ Nonempty (S ≃* DihedralGroup 3) := by
  refine ⟨by rw [Nat.card_eq_fintype_card]; decide, occurs, ?_, fun _ _ _ h => (invariants h).2,
    ?_, noncomm, cardS, ⟨s3Dihedral⟩⟩
  · intro H _ _ h
    obtain ⟨t,ht⟩ := covers h
    exact ⟨t,ht,fun _ k => uniqueTag k ht⟩
  · intro H _ _ na
    by_contra! h
    obtain ⟨t,ht⟩ := covers (G := H) (by omega)
    have et := not_not.mp (mt (invariants ht).2.mpr na)
    subst t
    have : Nat.card H = 6 := (invariants ht).1
    omega
end Arche.Lessons.Astra.ClassificationOrdersUpTo1.Assembly
