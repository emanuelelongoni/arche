import Mathlib
namespace Arche.Lessons.Astra.ClaimsRank1.Bridges
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {I J : Type}
def edge (p : I × J) : Sym2 (I ⊕ J) := s(Sum.inl p.1,Sum.inr p.2)
def graph (S : Finset (I × J)) := fromEdgeSet (edge '' (S : Set (I × J)))

def Determines (S : Finset (I × J)) (u : I → ℝ) (v : J → ℝ) :=
  ∀ a : I → ℝ, ∀ b : J → ℝ, (∀ i, a i ≠ 0) → (∀ j, b j ≠ 0) →
    (∀ i j, (i,j) ∈ S → a i * b j = u i * v j) →
    ∀ i j, a i * b j = u i * v j

lemma bridge (S : Finset (I × J)) {i j} (h : (i,j) ∈ S) :
    (graph S).Reachable (.inl i) (.inr j) :=
  Adj.reachable (⟨⟨(i,j),h,rfl⟩,by simp⟩)

lemma along (S : Finset (I × J)) (f : I ⊕ J → ℝ)
    (h : ∀ i j, (i,j) ∈ S → f (.inl i) = f (.inr j)) {x y}
    (r : (graph S).Reachable x y) : f x = f y := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => rfl
  | @cons a b c e _ ih =>
    obtain ⟨⟨⟨i,j⟩,hm,eq⟩,_⟩ := e
    change s(Sum.inl i,Sum.inr j) = s(a,b) at eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (h i j hm).trans ih
    · exact (h i j hm).symm.trans ih

variable [Nonempty I] [Nonempty J]

lemma connected (S : Finset (I × J))
    (h : ∀ i j, (graph S).Reachable (.inl i) (.inr j)) : (graph S).Connected := by
  obtain ⟨r⟩ := ‹Nonempty I›
  obtain ⟨s⟩ := ‹Nonempty J›
  have reach (x) : (graph S).Reachable (.inl r) x := by
    cases x with
    | inl i => exact (h r s).trans (h i s).symm
    | inr j => exact h r j
  exact ⟨fun x y => (reach x).symm.trans (reach y)⟩

lemma criterion (S : Finset (I × J)) (u : I → ℝ) (v : J → ℝ)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) :
    Determines S u v ↔ (graph S).Connected := by
  constructor
  · intro h
    apply connected
    intro i j
    by_contra miss
    let R := (graph S).Reachable (.inl i)
    let a := fun k => if R (.inl k) then 2 * u k else u k
    let b := fun l => if R (.inr l) then v l / 2 else v l
    have ha (k) : a k ≠ 0 := by unfold a; split <;> simp [hu]
    have hb (l) : b l ≠ 0 := by unfold b; split <;> simp [hv]
    have agree (k l) (hk : (k,l) ∈ S) : a k * b l = u k * v l := by
      have e : R (.inl k) ↔ R (.inr l) :=
        ⟨fun h => h.trans (bridge _ hk),fun h => h.trans (bridge _ hk).symm⟩
      unfold a b
      rw [e]
      split <;> ring
    have e := h a b ha hb agree i j
    have hit : R (.inl i) := Reachable.rfl
    simp only [a,b,ite_eq_left hit,ite_eq_right (show ¬ R (.inr j) from miss)] at e
    exact mul_ne_zero (hu i) (hv j) (by linarith)
  · intro h a b _ hb agree i j
    let f : I ⊕ J → ℝ := Sum.elim (fun k => a k / u k) (fun l => v l / b l)
    have eq (k l) (hk : (k,l) ∈ S) : f (.inl k) = f (.inr l) :=
      (div_eq_div_iff (hu k) (hb l)).mpr ((agree k l hk).trans (mul_comm _ _))
    exact ((div_eq_div_iff (hu i) (hb j)).mp (along S f eq (h (Sum.inl i) (Sum.inr j)))).trans
      (mul_comm _ _)

variable [Fintype I] [Fintype J]

lemma enough (r : I) (s : J) :
    ∃ S : Finset (I × J), S.card = Fintype.card I + Fintype.card J - 1 ∧
      (graph S).Connected := by
  let A := ({r} : Finset I) ×ˢ (univ : Finset J)
  let B := (univ : Finset I) ×ˢ ({s} : Finset J)
  refine ⟨A ∪ B,?_,?_⟩
  · have eq : A ∩ B = {(r,s)} := by ext ⟨i,j⟩; simp [A,B,eq_comm]
    have h := card_union_add_card_inter A B
    rw [eq,card_singleton] at h
    simp only [A,B,card_product,card_singleton,card_univ,one_mul,mul_one] at h ⊢
    omega
  apply connected
  intro i j
  exact (bridge _ (show (i,s) ∈ A ∪ B by simp [A,B])).trans
    ((bridge _ (show (r,s) ∈ A ∪ B by simp [A,B])).symm.trans
      (bridge _ (show (r,j) ∈ A ∪ B by simp [A,B])))

theorem certificate (u : I → ℝ) (v : J → ℝ) (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) :
    (∀ S, Determines S u v ↔ (graph S).Connected) ∧
    (∀ S, Determines S u v → Fintype.card I + Fintype.card J - 1 ≤ S.card) ∧
    ∃ S : Finset (I × J), S.card = Fintype.card I + Fintype.card J - 1 ∧ Determines S u v := by
  refine ⟨fun S => criterion S _ _ hu hv,?_,?_⟩
  · intro S h
    have c := ((criterion _ _ _ hu hv).mp h).card_vert_le_card_edgeSet_add_one
    have le : (graph S).edgeSet.ncard ≤ S.card := by
      rw [graph,edgeSet_fromEdgeSet]
      exact (Set.ncard_le_ncard Set.sdiff_subset).trans
        ((Set.ncard_image_le (s := (S : Set (I × J))) (f := edge) (Set.toFinite _)).trans_eq (Set.ncard_coe_finset _))
    rw [Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_sum] at c
    omega
  obtain ⟨S,hs,c⟩ := enough (Classical.arbitrary I) (Classical.arbitrary J)
  exact ⟨S,hs,(criterion _ _ _ hu hv).mpr c⟩

end
end Arche.Lessons.Astra.ClaimsRank1.Bridges
