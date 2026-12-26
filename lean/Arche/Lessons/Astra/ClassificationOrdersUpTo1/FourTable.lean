import Arche.Lessons.Astra.ClassificationOrdersUpTo1.Four
namespace Arche.Lessons.Astra.ClassificationOrdersUpTo1.FourTable
open Arche.Lessons.Astra.ClassificationOrdersUpTo1.Four
noncomputable section

variable {G : Type*} [Group G] {a b c : G}

lemma fourth (h : Nat.card G = 4) (ha : a ≠ 1) (hb : b ≠ 1) (ab : a ≠ b) :
    ∃ c : G, c ≠ 1 ∧ a ≠ c ∧ b ≠ c := by
  classical
  have := Nat.finite_of_card_ne_zero (show Nat.card G ≠ 0 by omega)
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at h
  by_contra! no
  have eq : ({a,b,1} : Finset G) = Finset.univ := by
    ext x
    simp
    by_cases hx : x = 1
    · exact Or.inr (Or.inr hx)
    by_cases ax : a = x
    · exact Or.inl ax.symm
    exact Or.inr (Or.inl (no x hx ax).symm)
  have := congrArg Finset.card eq
  simp [ha,hb,ab,h] at this

/-- The row of a, after renaming its square b. -/
lemma longRow (h : Nat.card G = 4) (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (aa : a*a = b) :
    a*c = 1 ∧ a*b = c := by
  have all := cover h ha hb hc ab ac bc
  have p : a*c = 1 := by
    rcases all (a*c) with e|e|e|e
    · exact e
    · exact (hc (mul_eq_left.mp e)).elim
    · exact (ac (mul_left_cancel (aa.trans e.symm))).elim
    · exact (ha (mul_eq_right.mp e)).elim
  refine ⟨p,?_⟩
  rcases all (a*b) with e|e|e|e
  · exact (bc (mul_left_cancel (e.trans p.symm))).elim
  · exact (hb (mul_eq_left.mp e)).elim
  · exact (ha (mul_eq_right.mp e)).elim
  · exact e

lemma nonsquare (h : Nat.card G = 4) (hs : a*a ≠ 1) : Nonempty (G ≃* C) := by
  have ha : a ≠ 1 := fun e => hs (by rw [e,one_mul])
  have ab : a ≠ a*a := fun e => ha (mul_eq_left.mp e.symm)
  obtain ⟨c,hc,ac,bc⟩ := fourth h ha hs ab
  obtain ⟨p,q⟩ := longRow h ha hs hc ab ac bc rfl
  have cube : a^3 = c := by rw [pow_succ',sq,q]
  have fourthPow : a^4 = 1 := by rw [pow_succ',cube,p]
  refine cyclic h a ((orderOf_eq_iff (by decide : 0 < 4)).mpr ⟨fourthPow,?_⟩)
  intro k hk hk'
  interval_cases k
  · rwa [pow_one]
  · rwa [sq]
  · rwa [cube]

/-- Row and column cancellation force the third nonidentity entry. -/
lemma third (all : ∀ x : G, x = 1 ∨ x = a ∨ x = b ∨ x = c)
    (ha : a ≠ 1) (hb : b ≠ 1) (ab : a ≠ b) (aa : a*a = 1) : a*b = c := by
  rcases all (a*b) with e|e|e|e
  · exact (ab (mul_left_cancel (aa.trans e.symm))).elim
  · exact (hb (mul_eq_left.mp e)).elim
  · exact (ha (mul_eq_right.mp e)).elim
  · exact e

lemma shortRows (h : Nat.card G = 4) (s : ∀ x : G, x*x = 1) : Nonempty (G ≃* V) := by
  obtain ⟨a,b,ha,hb,ab⟩ := pair h
  obtain ⟨c,hc,ac,bc⟩ := fourth h ha hb ab
  have all := cover h ha hb hc ab ac bc
  refine klein h (a := a) (b := b) (c := c) ⟨all,s _,s _,s _,third all ha hb ab (s a),
    third ?_ hb ha ab.symm (s b), third ?_ ha hc ac (s a), third ?_ hc ha ac.symm (s c),
    third ?_ hb hc bc (s b), third ?_ hc hb bc.symm (s c)⟩ <;>
      intro x <;> specialize all x <;> tauto

theorem certificate (h : Nat.card G = 4) : Classification G := by
  apply finish
  by_cases s : ∀ x : G, x*x = 1
  · exact Or.inr (shortRows h s)
  · obtain ⟨x,hx⟩ := not_forall.mp s
    exact Or.inl (nonsquare h hx)

end
end Arche.Lessons.Astra.ClassificationOrdersUpTo1.FourTable
