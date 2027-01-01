import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopLimitsPushoutFactorTwoClimbers1.Trails

open scoped Classical
variable {V E : Type*}

noncomputable def degree (inc : V → E → Prop) (A : Finset E) (v : V) : ℕ :=
  (A.filter (inc v)).card

/-- Index a walk by its current end and the set of edges already used. -/
inductive Trail (inc : V → E → Prop) (A : Finset E) (a : V) : V → Finset E → Prop
  | empty : Trail inc A a a ∅
  | step {x y : V} {U : Finset E} {e : E} (tail : Trail inc A a x U)
      (he : e ∈ A) (fresh : e ∉ U) (ne : x ≠ y) (ix : inc x e) (iy : inc y e) :
      Trail inc A a y (insert e U)

variable {inc : V → E → Prop} {A : Finset E} {a b x : V} {U : Finset E}

lemma Trail.subset (t : Trail inc A a x U) : U ⊆ A := by
  induction t with
  | empty => exact Finset.empty_subset _
  | step _ he _ _ _ _ ih => exact Finset.insert_subset he ih

/-- Every visit is paired with a departure, except for the two marked ends. -/
lemma Trail.parity (t : Trail inc A a x U)
    (ends : ∀ e ∈ A, ∃ x y, x ≠ y ∧ ∀ z, inc z e ↔ z = x ∨ z = y) (z : V) :
    (degree inc U z + (if z = a then 1 else 0) + (if z = x then 1 else 0)) % 2 = 0 := by
  induction t with
  | empty => simp [degree]; split <;> decide
  | @step x y U e _ he fresh ne ix iy ih =>
    have hz : inc z e ↔ z = x ∨ z = y := by
      obtain ⟨u,v,_,q⟩ := ends e he
      rw [q] at ix iy ⊢
      rcases ix with rfl | rfl <;> rcases iy with rfl | rfl <;> first | contradiction | tauto
    have h : degree inc (insert e U) z =
        degree inc U z + (if z = x ∨ z = y then 1 else 0) := by
      unfold degree
      rw [Finset.filter_insert]
      by_cases h : inc z e
      · rw [ite_eq_left h, ite_eq_left (hz.mp h), Finset.card_insert_of_notMem]
        exact fun he => fresh (Finset.mem_filter.mp he).1
      · rw [ite_eq_right h, ite_eq_right (mt hz.mpr h), add_zero]
    rw [h]
    by_cases hx : z = x
    · have hy : z ≠ y := hx ▸ ne
      rw [ite_eq_left hx] at ih
      rw [ite_eq_left (.inl hx), ite_eq_right hy]
      omega
    · rw [ite_eq_right hx] at ih
      by_cases hy : z = y
      · rw [ite_eq_left (.inr hy), ite_eq_left hy]
        omega
      · rw [ite_eq_right (not_or.mpr ⟨hx,hy⟩), ite_eq_right hy]
        omega

theorem maximal (_ab : a ≠ b) (da : degree inc A a = 1) (_db : degree inc A b = 1)
    (ev : ∀ z, z ≠ a → z ≠ b → Even (degree inc A z))
    (ends : ∀ e ∈ A, ∃ x y, x ≠ y ∧ ∀ z, inc z e ↔ z = x ∨ z = y)
    (t : Trail inc A a x U)
    (stuck : ∀ e ∈ A, e ∉ U → ∀ w, w ≠ x → inc x e → ¬ inc w e) : x = b := by
  have full : A.filter (inc x) = U.filter (inc x) := by
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he,hi⟩
      obtain ⟨u,v,ne,q⟩ := ends e he
      refine ⟨?_,hi⟩
      by_contra hn
      rcases (q x).mp hi with rfl | rfl
      · exact stuck e he hn v ne.symm hi ((q v).mpr (.inr rfl))
      · exact stuck e he hn u ne hi ((q u).mpr (.inl rfl))
    · exact fun h => ⟨t.subset h.1,h.2⟩
  have p := t.parity ends x
  rw [show degree inc U x = degree inc A x from congrArg Finset.card full.symm,
      ite_eq_left rfl] at p
  by_cases ha : x = a
  · rw [ite_eq_left ha, ha, da] at p
    contradiction
  · rw [ite_eq_right ha] at p
    by_contra hb
    obtain ⟨k,hk⟩ := ev x ha hb
    omega

end Arche.Lessons.Astra.ClaimsDevTopLimitsPushoutFactorTwoClimbers1.Trails
