import Mathlib

open SimpleGraph

noncomputable section
namespace Arche.Lessons.Astra.ClaimsArrowsFirst1.Stars
set_option autoImplicit false

variable {X Y : Type*}

abbrev rays (k : ℕ) := starGraph (none : Option (Fin k))

/-- The centre chooses a vertex and each ray independently chooses its neighbour. -/
def choices (G : SimpleGraph X) (k : ℕ) :
    (rays k →g G) ≃ Σ x : X, Fin k → G.neighborSet x where
  toFun f := ⟨f none,fun i => ⟨f (some i), f.map_adj (starGraph_center_adj (by simp))⟩⟩
  invFun z := {
    toFun := fun a => a.elim z.1 (fun i => (z.2 i).val)
    map_rel' := by
      rintro (_|i) (_|j) h
      · exact False.elim (h.ne rfl)
      · exact (z.2 j).property
      · exact Adj.symm (z.2 i).property
      · simp [rays] at h }
  left_inv f := RelHom.ext fun a => by cases a <;> rfl
  right_inv := by rintro ⟨x,g⟩; rfl

lemma count [Fintype X] (G : SimpleGraph X) [G.LocallyFinite] (k : ℕ) :
    Nat.card (rays k →g G) = ∑ x, G.degree x ^ k := by
  rw [Nat.card_congr (choices G k),Nat.card_sigma]
  simp only [Fintype.card_fun,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,Fintype.card_fin]

section
variable [Fintype X] [Fintype Y] (a : X → ℕ) (b : Y → ℕ)

/-- Insert a factor (x-d) by taking a difference of two moment identities. -/
lemma weighted (h : ∀ k : ℕ, ∑ x, a x ^ k = ∑ y, b y ^ k)
    (s : Finset ℕ) (k : ℕ) :
    (∑ x, (a x : ℤ)^k * ∏ d ∈ s, ((a x : ℤ)-d)) =
      ∑ y, (b y : ℤ)^k * ∏ d ∈ s, ((b y : ℤ)-d) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty,mul_one]
    exact_mod_cast h k
  | @insert d s hd ih =>
    have step (z : ℤ) : z^k * (∏ i ∈ insert d s, (z-i)) =
        z^(k+1) * (∏ i ∈ s, (z-i)) - d * (z^k * (∏ i ∈ s, (z-i))) := by
      rw [Finset.prod_insert hd]
      ring
    simp only [step, Finset.sum_sub_distrib, ← Finset.mul_sum, ih]


lemma isolate (s : Finset ℕ) (d : ℕ) (ha : ∀ x, a x ∈ s) :
    (∑ x, ∏ i ∈ s.erase d, ((a x : ℤ)-i)) =
      (Nat.card {x // a x = d} : ℤ) * ∏ i ∈ s.erase d, ((d : ℤ)-i) := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,← Finset.sum_boole,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases e : a x = d
  · simp [e]
  · rw [ite_eq_right e,zero_mul]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨e,ha x⟩) (sub_self _)

lemma moments (h : ∀ k : ℕ, ∑ x, a x ^ k = ∑ y, b y ^ k) (d : ℕ) :
    Nat.card {x // a x = d} = Nat.card {y // b y = d} := by
  let s := Finset.univ.image a ∪ Finset.univ.image b
  have ha (x) : a x ∈ s := Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ _))
  have hb (y) : b y ∈ s := Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ _))
  have he := weighted a b h (s.erase d) 0
  simp only [pow_zero,one_mul] at he
  rw [isolate a s d ha,isolate b s d hb] at he
  have hn : (∏ i ∈ s.erase d, ((d:ℤ)-i)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr ?_
    exact_mod_cast (Finset.mem_erase.mp hi).1.symm
  exact_mod_cast mul_right_cancel₀ hn he

end

theorem stars [Fintype X] [Fintype Y] (G : SimpleGraph X) (H : SimpleGraph Y)
    [G.LocallyFinite] [H.LocallyFinite]
    (h : ∀ k : ℕ, Nat.card (rays k →g G) = Nat.card (rays k →g H)) (d : ℕ) :
    Nat.card {x // G.degree x = d} = Nat.card {y // H.degree y = d} := by
  apply moments _ _ _ d
  intro k
  rw [← count,← count,h]

end Arche.Lessons.Astra.ClaimsArrowsFirst1.Stars
