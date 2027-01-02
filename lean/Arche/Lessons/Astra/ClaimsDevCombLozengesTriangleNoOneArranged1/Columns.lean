import Arche.Lessons.Tilings.Lozenges

open Arche.Lessons.Tilings.Lozenges Arche.Lessons.Tilings.Lozenges.Tri

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1.Columns

noncomputable section

open Classical

def segments (n t : ℕ) : Finset ℤ :=
  Finset.Ico (max 0 ((t : ℤ) - n)) (min (2 * (n : ℤ)) ((t : ℤ) + n))

def short_diagonals (n t : ℕ) (T : Finset (Finset Tri)) : Finset ℤ :=
  (segments n t).filter fun z => lozB ((t : ℤ) - n) (z - t + n) ∈ T

private theorem slot_iff (n t : ℕ) (ht : t < 2 * n) (z : ℤ) :
    z ∈ segments n t ↔ Inside n n n (up ((t : ℤ) - n) (z - t + n)) := by
  rw [segments, Finset.mem_Ico, inside_up]
  omega

private theorem slots_card (n t : ℕ) (ht : t < 2 * n) :
    (segments n t).card = n + min t (2 * n - t) := by
  rw [segments, Int.card_Ico]
  omega

def walker_positions (n t : ℕ) (T : Finset (Finset Tri)) : Finset ℤ :=
  Finset.univ.image fun i : Fin n => (t : ℤ) + sb n T i.val t

private theorem walker_mem (n t : ℕ) (hn : 0 < n) (ht : t < 2 * n)
    (T : Finset (Finset Tri)) (h : IsTiling n n n T) (z : ℤ) :
    z ∈ walker_positions n t T ↔
      lozC ((t : ℤ) - n) (z - t + n) ∈ T ∨ lozA ((t : ℤ) - n) (z - t + n) ∈ T := by
  have H := h.stripsB hn
  have e₁ : -(n : ℤ) + (t : ℤ) = (t : ℤ) - n := by ring
  have e₂ : (n : ℤ) + (z - t) = z - t + n := by ring
  constructor
  · intro hm
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp hm
    have e : sb n T i.val t = z - t := by omega
    have hh := H.goes_on i.isLt t (by omega)
    change lozC (-(n : ℤ) + t) ((n : ℤ) + sb n T i.val t) ∈ T ∨
      lozA (-(n : ℤ) + t) ((n : ℤ) + sb n T i.val t) ∈ T at hh
    rwa [e, e₁, e₂] at hh
  · intro hm
    have hh : lozC (-(n : ℤ) + t) ((n : ℤ) + (z - t)) ∈ T ∨
        lozA (-(n : ℤ) + t) ((n : ℤ) + (z - t)) ∈ T := by rwa [e₁, e₂]
    obtain ⟨i, hi, he⟩ := H.reached t (by omega) (z - t) hh
    change sb n T i t = z - t at he
    exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, by rw [he]; ring⟩

private theorem walker_card (n t : ℕ) (hn : 0 < n) (ht : t < 2 * n)
    (T : Finset (Finset Tri)) (h : IsTiling n n n T) :
    (walker_positions n t T).card = n := by
  have H := h.stripsB hn
  have inj : Function.Injective (fun i : Fin n => (t : ℤ) + sb n T i.val t) := by
    intro i j hij
    apply Fin.ext
    apply H.apart i.isLt j.isLt t (by omega)
    exact add_left_cancel hij
  rw [walker_positions, Finset.card_image_of_injective _ inj]
  simp

theorem fixed_numbers (n : ℕ) (hn : 0 < n) (T : Finset (Finset Tri)) (h : IsTiling n n n T) :
    (∀ t : ℕ, 0 < t → t < 2 * n → (short_diagonals n t T).card = min t (2 * n - t)) ∧
    (T.filter (Kind eb)).card = n ^ 2 := by
  refine ⟨?_, ?_⟩
  · intro t _ ht
    have sub : walker_positions n t T ⊆ segments n t := by
      intro z hz
      have hm := (walker_mem n t hn ht T h z).mp hz
      apply (slot_iff n t ht z).mpr
      exact hm.elim (fun hc => ((h.facts _ _).2.2.1 hc).1) (fun ha => ((h.facts _ _).1 ha).1)
    have eq : short_diagonals n t T = segments n t \ walker_positions n t T := by
      ext z
      simp only [short_diagonals, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hz, hb⟩
        refine ⟨hz, fun hw => ?_⟩
        rcases (walker_mem n t hn ht T h z).mp hw with hc | ha
        · exact (h.facts _ _).2.2.2.2.2.1 ⟨hb, hc⟩
        · exact (h.facts _ _).2.2.2.1 ⟨ha, hb⟩
      · rintro ⟨hz, hw⟩
        have hno : ¬ (lozC ((t : ℤ) - n) (z - t + n) ∈ T ∨
            lozA ((t : ℤ) - n) (z - t + n) ∈ T) := fun hw' =>
          hw ((walker_mem n t hn ht T h z).mpr hw')
        have ha := h.at_up ((slot_iff n t ht z).mp hz)
        exact ⟨hz, by tauto⟩
    rw [eq, Finset.card_sdiff_of_subset sub, slots_card n t ht, walker_card n t hn ht T h]
    omega
  · simpa [pow_two] using (Arche.Lessons.Tilings.Lozenges.certificate n n n hn hn hn T h).2.2

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1.Columns
