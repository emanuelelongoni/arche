import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Powerset

namespace Arche.Lessons.Astra.ClaimsFiniteMemory1.Bring

variable {α σ : Type*} [Fintype σ] (M : DFA α σ)

private theorem pair (x y : σ) (h : ∃ w, M.evalFrom x w = M.evalFrom y w) :
    ∃ w : List α, w.length ≤ (Fintype.card σ).choose 2 ∧
      M.evalFrom x w = M.evalFrom y w := by
  classical
  have hex : ∃ n : ℕ, ∃ w : List α, w.length = n ∧ M.evalFrom x w = M.evalFrom y w := by
    obtain ⟨w, hw⟩ := h
    exact ⟨_, w, rfl, hw⟩
  obtain ⟨w, hw, he⟩ := Nat.find_spec hex
  have shortest (u : List α) (hu : M.evalFrom x u = M.evalFrom y u) :
      w.length ≤ u.length := hw.trans_le (Nat.find_min' hex ⟨u, rfl, hu⟩)
  let q (i : Fin w.length) (s : σ) := M.evalFrom s (w.take i)
  have diff (i : Fin w.length) : q i x ≠ q i y := by
    intro hi
    have := shortest (w.take i) hi
    rw [List.length_take] at this
    omega
  let P (i : Fin w.length) : {s : Finset σ // s.card = 2} :=
    ⟨{q i x, q i y}, by simp [diff i]⟩
  -- If two pairs agree, the suffix from the second visit works at the first.
  have le (i j : Fin w.length) (hij : P i = P j) : j.val ≤ i.val := by
    have same : ({q i x, q i y} : Finset σ) = {q j x, q j y} := congrArg Subtype.val hij
    have reach (s : σ) (hs : s ∈ ({q i x, q i y} : Finset σ)) :
        M.evalFrom s (w.drop j) = M.evalFrom x w := by
      rw [same] at hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> simp [q, ← DFA.evalFrom_of_append, he]
    have bound := shortest (w.take i ++ w.drop j) (by
      rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append]
      exact (reach (q i x) (by simp)).trans (reach (q i y) (by simp)).symm)
    simp only [List.length_append, List.length_take, List.length_drop] at bound
    omega
  have hinj : Function.Injective P := fun i j hije =>
    Fin.ext (le_antisymm (le j i hije.symm) (le i j hije))
  have count := Fintype.card_le_of_injective P hinj
  rw [Fintype.card_fin, Fintype.card_finset_len] at count
  exact ⟨w, count, he⟩

private theorem merge (h : ∀ x y, ∃ w, M.evalFrom x w = M.evalFrom y w)
    (k : ℕ) (s : Finset σ) (hs : s.card ≤ k + 1) :
    ∃ w : List α, w.length ≤ k * (Fintype.card σ).choose 2 ∧
      ∀ x ∈ s, ∀ y ∈ s, M.evalFrom x w = M.evalFrom y w := by
  classical
  by_cases ht : 1 < s.card
  · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp ht
    obtain ⟨w, hw, he⟩ := pair M x y (h x y)
    let f (z : σ) := M.evalFrom z w
    have shrink : (s.image f).card < s.card := by
      apply lt_of_le_of_ne Finset.card_image_le
      exact fun heq => hxy (Finset.card_image_iff.mp heq hx hy he)
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨u, hu, hall⟩ := merge h k (s.image f) (by omega)
      refine ⟨w ++ u, ?_, ?_⟩
      · rw [List.length_append, Nat.succ_mul, Nat.add_comm]
        exact Nat.add_le_add hu hw
      intro i hi j hj
      rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append]
      exact hall (f i) (Finset.mem_image_of_mem f hi) (f j) (Finset.mem_image_of_mem f hj)
  · refine ⟨[], Nat.zero_le _, fun x hx y hy => ?_⟩
    exact Finset.card_le_one.mp (le_of_not_gt ht) x hx y hy
termination_by k

theorem certificate (h : ∀ x y, ∃ w, M.evalFrom x w = M.evalFrom y w) :
    ∃ w : List α, w.length ≤ (Fintype.card σ - 1) *
      (Fintype.card σ * (Fintype.card σ - 1) / 2) ∧
      ∃ z, ∀ x, M.evalFrom x w = z := by
  obtain ⟨w, hw, hall⟩ := merge M h (Fintype.card σ - 1) Finset.univ
    (by rw [Finset.card_univ]; omega)
  rw [Nat.choose_two_right] at hw
  exact ⟨w, hw, M.evalFrom M.start w, fun x =>
    hall x (Finset.mem_univ _) M.start (Finset.mem_univ _)⟩

end Arche.Lessons.Astra.ClaimsFiniteMemory1.Bring
