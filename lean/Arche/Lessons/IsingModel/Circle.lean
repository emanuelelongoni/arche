import Arche.Lessons.IsingModel.Expansion
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Group.Fin.Basic

/-!
The circle with `m + 3` points, and step 4 of `prob.ising.one-dimension.proof`: the correlations
without field, by the expansion in hyperbolic tangents. The points are `Fin (m + 3)`, and the
neighbours of `x` are `x + 1` and `x - 1`, where `+` is cyclic.
-/

noncomputable section
namespace Arche.Lessons.IsingModel.Circle
open Finset Arche.Lessons.IsingModel.Expansion

variable {m : ℕ}

/-- The couplings of the circle. -/
def ring (m : ℕ) (K : ℝ) (x y : Fin (m + 3)) : ℝ := if y = x + 1 ∨ x = y + 1 then K else 0

/-- The model on the circle: coupling `K` between neighbours, field `h` at each point. -/
def J (m : ℕ) (K h : ℝ) : Finset (Fin (m + 3)) → ℝ := ising (ring m K) (fun _ => h)

lemma ring_symm (K : ℝ) (x y : Fin (m + 3)) : ring m K x y = ring m K y x := by
  simp only [ring, or_comm]

lemma one_ne : (1 : Fin (m + 3)) ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp at this

lemma two_ne : (1 : Fin (m + 3)) + 1 ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (by omega)] at this
  simp at this

lemma next_ne (x : Fin (m + 3)) : x ≠ x + 1 := fun h => one_ne (left_eq_add.mp h)

/-- The connection from `x` to `x + 1`. -/
def edge (x : Fin (m + 3)) : Finset (Fin (m + 3)) := {x, x + 1}

lemma mem_edge {v x : Fin (m + 3)} : v ∈ edge x ↔ x = v ∨ x = v - 1 := by
  rw [edge, mem_insert, mem_singleton, eq_sub_iff_add_eq, eq_comm, @eq_comm _ v (x + 1)]

lemma edge_inj : Function.Injective (edge (m := m)) := by
  intro x y h
  have a : x ∈ edge y := h ▸ mem_insert_self _ _
  have b : x + 1 ∈ edge y := h ▸ mem_insert_of_mem (mem_singleton_self _)
  rw [mem_edge] at a b
  rcases a with a | a
  · exact a.symm
  · rcases b with b | b
    · exfalso
      rw [b, eq_sub_iff_add_eq, add_assoc] at a
      exact two_ne (add_eq_left.mp a)
    · rw [b, add_sub_cancel_right]

lemma coupling_edge (K : ℝ) (x : Fin (m + 3)) : J m K 0 (edge x) = K := by
  rw [J, edge, ising_pair (ring_symm K) _ (next_ne x)]; simp [ring]

lemma coupling_other (K : ℝ) (e : Finset (Fin (m + 3))) (he : e ∈ pairs (Fin (m + 3)))
    (no : ∀ x, edge x ≠ e) : J m K 0 e = 0 := by
  obtain ⟨x, y, ne, rfl⟩ := card_eq_two.mp (mem_pairs.mp he)
  rw [J, ising_pair (ring_symm K) _ ne, ring, ite_eq_right]
  rintro (h | h)
  · exact no x (by rw [edge, h])
  · exact no y (by rw [edge, h, pair_comm])

/-- A point is odd for a set of connections if it lies in exactly one of its two connections. -/
lemma odd_edges (S : Finset (Fin (m + 3))) (v : Fin (m + 3)) :
    v ∈ odd (S.image edge) ↔ ¬ (v ∈ S ↔ v - 1 ∈ S) := by
  have ne : v ≠ v - 1 := by
    intro h; rw [eq_sub_iff_add_eq] at h; exact next_ne v h.symm
  have c : #{e ∈ S.image edge | v ∈ e} = #(({v, v - 1} : Finset (Fin (m + 3))).filter (· ∈ S)) := by
    rw [filter_image, card_image_of_injective _ edge_inj]
    congr 1
    ext x
    simp only [mem_filter, mem_edge, mem_insert, mem_singleton]
    tauto
  rw [mem_odd, c, filter_insert, filter_singleton]
  by_cases a : v ∈ S <;> by_cases b : v - 1 ∈ S <;> simp [a, b, ne]

/-- Without odd points a set of connections is empty or contains all connections. -/
lemma all_or_none (S : Finset (Fin (m + 3))) (h : ∀ v, v ∈ S ↔ v - 1 ∈ S) : S = ∅ ∨ S = univ := by
  have step (v : Fin (m + 3)) : v ∈ S ↔ (0 : Fin (m + 3)) ∈ S := by
    induction v using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [h, ← ih, ← Fin.coeSucc_eq_succ, add_sub_cancel_right]
  by_cases z : (0 : Fin (m + 3)) ∈ S
  · right; ext v; simp [step v, z]
  · left; ext v; simp [step v, z]

lemma pred_mem {i j v : Fin (m + 3)} : v - 1 ∈ Ico i j ↔ i < v ∧ v ≤ j := by
  rw [mem_Ico, Fin.le_def, Fin.lt_def, Fin.lt_def, Fin.le_def, Fin.coe_sub_one]
  have := j.isLt
  split_ifs with h
  · subst h; simp; omega
  · have : 0 < v.val := Nat.pos_of_ne_zero fun e => h (Fin.ext e)
    omega

/-- The arc from `i` to `j` has the odd points `i` and `j`. -/
lemma arc_odd {i j : Fin (m + 3)} (ij : i < j) (v : Fin (m + 3)) :
    ¬ (v ∈ Ico i j ↔ v - 1 ∈ Ico i j) ↔ v = i ∨ v = j := by
  rw [pred_mem, mem_Ico]
  simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at *
  omega

/-- If exactly `i` and `j` are odd, the set is one of the two arcs. -/
lemma two_arcs {i j : Fin (m + 3)} (ij : i < j) (S : Finset (Fin (m + 3))) :
    odd (S.image edge) = {i, j} ↔ S = Ico i j ∨ S = (Ico i j)ᶜ := by
  have key : odd (S.image edge) = {i, j} ↔
      ∀ v, (¬ (v ∈ S ↔ v - 1 ∈ S)) ↔ ¬ (v ∈ Ico i j ↔ v - 1 ∈ Ico i j) := by
    rw [Finset.ext_iff]
    refine forall_congr' fun v => ?_
    rw [odd_edges, arc_odd ij, mem_insert, mem_singleton]
  rw [key]
  constructor
  · intro h
    rcases all_or_none (symmDiff S (Ico i j)) (fun v => by
      have := h v
      simp only [mem_symmDiff]; tauto) with e | e
    · exact Or.inl (symmDiff_eq_bot.mp e)
    · right
      ext v
      have : v ∈ symmDiff S (Ico i j) := e ▸ mem_univ v
      rw [mem_symmDiff] at this
      rw [mem_compl]; tauto
  · rintro (rfl | rfl) v
    · rfl
    · simp only [mem_compl]; tauto

/-- Only sets of connections of the circle count. -/
lemma only_edges (K : ℝ) (A : Finset (Fin (m + 3))) :
    ∑ F ∈ (pairs (Fin (m + 3))).powerset with odd F = A, ∏ e ∈ F, Real.tanh (J m K 0 e) =
      ∑ S with odd (S.image edge) = A, Real.tanh K ^ #S := by
  have im (S : Finset (Fin (m + 3))) :
      ∏ e ∈ S.image edge, Real.tanh (J m K 0 e) = Real.tanh K ^ #S := by
    rw [prod_image edge_inj.injOn]; simp [coupling_edge]
  simp_rw [← im]
  rw [← sum_image (s := univ.filter fun S : Finset (Fin (m + 3)) => odd (S.image edge) = A)
    (g := fun S => S.image edge) (f := fun F => ∏ e ∈ F, Real.tanh (J m K 0 e))
    (image_injective edge_inj).injOn]
  symm
  refine sum_subset ?_ ?_
  · intro F hF
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hF
    rw [mem_filter, mem_powerset]
    refine ⟨fun e he => ?_, (mem_filter.mp hS).2⟩
    obtain ⟨x, -, rfl⟩ := mem_image.mp he
    exact mem_pairs.mpr (card_pair (next_ne x))
  · intro F hF no
    rw [mem_filter, mem_powerset] at hF
    obtain ⟨e, he, ne⟩ : ∃ e ∈ F, ∀ x, edge x ≠ e := by
      by_contra all
      push Not at all
      refine no (mem_image.mpr ⟨univ.filter fun x => edge x ∈ F, ?_, ?_⟩)
      · rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        convert hF.2
        ext e; simp only [mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨x, h, rfl⟩; exact h
        · intro h; obtain ⟨x, rfl⟩ := all e h; exact ⟨x, h, rfl⟩
      · ext e; simp only [mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨x, h, rfl⟩; exact h
        · intro h; obtain ⟨x, rfl⟩ := all e h; exact ⟨x, h, rfl⟩
    exact prod_eq_zero he (by rw [coupling_other K e (hF.1 he) ne, Real.tanh_zero])

/-- Step 4: the correlations without field. -/
theorem correlation (K : ℝ) {i j : Fin (m + 3)} (ij : i < j) :
    avg (J m K 0) (fun σ => sp (σ i) * sp (σ j)) =
      (Real.tanh K ^ (j.val - i.val) + Real.tanh K ^ (m + 3 - (j.val - i.val))) /
        (1 + Real.tanh K ^ (m + 3)) := by
  have f : (fun σ : Fin (m + 3) → Bool => sp (σ i) * sp (σ j)) = fun σ => mon σ {i, j} := by
    ext σ; rw [mon_pair σ ij.ne]
  obtain ⟨-, -, quot⟩ := Expansion.certificate (J m K 0) (ising_only _) {i, j}
  rw [f, quot, only_edges, only_edges]
  congr 1
  · have : (univ.filter fun S : Finset (Fin (m + 3)) => odd (S.image edge) = {i, j}) =
        {Ico i j, (Ico i j)ᶜ} := by
      ext S; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, two_arcs ij]
    rw [this, sum_pair (ne_compl_self), card_compl, Fin.card_Ico, Fintype.card_fin]
  · have : (univ.filter fun S : Finset (Fin (m + 3)) => odd (S.image edge) = ∅) = {∅, univ} := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      rw [eq_empty_iff_forall_notMem]
      simp only [odd_edges, not_not]
      refine ⟨all_or_none S, ?_⟩
      rintro (rfl | rfl) v <;> simp
    rw [this, sum_pair (univ_nonempty.ne_empty.symm)]
    simp

end Arche.Lessons.IsingModel.Circle
