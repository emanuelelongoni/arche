import Arche.Lessons.SurfaceWords.CornerCount
import Arche.Lessons.SurfaceWords.NormalForm

/-! top.surfaces.classification.proof, Step 3, and the whole statement: the surfaces `S₀, S₁, …, N₁, N₂, …`
have the characteristics `2 - 2g` and `2 - k` and are pairwise not homeomorphic. -/

open Set Topology unitInterval MulOpposite
open Arche.Lessons.SurfaceWords.VanKampen
open Arche.Lessons.SurfaceWords.Words Arche.Lessons.SurfaceWords.Words.Gluing
open Arche.Lessons.SurfaceWords.WordGroup Arche.Lessons.SurfaceWords.Classification
open Arche.Lessons.SurfaceWords.Homology Arche.Lessons.SurfaceWords.CornerCount
open Arche.Lessons.SurfaceWords.NormalForm
namespace Arche.Lessons.SurfaceWords.SurfaceList
noncomputable section

lemma chi_eq {α : Type*} [DecidableEq α] {W : Word α} (hW : IsWord W) {v n : ℕ} (hv : V W = v)
    (hn : W.length = 2 * n) : chi W = v - n + 1 := by
  have := length_eq hW
  have : E W = n := by omega
  rw [chi, hv, this]

/-! ### The words of the list -/

lemma handles_succ (g : ℕ) : handles (g + 1) = handles g ++
    [(2 * g, true), (2 * g + 1, true), (2 * g, false), (2 * g + 1, false)] := by
  simp [handles, List.range_succ]
lemma crosscaps_succ (k : ℕ) : crosscaps (k + 1) = crosscaps k ++ [(k, true), (k, true)] := by
  simp [crosscaps, List.range_succ]
lemma handles_length (g : ℕ) : (handles g).length = 2 * (2 * g) := by
  induction g with
  | zero => rfl
  | succ g ih => rw [handles_succ, List.length_append, ih]; simp; ring
lemma crosscaps_length (k : ℕ) : (crosscaps k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ g ih => rw [crosscaps_succ, List.length_append, ih]; simp; ring

lemma mem_handles {g : ℕ} {x : ℕ × Bool} : x ∈ handles g ↔ x.1 < 2 * g := by
  obtain ⟨a, b⟩ := x
  induction g with
  | zero => simp [handles]
  | succ g ih => rw [handles_succ, List.mem_append, ih]; cases b <;> simp <;> omega
lemma mem_crosscaps {k : ℕ} {x : ℕ × Bool} : x ∈ crosscaps k ↔ x.1 < k ∧ x.2 = true := by
  obtain ⟨a, b⟩ := x
  induction k with
  | zero => simp [crosscaps]
  | succ g ih => rw [crosscaps_succ, List.mem_append, ih]; cases b <;> simp; omega

lemma count_handles (g a : ℕ) : (names (handles g)).count a = if a < 2 * g then 2 else 0 := by
  induction g with
  | zero => simp [handles]
  | succ g ih =>
    rw [handles_succ, names, List.map_append, List.count_append]
    change (names (handles g)).count a + _ = _
    rw [ih]
    simp only [List.map_cons, List.map_nil, List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega
lemma count_crosscaps (k a : ℕ) : (names (crosscaps k)).count a = if a < k then 2 else 0 := by
  induction k with
  | zero => simp [crosscaps]
  | succ k ih =>
    rw [crosscaps_succ, names, List.map_append, List.count_append]
    change (names (crosscaps k)).count a + _ = _
    rw [ih]
    simp only [List.map_cons, List.map_nil, List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega

lemma isWord_handles {g : ℕ} (hg : 1 ≤ g) : IsWord (handles g) := by
  refine ⟨fun h => ?_, fun a ha => ?_⟩
  · have := handles_length g; rw [h] at this; simp at this; omega
  · have := List.count_pos_iff.mpr ha
    rw [count_handles] at this ⊢
    split_ifs at this ⊢ <;> omega
lemma isWord_crosscaps {k : ℕ} (hk : 1 ≤ k) : IsWord (crosscaps k) := by
  refine ⟨fun h => ?_, fun a ha => ?_⟩
  · have := crosscaps_length k; rw [h] at this; simp at this; omega
  · have := List.count_pos_iff.mpr ha
    rw [count_crosscaps] at this ⊢
    split_ifs at this ⊢ <;> omega
lemma isWord_sphere : IsWord sphere := by unfold IsWord sphere; decide

lemma get_handles {g i r : ℕ} (hi : i < g) (hr : r < 4) : (handles g)[4 * i + r]? =
    ([(2 * i, true), (2 * i + 1, true), (2 * i, false), (2 * i + 1, false)] : Word ℕ)[r]? := by
  induction g with
  | zero => omega
  | succ g ih =>
    have l := handles_length g
    rw [handles_succ, List.getElem?_append]
    rcases Nat.lt_or_ge i g with h | h
    · rw [ite_eq_left (by omega), ih h]
    · obtain rfl : i = g := by omega
      rw [ite_eq_right (by omega), l]
      congr 1; omega
lemma get_crosscaps {k i r : ℕ} (hi : i < k) (hr : r < 2) :
    (crosscaps k)[2 * i + r]? = some (i, true) := by
  induction k with
  | zero => omega
  | succ g ih =>
    have l := crosscaps_length g
    rw [crosscaps_succ, List.getElem?_append]
    rcases Nat.lt_or_ge i g with h | h
    · rw [ite_eq_left (by omega), ih h]
    · obtain rfl : i = g := by omega
      rw [ite_eq_right (by omega), l, show 2 * i + r - 2 * i = r by omega]
      interval_cases r <;> rfl

/-- In the word of `S_g` with `g ≥ 1` all corners are glued to one point. -/
lemma V_handles {g : ℕ} (hg : 1 ≤ g) : V (handles g) = 1 := by
  have block (i) (hi : i < g) : ∀ r ≤ 4, cor (handles g) (4 * i + r) = cor (handles g) (4 * i) := by
    have a := (turn (get_handles hi (r := 0) (by omega)) (get_handles hi (r := 2) (by omega))).2 (by decide)
    have b := (turn (get_handles hi (r := 1) (by omega)) (get_handles hi (r := 3) (by omega))).2 (by decide)
    simp only [add_assoc, Nat.reduceAdd, add_zero] at a b
    have h3 := a.1.symm
    have h2 := b.2.trans h3
    have h1 := a.2.trans h2
    have h4 := b.1.symm.trans h1
    intro r hr
    interval_cases r
    exacts [rfl, h1, h2, h3, h4]
  have start (i) (hi : i ≤ g) : cor (handles g) (4 * i) = cor (handles g) 0 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (block i hi 4 le_rfl).trans (ih (by omega))
  refine V_one (isWord_handles hg).1 fun i hi => ?_
  have l := handles_length g
  rw [← Nat.div_add_mod i 4]
  exact (block (i / 4) (by omega) _ (by omega)).trans (start _ (by omega))

/-- In the word of `N_k` with `k ≥ 1` all corners are glued to one point. -/
lemma V_crosscaps {k : ℕ} (hk : 1 ≤ k) : V (crosscaps k) = 1 := by
  have block (i) (hi : i < k) := (turn (get_crosscaps hi (r := 0) (by omega))
    (get_crosscaps hi (r := 1) (by omega))).1 rfl
  simp only [add_assoc, Nat.reduceAdd, add_zero] at block
  have start (i) (hi : i ≤ k) : cor (crosscaps k) (2 * i) = cor (crosscaps k) 0 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (block i hi).2.symm.trans ((block i hi).1.symm.trans (ih (by omega)))
  refine V_one (isWord_crosscaps hk).1 fun i hi => ?_
  have l := crosscaps_length k
  rw [← Nat.div_add_mod i 2]
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> rw [h]
  · exact start _ (by omega)
  · exact (block _ (by omega)).1.symm.trans (start _ (by omega))

/-- For `aa⁻¹` there are two classes. -/
lemma V_sphere : V sphere = 2 := by
  refine V_eq (fun a => a) (fun a => a.2) (fun i hi => ⟨⟨i, hi⟩, rfl⟩) fun a b h => ?_
  have : (a : ℕ) % 2 = b % 2 := labels (W := sphere) (fun i => i % 2) rfl (by decide) a.2 b.2 h
  apply Fin.ext
  omega

/-- The characteristic and the exponents for the words of the list. -/
theorem values : (chi sphere = 2 ∧ Both sphere) ∧
    (∀ g ≥ 1, chi (handles g) = 2 - 2 * g ∧ Both (handles g)) ∧
    ∀ k ≥ 1, chi (crosscaps k) = 2 - k ∧ ¬ Both (crosscaps k) := by
  refine ⟨⟨?_, by unfold Both sphere; decide⟩, fun g hg => ⟨?_, ?_⟩, fun k hk => ⟨?_, ?_⟩⟩
  · rw [chi_eq isWord_sphere V_sphere (n := 1) rfl]; norm_num
  · rw [chi_eq (isWord_handles hg) (V_handles hg) (handles_length g)]; push_cast; ring
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    have h := mem_handles.mp hx
    exact ⟨mem_handles.mpr h, mem_handles.mpr h⟩
  · rw [chi_eq (isWord_crosscaps hk) (V_crosscaps hk) (crosscaps_length k)]; push_cast; ring
  · intro h
    have := (h 0 (List.mem_map.mpr ⟨(0, true), mem_crosscaps.mpr ⟨hk, rfl⟩, rfl⟩)).2
    simpa using (mem_crosscaps.mp this).2

/-- The word of `S_g`: `aa⁻¹` for `g = 0`. -/
def S : ℕ → Word ℕ
  | 0 => sphere
  | g + 1 => handles (g + 1)

lemma isWord_S (g : ℕ) : IsWord (S g) := by
  cases g; exacts [isWord_sphere, isWord_handles (by omega)]
lemma values_S (g : ℕ) : chi (S g) = 2 - 2 * g ∧ Both (S g) := by
  cases g
  · exact ⟨values.1.1.trans (by norm_num), values.1.2⟩
  · exact values.2.1 _ (by omega)

/-- top.surfaces.classification.proof. All parts of the statement: (a) the group of `|W|` for words with one
class of corners and the commutator quotient for all words, (b) the characteristic and the property that each
letter occurs with both exponents depend only on the space, (c) the commutator quotients and characteristics of
the surfaces `S_g` and `N_k`, which are pairwise not homeomorphic. -/
theorem classification.{u, v} :
    (∀ (α : Type u) (W : Word α), W ≠ [] → (poly W).OneCorner →
      ∃ l : Letters W → Path (corner' W 0) (corner' W 0),
        (∀ i t, l (letter W i) t = (poly W).pt ((poly W).path i t)) ∧
        ∃ e : (FundamentalGroup (Surface W) (corner' W 0))ᵐᵒᵖ ≃* PresentedGroup {word W},
          ∀ a, e (op (cls (l a))) = PresentedGroup.of a) ∧
    (∀ (α : Type u) [DecidableEq α] (W : Word α), IsWord W → ∀ x : Surface W,
      (Both W → ∃ m : ℕ, (m : ℤ) = 2 - chi W ∧
        Nonempty (Group.Abelianization (FundamentalGroup (Surface W) x) ≃* Multiplicative (Fin m → ℤ))) ∧
      (¬ Both W → ∃ m : ℕ, (m : ℤ) = 1 - chi W ∧
        Nonempty (Group.Abelianization (FundamentalGroup (Surface W) x) ≃*
          Multiplicative ((Fin m → ℤ) × ZMod 2)))) ∧
    (∀ (α : Type u) (β : Type v) [DecidableEq α] [DecidableEq β] (W : Word α) (W' : Word β),
      IsWord W → IsWord W' → (Surface W ≃ₜ Surface W') → chi W = chi W' ∧ (Both W ↔ Both W')) ∧
    ((∀ g, chi (S g) = 2 - 2 * g ∧ Both (S g) ∧ ∀ x : Surface (S g),
        Nonempty (Group.Abelianization (FundamentalGroup _ x) ≃* Multiplicative (Fin (2 * g) → ℤ))) ∧
      (∀ k ≥ 1, chi (crosscaps k) = 2 - k ∧ ¬ Both (crosscaps k) ∧ ∀ x : Surface (crosscaps k),
        Nonempty (Group.Abelianization (FundamentalGroup _ x) ≃*
          Multiplicative ((Fin (k - 1) → ℤ) × ZMod 2))) ∧
      (∀ g g', Nonempty (Surface (S g) ≃ₜ Surface (S g')) → g = g') ∧
      (∀ k ≥ 1, ∀ k' ≥ 1, Nonempty (Surface (crosscaps k) ≃ₜ Surface (crosscaps k')) → k = k') ∧
      ∀ g, ∀ k ≥ 1, IsEmpty (Surface (S g) ≃ₜ Surface (crosscaps k))) := by
  refine ⟨fun α W hW => presentation hW, fun α _ W hW => homology hW,
    fun α β _ _ W W' hW hW' => invariant hW hW', fun g => ⟨(values_S g).1, (values_S g).2, fun x => ?_⟩,
    fun k hk => ⟨(values.2.2 k hk).1, (values.2.2 k hk).2, fun x => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨m, hm, e⟩ := (homology (isWord_S g) x).1 (values_S g).2
    rw [(values_S g).1] at hm
    obtain rfl : m = 2 * g := by omega
    exact e
  · obtain ⟨m, hm, e⟩ := (homology (isWord_crosscaps hk) x).2 (values.2.2 k hk).2
    rw [(values.2.2 k hk).1] at hm
    obtain rfl : m = k - 1 := by omega
    exact e
  · rintro g g' ⟨h⟩
    have := (invariant (isWord_S g) (isWord_S g') h).1
    rw [(values_S g).1, (values_S g').1] at this
    omega
  · rintro k hk k' hk' ⟨h⟩
    have := (invariant (isWord_crosscaps hk) (isWord_crosscaps hk') h).1
    rw [(values.2.2 k hk).1, (values.2.2 k' hk').1] at this
    omega
  · exact fun g k hk => ⟨fun h => (values.2.2 k hk).2
      ((invariant (isWord_S g) (isWord_crosscaps hk) h).2.mp (values_S g).2)⟩

end
end Arche.Lessons.SurfaceWords.SurfaceList
