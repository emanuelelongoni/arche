import Mathlib

namespace Arche.Lessons.Matchings.Regular
open Finset
open scoped Classical
variable {A B : Type*} [Fintype A] [Fintype B] {k : ℕ}

-- The entry w a b counts parallel edges, including zero.
lemma perfect (w : A → B → ℕ) (pos : 0 < k)
    (row : ∀ a, ∑ b, w a b = k) (col : ∀ b, ∑ a, w a b = k) :
    ∃ f : A ≃ B, ∀ a, 0 < w a (f a) := by
  let N := fun a => univ.filter (fun b => 0 < w a b)
  have hall (s : Finset A) : s.card ≤ (s.biUnion N).card := by
    apply le_of_mul_le_mul_right _ pos
    calc
      s.card * k = ∑ a ∈ s, ∑ b, w a b := by simp [row]
      _ = ∑ b, ∑ a ∈ s, w a b := sum_comm
      _ = ∑ b ∈ s.biUnion N, ∑ a ∈ s, w a b := by
        symm
        apply sum_subset (subset_univ _)
        intro b _ outside
        apply sum_eq_zero
        intro a ha
        by_contra ne
        exact outside (mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero ne⟩⟩)
      _ ≤ ∑ b ∈ s.biUnion N, ∑ a, w a b :=
        sum_le_sum fun b _ => sum_le_sum_of_subset (subset_univ _)
      _ = _ := by simp [col]
  obtain ⟨f, inj, mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  have size : Fintype.card A = Fintype.card B := by
    have eq : (∑ a, ∑ b, w a b) = ∑ b, ∑ a, w a b := sum_comm
    simp only [row, col, sum_const, card_univ, smul_eq_mul] at eq
    exact Nat.eq_of_mul_eq_mul_right pos eq
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, size⟩),
    fun a => (mem_filter.mp (mem a)).2⟩

/-- comb.order.regular.proof (a). Each edge multiplicity is exhausted exactly. -/
theorem decompose (w : A → B → ℕ)
    (row : ∀ a, ∑ b, w a b = k) (col : ∀ b, ∑ a, w a b = k) :
    ∃ F : Fin k → A ≃ B, ∀ a b, w a b = ∑ i, if F i a = b then 1 else 0 := by
  induction k generalizing w with
  | zero =>
    refine ⟨Fin.elim0, fun a b => ?_⟩
    have le := single_le_sum (f := w a) (fun _ _ => Nat.zero_le _) (mem_univ b)
    simpa [row] using le
  | succ k ih =>
    obtain ⟨f, edge⟩ := perfect w (Nat.succ_pos k) row col
    let d := fun a b => if f a = b then 1 else 0
    let v := fun a b => w a b - d a b
    have splitEdge (a b) : w a b = d a b + v a b := by
      apply (Nat.add_sub_of_le _).symm
      by_cases e : f a = b
      · subst b
        simp [d]
        exact edge a
      simp [d, e]
    have rows (a) : ∑ b, v a b = k := by
      have eq := row a
      simp_rw [splitEdge a] at eq
      rw [sum_add_distrib] at eq
      have one : ∑ b, d a b = 1 := by simp [d]
      omega
    have cols (b) : ∑ a, v a b = k := by
      have eq := col b
      have repl : ∑ a, w a b = ∑ a, (d a b + v a b) :=
        sum_congr rfl fun a _ => splitEdge a b
      rw [repl, sum_add_distrib] at eq
      have one : ∑ a, d a b = 1 := by
        obtain ⟨a, rfl⟩ := f.surjective b
        simp [d]
      omega
    obtain ⟨F, cover⟩ := ih v rows cols
    refine ⟨Fin.cons f F, fun a b => ?_⟩
    rw [Fin.sum_univ_succ, splitEdge a b, cover]
    simp [d]

variable {r n : ℕ}
lemma missing (u : Fin r → Fin n) (inj : Function.Injective u) :
    (∑ b : Fin n, if ¬ ∃ i, u i = b then 1 else 0 : ℕ) = n - r := by
  have eq : (univ.filter fun b => ¬ ∃ i, u i = b) = univ \ univ.image u := by
    ext b
    simp
  rw [← card_filter, eq, card_sdiff_of_subset (subset_univ _),
    card_image_of_injective _ inj]
  simp

lemma nextRow (x : Fin r → Fin n → Fin n) (lt : r < n)
    (rows : ∀ i, Function.Injective (x i))
    (cols : ∀ j, Function.Injective (fun i => x i j)) :
    ∃ f : Equiv.Perm (Fin n), ∀ j i, x i j ≠ f j := by
  let w := fun j b => if ¬ ∃ i, x i j = b then 1 else 0
  have left (j) : ∑ b, w j b = n - r := missing _ (cols j)
  have right (b) : ∑ j, w j b = n - r := by
    have once (i) := (Finite.surjective_of_injective (rows i)) b
    choose u hu using once
    have inj : Function.Injective u := by
      intro i l eq
      apply cols (u l)
      change x i (u l) = x l (u l)
      rw [← eq, hu, eq, hu]
    have iff' (j) : (∃ i, x i j = b) ↔ ∃ i, u i = j := by
      constructor
      · rintro ⟨i, e⟩
        exact ⟨i, rows i ((hu i).trans e.symm)⟩
      rintro ⟨i, rfl⟩
      exact ⟨i, hu i⟩
    simpa only [w, iff'] using missing u inj
  obtain ⟨f, ok⟩ := perfect w (Nat.sub_pos_of_lt lt) left right
  refine ⟨f, fun j i e => ?_⟩
  have := ok j
  unfold w at this
  split at this
  · exact ‹¬ ∃ i, x i j = f j› ⟨i, e⟩
  omega

/-- comb.order.regular.proof (b). Append new rows until the array is square. -/
theorem latin (x : Fin r → Fin n → Fin n) (le : r ≤ n)
    (rows : ∀ i, Function.Injective (x i))
    (cols : ∀ j, Function.Injective (fun i => x i j)) :
    ∃ y : Fin n → Fin n → Fin n, (∀ i, y (Fin.castLE le i) = x i) ∧
      (∀ i, Function.Injective (y i)) ∧ ∀ j, Function.Injective (fun i => y i j) := by
  induction gap : n - r generalizing r with
  | zero =>
    have : r = n := by omega
    subst r
    exact ⟨x, fun _ => rfl, rows, cols⟩
  | succ d ih =>
    have lt : r < n := by omega
    obtain ⟨f, fresh⟩ := nextRow x lt rows cols
    let z : Fin (r+1) → Fin n → Fin n := Fin.snoc x (⇑f)
    have zr (i) : Function.Injective (z i) := by
      cases i using Fin.lastCases with
      | last => simpa [z] using f.injective
      | cast i => simpa [z] using rows i
    have zc (j) : Function.Injective (fun i => z i j) := by
      intro a b eq
      cases a using Fin.lastCases <;> cases b using Fin.lastCases <;> simp [z] at eq ⊢
      · exact (fresh j _ eq.symm).elim
      · exact (fresh j _ eq).elim
      exact cols j eq
    obtain ⟨y, keep, yr, yc⟩ := ih z lt zr zc (by omega)
    refine ⟨y, fun i => ?_, yr, yc⟩
    exact (keep i.castSucc).trans (Fin.snoc_castSucc _ _ _)

/-- x.comb.order.cards.solution. Select actual cards in the matched intersections. -/
theorem cards {C : Type*} [Fintype C] (pile rank : C → Fin 13)
    (piles : ∀ p, (univ.filter fun c => pile c = p).card = 4)
    (ranks : ∀ b, (univ.filter fun c => rank c = b).card = 4) :
    ∃ pick : Fin 13 → C, (∀ p, pile (pick p) = p) ∧ Function.Bijective (rank ∘ pick) := by
  let w := fun p b => (univ.filter fun c => pile c = p ∧ rank c = b).card
  have left (p) : ∑ b, w p b = 4 := by
    have eq := sum_fiberwise (univ.filter fun c => pile c = p) rank (fun _ => 1 : C → ℕ)
    simpa [w, filter_filter, piles] using eq
  have right (b) : ∑ p, w p b = 4 := by
    have eq := sum_fiberwise (univ.filter fun c => rank c = b) pile (fun _ => 1 : C → ℕ)
    simpa [w, filter_filter, ranks, and_comm] using eq
  obtain ⟨f, edge⟩ := perfect w (by decide : 0 < 4) left right
  have existsCard (p) : ∃ c, pile c = p ∧ rank c = f p := by
    obtain ⟨c, hc⟩ := card_pos.mp (edge p)
    exact ⟨c, (mem_filter.mp hc).2⟩
  choose pick hp hr using existsCard
  exact ⟨pick, hp, by rw [show rank ∘ pick = ⇑f from funext hr]; exact f.bijective⟩

/-- comb.order.regular.proof. Both the multigraph and array conclusions. -/
theorem regular :
    (∀ (w : A → B → ℕ) (d : ℕ), 0 < d → (∀ a, ∑ b, w a b = d) →
      (∀ b, ∑ a, w a b = d) →
      (∃ f : A ≃ B, ∀ a, 0 < w a (f a)) ∧
      (∃ F : Fin d → A ≃ B, ∀ a b, w a b = ∑ i, if F i a = b then 1 else 0)) ∧
    (∀ (m l : ℕ) (x : Fin m → Fin l → Fin l) (le : m ≤ l),
      (∀ i, Function.Injective (x i)) → (∀ j, Function.Injective (fun i => x i j)) →
      ∃ y : Fin l → Fin l → Fin l, (∀ i, y (Fin.castLE le i) = x i) ∧
        (∀ i, Function.Injective (y i)) ∧ ∀ j, Function.Injective (fun i => y i j)) :=
  ⟨fun w _ pos rows cols => ⟨perfect w pos rows cols, decompose w rows cols⟩,
    fun _ _ => latin⟩

end Arche.Lessons.Matchings.Regular
