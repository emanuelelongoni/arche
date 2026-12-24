import Arche.Lessons.NetworkFlows.Uncrossing

/-! Random contraction, and the number of smallest cuts of a network. A division `{S, Sᶜ}` is a
finite set of finite sets, and so is every partition on the way. -/

namespace Arche.Lessons.NetworkFlows.GlobalCut
open Finset Arche.Lessons.NetworkFlows.Uncrossing
open Arche.Lessons.Matchings.Flow (cap)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `P` is a partition of `V` into nonempty classes. -/
structure IsPart (P : Finset (Finset V)) : Prop where
  nonempty : ∀ A ∈ P, A.Nonempty
  disjoint : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B
  cover : ∀ x, ∃ A ∈ P, x ∈ A

/-- The capacity `c(A,B)` between two sets. -/
def btw (c : V → V → ℝ) (A B : Finset V) : ℝ := ∑ x ∈ A, ∑ y ∈ B, c x y

/-- The sum of `c(A,B)` over the ordered pairs of different classes, which is `2C`. -/
def tot (c : V → V → ℝ) (P : Finset (Finset V)) : ℝ := ∑ A ∈ P, ∑ B ∈ P.erase A, btw c A B

/-- Replace the classes `A` and `B` by `A ∪ B`. -/
def merge (P : Finset (Finset V)) (A B : Finset V) : Finset (Finset V) :=
  insert (A ∪ B) ((P.erase A).erase B)

/-- The distribution after `m` choices, begun at `P`. An ordered pair `(A,B)` of different classes
is chosen with probability `c(A,B)/2C`, so the set `{A,B}` with probability `c(A,B)/C`; then the
process goes on from the new partition. -/
noncomputable def run (c : V → V → ℝ) : ℕ → Finset (Finset V) → Finset (Finset V) → ℝ
  | 0, P, Q => if Q = P then 1 else 0
  | m + 1, P, Q => ∑ A ∈ P, ∑ B ∈ P.erase A, btw c A B / tot c P * run c m (merge P A B) Q

/-- The partition into single points. -/
def points (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset V) := univ.image fun x => {x}

/-- Random contraction: from `n` classes to two, by `n - 2` choices. -/
noncomputable def contraction (c : V → V → ℝ) : Finset (Finset V) → ℝ :=
  run c (Fintype.card V - 2) (points V)

/-- A connected network with a symmetric capacity. -/
structure Network (c : V → V → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ c x y
  symm : ∀ x y, c x y = c y x
  connected : ∀ S : Finset V, S.Nonempty → S ≠ univ → 0 < cap c S

/-- The division `Q` is a smallest cut. -/
def SmallestCut (c : V → V → ℝ) (Q : Finset (Finset V)) : Prop :=
  ∃ S : Finset V, S.Nonempty ∧ S ≠ univ ∧ Q = {S, Sᶜ} ∧
    ∀ T : Finset V, T.Nonempty → T ≠ univ → cap c S ≤ cap c T

variable {c : V → V → ℝ} {P : Finset (Finset V)} {S : Finset V} {k : ℝ}

omit [Fintype V] [DecidableEq V] in
lemma btw_nonneg (h : ∀ x y, 0 ≤ c x y) (A B : Finset V) : 0 ≤ btw c A B :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => h _ _

omit [Fintype V] [DecidableEq V] in
lemma btw_symm (h : ∀ x y, c x y = c y x) (A B : Finset V) : btw c A B = btw c B A := by
  unfold btw
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => h _ _

lemma points_part : IsPart (points V) := by
  constructor
  · simp [points]
  · simp only [points, mem_image, mem_univ, true_and]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ ne
    simpa [eq_comm] using ne
  · exact fun x => ⟨{x}, by simp [points], by simp⟩

lemma points_card : (points V).card = Fintype.card V :=
  card_image_of_injective _ singleton_injective

omit [Fintype V] in
lemma merge_part (hP : IsPart P) {A B : Finset V} (hA : A ∈ P) (hB : B ∈ P) (ne : A ≠ B) :
    IsPart (merge P A B) ∧ (merge P A B).card + 1 = P.card := by
  have apart : ∀ D ∈ (P.erase A).erase B, Disjoint (A ∪ B) D := by
    intro D hD
    simp only [mem_erase] at hD
    exact disjoint_union_left.mpr ⟨hP.disjoint A hA D hD.2.2 (Ne.symm hD.2.1),
      hP.disjoint B hB D hD.2.2 (Ne.symm hD.1)⟩
  have full : (A ∪ B).Nonempty := (hP.nonempty A hA).mono subset_union_left
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro D hD
    rcases mem_insert.mp hD with rfl | hD
    · exact full
    · exact hP.nonempty D (mem_of_mem_erase (mem_of_mem_erase hD))
  · intro D hD E hE neq
    rcases mem_insert.mp hD with rfl | hD <;> rcases mem_insert.mp hE with rfl | hE
    · exact (neq rfl).elim
    · exact apart E hE
    · exact (apart D hD).symm
    · exact hP.disjoint D (mem_of_mem_erase (mem_of_mem_erase hD)) E
        (mem_of_mem_erase (mem_of_mem_erase hE)) neq
  · intro x
    obtain ⟨D, hD, hx⟩ := hP.cover x
    by_cases h : D = A ∨ D = B
    · exact ⟨A ∪ B, mem_insert_self _ _, by rcases h with rfl | rfl <;> simp [hx]⟩
    · push Not at h
      exact ⟨D, mem_insert_of_mem (by simp [h.1, h.2, hD]), hx⟩
  · have new : A ∪ B ∉ (P.erase A).erase B := fun h =>
      full.ne_empty (disjoint_self.mp (apart _ h))
    have hB' : B ∈ P.erase A := mem_erase.mpr ⟨ne.symm, hB⟩
    rw [merge, card_insert_of_notMem new, card_erase_add_one hB', card_erase_add_one hA]

omit [Fintype V] in
/-- A sum over a union of classes. -/
lemma sum_classes (hP : IsPart P) {T : Finset V} (h : ∀ A ∈ P, A ⊆ T ∨ Disjoint A T) (g : V → ℝ) :
    ∑ A ∈ P with A ⊆ T, ∑ x ∈ A, g x = ∑ x ∈ T, g x := by
  have eq : T = (P.filter (· ⊆ T)).biUnion id := by
    ext x
    simp only [mem_biUnion, mem_filter, id]
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := hP.cover x
      exact ⟨A, ⟨hA, (h A hA).resolve_right fun d => disjoint_left.mp d hxA hx⟩, hxA⟩
    · rintro ⟨A, ⟨-, sub⟩, hx⟩
      exact sub hx
  conv_rhs => rw [eq]
  rw [sum_biUnion]
  · rfl
  · intro A hA B hB ne
    exact hP.disjoint A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 ne

omit [Fintype V] in
/-- What goes from one class `A` to the classes in `T`, if `A` is not in `T`. -/
lemma sum_towards (hP : IsPart P) {T : Finset V} (h : ∀ A ∈ P, A ⊆ T ∨ Disjoint A T) {A : Finset V}
    (hA : A ∈ P) (out : Disjoint A T) :
    (∑ B ∈ P.erase A, if B ⊆ T then btw c A B else 0) = btw c A T := by
  have eq : (P.erase A).filter (· ⊆ T) = P.filter (· ⊆ T) := by
    ext B
    simp only [mem_filter, mem_erase]
    refine ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨?_, h.1⟩, h.2⟩⟩
    rintro rfl
    exact (hP.nonempty B hA).ne_empty (disjoint_self.mp (out.mono_right h.2))
  rw [← sum_filter, eq]
  unfold btw
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_classes hP h _

/-- For one class `A` the sum of `c(A,B)` over the other classes is `d(A)`. -/
lemma class_sum (hP : IsPart P) {A : Finset V} (hA : A ∈ P) :
    ∑ B ∈ P.erase A, btw c A B = cap c A := by
  have h : ∀ B ∈ P, B ≠ A → B ⊆ Aᶜ := fun B hB ne x hx =>
    mem_compl.mpr fun k => disjoint_left.mp (hP.disjoint B hB A hA ne) hx k
  change _ = btw c A Aᶜ
  rw [← sum_towards hP (T := Aᶜ) ?_ hA disjoint_compl_right]
  · refine sum_congr rfl fun B hB => ?_
    rw [ite_eq_left (h B (mem_of_mem_erase hB) (ne_of_mem_erase hB))]
  · intro B hB
    by_cases e : B = A
    · exact .inr (e ▸ disjoint_compl_right)
    · exact .inl (h B hB e)

omit [DecidableEq V] in
lemma class_proper (hP : IsPart P) (two : 2 ≤ P.card) {A : Finset V} (hA : A ∈ P) :
    A ≠ univ := by
  rintro rfl
  obtain ⟨B, hB, ne⟩ := exists_mem_ne (by omega : 1 < P.card) univ
  exact (hP.nonempty B hB).ne_empty
    (disjoint_self.mp ((hP.disjoint B hB univ hA ne).mono_right (subset_univ B)))

/-- Step 1: `jk ≤ 2C`. -/
lemma total (hP : IsPart P) (two : 2 ≤ P.card)
    (least : ∀ T : Finset V, T.Nonempty → T ≠ univ → k ≤ cap c T) : P.card * k ≤ tot c P := by
  unfold tot
  rw [← nsmul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun A hA => ?_
  rw [class_sum hP hA]
  exact least A (hP.nonempty A hA) (class_proper hP two hA)

/-- Every class lies on one side of the cut. -/
def Aligned (S : Finset V) (P : Finset (Finset V)) : Prop := ∀ A ∈ P, A ⊆ S ∨ A ⊆ Sᶜ

/-- One of the two chosen classes lies in `S` and the other one in its complement. -/
def Bad (S A B : Finset V) : Prop := A ⊆ S ∧ B ⊆ Sᶜ ∨ A ⊆ Sᶜ ∧ B ⊆ S

instance (S A B : Finset V) : Decidable (Bad S A B) := by unfold Bad; infer_instance

/-- The choices that fail have the weight `2k` among the ordered pairs. -/
lemma bad_sum (hs : ∀ x y, c x y = c y x) (hP : IsPart P) (al : Aligned S P) :
    (∑ A ∈ P, ∑ B ∈ P.erase A, if Bad S A B then btw c A B else 0) = 2 * cap c S := by
  have al₁ : ∀ A ∈ P, A ⊆ S ∨ Disjoint A S := fun A hA =>
    (al A hA).imp id fun h => (disjoint_compl_left (a := S)).mono_left h
  have al₂ : ∀ A ∈ P, A ⊆ Sᶜ ∨ Disjoint A Sᶜ := fun A hA =>
    (al A hA).symm.imp id fun h => (disjoint_compl_right (a := S)).mono_left h
  have row (A) (hA : A ∈ P) : (∑ B ∈ P.erase A, if Bad S A B then btw c A B else 0) =
      (if A ⊆ S then ∑ x ∈ A, ∑ y ∈ Sᶜ, c x y else 0) +
        if A ⊆ Sᶜ then ∑ x ∈ A, ∑ y ∈ S, c x y else 0 := by
    have one : ¬ (A ⊆ S ∧ A ⊆ Sᶜ) := fun h => by
      obtain ⟨x, hx⟩ := hP.nonempty A hA
      exact mem_compl.mp (h.2 hx) (h.1 hx)
    by_cases h : A ⊆ S
    · have h' : ¬ A ⊆ Sᶜ := fun k => one ⟨h, k⟩
      simp only [Bad, h, h', true_and, false_and, or_false, ite_true, ite_false, add_zero]
      exact sum_towards hP al₂ hA ((al₂ A hA).resolve_left h')
    · have h' : A ⊆ Sᶜ := (al A hA).resolve_left h
      simp only [Bad, h, h', true_and, false_and, false_or, ite_true, ite_false, zero_add]
      exact sum_towards hP al₁ hA ((al₁ A hA).resolve_left h)
  rw [sum_congr rfl row, sum_add_distrib, ← sum_filter, ← sum_filter, sum_classes hP al₁,
    sum_classes hP al₂, two_mul]
  change cap c S + btw c Sᶜ S = _
  rw [btw_symm hs]
  rfl

omit [Fintype V] in
lemma tot_nonneg (h : ∀ x y, 0 ≤ c x y) : 0 ≤ tot c P :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => btw_nonneg h _ _

lemma tot_pos (net : Network c) (hP : IsPart P) (two : 2 ≤ P.card) : 0 < tot c P := by
  unfold tot
  refine sum_pos (fun A hA => ?_) (card_pos.mp (by omega))
  rw [class_sum hP hA]
  exact net.connected A (hP.nonempty A hA) (class_proper hP two hA)

omit [Fintype V] in
/-- The chances of one choice add up to one. -/
lemma chances (h : 0 < tot c P) : ∑ A ∈ P, ∑ B ∈ P.erase A, btw c A B / tot c P = 1 := by
  simp_rw [← sum_div]
  exact div_self h.ne'

omit [Fintype V] in
/-- The set `{A,B}` is chosen, in one of its two orders, with probability `c(A,B)/C`. -/
lemma pair_chance (hs : ∀ x y, c x y = c y x) (A B : Finset V) :
    btw c A B / tot c P + btw c B A / tot c P = btw c A B / (tot c P / 2) := by
  rw [btw_symm hs B A]
  ring

omit [Fintype V] in
lemma run_nonneg (h : ∀ x y, 0 ≤ c x y) (m : ℕ) (P Q : Finset (Finset V)) : 0 ≤ run c m P Q := by
  induction m generalizing P with
  | zero => unfold run; split_ifs <;> norm_num
  | succ m ih =>
    exact sum_nonneg fun A _ => sum_nonneg fun B _ =>
      mul_nonneg (div_nonneg (btw_nonneg h _ _) (tot_nonneg h)) (ih _)

lemma run_sum (net : Network c) (m : ℕ) (hP : IsPart P) (card : m + 2 ≤ P.card) :
    ∑ Q, run c m P Q = 1 := by
  induction m generalizing P with
  | zero => simp [run]
  | succ m ih =>
    simp only [run]
    rw [sum_comm, ← chances (tot_pos net hP (by omega))]
    refine sum_congr rfl fun A hA => ?_
    rw [sum_comm]
    refine sum_congr rfl fun B hB => ?_
    obtain ⟨part, count⟩ := merge_part hP hA (mem_of_mem_erase hB) (ne_of_mem_erase hB).symm
    rw [← mul_sum, ih part (by omega), mul_one]

omit [Fintype V] in
/-- Only partitions with the right number of classes occur. -/
lemma run_support (m : ℕ) (hP : IsPart P) {Q : Finset (Finset V)} (h : run c m P Q ≠ 0) :
    IsPart Q ∧ Q.card + m = P.card := by
  induction m generalizing P with
  | zero =>
    obtain rfl : Q = P := by by_contra k; exact h (by simp [run, k])
    exact ⟨hP, rfl⟩
  | succ m ih =>
    obtain ⟨A, hA, h⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨B, hB, h⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨part, count⟩ := merge_part hP hA (mem_of_mem_erase hB) (ne_of_mem_erase hB).symm
    obtain ⟨q, e⟩ := ih part (right_ne_zero_of_mul h)
    exact ⟨q, by omega⟩

/-- If two classes remain and each lies on one side, they are the two sides. -/
lemma two_sides (hP : IsPart P) (two : P.card = 2) (al : Aligned S P) (hS : S.Nonempty)
    (hS' : S ≠ univ) : P = {S, Sᶜ} := by
  have h {T : Finset V} (al : ∀ A ∈ P, A ⊆ T ∨ A ⊆ Tᶜ) (hT : T.Nonempty) : ∃ A ∈ P, A ⊆ T := by
    obtain ⟨x, hx⟩ := hT
    obtain ⟨A, hA, hxA⟩ := hP.cover x
    exact ⟨A, hA, (al A hA).resolve_right fun k => mem_compl.mp (k hxA) hx⟩
  obtain ⟨A, hA, sA⟩ := h al hS
  obtain ⟨B, hB, sB⟩ := h (T := Sᶜ) (fun A hA => by simpa using (al A hA).symm)
    (by rwa [← ne_empty_iff_nonempty, Ne, compl_eq_empty_iff])
  have ne : A ≠ B := by
    rintro rfl
    obtain ⟨x, hx⟩ := hP.nonempty A hA
    exact mem_compl.mp (sB hx) (sA hx)
  have eq : P = {A, B} := (eq_of_subset_of_card_le (by simp [insert_subset_iff, hA, hB])
    (by rw [two, card_pair ne])).symm
  have which (x : V) : x ∈ A ∨ x ∈ B := by simpa [eq] using hP.cover x
  have eA : A = S := sA.antisymm fun x hx =>
    (which x).resolve_right fun k => mem_compl.mp (sB k) hx
  have eB : B = Sᶜ := sB.antisymm fun x hx =>
    (which x).resolve_left fun k => mem_compl.mp hx (sA k)
  rw [eq, eA, eB]

/-- Steps 2 and 3. From `m + 2` classes, each on one side, the probability of the cut is at least
`2/((m+2)(m+1))`: the next choice fails with probability `2k/2C ≤ 2/j`. -/
lemma survive (net : Network c) (hS : S.Nonempty) (hS' : S ≠ univ)
    (least : ∀ T : Finset V, T.Nonempty → T ≠ univ → cap c S ≤ cap c T) (m : ℕ) (hP : IsPart P)
    (card : P.card = m + 2) (al : Aligned S P) :
    2 / (((m : ℝ) + 2) * (m + 1)) ≤ run c m P {S, Sᶜ} := by
  induction m generalizing P with
  | zero => simp [run, two_sides hP card al hS hS']
  | succ m ih =>
    let r : ℝ := 2 / (((m : ℝ) + 2) * (m + 1))
    have r0 : 0 ≤ r := by positivity
    have pos := tot_pos net hP (by omega)
    have next : ∑ A ∈ P, ∑ B ∈ P.erase A,
        (btw c A B - if Bad S A B then btw c A B else 0) / tot c P * r ≤
          run c (m + 1) P {S, Sᶜ} := by
      refine sum_le_sum fun A hA => sum_le_sum fun B hB => ?_
      have hB' := mem_of_mem_erase hB
      split_ifs with bad
      · simpa using mul_nonneg (div_nonneg (btw_nonneg net.nonneg A B) pos.le)
          (run_nonneg net.nonneg m _ _)
      · rw [sub_zero]
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (btw_nonneg net.nonneg A B) pos.le)
        obtain ⟨part, count⟩ := merge_part hP hA hB' (ne_of_mem_erase hB).symm
        refine ih part (by omega) fun D hD => ?_
        rcases mem_insert.mp hD with rfl | hD
        · unfold Bad at bad
          rcases al A hA with a | a <;> rcases al B hB' with b | b
          · exact .inl (union_subset a b)
          · exact (bad (.inl ⟨a, b⟩)).elim
          · exact (bad (.inr ⟨a, b⟩)).elim
          · exact .inr (union_subset a b)
        · exact al D (mem_of_mem_erase (mem_of_mem_erase hD))
    simp_rw [← sum_mul, ← sum_div, sum_sub_distrib] at next
    rw [bad_sum net.symm hP al] at next
    change (tot c P - 2 * cap c S) / tot c P * r ≤ _ at next
    refine le_trans ?_ next
    have step := total hP (by omega) least
    rw [card] at step
    push_cast at step ⊢
    have chance : ((m : ℝ) + 1) / (m + 3) ≤ (tot c P - 2 * cap c S) / tot c P := by
      rw [div_le_div_iff₀ (by positivity) pos]
      nlinarith
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right chance r0)
    simp only [r]
    field_simp
    ring

/-- Step 3. -/
theorem likely (net : Network c) (two : 2 ≤ Fintype.card V) {Q : Finset (Finset V)}
    (hQ : SmallestCut c Q) :
    2 / ((Fintype.card V : ℝ) * (Fintype.card V - 1)) ≤ contraction c Q := by
  obtain ⟨S, hS, hS', rfl, least⟩ := hQ
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' two
  have al : Aligned S (points V) := by
    intro A hA
    obtain ⟨x, -, rfl⟩ := mem_image.mp hA
    simpa using em (x ∈ S)
  have := survive net hS hS' least m points_part (points_card.trans hm) al
  unfold contraction
  rw [hm, Nat.add_sub_cancel]
  have e : ((m + 2 : ℕ) : ℝ) - 1 = m + 1 := by push_cast; ring
  rw [e]
  exact_mod_cast this

/-- Step 4: the events for different smallest cuts exclude each other. -/
theorem few (net : Network c) (two : 2 ≤ Fintype.card V) :
    {Q | SmallestCut c Q}.ncard ≤ Fintype.card V * (Fintype.card V - 1) / 2 := by
  classical
  have eq : {Q | SmallestCut c Q}.ncard = (univ.filter (SmallestCut c)).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp
  have all : ∑ Q ∈ univ.filter (SmallestCut c), contraction c Q ≤ 1 := by
    rw [← run_sum net (Fintype.card V - 2) points_part (by rw [points_card]; omega)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun Q _ _ => run_nonneg net.nonneg _ _ _
  have each := card_nsmul_le_sum (univ.filter (SmallestCut c)) (contraction c) _
    fun Q hQ => likely net two (mem_filter.mp hQ).2
  have big : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast two
  have pos : 0 < (Fintype.card V : ℝ) * (Fintype.card V - 1) := by nlinarith
  rw [eq, Nat.le_div_iff_mul_le two_pos]
  have := each.trans all
  rw [nsmul_eq_mul, ← mul_div_assoc, div_le_one pos] at this
  have cast : ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) =
      (Fintype.card V : ℝ) * (Fintype.card V - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  exact_mod_cast this.trans_eq cast.symm

end Arche.Lessons.NetworkFlows.GlobalCut
