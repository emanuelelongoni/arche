import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Free.SchreierLemma

open scoped Pointwise
open MulOpposite

universe u
variable {G : Type u} [Group G]

/-- grp.free.schreier-lemma, hypothesis. One point in each Hg. -/
def IsRightTransversal (H : Subgroup G) (T : Set G) : Prop :=
  ∀ g : G, ∃! t : G, t ∈ T ∧ t ∈ op g • (H : Set G)

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, step 1. One point in each gH. -/
def IsLeftTransversal (H : Subgroup G) (L : Set G) : Prop :=
  ∀ g : G, ∃! l : G, l ∈ L ∧ l ∈ g • (H : Set G)

variable {H : Subgroup G} {T L : Set G}

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, step 6. Choose in Hg. -/
noncomputable def rightRep (hT : IsRightTransversal H T) (g : G) : G :=
  (hT g).choose

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, step 6. -/
theorem rightRep_mem (hT : IsRightTransversal H T) (g : G) : rightRep hT g ∈ T :=
  (hT g).choose_spec.1.1

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, step 6. -/
theorem rightRep_coset (hT : IsRightTransversal H T) (g : G) :
    rightRep hT g ∈ op g • (H : Set G) := (hT g).choose_spec.1.2

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, step 6. -/
theorem rightRep_unique (hT : IsRightTransversal H T) {g t : G} (ht : t ∈ T)
    (hc : t ∈ op g • (H : Set G)) : rightRep hT g = t :=
  ((hT g).choose_spec.2 t ⟨ht, hc⟩).symm

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, step 1. Choose in gH. -/
noncomputable def leftRep (hL : IsLeftTransversal H L) (g : G) : G :=
  (hL g).choose

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, step 1. -/
theorem leftRep_mem (hL : IsLeftTransversal H L) (g : G) : leftRep hL g ∈ L :=
  (hL g).choose_spec.1.1

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, step 1. -/
theorem leftRep_coset (hL : IsLeftTransversal H L) (g : G) :
    leftRep hL g ∈ g • (H : Set G) := (hL g).choose_spec.1.2

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, step 1. -/
theorem leftRep_unique (hL : IsLeftTransversal H L) {g l : G} (hl : l ∈ L)
    (hc : l ∈ g • (H : Set G)) : leftRep hL g = l :=
  ((hL g).choose_spec.2 l ⟨hl, hc⟩).symm

/-- grp.free.schreier-lemma, conclusion 1. -/
noncomputable def gamma (hT : IsRightTransversal H T) (t v : G) : G :=
  t * v * (rightRep hT (t * v))⁻¹

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, step 2. -/
noncomputable def delta (hL : IsLeftTransversal H L) (w l : G) : G :=
  (leftRep hL (w * l))⁻¹ * w * l

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, step 3. -/
def letters (S : Set G) : Set G := S ∪ S⁻¹

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, step 3. Start at the right end. -/
noncomputable def endpoint (hL : IsLeftTransversal H L) : List G → G
  | [] => 1
  | w :: ws => leftRep hL (w * endpoint hL ws)

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, step 3. Prepend the next factor. -/
noncomputable def factors (hL : IsLeftTransversal H L) : List G → List G
  | [] => []
  | w :: ws => delta hL w (endpoint hL ws) :: factors hL ws

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, step 1. -/
theorem inverse_transversal (hT : IsRightTransversal H T) (one : (1 : G) ∈ T) :
    IsLeftTransversal H T⁻¹ ∧ (1 : G) ∈ T⁻¹ := by
  refine ⟨fun g => ?_, by simpa using one⟩
  have chain (t : G) : t⁻¹ ∈ g • (H : Set G) ↔ t ∈ op g⁻¹ • (H : Set G) := by
    rw [mem_leftCoset_iff, mem_rightCoset_iff, inv_inv, ← mul_inv_rev]
    exact H.inv_mem_iff
  obtain ⟨t, ⟨ht, hc⟩, hu⟩ := hT g⁻¹
  refine ⟨t⁻¹, ⟨by simpa using ht, (chain t).2 hc⟩, ?_⟩
  rintro l ⟨hl, hg⟩
  have eq := hu l⁻¹ ⟨hl, (chain l⁻¹).1 (by simpa using hg)⟩
  rw [← eq, inv_inv]

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, step 1. -/
theorem leftRep_of_mem (hL : IsLeftTransversal H L) (one : (1 : G) ∈ L)
    {h : G} (hh : h ∈ H) : leftRep hL h = 1 := by
  apply leftRep_unique hL one
  rw [mem_leftCoset_iff, mul_one]
  exact H.inv_mem hh

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, step 2. -/
theorem delta_mem (hL : IsLeftTransversal H L) (w l : G) : delta hL w l ∈ H := by
  have hc := (mem_leftCoset_iff _).1 (leftRep_coset hL (w * l))
  simpa only [delta, mul_inv_rev, inv_inv, mul_assoc] using H.inv_mem hc

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, step 2. -/
theorem pass (hL : IsLeftTransversal H L) (w l : G) :
    w * l = leftRep hL (w * l) * delta hL w l := by
  rw [delta, mul_assoc, mul_inv_cancel_left]

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, step 3. -/
theorem telescope (hL : IsLeftTransversal H L) (ws : List G) :
    ws.prod = endpoint hL ws * (factors hL ws).prod := by
  induction ws with
  | nil => simp [endpoint, factors]
  | cons w ws ih =>
    rw [List.prod_cons, ih, ← mul_assoc, pass hL w (endpoint hL ws), mul_assoc,
      endpoint, factors, List.prod_cons]

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, step 3. -/
theorem word_mem (hL : IsLeftTransversal H L) (one : (1 : G) ∈ L)
    {S : Set G} (ws : List G) (hw : ∀ w ∈ ws, w ∈ letters S) :
    endpoint hL ws ∈ L ∧ ∀ x ∈ factors hL ws, ∃ w ∈ letters S, ∃ l ∈ L, x = delta hL w l := by
  induction ws with
  | nil => exact ⟨one, by simp [factors]⟩
  | cons w ws ih =>
    obtain ⟨hl, hf⟩ := ih fun v hv => hw v (List.mem_cons_of_mem _ hv)
    refine ⟨leftRep_mem hL _, fun x hx => ?_⟩
    rw [factors, List.mem_cons] at hx
    exact hx.elim (fun e => ⟨w, hw w (by simp), _, hl, e⟩) (hf x)

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, step 3, positive words. -/
theorem positive_word (S : Set G) (gen : Subgroup.closure S = ⊤) (g : G) :
    ∃ ws : List G, (∀ w ∈ ws, w ∈ letters S) ∧ ws.prod = g := by
  apply Submonoid.exists_list_of_mem_closure
  rw [letters, ← Subgroup.closure_toSubmonoid, gen]
  exact Subgroup.mem_top g

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, step 3. -/
theorem translates_cover (S : Set G) (gen : Subgroup.closure S = ⊤)
    (hL : IsLeftTransversal H L) (one : (1 : G) ∈ L) (g : G) :
    ∃ l ∈ L, g ∈ l • (Subgroup.closure
      {x | ∃ w ∈ letters S, ∃ l ∈ L, x = delta hL w l} : Set G) := by
  obtain ⟨ws, hw, rfl⟩ := positive_word S gen g
  obtain ⟨hl, hf⟩ := word_mem hL one ws hw
  refine ⟨_, hl, ?_⟩
  rw [mem_leftCoset_iff, telescope hL ws, inv_mul_cancel_left]
  exact Subgroup.list_prod_mem _ fun x hx => Subgroup.subset_closure (hf x hx)


/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, steps 3 and 4. -/
theorem word_in_subgroup (hL : IsLeftTransversal H L) (one : (1 : G) ∈ L)
    {S : Set G} (ws : List G) (hw : ∀ w ∈ ws, w ∈ letters S) (hh : ws.prod ∈ H) :
    endpoint hL ws = 1 ∧ ws.prod = (factors hL ws).prod ∧
    ∀ x ∈ factors hL ws, (∃ w ∈ letters S, ∃ l ∈ L, x = delta hL w l) ∧ x ∈ H := by
  obtain ⟨hl, hf⟩ := word_mem hL one ws hw
  have inside (x) (hx : x ∈ factors hL ws) : x ∈ H := by
    obtain ⟨w, _, l, _, rfl⟩ := hf x hx
    exact delta_mem hL w l
  have coset : endpoint hL ws ∈ ws.prod • (H : Set G) := by
    rw [mem_leftCoset_iff, telescope hL ws, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact H.inv_mem (H.list_prod_mem inside)
  have last := (leftRep_unique hL hl coset).symm.trans (leftRep_of_mem hL one hh)
  exact ⟨last, by simpa only [last, one_mul] using telescope hL ws,
    fun x hx => ⟨hf x hx, inside x hx⟩⟩

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, step 5. The map l ↦ lH. -/
theorem left_bijective (hL : IsLeftTransversal H L) :
    Function.Bijective (fun l : L => (l.val : G ⧸ H)) := by
  constructor
  · intro a b hab
    apply Subtype.ext
    have hc : b.val ∈ a.val • (H : Set G) :=
      (mem_leftCoset_iff _).2 (QuotientGroup.eq.1 hab)
    exact (leftRep_unique hL a.property (g := a.val)
      (by simp [mem_leftCoset_iff])).symm.trans (leftRep_unique hL b.property hc)
  · intro q
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    refine ⟨⟨_, leftRep_mem hL g⟩, Eq.symm ?_⟩
    exact QuotientGroup.eq.2 ((mem_leftCoset_iff _).1 (leftRep_coset hL g))

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, step 5. -/
theorem left_transversal_card (hL : IsLeftTransversal H L) : L.ncard = H.index :=
  Nat.card_congr (Equiv.ofBijective _ (left_bijective hL))

omit [Group G] in
/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, steps 5 and 7. Count distinct outputs. -/
theorem pair_count {A B : Set G} (f : G → G → G) (ha : A.Finite) (hb : B.Finite) :
    {x | ∃ a ∈ A, ∃ b ∈ B, x = f a b}.Finite ∧
    {x | ∃ a ∈ A, ∃ b ∈ B, x = f a b}.ncard ≤ A.ncard * B.ncard := by
  have e : {x | ∃ a ∈ A, ∃ b ∈ B, x = f a b} =
      (fun p : G × G => f p.1 p.2) '' (A ×ˢ B) := by
    ext x
    constructor
    · rintro ⟨a, ha', b, hb', rfl⟩
      exact ⟨(a,b), ⟨ha', hb'⟩, rfl⟩
    · rintro ⟨⟨a,b⟩, ⟨ha', hb'⟩, rfl⟩
      exact ⟨a, ha', b, hb', rfl⟩
  rw [e, ← Set.ncard_prod]
  exact ⟨(ha.prod hb).image _, Set.ncard_image_le (ha.prod hb)⟩

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, steps 4 and 5. Apply the endpoint calculation to a word in H. -/
theorem left_transversal_generators (S : Set G) (gen : Subgroup.closure S = ⊤)
    (H : Subgroup G) (L : Set G) (hL : IsLeftTransversal H L) (one : (1 : G) ∈ L) :
    (∀ w ∈ letters S, ∀ l ∈ L, delta hL w l ∈ H) ∧
    Subgroup.closure {x | ∃ w ∈ letters S, ∃ l ∈ L, x = delta hL w l} = H ∧
    (S.Finite → H.FiniteIndex →
      {x | ∃ w ∈ letters S, ∃ l ∈ L, x = delta hL w l}.Finite ∧
      {x | ∃ w ∈ letters S, ∃ l ∈ L, x = delta hL w l}.ncard ≤ 2 * H.index * S.ncard) := by
  let D := {x | ∃ w ∈ letters S, ∃ l ∈ L, x = delta hL w l}
  have sub : Subgroup.closure D ≤ H := by
    rw [Subgroup.closure_le]
    rintro _ ⟨w, _, l, _, rfl⟩
    exact delta_mem hL w l
  refine ⟨fun w _ l _ => delta_mem hL w l, le_antisymm sub ?_, ?_⟩
  · intro h hh
    obtain ⟨ws, hw, rfl⟩ := positive_word S gen h
    obtain ⟨_, eq, hf⟩ := word_in_subgroup hL one ws hw hh
    rw [eq]
    exact Subgroup.list_prod_mem _ fun x hx => Subgroup.subset_closure (hf x hx).1
  · intro hs hi
    have fl : L.Finite := Set.finite_coe_iff.mp
      (Finite.of_injective _ (left_bijective hL).1)
    have fw : (letters S).Finite := hs.union hs.inv
    have bound : (letters S).ncard ≤ 2 * S.ncard := by
      refine (Set.ncard_union_le S S⁻¹).trans ?_
      rw [← Set.image_inv_eq_inv, Set.ncard_image_of_injective _ inv_injective, two_mul]
    obtain ⟨fd, nd⟩ := pair_count (delta hL) fw fl
    refine ⟨fd, nd.trans ((Nat.mul_le_mul_right _ bound).trans ?_)⟩
    rw [left_transversal_card hL, mul_right_comm]

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, step 6. Compare u⁻¹ with the left representative. -/
theorem delta_eq_gamma (hT : IsRightTransversal H T) (hL : IsLeftTransversal H T⁻¹)
    {t : G} (_ht : t ∈ T) (w : G) :
    delta hL w t⁻¹ = (gamma hT t w⁻¹)⁻¹ := by
  let u := (leftRep hL (w * t⁻¹))⁻¹
  have hu : u ∈ T := leftRep_mem hL (w * t⁻¹)
  have hc : u * w * t⁻¹ ∈ H := delta_mem hL w t⁻¹
  have rep : rightRep hT (t * w⁻¹) = u := by
    apply rightRep_unique hT hu
    rw [mem_rightCoset_iff, mul_inv_rev, inv_inv, ← mul_assoc]
    exact hc
  rw [gamma, rep, mul_inv_rev, inv_inv, mul_inv_rev, inv_inv, ← mul_assoc]
  rfl

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, step 6. Reverse the edge labelled s⁻¹. -/
theorem gamma_inverse_letter (hT : IsRightTransversal H T) {t : G} (ht : t ∈ T) (s : G) :
    gamma hT t s⁻¹ = (gamma hT (rightRep hT (t * s⁻¹)) s)⁻¹ := by
  let u := rightRep hT (t * s⁻¹)
  have hc : u * (t * s⁻¹)⁻¹ ∈ H := (mem_rightCoset_iff _).1 (rightRep_coset hT _)
  have rep : rightRep hT (u * s) = t := by
    apply rightRep_unique hT ht
    rw [mem_rightCoset_iff]
    simpa only [SetLike.mem_coe, mul_inv_rev, inv_inv, mul_assoc] using H.inv_mem hc
  change t * s⁻¹ * u⁻¹ = (u * s * (rightRep hT (u * s))⁻¹)⁻¹
  rw [rep, mul_inv_rev, inv_inv, mul_inv_rev, mul_assoc]


/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, step 7. Choose by right coset, preferring 1. -/
theorem exists_right (H : Subgroup G) :
    ∃ T : Set G, IsRightTransversal H T ∧ (1 : G) ∈ T := by
  classical
  let pick (C : Set G) := if (1 : G) ∈ C then 1 else if h : C.Nonempty then h.choose else 1
  let C (g : G) := op g • (H : Set G)
  have self (g : G) : g ∈ C g := by simp [C, mem_rightCoset_iff]
  have mem (g : G) : pick (C g) ∈ C g := by
    have ne : (C g).Nonempty := ⟨g, self g⟩
    by_cases h : (1 : G) ∈ C g
    · simpa only [pick, ite_eq_left h] using h
    · simp only [pick, ite_eq_right h, dite_eq_left ne]
      exact ne.choose_spec
  refine ⟨Set.range (fun g => pick (C g)), fun g => ?_, ⟨1, ite_eq_left (self 1)⟩⟩
  refine ⟨pick (C g), ⟨⟨g, rfl⟩, mem g⟩, ?_⟩
  rintro _ ⟨⟨a, rfl⟩, hg⟩
  have eq (x y : G) (h : y ∈ C x) : C x = C y :=
    (rightCoset_eq_iff H).2 ((mem_rightCoset_iff _).1 h)
  exact congrArg pick ((eq a _ (mem a)).trans (eq g _ hg).symm)


/-- grp.free.schreier-lemma, conclusions 1–3 via
grp.free.schreier-lemma.proof-move-representatives-to-the-left, steps 1–7. -/
theorem schreier_lemma (S : Set G) (gen : Subgroup.closure S = ⊤) (H : Subgroup G) :
    (∀ (T : Set G) (hT : IsRightTransversal H T), (1 : G) ∈ T →
      (∀ t ∈ T, ∀ s ∈ S, gamma hT t s ∈ H) ∧
      Subgroup.closure {x | ∃ t ∈ T, ∃ s ∈ S, x = gamma hT t s} = H ∧
      (S.Finite → H.FiniteIndex → {x | ∃ t ∈ T, ∃ s ∈ S, x = gamma hT t s}.Finite ∧
        {x | ∃ t ∈ T, ∃ s ∈ S, x = gamma hT t s}.ncard ≤ H.index * S.ncard)) ∧
    (S.Finite → H.FiniteIndex → H.FG) := by
  have allT : ∀ (T : Set G) (hT : IsRightTransversal H T), (1 : G) ∈ T →
      (∀ t ∈ T, ∀ s ∈ S, gamma hT t s ∈ H) ∧
      Subgroup.closure {x | ∃ t ∈ T, ∃ s ∈ S, x = gamma hT t s} = H ∧
      (S.Finite → H.FiniteIndex → {x | ∃ t ∈ T, ∃ s ∈ S, x = gamma hT t s}.Finite ∧
        {x | ∃ t ∈ T, ∃ s ∈ S, x = gamma hT t s}.ncard ≤ H.index * S.ncard) := by
    intro T hT one
    -- Step 1. Invert the transversal.
    have left := inverse_transversal hT one
    -- Steps 2–5. The left cover gives generation by deltas.
    have deltas := (left_transversal_generators S gen H T⁻¹ left.1 left.2).2.1
    -- Step 6. The right representative lies in Htv.
    have mem (t v : G) : gamma hT t v ∈ H := by
      have hc := (mem_rightCoset_iff _).1 (rightRep_coset hT (t * v))
      simpa only [gamma, mul_inv_rev, inv_inv, mul_assoc] using H.inv_mem hc
    let A (V : Set G) := {x | ∃ t ∈ T, ∃ v ∈ V, x = gamma hT t v}
    have sub (V : Set G) : Subgroup.closure (A V) ≤ H := by
      rw [Subgroup.closure_le]
      rintro _ ⟨t, _, v, _, rfl⟩
      exact mem t v
    -- Step 6. Each delta is the inverse of a gamma on the symmetric alphabet.
    have both : Subgroup.closure (A (letters S)) = H := by
      refine le_antisymm (sub _) (deltas.ge.trans ?_)
      rw [Subgroup.closure_le]
      rintro _ ⟨w, hw, l, hl, rfl⟩
      have ht : l⁻¹ ∈ T := hl
      have hv : w⁻¹ ∈ letters S := by
        rcases hw with hw | hw
        · exact Or.inr (by simpa using hw)
        · exact Or.inl hw
      have eq := delta_eq_gamma hT left.1 ht w
      rw [inv_inv] at eq
      rw [eq]
      exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨_, ht, _, hv, rfl⟩)
    -- Step 6. Reverse inverse letters to obtain generation by S alone.
    have positive : Subgroup.closure (A S) = H := by
      refine le_antisymm (sub _) (both.ge.trans ?_)
      rw [Subgroup.closure_le]
      rintro _ ⟨t, ht, v, hv, rfl⟩
      rcases hv with hv | hv
      · exact Subgroup.subset_closure ⟨_, ht, _, hv, rfl⟩
      · have eq := gamma_inverse_letter hT ht v⁻¹
        rw [inv_inv] at eq
        rw [eq]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure
          ⟨_, rightRep_mem hT _, v⁻¹, hv, rfl⟩)
    -- Step 7. Inversion preserves cardinality.
    have count : S.Finite → H.FiniteIndex → (A S).Finite ∧
        (A S).ncard ≤ H.index * S.ncard := by
      intro hs hi
      have fl : (T⁻¹).Finite := Set.finite_coe_iff.mp
        (Finite.of_injective _ (left_bijective left.1).1)
      have ft : T.Finite := by simpa using fl.inv
      have card : T.ncard = H.index := calc
        T.ncard = (T⁻¹).ncard := by
          rw [← Set.image_inv_eq_inv, Set.ncard_image_of_injective _ inv_injective]
        _ = H.index := left_transversal_card left.1
      rw [← card]
      exact pair_count (gamma hT) ft hs
    exact ⟨fun t _ s _ => mem t s, positive, count⟩
  refine ⟨allT, fun hs hi => ?_⟩
  -- Step 7. Choose one representative per right coset, taking 1 in H.
  obtain ⟨T, hT, one⟩ := exists_right H
  obtain ⟨_, eq, count⟩ := allT T hT one
  exact (H.fg_iff).2 ⟨_, eq, (count hs hi).1⟩

/-- grp.free.schreier-lemma, conclusion 3 (step 7). -/
theorem finite_index_fg (H : Subgroup G) (fg : Group.FG G) (fin : H.FiniteIndex) : H.FG := by
  obtain ⟨S, gen, hs⟩ := Group.fg_iff.mp fg
  exact (schreier_lemma S gen H).2 hs fin

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, after step 7, H = G. -/
theorem whole_group (hT : IsRightTransversal (⊤ : Subgroup G) T) (one : (1 : G) ∈ T) :
    T = {1} ∧ ∀ s : G, gamma hT 1 s = s := by
  have rep (g : G) : rightRep hT g = 1 :=
    rightRep_unique hT one (by simp)
  constructor
  · ext t
    exact ⟨fun ht => (rightRep_unique hT ht (g := t)
      (by simp)).symm.trans (rep t), fun h => (show t = 1 from h) ▸ one⟩
  · intro s
    simp [gamma, rep]

/-- grp.free.schreier-lemma.proof-move-representatives-to-the-left, after step 7, S empty. -/
theorem empty_generators (gen : Subgroup.closure (∅ : Set G) = ⊤) :
    ∀ H : Subgroup G, H = ⊥ := by
  intro H
  obtain ⟨T, hT, one⟩ := exists_right H
  have eq := ((schreier_lemma ∅ gen H).1 T hT one).2.1
  simpa using eq.symm

end Arche.Lessons.Free.SchreierLemma
