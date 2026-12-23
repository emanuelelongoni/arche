import Arche.Lessons.Modal.Types
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite models decide K and S4

The certificate of `logic.modal.finite.proof`: the types for the parts of a formula as states, and
the decision by a search through all models of bounded size.
-/

namespace Arche.Lessons.Modal.Finite

open Basic Basic.Fm Types

universe u v
variable {α : Type u} {L : Set (Fm α)} {Φ Δ Θ : Finset (Fm α)} {A B C D : Fm α}

/-! ### Step 1 -/

/-- Step 1 for `K`. -/
lemma K_valid {W : Type v} (R : W → W → Prop) (h : A ∈ (K : Set (Fm α))) : Valid R A :=
  K_subset (valid_normal R) h

/-- Step 1 for `S4`. -/
lemma S4_valid {W : Type v} (R : W → W → Prop) (r : ∀ w, R w w)
    (t : ∀ u v w, R u v → R v w → R u w) (h : A ∈ (S4 : Set (Fm α))) : Valid R A :=
  S4_subset (valid_normal R) (fun _ _ w x => x w (r w))
    (fun _ _ w x v a u b => x u (t w v u a b)) h

/-! ### The types as states -/

/-- The set of the types. -/
def States (L : Set (Fm α)) (Φ : Finset (Fm α)) : Type u := {Δ // IsType L Φ Δ}

/-- `V(p)` is the set of all types that contain `p`. -/
def val (p : α) : Set (States L Φ) := {Δ | var p ∈ Δ.1}

lemma states_finite (L : Set (Fm α)) (Φ : Finset (Fm α)) :
    _root_.Finite (States L Φ) ∧ Nat.card (States L Φ) ≤ 2 ^ Φ.card :=
  ⟨(types_finite L Φ).1, (types_finite L Φ).2⟩

/-- Parts (c) and (d) of the theorem on types: a type that contains all parts which follow from `C`
and that does not contain `B`. -/
lemma exists_seen_type (h : IsNormal L) (c : imp (chi Φ Δ) (box C) ∈ L)
    (d : imp (chi Φ Δ) (box B) ∉ L) :
    ∃ Θ, IsType L Φ Θ ∧ (∀ E ∈ Φ, imp C E ∈ L → E ∈ Θ) ∧ B ∉ Θ := by
  obtain ⟨Θ, t, k⟩ := exists_seen h Φ Δ c d
  have k' : Consistent L (and (chi Φ Θ) (and C (neg B))) := fun n => k (h.cons1 n fun e b x => by
    simp only [eval_neg, eval_and] at *; tauto)
  refine ⟨Θ, t, fun E e i => mem_of_consistent h k' e ?_, ?_⟩
  · exact h.cons1 i fun e b x => by simp only [eval_imp, eval_neg, eval_and] at *; tauto
  · exact notMem_of_consistent h k' (h.taut fun e b => by
      simp only [eval_imp, eval_neg, eval_and]; tauto)

/-- The formulas `E` with `box E ∈ Δ`. -/
noncomputable def under (Φ Δ : Finset (Fm α)) : List (Fm α) := by
  classical exact (Φ.filter fun E => box E ∈ Δ).toList

lemma mem_under (cl : Closed Φ) (s : Δ ⊆ Φ) : B ∈ under Φ Δ ↔ box B ∈ Δ := by
  simp only [under, Finset.mem_toList, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun m => cl.box (s m)

lemma chi_under (h : IsNormal L) (cl : Closed Φ) (s : Δ ⊆ Φ) :
    imp (chi Φ Δ) (conj ((under Φ Δ).map box)) ∈ L := h.taut fun e b x => by
  rw [eval_conj]
  rintro _ m
  obtain ⟨E, k, rfl⟩ := List.mem_map.mp m
  exact taut_mem Φ ((mem_under cl s).mp k) e b x

lemma conj_imp (h : IsNormal L) {l : List (Fm α)} (m : B ∈ l) : imp (conj l) B ∈ L :=
  h.taut fun e b x => (eval_conj e b l).mp x B m

/-- The induction of Steps 2 and 3, in which only the box depends on the relation. -/
lemma truth_of_box (h : IsNormal L) (cl : Closed Φ) (R : States L Φ → States L Φ → Prop)
    (up : ∀ Δ Θ B, box B ∈ Φ → box B ∈ Δ.1 → R Δ Θ → B ∈ Θ.1)
    (dn : ∀ Δ B, box B ∈ Φ → box B ∉ Δ.1 → ∃ Θ, R Δ Θ ∧ B ∉ Θ.1) :
    ∀ B ∈ Φ, ∀ Δ, Truth R val Δ B ↔ B ∈ Δ.1 := by
  intro B
  induction B with
  | var p => exact fun _ _ => Iff.rfl
  | bot => exact fun _ Δ => iff_of_false id (bot_notMem h Δ.2)
  | imp B C i j =>
    intro m Δ
    rw [truth_imp, i (cl.imp m).1, j (cl.imp m).2, imp_mem_iff h cl Δ.2 m, imp_iff_not_or]
  | box B i =>
    intro m Δ
    constructor
    · intro t
      by_contra n
      obtain ⟨Θ, r, k⟩ := dn Δ B m n
      exact k ((i (cl.box m) Θ).mp (t Θ r))
    · exact fun k Θ r => (i (cl.box m) Θ).mpr (up Δ Θ B m k r)

/-! ### Step 2 -/

/-- The relation for `K`. -/
def SeesK (Δ Θ : States (K : Set (Fm α)) Φ) : Prop := ∀ B, box B ∈ Δ.1 → B ∈ Θ.1

/-- Step 2. -/
lemma truth_K (cl : Closed Φ) : ∀ B ∈ Φ, ∀ Δ, Truth (SeesK (Φ := Φ)) val Δ B ↔ B ∈ Δ.1 := by
  have h : IsNormal (K : Set (Fm α)) := K_normal
  refine truth_of_box h cl _ (fun _ _ B _ m r => r B m) fun Δ B m n => ?_
  have c : imp (chi Φ Δ.1) (box (conj (under Φ Δ.1))) ∈ (K : Set (Fm α)) :=
    h.trans (chi_under h cl Δ.2.1) (h.box_conj _)
  obtain ⟨Θ, t, k, b⟩ := exists_seen_type h c (mt (mem_iff h Δ.2 m).mpr n)
  exact ⟨⟨Θ, t⟩, fun E e => k E (cl.box (Δ.2.1 e))
    (conj_imp h ((mem_under cl Δ.2.1).mpr e)), b⟩

/-! ### Step 3 -/

/-- The relation for `S4`. -/
def SeesS4 (Δ Θ : States (S4 : Set (Fm α)) Φ) : Prop := ∀ B, box B ∈ Δ.1 → box B ∈ Θ.1

lemma seesS4_refl (Δ : States (S4 : Set (Fm α)) Φ) : SeesS4 Δ Δ := fun _ m => m
lemma seesS4_trans (Δ Θ Ξ : States (S4 : Set (Fm α)) Φ) (r : SeesS4 Δ Θ) (s : SeesS4 Θ Ξ) :
    SeesS4 Δ Ξ := fun B m => s B (r B m)

/-- As `box E → box box E` is in `S4`, a conjunction of boxed formulas can be boxed once more. -/
lemma conj_box_box (l : List (Fm α)) :
    imp (conj (l.map box)) (conj ((l.map box).map box)) ∈ (S4 : Set (Fm α)) := by
  refine S4_normal.cons (l.map fun E => imp (box E) (box (box E))) ?_ fun e b x y => ?_
  · intro X m
    obtain ⟨E, _, rfl⟩ := List.mem_map.mp m
    exact S4_4 E
  · rw [eval_conj] at y ⊢
    intro X m
    obtain ⟨Y, k, rfl⟩ := List.mem_map.mp m
    obtain ⟨E, j, rfl⟩ := List.mem_map.mp k
    exact x _ (List.mem_map.mpr ⟨E, j, rfl⟩) (y _ k)

/-- Step 3. -/
lemma truth_S4 (cl : Closed Φ) : ∀ B ∈ Φ, ∀ Δ, Truth (SeesS4 (Φ := Φ)) val Δ B ↔ B ∈ Δ.1 := by
  have h : IsNormal (S4 : Set (Fm α)) := S4_normal
  refine truth_of_box h cl _ (fun Δ Θ B m k r => ?_) fun Δ B m n => ?_
  · exact (mem_iff h Θ.2 (cl.box m)).mpr (h.trans ((mem_iff h Θ.2 m).mp (r B k)) (S4_T B))
  · have c : imp (chi Φ Δ.1) (box (conj ((under Φ Δ.1).map box))) ∈ (S4 : Set (Fm α)) :=
      h.trans (h.trans (chi_under h cl Δ.2.1) (conj_box_box _)) (h.box_conj _)
    obtain ⟨Θ, t, k, b⟩ := exists_seen_type h c (mt (mem_iff h Δ.2 m).mpr n)
    exact ⟨⟨Θ, t⟩, fun E e => k _ (Δ.2.1 e)
      (conj_imp h (List.mem_map.mpr ⟨E, (mem_under cl Δ.2.1).mpr e, rfl⟩)), b⟩

/-! ### Step 4 -/

/-- If `A` is not in `L`, some type does not contain `A`. -/
lemma exists_without (h : IsNormal L) (Φ : Finset (Fm α)) (n : A ∉ L) :
    ∃ Δ : States L Φ, A ∉ Δ.1 := by
  have c : Consistent L (neg A) := fun k => n (h.cons1 k fun e b x => by
    simp only [eval_neg] at x; tauto)
  obtain ⟨Δ, t, k⟩ := exists_type h Φ c
  exact ⟨⟨Δ, t⟩, notMem_of_consistent h k (h.taut fun _ _ x => x)⟩

section theorem_
variable [DecidableEq α]

/-- Part (a). -/
theorem partA (A : Fm α) :
    [A ∈ (K : Set (Fm α)),
      ∀ (W : Type u) [Nonempty W] (R : W → W → Prop), Valid R A,
      ∀ (W : Type u) [Nonempty W] [_root_.Finite W] (R : W → W → Prop),
        Nat.card W ≤ 2 ^ (parts A).card → Valid R A].TFAE := by
  tfae_have 1 → 2 := fun h W _ R => K_valid R h
  tfae_have 2 → 3 := fun h W _ _ R _ => h W R
  tfae_have 3 → 1 := by
    intro h
    by_contra n
    obtain ⟨Δ, a⟩ := exists_without K_normal (parts A) n
    have : Nonempty (States K (parts A)) := ⟨Δ⟩
    obtain ⟨f, c⟩ := states_finite K (parts A)
    exact a ((truth_K (parts_closed A) A (self_mem_parts A) Δ).mp (h _ SeesK c val Δ))
  tfae_finish

/-- Part (b). -/
theorem partB (A : Fm α) :
    [A ∈ (S4 : Set (Fm α)),
      ∀ (W : Type u) [Nonempty W] (R : W → W → Prop), (∀ w, R w w) →
        (∀ u v w, R u v → R v w → R u w) → Valid R A,
      ∀ (W : Type u) [Nonempty W] [_root_.Finite W] (R : W → W → Prop), (∀ w, R w w) →
        (∀ u v w, R u v → R v w → R u w) →
        Nat.card W ≤ 2 ^ (parts A).card → Valid R A].TFAE := by
  tfae_have 1 → 2 := fun h W _ R r t => S4_valid R r t h
  tfae_have 2 → 3 := fun h W _ _ R r t _ => h W R r t
  tfae_have 3 → 1 := by
    intro h
    by_contra n
    obtain ⟨Δ, a⟩ := exists_without S4_normal (parts A) n
    have : Nonempty (States S4 (parts A)) := ⟨Δ⟩
    obtain ⟨f, c⟩ := states_finite S4 (parts A)
    exact a ((truth_S4 (parts_closed A) A (self_mem_parts A) Δ).mp
      (h _ SeesS4 seesS4_refl seesS4_trans c val Δ))
  tfae_finish

/-! ### The decision -/

/-- The variables in a formula. -/
def vars : Fm α → Finset α
  | var p => {p}
  | bot => ∅
  | imp A B => vars A ∪ vars B
  | box A => vars A

/-- Truth in a finite model, computed. -/
def test {k : ℕ} (R : Fin k → Fin k → Bool) (V : α → Fin k → Bool) : Fin k → Fm α → Bool
  | w, var p => V p w
  | _, bot => false
  | w, imp A B => !(test R V w A) || test R V w B
  | w, box A => decide (∀ v, R w v = true → test R V v A = true)

/-- A valuation of the variables in `A`, extended by the empty set. -/
def extend {k : ℕ} (A : Fm α) (V : vars A → Fin k → Bool) (p : α) (w : Fin k) : Bool :=
  if m : p ∈ vars A then V ⟨p, m⟩ w else false

omit [DecidableEq α] in
lemma test_iff {k : ℕ} (R : Fin k → Fin k → Bool) (V : α → Fin k → Bool) (A : Fm α)
    (w : Fin k) :
    test R V w A = true ↔ Truth (fun w v => R w v = true) (fun p => {w | V p w = true}) w A := by
  induction A generalizing w with
  | var => rfl
  | bot => simp [test]
  | imp A B i j => simp only [test, truth_imp, ← i, ← j]; cases test R V w A <;> simp
  | box A i => simp only [test, truth_box, ← i, decide_eq_true_eq]

/-- Truth does not change along a bijection and depends only on the variables in the formula. -/
lemma truth_transport {W : Type u} {U : Type v} (e : W ≃ U) {R : W → W → Prop}
    {S : U → U → Prop} (r : ∀ w v, R w v ↔ S (e w) (e v)) {V : α → Set W} {V' : α → Set U}
    (A : Fm α) (s : ∀ p ∈ vars A, ∀ w, w ∈ V p ↔ e w ∈ V' p) (w : W) :
    Truth R V w A ↔ Truth S V' (e w) A := by
  induction A generalizing w with
  | var p => exact s p (by simp [vars]) w
  | bot => rfl
  | imp A B i j =>
    rw [truth_imp, truth_imp, i (fun p m => s p (by simp [vars, m])),
      j (fun p m => s p (by simp [vars, m]))]
  | box A i =>
    rw [truth_box, truth_box, ← e.forall_congr_right]
    exact forall_congr' fun v => by rw [r, i s]

/-- The search for `K` through all models on `0, …, k - 1` with `k ≤ 2 ^ n`. -/
def checkK (A : Fm α) : Bool := decide (∀ k < 2 ^ (parts A).card + 1,
  ∀ (R : Fin k → Fin k → Bool) (V : vars A → Fin k → Bool) (w : Fin k),
    test R (extend A V) w A = true)

/-- The test whether a relation is reflexive and transitive. -/
def preorderTest {k : ℕ} (R : Fin k → Fin k → Bool) : Bool :=
  decide ((∀ w, R w w = true) ∧ ∀ u v w, R u v = true → R v w = true → R u w = true)

/-- The search for `S4`, through the reflexive and transitive ones among these models. -/
def checkS4 (A : Fm α) : Bool := decide (∀ k < 2 ^ (parts A).card + 1,
  ∀ (R : Fin k → Fin k → Bool) (V : vars A → Fin k → Bool) (w : Fin k), preorderTest R = true →
    test R (extend A V) w A = true)

/-- A bounded model in which `A` fails gives one on `0, …, k - 1`. -/
lemma valid_of_test {W : Type u} [_root_.Finite W] (R : W → W → Prop) (A : Fm α)
    (h : ∀ (e : W ≃ Fin (Nat.card W)) (S : Fin (Nat.card W) → Fin (Nat.card W) → Bool),
      (∀ w v, R w v ↔ S (e w) (e v) = true) →
      ∀ V w, test S (extend A V) w A = true) : Valid R A := by
  classical
  intro V w
  let e : W ≃ Fin (Nat.card W) := Finite.equivFin W
  let S : Fin (Nat.card W) → Fin (Nat.card W) → Bool := fun a b => decide (R (e.symm a) (e.symm b))
  have r : ∀ w v, R w v ↔ S (e w) (e v) = true := fun w v => by simp [S]
  let U : vars A → Fin (Nat.card W) → Bool := fun p a => decide (e.symm a ∈ V p.1)
  refine (truth_transport e r A (fun p m w => ?_) w).mpr ((test_iff _ _ _ _).mp (h e S r U (e w)))
  simp [extend, m, U]

theorem checkK_correct (A : Fm α) : checkK A = true ↔ A ∈ (K : Set (Fm α)) := by
  simp only [checkK, decide_eq_true_eq]
  constructor
  · intro h
    refine ((partA A).out 1 3).mpr ?_
    intro W _ _ R c
    refine valid_of_test R A fun e S _ V w => ?_
    exact h _ (Nat.lt_succ_of_le c) S V w
  · exact fun h k _ R V w => (test_iff _ _ _ _).mpr (K_valid _ h _ w)

theorem checkS4_correct (A : Fm α) : checkS4 A = true ↔ A ∈ (S4 : Set (Fm α)) := by
  rw [checkS4, decide_eq_true_eq]
  constructor
  · intro h
    refine ((partB A).out 1 3).mpr ?_
    intro W _ _ R r t c
    refine valid_of_test R A fun e S s V w => ?_
    refine h _ (Nat.lt_succ_of_le c) S V w (decide_eq_true ⟨fun w => ?_, fun a b c x y => ?_⟩)
    · simpa using (s (e.symm w) (e.symm w)).mp (r _)
    · have := (s (e.symm a) (e.symm c)).mp (t _ (e.symm b) _ ((s _ _).mpr (by simpa using x))
        ((s _ _).mpr (by simpa using y)))
      simpa using this
  · exact fun h k _ R V w q => (test_iff _ _ _ _).mpr (S4_valid _ (of_decide_eq_true q).1
      (of_decide_eq_true q).2 h _ w)

/-- Membership in `K` is decidable, by the computable search `checkK`. -/
instance decidableK : DecidablePred (· ∈ (K : Set (Fm α))) :=
  fun A => decidable_of_iff _ (checkK_correct A)
/-- Membership in `S4` is decidable, by the computable search `checkS4`. -/
instance decidableS4 : DecidablePred (· ∈ (S4 : Set (Fm α))) :=
  fun A => decidable_of_iff _ (checkS4_correct A)

/-- `logic.modal.finite.proof`: parts (a) and (b) with the bound `2 ^ n`, where `n` is the number
of different parts of `A`, and the two decision procedures. -/
theorem finite (A : Fm α) :
    [A ∈ (K : Set (Fm α)),
      ∀ (W : Type u) [Nonempty W] (R : W → W → Prop), Valid R A,
      ∀ (W : Type u) [Nonempty W] [_root_.Finite W] (R : W → W → Prop),
        Nat.card W ≤ 2 ^ (parts A).card → Valid R A].TFAE ∧
    [A ∈ (S4 : Set (Fm α)),
      ∀ (W : Type u) [Nonempty W] (R : W → W → Prop), (∀ w, R w w) →
        (∀ u v w, R u v → R v w → R u w) → Valid R A,
      ∀ (W : Type u) [Nonempty W] [_root_.Finite W] (R : W → W → Prop), (∀ w, R w w) →
        (∀ u v w, R u v → R v w → R u w) →
        Nat.card W ≤ 2 ^ (parts A).card → Valid R A].TFAE ∧
    (checkK A = true ↔ A ∈ (K : Set (Fm α))) ∧ (checkS4 A = true ↔ A ∈ (S4 : Set (Fm α))) :=
  ⟨partA A, partB A, checkK_correct A, checkS4_correct A⟩
end theorem_

end Arche.Lessons.Modal.Finite
