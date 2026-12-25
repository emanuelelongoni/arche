import Mathlib

/-!
# ana.cont.changing-places.proof

If two points of a space change places, a continuous real function has equal values at them at some
moment. So a space in which this can happen without a meeting has no continuous injective function
to the real line.
-/

open Set unitInterval
noncomputable section
namespace Arche.Lessons.ContinuousFunctions.ChangingPlaces

universe u

/-- Two points of `X` can change places without meeting. -/
def Exchange (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ p q : I → X, Continuous p ∧ Continuous q ∧ q 0 = p 1 ∧ q 1 = p 0 ∧ ∀ t, p t ≠ q t

section General
variable {X : Type u} [TopologicalSpace X]

/-- ana.cont.changing-places.proof, step 1, part (a). The difference changes its sign. -/
theorem collide {f : X → ℝ} (hf : Continuous f) {p q : I → X} (hp : Continuous p)
    (hq : Continuous q) (e0 : q 0 = p 1) (e1 : q 1 = p 0) : ∃ t, f (p t) = f (q t) := by
  let h : I → ℝ := fun t => f (q t) - f (p t)
  have ch : Continuous h := (hf.comp hq).sub (hf.comp hp)
  have e : h 1 = -h 0 := by simp [h, e0, e1]
  have z : ∃ t, h t = 0 := by
    rcases le_total (h 0) 0 with l | l
    · exact intermediate_value_univ 0 1 ch ⟨l, by linarith⟩
    · exact intermediate_value_univ 1 0 ch ⟨by linarith, l⟩
  obtain ⟨t, ht⟩ := z
  exact ⟨t, (sub_eq_zero.mp ht).symm⟩

/-- Step 2, part (b). -/
theorem not_injective (hX : Exchange X) {f : X → ℝ} (hf : Continuous f) :
    ¬ Function.Injective f := by
  obtain ⟨p, q, hp, hq, e0, e1, ne⟩ := hX
  obtain ⟨t, ht⟩ := collide hf hp hq e0 e1
  exact fun hi => ne t (hi ht)

/-- A space that contains a copy of `X` inherits the exchange. -/
theorem Exchange.map {Y : Type*} [TopologicalSpace Y] (hX : Exchange X) {j : X → Y}
    (hj : Continuous j) (hi : Function.Injective j) : Exchange Y := by
  obtain ⟨p, q, hp, hq, e0, e1, ne⟩ := hX
  exact ⟨j ∘ p, j ∘ q, hj.comp hp, hj.comp hq, congrArg j e0, congrArg j e1,
    fun t h => ne t (hi h)⟩

end General

/-- The unit circle in the plane. -/
abbrev TheCircle := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The first point of step 3: half a turn. -/
def turn (t : I) : TheCircle :=
  ⟨!₂[Real.cos (Real.pi * t), Real.sin (Real.pi * t)], by
    simp [EuclideanSpace.norm_eq]⟩

/-- Step 3. Half a turn at opposite points. -/
theorem circle : Exchange TheCircle := by
  have ct : Continuous turn := by
    unfold turn
    fun_prop
  refine ⟨turn, fun t => -turn t, ct, ct.neg, ?_, ?_, fun t h => ?_⟩
  · ext i; fin_cases i <;> simp [turn]
  · ext i; fin_cases i <;> simp [turn]
  · exact ne_neg_of_mem_unit_sphere ℝ (turn t) h

/-- Step 3. For `n ≥ 2` the space `ℝⁿ` contains a circle. -/
theorem space {n : ℕ} (hn : 2 ≤ n) : Exchange (EuclideanSpace ℝ (Fin n)) := by
  let j : TheCircle → EuclideanSpace ℝ (Fin n) := fun v =>
    WithLp.toLp 2 fun i => if i.1 = 0 then v.1 0 else if i.1 = 1 then v.1 1 else 0
  refine circle.map (j := j) ?_ ?_
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    split_ifs <;> fun_prop
  · intro v w h
    have h0 := congrArg (fun x => x.ofLp ⟨0, by omega⟩) h
    have h1 := congrArg (fun x => x.ofLp ⟨1, by omega⟩) h
    ext i
    fin_cases i
    · simpa [j] using h0
    · simpa [j] using h1

section Tripod
variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- Three segments with the common end `O`. -/
def tripod (O A B C : E) : Set E := segment ℝ O A ∪ segment ℝ O B ∪ segment ℝ O C

/-- The point at the distance `s` (as a part of the arm, cut off to `[0,1]`) from `O` to `A`. -/
private def arm (O A : E) (s : ℝ) : E := (max 0 (min 1 s)) • (A - O)

private lemma arm_mem (O A : E) (s : ℝ) : O + arm O A s ∈ segment ℝ O A := by
  rw [segment_eq_image']
  exact ⟨_, ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, rfl⟩

private lemma arm_zero (O A : E) {s : ℝ} (h : s ≤ 0) : arm O A s = 0 := by
  simp [arm, max_eq_left ((min_le_right 1 s).trans h)]

private lemma arm_one (O A : E) {s : ℝ} (h : 1 ≤ s) : arm O A s = A - O := by
  simp [arm, min_eq_left h]

/-- The first point at time `s` in `[0,6]`: from `A` through `O` to `C` until time 2, a rest at `C`
until time 4, from `C` through `O` to `B` until time 6. -/
private def first (O A B C : E) (s : ℝ) : E :=
  O + (arm O A (1 - s) + arm O C (min (s - 1) (5 - s)) + arm O B (s - 5))

/-- The second point: a rest at `B` until time 2, from `B` through `O` to `A` until time 4, a rest
at `A` until time 6. -/
private def second (O A B : E) (s : ℝ) : E := O + (arm O B (3 - s) + arm O A (s - 3))

private lemma first_early (O A B C : E) {s : ℝ} (h : s ≤ 2) :
    first O A B C s ∈ segment ℝ O A ∪ segment ℝ O C := by
  rw [first, arm_zero O B (by linarith : s - 5 ≤ 0), add_zero]
  rcases le_total s 1 with l | l
  · rw [arm_zero O C ((min_le_left _ _).trans (by linarith)), add_zero]
    exact .inl (arm_mem _ _ _)
  · rw [arm_zero O A (by linarith), zero_add]
    exact .inr (arm_mem _ _ _)

private lemma first_middle (O A B C : E) {s : ℝ} (h : 2 ≤ s) (h' : s ≤ 4) :
    first O A B C s = C := by
  rw [first, arm_zero O B (by linarith), arm_zero O A (by linarith),
    arm_one O C (le_min (by linarith) (by linarith))]
  abel

private lemma first_late (O A B C : E) {s : ℝ} (h : 4 ≤ s) :
    first O A B C s ∈ segment ℝ O C ∪ segment ℝ O B := by
  rw [first, arm_zero O A (by linarith), zero_add]
  rcases le_total s 5 with l | l
  · rw [arm_zero O B (by linarith), add_zero]
    exact .inl (arm_mem _ _ _)
  · rw [arm_zero O C ((min_le_right _ _).trans (by linarith)), zero_add]
    exact .inr (arm_mem _ _ _)

private lemma second_early (O A B : E) {s : ℝ} (h : s ≤ 2) : second O A B s = B := by
  rw [second, arm_one O B (by linarith), arm_zero O A (by linarith)]
  abel

private lemma second_mem (O A B : E) (s : ℝ) :
    second O A B s ∈ segment ℝ O B ∪ segment ℝ O A := by
  rw [second]
  rcases le_total s 3 with l | l
  · rw [arm_zero O A (by linarith), add_zero]
    exact .inl (arm_mem _ _ _)
  · rw [arm_zero O B (by linarith), zero_add]
    exact .inr (arm_mem _ _ _)

private lemma second_late (O A B : E) {s : ℝ} (h : 4 ≤ s) : second O A B s = A := by
  rw [second, arm_zero O B (by linarith), arm_one O A (by linarith)]
  abel

private lemma end_not_mem {O P Q : E} (hP : P ≠ O) (h : segment ℝ O P ∩ segment ℝ O Q = {O}) :
    P ∉ segment ℝ O Q := fun m =>
  hP (h.subset ⟨right_mem_segment ℝ O P, m⟩)

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- Step 4. In every tripod two points can change places; the free arm is the siding. -/
theorem tripod_exchange {O A B C : E} (hA : A ≠ O) (hB : B ≠ O) (hC : C ≠ O)
    (hAB : segment ℝ O A ∩ segment ℝ O B = {O}) (hAC : segment ℝ O A ∩ segment ℝ O C = {O})
    (hBC : segment ℝ O B ∩ segment ℝ O C = {O}) : Exchange (tripod O A B C) := by
  have hBA := inter_comm (segment ℝ O A) _ ▸ hAB
  have hCA := inter_comm (segment ℝ O A) _ ▸ hAC
  have hCB := inter_comm (segment ℝ O B) _ ▸ hBC
  have m1 (s : ℝ) : first O A B C s ∈ tripod O A B C := by
    rcases le_total s 2 with l | l
    · rcases first_early O A B C l with h | h
      · exact .inl (.inl h)
      · exact .inr h
    rcases le_total s 4 with l' | l'
    · rw [first_middle O A B C l l']
      exact .inr (right_mem_segment ℝ O C)
    · rcases first_late O A B C l' with h | h
      · exact .inr h
      · exact .inl (.inr h)
  have m2 (s : ℝ) : second O A B s ∈ tripod O A B C := by
    rcases second_mem O A B s with h | h
    · exact .inl (.inr h)
    · exact .inl (.inl h)
  have apart (s : ℝ) : first O A B C s ≠ second O A B s := by
    intro e
    rcases le_total s 2 with l | l
    · rw [second_early O A B l] at e
      rcases e ▸ first_early O A B C l with h | h
      · exact end_not_mem hB hBA h
      · exact end_not_mem hB hBC h
    rcases le_total s 4 with l' | l'
    · rw [first_middle O A B C l l'] at e
      rcases e ▸ second_mem O A B s with h | h
      · exact end_not_mem hC hCB h
      · exact end_not_mem hC hCA h
    · rw [second_late O A B l'] at e
      rcases e ▸ first_late O A B C l' with h | h
      · exact end_not_mem hA hAC h
      · exact end_not_mem hA hAB h
  have f0 : first O A B C 0 = A := by
    rw [first, arm_one O A (by norm_num), arm_zero O C (by norm_num), arm_zero O B (by norm_num)]
    abel
  have f6 : first O A B C 6 = B := by
    rw [first, arm_zero O A (by norm_num), arm_zero O C (by norm_num), arm_one O B (by norm_num)]
    abel
  refine ⟨fun t => ⟨first O A B C (6 * t), m1 _⟩, fun t => ⟨second O A B (6 * t), m2 _⟩,
    ?_, ?_, ?_, ?_, fun t h => apart _ (congrArg Subtype.val h)⟩
  · unfold first arm; fun_prop
  · unfold second arm; fun_prop
  · apply Subtype.ext
    simp [second_early O A B (by norm_num : (0 : ℝ) ≤ 2), f6]
  · apply Subtype.ext
    simp [second_late O A B (by norm_num : (4 : ℝ) ≤ 6), f0]

end Tripod

/-- The letter T in the plane: a tripod with the ends `(-1,0)`, `(1,0)`, `(0,-1)`. -/
abbrev letterT : Set (ℝ × ℝ) := tripod (0, 0) (-1, 0) (1, 0) (0, -1)

/-- The hypotheses on a tripod hold for the letter T. -/
theorem letterT_exchange : Exchange letterT := by
  refine tripod_exchange (by simp) (by simp) (by simp) ?_ ?_ ?_ <;>
  · apply Subset.antisymm
    · rintro ⟨x, y⟩ ⟨h, h'⟩
      rw [segment_eq_image'] at h h'
      obtain ⟨s, hs, e⟩ := h
      obtain ⟨t, ht, e'⟩ := h'
      simp only [Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, smul_eq_mul]
        at e e'
      have := hs.1
      have := ht.1
      simp only [mem_singleton_iff, Prod.mk.injEq]
      constructor <;> linarith [e.1, e.2, e'.1, e'.2]
    · rintro _ rfl
      exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

/-- Step 5, part (d). The identity is continuous and injective. -/
theorem interval (S : Set ℝ) (_ : S.OrdConnected) : ¬ Exchange S := fun h =>
  not_injective h continuous_subtypeVal Subtype.val_injective

private lemma no {X : Type*} [TopologicalSpace X] (h : Exchange X) :
    Exchange X ∧ ¬ ∃ f : X → ℝ, Continuous f ∧ Function.Injective f :=
  ⟨h, fun ⟨_, hf, hi⟩ => not_injective h hf hi⟩

/-- ana.cont.changing-places.proof. Parts (a) to (d). -/
theorem changingPlaces :
    (∀ (X : Type u) [TopologicalSpace X] (f : X → ℝ), Continuous f →
      (∀ p q : I → X, Continuous p → Continuous q → q 0 = p 1 → q 1 = p 0 →
        ∃ t, f (p t) = f (q t)) ∧
      (Exchange X → ¬ Function.Injective f)) ∧
    (Exchange TheCircle ∧ ¬ ∃ f : TheCircle → ℝ, Continuous f ∧ Function.Injective f) ∧
    (∀ n : ℕ, 2 ≤ n → Exchange (EuclideanSpace ℝ (Fin n)) ∧
      ¬ ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, Continuous f ∧ Function.Injective f) ∧
    (∀ (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
      [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (O A B C : E),
      A ≠ O → B ≠ O → C ≠ O →
      segment ℝ O A ∩ segment ℝ O B = {O} → segment ℝ O A ∩ segment ℝ O C = {O} →
      segment ℝ O B ∩ segment ℝ O C = {O} →
      Exchange (tripod O A B C) ∧
        ¬ ∃ f : tripod O A B C → ℝ, Continuous f ∧ Function.Injective f) ∧
    (Exchange letterT ∧ ¬ ∃ f : letterT → ℝ, Continuous f ∧ Function.Injective f) ∧
    (∀ S : Set ℝ, S.OrdConnected → ¬ Exchange S) := by
  exact ⟨fun X _ f hf => ⟨fun p q hp hq e0 e1 => collide hf hp hq e0 e1,
      fun h => not_injective h hf⟩,
    no circle, fun n hn => no (space hn),
    fun E _ _ _ _ _ O A B C hA hB hC hAB hAC hBC => no (tripod_exchange hA hB hC hAB hAC hBC),
    no letterT_exchange, interval⟩

end Arche.Lessons.ContinuousFunctions.ChangingPlaces
