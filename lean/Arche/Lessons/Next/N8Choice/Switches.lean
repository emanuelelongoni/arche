import Arche.Lessons.MeasureTheory.Generator
import Arche.Lessons.Next.N12Chance.Endless

/-!
# A lamp with infinitely many switches

A position of the switches is a map `x : ι → Bool`, and `true` means up. A wiring is perfect if
moving one switch always changes the lamp. For the fair coins the positions of the switches
`0, 1, 2, …` are the sequences of `prob.chance.endless`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Arche.Lessons.Next.N8Choice.Switches

variable {ι : Type*} [DecidableEq ι]

/-- Move the switch `i`. -/
def move (i : ι) (x : ι → Bool) : ι → Bool := Function.update x i (!(x i))

/-- Moving any single switch changes the lamp. -/
def Perfect (f : (ι → Bool) → Bool) : Prop := ∀ x i, f (move i x) = !(f x)

/-- The switches at which two positions differ. -/
def diff (x p : ι → Bool) : Set ι := {i | x i ≠ p i}

/-- Two positions are close if they differ at finitely many switches only. -/
def close (ι : Type*) : Setoid (ι → Bool) where
  r x y := (diff x y).Finite
  iseqv :=
    { refl := fun x => by simp [diff]
      symm := fun {x y} h => by simpa only [diff, ne_comm] using h
      trans := fun {x y z} h k => (h.union k).subset fun i hi => by
        by_contra hc
        simp only [diff, mem_union, mem_ofPred_eq, not_or, not_not] at hc hi
        exact hi (hc.1.trans hc.2) }

/-- The class of positions that belongs to `K`. -/
def members (K : Quotient (close ι)) : Set (ι → Bool) := {x | Quotient.mk (close ι) x = K}

/-- The wirings for the positions of one class in which every move changes the lamp. -/
def Wirings (K : Quotient (close ι)) : Set (members K → Bool) :=
  {g | ∀ (x y : members K) (i : ι), y.1 = move i x.1 → g y = !(g x)}

lemma move_same (i : ι) (x : ι → Bool) : move i x i = !(x i) := by simp [move]

lemma move_ne {i j : ι} (h : j ≠ i) (x : ι → Bool) : move i x j = x j := by simp [move, h]

lemma move_move (i : ι) (x : ι → Bool) : move i (move i x) = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [move_same]
  · simp [move_ne h]

/-- Every move stays in one class. -/
lemma close_move (i : ι) (x : ι → Bool) : (close ι).r (move i x) x := by
  refine (finite_singleton i).subset fun j hj => ?_
  by_contra h
  exact hj (move_ne h x)

/-- A position close to `p` is reached from `p` by moving once each of the switches where it
differs. -/
lemma reach (p : ι → Bool) (Q : (ι → Bool) → Prop) (h0 : Q p)
    (hs : ∀ x i, (diff x p).Finite → Q x → Q (move i x)) (x : ι → Bool)
    (hx : (diff x p).Finite) : Q x := by
  suffices H : ∀ (s : Finset ι) (x : ι → Bool), (∀ i ∉ s, x i = p i) → Q x from
    H hx.toFinset x fun i hi => by simpa [diff] using hi
  intro s
  induction s using Finset.induction with
  | empty => intro x h; rwa [show x = p from funext fun i => h i (by simp)]
  | insert a s ha ih =>
    intro x h
    by_cases e : x a = p a
    · refine ih x fun i hi => ?_
      by_cases k : i = a
      · rw [k, e]
      · exact h i (by simp [k, hi])
    · have hm : ∀ i ∉ s, move a x i = p i := by
        intro i hi
        by_cases k : i = a
        · subst k
          rw [move_same]
          revert e; cases x i <;> cases p i <;> simp
        · rw [move_ne k]; exact h i (by simp [k, hi])
      have := hs _ a (s.finite_toSet.subset fun i hi => by
        by_contra k; exact hi (hm i k)) (ih _ hm)
      rwa [move_move] at this

/-- One move changes the number of the switches at which `x` differs from `p` by one. -/
lemma parity_move (p x : ι → Bool) (i : ι) (hx : (diff x p).Finite) :
    Even (diff (move i x) p).ncard ↔ ¬ Even (diff x p).ncard := by
  by_cases h : x i = p i
  · have e : diff (move i x) p = insert i (diff x p) := by
      ext j
      by_cases k : j = i
      · subst k; simp [diff, move_same, h]
      · simp [diff, move_ne k, k]
    rw [e, ncard_insert_of_notMem (by simp [diff, h]) hx, Nat.even_add_one]
  · have e : diff x p = insert i (diff (move i x) p) := by
      ext j
      by_cases k : j = i
      · subst k; simp [diff, h]
      · simp [diff, move_ne k, k]
    have hn : i ∉ diff (move i x) p := by
      simp only [diff, mem_ofPred_eq, move_same, not_not]
      revert h; cases x i <;> cases p i <;> simp
    rw [e, ncard_insert_of_notMem hn (hx.subset (e ▸ subset_insert _ _)), Nat.even_add_one,
      not_not]

/-! ### Step 1: finitely many switches -/

open Classical in
/-- The lamp is on if the number of switches that are up is even. -/
noncomputable def evenLamp (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide (Even {i | x i = true}.ncard)

open Classical in
/-- The lamp is on if the number of switches that are up is odd. -/
noncomputable def oddLamp (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide (Odd {i | x i = true}.ncard)

lemma odd_eq (n : ℕ) (x : Fin n → Bool) : oddLamp n x = !(evenLamp n x) := by
  simp [oddLamp, evenLamp, ← Nat.not_even_iff_odd]

lemma perfect_even (n : ℕ) : Perfect (evenLamp n) := by
  intro x i
  have e : ∀ y : Fin n → Bool, {i | y i = true} = diff y fun _ => false := fun y => by
    ext j; simp [diff]
  have := parity_move (fun _ => false) x i (toFinite _)
  simp only [evenLamp, e, this, decide_not]

/-- Part (c). -/
lemma finite_case (n : ℕ) : {f : (Fin n → Bool) → Bool | Perfect f} = {evenLamp n, oddLamp n} ∧
    evenLamp n ≠ oddLamp n := by
  have podd : Perfect (oddLamp n) := fun x i => by rw [odd_eq, odd_eq, perfect_even]
  -- the state in the first position decides everything
  have decides : ∀ f g : (Fin n → Bool) → Bool, Perfect f → Perfect g →
      f (fun _ => false) = g (fun _ => false) → f = g := fun f g hf hg h => funext fun x =>
    reach (fun _ => false) (fun x => f x = g x) h
      (fun x i _ hx => by rw [hf, hg, hx]) x (toFinite _)
  refine ⟨?_, fun h => ?_⟩
  · ext f
    constructor
    · intro hf
      by_cases h : f (fun _ => false) = evenLamp n fun _ => false
      · exact .inl (decides _ _ hf (perfect_even n) h)
      · refine .inr (decides _ _ hf podd ?_)
        rw [odd_eq]
        revert h
        cases f (fun _ => false) <;> cases evenLamp n (fun _ => false) <;> simp
    · rintro (rfl | rfl)
      · exact perfect_even n
      · exact podd
  · have := congrFun h fun _ => false
    rw [odd_eq] at this
    revert this; cases evenLamp n (fun _ => false) <;> simp

/-! ### Step 2: a choice from pairs -/

open Classical in
/-- For each class there are exactly two wirings. -/
lemma two_wirings (K : Quotient (close ι)) : (Wirings K).ncard = 2 := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep K
  set K := Quotient.mk (close ι) p
  have fin : ∀ x : members K, (diff x.1 p).Finite := fun x => Quotient.exact x.2
  let p' : members K := ⟨p, rfl⟩
  let u : members K → Bool := fun x => decide (Even (diff x.1 p).ncard)
  have hu : u ∈ Wirings K := by
    intro x y i e
    simp only [u, e, parity_move p x.1 i (fin x), decide_not]
  have hv : (fun x => !(u x)) ∈ Wirings K := fun x y i e => by simp only [hu x y i e]
  -- a wiring is determined by the state in `p`
  have decides : ∀ f ∈ Wirings K, ∀ g ∈ Wirings K, f p' = g p' → f = g := by
    intro f hf g hg h
    funext x
    refine reach p (fun x => ∀ hx : x ∈ members K, f ⟨x, hx⟩ = g ⟨x, hx⟩) (fun _ => h) ?_
      x.1 (fin x) x.2
    intro x i hx ih _
    have hxK : x ∈ members K := Quotient.sound (s := close ι) hx
    rw [hf ⟨x, hxK⟩ _ i rfl, hg ⟨x, hxK⟩ _ i rfl, ih hxK]
  rw [ncard_eq_two]
  refine ⟨u, fun x => !(u x), fun h => ?_, ?_⟩
  · have := congrFun h p'
    simp at this
  · ext f
    constructor
    · intro hf
      by_cases h : f p' = u p'
      · exact .inl (decides f hf u hu h)
      · refine .inr (decides f hf _ hv ?_)
        revert h; cases f p' <;> cases u p' <;> simp
    · rintro (rfl | rfl)
      · exact hu
      · exact hv

/-- The wiring that is put together from one wiring for each class. -/
def glue (c : ∀ K : Quotient (close ι), members K → Bool) (x : ι → Bool) : Bool :=
  c (Quotient.mk _ x) ⟨x, rfl⟩

lemma perfect_glue (c : ∀ K : Quotient (close ι), members K → Bool)
    (hc : ∀ K, c K ∈ Wirings K) : Perfect (glue c) := by
  intro x i
  have e : Quotient.mk (close ι) (move i x) = Quotient.mk (close ι) x :=
    Quotient.sound (close_move i x)
  have h : ∀ (K : Quotient (close ι)) (hK : move i x ∈ members K),
      glue c (move i x) = c K ⟨move i x, hK⟩ := by rintro _ rfl; rfl
  rw [h _ e]
  exact hc _ ⟨x, rfl⟩ _ i rfl

/-! ### Steps 3 and 4: the fair coins -/

open N12Chance N12Chance.Endless

/-- Every finite word of length `n` has the probability `2⁻ⁿ`: the coins are fair and
independent. -/
def Fair (P : Measure C) : Prop := ∀ (n : ℕ) (w : Fin n → Bool), P (cyl w) = 2⁻¹ ^ n

lemma flip_eq (k : ℕ) (x : C) : Endless.flip k x = move k x := by
  funext i
  by_cases h : i = k
  · subst h; exact (ite_eq_left rfl).trans (move_same i x).symm
  · exact (ite_eq_right h).trans (move_ne h x).symm

/-- The events that are given by the positions of the first `n` switches, for some `n`. -/
def early : Set (Set C) := {Z | ∃ (n : ℕ) (T : Set (Fin n → Bool)), Z = {x | start n x ∈ T}}

lemma univ_early : univ ∈ early := ⟨0, univ, by simp⟩

lemma inter_early : ∀ A ∈ early, ∀ B ∈ early, A ∩ B ∈ early := by
  rintro _ ⟨n, S, rfl⟩ _ ⟨m, T, rfl⟩
  refine ⟨max n m, {w | (fun i : Fin n => w ⟨i, by omega⟩) ∈ S ∧
    (fun i : Fin m => w ⟨i, by omega⟩) ∈ T}, ?_⟩
  rfl

lemma measurable_early {Z : Set C} (h : Z ∈ early) : MeasurableSet Z := by
  obtain ⟨n, T, rfl⟩ := h
  have : {x : C | start n x ∈ T} = ⋃ w ∈ T, cyl w := by ext x; simp [mem_cyl]
  rw [this]
  exact MeasurableSet.biUnion T.to_countable fun w _ => measurableSet_cyl w

lemma generate_early : (inferInstance : MeasurableSpace C) = MeasurableSpace.generateFrom early := by
  apply le_antisymm
  · refine MeasurableSpace.generateFrom_mono ?_
    rintro _ ⟨n, w, rfl⟩
    exact ⟨n, {w}, by ext x; simp [mem_cyl]⟩
  · exact MeasurableSpace.generateFrom_le fun Z hZ => measurable_early hZ

/-- The coins are fair, so moving a switch preserves the probability. -/
lemma preserving {P : Measure C} [IsProbabilityMeasure P] (hP : Fair P) (k : ℕ) :
    MeasurePreserving (Endless.flip k) P P := by
  have e : P = toss := eq_of_agree fun n w => by rw [hP, toss_cyl]
  refine ⟨measurable_flip k, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply (measurable_flip k) hA, ← image_flip, e, toss_invariant.2 k A hA]

/-- Step 3. -/
lemma half {P : Measure C} [IsProbabilityMeasure P] (hP : Fair P) {f : (ℕ → Bool) → Bool}
    (hf : Perfect f) (hS : NullMeasurableSet {x : C | f x = true} P) {Z : Set C}
    (hZ : Z ∈ early) : P ({x : C | f x = true} ∩ Z) = 2⁻¹ * P Z := by
  set S : Set C := {x : C | f x = true}
  have mZ := measurable_early hZ
  obtain ⟨n, T, rfl⟩ := hZ
  set Z : Set C := {x | start n x ∈ T}
  -- moving the next switch carries `Z` to `Z` and exchanges `S` with its complement
  have e : Endless.flip n ⁻¹' (S ∩ Z) = Z \ S := by
    ext x
    have h1 : Endless.flip n x ∈ S ↔ x ∉ S := by
      change f (Endless.flip n x) = true ↔ ¬ f x = true
      have : f (Endless.flip n x) = !(f x) := (congrArg f (flip_eq n x)).trans (hf x n)
      rw [this]; cases f x <;> simp
    have h2 : Endless.flip n x ∈ Z ↔ x ∈ Z := by
      have : start n (Endless.flip n x) = start n x := by
        funext i
        have := i.2
        simp [start, Endless.flip, this.ne]
      change start n (Endless.flip n x) ∈ T ↔ _
      rw [this]; rfl
    rw [mem_preimage, mem_inter_iff, h1, h2, and_comm]; rfl
  have eq : P (Z \ S) = P (S ∩ Z) := by
    rw [← e]
    exact (preserving hP n).measure_preimage (hS.inter mZ.nullMeasurableSet)
  have sum := measure_inter_add_sdiff₀ Z hS
  rw [eq, inter_comm Z S, ← two_mul] at sum
  rw [← sum, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- Part (b). -/
lemma no_event {P : Measure C} [IsProbabilityMeasure P] (hP : Fair P) {f : (ℕ → Bool) → Bool}
    (hf : Perfect f) : ¬ NullMeasurableSet {x : C | f x = true} P := by
  intro hS
  set S : Set C := {x : C | f x = true}
  have agree : P.restrict S = (2⁻¹ : ℝ≥0∞) • P := by
    have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • P) := ⟨by
      simp⟩
    refine (MeasureTheory.Generator.both univ_early inter_early).2 generate_early _ _
      inferInstance this fun Z hZ => ?_
    rw [Measure.restrict_apply (measurable_early hZ), inter_comm, half hP hf hS hZ]
    rfl
  -- for the set `S` itself
  have h1 : P S = 2⁻¹ * P S := by
    have := congrArg (fun μ : Measure C => μ S) agree
    simpa using this
  -- for the set of all positions
  have h2 : P S = 2⁻¹ := by
    have := congrArg (fun μ : Measure C => μ univ) agree
    simpa using this
  rw [h2] at h1
  have := congrArg ENNReal.toReal h1
  norm_num at this

/-- Certifies `x.set.choice.infinite-switch.solution`: (a) for each class of close positions there
are exactly two wirings, each choice of one of the two for every class gives a perfect wiring, and
so there is one; (b) for fair independent coins the set of the positions in which the lamp is on is
not an event, even up to a part of an event of probability zero; (c) with `n` switches the perfect
wirings are the even and the odd one, and these are different. -/
theorem infinite_switch :
    ((∀ K : Quotient (close ℕ), (Wirings K).ncard = 2) ∧
      (∀ c : ∀ K : Quotient (close ℕ), members K → Bool,
        (∀ K, c K ∈ Wirings K) → Perfect (glue c)) ∧
      ∃ f : (ℕ → Bool) → Bool, Perfect f) ∧
    ((∃ P : Measure C, IsProbabilityMeasure P ∧ Fair P) ∧
      ∀ P : Measure C, IsProbabilityMeasure P → Fair P → ∀ f : (ℕ → Bool) → Bool, Perfect f →
        ¬ NullMeasurableSet {x : C | f x = true} P) ∧
    ∀ n : ℕ, {f : (Fin n → Bool) → Bool | Perfect f} = {evenLamp n, oddLamp n} ∧
      evenLamp n ≠ oddLamp n := by
  refine ⟨⟨two_wirings, perfect_glue, ?_⟩, ⟨⟨toss, inferInstance, fun n w => toss_cyl w⟩,
    fun P _ hP f hf => no_event hP hf⟩, finite_case⟩
  have ne : ∀ K : Quotient (close ℕ), ∃ g, g ∈ Wirings K := fun K =>
    nonempty_of_ncard_ne_zero (by rw [two_wirings]; norm_num)
  choose c hc using ne
  exact ⟨_, perfect_glue c hc⟩

end Arche.Lessons.Next.N8Choice.Switches
