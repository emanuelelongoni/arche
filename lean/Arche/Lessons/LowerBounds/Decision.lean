import Arche.Lessons.LowerBounds.Query

/-! Sensitivity, certificates, the degree and decision trees. -/

namespace Arche.Lessons.LowerBounds.Decision

open Finset Query

variable {n : ℕ}

/-- Step 1. All sensitive places at `x` lie in every certificate at `x`. -/
theorem step1 (f : Cube n → Bool) : s f ≤ C f := by
  refine Finset.sup_le fun x _ => ?_
  obtain ⟨S, hS, hc⟩ := C_spec f x
  refine (Finset.card_le_card fun i hi => ?_).trans hc
  by_contra h
  refine (Finset.mem_filter.1 hi).2 (hS _ fun j hj => ?_)
  exact Function.update_of_ne (fun e : j = i => h (e ▸ hj)) _ _

/-- The numbers at the nodes on the path of `x`. -/
def path : Tree n → Cube n → Finset (Fin n)
  | .leaf _, _ => ∅
  | .node i t₀ t₁, x => insert i (if x i then path t₁ x else path t₀ x)

theorem path_card (t : Tree n) (x : Cube n) : (path t x).card ≤ t.depth := by
  induction t with
  | leaf b => simp [path]
  | node i t₀ t₁ h₀ h₁ =>
    refine (Finset.card_insert_le _ _).trans ?_
    simp only [Tree.depth]
    cases x i <;> simp <;> omega

/-- An input that agrees with `x` on the path of `x` follows the same path. -/
theorem path_eval (t : Tree n) (x y : Cube n) (h : ∀ i ∈ path t x, y i = x i) :
    t.eval y = t.eval x := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ h₀ h₁ =>
    simp only [path, Finset.mem_insert, forall_eq_or_imp] at h
    simp only [Tree.eval, h.1]
    cases hx : x i <;> simp only [hx] at h
    · exact h₀ h.2
    · exact h₁ h.2

/-- Step 2. The path of an input is a certificate. -/
theorem step2 (f : Cube n → Bool) : C f ≤ D f := by
  obtain ⟨t, ht, hd⟩ := D_spec f
  refine C_le fun x => ⟨path t x, fun y hy => ?_, hd ▸ path_card t x⟩
  rw [← ht, ← ht]; exact path_eval t x y hy

/-- The paths to the leaves with the bit `1`, with the answers. -/
def onePaths : Tree n → List (List (Fin n × Bool))
  | .leaf true => [[]]
  | .leaf false => []
  | .node i t₀ t₁ => (onePaths t₀).map ((i, false) :: ·) ++ (onePaths t₁).map ((i, true) :: ·)

theorem onePaths_length (t : Tree n) : ∀ l ∈ onePaths t, l.length ≤ t.depth := by
  induction t with
  | leaf b => cases b <;> simp [onePaths]
  | node i t₀ t₁ h₀ h₁ =>
    intro l hl
    simp only [onePaths, List.mem_append, List.mem_map] at hl
    rcases hl with ⟨l', hl', rfl⟩ | ⟨l', hl', rfl⟩
    · have := h₀ l' hl'; simp only [List.length_cons, Tree.depth]; omega
    · have := h₁ l' hl'; simp only [List.length_cons, Tree.depth]; omega

/-- The product along a path is `1` for the inputs that reach the leaf and `0` for the others. The
sum of these products is `f`. -/
theorem onePaths_sum (t : Tree n) (x : Cube n) :
    ((onePaths t).map fun l => (l.map fun p => Query.bit (x p.1 == p.2)).prod).sum =
      Query.bit (t.eval x) := by
  induction t with
  | leaf b => cases b <;> simp [onePaths, Tree.eval, Query.bit]
  | node i t₀ t₁ h₀ h₁ =>
    simp only [onePaths, List.map_append, List.map_map, Function.comp_def, List.map_cons,
      List.prod_cons, List.sum_append, List.sum_map_mul_left, h₀, h₁, Tree.eval]
    cases x i <;> simp [Query.bit]

/-- Step 3. The sum over the leaves has a degree of at most `D(f)`. -/
theorem step3 (f : Cube n → Bool) : deg f ≤ D f := by
  obtain ⟨t, ht, hd⟩ := D_spec f
  rw [← hd]
  refine deg_le ?_
  have h := OfDegree.sum (k := t.depth)
    ((onePaths t).map fun l (x : Cube n) => (l.map fun p => Query.bit (x p.1 == p.2)).prod)
    fun g hg => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
      exact (ofDegree_path l).mono (onePaths_length t l hl)
  simp only [List.map_map, Function.comp_def, onePaths_sum, ht _] at h
  exact h

/-- Step 4, the rounds. `A` is the set of the places that have been read, and `a` holds the
answers. If every certificate with at most `C` elements at an input `y` with `f(y) = 0` that agrees
with the answers has at most `r` places outside `A`, then `r` more rounds are enough. -/
theorem rounds (f : Cube n → Bool) (r : ℕ) (A : Finset (Fin n)) (a : Cube n)
    (hA : ∀ y : Cube n, (∀ i ∈ A, y i = a i) → f y = false →
      ∀ T, IsCert f y T → T.card ≤ C f → (T \ A).card ≤ r) :
    ∃ t : Tree n, t.depth ≤ r * C f ∧ ∀ x : Cube n, (∀ i ∈ A, x i = a i) → t.eval x = f x := by
  induction r generalizing A a with
  | zero =>
    -- the certificate at `y` has been read completely
    by_cases h : ∃ y : Cube n, (∀ i ∈ A, y i = a i) ∧ f y = false
    · obtain ⟨y, hy, hfy⟩ := h
      obtain ⟨T, hT, hc⟩ := C_spec f y
      have hsub : T ⊆ A := by
        have := hA y hy hfy T hT hc
        rwa [Nat.le_zero, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at this
      refine ⟨.leaf false, Nat.zero_le _, fun x hx => ?_⟩
      rw [hT x fun i hi => (hx i (hsub hi)).trans (hy i (hsub hi)).symm, hfy]; rfl
    · refine ⟨.leaf true, Nat.zero_le _, fun x hx => ?_⟩
      have : f x ≠ false := fun h' => h ⟨x, hx, h'⟩
      simpa [Tree.eval] using (Bool.eq_true_of_not_eq_false this).symm
  | succ r ih =>
    by_cases h : ∃ z : Cube n, (∀ i ∈ A, z i = a i) ∧ f z = true
    swap
    · refine ⟨.leaf false, Nat.zero_le _, fun x hx => ?_⟩
      have : f x ≠ true := fun h' => h ⟨x, hx, h'⟩
      simpa [Tree.eval] using (Bool.eq_false_of_not_eq_true this).symm
    · obtain ⟨z, hz, hfz⟩ := h
      obtain ⟨S, hS, hSc⟩ := C_spec f z
      -- `b` holds the answers after the places in `S` have been read
      have hnext : ∀ b : Cube n, ∃ t : Tree n, t.depth ≤ r * C f ∧ ((∀ i ∈ A, b i = a i) →
          ∀ x : Cube n, (∀ i ∈ A ∪ S, x i = b i) → t.eval x = f x) := by
        intro b
        by_cases hb : ∀ i ∈ A, b i = a i
        swap
        · exact ⟨.leaf false, Nat.zero_le _, fun h => absurd h hb⟩
        obtain ⟨t, h1, h2⟩ := ih (A ∪ S) b fun y hy hfy T hT hTc => by
          have hyA : ∀ i ∈ A, y i = a i := fun i hi =>
            (hy i (Finset.mem_union_left _ hi)).trans (hb i hi)
          -- `S` contains a place `i ∈ T` with `z_i ≠ y_i`
          have hex : ∃ i ∈ T, i ∈ S ∧ z i ≠ y i := by
            by_contra hno
            push Not at hno
            let w : Cube n := fun i => if i ∈ S then z i else y i
            have h1 : f w = f z := hS w fun i hi => by simp [w, hi]
            have h2 : f w = f y := hT w fun i hi => by
              by_cases hiS : i ∈ S
              · simp [w, hiS, hno i hi hiS]
              · simp [w, hiS]
            rw [h1, hfz, hfy] at h2
            exact Bool.noConfusion h2
          obtain ⟨i, hiT, hiS, hne⟩ := hex
          -- this place has not been read before
          have hiA : i ∉ A := fun hi => hne ((hz i hi).trans (hyA i hi).symm)
          have hold := hA y hyA hfy T hT hTc
          have hlt : (T \ (A ∪ S)).card < (T \ A).card := by
            refine Finset.card_lt_card ⟨fun j hj => ?_, fun hh => ?_⟩
            · simp only [Finset.mem_sdiff, Finset.mem_union] at hj ⊢; tauto
            · have := hh (Finset.mem_sdiff.2 ⟨hiT, hiA⟩)
              simp [hiS] at this
          omega
        exact ⟨t, h1, fun _ => h2⟩
      choose k hk1 hk2 using hnext
      refine ⟨ask S.toList k a, ?_, fun x hx => ?_⟩
      · refine (ask_depth _ k a _ hk1).trans ?_
        rw [Finset.length_toList, add_mul, one_mul]; omega
      · rw [ask_eval]
        simp only [Finset.mem_toList]
        refine hk2 _ (fun i hi => ?_) x fun i hi => ?_
        · by_cases hiS : i ∈ S <;> simp [hiS, hx i hi]
        · rcases Finset.mem_union.1 hi with h | h
          · by_cases hiS : i ∈ S <;> simp [hiS, hx i h]
          · simp [h]

/-- Step 4. At most `C` rounds with at most `C` questions each. -/
theorem step4 (f : Cube n → Bool) : D f ≤ C f ^ 2 := by
  obtain ⟨t, h1, h2⟩ := rounds f (C f) ∅ (fun _ => false) fun y _ _ T _ hT => by simpa using hT
  rw [sq]
  exact (D_le fun x => h2 x (by simp)).trans h1

/-- `logic.lower-bounds.decision.proof`. (a) `s(f) ≤ C(f) ≤ D(f)`, (b) `deg f ≤ D(f)`,
(c) `D(f) ≤ C(f)²`. -/
theorem certificate (n : ℕ) (_hn : 1 ≤ n) (f : Cube n → Bool) :
    (s f ≤ C f ∧ C f ≤ D f) ∧ deg f ≤ D f ∧ D f ≤ C f ^ 2 :=
  ⟨⟨step1 f, step2 f⟩, step3 f, step4 f⟩

end Arche.Lessons.LowerBounds.Decision
