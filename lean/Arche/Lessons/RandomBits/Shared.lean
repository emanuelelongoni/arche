import Arche.Lessons.Complexity.Machine
import Arche.Lessons.LowerBounds.Shannon

/-!
# Random bits: common definitions

The classes `PTime` and `BPP` for the Turing machines of `Complexity.Machine`, the code of a pair
of words, uniform probability on a finite set, and a small calculus for building circuits: `Avail
s S` says that some circuit with at most `s` gates has all functions of `S` among its entries.
-/

namespace Arche.Lessons.RandomBits.Shared

open Arche.Lessons.Complexity.Machine Arche.Lessons.LowerBounds.Shannon

/-! ### Words, pairs and the two classes -/

abbrev Word := List Bool

/-- The function `C (n + 1) ^ k`. -/
def poly (C k n : ℕ) : ℕ := C * (n + 1) ^ k

/-- `P`: a deterministic machine with several tapes decides the problem, and no computation has
more than `C (|x| + 1) ^ k` steps. -/
def PTime : Set (Set Word) :=
  {L | ∃ (M : TM) (C k : ℕ), M.Decides L ∧ ∀ x f N, M.Comp x f N → N ≤ poly C k x.length}

/-- Each letter is doubled. -/
def twice (x : Word) : Word := x.flatMap fun b => [b, b]

/-- The pair `(x, w)` as a word: `x` with doubled letters, then `01`, then `w`. -/
def pair (x w : Word) : Word := twice x ++ false :: true :: w

lemma length_twice (x : Word) : (twice x).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons b x ih => simp only [twice, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢; omega

lemma length_pair (x w : Word) : (pair x w).length = 2 * x.length + 2 + w.length := by
  simp only [pair, List.length_append, length_twice, List.length_cons]; omega

lemma pair_inj {x x' w w' : Word} (h : pair x w = pair x' w') : x = x' ∧ w = w' := by
  induction x generalizing x' with
  | nil =>
    cases x' with
    | nil => simpa [pair, twice] using h
    | cons b x' => cases b <;> simp [pair, twice] at h
  | cons a x ih =>
    cases x' with
    | nil => cases a <;> simp [pair, twice] at h
    | cons b x' =>
      have h' : a = b ∧ pair x w = pair x' w' := by simpa [pair, twice] using h
      obtain ⟨rfl, rfl⟩ := ih h'.2
      exact ⟨by rw [h'.1], rfl⟩

open Classical in
/-- The probability of `A` for a uniform element of the finite set `Ω`. -/
noncomputable def chance {Ω : Type} [Fintype Ω] (A : Ω → Prop) : ℝ :=
  (Finset.univ.filter A).card / Fintype.card Ω

/-- The two conditions in the definition of `BPP`, for the test `R` and `m n` random bits. -/
def Coins (L R : Set Word) (m : ℕ → ℕ) : Prop := ∀ x : Word,
  (x ∈ L → 2 / 3 ≤ chance fun w : Cube (m x.length) => pair x (List.ofFn w) ∈ R) ∧
  (x ∉ L → (chance fun w : Cube (m x.length) => pair x (List.ofFn w) ∈ R) ≤ 1 / 3)

/-- The class `BPP`. -/
def BPP : Set (Set Word) :=
  {L | ∃ R ∈ PTime, ∃ C k : ℕ, 1 ≤ C ∧ Coins L R (poly C k)}

/-- The answer of the test `R` at `x` with the random bits `w` is wrong. -/
def Wrong (L R : Set Word) (x w : Word) : Prop := ¬ (pair x w ∈ R ↔ x ∈ L)

/-! ### Uniform probability -/

section chance
variable {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']

lemma chance_eq (A : Ω → Prop) [DecidablePred A] :
    chance A = (Finset.univ.filter A).card / Fintype.card Ω := by
  unfold chance; congr!

lemma chance_mono {A B : Ω → Prop} (h : ∀ w, A w → B w) : chance A ≤ chance B := by
  classical
  unfold chance
  gcongr
  exact h _

lemma chance_not [Nonempty Ω] (A : Ω → Prop) : (chance fun w => ¬ A w) = 1 - chance A := by
  classical
  rw [chance_eq, chance_eq]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) A
  have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq this]
  rw [Finset.card_univ] at h
  exact_mod_cast (add_comm _ _).trans h

/-- The probability of a union is at most the sum. -/
lemma chance_union {ι : Type} [Fintype ι] (A : ι → Ω → Prop) :
    (chance fun w => ∃ i, A i w) ≤ ∑ i, chance (A i) := by
  classical
  simp only [chance_eq]
  rw [← Finset.sum_div]
  gcongr
  have : (Finset.univ.filter fun w => ∃ i, A i w) =
      Finset.univ.biUnion fun i => Finset.univ.filter (A i) := by ext; simp
  rw [this]
  exact_mod_cast Finset.card_biUnion_le

lemma exists_of_chance [Nonempty Ω] {A : Ω → Prop} (h : chance A < 1) : ∃ w, ¬ A w := by
  classical
  by_contra! k
  have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [chance, k, this] at h

lemma chance_equiv (e : Ω ≃ Ω') (A : Ω' → Prop) : (chance fun w => A (e w)) = chance A := by
  classical
  unfold chance
  rw [Fintype.card_congr e]
  congr 2
  exact Finset.card_bij (fun w _ => e w) (by simp) (by simp)
    fun b hb => ⟨e.symm b, by simpa using hb, by simp⟩

/-- If the probability is at most `ε` for each value of the second part, then it is at most `ε`. -/
lemma chance_slices {A : Ω × Ω' → Prop} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ b, (chance fun a => A (a, b)) ≤ ε) : chance A ≤ ε := by
  classical
  rcases isEmpty_or_nonempty Ω with _ | _
  · simpa [chance] using hε
  rcases isEmpty_or_nonempty Ω' with _ | _
  · simpa [chance] using hε
  have p : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have p' : (0 : ℝ) < Fintype.card Ω' := by exact_mod_cast Fintype.card_pos
  unfold chance at h ⊢
  have count : (Finset.univ.filter A).card =
      ∑ b, (Finset.univ.filter fun a => A (a, b)).card := by
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type_right]
  rw [count, Fintype.card_prod, div_le_iff₀ (by push_cast; positivity)]
  push_cast
  calc _ ≤ ∑ _b : Ω', ε * Fintype.card Ω :=
        Finset.sum_le_sum fun b _ => (div_le_iff₀ p).mp (h b)
    _ = _ := by simp; ring

/-- The second part does not matter. -/
lemma chance_fst [Nonempty Ω'] (A : Ω → Prop) :
    (chance fun p : Ω × Ω' => A p.1) = chance A := by
  classical
  have p' : (Fintype.card Ω' : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold chance
  have : (Finset.univ.filter fun p : Ω × Ω' => A p.1) =
      (Finset.univ.filter A) ×ˢ Finset.univ := by ext; simp
  rw [this, Finset.card_product, Fintype.card_prod, Finset.card_univ]
  push_cast
  exact mul_div_mul_right _ _ p'

end chance

/-- In both cases a wrong answer has probability at most `1/3`. -/
lemma Coins.wrong {L R : Set Word} {m : ℕ → ℕ} (h : Coins L R m) (x : Word) :
    (chance fun w : Cube (m x.length) => Wrong L R x (List.ofFn w)) ≤ 1 / 3 := by
  by_cases hx : x ∈ L
  · simp only [Wrong, hx, iff_true]
    rw [chance_not]
    linarith [(h x).1 hx]
  · simp only [Wrong, hx, iff_false, not_not]
    exact (h x).2 hx

/-! ### A calculus of circuits -/

section circuits
variable {n : ℕ} {s : ℕ} {S : Set (Cube n → Bool)}

/-- The functions of `S` occur among the variables and the gates of one circuit with at most `s`
gates. -/
def Avail (s : ℕ) (S : Set (Cube n → Bool)) : Prop :=
  ∃ r ≤ s, ∃ c : Circuit n r, ∀ f ∈ S, ∃ u : Fin n ⊕ Fin r, ∀ x, Sum.elim x (c.val x) u = f x

lemma avail_vars : Avail 0 (Set.range fun (i : Fin n) (x : Cube n) => x i) :=
  ⟨0, le_rfl, .nil, by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, fun _ => rfl⟩⟩

lemma Avail.mono {s' : ℕ} {S' : Set (Cube n → Bool)} (h : Avail s S) (hs : s ≤ s')
    (hS : S' ⊆ S) : Avail s' S' := by
  obtain ⟨r, hr, c, hc⟩ := h
  exact ⟨r, hr.trans hs, c, fun f hf => hc f (hS hf)⟩

/-- One more gate. -/
lemma Avail.gate (h : Avail s S) (β : Bool → Bool → Bool) {f g : Cube n → Bool} (hf : f ∈ S)
    (hg : g ∈ S) : Avail (s + 1) (insert (fun x => β (f x) (g x)) S) := by
  obtain ⟨r, hr, c, hc⟩ := h
  obtain ⟨u, hu⟩ := hc f hf
  obtain ⟨v, hv⟩ := hc g hg
  refine ⟨r + 1, by omega, .snoc c (β, u, v), ?_⟩
  rintro e (rfl | he)
  · refine ⟨.inr (Fin.last r), fun x => ?_⟩
    simp only [Sum.elim_inr, Circuit.val, Fin.snoc_last, hu, hv]
  · obtain ⟨w, hw⟩ := hc e he
    refine ⟨w.map id Fin.castSucc, fun x => ?_⟩
    rw [← hw x]
    cases w with
    | inl i => rfl
    | inr j => simp only [Sum.map_inr, Sum.elim_inr, Circuit.val, Fin.snoc_castSucc]

/-- A whole circuit whose variables are connected with entries that exist already. -/
lemma Avail.wire {k r : ℕ} (h : Avail s S) (c : Circuit k r) (fs : Fin k → Cube n → Bool)
    (hf : ∀ i, fs i ∈ S) :
    Avail (s + r) (S ∪ Set.range fun (j : Fin r) (x : Cube n) => c.val (fun i => fs i x) j) := by
  induction c with
  | nil =>
    refine h.mono le_rfl ?_
    rintro f (hf | ⟨j, -⟩)
    · exact hf
    · exact j.elim0
  | @snoc r c g ih =>
    have look : ∀ u : Fin k ⊕ Fin r, (fun x => Sum.elim (fun i => fs i x)
        (c.val fun i => fs i x) u) ∈
        S ∪ Set.range fun (j : Fin r) (x : Cube n) => c.val (fun i => fs i x) j := by
      rintro (i | j)
      · exact .inl (hf i)
      · exact .inr ⟨j, rfl⟩
    refine (ih.gate g.1 (look g.2.1) (look g.2.2)).mono (by omega) ?_
    rintro f (hf | ⟨j, rfl⟩)
    · exact .inr (.inl hf)
    · refine Fin.lastCases (.inl ?_) (fun j => .inr (.inr ⟨j, ?_⟩)) j
      · funext x; simp only [Circuit.val, Fin.snoc_last]
      · funext x; simp only [Circuit.val, Fin.snoc_castSucc]

lemma Avail.wireFn {k r : ℕ} (h : Avail s S) {F : Cube k → Bool} (hF : HasCircuit F r)
    (fs : Fin k → Cube n → Bool) (hf : ∀ i, fs i ∈ S) :
    Avail (s + r) (insert (fun x => F fun i => fs i x) S) := by
  obtain ⟨r, rfl, c, hc⟩ := hF
  refine (h.wire c fs hf).mono le_rfl ?_
  rintro f (rfl | hf)
  · exact .inr ⟨Fin.last r, funext fun x => hc _⟩
  · exact .inl hf

/-- The function that is wanted becomes the last gate. -/
lemma Avail.out (h : Avail s S) {f : Cube n → Bool} (hf : f ∈ S) :
    ∃ s' ≤ s + 1, HasCircuit f s' := by
  obtain ⟨r, hr, c, hc⟩ := h
  obtain ⟨u, hu⟩ := hc f hf
  refine ⟨r + 1, by omega, r, rfl, .snoc c (fun a _ => a, u, u), fun x => ?_⟩
  simp only [Circuit.val, Fin.snoc_last, hu]

/-- `N` rounds with `K` gates each. -/
lemma Avail.rounds {K N : ℕ} (I : ℕ → Set (Cube n → Bool))
    (step : ∀ i < N, ∀ s, Avail s (I i) → Avail (s + K) (I (i + 1))) (h : Avail s (I 0)) :
    Avail (s + N * K) (I N) := by
  induction N with
  | zero => simpa using h
  | succ N ih =>
    refine (step N (by omega) _ (ih fun i hi => step i (by omega))).mono ?_ subset_rfl
    rw [Nat.succ_mul]; omega

/-- `N` independent additions with `K` gates each. -/
lemma Avail.each {K N : ℕ} (G : Fin N → Set (Cube n → Bool)) (h : Avail s S)
    (step : ∀ i s S', S ⊆ S' → Avail s S' → Avail (s + K) (S' ∪ G i)) :
    Avail (s + N * K) (S ∪ ⋃ i, G i) := by
  have := Avail.rounds (s := s) (K := K) (N := N)
    (fun j => S ∪ {f | ∃ i : Fin N, i.val < j ∧ f ∈ G i}) (fun j hj s hs => by
      refine (step ⟨j, hj⟩ s _ Set.subset_union_left hs).mono le_rfl ?_
      rintro f (hf | ⟨i, hi, hf⟩)
      · exact .inl (.inl hf)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l | l
        · exact .inl (.inr ⟨i, l, hf⟩)
        · exact .inr (by rwa [show (⟨j, hj⟩ : Fin N) = i from Fin.ext l.symm]))
    (h.mono le_rfl (by rintro f (hf | ⟨i, hi, -⟩); exacts [hf, absurd hi (by omega)]))
  refine this.mono le_rfl ?_
  rintro f (hf | hf)
  · exact .inl hf
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hf
    exact .inr ⟨i, i.2, hi⟩

variable {A B : Type}

open Classical in
/-- The bits that describe a value `Y x` in a finite set: one bit for each possible value. -/
noncomputable def Bits (Y : Cube n → A) : Set (Cube n → Bool) := Set.range fun a x => decide (Y x = a)

/-- `Y x` is a fixed function of `k` bits from `S`. -/
def Reads (S : Set (Cube n → Bool)) (k : ℕ) (Y : Cube n → A) : Prop :=
  ∃ fs : Fin k → Cube n → Bool, (∀ i, fs i ∈ S) ∧
    ∃ φ : Cube k → A, ∀ x, φ (fun i => fs i x) = Y x

lemma Reads.mono {S' : Set (Cube n → Bool)} {k : ℕ} {Y : Cube n → A} (h : Reads S k Y)
    (hS : S ⊆ S') : Reads S' k Y := by
  obtain ⟨fs, hf, φ, e⟩ := h
  exact ⟨fs, fun i => hS (hf i), φ, e⟩

lemma Reads.map {k : ℕ} {Y : Cube n → A} (h : Reads S k Y) (F : A → B) :
    Reads S k fun x => F (Y x) := by
  obtain ⟨fs, hf, φ, e⟩ := h
  exact ⟨fs, hf, F ∘ φ, fun x => congrArg F (e x)⟩

lemma Reads.prod {k l : ℕ} {Y : Cube n → A} {Z : Cube n → B} (h : Reads S k Y)
    (h' : Reads S l Z) : Reads S (k + l) fun x => (Y x, Z x) := by
  obtain ⟨fs, hf, φ, e⟩ := h
  obtain ⟨gs, hg, ψ, d⟩ := h'
  refine ⟨Fin.append fs gs, fun i => ?_, fun v => (φ fun i => v (Fin.castAdd l i),
    ψ fun i => v (Fin.natAdd k i)), fun x => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact hf i
    · rw [Fin.append_right]; exact hg i
  · simp only [Fin.append_left, Fin.append_right, e, d]

/-- A constant needs no information. -/
lemma Reads.const (hS : S.Nonempty) (k : ℕ) (a : A) : Reads S k fun _ => a :=
  ⟨fun _ => hS.some, fun _ => hS.some_mem, fun _ => a, fun _ => rfl⟩

/-- One bit. -/
lemma Reads.bit {f : Cube n → Bool} (hf : f ∈ S) : Reads S 1 f :=
  ⟨fun _ => f, fun _ => hf, fun v => v 0, fun _ => rfl⟩

lemma Reads.of_bits [Finite A] [Nonempty A] {Y : Cube n → A} (h : Bits Y ⊆ S) :
    Reads S (Nat.card A) Y := by
  classical
  let e := Finite.equivFin A
  refine ⟨fun i x => decide (Y x = e.symm i), fun i => ?_,
    fun v => if h : ∃ i, v i = true then e.symm h.choose else Classical.arbitrary A, fun x => ?_⟩
  · have := h ⟨e.symm i, rfl⟩
    convert this
  · have ex : ∃ i, decide (Y x = e.symm i) = true := ⟨e (Y x), by simp⟩
    refine (dite_eq_left ex).trans ?_
    exact (of_decide_eq_true ex.choose_spec).symm

/-- A value that is a function of `k` bits is computed with a fixed number of gates: for each of
its bits part (b) of the theorem of Shannon gives a circuit. -/
lemma Avail.value [Finite A] {k : ℕ} (hk : 1 ≤ k) {Y : Cube n → A} (h : Avail s S)
    (hY : Reads S k Y) : Avail (s + Nat.card A * 2 ^ (k + 1)) (S ∪ Bits Y) := by
  classical
  let e := Finite.equivFin A
  refine (h.each (K := 2 ^ (k + 1)) (fun i => {fun x => decide (Y x = e.symm i)})
    fun i s S' hS hs => ?_).mono le_rfl ?_
  · obtain ⟨fs, hf, φ, d⟩ := hY.mono hS
    obtain ⟨r, hr, hc⟩ := partB k hk fun v => decide (φ v = e.symm i)
    refine (hs.wireFn hc fs hf).mono (Nat.add_le_add_left (hr.trans (Nat.sub_le _ _)) _) ?_
    rintro f (hf | hf)
    · exact .inr hf
    · refine .inl ?_
      rw [Set.mem_singleton_iff.mp hf]
      funext x; simp only [d]
  · rintro f (hf | ⟨a, rfl⟩)
    · exact .inl hf
    · refine .inr (Set.mem_iUnion.mpr ⟨e a, ?_⟩)
      rw [Set.mem_singleton_iff]
      funext x; simp

end circuits

end Arche.Lessons.RandomBits.Shared
