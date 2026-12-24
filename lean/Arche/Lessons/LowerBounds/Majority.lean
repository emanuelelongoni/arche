import Arche.Lessons.LowerBounds.ParityCircuits
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! The majority does not belong to `AC⁰`. With threshold gates the parity has small circuits of
depth `3`. -/

namespace Arche.Lessons.LowerBounds.Majority

open Finset WideCircuit

variable {n m : ℕ}

/-- `M_n(x) = 1` if at least `n/2` of the `n` bits are `1`. -/
def maj (n : ℕ) (x : Cube n) : Bool := decide ((n : ℚ) / 2 ≤ ones x)

/-- `T_k(x) = 1` if at least `k` of the bits are `1`. -/
def thr (k : ℕ) (x : Cube n) : Bool := decide (k ≤ ones x)

/-! ### From the majority to all thresholds, and to the parity -/

/-- Behind `x` stand `n - k` ones and `k` zeros. -/
def padded (k : ℕ) (x : Cube n) : Cube (n + n) :=
  Fin.append x fun i : Fin n => decide ((i : ℕ) < n - k)

theorem ones_padded (k : ℕ) (x : Cube n) : ones (padded k x) = ones x + (n - k) := by
  have h : ∀ {a : ℕ} (z : Cube a), ones z = ∑ i, if z i = true then 1 else 0 := fun z => by
    simp [ones]
  rw [h, Fin.sum_univ_add, h x]
  congr 1
  · simp [padded]
  · simp only [padded, Fin.append_right, decide_eq_true_eq]
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < n - k then 1 else 0) n, ← Finset.card_filter]
    have : (range n).filter (fun i => i < n - k) = range (n - k) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, card_range]

theorem thr_eq_maj {k : ℕ} (hk : k ≤ n) (x : Cube n) : thr k x = maj (n + n) (padded k x) := by
  unfold thr maj
  rw [ones_padded, decide_eq_decide]
  rw [show ((n + n : ℕ) : ℚ) / 2 = (n : ℚ) by push_cast; ring, Nat.cast_le]
  omega

theorem ones_le (x : Cube n) : ones x ≤ n := by
  simpa [ones] using Finset.card_le_univ (univ.filter fun i => x i = true)

theorem thr_top (x : Cube n) : thr (n + 1) x = false := by
  have := ones_le x
  simp only [thr, decide_eq_false_iff_not]; omega

/-- The odd numbers up to `n`. -/
def odds (n : ℕ) : Finset ℕ := (range (n + 1)).filter Odd

theorem parity_eq (x : Cube n) :
    parity n x = decide (∃ k ∈ odds n, (thr k x && !thr (k + 1) x) = true) := by
  unfold parity
  rw [decide_eq_decide]
  simp only [odds, Finset.mem_filter, Finset.mem_range, thr, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · intro h
    exact ⟨ones x, ⟨by have := ones_le x; omega, h⟩, le_rfl, by omega⟩
  · rintro ⟨k, ⟨-, hk⟩, h1, h2⟩
    rwa [show ones x = k by omega]

/-! ### New entries behind a list of entries with the values `v` and the depths `δ` -/

/-- Some entry has the value `g` and a depth of at most `e`. -/
def Avail (v : Cube n → Fin m → Bool) (δ : Fin m → ℕ) (p : (Cube n → Bool) × ℕ) : Prop :=
  ∃ i, (∀ x, v x i = p.1 x) ∧ δ i ≤ p.2

/-- An entry with at most `a` gates can be added that has the value `g` and a depth of at most
`e`. -/
def Addable (v : Cube n → Fin m → Bool) (δ : Fin m → ℕ) (a : ℕ) (p : (Cube n → Bool) × ℕ) : Prop :=
  ∃ E : Entry n m, (∀ x, E.val x (v x) = p.1 x) ∧ E.depth δ ≤ p.2 ∧ E.gates ≤ a

variable {v : Cube n → Fin m → Bool} {δ : Fin m → ℕ}

theorem add_neg {g : Cube n → Bool} {e : ℕ} (h : Avail v δ (g, e)) :
    Addable v δ 0 (fun x => !g x, e) := by
  obtain ⟨i, hi, hd⟩ := h
  exact ⟨.neg i, fun x => by simpa [Entry.val] using hi x, hd, le_rfl⟩

theorem add_and {g g' : Cube n → Bool} {e : ℕ} (h : Avail v δ (g, e)) (h' : Avail v δ (g', e)) :
    Addable v δ 1 (fun x => g x && g' x, e + 1) := by
  obtain ⟨i, hi, hd⟩ := h
  obtain ⟨j, hj, hd'⟩ := h'
  refine ⟨.conj {i, j}, fun x => ?_, ?_, le_rfl⟩
  · have h1 := hi x; have h2 := hj x
    simp only [Entry.val, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      h1, h2]
    cases g x <;> cases g' x <;> rfl
  · simpa [Entry.depth] using ⟨hd, hd'⟩

theorem add_or (J : Finset ℕ) (g : ℕ → Cube n → Bool) {e : ℕ}
    (h : ∀ k ∈ J, Avail v δ (g k, e)) :
    Addable v δ 1 (fun x => decide (∃ k ∈ J, g k x = true), e + 1) := by
  classical
  choose i hi using h
  refine ⟨.disj (J.attach.image fun k => i k.1 k.2), fun x => ?_, ?_, le_rfl⟩
  · simp only [Entry.val, decide_eq_decide]
    constructor
    · rintro ⟨u, hu, h⟩
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
      exact ⟨k.1, k.2, ((hi k.1 k.2).1 x).symm.trans h⟩
    · rintro ⟨k, hk, h⟩
      exact ⟨_, Finset.mem_image.2 ⟨⟨k, hk⟩, mem_attach _ _, rfl⟩, by
        rw [(hi k hk).1 x]; exact h⟩
  · simp only [Entry.depth, Nat.add_le_add_iff_right, Finset.sup_le_iff]
    intro u hu
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
    exact (hi k.1 k.2).2

/-! ### Copies of a circuit with other inputs -/

def subEntry (a : ℕ) {N : ℕ} (σ : Fin N → Fin n ⊕ Bool) : Entry N m → Entry n (a + m)
  | .var i => Sum.elim .var .const (σ i)
  | .const b => .const b
  | .neg u => .neg (Fin.natAdd a u)
  | .conj U => .conj (U.map (Fin.natAddEmb a))
  | .disj U => .disj (U.map (Fin.natAddEmb a))

/-- Behind the circuit `c₀` stands a copy of `c`, whose variables are replaced by variables or
constants. -/
def glue {a : ℕ} (c₀ : Wide n a) {N : ℕ} (σ : Fin N → Fin n ⊕ Bool) :
    {m : ℕ} → Wide N m → Wide n (a + m)
  | _, .nil => c₀
  | _, .snoc c e => .snoc (glue c₀ σ c) (subEntry a σ e)

section glue
variable {a N : ℕ} (c₀ : Wide n a) (σ : Fin N → Fin n ⊕ Bool)

theorem glue_left (c : Wide N m) (i : Fin a) :
    (∀ x, (glue c₀ σ c).val x (Fin.castAdd m i) = c₀.val x i) ∧
      (glue c₀ σ c).depths (Fin.castAdd m i) = c₀.depths i := by
  induction c with
  | nil => exact ⟨fun _ => rfl, rfl⟩
  | @snoc m c e ih =>
    exact ⟨fun x => (val_snoc_castSucc (glue c₀ σ c) (subEntry a σ e) x (Fin.castAdd m i)).trans
        (ih.1 x),
      (depths_snoc_castSucc (glue c₀ σ c) (subEntry a σ e) (Fin.castAdd m i)).trans ih.2⟩

theorem glue_right (c : Wide N m) (i : Fin m) :
    (∀ x, (glue c₀ σ c).val x (Fin.natAdd a i) = c.val (fun j => Sum.elim x id (σ j)) i) ∧
      (glue c₀ σ c).depths (Fin.natAdd a i) = c.depths i := by
  induction c with
  | nil => exact i.elim0
  | @snoc m c e ih =>
    refine Fin.lastCases ?_ (fun i => ?_) i
    · constructor
      · intro x
        refine (val_snoc_last (glue c₀ σ c) (subEntry a σ e) x).trans ?_
        rw [val_snoc_last]
        cases e with
        | var j => cases h : σ j <;> simp [subEntry, Entry.val, h]
        | const b => rfl
        | neg u => simp [subEntry, Entry.val, (ih u).1 x]
        | conj U => simp [subEntry, Entry.val, (ih _).1 x]
        | disj U => simp [subEntry, Entry.val, (ih _).1 x]
      · refine (depths_snoc_last (glue c₀ σ c) (subEntry a σ e)).trans ?_
        rw [depths_snoc_last]
        have hs : ∀ U : Finset (Fin m),
            (U.map (Fin.natAddEmb a)).sup (glue c₀ σ c).depths = U.sup c.depths := fun U => by
          rw [Finset.sup_map]; exact Finset.sup_congr rfl fun u _ => (ih u).2
        cases e with
        | var j => cases h : σ j <;> simp [subEntry, Entry.depth, h]
        | const b => rfl
        | neg u => simp [subEntry, Entry.depth, (ih u).2]
        | conj U => simp only [subEntry, Entry.depth, hs]
        | disj U => simp only [subEntry, Entry.depth, hs]
    · exact ⟨fun x => (val_snoc_castSucc (glue c₀ σ c) (subEntry a σ e) x (Fin.natAdd a i)).trans
          (((ih i).1 x).trans (val_snoc_castSucc c e _ i).symm),
        (depths_snoc_castSucc (glue c₀ σ c) (subEntry a σ e) (Fin.natAdd a i)).trans
          ((ih i).2.trans (depths_snoc_castSucc c e i).symm)⟩

theorem glue_size (c : Wide N m) : (glue c₀ σ c).size = c₀.size + c.size := by
  induction c with
  | nil => rfl
  | snoc c e ih =>
    have : (subEntry a σ e).gates = e.gates := by
      cases e with
      | var j => cases h : σ j <;> simp [subEntry, Entry.gates, h]
      | _ => rfl
    simp only [glue, Wide.size, ih, this]; ring

end glue

/-! ### A circuit for the parity from circuits for the majority -/

/-- There is a list of entries with at most `s` gates and depths of at most `D` in which all
functions of `K` occur with their depths. -/
def Reach (n D s : ℕ) (K : Set ((Cube n → Bool) × ℕ)) : Prop :=
  ∃ (m : ℕ) (c : Wide n m), c.size ≤ s ∧ (∀ i, c.depths i ≤ D) ∧ ∀ p ∈ K, Avail c.val c.depths p

theorem Reach.add {D s a : ℕ} {K : Set ((Cube n → Bool) × ℕ)} (h : Reach n D s K)
    (p : (Cube n → Bool) × ℕ) (hp : p.2 ≤ D)
    (H : ∀ (m : ℕ) (c : Wide n m), (∀ q ∈ K, Avail c.val c.depths q) →
      Addable c.val c.depths a p) :
    Reach n D (s + a) (insert p K) := by
  obtain ⟨m, c, hs, hD, hK⟩ := h
  obtain ⟨E, h1, h2, h3⟩ := H m c hK
  refine ⟨m + 1, c.snoc E, Nat.add_le_add hs h3, fun i => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using h2.trans hp
    · simpa using hD i
  · rintro q (rfl | hq)
    · exact ⟨Fin.last m, fun x => by simpa using h1 x, by simpa using h2⟩
    · obtain ⟨i, hi, hd⟩ := hK q hq
      exact ⟨i.castSucc, fun x => by simpa using hi x, by simpa using hd⟩

theorem Reach.copy {D s N d : ℕ} {K : Set ((Cube n → Bool) × ℕ)} (h : Reach n D s K)
    (σ : Fin N → Fin n ⊕ Bool) {m' : ℕ} (c' : Wide N (m' + 1)) {f : Cube N → Bool}
    (hf : c'.Computes f) (hd : c'.depth ≤ d) (hdD : d ≤ D) :
    Reach n D (s + c'.size) (insert (fun x => f fun j => Sum.elim x id (σ j), d) K) := by
  obtain ⟨m, c, hs, hD, hK⟩ := h
  have hd' := (depth_le_iff c' d).1 hd
  refine ⟨_, glue c σ c', by rw [glue_size]; omega, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [(glue_left c σ c' i).2]; exact hD i
    · rw [(glue_right c σ c' i).2]; exact (hd' i).trans hdD
  · rintro q (rfl | hq)
    · exact ⟨Fin.natAdd m (Fin.last m'),
        fun x => ((glue_right c σ c' _).1 x).trans (hf _),
        ((glue_right c σ c' _).2).trans_le (hd' _)⟩
    · obtain ⟨i, hi, hd⟩ := hK q hq
      exact ⟨Fin.castAdd _ i, fun x => ((glue_left c σ c' i).1 x).trans (hi x),
        ((glue_left c σ c' i).2).trans_le hd⟩

/-- Repeat a step for `k = 0, …, j - 1`. `R s K` stands for `Reach`, for both kinds of
circuits. -/
theorem iterate {α : Type*} {R : ℕ → Set α → Prop} {s a : ℕ} {K : Set α} (h : R s K) (p : ℕ → α)
    (j : ℕ) (H : ∀ k < j, ∀ s' K', K ⊆ K' → R s' K' → R (s' + a) (insert (p k) K')) :
    R (s + j * a) (K ∪ {q | ∃ k < j, q = p k}) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have := H j (Nat.lt_succ_self j) _ _ Set.subset_union_left
      (ih fun k hk => H k (hk.trans (Nat.lt_succ_self j)))
    rw [add_mul, one_mul, ← add_assoc]
    convert this using 1
    ext q
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Nat.lt_succ_iff_lt_or_eq]
    constructor
    · rintro (h | ⟨k, hk | rfl, rfl⟩)
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨k, hk, rfl⟩)
      · exact .inl rfl
    · rintro (rfl | h | ⟨k, hk, rfl⟩)
      · exact .inr ⟨j, .inr rfl, rfl⟩
      · exact .inl h
      · exact .inr ⟨k, .inl hk, rfl⟩

/-- The replacement of the last `n` of the `2n` variables by `n - k` ones and `k` zeros. -/
def padding (n k : ℕ) : Fin (n + n) → Fin n ⊕ Bool :=
  Fin.append (fun i => .inl i) fun i : Fin n => .inr (decide ((i : ℕ) < n - k))

theorem padding_eq (k : ℕ) (x : Cube n) :
    (fun j => Sum.elim x id (padding n k j)) = padded k x := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [padding, padded, Fin.append_left, Fin.append_left]; rfl
  · rw [padding, padded, Fin.append_right, Fin.append_right]; rfl

/-- From a circuit for `M_{2n}` with the size `s` and a depth of at most `d` one gets a circuit for
the parity of `n` bits with a depth of at most `d + 2` and a size of at most `(n+1)s + n + 1`. -/
theorem parity_from_maj {d m : ℕ} (c : Wide (n + n) (m + 1)) (hc : c.Computes (maj (n + n)))
    (hd : c.depth ≤ d) :
    ∃ (m' : ℕ) (c' : Wide n (m' + 1)), c'.Computes (parity n) ∧ c'.depth ≤ d + 2 ∧
      c'.size ≤ (n + 1) * c.size + n + 1 := by
  have h0 : Reach n (d + 1) 0 ∅ := ⟨0, .nil, le_rfl, fun i => i.elim0, fun _ h => h.elim⟩
  -- the thresholds `T_0, …, T_n`
  have h1 := iterate h0 (fun k => (thr k, d)) (n + 1) (a := c.size) fun k hk s' K' _ h => by
    have := h.copy (padding n k) c hc hd (by omega)
    simp only [padding_eq, ← thr_eq_maj (Nat.lt_succ_iff.1 hk)] at this
    exact this
  -- the constant `T_{n+1} = 0`
  have h2 := h1.add (a := 0) (thr (n + 1), d) (by simp) fun m c _ =>
    ⟨.const false, fun x => (thr_top x).symm, Nat.zero_le _, le_rfl⟩
  -- the negations
  have h3 := iterate h2 (fun k => (fun x => !thr (k + 1) x, d)) (n + 1) (a := 0)
    fun k hk s' K' hK h => h.add _ (by simp) fun m c hA => add_neg (hA _ (hK ?_))
  swap
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h' | rfl
    · exact .inr (.inr ⟨k + 1, by omega, rfl⟩)
    · exact .inl rfl
  -- the conjunctions, for `k = j + 1`
  have h4 := iterate h3 (fun j => (fun x => thr (j + 1) x && !thr (j + 1 + 1) x, d + 1)) n (a := 1)
    fun j hj s' K' hK h => h.add _ le_rfl fun m c hA => add_and (hA _ (hK ?_)) (hA _ (hK ?_))
  rotate_left
  · exact .inl (.inr (.inr ⟨j + 1, by omega, rfl⟩))
  · exact .inr ⟨j + 1, by omega, rfl⟩
  -- the disjunction
  obtain ⟨m', c', hs, hD, hK⟩ := h4
  obtain ⟨E, e1, e2, e3⟩ := add_or (v := c'.val) (δ := c'.depths) (odds n)
    (fun k x => thr k x && !thr (k + 1) x) (e := d + 1) fun k hk => hK _ (by
      simp only [odds, Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := hk.2.pos; omega⟩
      exact .inr ⟨j, by omega, rfl⟩)
  refine ⟨m', c'.snoc E, fun x => ?_, (depth_le_iff _ _).2 fun i => ?_, ?_⟩
  · rw [val_snoc_last, e1, parity_eq]
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using e2
    · simpa using (hD i).trans (by omega)
  · simp only [Wide.size]; omega

/-- The contradiction. -/
theorem maj_not_AC0 : ¬ InAC0 maj := by
  rintro ⟨d, q, h⟩
  refine ParityCircuits.not_AC0 ⟨d + 2,
    (Polynomial.X + 1) * (q.comp (2 * Polynomial.X) + 1), fun n hn => ?_⟩
  obtain ⟨m, c, hc, hd, hs⟩ := h (n + n) (by omega)
  obtain ⟨m', c', hc', hd', hs'⟩ := parity_from_maj c hc hd
  refine ⟨m', c', hc', hd', ?_⟩
  have h1 : (c'.size : ℝ) ≤ (n + 1) * c.size + n + 1 := by exact_mod_cast hs'
  have e : ((n + n : ℕ) : ℝ) = 2 * n := by push_cast; ring
  rw [e] at hs
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_comp, Polynomial.eval_ofNat]
  have : ((n : ℝ) + 1) * c.size ≤ (n + 1) * q.eval (2 * (n : ℝ)) := by gcongr
  linarith

/-! ### What is true: circuits with threshold gates -/

/-- An entry of a circuit with threshold gates: an entry as before, or a gate that tests whether at
least `k` of the entries in a set are `1`. -/
inductive TEntry (n m : ℕ)
  | old (e : Entry n m)
  | thr (k : ℕ) (U : Finset (Fin m))

inductive TWide (n : ℕ) : ℕ → Type
  | nil : TWide n 0
  | snoc {m : ℕ} (c : TWide n m) (e : TEntry n m) : TWide n (m + 1)

def TEntry.val (x : Cube n) (v : Fin m → Bool) : TEntry n m → Bool
  | .old e => e.val x v
  | .thr k U => decide (k ≤ (U.filter fun u => v u = true).card)

def TEntry.depth (δ : Fin m → ℕ) : TEntry n m → ℕ
  | .old e => e.depth δ
  | .thr _ U => U.sup δ + 1

def TEntry.gates : TEntry n m → ℕ
  | .old e => e.gates
  | .thr _ _ => 1

def TWide.val : {m : ℕ} → TWide n m → Cube n → Fin m → Bool
  | _, .nil, _ => Fin.elim0
  | _, .snoc c e, x => Fin.snoc (α := fun _ => Bool) (c.val x) (e.val x (c.val x))

def TWide.depths : {m : ℕ} → TWide n m → Fin m → ℕ
  | _, .nil => Fin.elim0
  | _, .snoc c e => Fin.snoc (α := fun _ => ℕ) c.depths (e.depth c.depths)

/-- The number of the gates, threshold gates included. -/
def TWide.size : {m : ℕ} → TWide n m → ℕ
  | _, .nil => 0
  | _, .snoc c e => c.size + e.gates

/-- `f` is computed by a circuit with threshold gates of depth at most `D` with at most `s`
gates. -/
def HasT (f : Cube n → Bool) (D s : ℕ) : Prop :=
  ∃ (m : ℕ) (c : TWide n (m + 1)), (∀ x, c.val x (Fin.last m) = f x) ∧
    (∀ i, c.depths i ≤ D) ∧ c.size ≤ s

/-- As `Reach`, for circuits with threshold gates. -/
def TReach (n D s : ℕ) (K : Set ((Cube n → Bool) × ℕ)) : Prop :=
  ∃ (m : ℕ) (c : TWide n m), c.size ≤ s ∧ (∀ i, c.depths i ≤ D) ∧ ∀ p ∈ K, Avail c.val c.depths p

theorem TReach.addT {D s a : ℕ} {K : Set ((Cube n → Bool) × ℕ)} (h : TReach n D s K)
    (p : (Cube n → Bool) × ℕ) (hp : p.2 ≤ D)
    (H : ∀ (m : ℕ) (c : TWide n m), (∀ q ∈ K, Avail c.val c.depths q) →
      ∃ E : TEntry n m, (∀ x, E.val x (c.val x) = p.1 x) ∧ E.depth c.depths ≤ p.2 ∧ E.gates ≤ a) :
    TReach n D (s + a) (insert p K) := by
  obtain ⟨m, c, hs, hD, hK⟩ := h
  obtain ⟨E, h1, h2, h3⟩ := H m c hK
  refine ⟨m + 1, c.snoc E, Nat.add_le_add hs h3, fun i => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa [TWide.depths] using h2.trans hp
    · simpa [TWide.depths] using hD i
  · rintro q (rfl | hq)
    · exact ⟨Fin.last m, fun x => by simpa [TWide.val] using h1 x, by simpa [TWide.depths] using h2⟩
    · obtain ⟨i, hi, hd⟩ := hK q hq
      exact ⟨i.castSucc, fun x => by simpa [TWide.val] using hi x,
        by simpa [TWide.depths] using hd⟩

theorem TReach.add {D s a : ℕ} {K : Set ((Cube n → Bool) × ℕ)} (h : TReach n D s K)
    (p : (Cube n → Bool) × ℕ) (hp : p.2 ≤ D)
    (H : ∀ (m : ℕ) (c : TWide n m), (∀ q ∈ K, Avail c.val c.depths q) →
      Addable c.val c.depths a p) :
    TReach n D (s + a) (insert p K) :=
  h.addT p hp fun m c hA => (H m c hA).elim fun E hE => ⟨.old E, hE⟩

/-- One threshold gate on the variables. -/
theorem thr_gate {v : Cube n → Fin m → Bool} {δ : Fin m → ℕ} (k : ℕ)
    (h : ∀ i : Fin n, Avail v δ (fun x => x i, 0)) :
    ∃ E : TEntry n m, (∀ x, E.val x (v x) = thr k x) ∧ E.depth δ ≤ 1 ∧ E.gates ≤ 1 := by
  classical
  choose i hi hd using h
  have hinj : Function.Injective i := by
    intro a b hab
    by_contra hne
    have h1 := hi a (fun j => decide (j = a))
    have h2 := hi b (fun j => decide (j = a))
    rw [hab, h2] at h1
    simp [Ne.symm hne] at h1
  refine ⟨.thr k (univ.map ⟨i, hinj⟩), fun x => ?_, ?_, le_rfl⟩
  · simp only [TEntry.val, thr, ones]
    rw [Finset.filter_map, Finset.card_map]
    congr 3
    ext j; simp [hi j x]
  · simp only [TEntry.depth, Finset.sup_map]
    have : univ.sup (δ ∘ (⟨i, hinj⟩ : Fin n ↪ Fin m)) ≤ 0 := Finset.sup_le fun j _ => hd j
    omega

theorem all_variables (n D : ℕ) : TReach n D 0 {p | ∃ i : Fin n, p = (fun x => x i, 0)} := by
  have h0 : TReach n D 0 ∅ := ⟨0, .nil, le_rfl, fun i => i.elim0, fun _ h => h.elim⟩
  have := iterate h0
    (fun k => ((fun x => if h : k < n then x ⟨k, h⟩ else false : Cube n → Bool), 0)) n (a := 0)
    fun k hk s' K' _ h => h.add _ (Nat.zero_le _) fun m c _ =>
      ⟨.var ⟨k, hk⟩, fun x => by simp [Entry.val, hk], le_rfl, le_rfl⟩
  obtain ⟨m, c, hs, hD, hK⟩ := this
  refine ⟨m, c, by simpa using hs, hD, ?_⟩
  rintro p ⟨i, rfl⟩
  have := hK _ (.inr ⟨i, i.2, rfl⟩)
  simpa using this

theorem last_entry {D s a : ℕ} {f : Cube n → Bool} {m : ℕ} (c : TWide n m) (hs : c.size ≤ s)
    (hD : ∀ i, c.depths i ≤ D)
    (h : ∃ E : TEntry n m, (∀ x, E.val x (c.val x) = f x) ∧ E.depth c.depths ≤ D ∧ E.gates ≤ a) :
    HasT f D (s + a) := by
  obtain ⟨E, h1, h2, h3⟩ := h
  refine ⟨m, c.snoc E, fun x => by simpa [TWide.val] using h1 x, fun i => ?_, Nat.add_le_add hs h3⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa [TWide.depths] using h2
  · simpa [TWide.depths] using hD i

/-- One threshold gate computes `M_n`. -/
theorem maj_one_gate (n : ℕ) : HasT (maj n) 1 1 := by
  obtain ⟨m, c, hs, hD, hK⟩ := all_variables n 1
  have h := last_entry c hs hD (thr_gate ((n + 1) / 2) fun i => hK _ ⟨i, rfl⟩)
  have e : (thr ((n + 1) / 2) : Cube n → Bool) = maj n := by
    funext x
    unfold thr maj
    rw [decide_eq_decide, div_le_iff₀ (by norm_num)]
    have : ((n : ℚ) ≤ ones x * 2) ↔ n ≤ ones x * 2 := by exact_mod_cast Iff.rfl
    rw [this]; omega
  rwa [e, zero_add] at h

/-- A circuit of depth `3` with at most `2n + 2` gates for the parity. -/
theorem parity_thr (n : ℕ) : HasT (parity n) 3 (2 * n + 2) := by
  -- the thresholds `T_1, …, T_{n+1}`
  have h1 := iterate (all_variables n 2) (fun j => (thr (j + 1), 1)) (n + 1) (a := 1)
    fun j _ s' K' hK h => h.addT _ (by norm_num) fun m c hA =>
      thr_gate (j + 1) fun i => hA _ (hK ⟨i, rfl⟩)
  have h2 := iterate h1 (fun j => (fun x => !thr (j + 1) x, 1)) (n + 1) (a := 0)
    fun j hj s' K' hK h => h.add _ (by norm_num) fun m c hA => add_neg (hA _ (hK
      (.inr ⟨j, hj, rfl⟩)))
  have h3 := iterate h2 (fun j => (fun x => thr (j + 1) x && !thr (j + 1 + 1) x, 2)) n (a := 1)
    fun j hj s' K' hK h => h.add _ le_rfl fun m c hA => add_and
      (hA _ (hK (.inl (.inr ⟨j, by omega, rfl⟩)))) (hA _ (hK (.inr ⟨j + 1, by omega, rfl⟩)))
  obtain ⟨m, c, hs, hD, hK⟩ := h3
  have h := last_entry (D := 3) (f := parity n) (a := 1) c hs (fun i => (hD i).trans (by norm_num)) (by
    obtain ⟨E, e1, e2, e3⟩ := add_or (v := c.val) (δ := c.depths) (odds n)
      (fun k x => thr k x && !thr (k + 1) x) (e := 2) fun k hk => hK _ (by
        simp only [odds, Finset.mem_filter, Finset.mem_range] at hk
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := hk.2.pos; omega⟩
        exact .inr ⟨j, by omega, rfl⟩)
    exact ⟨.old E, fun x => (e1 x).trans (parity_eq x).symm, e2, e3⟩)
  obtain ⟨m', c', h1, h2, h3⟩ := h
  exact ⟨m', c', h1, h2, h3.trans (by omega)⟩

/-- `logic.lower-bounds.false-majority.witness`. The majorities do not belong to `AC⁰`. The
thresholds are majorities of `2n` bits, and the parity is a disjunction of `T_k ∧ ¬T_{k+1}` over
the odd `k ≤ n`; a circuit for `M_{2n}` gives one for the parity with the stated depth and size.
With threshold gates `M_n` needs one gate, and the parity has a circuit of depth `3` with at most
`2n + 2` gates. -/
theorem certificate :
    ¬ InAC0 maj ∧
    (∀ (n k : ℕ), k ≤ n → ∀ x : Cube n, thr k x = maj (n + n) (padded k x)) ∧
    (∀ (n : ℕ) (x : Cube n), thr (n + 1) x = false ∧
      parity n x = decide (∃ k ∈ odds n, (thr k x && !thr (k + 1) x) = true)) ∧
    (∀ (n d m : ℕ) (c : Wide (n + n) (m + 1)), c.Computes (maj (n + n)) → c.depth ≤ d →
      ∃ (m' : ℕ) (c' : Wide n (m' + 1)), c'.Computes (parity n) ∧ c'.depth ≤ d + 2 ∧
        c'.size ≤ (n + 1) * c.size + n + 1) ∧
    (∀ n : ℕ, HasT (maj n) 1 1 ∧ HasT (parity n) 3 (2 * n + 2)) :=
  ⟨maj_not_AC0, fun _ _ hk x => thr_eq_maj hk x, fun _ x => ⟨thr_top x, parity_eq x⟩,
    fun _ _ _ c hc hd => parity_from_maj c hc hd, fun n => ⟨maj_one_gate n, parity_thr n⟩⟩

end Arche.Lessons.LowerBounds.Majority
