import Arche.Lessons.Symbolic.Sofic

/-! The even shift is a factor of a shift of finite type and not of finite type itself. -/

open Set
open Arche.Lessons.Symbolic.Subshift Arche.Lessons.Symbolic.Graph Arche.Lessons.Symbolic.Sofic
namespace Arche.Lessons.Symbolic.FalseFactor

/-- The number of the zeros between any two successive ones is even. -/
def evenShift : Set (Seq (Fin 2)) := {x | ∀ i j : ℤ, i < j → x i = 1 → x j = 1 →
  (∀ k, i < k → k < j → x k = 0) → Even (j - i - 1)}

/-! The graph with the vertices `p = 0`, `q = 1` and the edges `0 : p → p` with the label `1`,
`1 : p → q` and `2 : q → p` with the label `0`. -/

def b : Fin 3 → Fin 2 := ![0, 0, 1]
def t : Fin 3 → Fin 2 := ![0, 1, 0]
def ℓ : Fin 3 → Fin 2 := ![1, 0, 0]

lemma edge_one : ∀ e, ℓ e = 1 → b e = 0 ∧ t e = 0 := by decide
lemma edge_zero : ∀ e, ℓ e = 0 → (b e = 0 ↔ t e = 1) := by decide
lemma not_zero_iff : ∀ i : Fin 2, i ≠ 0 ↔ i = 1 := by decide

/-- A walk returns to `p` after every pair of zeros, and a one is read at `p` only. -/
theorem labels_even {e : Seq (Fin 3)} (he : e ∈ walks b t) :
    (fun k => ℓ (e k) : Seq (Fin 2)) ∈ evenShift := by
  intro i j hij hi hj hz
  have run (n : ℕ) (hn : i + 1 + n ≤ j) : b (e (i + 1 + n)) = 0 ↔ Even n := by
    induction n with
    | zero => simpa using (he i).symm.trans (edge_one _ hi).2
    | succ n ih =>
      have z := edge_zero _ (hz (i + 1 + n) (by omega) (by push_cast at hn; omega))
      have s := he (i + 1 + n)
      rw [show i + 1 + ((n + 1 : ℕ) : ℤ) = i + 1 + n + 1 by push_cast; ring, ← s, Nat.even_add_one,
        ← ih (by push_cast at hn; omega), z, ← not_zero_iff, not_not]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, j = i + 1 + n := ⟨(j - i - 1).toNat, by omega⟩
  have := (run n hn.ge).mp (hn ▸ (edge_one _ hj).1)
  rw [show j - i - 1 = (n : ℤ) by omega]
  exact_mod_cast this

/-- Between the place `k` and the nearest one on one side there are `n` zeros, and `n` has the
property `P`. -/
def Near (x : Seq (Fin 2)) (P : ℤ → Prop) (k : ℤ) : Prop :=
  (∃ i < k, x i = 1 ∧ (∀ l, i < l → l < k → x l = 0) ∧ P (k - i - 1)) ∨
    ∃ j ≥ k, x j = 1 ∧ (∀ l, k ≤ l → l < j → x l = 0) ∧ P (j - k)

lemma zero_or_one : ∀ a : Fin 2, a ≠ 1 → a = 0 := by decide

lemma near_or {x : Seq (Fin 2)} (h : ∃ c, x c = 1) (k : ℤ) : Near x Even k ∨ Near x Odd k := by
  classical
  obtain ⟨c, hc⟩ := h
  rcases lt_or_ge c k with l | l
  · -- the last one before `k`
    have ex : ∃ n : ℕ, x (k - 1 - n) = 1 := ⟨(k - 1 - c).toNat, by
      rwa [show k - 1 - ((k - 1 - c).toNat : ℤ) = c by omega]⟩
    have m (l : ℤ) (a : k - 1 - Nat.find ex < l) (b : l < k) : x l = 0 := by
      refine zero_or_one _ fun h => Nat.find_min ex (m := (k - 1 - l).toNat) (by omega) ?_
      rwa [show k - 1 - ((k - 1 - l).toNat : ℤ) = l by omega]
    rcases Int.even_or_odd (k - (k - 1 - Nat.find ex) - 1) with p | p
    · exact Or.inl (Or.inl ⟨_, by omega, Nat.find_spec ex, m, p⟩)
    · exact Or.inr (Or.inl ⟨_, by omega, Nat.find_spec ex, m, p⟩)
  · -- the first one from `k` on
    have ex : ∃ n : ℕ, x (k + n) = 1 := ⟨(c - k).toNat, by
      rwa [show k + ((c - k).toNat : ℤ) = c by omega]⟩
    have m (l : ℤ) (a : k ≤ l) (b : l < k + Nat.find ex) : x l = 0 := by
      refine zero_or_one _ fun h => Nat.find_min ex (m := (l - k).toNat) (by omega) ?_
      rwa [show k + ((l - k).toNat : ℤ) = l by omega]
    rcases Int.even_or_odd (k + Nat.find ex - k) with p | p
    · exact Or.inl (Or.inr ⟨_, by omega, Nat.find_spec ex, m, p⟩)
    · exact Or.inr (Or.inr ⟨_, by omega, Nat.find_spec ex, m, p⟩)

lemma near_not {x : Seq (Fin 2)} (hx : x ∈ evenShift) (k : ℤ) :
    ¬ (Near x Even k ∧ Near x Odd k) := by
  have ne {l : ℤ} (a : x l = 1) (b : x l = 0) : False := by rw [a] at b; exact absurd b (by decide)
  rintro ⟨⟨i, hi, oi, zi, pi⟩ | ⟨i, hi, oi, zi, pi⟩, ⟨j, hj, oj, zj, pj⟩ | ⟨j, hj, oj, zj, pj⟩⟩
  · rcases lt_trichotomy i j with l | rfl | l
    · exact ne oj (zi j l hj)
    · exact Int.not_even_iff_odd.mpr pj pi
    · exact ne oi (zj i l hi)
  · have := hx i j (by omega) oi oj fun l a b => by
      rcases lt_or_ge l k with c | c
      · exact zi l a c
      · exact zj l c b
    rw [Int.even_iff] at this pi
    rw [Int.odd_iff] at pj
    omega
  · have := hx j i (by omega) oj oi fun l a b => by
      rcases lt_or_ge l k with c | c
      · exact zj l a c
      · exact zi l c b
    rw [Int.even_iff] at this pi
    rw [Int.odd_iff] at pj
    omega
  · rcases lt_trichotomy i j with l | rfl | l
    · exact ne oi (zj i hi l)
    · exact Int.not_even_iff_odd.mpr pj pi
    · exact ne oj (zi j hj l)

/-- Reading a zero changes the parity. -/
lemma near_step {x : Seq (Fin 2)} {P Q : ℤ → Prop} (up : ∀ n, P n → Q (n + 1))
    (down : ∀ n, P n → Q (n - 1)) {k : ℤ} (hk : x k = 0) (h : Near x P k) : Near x Q (k + 1) := by
  rcases h with ⟨i, hi, oi, zi, pi⟩ | ⟨j, hj, oj, zj, pj⟩
  · refine Or.inl ⟨i, by omega, oi, fun l a b => ?_, ?_⟩
    · rcases lt_or_ge l k with c | c
      · exact zi l a c
      · rwa [show l = k by omega]
    · rw [show k + 1 - i - 1 = k - i - 1 + 1 by ring]
      exact up _ pi
  · have : j ≠ k := by
      rintro rfl
      rw [hk] at oj
      exact absurd oj (by decide)
    refine Or.inr ⟨j, by omega, oj, fun l a b => zj l (by omega) b, ?_⟩
    rw [show j - (k + 1) = j - k - 1 by ring]
    exact down _ pj

/-- Every member of the even shift is the label of a walk. -/
theorem exists_labels {x : Seq (Fin 2)} (hx : x ∈ evenShift) :
    ∃ e ∈ walks b t, x = fun k => ℓ (e k) := by
  -- it is enough to know at which places the walk is at `p`
  suffices h : ∃ P : ℤ → Prop, (∀ k, x k = 1 → P k ∧ P (k + 1)) ∧
      ∀ k, x k = 0 → (P (k + 1) ↔ ¬ P k) by
    classical
    obtain ⟨P, one, zero⟩ := h
    let e : Seq (Fin 3) := fun k => if x k = 1 then 0 else if P k then 1 else 2
    have hb (k : ℤ) : b (e k) = if P k then 0 else 1 := by
      by_cases h : x k = 1
      · simp [e, h, (one k h).1, b]
      · by_cases p : P k <;> simp [e, h, p, b]
    refine ⟨e, fun k => ?_, funext fun k => ?_⟩
    · rw [hb]
      by_cases h : x k = 1
      · simp [e, h, (one k h).2, t]
      · by_cases p : P k <;> simp [e, h, p, zero k (zero_or_one _ h), t]
    · by_cases h : x k = 1
      · simp [e, h, ℓ]
      · by_cases p : P k <;> simp [e, p, zero_or_one _ h, ℓ]
  by_cases h : ∃ c, x c = 1
  · refine ⟨Near x Even, fun k hk => ⟨?_, ?_⟩, fun k hk => ⟨fun a b => ?_, fun a => ?_⟩⟩
    · exact Or.inr ⟨k, le_rfl, hk, fun l a b => absurd b (not_lt.mpr a), by simp⟩
    · exact Or.inl ⟨k, by omega, hk, fun l a b => absurd b (by omega), by simp⟩
    · exact near_not hx (k + 1) ⟨a, near_step (fun n h => h.add_one)
        (fun n h => h.sub_odd odd_one) hk b⟩
    · exact near_step (fun n h => h.add_one) (fun n h => h.sub_odd odd_one) hk
        ((near_or h k).resolve_left a)
  · -- the sequence of zeros
    refine ⟨Even, fun k hk => absurd ⟨k, hk⟩ h, fun k _ => Int.even_add_one⟩

/-- The members of the even shift are the labels of the walks. -/
theorem even_eq_labels : evenShift = labels b t ℓ := by
  ext x
  refine ⟨exists_labels, ?_⟩
  rintro ⟨e, he, rfl⟩
  exact labels_even he

/-- A walk is determined by its labels and one of its edges. -/
theorem walk_eq_of {e f : Seq (Fin 3)} (he : e ∈ walks b t) (hf : f ∈ walks b t)
    (h : ∀ k, ℓ (e k) = ℓ (f k)) {c : ℤ} (hc : e c = f c) : e = f := by
  have fwd : ∀ a a', b a = b a' → ℓ a = ℓ a' → a = a' := by decide
  have bwd : ∀ a a', t a = t a' → ℓ a = ℓ a' → a = a' := by decide
  have right (n : ℕ) : e (c + n) = f (c + n) := by
    induction n with
    | zero => simpa using hc
    | succ n ih =>
      rw [show c + ((n + 1 : ℕ) : ℤ) = c + n + 1 by push_cast; ring]
      exact fwd _ _ (by rw [← he, ← hf, ih]) (h _)
  have left (n : ℕ) : e (c - n) = f (c - n) := by
    induction n with
    | zero => simpa using hc
    | succ n ih =>
      refine bwd _ _ ?_ (h _)
      rw [he, hf, show c - ((n + 1 : ℕ) : ℤ) + 1 = c - n by push_cast; ring, ih]
  funext k
  rcases le_total c k with l | l
  · have := right (k - c).toNat
    rwa [show c + ((k - c).toNat : ℤ) = k by omega] at this
  · have := left (c - k).toNat
    rwa [show c - ((c - k).toNat : ℤ) = k by omega] at this

/-- For a sequence with a one the walk is determined. -/
theorem walk_unique {e f : Seq (Fin 3)} (he : e ∈ walks b t) (hf : f ∈ walks b t)
    (h : ∀ k, ℓ (e k) = ℓ (f k)) {c : ℤ} (hc : ℓ (e c) = 1) : e = f := by
  have one : ∀ a a', ℓ a = 1 → ℓ a' = 1 → a = a' := by decide
  exact walk_eq_of he hf h (one _ _ hc (h c ▸ hc))

/-- For the sequence of zeros there are two walks. -/
theorem two_walks : {e ∈ walks b t | ∀ k, ℓ (e k) = 0}.ncard = 2 := by
  let w (r : ℤ) : Seq (Fin 3) := fun k => if Even (k + r) then 1 else 2
  have ne : w 0 ≠ w 1 := fun h => by simpa [w] using congrFun h 0
  have mem (r : ℤ) : w r ∈ walks b t ∧ ∀ k, ℓ (w r k) = 0 := by
    constructor
    · intro k
      have : Even (k + 1 + r) ↔ ¬ Even (k + r) := by rw [add_right_comm, Int.even_add_one]
      by_cases h : Even (k + r) <;> simp [w, this, h, b, t]
    · intro k
      by_cases h : Even (k + r) <;> simp [w, h, ℓ]
  have uniq {e f : Seq (Fin 3)} (he : e ∈ walks b t ∧ ∀ k, ℓ (e k) = 0)
      (hf : f ∈ walks b t ∧ ∀ k, ℓ (f k) = 0) (z : e 0 = f 0) : e = f :=
    walk_eq_of he.1 hf.1 (fun k => (he.2 k).trans (hf.2 k).symm) z
  refine (congrArg ncard (?_ : _ = {w 0, w 1})).trans (ncard_pair ne)
  ext e
  constructor
  · intro he
    have : ∀ a, ℓ a = 0 → a = 1 ∨ a = 2 := by decide
    rcases this _ (he.2 0) with z | z
    · exact Or.inl (uniq he (mem 0) (by simp [z, w]))
    · exact Or.inr (uniq he (mem 1) (by simp [z, w]))
  · rintro (rfl | rfl)
    · exact mem 0
    · exact mem 1

/-- The matrix of the graph. -/
lemma matrix_graph : IsMatrixOf !![1, 1; 1, 0] b t := by
  intro i j
  rw [Nat.card_eq_fintype_card]
  fin_cases i <;> fin_cases j <;> decide

/-- The even shift is a subshift. -/
theorem even_isSubshift : IsSubshift evenShift := even_eq_labels ▸ labels_isSubshift b t ℓ

/-- The even shift is a factor of the edge shift of the graph. -/
theorem even_factor : IsFactor evenShift (edgeShift !![1, 1; 1, 0]) := by
  have h : IsFactor evenShift (walks b t) := even_eq_labels ▸ labels_factor b t ℓ
  exact h.trans (walks_isSubshift b t)
    ((walks_conjugate matrix_graph).symm (walks_isSubshift b t)).isFactor

/-- The even shift is not of finite type. -/
theorem even_not_finiteType : ¬ IsFiniteType evenShift := by
  rintro ⟨F, fin, eq⟩
  obtain ⟨m, hm⟩ := (fin.image List.length).bddAbove
  -- two ones with `2m+1` zeros between them
  let x : Seq (Fin 2) := fun i => if i = 0 ∨ i = 2 * m + 2 then 1 else 0
  have out : x ∉ evenShift := by
    intro h
    have := h 0 (2 * m + 2) (by omega) (by simp [x]) (by simp [x]) fun k a b => by
      have : ¬ (k = 0 ∨ k = 2 * m + 2) := by omega
      simp only [x, this, ite_false]
    rw [Int.even_iff] at this
    omega
  -- the sequences with a single one, and the sequence of zeros
  let y (c : ℤ) : Seq (Fin 2) := fun i => if i = c then 1 else 0
  have iny (c : ℤ) : y c ∈ evenShift := by
    intro i j hij hi hj _
    have one (k : ℤ) (h : y c k = 1) : k = c := by
      by_contra ne
      simp [y, ne] at h
    exact absurd ((one i hi).trans (one j hj).symm) hij.ne
  have inz : (fun _ => 0 : Seq (Fin 2)) ∈ evenShift := fun i j _ hi =>
    absurd (show (0 : Fin 2) = 1 from hi) (by decide)
  refine out (eq ▸ fun w hw => ?_)
  rintro ⟨i, o⟩
  have l : w.length ≤ m := hm (mem_image_of_mem _ hw)
  have away {z : Seq (Fin 2)} (hz : z ∈ evenShift)
      (h : ∀ k : ℕ, k < w.length → x (i + k) = z (i + k)) : False := by
    rw [eq] at hz
    exact hz w hw ⟨i, (word_eq_iff.mpr h).symm.trans o⟩
  -- a short window contains at most one of the two ones
  by_cases h0 : i ≤ 0 ∧ 0 < i + w.length
  · refine away (iny 0) fun k hk => ?_
    have : i + k ≠ 2 * m + 2 := by omega
    simp only [x, y, this, or_false]
  by_cases h1 : i ≤ 2 * m + 2 ∧ 2 * m + 2 < i + w.length
  · refine away (iny (2 * m + 2)) fun k hk => ?_
    have : i + k ≠ 0 := by omega
    simp only [x, y, this, false_or]
  · refine away inz fun k hk => ?_
    have : ¬ (i + k = 0 ∨ i + k = 2 * m + 2) := by omega
    simp only [x, this, ite_false]

/-- top.symbolic.false-factor.witness: the even shift consists of the labels of the walks
(one walk for a sequence with a one, two for the sequence of zeros), it is a subshift and a factor of the edge shift of the graph, and it is not of finite type. So the claim
is false. -/
theorem falseFactor :
    (evenShift = labels b t ℓ ∧
      (∀ e ∈ walks b t, ∀ f ∈ walks b t, (∀ k, ℓ (e k) = ℓ (f k)) → (∃ c, ℓ (e c) = 1) → e = f) ∧
      {e ∈ walks b t | ∀ k, ℓ (e k) = 0}.ncard = 2 ∧ IsSubshift evenShift ∧
      IsFactor evenShift (edgeShift !![1, 1; 1, 0]) ∧
      IsFiniteType (edgeShift !![1, 1; 1, 0]) ∧ ¬ IsFiniteType evenShift) ∧
    ¬ ∀ (A B : Type) [Finite A] [Finite B] (X : Set (Seq A)) (Y : Set (Seq B)),
      IsFiniteType X → IsSubshift Y → IsFactor Y X → IsFiniteType Y :=
  ⟨⟨even_eq_labels, fun _ he _ hf h ⟨_, hc⟩ => walk_unique he hf h hc, two_walks,
    even_isSubshift, even_factor, walks_isFiniteType _ _, even_not_finiteType⟩,
    fun h => even_not_finiteType
      (h _ _ _ _ (walks_isFiniteType _ _) even_isSubshift even_factor)⟩

end Arche.Lessons.Symbolic.FalseFactor
