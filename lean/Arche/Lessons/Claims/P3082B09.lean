import Mathlib

/-!
Certificates for claims of the inquiry on elimination (batch P3082B09).
-/

namespace Arche.Lessons.Claims.P3082B09

open scoped ENNReal

/-! ### Quantifier elimination for linear inequalities -/

/-- Formulas in `n` free variables. -/
inductive Form : ℕ → Type
  | le {n : ℕ} (a : Fin n → ℚ) (b : ℚ) : Form n
  | and {n : ℕ} : Form n → Form n → Form n
  | or {n : ℕ} : Form n → Form n → Form n
  | not {n : ℕ} : Form n → Form n
  | ex {n : ℕ} : Form (n + 1) → Form n
  | all {n : ℕ} : Form (n + 1) → Form n

/-- Truth of a formula at real values of its free variables. -/
def Form.Holds : {n : ℕ} → Form n → (Fin n → ℝ) → Prop
  | _, .le a b, v => ∑ i, (a i : ℝ) * v i ≤ (b : ℝ)
  | _, .and φ ψ, v => φ.Holds v ∧ ψ.Holds v
  | _, .or φ ψ, v => φ.Holds v ∨ ψ.Holds v
  | _, .not φ, v => ¬ φ.Holds v
  | _, .ex φ, v => ∃ y : ℝ, φ.Holds (Fin.snoc v y)
  | _, .all φ, v => ∀ y : ℝ, φ.Holds (Fin.snoc v y)

/-- A formula without quantifiers. -/
def Form.QuantifierFree : {n : ℕ} → Form n → Prop
  | _, .le _ _ => True
  | _, .and φ ψ => φ.QuantifierFree ∧ ψ.QuantifierFree
  | _, .or φ ψ => φ.QuantifierFree ∧ ψ.QuantifierFree
  | _, .not φ => φ.QuantifierFree
  | _, .ex _ => False
  | _, .all _ => False

/-- A strict or weak linear inequality. -/
structure Lit (n : ℕ) where
  a : Fin n → ℚ
  b : ℚ
  strict : Bool

def Lit.val {n : ℕ} (l : Lit n) (v : Fin n → ℝ) : ℝ := ∑ i, (l.a i : ℝ) * v i

def Lit.Holds {n : ℕ} (l : Lit n) (v : Fin n → ℝ) : Prop :=
  if l.strict then l.val v < l.b else l.val v ≤ l.b

def Lit.neg {n : ℕ} (l : Lit n) : Lit n := ⟨-l.a, -l.b, !l.strict⟩

lemma Lit.neg_holds {n : ℕ} (l : Lit n) (v : Fin n → ℝ) : l.neg.Holds v ↔ ¬ l.Holds v := by
  obtain ⟨a, b, s⟩ := l
  cases s <;> simp [Lit.neg, Lit.Holds, Lit.val, Finset.sum_neg_distrib]

def DNFHolds {n : ℕ} (L : List (List (Lit n))) (v : Fin n → ℝ) : Prop :=
  ∃ c ∈ L, ∀ l ∈ c, l.Holds v

def Definable {n : ℕ} (P : (Fin n → ℝ) → Prop) : Prop :=
  ∃ L : List (List (Lit n)), ∀ v, P v ↔ DNFHolds L v

lemma Definable.congr {n : ℕ} {P Q : (Fin n → ℝ) → Prop} (h : Definable P)
    (e : ∀ v, Q v ↔ P v) : Definable Q := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L, fun v => (e v).trans (hL v)⟩

lemma definable_true {n : ℕ} : Definable (fun _ : Fin n → ℝ => True) :=
  ⟨[[]], fun v => by simp [DNFHolds]⟩

lemma definable_false {n : ℕ} : Definable (fun _ : Fin n → ℝ => False) :=
  ⟨[], fun v => by simp [DNFHolds]⟩

lemma definable_lit {n : ℕ} (l : Lit n) : Definable l.Holds :=
  ⟨[[l]], fun v => by simp [DNFHolds]⟩

lemma Definable.or {n : ℕ} {P Q : (Fin n → ℝ) → Prop} (h : Definable P) (k : Definable Q) :
    Definable (fun v => P v ∨ Q v) := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨M, hM⟩ := k
  refine ⟨L ++ M, fun v => ?_⟩
  simp only [hL, hM, DNFHolds, List.mem_append, or_and_right, exists_or]

lemma Definable.and {n : ℕ} {P Q : (Fin n → ℝ) → Prop} (h : Definable P) (k : Definable Q) :
    Definable (fun v => P v ∧ Q v) := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨M, hM⟩ := k
  refine ⟨L.flatMap (fun c => M.map (fun d => c ++ d)), fun v => ?_⟩
  change P v ∧ Q v ↔ _
  rw [hL, hM]
  constructor
  · rintro ⟨⟨c, hc, h1⟩, ⟨d, hd, h2⟩⟩
    refine ⟨c ++ d, List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨d, hd, rfl⟩⟩, fun l hl => ?_⟩
    rcases List.mem_append.1 hl with hl | hl
    · exact h1 l hl
    · exact h2 l hl
  · rintro ⟨e, he, h⟩
    obtain ⟨c, hc, he⟩ := List.mem_flatMap.1 he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
    exact ⟨⟨c, hc, fun l hl => h l (List.mem_append_left _ hl)⟩,
      ⟨d, hd, fun l hl => h l (List.mem_append_right _ hl)⟩⟩

lemma definable_any {n : ℕ} {α : Type} (s : List α) (P : α → (Fin n → ℝ) → Prop)
    (h : ∀ a ∈ s, Definable (P a)) : Definable (fun v => ∃ a ∈ s, P a v) := by
  induction s with
  | nil => exact definable_false.congr (by simp)
  | cons x s ih =>
    exact ((h x (by simp)).or (ih (fun a ha => h a (by simp [ha])))).congr (by simp)

lemma definable_all {n : ℕ} {α : Type} (s : List α) (P : α → (Fin n → ℝ) → Prop)
    (h : ∀ a ∈ s, Definable (P a)) : Definable (fun v => ∀ a ∈ s, P a v) := by
  induction s with
  | nil => exact definable_true.congr (by simp)
  | cons x s ih =>
    exact ((h x (by simp)).and (ih (fun a ha => h a (by simp [ha])))).congr (by simp)

lemma Definable.not {n : ℕ} {P : (Fin n → ℝ) → Prop} (h : Definable P) :
    Definable (fun v => ¬ P v) := by
  obtain ⟨L, hL⟩ := h
  have : Definable (fun v => ∀ c ∈ L, ∃ l ∈ c, l.neg.Holds v) :=
    definable_all L _ (fun c _ => definable_any c _ (fun l _ => definable_lit l.neg))
  refine this.congr (fun v => ?_)
  simp [hL, DNFHolds, Lit.neg_holds]

/-- Lower bounds `L` and upper bounds `U` (each with a flag for strictness) leave room. -/
lemma exists_between_bounds (L U : List (ℝ × Bool))
    (h : ∀ l ∈ L, ∀ u ∈ U, if (l.2 || u.2) then l.1 < u.1 else l.1 ≤ u.1) :
    ∃ y : ℝ, (∀ l ∈ L, if l.2 then l.1 < y else l.1 ≤ y) ∧
      (∀ u ∈ U, if u.2 then y < u.1 else y ≤ u.1) := by
  have hle : ∀ l ∈ L, ∀ u ∈ U, l.1 ≤ u.1 := by
    intro l hl u hu
    have := h l hl u hu
    split_ifs at this
    · exact this.le
    · exact this
  have below : ∀ (y : ℝ), (∀ l ∈ L, l.1 < y) → ∀ l ∈ L, if l.2 then l.1 < y else l.1 ≤ y := by
    intro y hy l hl
    split_ifs
    · exact hy l hl
    · exact (hy l hl).le
  have above : ∀ (y : ℝ), (∀ u ∈ U, y < u.1) → ∀ u ∈ U, if u.2 then y < u.1 else y ≤ u.1 := by
    intro y hy u hu
    split_ifs
    · exact hy u hu
    · exact (hy u hu).le
  by_cases hL : L.toFinset.Nonempty
  · obtain ⟨m, hm, hmax⟩ := L.toFinset.exists_max_image Prod.fst hL
    rw [List.mem_toFinset] at hm
    replace hmax : ∀ l ∈ L, l.1 ≤ m.1 := fun l hl => hmax l (by simpa using hl)
    by_cases hU : U.toFinset.Nonempty
    · obtain ⟨M, hM, hmin⟩ := U.toFinset.exists_min_image Prod.fst hU
      rw [List.mem_toFinset] at hM
      replace hmin : ∀ u ∈ U, M.1 ≤ u.1 := fun u hu => hmin u (by simpa using hu)
      rcases (hle m hm M hM).lt_or_eq with hlt | heq
      · refine ⟨(m.1 + M.1) / 2, below _ (fun l hl => ?_), above _ (fun u hu => ?_)⟩
        · linarith [hmax l hl]
        · linarith [hmin u hu]
      · refine ⟨m.1, fun l hl => ?_, fun u hu => ?_⟩
        · split_ifs with hs
          · have := h l hl M hM
            simp only [hs, Bool.true_or, ite_true] at this
            linarith
          · exact hmax l hl
        · split_ifs with hs
          · have := h m hm u hu
            simpa only [hs, Bool.or_true, ite_true] using this
          · rw [heq]; exact hmin u hu
    · refine ⟨m.1 + 1, below _ (fun l hl => by linarith [hmax l hl]), fun u hu => ?_⟩
      exact absurd ⟨u, List.mem_toFinset.2 hu⟩ hU
  · have hL' : ∀ l ∈ L, False := fun l hl => hL ⟨l, List.mem_toFinset.2 hl⟩
    by_cases hU : U.toFinset.Nonempty
    · obtain ⟨M, hM, hmin⟩ := U.toFinset.exists_min_image Prod.fst hU
      replace hmin : ∀ u ∈ U, M.1 ≤ u.1 := fun u hu => hmin u (by simpa using hu)
      exact ⟨M.1 - 1, fun l hl => (hL' l hl).elim, above _ (fun u hu => by linarith [hmin u hu])⟩
    · exact ⟨0, fun l hl => (hL' l hl).elim,
        fun u hu => absurd ⟨u, List.mem_toFinset.2 hu⟩ hU⟩

/-- The coefficient of the last variable. -/
def Lit.c {n : ℕ} (l : Lit (n + 1)) : ℚ := l.a (Fin.last n)

/-- The literal without its last variable. -/
def Lit.drop {n : ℕ} (l : Lit (n + 1)) : Lit n := ⟨fun i => l.a i.castSucc, l.b, l.strict⟩

/-- The sum of a lower and an upper bound that no longer contains the last variable. -/
def Lit.pair {n : ℕ} (l u : Lit (n + 1)) : Lit n :=
  ⟨fun i => u.c * l.a i.castSucc - l.c * u.a i.castSucc, u.c * l.b - l.c * u.b,
    l.strict || u.strict⟩

lemma Lit.val_snoc {n : ℕ} (l : Lit (n + 1)) (v : Fin n → ℝ) (y : ℝ) :
    l.val (Fin.snoc v y) = l.drop.val v + (l.c : ℝ) * y := by
  simp [Lit.val, Fin.sum_univ_castSucc, Lit.drop, Lit.c]

/-- The bound which the literal puts on the last variable. -/
noncomputable def Lit.bound {n : ℕ} (l : Lit (n + 1)) (v : Fin n → ℝ) : ℝ :=
  ((l.b : ℝ) - l.drop.val v) / (l.c : ℝ)

lemma Lit.holds_upper {n : ℕ} (l : Lit (n + 1)) (h : 0 < l.c) (v : Fin n → ℝ) (y : ℝ) :
    l.Holds (Fin.snoc v y) ↔ if l.strict then y < l.bound v else y ≤ l.bound v := by
  have h' : (0:ℝ) < l.c := by exact_mod_cast h
  unfold Lit.Holds Lit.bound
  rw [l.val_snoc, lt_div_iff₀ h', le_div_iff₀ h']
  split_ifs <;> constructor <;> intro <;> nlinarith

lemma Lit.holds_lower {n : ℕ} (l : Lit (n + 1)) (h : l.c < 0) (v : Fin n → ℝ) (y : ℝ) :
    l.Holds (Fin.snoc v y) ↔ if l.strict then l.bound v < y else l.bound v ≤ y := by
  have h' : (l.c:ℝ) < 0 := by exact_mod_cast h
  unfold Lit.Holds Lit.bound
  rw [l.val_snoc, div_lt_iff_of_neg h', div_le_iff_of_neg h']
  split_ifs <;> constructor <;> intro <;> nlinarith

lemma Lit.pair_holds {n : ℕ} (l u : Lit (n + 1)) (hl : l.c < 0) (hu : 0 < u.c)
    (v : Fin n → ℝ) : (Lit.pair l u).Holds v ↔
      if (l.strict || u.strict) then l.bound v < u.bound v else l.bound v ≤ u.bound v := by
  have h1 : (l.c:ℝ) < 0 := by exact_mod_cast hl
  have h2 : (0:ℝ) < u.c := by exact_mod_cast hu
  have hval : (Lit.pair l u).val v = (u.c : ℝ) * l.drop.val v - (l.c : ℝ) * u.drop.val v := by
    simp only [Lit.val, Lit.pair, Lit.drop, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  have hb : ((Lit.pair l u).b : ℝ) = (u.c : ℝ) * l.b - (l.c : ℝ) * u.b := by
    simp [Lit.pair]
  have hs : (Lit.pair l u).strict = (l.strict || u.strict) := rfl
  have key : u.bound v - l.bound v
      = (((Lit.pair l u).b : ℝ) - (Lit.pair l u).val v) / (-(l.c : ℝ) * u.c) := by
    rw [hval, hb]
    unfold Lit.bound
    have := h1.ne
    have := h2.ne'
    field_simp
    ring
  have hd : 0 < -(l.c : ℝ) * u.c := mul_pos (by linarith) h2
  unfold Lit.Holds
  rw [hs]
  have e1 : l.bound v < u.bound v ↔ (Lit.pair l u).val v < (Lit.pair l u).b := by
    rw [← sub_pos, key, div_pos_iff_of_pos_right hd, sub_pos]
  have e2 : l.bound v ≤ u.bound v ↔ (Lit.pair l u).val v ≤ (Lit.pair l u).b := by
    rw [← sub_nonneg, key, le_div_iff₀ hd, zero_mul, sub_nonneg]
  rw [e1, e2]

lemma definable_exists_conj {n : ℕ} (c : List (Lit (n + 1))) :
    Definable (fun v : Fin n → ℝ => ∃ y : ℝ, ∀ l ∈ c, l.Holds (Fin.snoc v y)) := by
  let Z := c.filter (fun l => l.c = 0)
  let Lo := c.filter (fun l => l.c < 0)
  let Up := c.filter (fun l => 0 < l.c)
  have hD : Definable (fun v : Fin n → ℝ =>
      (∀ l ∈ Z, l.drop.Holds v) ∧ (∀ l ∈ Lo, ∀ u ∈ Up, (Lit.pair l u).Holds v)) :=
    (definable_all Z _ (fun l _ => definable_lit l.drop)).and
      (definable_all Lo _ (fun l _ => definable_all Up _ (fun u _ => definable_lit _)))
  refine hD.congr (fun v => ?_)
  have zero : ∀ l : Lit (n + 1), l.c = 0 → ∀ y : ℝ, l.Holds (Fin.snoc v y) ↔ l.drop.Holds v := by
    intro l h y
    unfold Lit.Holds
    rw [l.val_snoc, h, Rat.cast_zero, zero_mul, add_zero]
    exact Iff.rfl
  have memZ : ∀ l, l ∈ Z ↔ l ∈ c ∧ l.c = 0 := fun l => by simp [Z]
  have memLo : ∀ l, l ∈ Lo ↔ l ∈ c ∧ l.c < 0 := fun l => by simp [Lo]
  have memUp : ∀ l, l ∈ Up ↔ l ∈ c ∧ 0 < l.c := fun l => by simp [Up]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun l hl => ?_, fun l hl u hu => ?_⟩
    · rw [memZ] at hl
      exact (zero l hl.2 y).1 (hy l hl.1)
    · rw [memLo] at hl
      rw [memUp] at hu
      rw [Lit.pair_holds l u hl.2 hu.2]
      have a := (l.holds_lower hl.2 v y).1 (hy l hl.1)
      have b := (u.holds_upper hu.2 v y).1 (hy u hu.1)
      cases hs : l.strict <;> cases ht : u.strict <;> simp [hs, ht] at a b ⊢ <;> linarith
  · rintro ⟨hz, hp⟩
    obtain ⟨y, h1, h2⟩ := exists_between_bounds (Lo.map (fun l => (l.bound v, l.strict)))
      (Up.map (fun u => (u.bound v, u.strict))) (by
        intro a ha b hb
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hb
        exact (Lit.pair_holds l u ((memLo l).1 hl).2 ((memUp u).1 hu).2 v).1 (hp l hl u hu))
    refine ⟨y, fun l hl => ?_⟩
    rcases lt_trichotomy l.c 0 with h | h | h
    · rw [l.holds_lower h]
      exact h1 _ (List.mem_map.2 ⟨l, (memLo l).2 ⟨hl, h⟩, rfl⟩)
    · rw [zero l h]
      exact hz l ((memZ l).2 ⟨hl, h⟩)
    · rw [l.holds_upper h]
      exact h2 _ (List.mem_map.2 ⟨l, (memUp l).2 ⟨hl, h⟩, rfl⟩)

lemma Definable.ex {n : ℕ} {P : (Fin (n + 1) → ℝ) → Prop} (h : Definable P) :
    Definable (fun v : Fin n → ℝ => ∃ y : ℝ, P (Fin.snoc v y)) := by
  obtain ⟨L, hL⟩ := h
  have : Definable (fun v : Fin n → ℝ => ∃ c ∈ L, ∃ y : ℝ, ∀ l ∈ c, l.Holds (Fin.snoc v y)) :=
    definable_any L _ (fun c _ => definable_exists_conj c)
  refine this.congr (fun v => ?_)
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨c, hc, h⟩ := (hL _).1 hy
    exact ⟨c, hc, y, h⟩
  · rintro ⟨c, hc, y, h⟩
    exact ⟨y, (hL _).2 ⟨c, hc, h⟩⟩

lemma Form.definable : ∀ {n : ℕ} (φ : Form n), Definable φ.Holds
  | _, .le a b => (definable_lit ⟨a, b, false⟩).congr (fun v => by
      simp [Form.Holds, Lit.Holds, Lit.val])
  | _, .and φ ψ => φ.definable.and ψ.definable
  | _, .or φ ψ => φ.definable.or ψ.definable
  | _, .not φ => φ.definable.not
  | _, .ex φ => φ.definable.ex
  | _, .all φ => (φ.definable.not.ex.not).congr (fun v => by simp [Form.Holds])

def Lit.toForm {n : ℕ} (l : Lit n) : Form n :=
  if l.strict then .not (.le (-l.a) (-l.b)) else .le l.a l.b

lemma Lit.toForm_spec {n : ℕ} (l : Lit n) :
    l.toForm.QuantifierFree ∧ ∀ v, l.toForm.Holds v ↔ l.Holds v := by
  obtain ⟨a, b, s⟩ := l
  cases s <;>
    simp [Lit.toForm, Form.QuantifierFree, Form.Holds, Lit.Holds, Lit.val, Finset.sum_neg_distrib]

def conjForm {n : ℕ} : List (Lit n) → Form n
  | [] => .le 0 0
  | l :: c => .and l.toForm (conjForm c)

lemma conjForm_spec {n : ℕ} (c : List (Lit n)) :
    (conjForm c).QuantifierFree ∧ ∀ v, (conjForm c).Holds v ↔ ∀ l ∈ c, l.Holds v := by
  induction c with
  | nil => simp [conjForm, Form.QuantifierFree, Form.Holds]
  | cons l c ih =>
    refine ⟨⟨l.toForm_spec.1, ih.1⟩, fun v => ?_⟩
    simp [conjForm, Form.Holds, l.toForm_spec.2 v, ih.2 v]

def dnfForm {n : ℕ} : List (List (Lit n)) → Form n
  | [] => .le 0 (-1)
  | c :: L => .or (conjForm c) (dnfForm L)

lemma dnfForm_spec {n : ℕ} (L : List (List (Lit n))) :
    (dnfForm L).QuantifierFree ∧ ∀ v, (dnfForm L).Holds v ↔ DNFHolds L v := by
  induction L with
  | nil => simp [dnfForm, Form.QuantifierFree, Form.Holds, DNFHolds]
  | cons c L ih =>
    refine ⟨⟨(conjForm_spec c).1, ih.1⟩, fun v => ?_⟩
    simp [dnfForm, Form.Holds, (conjForm_spec c).2 v, ih.2 v, DNFHolds]

/-- `linear-sentences`: every formula of linear inequalities with rational numbers, with "and",
"or", "not" and quantifiers over the reals, is equivalent to one without quantifiers. -/
theorem linear_sentences {n : ℕ} (φ : Form n) :
    ∃ ψ : Form n, ψ.QuantifierFree ∧ ∀ v : Fin n → ℝ, ψ.Holds v ↔ φ.Holds v := by
  obtain ⟨L, hL⟩ := φ.definable
  exact ⟨dnfForm L, (dnfForm_spec L).1, fun v => ((dnfForm_spec L).2 v).trans (hL v).symm⟩

/-! ### Leaving out a town -/

section Town

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → V → ℝ)

def walkLength {W : Type*} {H : SimpleGraph W} (e : W → W → ℝ) {u v : W} (p : H.Walk u v) : ℝ :=
  (p.darts.map fun x => e x.fst x.snd).sum

/-- The graph after `k` has been left out. -/
def without (k : V) : SimpleGraph {v : V // v ≠ k} where
  Adj i j := i ≠ j ∧ (G.Adj i j ∨ (G.Adj i k ∧ G.Adj k j))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp (fun a => a.symm) (fun a => ⟨a.2.symm, a.1.symm⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The new lengths. -/
def newLength (k : V) (i j : {v : V // v ≠ k}) : ℝ :=
  if G.Adj i j then
    if G.Adj i k ∧ G.Adj k j then min (d i j) (d i k + d k j) else d i j
  else d i k + d k j

lemma walkLength_cons {W : Type*} {H : SimpleGraph W} (e : W → W → ℝ) {u v w : W}
    (h : H.Adj u v) (p : H.Walk v w) :
    walkLength e (SimpleGraph.Walk.cons h p) = e u v + walkLength e p := by
  simp [walkLength]

lemma walkLength_nonneg {W : Type*} {H : SimpleGraph W} (e : W → W → ℝ)
    (he : ∀ i j, H.Adj i j → 0 ≤ e i j) {u v : W} (p : H.Walk u v) : 0 ≤ walkLength e p := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
  exact he _ _ y.adj

variable (hpos : ∀ i j, G.Adj i j → 0 < d i j) (k : V)
include hpos

lemma shorten : ∀ (m : ℕ) (u v : V) (hu : u ≠ k) (hv : v ≠ k) (p : G.Walk u v), p.length = m →
    ∃ q : (without G k).Walk ⟨u, hu⟩ ⟨v, hv⟩,
      walkLength (newLength G d k) q ≤ walkLength d p := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro u v hu hv p hm
    have nonneg : ∀ {a b : V} (q : G.Walk a b), 0 ≤ walkLength d q := fun q =>
      walkLength_nonneg d (fun i j h => (hpos i j h).le) q
    cases p with
    | nil => exact ⟨.nil, by simp [walkLength]⟩
    | @cons _ w _ h p =>
      by_cases hw : w = k
      · subst w
        cases p with
        | nil => exact absurd rfl hv
        | @cons _ z _ h' p =>
          have hz : z ≠ k := h'.ne'
          simp only [SimpleGraph.Walk.length_cons] at hm
          obtain ⟨q, hq⟩ := ih p.length (by omega) z v hz hv p rfl
          by_cases hzu : z = u
          · subst hzu
            refine ⟨q, ?_⟩
            rw [walkLength_cons, walkLength_cons]
            linarith [hpos _ _ h, hpos _ _ h']
          · have hne : (⟨u, hu⟩ : {x : V // x ≠ k}) ≠ ⟨z, hz⟩ :=
              fun e => hzu (Subtype.ext_iff.1 e).symm
            have adj : (without G k).Adj ⟨u, hu⟩ ⟨z, hz⟩ := ⟨hne, Or.inr ⟨h, h'⟩⟩
            refine ⟨.cons adj q, ?_⟩
            rw [walkLength_cons, walkLength_cons, walkLength_cons]
            have : newLength G d k ⟨u, hu⟩ ⟨z, hz⟩ ≤ d u k + d k z := by
              unfold newLength
              dsimp only
              split_ifs with a b
              · exact min_le_right _ _
              · exact absurd ⟨h, h'⟩ b
              · exact le_rfl
            linarith
      · simp only [SimpleGraph.Walk.length_cons] at hm
        obtain ⟨q, hq⟩ := ih p.length (by omega) w v hw hv p rfl
        have hne : (⟨u, hu⟩ : {x : V // x ≠ k}) ≠ ⟨w, hw⟩ :=
          fun e => h.ne (Subtype.ext_iff.1 e)
        have adj : (without G k).Adj ⟨u, hu⟩ ⟨w, hw⟩ := ⟨hne, Or.inl h⟩
        refine ⟨.cons adj q, ?_⟩
        rw [walkLength_cons, walkLength_cons]
        have : newLength G d k ⟨u, hu⟩ ⟨w, hw⟩ ≤ d u w := by
          unfold newLength
          dsimp only
          rw [ite_eq_left h]
          split_ifs
          · exact min_le_left _ _
          · exact le_rfl
        linarith

omit hpos [DecidableEq V] in
lemma lengthen : ∀ (u v : {x : V // x ≠ k}) (q : (without G k).Walk u v),
    ∃ p : G.Walk u v, walkLength d p = walkLength (newLength G d k) q := by
  intro u v q
  induction q with
  | nil => exact ⟨.nil, by simp [walkLength]⟩
  | @cons a b c h q ih =>
    obtain ⟨p, hp⟩ := ih
    have via : ∀ (h1 : G.Adj a k) (h2 : G.Adj k b),
        ∃ p' : G.Walk a c, walkLength d p' = d a k + d k b + walkLength d p := by
      intro h1 h2
      refine ⟨.cons h1 (.cons h2 p), ?_⟩
      rw [walkLength_cons, walkLength_cons]
      ring
    have direct : ∀ (h1 : G.Adj a b),
        ∃ p' : G.Walk a c, walkLength d p' = d a b + walkLength d p :=
      fun h1 => ⟨.cons h1 p, walkLength_cons d h1 p⟩
    rw [walkLength_cons, ← hp]
    unfold newLength
    split_ifs with h1 h2
    · rcases min_choice (d a b) (d a k + d k b) with e | e <;> rw [e]
      · exact direct h1
      · exact via h2.1 h2.2
    · exact direct h1
    · have h2 := h.2.resolve_left h1
      exact via h2.1 h2.2

/-- `leaving-out-a-town`: leaving out `k` changes no distance between two other vertices (the
distance is the infimum of the lengths of the walks, `∞` if there is none). -/
theorem leaving_out_a_town (u v : {x : V // x ≠ k}) :
    (⨅ q : (without G k).Walk u v, ENNReal.ofReal (walkLength (newLength G d k) q)) =
      ⨅ p : G.Walk u v, ENNReal.ofReal (walkLength d p) := by
  apply le_antisymm
  · refine le_iInf fun p => ?_
    obtain ⟨q, hq⟩ := shorten G d hpos k p.length u v u.2 v.2 p rfl
    exact iInf_le_of_le q (ENNReal.ofReal_le_ofReal hq)
  · refine le_iInf fun q => ?_
    obtain ⟨p, hp⟩ := lengthen G d k u v q
    exact iInf_le_of_le p (le_of_eq (by rw [hp]))

end Town

/-! ### Words without two neighbouring `b` -/

/-- The words of length `n` without two neighbouring `b` (`b` is `true`). -/
def goodWords : ℕ → Finset (List Bool)
  | 0 => {[]}
  | 1 => {[false], [true]}
  | n + 2 => (goodWords (n + 1)).image (List.cons false) ∪
      (goodWords n).image (fun w => true :: false :: w)

lemma mem_goodWords : ∀ (n : ℕ) (w : List Bool),
    w ∈ goodWords n ↔ w.length = n ∧ ¬ [true, true] <:+: w
  | 0, w => by
    cases w <;> simp [goodWords]
  | 1, w => by
    match w with
    | [] => simp [goodWords]
    | [x] => cases x <;> simp [goodWords, List.infix_cons_iff]
    | _ :: _ :: _ => simp [goodWords]
  | n + 2, w => by
    rw [goodWords, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    simp only [mem_goodWords (n + 1), mem_goodWords n]
    match w with
    | [] => simp
    | [x] => cases x <;> simp
    | false :: y :: t =>
      simp [List.infix_cons_iff (a := false), List.cons_prefix_cons]
    | true :: false :: t =>
      simp [List.infix_cons_iff (a := true), List.infix_cons_iff (a := false),
        List.cons_prefix_cons]
    | true :: true :: t =>
      simp [List.infix_cons_iff (a := true), List.cons_prefix_cons]

lemma card_goodWords_rec (n : ℕ) :
    (goodWords (n + 2)).card = (goodWords (n + 1)).card + (goodWords n).card := by
  rw [goodWords, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
    Finset.card_image_of_injective]
  · intro a b h; simpa using h
  · intro a b h; simpa using h
  · rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, _, h⟩ := Finset.mem_image.1 hy
    simp at h

/-- The number of words of length `n` in two letters with no two `b` next to each other. -/
noncomputable def wordCount (n : ℕ) : ℕ :=
  Nat.card {w : List Bool // w.length = n ∧ ¬ [true, true] <:+: w}

lemma wordCount_eq (n : ℕ) : wordCount n = (goodWords n).card :=
  Nat.subtype_card _ (mem_goodWords n)

/-- `words-without-bb`: `s 0 = 1`, `s 1 = 2` and `s n = s (n-1) + s (n-2)`. -/
theorem words_without_bb :
    wordCount 0 = 1 ∧ wordCount 1 = 2 ∧
      ∀ n, 2 ≤ n → wordCount n = wordCount (n - 1) + wordCount (n - 2) := by
  refine ⟨by rw [wordCount_eq]; rfl, by rw [wordCount_eq]; rfl, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [wordCount_eq]
  exact card_goodWords_rec m

/-! ### Elimination with polynomials -/

/-- `common-zero-of-two-quadratics`. -/
theorem common_zero_of_two_quadratics (a b c d : ℂ) :
    (∃ y : ℂ, y ^ 2 + a * y + b = 0 ∧ y ^ 2 + c * y + d = 0) ↔
      (d - b) ^ 2 + a * (d - b) * (a - c) + b * (a - c) ^ 2 = 0 := by
  constructor
  · rintro ⟨y, h1, h2⟩
    have h3 : d - b = (a - c) * y := by linear_combination h2 - h1
    rw [h3]
    linear_combination (a - c) ^ 2 * h1
  · intro h
    by_cases hac : a = c
    · subst hac
      have hbd : d = b := by
        have : (d - b) ^ 2 = 0 := by simpa using h
        exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
      subst hbd
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 / 4 - d) (n := 2) two_pos
      refine ⟨s - a / 2, ?_, ?_⟩ <;> linear_combination hs
    · have h0 : a - c ≠ 0 := sub_ne_zero.2 hac
      obtain ⟨y, hy⟩ : ∃ y, (a - c) * y = d - b := ⟨(d - b) / (a - c), mul_div_cancel₀ _ h0⟩
      have h1 : y ^ 2 + a * y + b = 0 := by
        have : (a - c) ^ 2 * (y ^ 2 + a * y + b) = 0 := by
          rw [← hy] at h
          linear_combination h
        exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 h0)
      exact ⟨y, h1, by linear_combination h1 - hy⟩

/-- `curve-that-crosses-itself`. -/
theorem curve_that_crosses_itself (x y : ℝ) :
    (∃ t : ℝ, x = t ^ 2 ∧ y = t ^ 3 - t) ↔ y ^ 2 = x * (x - 1) ^ 2 := by
  constructor
  · rintro ⟨t, rfl, rfl⟩
    ring
  · intro h
    by_cases hx : x = 1
    · subst hx
      have : y = 0 := by
        have : y ^ 2 = 0 := by rw [h]; ring
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      exact ⟨1, by norm_num, by rw [this]; norm_num⟩
    · have h0 : x - 1 ≠ 0 := sub_ne_zero.2 hx
      obtain ⟨t, ht⟩ : ∃ t, t * (x - 1) = y := ⟨y / (x - 1), div_mul_cancel₀ _ h0⟩
      have h1 : x = t ^ 2 := by
        have : (x - 1) ^ 2 * (x - t ^ 2) = 0 := by
          rw [← ht] at h
          linear_combination -h
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 h0))
      refine ⟨t, h1, ?_⟩
      rw [← ht, h1]; ring

/-! ### Heron -/

section Heron

open MeasureTheory

lemma volume_std_triangle :
    volume (convexHull ℝ ({(0, 0), (1, 0), (0, 1)} : Set (ℝ × ℝ))) = ENNReal.ofReal (1 / 2) := by
  set S : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} with hS
  have hull : convexHull ℝ ({(0, 0), (1, 0), (0, 1)} : Set (ℝ × ℝ)) = S := by
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ ?_
      · rintro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl <;> norm_num [hS]
      · rintro p ⟨p1, p2, p3⟩ q ⟨q1, q2, q3⟩ a b ha hb hab
        simp only [hS, Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add,
          Prod.smul_snd]
        refine ⟨by positivity, by positivity, ?_⟩
        nlinarith [mul_le_mul_of_nonneg_left p3 ha, mul_le_mul_of_nonneg_left q3 hb]
    · rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
      let w : Fin 3 → ℝ := ![1 - x - y, x, y]
      let z : Fin 3 → ℝ × ℝ := ![(0, 0), (1, 0), (0, 1)]
      have h := (convex_convexHull ℝ ({(0, 0), (1, 0), (0, 1)} : Set (ℝ × ℝ))).sum_mem
        (t := Finset.univ) (w := w) (z := z)
        (by
          intro i _
          fin_cases i <;> simp [w] <;> linarith)
        (by simp [w, Fin.sum_univ_three]; ring)
        (by
          intro i _
          apply subset_convexHull
          fin_cases i <;> simp [z])
      have e : ∑ i, w i • z i = (x, y) := by
        simp [w, z, Fin.sum_univ_three]
      rwa [e] at h
  rw [hull]
  have hS' : S =ᵐ[volume] regionBetween (fun _ : ℝ => (0:ℝ)) (fun x => 1 - x) (Set.Icc 0 1) := by
    have sub : regionBetween (fun _ : ℝ => (0:ℝ)) (fun x => 1 - x) (Set.Icc 0 1) ⊆ S := by
      rintro p ⟨hx, hy⟩
      exact ⟨hx.1, hy.1.le, by have := hy.2; linarith⟩
    have null : volume (S \ regionBetween (fun _ : ℝ => (0:ℝ)) (fun x => 1 - x)
        (Set.Icc 0 1)) = 0 := by
      have n1 : volume {p : ℝ × ℝ | p.2 = 0} = 0 := by
        have : {p : ℝ × ℝ | p.2 = 0} = Set.univ ×ˢ {0} := by ext p; simp
        rw [this, Measure.volume_eq_prod, Measure.prod_prod]
        simp
      have n2 : volume {p : ℝ × ℝ | p.2 = 1 - p.1} = 0 := by
        have hm : MeasurableSet {p : ℝ × ℝ | p.2 = 1 - p.1} :=
          measurableSet_eq_fun measurable_snd (measurable_const.sub measurable_fst)
        rw [Measure.volume_eq_prod, Measure.prod_apply hm]
        have : ∀ x : ℝ, (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = 1 - p.1}) = {1 - x} := by
          intro x; ext y; simp
        simp [this]
      refine measure_mono_null ?_ (measure_union_null n1 n2)
      rintro ⟨x, y⟩ ⟨⟨hx, hy, hxy⟩, hn⟩
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hc hx hy hxy
      refine hn ⟨⟨hx, by linarith⟩, lt_of_le_of_ne hy (Ne.symm hc.1),
        lt_of_le_of_ne (by linarith) hc.2⟩
    refine (ae_eq_set.2 ⟨null, ?_⟩)
    rw [Set.sdiff_eq_empty.2 sub, measure_empty]
  have key := volume_regionBetween_eq_integral (μ := (volume : Measure ℝ))
    (f := fun _ : ℝ => (0:ℝ)) (g := fun x => 1 - x) (s := Set.Icc 0 1) integrableOn_const
    ((continuous_const.sub continuous_id).integrableOn_Icc) measurableSet_Icc
    (fun x hx => by have := hx.2; show (0:ℝ) ≤ 1 - x; linarith)
  rw [← Measure.volume_eq_prod] at key
  rw [measure_congr hS', key]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp only [Pi.sub_apply, sub_zero]
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
  simp
  norm_num

/-- The area of the triangle with the corners `P`, `Q`, `R`, by the determinant. -/
lemma volume_triangle (P Q R : ℝ × ℝ) :
    volume (convexHull ℝ ({P, Q, R} : Set (ℝ × ℝ))) =
      ENNReal.ofReal (|(Q.1 - P.1) * (R.2 - P.2) - (R.1 - P.1) * (Q.2 - P.2)| / 2) := by
  let L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight (Q - P) + (LinearMap.snd ℝ ℝ ℝ).smulRight (R - P)
  have himg : ({P, Q, R} : Set (ℝ × ℝ)) =
      (fun x => P + x) '' (L '' {(0, 0), (1, 0), (0, 1)}) := by
    simp [L, Set.image_insert_eq]
  have hdet : LinearMap.det L = (Q.1 - P.1) * (R.2 - P.2) - (R.1 - P.1) * (Q.2 - P.2) := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, L]
  have htr : convexHull ℝ ((fun x => P + x) '' (L '' {(0, 0), (1, 0), (0, 1)})) =
      (fun x => P + x) '' (L '' convexHull ℝ {(0, 0), (1, 0), (0, 1)}) := by
    rw [L.image_convexHull]
    exact ((AffineMap.const ℝ (ℝ × ℝ) P + AffineMap.id ℝ (ℝ × ℝ)).image_convexHull _).symm
  rw [himg, htr, Set.image_add_left, measure_preimage_add,
    Measure.addHaar_image_linearMap, hdet, volume_std_triangle,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  ring

/-- The euclidean distance in the plane. -/
noncomputable def side (P Q : ℝ × ℝ) : ℝ := Real.sqrt ((P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2)

/-- `heron`: the area is the Lebesgue measure of the triangle. -/
theorem heron (P Q R : ℝ × ℝ) (a b c F : ℝ) (ha : a = side Q R) (hb : b = side R P)
    (hc : c = side P Q)
    (hF : F = (volume (convexHull ℝ ({P, Q, R} : Set (ℝ × ℝ)))).toReal) :
    16 * F ^ 2 = (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) := by
  have sq : ∀ X Y : ℝ × ℝ, side X Y ^ 2 = (X.1 - Y.1) ^ 2 + (X.2 - Y.2) ^ 2 :=
    fun X Y => Real.sq_sqrt (by positivity)
  have ha2 := sq Q R
  have hb2 := sq R P
  have hc2 := sq P Q
  rw [← ha] at ha2
  rw [← hb] at hb2
  rw [← hc] at hc2
  rw [volume_triangle, ENNReal.toReal_ofReal (by positivity)] at hF
  have e : (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)
      = 2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2)
        - ((a ^ 2) ^ 2 + (b ^ 2) ^ 2 + (c ^ 2) ^ 2) := by ring
  rw [e, hF, div_pow, sq_abs, ha2, hb2, hc2]
  ring

end Heron

/-! ### Waiting for a pattern -/

section Waiting

open MeasureTheory

/-- A fair coin; `true` is heads. -/
noncomputable def coin : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

lemma coin_singleton (x : Bool) : coin {x} = 2⁻¹ := by
  cases x <;> simp [coin]

/-- Independent tosses of a fair coin. -/
noncomputable def tosses : Measure (ℕ → Bool) := Measure.infinitePi (fun _ => coin)

/-- The number of tosses until `x` and directly after it `y` have come (`∞` if never). -/
noncomputable def waitTime (x y : Bool) (ω : ℕ → Bool) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : ∃ i, i + 2 = n ∧ ω i = x ∧ ω (i + 1) = y), (n : ℝ≥0∞)

def notYet (x y : Bool) (n : ℕ) : Set (ℕ → Bool) :=
  {ω | ¬ ∃ i, i + 2 ≤ n ∧ ω i = x ∧ ω (i + 1) = y}

lemma mem_notYet (x y : Bool) (n : ℕ) (ω : ℕ → Bool) :
    ω ∈ notYet x y n ↔ ¬ ∃ i, i + 2 ≤ n ∧ ω i = x ∧ ω (i + 1) = y := Iff.rfl

lemma measurableSet_notYet (x y : Bool) (n : ℕ) : MeasurableSet (notYet x y n) := by
  have : notYet x y n = (⋃ i, ⋃ (_ : i + 2 ≤ n),
      ((fun ω : ℕ → Bool => ω i) ⁻¹' {x}) ∩ ((fun ω : ℕ → Bool => ω (i + 1)) ⁻¹' {y}))ᶜ := by
    ext ω
    rw [mem_notYet, Set.mem_compl_iff]
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      exists_prop]
  rw [this]
  refine (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => ?_).compl
  exact (measurable_pi_apply i (measurableSet_singleton x)).inter
    (measurable_pi_apply (i + 1) (measurableSet_singleton y))

lemma tsum_lt (N : ℕ) : (∑' n : ℕ, if n < N then (1 : ℝ≥0∞) else 0) = N := by
  rw [tsum_eq_sum (s := Finset.range N)]
  · rw [Finset.sum_congr rfl (fun n hn => ite_eq_left (Finset.mem_range.1 hn))]
    simp
  · intro n hn
    rw [ite_eq_right (by simpa using hn)]

open Classical in
lemma waitTime_eq (x y : Bool) (ω : ℕ → Bool) :
    waitTime x y ω = ∑' n, (notYet x y n).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
  by_cases h : ∃ n, ∃ i, i + 2 = n ∧ ω i = x ∧ ω (i + 1) = y
  · have hN := Nat.find_spec h
    have e1 : waitTime x y ω = (Nat.find h : ℝ≥0∞) := by
      apply le_antisymm
      · exact iInf₂_le (Nat.find h) hN
      · exact le_iInf₂ fun n hn => by exact_mod_cast Nat.find_min' h hn
    have e2 : ∀ n, (notYet x y n).indicator (fun _ => (1 : ℝ≥0∞)) ω
        = if n < Nat.find h then 1 else 0 := by
      intro n
      have : ω ∈ notYet x y n ↔ n < Nat.find h := by
        constructor
        · intro hn
          by_contra hc
          obtain ⟨i, hi, p⟩ := hN
          exact hn ⟨i, by omega, p⟩
        · rintro hn ⟨i, hi, p⟩
          have := Nat.find_min' h (m := i + 2) ⟨i, rfl, p⟩
          omega
      rw [Set.indicator_apply]
      exact if_congr this rfl rfl
    rw [e1, tsum_congr e2, tsum_lt]
  · have e1 : waitTime x y ω = ⊤ := by
      simp only [waitTime, iInf_eq_top]
      intro n hn
      exact absurd ⟨n, hn⟩ h
    have e2 : ∀ n, (notYet x y n).indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 := by
      intro n
      refine Set.indicator_of_mem ?_ _
      rintro ⟨i, _, p⟩
      exact h ⟨i + 2, i, rfl, p⟩
    rw [e1, tsum_congr e2, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]

lemma lintegral_waitTime (x y : Bool) :
    ∫⁻ ω, waitTime x y ω ∂tosses = ∑' n, tosses (notYet x y n) := by
  simp only [waitTime_eq]
  rw [lintegral_tsum]
  · exact tsum_congr fun n => lintegral_indicator_one (measurableSet_notYet x y n)
  · exact fun n => (measurable_const.indicator (measurableSet_notYet x y n)).aemeasurable

lemma tosses_cylinder (w : List Bool) :
    tosses {ω | (List.range w.length).map ω = w} = (2⁻¹ : ℝ≥0∞) ^ w.length := by
  have : {ω : ℕ → Bool | (List.range w.length).map ω = w}
      = Set.pi (Finset.range w.length : Set ℕ) (fun i => {w.getD i false}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio,
      Set.mem_singleton_iff]
    constructor
    · intro h i hi
      have := congrArg (fun l => l.getD i false) h
      simpa [List.getD_eq_getElem?_getD, hi] using this
    · intro h
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range]
        rw [h i h2]
        simp [List.getD_eq_getElem?_getD, h2]
  rw [this, tosses, Measure.infinitePi_pi]
  · simp [coin_singleton]
  · exact fun i _ => measurableSet_singleton _

lemma tosses_of_words (s : Set (ℕ → Bool)) (n : ℕ) (W : Finset (List Bool))
    (hW : ∀ w ∈ W, w.length = n) (hs : ∀ ω, ω ∈ s ↔ (List.range n).map ω ∈ W) :
    tosses s = W.card * (2⁻¹ : ℝ≥0∞) ^ n := by
  have : s = ⋃ w ∈ W, {ω | (List.range n).map ω = w} := by
    ext ω
    simp [hs]
  rw [this, measure_biUnion_finset]
  · rw [Finset.sum_congr rfl (g := fun _ => (2⁻¹ : ℝ≥0∞) ^ n)]
    · simp
    · intro w hw
      rw [← hW w hw, tosses_cylinder]
  · intro a _ b _ hab
    refine Set.disjoint_left.2 fun ω h1 h2 => hab ?_
    exact h1.symm.trans h2
  · intro w hw
    have : {ω : ℕ → Bool | (List.range n).map ω = w}
        = ⋂ i ∈ Finset.range n, (fun ω : ℕ → Bool => ω i) ⁻¹' {w.getD i false} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Set.mem_preimage,
        Set.mem_singleton_iff]
      have hl := hW w hw
      constructor
      · intro h i hi
        rw [← h]
        simp [List.getD_eq_getElem?_getD, hi]
      · intro h
        apply List.ext_getElem
        · simp [hl]
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_range]
          rw [h i (by omega)]
          simp [List.getD_eq_getElem?_getD, h2]
    rw [this]
    exact Finset.measurableSet_biInter _ fun i _ =>
      measurable_pi_apply i (measurableSet_singleton _)

lemma pattern_iff (x y : Bool) (n : ℕ) (ω : ℕ → Bool) :
    (∃ i, i + 2 ≤ n ∧ ω i = x ∧ ω (i + 1) = y) ↔ [x, y] <:+: (List.range n).map ω := by
  rw [List.infix_iff_getElem?]
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    refine ⟨i, by simp only [List.length_cons, List.length_nil, List.length_map, List.length_range]; omega, fun j hj => ?_⟩
    match j, hj with
    | 0, _ => simp [show i < n by omega, h1]
    | 1, _ =>
      rw [show 1 + i = i + 1 by omega]
      simp [show i + 1 < n by omega, h2]
  · rintro ⟨i, hi, h⟩
    simp only [List.length_cons, List.length_nil, List.length_map, List.length_range] at hi
    refine ⟨i, by omega, ?_, ?_⟩
    · have := h 0 (by simp)
      simpa [show i < n by omega] using this
    · have := h 1 (by simp)
      rw [show 1 + i = i + 1 by omega] at this
      simpa [show i + 1 < n by omega] using this

lemma measure_notYet_HH (n : ℕ) :
    tosses (notYet true true n) = ((goodWords n).card : ℝ≥0∞) * 2⁻¹ ^ n := by
  refine tosses_of_words _ n _ (fun w hw => ((mem_goodWords n w).1 hw).1) (fun ω => ?_)
  rw [mem_goodWords, ← pattern_iff, mem_notYet]
  exact ⟨fun h => ⟨by simp, h⟩, fun h => h.2⟩

/-- Words without "heads, then tails". -/
def htWords (n : ℕ) : Finset (List Bool) :=
  (Finset.range (n + 1)).image (fun k => List.replicate k false ++ List.replicate (n - k) true)

lemma mem_htWords (n : ℕ) (w : List Bool) :
    w ∈ htWords n ↔ w.length = n ∧ ¬ [true, false] <:+: w := by
  have main : ∀ w : List Bool, ¬ [true, false] <:+: w ↔
      ∃ a b, w = List.replicate a false ++ List.replicate b true := by
    intro w
    induction w with
    | nil => exact ⟨fun _ => ⟨0, 0, rfl⟩, fun _ => by simp⟩
    | cons x t ih =>
      cases x
      · have h1 : [true, false] <:+: false :: t ↔ [true, false] <:+: t := by
          simp [List.infix_cons_iff (a := false), List.cons_prefix_cons]
        rw [h1, ih]
        constructor
        · rintro ⟨a, b, rfl⟩
          exact ⟨a + 1, b, by simp [List.replicate_succ]⟩
        · rintro ⟨a, b, h⟩
          cases a with
          | zero => cases b <;> simp [List.replicate_succ] at h
          | succ a => exact ⟨a, b, by simpa [List.replicate_succ] using h⟩
      · have h1 : [true, false] <:+: true :: t ↔ false ∈ t := by
          rw [List.infix_cons_iff]
          constructor
          · rintro (h | h)
            · rw [List.cons_prefix_cons] at h
              exact h.2.subset (by simp)
            · exact h.subset (by simp)
          · intro h
            clear ih
            induction t with
            | nil => simp at h
            | cons y s ih2 =>
              cases y
              · exact Or.inl (by simp [List.cons_prefix_cons])
              · have := ih2 (by simpa using h)
                refine Or.inr ?_
                rcases this with h' | h'
                · exact (List.infix_cons_iff).2 (Or.inl (by simpa [List.cons_prefix_cons] using h'))
                · exact (List.infix_cons_iff).2 (Or.inr h')
        rw [h1]
        constructor
        · intro h
          refine ⟨0, t.length + 1, ?_⟩
          have : t = List.replicate t.length true :=
            List.eq_replicate_of_mem fun y hy => by
              cases y
              · exact absurd hy h
              · rfl
          simp only [List.replicate_zero, List.nil_append, List.replicate_succ]
          rw [← this]
        · rintro ⟨a, b, h⟩
          cases a with
          | succ a => simp [List.replicate_succ] at h
          | zero =>
            cases b with
            | zero => simp at h
            | succ b =>
              simp [List.replicate_succ] at h
              rw [h]
              simp [List.mem_replicate]
  rw [main]
  simp only [htWords, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨by simp; omega, k, n - k, rfl⟩
  · rintro ⟨hl, a, b, rfl⟩
    simp at hl
    exact ⟨a, by omega, by rw [show n - a = b by omega]⟩

lemma card_htWords (n : ℕ) : (htWords n).card = n + 1 := by
  rw [htWords, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb h
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  have := congrArg (List.count false) h
  simpa [List.count_replicate] using this

lemma measure_notYet_HT (n : ℕ) :
    tosses (notYet true false n) = ((n + 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ n := by
  rw [← card_htWords]
  refine tosses_of_words _ n _ (fun w hw => ((mem_htWords n w).1 hw).1) (fun ω => ?_)
  rw [mem_htWords, ← pattern_iff, mem_notYet]
  exact ⟨fun h => ⟨by simp, h⟩, fun h => h.2⟩

lemma ofReal_term (k n : ℕ) :
    (k : ℝ≥0∞) * 2⁻¹ ^ n = ENNReal.ofReal ((k : ℝ) * (1 / 2) ^ n) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos,
    ENNReal.ofReal_ofNat]

lemma hasSum_HH : HasSum (fun n => ((goodWords n).card : ℝ) * (1 / 2) ^ n) 6 := by
  set f : ℕ → ℝ := fun n => ((goodWords n).card : ℝ) * (1 / 2) ^ n with hf
  have bound : ∀ n, ((goodWords n).card : ℝ) ≤ 2 * (5 / 3) ^ n ∧
      ((goodWords (n + 1)).card : ℝ) ≤ 2 * (5 / 3) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      have h0 : (goodWords 0).card = 1 := rfl
      have h1 : (goodWords 1).card = 2 := rfl
      norm_num [h0, h1]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [card_goodWords_rec]
      push_cast
      have h := pow_nonneg (by norm_num : (0:ℝ) ≤ 5 / 3) n
      have h1 := ih.1
      have h2 := ih.2
      rw [pow_succ] at h2
      rw [pow_succ, pow_succ]
      nlinarith
  have summ : Summable f := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 5 / 6) (by norm_num)).mul_left 2)
    have : (5 / 6 : ℝ) ^ n = (5 / 3) ^ n * (1 / 2) ^ n := by
      rw [← mul_pow]; norm_num
    rw [this, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (bound n).1 (by positivity)
  have rec' : ∀ n, f (n + 2) = f (n + 1) / 2 + f n / 4 := by
    intro n
    simp only [hf, card_goodWords_rec, pow_succ]
    push_cast
    ring
  have s1 : Summable (fun n => f (n + 1)) := (summable_nat_add_iff 1).2 summ
  have e1 := summ.tsum_eq_zero_add
  have e2 := s1.tsum_eq_zero_add
  have e3 : ∑' n, f (n + 1 + 1) = (∑' n, f (n + 1)) / 2 + (∑' n, f n) / 4 := by
    rw [tsum_congr (fun n => rec' n), Summable.tsum_add (s1.div_const 2) (summ.div_const 4),
      tsum_div_const, tsum_div_const]
  have f0 : f 0 = 1 := by simp [hf, goodWords]
  have f1 : f (0 + 1) = 1 := by
    have h1 : (goodWords 1).card = 2 := rfl
    simp [hf, h1]
  have : ∑' n, f n = 6 := by linarith
  exact this ▸ summ.hasSum

lemma hasSum_HT : HasSum (fun n => ((n + 1 : ℕ) : ℝ) * (1 / 2) ^ n) 4 := by
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
  have h2 := hasSum_geometric_two
  have h := h1.add h2
  have e : (1 / 2 : ℝ) / (1 - 1 / 2) ^ 2 + 2 = 4 := by norm_num
  rw [e] at h
  refine h.congr_fun fun n => ?_
  push_cast
  ring

/-- `waiting-for-heads`: the expected waiting time for heads twice is `6`, for heads and then
tails it is `4`. -/
theorem waiting_for_heads :
    ∫⁻ ω, waitTime true true ω ∂tosses = 6 ∧ ∫⁻ ω, waitTime true false ω ∂tosses = 4 := by
  refine ⟨?_, ?_⟩
  · rw [lintegral_waitTime]
    simp only [measure_notYet_HH, ofReal_term]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hasSum_HH.summable,
      hasSum_HH.tsum_eq]
    norm_num
  · rw [lintegral_waitTime]
    simp only [measure_notYet_HT, ofReal_term]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hasSum_HT.summable,
      hasSum_HT.tsum_eq]
    norm_num

end Waiting

/-! ### The other size -/

/-- `the-other-size`. -/
theorem the_other_size {K : Type*} [Field K] {m n : ℕ} (_hm : 1 ≤ m) (_hn : 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin m) K) (h1 : (1 - A * B) * C = 1) (h2 : C * (1 - A * B) = 1) :
    (1 - B * A) * (1 + B * C * A) = 1 ∧ (1 + B * C * A) * (1 - B * A) = 1 := by
  have e1 : C - A * (B * C) = 1 := by
    rwa [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc] at h1
  have e2 : C - C * (A * B) = 1 := by
    rwa [Matrix.mul_sub, Matrix.mul_one] at h2
  constructor
  · have k : (1 - B * A) * (B * C * A) = B * ((C - A * (B * C)) * A) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
    rw [Matrix.mul_add, Matrix.mul_one, k, e1, Matrix.one_mul, sub_add_cancel]
  · have k : (B * C * A) * (1 - B * A) = B * ((C - C * (A * B)) * A) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    rw [Matrix.add_mul, Matrix.one_mul, k, e2, Matrix.one_mul, sub_add_cancel]

end Arche.Lessons.Claims.P3082B09
