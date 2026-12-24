import Mathlib.SetTheory.Cardinal.Finite
import Arche.Lessons.First.W9Series.Invertible

/-! Classes of objects with sizes: unions, pairs and finite sequences. -/

namespace Arche.Lessons.First.W9Series.Operations

open Finset PowerSeries
open Arche.Lessons.First.W9Series.Invertible (geo)

/-- A class (comb.genfun.ordinary): only finitely many objects have the size `n`, for every `n`. -/
def IsClass {α : Type*} (s : α → ℕ) : Prop := ∀ n, Finite {a // s a = n}

/-- The number of objects of size `n`. -/
noncomputable def number {α : Type*} (s : α → ℕ) (n : ℕ) : ℕ := Nat.card {a // s a = n}

/-- The generating function of a class. -/
noncomputable def gf {α : Type*} (s : α → ℕ) : ℤ⟦X⟧ := mk fun n => (number s n : ℤ)

/-- The size of a finite sequence is the sum of the sizes. -/
def seqSize {α : Type*} (s : α → ℕ) (l : List α) : ℕ := (l.map s).sum

variable {α β : Type*}

/-- Renaming the objects changes neither the class property nor the series. -/
lemma transport {s : α → ℕ} {t : β → ℕ} (e : α ≃ β) (h : ∀ a, t (e a) = s a) (ht : IsClass t) :
    IsClass s ∧ gf s = gf t := by
  have f (n : ℕ) : {a // s a = n} ≃ {b // t b = n} := e.subtypeEquiv fun a => by rw [h]
  refine ⟨fun n => ?_, ?_⟩
  · have := ht n
    exact Finite.of_equiv _ (f n).symm
  · ext n
    simp only [gf, coeff_mk, number, Nat.card_congr (f n)]

/-- Step 1. The objects of size `n` in a disjoint union. -/
lemma union {Ω : Type*} {A B : Set Ω} (dis : Disjoint A B) {s : A → ℕ} {t : B → ℕ}
    {u : ↥(A ∪ B) → ℕ} (hs : IsClass s) (ht : IsClass t)
    (hA : ∀ a : A, u ⟨a, Or.inl a.2⟩ = s a) (hB : ∀ b : B, u ⟨b, Or.inr b.2⟩ = t b) :
    IsClass u ∧ gf u = gf s + gf t := by
  have key (n : ℕ) : Nonempty ({a // s a = n} ⊕ {b // t b = n} ≃ {x // u x = n}) := by
    let f : {a // s a = n} ⊕ {b // t b = n} → {x // u x = n} := Sum.elim
      (fun a => ⟨⟨a.1, Or.inl a.1.2⟩, (hA a.1).trans a.2⟩)
      (fun b => ⟨⟨b.1, Or.inr b.1.2⟩, (hB b.1).trans b.2⟩)
    refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
    · rintro (⟨⟨a, ha⟩, ea⟩ | ⟨⟨a, ha⟩, ea⟩) (⟨⟨b, hb⟩, eb⟩ | ⟨⟨b, hb⟩, eb⟩) h
      · simp only [f, Sum.elim_inl, Subtype.mk.injEq] at h
        obtain rfl : a = b := congrArg Subtype.val h
        rfl
      · simp only [f, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h
        obtain rfl : a = b := congrArg Subtype.val h
        exact (Set.disjoint_left.mp dis ha hb).elim
      · simp only [f, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h
        obtain rfl : a = b := congrArg Subtype.val h
        exact (Set.disjoint_left.mp dis hb ha).elim
      · simp only [f, Sum.elim_inr, Subtype.mk.injEq] at h
        obtain rfl : a = b := congrArg Subtype.val h
        rfl
    · rintro ⟨⟨x, hx | hx⟩, e⟩
      · exact ⟨Sum.inl ⟨⟨x, hx⟩, (hA ⟨x, hx⟩).symm.trans e⟩, rfl⟩
      · exact ⟨Sum.inr ⟨⟨x, hx⟩, (hB ⟨x, hx⟩).symm.trans e⟩, rfl⟩
  refine ⟨fun n => ?_, ?_⟩
  · have := hs n; have := ht n
    exact Finite.of_equiv _ (key n).some
  · ext n
    have := hs n; have := ht n
    simp only [gf, coeff_mk, map_add, number]
    rw [← Nat.card_congr (key n).some, Nat.card_sum, Nat.cast_add]

/-- Step 2. The pairs of size `n`, sorted by the size `i ≤ n` of the first part. -/
def sorts (s : α → ℕ) (t : β → ℕ) (n : ℕ) :
    {p : α × β // s p.1 + t p.2 = n} ≃
      Σ i : Fin (n + 1), {a // s a = i} × {b // t b = n - i} where
  toFun p := ⟨⟨s p.1.1, by have := p.2; omega⟩, ⟨p.1.1, rfl⟩, ⟨p.1.2, by
    have := p.2; simp only; omega⟩⟩
  invFun q := ⟨(q.2.1.1, q.2.2.1), by
    have := q.2.1.2; have := q.2.2.2; have := q.1.2; simp only; omega⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨i, hi⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩
    simp only at ha hb
    subst ha
    rfl

/-- Step 2. There are `aᵢ bₙ₋ᵢ` pairs of the `i`-th sort. -/
lemma pairs {s : α → ℕ} {t : β → ℕ} (hs : IsClass s) (ht : IsClass t) :
    IsClass (fun p : α × β => s p.1 + t p.2) ∧
      gf (fun p : α × β => s p.1 + t p.2) = gf s * gf t := by
  refine ⟨fun n => ?_, ?_⟩
  · have := hs; have := ht
    have (i : Fin (n + 1)) : Finite ({a // s a = i} × {b // t b = n - i}) := by
      have := hs i; have := ht (n - i); infer_instance
    exact Finite.of_equiv _ (sorts s t n).symm
  · ext n
    have (i : Fin (n + 1)) : Finite ({a // s a = i} × {b // t b = n - i}) := by
      have := hs i; have := ht (n - i); infer_instance
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [gf, coeff_mk, number]
    rw [Nat.card_congr (sorts s t n), Nat.card_sigma, Finset.sum_range]
    simp [Nat.card_prod]

/-- The empty sequence is the only one of length 0. -/
lemma empty_sequence (s : α → ℕ) :
    IsClass (fun l : {l : List α // l.length = 0} => seqSize s l) ∧
      gf (fun l : {l : List α // l.length = 0} => seqSize s l) = 1 := by
  have uni : Unique {l : List α // l.length = 0} :=
    ⟨⟨⟨[], rfl⟩⟩, fun l => Subtype.ext (List.length_eq_zero_iff.mp l.2)⟩
  refine ⟨fun n => inferInstance, ?_⟩
  ext n
  have z (l : {l : List α // l.length = 0}) : seqSize s l = 0 := by
    rw [List.length_eq_zero_iff.mp l.2]; rfl
  simp only [gf, coeff_mk, number, z, coeff_one]
  split_ifs with h
  · subst h; simp
  · have : IsEmpty {l : {l : List α // l.length = 0} // 0 = n} := ⟨fun l => h l.2.symm⟩
    simp

/-- A sequence of length `k+1` is a pair of its first object and a sequence of length `k`. -/
def cut (α : Type*) (k : ℕ) :
    {l : List α // l.length = k + 1} ≃ α × {l : List α // l.length = k} where
  toFun l := (l.1.head (by intro h; have := l.2; simp [h] at this), ⟨l.1.tail, by simp [l.2]⟩)
  invFun p := ⟨p.1 :: p.2.1, by simp [p.2.2]⟩
  left_inv l := Subtype.ext (by simp)
  right_inv p := by simp

/-- Step 3. The sequences of length `k` have the generating function `A^k`. -/
lemma of_length {s : α → ℕ} (hs : IsClass s) (k : ℕ) :
    IsClass (fun l : {l : List α // l.length = k} => seqSize s l) ∧
      gf (fun l : {l : List α // l.length = k} => seqSize s l) = gf s ^ k := by
  induction k with
  | zero => simpa using empty_sequence s
  | succ k ih =>
    obtain ⟨c, g⟩ := pairs hs ih.1
    obtain ⟨c', g'⟩ := transport (s := fun l : {l : List α // l.length = k + 1} => seqSize s l)
      (cut α k) (fun l => by
        obtain ⟨l, hl⟩ := l
        cases l with
        | nil => simp at hl
        | cons a l => simp [cut, seqSize]) c
    exact ⟨c', by rw [g', g, ih.2, pow_succ']⟩

/-- Step 3. If all sizes are positive, a sequence of length `k` has at least the size `k`. -/
lemma length_le {s : α → ℕ} (pos : ∀ a, s a ≠ 0) (l : List α) : l.length ≤ seqSize s l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := pos a
    simp only [seqSize, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

/-- Step 3. The sequences of size `n`, sorted by their length `k ≤ n`. -/
def lengths {s : α → ℕ} (pos : ∀ a, s a ≠ 0) (n : ℕ) :
    {l : List α // seqSize s l = n} ≃
      Σ k : Fin (n + 1), {l : {l : List α // l.length = k} // seqSize s l = n} where
  toFun l := ⟨⟨l.1.length, by have := length_le pos l.1; have := l.2; omega⟩, ⟨l.1, rfl⟩, l.2⟩
  invFun q := ⟨q.2.1.1, q.2.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨k, hk⟩, ⟨l, hl⟩, e⟩
    simp only at hl
    subst hl
    rfl

/-- Step 3. The class of all finite sequences. -/
lemma sequences {s : α → ℕ} (hs : IsClass s) (pos : ∀ a, s a ≠ 0) :
    IsClass (seqSize s) ∧ gf (seqSize s) = geo (gf s) ∧ (1 - gf s) * gf (seqSize s) = 1 := by
  have h0 : coeff 0 (gf s) = 0 := by
    have : IsEmpty {a // s a = 0} := ⟨fun a => pos a.1 a.2⟩
    simp only [gf, coeff_mk, number, Nat.card_of_isEmpty, Nat.cast_zero]
  have fin (n : ℕ) (k : Fin (n + 1)) :
      Finite {l : {l : List α // l.length = k} // seqSize s l = n} := (of_length hs k).1 n
  have g : gf (seqSize s) = geo (gf s) := by
    ext n
    have := fin n
    rw [geo, coeff_mk, map_sum, Finset.sum_range, gf, coeff_mk, number,
      Nat.card_congr (lengths pos n), Nat.card_sigma, Nat.cast_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← (of_length hs k).2, gf, coeff_mk, number]
  refine ⟨fun n => ?_, g, ?_⟩
  · have := fin n
    exact Finite.of_equiv _ (lengths pos n).symm
  · rw [g]
    exact ((Invertible.invertible ℤ).2.1 _ h0).2.1

/-- comb.genfun.operations.proof. Parts (a), (b) and (c); in (a) the size on the union is the
given one on each of the two disjoint sets. -/
theorem operations :
    (∀ (Ω : Type*) (A B : Set Ω) (s : A → ℕ) (t : B → ℕ) (u : ↥(A ∪ B) → ℕ),
      Disjoint A B → IsClass s → IsClass t →
      (∀ a : A, u ⟨a, Or.inl a.2⟩ = s a) → (∀ b : B, u ⟨b, Or.inr b.2⟩ = t b) →
      IsClass u ∧ gf u = gf s + gf t) ∧
    (∀ (α β : Type*) (s : α → ℕ) (t : β → ℕ), IsClass s → IsClass t →
      IsClass (fun p : α × β => s p.1 + t p.2) ∧
      gf (fun p : α × β => s p.1 + t p.2) = gf s * gf t) ∧
    (∀ (α : Type*) (s : α → ℕ), IsClass s → (∀ a, s a ≠ 0) →
      IsClass (seqSize s) ∧ (1 - gf s) * gf (seqSize s) = 1) :=
  ⟨fun _ _ _ _ _ _ d hs ht hA hB => union d hs ht hA hB, fun _ _ _ _ hs ht => pairs hs ht,
    fun _ _ hs pos => ⟨(sequences hs pos).1, (sequences hs pos).2.2⟩⟩

/-- An object of size 0 may be repeated: there are infinitely many sequences of size 0. -/
lemma repeated {s : α → ℕ} (e : α) (he : s e = 0) : Infinite {l : List α // seqSize s l = 0} := by
  refine Infinite.of_injective (fun k : ℕ => ⟨List.replicate k e, by simp [seqSize, he]⟩) ?_
  intro j k h
  simpa using congrArg (fun l => l.1.length) h

/-- comb.genfun.false-empty-piece.witness. The claim fails for one object of size 0. Then the
remarks: finitely many objects have size at most `n`; with positive sizes the conclusion holds;
here `A = 1`, and `1 - 1` has no inverse; in general `1 - A` begins with `1 - a₀`; for `a₀ = 2` it
begins with `-1` and has an inverse, but the sequences of size 0 are infinite in number. -/
theorem empty_piece :
    (¬ ∀ (α : Type) (s : α → ℕ), IsClass s → ∀ n, Finite {l : List α // seqSize s l = n}) ∧
    (IsClass (fun _ : Unit => 0) ∧ Infinite {l : List Unit // seqSize (fun _ => 0) l = 0}) ∧
    (∀ (α : Type) (s : α → ℕ), IsClass s → ∀ n, {a | s a ≤ n}.Finite) ∧
    (∀ (α : Type) (s : α → ℕ), IsClass s → (∀ a, 1 ≤ s a) →
      (∀ l, l.length ≤ seqSize s l) ∧ IsClass (seqSize s)) ∧
    (gf (fun _ : Unit => 0) = 1 ∧ ¬ ∃ B : ℤ⟦X⟧, (1 - gf (fun _ : Unit => 0)) * B = 1) ∧
    (∀ (α : Type) (s : α → ℕ), coeff 0 (1 - gf s) = 1 - (number s 0 : ℤ)) ∧
    (∀ (α : Type) (s : α → ℕ), IsClass s → number s 0 = 2 →
      coeff 0 (1 - gf s) = -1 ∧ (∃ B, (1 - gf s) * B = 1) ∧
      Infinite {l : List α // seqSize s l = 0}) := by
  have cl : IsClass (fun _ : Unit => 0) := fun n => inferInstance
  have inf : Infinite {l : List Unit // seqSize (fun _ => 0) l = 0} := repeated () rfl
  have one : gf (fun _ : Unit => 0) = 1 := by
    ext n
    simp only [gf, coeff_mk, number, coeff_one]
    split_ifs with h
    · subst h; simp
    · have : IsEmpty {a : Unit // 0 = n} := ⟨fun l => h l.2.symm⟩
      simp
  have c0 (α : Type) (s : α → ℕ) : coeff 0 (1 - gf s) = 1 - (number s 0 : ℤ) := by
    rw [map_sub, gf, coeff_mk, coeff_one, ite_eq_left rfl]
  refine ⟨fun h => ?_, ⟨cl, inf⟩, fun α s hs n => ?_, fun α s hs pos => ?_, ⟨one, ?_⟩, c0,
    fun α s _ h2 => ?_⟩
  · have := h Unit _ cl 0
    exact not_finite {l : List Unit // seqSize (fun _ => 0) l = 0}
  · have : {a | s a ≤ n} = ⋃ i ∈ Set.Iic n, {a | s a = i} := by ext; simp
    rw [this]
    exact (Set.finite_Iic n).biUnion fun i _ => Set.finite_coe_iff.mp (hs i)
  · have p (a) : s a ≠ 0 := by have := pos a; omega
    exact ⟨length_le p, (sequences hs p).1⟩
  · rintro ⟨B, h⟩
    rw [one, sub_self, zero_mul] at h
    exact zero_ne_one h
  · have m1 : coeff 0 (1 - gf s) = -1 := by rw [c0, h2]; norm_num
    refine ⟨m1, ((Invertible.invertible ℤ).1 _).mpr ⟨-1, by rw [m1]; norm_num⟩, ?_⟩
    have : Nonempty {a // s a = 0} := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp [number] at h2
    obtain ⟨e, he⟩ := this
    exact repeated e he

end Arche.Lessons.First.W9Series.Operations
