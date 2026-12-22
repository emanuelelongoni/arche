import Arche.Lessons.Linear.Pivots
import Mathlib.Tactic.FieldSimp

open Matrix Arche.Pivots
namespace Arche.RowRepresentatives

variable {K : Type*} [Field K] {m n : ℕ}

def Rel (A B : Matrix (Fin m) (Fin n) K) : Prop :=
  ∃ P : (Matrix (Fin m) (Fin m) K)ˣ, (P : Matrix (Fin m) (Fin m) K) * A = B

theorem equivalence : Equivalence (@Rel K _ m n) where
  refl A := ⟨1, by simp⟩
  symm := by
    rintro A _ ⟨P, rfl⟩
    exact ⟨P⁻¹, by rw [← Matrix.mul_assoc]; simp⟩
  trans := by
    rintro A _ _ ⟨P, rfl⟩ ⟨Q, rfl⟩
    exact ⟨Q * P, by simp [Matrix.mul_assoc]⟩

def swapRows (k r : Fin m) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i t => if Equiv.swap k r i = t then 1 else 0

private theorem swap_apply (A : Matrix (Fin m) (Fin n) K) (k r i : Fin m) (b : Fin n) :
    (swapRows (K := K) k r * A) i b = A (Equiv.swap k r i) b := by
  simp [swapRows, Matrix.mul_apply]

private theorem swap_rel (A : Matrix (Fin m) (Fin n) K) (k r : Fin m) :
    Rel A (swapRows (K := K) k r * A) := by
  have inv : (swapRows (K := K) k r : Matrix _ _ K) * swapRows (K := K) k r = 1 := by
    ext i b
    rw [swap_apply]
    simp [swapRows, Matrix.one_apply]
  exact ⟨⟨_, _, inv, inv⟩, rfl⟩

def addRows (k : Fin m) (c : Fin m → K) : Matrix (Fin m) (Fin m) K :=
  1 + Matrix.of fun i t => if k = t then c i else 0

private theorem add_apply (A : Matrix (Fin m) (Fin n) K) (k i : Fin m) (c : Fin m → K)
    (b : Fin n) : (addRows k c * A) i b = A i b + c i * A k b := by
  rw [addRows, Matrix.add_mul, Matrix.one_mul]
  simp [Matrix.mul_apply, ite_mul]

private theorem cancel_rows (k : Fin m) (c d : Fin m → K) (h : ∀ i, d i + c i * (1 + d k) = 0) :
    addRows k c * addRows k d = 1 := by
  ext i t
  rw [add_apply]
  by_cases e : k = t
  · subst t
    simp only [addRows, Matrix.add_apply, Matrix.of_apply, ite_true, Matrix.one_apply, eq_self]
    rw [add_assoc, h, add_zero]
  · simp [addRows, Matrix.one_apply, e]

private theorem clear_rel (A : Matrix (Fin m) (Fin n) K) (k : Fin m) (c : Fin m → K)
    (a : K) (ha : a ≠ 0) (hc : c k = a⁻¹ - 1) : Rel A (addRows k c * A) := by
  let d := fun i => -c i * a
  have hd : d k = a - 1 := by
    dsimp [d]
    rw [hc]
    field_simp
    ring
  refine ⟨⟨addRows k c, addRows k d, cancel_rows k c d ?_, cancel_rows k d c ?_⟩, rfl⟩
  · intro i
    rw [hd]
    dsimp [d]
    ring
  · intro i
    rw [hc]
    dsimp [d]
    field_simp
    ring

/-- A finite sequence of elementary row operations. When the target equals the
source, the multiplier of that row is 1 + c k. Otherwise this adds a multiple
of the source to the target, leaving every other row fixed. -/
inductive Moves : Matrix (Fin m) (Fin n) K → Matrix (Fin m) (Fin n) K → Prop
  | refl (A) : Moves A A
  | swap (A) (i j : Fin m) (h : i ≠ j) : Moves A (swapRows (K := K) i j * A)
  | change (A) (k t : Fin m) (c : Fin m → K) (support : ∀ i, i ≠ t → c i = 0)
      (unit : 1 + c k ≠ 0) : Moves A (addRows k c * A)
  | trans {A B C} : Moves A B → Moves B C → Moves A C

variable {A B : Matrix (Fin m) (Fin n) K}

theorem Moves.rel (h : Moves A B) : Rel A B := by
  induction h with
  | refl A => exact equivalence.refl _
  | swap A i j _ => exact swap_rel A i j
  | change A k t c _ u =>
    exact clear_rel A k c _ (inv_ne_zero u) (by rw [inv_inv]; ring)
  | trans _ _ h g => exact equivalence.trans h g

theorem Moves.reverse (h : Moves A B) : Moves B A := by
  induction h with
  | refl A => exact .refl _
  | swap A i j e =>
    have inv : swapRows (K := K) i j * (swapRows (K := K) i j * A) = A := by
      ext t b
      simp [swap_apply]
    have rev := Moves.swap (swapRows (K := K) i j * A) i j e
    rwa [inv] at rev
  | change A k t c supp u =>
    let d := fun i => -c i * (1 + c k)⁻¹
    have unit : 1 + d k ≠ 0 := by
      have e : 1 + d k = (1 + c k)⁻¹ := by
        dsimp [d]
        field_simp
        ring
      rw [e]
      exact inv_ne_zero u
    have rev := Moves.change (addRows k c * A) k t d
      (fun i e => by simp [d, supp i e]) unit
    have inv : addRows k d * addRows k c = 1 := by
      apply cancel_rows
      intro i
      dsimp [d]
      field_simp
      ring
    rwa [← Matrix.mul_assoc, inv, Matrix.one_mul] at rev
  | trans _ _ h g => exact g.trans h

theorem Moves.right {p : ℕ} (h : Moves A B) (D : Matrix (Fin n) (Fin p) K) :
    Moves (A * D) (B * D) := by
  induction h with
  | refl A => exact .refl _
  | swap A i j e => rw [Matrix.mul_assoc]; exact .swap _ _ _ e
  | change A k t c supp u => rw [Matrix.mul_assoc]; exact .change _ k t c supp u
  | trans _ _ h g => exact h.trans g

private theorem clear_moves (A : Matrix (Fin m) (Fin n) K) (k : Fin m) (c : Fin m → K)
    (u : 1 + c k ≠ 0) : Moves A (addRows k c * A) := by
  let row := fun t i => if i = t then c i else 0
  let part := fun (s : Finset (Fin m)) i => if i ∈ s then c i else 0
  have aux (s : Finset (Fin m)) (hk : k ∉ s) : Moves A (addRows k (part s) * A) := by
    induction s using Finset.induction_on with
    | empty =>
      have e : addRows k (part ∅) * A = A := by
        ext i b
        simp [add_apply, part]
      rw [e]
      exact .refl _
    | @insert t s ht ih =>
      have kt : k ≠ t := fun e => hk (by simp [e])
      have ks : k ∉ s := fun e => hk (Finset.mem_insert_of_mem e)
      refine (ih ks).trans ?_
      have e : addRows k (part (insert t s)) * A =
          addRows k (row t) * (addRows k (part s) * A) := by
        ext i b
        by_cases it : i = t
        · subst i
          simp [add_apply, row, part, ks, ht]
        simp [add_apply, row, part, it]
      rw [e]
      exact .change _ k t (row t) (fun i h => by simp [row, h]) (by simp [row, kt])
  let s := Finset.univ.erase k
  refine (aux s (Finset.notMem_erase _ _)).trans ?_
  have e : addRows k c * A = addRows k (row k) * (addRows k (part s) * A) := by
    ext i b
    by_cases h : i = k
    · subst i
      simp [add_apply, row, part, s]
    simp [add_apply, row, part, s, h]
  rw [e]
  exact .change _ k k (row k) (fun i h => by simp [row, h]) (by simpa [row] using u)

private theorem pivot (A : Matrix (Fin m) (Fin n) K) (k r : Fin m) (j : Fin n)
    (hr : k ≤ r) (ha : A r j ≠ 0)
    (hz : ∀ i ≥ k, ∀ b < j, A i b = 0) :
    ∃ B, Moves A B ∧ (∀ b < j, ∀ i, B i b = A i b) ∧
      (∀ i, B i j = if i = k then 1 else 0) := by
  let S := swapRows (K := K) k r * A
  have sk (b : Fin n) : S k b = A r b := by simp [S, swap_apply]
  have se (b : Fin n) (hb : b < j) (i : Fin m) : S i b = A i b := by
    by_cases h : i = k
    · subst i
      rw [sk, hz r hr b hb, hz k le_rfl b hb]
    by_cases g : i = r
    · subst i
      simp [S, swap_apply, hz r hr b hb, hz k le_rfl b hb]
    simp [S, swap_apply, Equiv.swap_apply_of_ne_of_ne h g]
  let c := fun i => if i = k then (A r j)⁻¹ - 1 else -S i j * (A r j)⁻¹
  have sw : Moves A S := by
    by_cases e : k = r
    · subst r
      have h : S = A := by ext i b; simp [S, swap_apply]
      rw [h]
      exact .refl _
    exact .swap _ _ _ e
  refine ⟨_, sw.trans (clear_moves S k c (by simpa [c] using ha)), ?_, ?_⟩
  · intro b hb i
    rw [add_apply, se b hb i, sk, hz r hr b hb, mul_zero, add_zero]
  · intro i
    rw [add_apply, sk]
    by_cases e : i = k
    · subst i
      simp only [c, sk, ite_true]
      field_simp
      ring
    simp only [c, ite_eq_right e]
    field_simp
    ring

private def Ready (A : Matrix (Fin m) (Fin n) K) (l : ℕ) : Prop :=
  ∀ i : Fin m, i.val < l → ∃ j, Leads A i j ∧
    ∀ r : Fin m, l ≤ r.val → ∀ b, A r b ≠ 0 → j < b

private theorem advance (A : Matrix (Fin m) (Fin n) K) (k : Fin m) (h : Ready A k.val)
    (r : Fin m) (hr : k ≤ r) (j : Fin n) (ha : A r j ≠ 0)
    (hz : ∀ i ≥ k, ∀ b < j, A i b = 0) :
    ∃ B, Moves A B ∧ Ready B (k.val + 1) := by
  obtain ⟨B, rel, pre, col⟩ := pivot A k r j hr ha hz
  have later (t : Fin m) (ht : k.val + 1 ≤ t.val) (b : Fin n) (hb : B t b ≠ 0) :
      j < b := by
    have e : k < t := ht
    rcases lt_trichotomy b j with lt | eq | gt
    · exact (hb ((pre b lt t).trans (hz t e.le b lt))).elim
    · subst b
      exact (hb ((col t).trans (ite_eq_right e.ne'))).elim
    exact gt
  refine ⟨B, rel, ?_⟩
  intro i hi
  rcases Nat.lt_succ_iff.mp hi |>.lt_or_eq with e | e
  · obtain ⟨p, hp, hp'⟩ := h i e
    have pj := hp' r hr j ha
    refine ⟨p, ⟨fun a => (pre p pj a).trans (hp.1 a), ?_, ?_⟩,
      fun t ht b hb => pj.trans (later t ht b hb)⟩
    · exact fun b hb => (pre b (hb.trans pj) i).trans (hp.2.1 b hb)
    · intro a ea
      obtain ⟨b, hb, ne⟩ := hp.2.2 a ea
      exact ⟨b, hb, by rwa [pre b (hb.trans pj) a]⟩
  · have eq : i = k := Fin.ext e
    subst i
    refine ⟨j, ⟨col, fun b hb => (pre b hb k).trans (hz k le_rfl b hb), ?_⟩, later⟩
    intro a ea
    obtain ⟨p, hp, hp'⟩ := h a ea
    have pj := hp' r hr j ha
    exact ⟨p, pj, by rw [pre p pj a, hp.1 a, ite_eq_left rfl]; exact one_ne_zero⟩

private theorem finish (d : ℕ) (A : Matrix (Fin m) (Fin n) K)
    (l : ℕ) (size : l + d = m) (h : Ready A l) : ∃ B, Moves A B ∧ Reduced B := by
  classical
  induction d generalizing A l with
  | zero =>
    exact ⟨A, Moves.refl A, fun i => Or.inr
      ((h i (by omega)).imp fun _ hp => hp.1)⟩
  | succ d ih =>
    let k : Fin m := ⟨l, by omega⟩
    let s := Finset.univ.filter fun j => ∃ r ≥ k, A r j ≠ 0
    by_cases ne : s.Nonempty
    · let j := s.min' ne
      obtain ⟨r, hr, ha⟩ := (Finset.mem_filter.mp (s.min'_mem ne)).2
      have hz (i : Fin m) (hi : k ≤ i) (b : Fin n) (hb : b < j) : A i b = 0 := by
        by_contra e
        exact hb.not_ge (s.min'_le b (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, i, hi, e⟩))
      obtain ⟨B, rel, hB⟩ := advance A k h r hr j ha hz
      obtain ⟨C, rel', hC⟩ := ih B (l + 1) (by omega) hB
      exact ⟨C, Moves.trans rel rel', hC⟩
    refine ⟨A, Moves.refl A, ?_⟩
    intro i
    by_cases hi : i.val < l
    · exact Or.inr ((h i hi).imp fun _ hp => hp.1)
    left
    intro j
    by_contra e
    exact ne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Nat.le_of_not_lt hi, e⟩⟩

theorem existence (A : Matrix (Fin m) (Fin n) K) : ∃ B, Rel A B ∧ Reduced B := by
  obtain ⟨B,h,r⟩ := finish m A 0 (Nat.zero_add _) (fun _ hi => (Nat.not_lt_zero _ hi).elim)
  exact ⟨B,h.rel,r⟩

theorem representatives (A : Matrix (Fin m) (Fin n) K) : ∃! B, Rel A B ∧ Reduced B := by
  obtain ⟨B, rel, red⟩ := existence A
  refine ⟨B, ⟨rel, red⟩, ?_⟩
  rintro C ⟨rc, hc⟩
  obtain ⟨P, hp⟩ := equivalence.trans (equivalence.symm rc) rel
  obtain ⟨Q, hq⟩ := equivalence.trans (equivalence.symm rel) rc
  exact uniqueForm C B hc red ⟨P.val, hp⟩ ⟨Q.val, hq⟩

theorem elementary (A B : Matrix (Fin m) (Fin n) K) : Moves A B ↔ Rel A B := by
  refine ⟨Moves.rel, ?_⟩
  rintro ⟨P, rfl⟩
  obtain ⟨C, h, hc⟩ := finish m P.val 0 (Nat.zero_add _) (fun _ hi => (Nat.not_lt_zero _ hi).elim)
  have red : Reduced (1 : Matrix (Fin m) (Fin m) K) := by
    intro i
    refine Or.inr ⟨i, fun a => Matrix.one_apply, ?_, ?_⟩
    · intro b hb
      simp [hb.ne']
    · intro a ha
      exact ⟨a, ha, by simp⟩
  have rel : Rel (1 : Matrix (Fin m) (Fin m) K) P.val := ⟨P, Matrix.mul_one _⟩
  have eq := (representatives P.val).unique ⟨h.rel,hc⟩ ⟨equivalence.symm rel,red⟩
  rw [eq] at h
  simpa using h.reverse.right A

end Arche.RowRepresentatives
