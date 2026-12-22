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

private def swapRows (k r : Fin m) : Matrix (Fin m) (Fin m) K :=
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

private def addRows (k : Fin m) (c : Fin m → K) : Matrix (Fin m) (Fin m) K :=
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

private theorem pivot (A : Matrix (Fin m) (Fin n) K) (k r : Fin m) (j : Fin n)
    (hr : k ≤ r) (ha : A r j ≠ 0)
    (hz : ∀ i ≥ k, ∀ b < j, A i b = 0) :
    ∃ B, Rel A B ∧ (∀ b < j, ∀ i, B i b = A i b) ∧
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
  refine ⟨_, equivalence.trans (swap_rel A k r) (clear_rel S k c _ ha (by simp [c])), ?_, ?_⟩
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
    ∃ B, Rel A B ∧ Ready B (k.val + 1) := by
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
    (l : ℕ) (size : l + d = m) (h : Ready A l) : ∃ B, Rel A B ∧ Reduced B := by
  classical
  induction d generalizing A l with
  | zero =>
    exact ⟨A, equivalence.refl A, fun i => Or.inr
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
      exact ⟨C, equivalence.trans rel rel', hC⟩
    refine ⟨A, equivalence.refl A, ?_⟩
    intro i
    by_cases hi : i.val < l
    · exact Or.inr ((h i hi).imp fun _ hp => hp.1)
    left
    intro j
    by_contra e
    exact ne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Nat.le_of_not_lt hi, e⟩⟩

theorem existence (A : Matrix (Fin m) (Fin n) K) : ∃ B, Rel A B ∧ Reduced B :=
  finish m A 0 (Nat.zero_add _) (fun _ hi => (Nat.not_lt_zero _ hi).elim)

theorem representatives (A : Matrix (Fin m) (Fin n) K) : ∃! B, Rel A B ∧ Reduced B := by
  obtain ⟨B, rel, red⟩ := existence A
  refine ⟨B, ⟨rel, red⟩, ?_⟩
  rintro C ⟨rc, hc⟩
  obtain ⟨P, hp⟩ := equivalence.trans (equivalence.symm rc) rel
  obtain ⟨Q, hq⟩ := equivalence.trans (equivalence.symm rel) rc
  exact uniqueForm C B hc red ⟨P.val, hp⟩ ⟨Q.val, hq⟩
end Arche.RowRepresentatives
