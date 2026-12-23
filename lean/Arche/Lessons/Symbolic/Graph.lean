import Arche.Lessons.Symbolic.Language
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The notions of the atom `top.symbolic.finite-type`: shifts of finite type, finite directed graphs,
their matrices, edge shifts and paths. -/

open Set
open Arche.Lessons.Symbolic.Subshift
namespace Arche.Lessons.Symbolic.Graph

/-- A shift of finite type is `X_F` for a finite set `F` of words. -/
def IsFiniteType {A : Type} (X : Set (Seq A)) : Prop := ∃ F : Set (List A), F.Finite ∧ X = avoid F

lemma IsFiniteType.isSubshift {A : Type} {X : Set (Seq A)} (h : IsFiniteType X) :
    IsSubshift X := by
  obtain ⟨F, -, rfl⟩ := h
  exact Language.avoid_isSubshift F

variable {A B E E' I : Type}

/-- A map whose value at each place depends on a window around this place is continuous. -/
lemma continuous_of_window {X : Set (Seq A)} {Y : Set (Seq B)} {φ : X → Y} (r : ℕ)
    (h : ∀ (x y : X) (i : ℤ), (∀ j, i - r ≤ j → j ≤ i + r → x.1 j = y.1 j) →
      (φ x).1 i = (φ y).1 i) : Continuous φ :=
  continuous_iff.mpr fun x n => ⟨n + r, fun y e i a b => h x y i fun j c d =>
    e j (by push_cast; omega) (by push_cast; omega)⟩

/-- New names for the letters give a conjugacy. -/
lemma conjugate_rename (g : A ≃ B) {X : Set (Seq A)} {Y : Set (Seq B)}
    (h : ∀ x : Seq A, x ∈ X ↔ (fun i => g (x i) : Seq B) ∈ Y) : Conjugate X Y := by
  let φ : X ≃ₜ Y :=
    { toFun := fun x => ⟨fun i => g (x.1 i), (h _).mp x.2⟩
      invFun := fun y => ⟨fun i => g.symm (y.1 i), (h _).mpr (by
        simp only [Equiv.apply_symm_apply]
        exact y.2)⟩
      left_inv := fun x => Subtype.ext (funext fun i => g.symm_apply_apply _)
      right_inv := fun y => Subtype.ext (funext fun i => g.apply_symm_apply _)
      continuous_toFun := continuous_of_window 0 fun x y i e =>
        congrArg g (e i (by simp) (by simp))
      continuous_invFun := continuous_of_window 0 fun x y i e =>
        congrArg g.symm (e i (by simp) (by simp)) }
  exact ⟨φ, φ.isHomeomorph, fun _ _ => rfl⟩

/-- The doubly infinite walks in the graph with the edges `E`, where `e` goes from `b e` to `t e`. -/
def walks (b t : E → I) : Set (Seq E) := {e | ∀ k, t (e k) = b (e (k + 1))}

/-- The walks are given by forbidden words of length two. -/
lemma walks_eq_avoid (b t : E → I) :
    walks b t = avoid {w | ∃ e f, w = [e, f] ∧ t e ≠ b f} := by
  ext x
  constructor
  · rintro h _ ⟨e, f, rfl, ne⟩ ⟨i, o⟩
    change word x i 2 = _ at o
    simp only [word_succ, word_zero, List.cons.injEq, and_true] at o
    exact ne (o.1 ▸ o.2 ▸ h i)
  · intro h k
    by_contra ne
    exact h _ ⟨_, _, rfl, ne⟩ ⟨k, by simp [word_succ]⟩

lemma walks_isSubshift (b t : E → I) : IsSubshift (walks b t) :=
  walks_eq_avoid b t ▸ Language.avoid_isSubshift _

lemma walks_isFiniteType [Finite E] (b t : E → I) : IsFiniteType (walks b t) :=
  ⟨_, (finite_length 2).subset (by rintro _ ⟨e, f, rfl, -⟩; rfl), walks_eq_avoid b t⟩

/-- The edges `(i, j, k)` with `k < M i j` of the graph of the matrix `M`. -/
abbrev Edge (M : Matrix I I ℕ) := Σ p : I × I, Fin (M p.1 p.2)

/-- The edge shift `X_M`. -/
def edgeShift (M : Matrix I I ℕ) : Set (Seq (Edge M)) :=
  walks (fun e : Edge M => e.1.1) (fun e => e.1.2)

/-- `M` is the matrix of the graph `b, t`. -/
def IsMatrixOf (M : Matrix I I ℕ) (b t : E → I) : Prop :=
  ∀ i j, M i j = Nat.card {e : E // b e = i ∧ t e = j}

/-- The matrix of a graph. -/
noncomputable def mat (b t : E → I) : Matrix I I ℕ :=
  fun i j => Nat.card {e : E // b e = i ∧ t e = j}

lemma mat_isMatrixOf (b t : E → I) : IsMatrixOf (mat b t) b t := fun _ _ => rfl

lemma edge_isMatrixOf (M : Matrix I I ℕ) :
    IsMatrixOf M (fun e : Edge M => e.1.1) (fun e => e.1.2) := by
  intro i j
  rw [← Nat.card_fin (M i j)]
  exact Nat.card_congr
    { toFun := fun k => ⟨⟨(i, j), k⟩, rfl, rfl⟩
      invFun := fun e => Fin.cast (congrArg₂ M e.2.1 e.2.2) e.1.2
      left_inv := fun k => rfl
      right_inv := by rintro ⟨⟨⟨_, _⟩, k⟩, rfl, rfl⟩; rfl }

/-- The matrix determines the graph up to the names of the edges. -/
lemma exists_names [Finite E] {M : Matrix I I ℕ} {b t : E → I} (h : IsMatrixOf M b t) :
    ∃ g : E ≃ Edge M, ∀ e, (g e).1 = (b e, t e) := by
  have f (p : I × I) : Nonempty ({e : E // (b e, t e) = p} ≃ Fin (M p.1 p.2)) := by
    rw [h p.1 p.2]
    refine ⟨(Equiv.subtypeEquivRight fun e => ?_).trans (Finite.equivFin _)⟩
    exact Prod.ext_iff
  replace f := fun p => Classical.choice (f p)
  exact ⟨(Equiv.sigmaFiberEquiv fun e => (b e, t e)).symm.trans (Equiv.sigmaCongrRight f),
    fun e => rfl⟩

lemma walks_conjugate [Finite E] {M : Matrix I I ℕ} {b t : E → I} (h : IsMatrixOf M b t) :
    Conjugate (walks b t) (edgeShift M) := by
  obtain ⟨g, hg⟩ := exists_names h
  refine conjugate_rename g fun x => forall_congr' fun k => ?_
  simp only [hg]

/-! ### Paths -/

/-- `w` is a path from `i` to `j`; the empty word is a path from `i` to `i`. -/
def IsPath (b t : E → I) (i j : I) : List E → Prop
  | [] => i = j
  | e :: w => b e = i ∧ IsPath b t (t e) j w

/-- For words of length `≥ 1` this is the usual description. -/
lemma isPath_iff {b t : E → I} {i j : I} {w : List E} (h : 0 < w.length) :
    IsPath b t i j w ↔ b w[0] = i ∧ (∀ (k : ℕ) (hk : k + 1 < w.length), t w[k] = b w[k + 1]) ∧
      t (w[w.length - 1]) = j := by
  induction w generalizing i with
  | nil => simp at h
  | cons e w ih =>
    cases w with
    | nil => simp [IsPath]
    | cons f w =>
      rw [IsPath, ih (by simp)]
      simp only [List.getElem_cons_zero, List.length_cons]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨a, c, d⟩
        refine ⟨fun k hk => ?_, by simpa using d⟩
        cases k with
        | zero => simpa using a.symm
        | succ k => exact c k (Nat.lt_of_succ_lt_succ hk)
      · rintro ⟨c, d⟩
        exact ⟨by simpa using (c 0 (by simp)).symm,
          fun k hk => c (k + 1) (Nat.succ_lt_succ hk), by simpa using d⟩

lemma isPath_word {b t : E → I} {x : Seq E} (hx : x ∈ walks b t) (a : ℤ) (n : ℕ) :
    IsPath b t (b (x a)) (b (x (a + n))) (word x a n) := by
  induction n generalizing a with
  | zero => simp [IsPath]
  | succ n ih =>
    rw [word_succ]
    refine ⟨rfl, ?_⟩
    rw [hx a]
    have := ih (a + 1)
    rwa [show a + 1 + (n : ℤ) = a + (n + 1 : ℕ) by push_cast; ring] at this

lemma isPath_append {b t : E → I} {i j : I} {v w : List E} :
    IsPath b t i j (v ++ w) ↔ ∃ k, IsPath b t i k v ∧ IsPath b t k j w := by
  induction v generalizing i with
  | nil => simp [IsPath]
  | cons e v ih => simp [IsPath, ih, and_assoc]

/-- If each edge has a predecessor and a successor, then each path can be continued without end in
both directions. -/
lemma exists_walk {b t : E → I} (hin : ∀ e, ∃ f, t f = b e) (hout : ∀ e, ∃ f, b f = t e)
    {i j : I} {w : List E} (h : 0 < w.length) (hw : IsPath b t i j w) :
    ∃ x ∈ walks b t, word x 0 w.length = w := by
  obtain ⟨-, c, -⟩ := (isPath_iff h).mp hw
  choose p hp using hin
  choose q hq using hout
  let x : Seq E := fun k => if k < 0 then p^[(-k).toNat] w[0] else
    if h : k.toNat < w.length then w[k.toNat] else
      q^[(k - w.length + 1).toNat] (w[w.length - 1])
  have neg (n : ℕ) : x (-n) = p^[n] w[0] := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [x, h]
    · simp [x, hn]
  have mid (n : ℕ) (hn : n < w.length) : x n = w[n] := by simp [x, hn]
  have pos (n : ℕ) : x (n + (w.length - 1 : ℕ)) = q^[n] (w[w.length - 1]) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa using mid (w.length - 1) (by omega)
    · have a : ¬ ((n : ℤ) + (w.length - 1 : ℕ) < 0) := by omega
      have e : ¬ ((n : ℤ) + (w.length - 1 : ℕ)).toNat < w.length := by omega
      simp only [x, a, e, ite_false, dite_false]
      congr 2
      omega
  refine ⟨x, fun k => ?_, List.ext_getElem (by simp) fun n _ hn => ?_⟩
  · rcases lt_or_ge k 0 with hk | hk
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -((n + 1 : ℕ) : ℤ) := ⟨(-k).toNat - 1, by omega⟩
      rw [show -((n + 1 : ℕ) : ℤ) + 1 = -n by push_cast; ring, neg, neg,
        Function.iterate_succ_apply', hp]
    · rcases lt_or_ge (k + 1) w.length with hl | hl
      · lift k to ℕ using hk
        have := c k (by omega)
        rw [mid k (by omega), this]
        exact congrArg b (mid (k + 1) (by omega)).symm
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + (w.length - 1 : ℕ) :=
          ⟨(k - (w.length - 1 : ℕ)).toNat, by omega⟩
        have := pos (n + 1)
        rw [pos, show (n : ℤ) + (w.length - 1 : ℕ) + 1 = (n + 1 : ℕ) + (w.length - 1 : ℕ) by
          push_cast; ring, this, Function.iterate_succ_apply', hq]
  · rw [getElem_word, zero_add, mid n hn]

lemma finite_paths [Finite E] (b t : E → I) (n : ℕ) (i j : I) :
    Finite {w : List E // w.length = n ∧ IsPath b t i j w} :=
  Finite.to_subtype (s := {w : List E | w.length = n ∧ IsPath b t i j w})
    ((finite_length n).subset fun _ h => h.1)

section Count
variable [Fintype I] [DecidableEq I] [Finite E]

/-- There are `(M^n)_{ij}` paths of length `n` from `i` to `j`. -/
lemma card_paths {M : Matrix I I ℕ} {b t : E → I} (h : IsMatrixOf M b t) (n : ℕ) (i j : I) :
    Nat.card {w : List E // w.length = n ∧ IsPath b t i j w} = (M ^ n) i j := by
  have fin (n : ℕ) (i j : I) : Finite {w : List E // w.length = n ∧ IsPath b t i j w} :=
    finite_paths b t n i j
  induction n generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs with e
    · subst e
      have : Unique {w : List E // w.length = 0 ∧ IsPath b t i i w} :=
        ⟨⟨⟨[], rfl, rfl⟩⟩, fun w => Subtype.ext (List.length_eq_zero_iff.mp w.2.1)⟩
      exact Nat.card_unique
    · have : IsEmpty {w : List E // w.length = 0 ∧ IsPath b t i j w} := by
        refine ⟨fun w => e ?_⟩
        have := w.2.2
        rwa [List.length_eq_zero_iff.mp w.2.1] at this
      exact Nat.card_of_isEmpty
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [h i, ← ih, ← Nat.card_prod]
    rw [← Nat.card_sigma]
    refine Nat.card_congr
      { toFun := fun w => match w with
          | ⟨e :: v, a, c⟩ => ⟨t e, ⟨e, c.1, rfl⟩, ⟨v, Nat.succ.inj a, c.2⟩⟩
        invFun := fun s => ⟨s.2.1.1 :: s.2.2.1, congrArg Nat.succ s.2.2.2.1, s.2.1.2.1, by
          rw [s.2.1.2.2]; exact s.2.2.2.2⟩
        left_inv := ?_
        right_inv := ?_ }
    · rintro ⟨_ | ⟨e, v⟩, a, c⟩
      · simp at a
      · rfl
    · rintro ⟨_, ⟨e, c, rfl⟩, ⟨v, d⟩⟩
      rfl

/-- The number of the paths of length `n ≥ 1` whose ends form a pair in `S`. -/
lemma ncard_paths {M : Matrix I I ℕ} {b t : E → I} (h : IsMatrixOf M b t) {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (I × I)) :
    {w : List E | w.length = n ∧ ∃ p ∈ S, IsPath b t p.1 p.2 w}.ncard =
      ∑ p ∈ S, (M ^ n) p.1 p.2 := by
  have fin (i j : I) : Finite {w : List E // w.length = n ∧ IsPath b t i j w} :=
    finite_paths b t n i j
  rw [← Finset.sum_coe_sort]
  simp only [← card_paths h]
  rw [← Nat.card_sigma]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun s => ⟨s.2.1, s.2.2.1, s.1.1, s.1.2, s.2.2.2⟩) ⟨?_, ?_⟩)
  · rintro ⟨⟨⟨i, j⟩, a⟩, ⟨w, hw, c⟩⟩ ⟨⟨⟨i', j'⟩, a'⟩, ⟨w', hw', c'⟩⟩ e
    obtain rfl : w = w' := congrArg Subtype.val e
    have l : 0 < w.length := by omega
    obtain ⟨rfl, -, rfl⟩ := (isPath_iff l).mp c
    obtain ⟨rfl, -, rfl⟩ := (isPath_iff l).mp c'
    rfl
  · rintro ⟨w, hw, p, hp, c⟩
    exact ⟨⟨⟨p, hp⟩, ⟨w, hw, c⟩⟩, rfl⟩

end Count
end Arche.Lessons.Symbolic.Graph
