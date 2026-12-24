import Arche.Lessons.IsingModel.Monotone
import Mathlib.Data.ZMod.Basic

/-!
Finite even sets of dual edges in the plane: part (a) of `prob.percolation.contours` for finite
sets, and the energy of a configuration as a sum over the edges with an end in `Λ`.

The dual vertex `(i, j)` stands for the centre `(i + 1/2, j + 1/2)` of a unit square. The dual
edge `(true, a, b)` crosses the edge from `(a, b)` to `(a + 1, b)`, and `(false, a, b)` crosses the
edge from `(a, b)` to `(a, b + 1)`.
-/

noncomputable section
namespace Arche.Lessons.IsingModel.Contours
open Finset

/-- The dual edges. -/
abbrev D := Bool × ℤ × ℤ

/-- The first end of the edge that is crossed. -/
def e1 (e : D) : Fin 2 → ℤ := ![e.2.1, e.2.2]

/-- The second end of the edge that is crossed. -/
def e2 : D → Fin 2 → ℤ
  | (true, a, b) => ![a + 1, b]
  | (false, a, b) => ![a, b + 1]

/-- The two ends of a dual edge. -/
def ends : D → Finset (ℤ × ℤ)
  | (true, a, b) => {(a, b - 1), (a, b)}
  | (false, a, b) => {(a - 1, b), (a, b)}

/-- The four dual edges at a dual vertex. -/
def star (p : ℤ × ℤ) : Finset D :=
  {(true, p), (true, p.1, p.2 + 1), (false, p), (false, p.1 + 1, p.2)}

lemma mem_ends {e : D} {p : ℤ × ℤ} : p ∈ ends e ↔ e ∈ star p := by
  obtain ⟨_ | _, a, b⟩ := e <;> obtain ⟨c, d⟩ := p <;>
    simp only [ends, star, mem_insert, mem_singleton, Prod.mk.injEq] <;> simp <;> omega

/-- Each dual vertex lies on an even number of edges of `F`. -/
def Ev (F : Finset D) : Prop := ∀ p, Even #{e ∈ F | p ∈ ends e}

/-- Membership as a number modulo 2. -/
def chi (F : Finset D) (e : D) : ZMod 2 := if e ∈ F then 1 else 0

/-- The degree modulo 2. -/
lemma degree (F : Finset D) (p : ℤ × ℤ) : ((#{e ∈ F | p ∈ ends e} : ℕ) : ZMod 2) =
    chi F (true, p) + chi F (true, p.1, p.2 + 1) + chi F (false, p) + chi F (false, p.1 + 1, p.2) := by
  have : F.filter (fun e => p ∈ ends e) = (star p).filter (· ∈ F) := by
    ext e; simp only [mem_filter, mem_ends]; tauto
  rw [this, card_filter]
  push_cast
  obtain ⟨c, d⟩ := p
  rw [star, sum_insert (by simp), sum_insert (by simp), sum_insert (by simp), sum_singleton]
  simp only [chi]; ring

lemma ev_iff {F : Finset D} : Ev F ↔ ∀ a b : ℤ, chi F (true, a, b) + chi F (true, a, b + 1) +
    chi F (false, a, b) + chi F (false, a + 1, b) = 0 := by
  constructor
  · intro h a b
    rw [← degree F (a, b)]; exact (ZMod.natCast_eq_zero_iff_even).mpr (h _)
  · rintro h ⟨a, b⟩
    exact (ZMod.natCast_eq_zero_iff_even).mp ((degree F (a, b)).trans (h a b))

/-- The parity of the number of edges of `F` that cross the row of `x` to the right of `x`. -/
def inn (F : Finset D) (x : Fin 2 → ℤ) : ZMod 2 :=
  ∑ e ∈ F, if e.1 = true ∧ e.2.2 = x 1 ∧ x 0 ≤ e.2.1 then 1 else 0

lemma inn_right {F : Finset D} {x : Fin 2 → ℤ}
    (h : ∀ e ∈ F, e.1 = true → e.2.2 = x 1 → e.2.1 < x 0) : inn F x = 0 :=
  sum_eq_zero fun e he => ite_eq_right fun ⟨p, q, r⟩ => absurd (h e he p q) (not_lt.mpr r)

/-- Along a row the function changes exactly at the crossed edges. -/
lemma inn_row (F : Finset D) (a b : ℤ) :
    inn F ![a, b] + inn F ![a + 1, b] = chi F (true, a, b) := by
  have : chi F (true, a, b) = ∑ e ∈ F, if e = (true, a, b) then 1 else 0 := by
    rw [chi, sum_ite_eq' F (true, a, b) (fun _ => (1 : ZMod 2))]
  rw [this, inn, inn, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  obtain ⟨t, c, d⟩ := e
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq]
  by_cases h1 : t = true ∧ d = b
  · obtain ⟨rfl, rfl⟩ := h1
    rcases lt_trichotomy a c with h | h | h
    · have h2 : a ≤ c := h.le
      have h3 : a + 1 ≤ c := h
      have h4 : c ≠ a := h.ne'
      simp only [h2, h3, h4, and_self, and_true, and_false, ite_true, ite_false]
      decide
    · subst h; simp
    · have h2 : ¬ a ≤ c := not_le.mpr h
      have h3 : ¬ a + 1 ≤ c := by omega
      have h4 : c ≠ a := h.ne
      simp [h2, h3, h4]
  · have h2 (q : Prop) : ¬ (t = true ∧ d = b ∧ q) := fun k => h1 ⟨k.1, k.2.1⟩
    have h3 : ¬ (t = true ∧ c = a ∧ d = b) := fun k => h1 ⟨k.1, k.2.2⟩
    simp [h2, h3]

/-- A common bound for the coordinates of finitely many edges. -/
lemma bound (F : Finset D) : ∃ N : ℕ, ∀ e ∈ F, |e.2.1| ≤ N ∧ |e.2.2| ≤ N := by
  refine ⟨∑ e ∈ F, (e.2.1.natAbs + e.2.2.natAbs), fun e he => ?_⟩
  have := single_le_sum (f := fun e : D => e.2.1.natAbs + e.2.2.natAbs) (fun _ _ => Nat.zero_le _) he
  constructor <;> rw [Int.abs_eq_natAbs] <;> norm_cast <;> omega

/-- Add the degrees of the dual vertices between two rows to the right of `a`: the function
changes in the vertical direction exactly at the crossed edges. -/
lemma inn_column {F : Finset D} (ev : Ev F) (a b : ℤ) :
    inn F ![a, b] + inn F ![a, b + 1] = chi F (false, a, b) := by
  obtain ⟨N, hN⟩ := bound F
  suffices h : ∀ (n : ℕ) (a : ℤ), N < a + n →
      inn F ![a, b] + inn F ![a, b + 1] + chi F (false, a, b) = 0 by
    have := h (N + 1 + a.natAbs) a (by omega)
    generalize inn F ![a, b] + inn F ![a, b + 1] = u at *
    generalize chi F (false, a, b) = v at *
    revert u v; decide
  intro n
  induction n with
  | zero =>
    intro a ha
    have out (e : D) (he : e ∈ F) : e.2.1 < a := by
      have := (abs_le.mp (hN e he).1).2; push_cast at ha; omega
    have z : (false, a, b) ∉ F := fun h => lt_irrefl _ (out _ h)
    rw [inn_right fun e he _ _ => out e he, inn_right fun e he _ _ => out e he]
    simp [chi, z]
  | succ n ih =>
    intro a ha
    have i := ih (a + 1) (by push_cast at ha ⊢; omega)
    have r := inn_row F a b
    have r' := inn_row F a (b + 1)
    have v := ev_iff.mp ev a b
    rw [← r, ← r'] at v
    generalize inn F ![a, b] = x1 at *
    generalize inn F ![a, b + 1] = x2 at *
    generalize inn F ![a + 1, b] = x3 at *
    generalize inn F ![a + 1, b + 1] = x4 at *
    generalize chi F (false, a, b) = x5 at *
    generalize chi F (false, a + 1, b) = x6 at *
    clear r r' ih
    revert x1 x2 x3 x4 x5 x6; decide

lemma vec (x : Fin 2 → ℤ) : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl

/-- The function changes exactly at the edges that are crossed by `F`. -/
lemma inn_change {F : Finset D} (ev : Ev F) (e : D) : inn F (e1 e) + inn F (e2 e) = chi F e := by
  obtain ⟨_ | _, a, b⟩ := e
  · exact inn_column ev a b
  · exact inn_row F a b

/-- The function is 0 far away. -/
lemma inn_far {F : Finset D} (ev : Ev F) : ∃ N : ℕ, ∀ x, (∃ i, (N : ℤ) < |x i|) → inn F x = 0 := by
  obtain ⟨N, hN⟩ := bound F
  have high (x : Fin 2 → ℤ) (h : N < |x 1|) : inn F x = 0 :=
    inn_right fun e he _ q => by have := (hN e he).2; rw [q] at this; omega
  refine ⟨N, fun x ⟨i, hi⟩ => ?_⟩
  by_cases h1 : N < |x 1|
  · exact high x h1
  have h0 : N < |x 0| := by fin_cases i <;> [exact hi; exact absurd hi h1]
  rcases lt_abs.mp h0 with h | h
  · exact inn_right fun e he _ _ => by have := (abs_le.mp (hN e he).1).2; omega
  · -- to the left of all edges go up
    have up (n : ℕ) : inn F ![x 0, x 1] = inn F ![x 0, x 1 + n] := by
      induction n with
      | zero => simp
      | succ n ih =>
        have := inn_column ev (x 0) (x 1 + n)
        rw [chi, ite_eq_right (fun k => by have := (abs_le.mp (hN _ k).1).1; simp at this; omega)] at this
        rw [ih]; push_cast; rw [← add_assoc]
        exact (CharTwo.add_eq_zero).mp this
    rw [← vec x, up (N + 1 + (x 1).natAbs)]
    have b1 : (N : ℤ) < x 1 + (N + 1 + (x 1).natAbs : ℕ) := by omega
    exact high _ (lt_abs.mpr (.inl b1))

/-- Two functions with the same changes that are 0 far away agree. -/
lemma unique {f g : (Fin 2 → ℤ) → ZMod 2} (same : ∀ e, f (e1 e) + f (e2 e) = g (e1 e) + g (e2 e))
    (hf : ∃ N : ℕ, ∀ x, (∃ i, (N : ℤ) < |x i|) → f x = 0)
    (hg : ∃ N : ℕ, ∀ x, (∃ i, (N : ℤ) < |x i|) → g x = 0) : f = g := by
  obtain ⟨N, hN⟩ := hf
  obtain ⟨M, hM⟩ := hg
  funext x
  have right (n : ℕ) : f ![x 0, x 1] + g ![x 0, x 1] = f ![x 0 + n, x 1] + g ![x 0 + n, x 1] := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := same (true, x 0 + n, x 1)
      simp only [e1, e2] at this
      rw [ih]; push_cast; rw [← add_assoc]
      generalize f ![x 0 + n, x 1] = a at *
      generalize g ![x 0 + n, x 1] = b at *
      generalize f ![x 0 + n + 1, x 1] = c at *
      generalize g ![x 0 + n + 1, x 1] = d at *
      clear ih
      revert a b c d; decide
  have r := right (N + M + 1 + (x 0).natAbs)
  have b1 : (N : ℤ) < x 0 + (N + M + 1 + (x 0).natAbs : ℕ) := by omega
  have b2 : (M : ℤ) < x 0 + (N + M + 1 + (x 0).natAbs : ℕ) := by omega
  rw [hN ![x 0 + (N + M + 1 + (x 0).natAbs : ℕ), x 1] ⟨0, lt_abs.mpr (.inl b1)⟩,
    hM ![x 0 + (N + M + 1 + (x 0).natAbs : ℕ), x 1] ⟨0, lt_abs.mpr (.inl b2)⟩, vec, add_zero] at r
  exact (CharTwo.add_eq_zero).mp r

lemma far_of_finite {f : (Fin 2 → ℤ) → ZMod 2} (h : {x | f x ≠ 0}.Finite) :
    ∃ N : ℕ, ∀ x, (∃ i, (N : ℤ) < |x i|) → f x = 0 := by
  refine ⟨∑ x ∈ h.toFinset, ((x 0).natAbs + (x 1).natAbs), fun x ⟨i, hi⟩ => ?_⟩
  by_contra ne
  have := single_le_sum (f := fun x : Fin 2 → ℤ => (x 0).natAbs + (x 1).natAbs)
    (fun _ _ => Nat.zero_le _) (h.mem_toFinset.mpr ne)
  rw [Int.abs_eq_natAbs] at hi
  norm_cast at hi
  fin_cases i <;> simp at hi this <;> omega

lemma finite_of_far {f : (Fin 2 → ℤ) → ZMod 2} (h : ∃ N : ℕ, ∀ x, (∃ i, (N : ℤ) < |x i|) → f x = 0) :
    {x | f x ≠ 0}.Finite := by
  obtain ⟨N, hN⟩ := h
  refine (Set.finite_Icc (fun _ => -(N : ℤ)) (fun _ => (N : ℤ))).subset fun x hx => ?_
  have (i : Fin 2) : |x i| ≤ N := not_lt.mp fun h => hx (hN x ⟨i, h⟩)
  exact ⟨fun i => (abs_le.mp (this i)).1, fun i => (abs_le.mp (this i)).2⟩

/-- `prob.percolation.contours`, part (a) for finite `F`: there is exactly one function to `{0, 1}`
that is 0 outside a finite set and changes exactly at the edges that are crossed by `F`. -/
theorem contour {F : Finset D} (ev : Ev F) : ∃! h : (Fin 2 → ℤ) → ZMod 2,
    {x | h x ≠ 0}.Finite ∧ ∀ e, h (e1 e) ≠ h (e2 e) ↔ e ∈ F := by
  have key (h : (Fin 2 → ℤ) → ZMod 2) (e : D) :
      (h (e1 e) ≠ h (e2 e) ↔ e ∈ F) ↔ h (e1 e) + h (e2 e) = chi F e := by
    rw [chi]
    generalize h (e1 e) = a
    generalize h (e2 e) = b
    by_cases m : e ∈ F <;> simp only [m, ite_true, ite_false, iff_true, iff_false] <;>
      revert a b <;> decide
  refine ⟨inn F, ⟨finite_of_far (inn_far ev), fun e => (key _ e).mpr (inn_change ev e)⟩, ?_⟩
  rintro g ⟨fin, hg⟩
  exact unique (fun e => ((key g e).mp (hg e)).trans (inn_change ev e).symm) (far_of_finite fin)
    (inn_far ev)

/-- Around a unit square a function changes an even number of times. -/
lemma border_even (g : (Fin 2 → ℤ) → ZMod 2) {F : Finset D}
    (h : ∀ e, g (e1 e) + g (e2 e) = chi F e) : Ev F := by
  refine ev_iff.mpr fun a b => ?_
  rw [← h, ← h, ← h, ← h]
  simp only [e1, e2]
  generalize g ![a, b] = x1
  generalize g ![a + 1, b] = x2
  generalize g ![a, b + 1] = x3
  generalize g ![a + 1, b + 1] = x4
  revert x1 x2 x3 x4; decide

/-- If `F` crosses only edges with an end in a box, the function is 0 outside the box: each point
outside can go to infinity along its row without meeting the box. -/
lemma inn_out {F : Finset D} (ev : Ev F) {lo hi : Fin 2 → ℤ}
    (touch : ∀ e ∈ F, e1 e ∈ Icc lo hi ∨ e2 e ∈ Icc lo hi) {x : Fin 2 → ℤ} (hx : x ∉ Icc lo hi) :
    inn F x = 0 := by
  have mem (y : Fin 2 → ℤ) : y ∈ Icc lo hi ↔ (lo 0 ≤ y 0 ∧ lo 1 ≤ y 1) ∧ y 0 ≤ hi 0 ∧ y 1 ≤ hi 1 := by
    simp [mem_Icc, Pi.le_def, Fin.forall_fin_two]
  simp only [mem] at touch hx
  by_cases left : x 0 < lo 0
  · obtain ⟨N, hN⟩ := inn_far ev
    have go (n : ℕ) : inn F ![x 0, x 1] = inn F ![x 0 - n, x 1] := by
      induction n with
      | zero => simp
      | succ n ih =>
        have := inn_row F (x 0 - (n + 1 : ℕ)) (x 1)
        rw [chi, ite_eq_right (fun k => by have := touch _ k; simp [e1, e2] at this; omega),
          show x 0 - (n + 1 : ℕ) + 1 = x 0 - n by push_cast; ring] at this
        rw [ih]; exact ((CharTwo.add_eq_zero).mp this).symm
    rw [← vec x, go (N + 1 + (x 0).natAbs)]
    have b1 : (N : ℤ) < -(x 0 - (N + 1 + (x 0).natAbs : ℕ)) := by omega
    exact hN _ ⟨0, lt_abs.mpr (.inr b1)⟩
  · refine inn_right fun e he p q => ?_
    obtain ⟨t, a, b⟩ := e
    simp only at p q
    subst p q
    have := touch _ he
    simp only [e1, e2, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    dsimp only
    omega

end Arche.Lessons.IsingModel.Contours
