import Arche.Drills.Items.SameForm

/-!
Certificates for the treatise "Elimination and rank" (`planes`), third part: moves on the rows and
the reduced table.

`Step` and `Road` come from the drill on the reduced form. `Step A B` says that `B` is made from `A`
by exchanging two rows, by multiplying a row by a number other than `0`, or by adding a multiple of
one row to another. `Road A B` says that finitely many steps, perhaps none, lead from `A` to `B`.
-/

set_option autoImplicit false

namespace Arche.Developments.Treatises.Planes3
open Matrix
open Arche.Drills.Items.SameForm (Step Road road_iff_rel)
open Arche.Pivots (Leads Reduced)
open Arche.RowRepresentatives (representatives)

variable {K : Type*} [Field K] {m n : ℕ}

/-- The row `i` begins in the column `j`: there stands its first number other than `0`. -/
def Begins (R : Matrix (Fin m) (Fin n) K) (i : Fin m) (j : Fin n) : Prop :=
  R i j ≠ 0 ∧ ∀ b < j, R i b = 0

/-- The last table: "each row begins with a `1`, farther to the right than the row above, this `1`
stands alone in its column, and rows of zeros lie at the bottom." -/
structure Finished (R : Matrix (Fin m) (Fin n) K) : Prop where
  one : ∀ i j, Begins R i j → R i j = 1
  farther : ∀ i k j l, i < k → Begins R i j → Begins R k l → j < l
  alone : ∀ i j, Begins R i j → ∀ a, a ≠ i → R a j = 0
  bottom : ∀ i k, i < k → R i = 0 → R k = 0

theorem begins_of_ne {R : Matrix (Fin m) (Fin n) K} {i : Fin m} (h : ∃ j, R i j ≠ 0) :
    ∃ j, Begins R i j := by
  classical
  obtain ⟨j, hj, least⟩ := WellFounded.has_min (wellFounded_lt (α := Fin n)) {j | R i j ≠ 0} h
  exact ⟨j, hj, fun b hb => by_contra fun e => least b e hb⟩

/-- The definition above and the one used elsewhere in Archē say the same. -/
theorem finished_iff (R : Matrix (Fin m) (Fin n) K) : Finished R ↔ Reduced R := by
  constructor
  · intro h i
    by_cases z : ∃ j, R i j ≠ 0
    · obtain ⟨j, hj⟩ := begins_of_ne z
      refine .inr ⟨j, fun a => ?_, hj.2, fun a ha => ?_⟩
      · split_ifs with e
        · rw [e]; exact h.one i j hj
        · exact h.alone i j hj a e
      · by_cases y : ∃ l, R a l ≠ 0
        · obtain ⟨l, hl⟩ := begins_of_ne y
          exact ⟨l, h.farther a i l j ha hl hj, hl.1⟩
        · push Not at y
          exact (hj.1 (congrFun (h.bottom a i ha (funext y)) j)).elim
    · push Not at z
      exact .inl z
  · intro h
    have key : ∀ i j, Begins R i j → Leads R i j := by
      intro i j hj
      rcases h i with z | ⟨l, hl⟩
      · exact (hj.1 (z j)).elim
      · have l1 : R i l ≠ 0 := by rw [hl.1]; simp
        have : l = j := le_antisymm (le_of_not_gt fun e => hj.1 (hl.2.1 j e))
          (le_of_not_gt fun e => l1 (hj.2 l e))
        exact this ▸ hl
    refine ⟨fun i j hj => ?_, fun i k j l hik hi hk => ?_, fun i j hj a ha => ?_,
      fun i k hik z => ?_⟩
    · rw [(key i j hj).1]; simp
    · obtain ⟨b, hb, hb'⟩ := (key k l hk).2.2 i hik
      exact lt_of_le_of_lt (le_of_not_gt fun e => hb' (hi.2 b e)) hb
    · rw [(key i j hj).1]; simp [ha]
    · rcases h k with y | ⟨l, hl⟩
      · exact funext y
      · obtain ⟨b, -, hb⟩ := hl.2.2 i hik
        exact (hb (congrFun z b)).elim

/-- "**They end with the same table.**" From every table some road leads to a finished one, and any
two roads that end in a finished table end in the same. -/
theorem onlyone (A : Matrix (Fin m) (Fin n) K) :
    (∃ R, Road A R ∧ Finished R) ∧
    ∀ R S, Road A R → Finished R → Road A S → Finished S → R = S := by
  obtain ⟨B, ⟨h1, h2⟩, h3⟩ := representatives A
  refine ⟨⟨B, road_iff_rel.mpr h1, (finished_iff B).mpr h2⟩, fun R S hR fR hS fS => ?_⟩
  exact (h3 R ⟨road_iff_rel.mp hR, (finished_iff R).mp fR⟩).trans
    (h3 S ⟨road_iff_rel.mp hS, (finished_iff S).mp fS⟩).symm

/-- "*Two tables can be carried into each other by moves on the rows exactly if they end alike.*"
First with the ends `R` and `S`, however they were reached; then in one sentence; and the moves are
the products `P A` with invertible `P`. -/
theorem complete (A B : Matrix (Fin m) (Fin n) K) :
    (∀ R S, Road A R → Finished R → Road B S → Finished S → (Road A B ↔ R = S)) ∧
    (Road A B ↔ ∃ R, Finished R ∧ Road A R ∧ Road B R) ∧
    (Road A B ↔ ∃ P : (Matrix (Fin m) (Fin m) K)ˣ, P.val * A = B) := by
  refine ⟨fun R S hR fR hS fS => ⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩, road_iff_rel⟩
  · exact (onlyone A).2 R S hR fR (h.trans hS) fS
  · rintro rfl
    exact hR.trans hS.symm
  · obtain ⟨R, hR, fR⟩ := (onlyone B).1
    exact ⟨R, fR, h.trans hR, hR⟩
  · rintro ⟨R, -, hA, hB⟩
    exact hA.trans hB.symm

/-- "If in the first table the fourth column is twice the first plus the third, it is so in every
table that comes after, since each move does the same to all columns, and can be undone." The same
numbers `v` make the columns of `A` and those of `B` add up to zero. -/
theorem columns {A B : Matrix (Fin m) (Fin n) K} (h : Road A B) :
    Road B A ∧ ∀ v : Fin n → K, A *ᵥ v = 0 ↔ B *ᵥ v = 0 :=
  ⟨h.symm, fun v => Set.ext_iff.mp h.solutions v⟩

/-- "A column owns a leading `1` exactly if it is not a combination of the columns to its left. Every
other column *is* such a combination of the owners to its left, and its entries say which one. All of
this could be read off the first table." Here `A` is the first table and `R` the last. The numbers of
a combination are `v`, with `v b = 0` for all columns `b` that do not lie to the left of `j`. In the
second part the owner `b` of row `i` gets the number `R i j`, and all other columns get `0`. -/
theorem owners {A R : Matrix (Fin m) (Fin n) K} (h : Road A R) (hR : Finished R) (j : Fin n) :
    ((∃ i, Begins R i j) ↔ ¬ ∃ v : Fin n → K, (∀ b, j ≤ b → v b = 0) ∧ A *ᵥ v = A.col j) ∧
    ((¬ ∃ i, Begins R i j) → ∃ v : Fin n → K, (∀ b, j ≤ b → v b = 0) ∧ A *ᵥ v = A.col j ∧
      (∀ i b, Begins R i b → v b = R i j) ∧ ∀ b, (¬ ∃ i, Begins R i b) → v b = 0) := by
  classical
  have move : ∀ v : Fin n → K, A *ᵥ v = A.col j ↔ R *ᵥ v = R.col j := fun v => by
    have := (columns h).2 (v - Pi.single j 1)
    rwa [mulVec_sub, mulVec_sub, mulVec_single_one, mulVec_single_one, sub_eq_zero,
      sub_eq_zero] at this
  have uniq : ∀ {i a b}, Begins R i b → Begins R a b → i = a := fun {i a b} hi ha =>
    by_contra fun e => ha.1 (hR.alone i b hi a (Ne.symm e))
  have second : (¬ ∃ i, Begins R i j) → ∃ v : Fin n → K, (∀ b, j ≤ b → v b = 0) ∧
      A *ᵥ v = A.col j ∧ (∀ i b, Begins R i b → v b = R i j) ∧
      ∀ b, (¬ ∃ i, Begins R i b) → v b = 0 := by
    intro no
    let v : Fin n → K := fun b => ∑ i, if Begins R i b then R i j else 0
    have val : ∀ i b, Begins R i b → v b = R i j := fun i b hb => by
      rw [show v b = ∑ i, if Begins R i b then R i j else 0 from rfl, Finset.sum_eq_single i]
      · exact ite_eq_left hb
      · exact fun a _ ha => ite_eq_right fun e => ha (uniq e hb)
      · simp
    have zero : ∀ b, (¬ ∃ i, Begins R i b) → v b = 0 := fun b hb =>
      Finset.sum_eq_zero fun i _ => ite_eq_right fun e => hb ⟨i, e⟩
    refine ⟨v, fun b hb => ?_, (move v).mpr (funext fun a => ?_), val, zero⟩
    · by_cases o : ∃ i, Begins R i b
      · obtain ⟨i, hi⟩ := o
        rw [val i b hi]
        rcases hb.eq_or_lt with e | e
        · exact (no ⟨i, e ▸ hi⟩).elim
        · exact hi.2 j e
      · exact zero b o
    · change ∑ b, R a b * v b = R a j
      by_cases z : ∃ b, R a b ≠ 0
      · obtain ⟨c, hc⟩ := begins_of_ne z
        rw [Finset.sum_eq_single c]
        · rw [val a c hc, hR.one a c hc, one_mul]
        · intro b _ hb
          by_cases o : ∃ i, Begins R i b
          · obtain ⟨i, hi⟩ := o
            by_cases e : a = i
            · subst e
              exact (hb (le_antisymm (le_of_not_gt fun l => hc.1 (hi.2 c l))
                (le_of_not_gt fun l => hi.1 (hc.2 b l)))).elim
            · rw [hR.alone i b hi a e, zero_mul]
          · rw [zero b o, mul_zero]
        · simp
      · push Not at z
        simp [z]
  refine ⟨⟨?_, fun no => by_contra fun o => ?_⟩, second⟩
  · rintro ⟨i, hi⟩ ⟨v, hv, e⟩
    have := congrFun ((move v).mp e) i
    change ∑ b, R i b * v b = R i j at this
    rw [Finset.sum_eq_zero] at this
    · exact hi.1 this.symm
    · intro b _
      rcases lt_or_ge b j with l | l
      · rw [hi.2 b l, zero_mul]
      · rw [hv b l, mul_zero]
  · obtain ⟨v, h1, h2, -⟩ := second o
    exact no ⟨v, h1, h2⟩

end Arche.Developments.Treatises.Planes3
