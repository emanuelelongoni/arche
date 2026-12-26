import Arche.Developments.Treatises.Table2
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.LinearAlgebra.Matrix.Rank

namespace Arche.Developments.Treatises.Table3
universe u
open MulAction Pointwise Matrix Table Table2
attribute [local instance] starRingOfComm

/-! ### Eleven kinds of subgroup -/

/-- The half turn about the axis through the middles of the top and the bottom. -/
def half : Turn := ⟨!![-1, 0, 0; 0, -1, 0; 0, 0, 1], tab_mem 3⟩
/-- The half turn about the axis through the middles of the right and the left face. -/
def half' : Turn := ⟨!![1, 0, 0; 0, -1, 0; 0, 0, -1], tab_mem 1⟩
/-- The half turn about the axis through the middle `(1, 1, 0)` of an edge. -/
def edge : Turn := ⟨!![0, 1, 0; 1, 0, 0; 0, 0, -1], tab_mem 8⟩
/-- The half turn about the axis through the middle `(1, -1, 0)` of an edge. -/
def edge' : Turn := ⟨!![0, -1, 0; -1, 0, 0; 0, 0, -1], tab_mem 11⟩
/-- The third of a turn about the axis through the corner `(1, 1, 1)`. -/
def third : Turn := ⟨!![0, 0, 1; 1, 0, 0; 0, 1, 0], tab_mem 16⟩
/-- The quarter turn about the axis through the middles of the top and the bottom. -/
def quarter : Turn := ⟨!![0, -1, 0; 1, 0, 0; 0, 0, 1], tab_mem 10⟩

/-- One subgroup of each kind, in the order of the columns. -/
def K : Fin 11 → Subgroup Turn := ![
  ⊥, Subgroup.closure {half}, Subgroup.closure {edge}, Subgroup.closure {third},
  Subgroup.closure {half, half'}, Subgroup.closure {half, edge}, Subgroup.closure {quarter},
  Subgroup.closure {third, edge'}, Subgroup.closure {quarter, half'},
  Subgroup.closure {third, half}, ⊤]

/-- They stand among the thirty. -/
theorem K_eq : ∀ i, K i = sub (place i) := by
  have up : ∀ (i : Fin 11) (S : Set Turn), (∀ x ∈ gens i, In (Subgroup.closure S) x) →
      (∀ A ∈ S, A ∈ sub (place i)) → Subgroup.closure S = sub (place i) := fun i S h1 h2 =>
    le_antisymm ((Subgroup.closure_le _).mpr h2) (of_grow _ (gens i) h1 _ (grow_gens i))
  have get : ∀ (S : Set Turn) (n : ℕ) (h : n < 24) (A : Turn), A ∈ S → t ⟨n, h⟩ = A →
      In (Subgroup.closure S) n := fun S n h A hA e => ⟨h, e ▸ Subgroup.subset_closure hA⟩
  intro i
  fin_cases i
  · change (⊥ : Subgroup Turn) = sub (place 0)
    rw [← Subgroup.closure_empty]
    exact up 0 ∅ (by simp [gens]) (by simp)
  · refine up 1 {half} ?_ ?_
    · simpa [gens] using get _ 3 (by decide) half (by simp) rfl
    · rintro _ rfl; exact (mem_sub (place 1) 3).mpr (by decide +kernel)
  · refine up 2 {edge} ?_ ?_
    · simpa [gens] using get _ 8 (by decide) edge (by simp) rfl
    · rintro _ rfl; exact (mem_sub (place 2) 8).mpr (by decide +kernel)
  · refine up 3 {third} ?_ ?_
    · simpa [gens] using get _ 16 (by decide) third (by simp) rfl
    · rintro _ rfl; exact (mem_sub (place 3) 16).mpr (by decide +kernel)
  · refine up 4 {half, half'} ?_ ?_
    · simpa [gens] using ⟨get _ 3 (by decide) half (by simp) rfl,
        get _ 1 (by decide) half' (by simp) rfl⟩
    · simpa using ⟨(mem_sub (place 4) 3).mpr (by decide +kernel),
        (mem_sub (place 4) 1).mpr (by decide +kernel)⟩
  · refine up 5 {half, edge} ?_ ?_
    · simpa [gens] using ⟨get _ 3 (by decide) half (by simp) rfl,
        get _ 8 (by decide) edge (by simp) rfl⟩
    · simpa using ⟨(mem_sub (place 5) 3).mpr (by decide +kernel),
        (mem_sub (place 5) 8).mpr (by decide +kernel)⟩
  · refine up 6 {quarter} ?_ ?_
    · simpa [gens] using get _ 10 (by decide) quarter (by simp) rfl
    · rintro _ rfl; exact (mem_sub (place 6) 10).mpr (by decide +kernel)
  · refine up 7 {third, edge'} ?_ ?_
    · simpa [gens] using ⟨get _ 16 (by decide) third (by simp) rfl,
        get _ 11 (by decide) edge' (by simp) rfl⟩
    · simpa using ⟨(mem_sub (place 7) 16).mpr (by decide +kernel),
        (mem_sub (place 7) 11).mpr (by decide +kernel)⟩
  · refine up 8 {quarter, half'} ?_ ?_
    · simpa [gens] using ⟨get _ 10 (by decide) quarter (by simp) rfl,
        get _ 1 (by decide) half' (by simp) rfl⟩
    · simpa using ⟨(mem_sub (place 8) 10).mpr (by decide +kernel),
        (mem_sub (place 8) 1).mpr (by decide +kernel)⟩
  · refine up 9 {third, half} ?_ ?_
    · simpa [gens] using ⟨get _ 16 (by decide) third (by simp) rfl,
        get _ 3 (by decide) half (by simp) rfl⟩
    · simpa using ⟨(mem_sub (place 9) 16).mpr (by decide +kernel),
        (mem_sub (place 9) 3).mpr (by decide +kernel)⟩
  · change (⊤ : Subgroup Turn) = sub (place 10)
    refine (eq_top_iff.mpr fun A _ => ?_).symm
    obtain ⟨n, rfl⟩ := t_surj A
    have key : ∀ n : Fin 24, (sets (place 10)).testBit n = true := by decide +kernel
    exact (mem_sub _ n).mpr (key n)

/-! ### Things in the cube -/

/-- A point with whole coordinates, moved by the turns. -/
def Pt : Type := Fin 3 → ℤ

instance : DecidableEq Pt := inferInstanceAs (DecidableEq (Fin 3 → ℤ))

instance : MulAction Turn Pt where
  smul A v := A.1 *ᵥ v
  one_smul v := one_mulVec v
  mul_smul A B v := (mulVec_mulVec v A.1 B.1).symm

/-- The point `(x, y, z)`. The cube is `[-1, 1]³`. -/
def pt (x y z : ℤ) : Pt := ![x, y, z]

/-- The points `v` and `-v`, the ends of an axis. -/
def ends (x y z : ℤ) : Finset Pt := {pt x y z, pt (-x) (-y) (-z)}

theorem stab_eq {X : Type*} [MulAction Turn X] [DecidableEq X] (x : X) (i : Fin 11)
    (h : ∀ n, decide (t n • x = x) = (sets (place i)).testBit n) : stabilizer Turn x = K i := by
  ext A
  obtain ⟨n, rfl⟩ := t_surj A
  rw [K_eq, mem_sub, ← h, mem_stabilizer_iff, decide_eq_true_iff]

/-- "Each is something in the cube": the eleven subgroups are what leaves alone, in this order, two
neighbouring faces named in order; a face with an axis parallel to it; an edge; a corner; the three
axes through faces in order; an axis through edges; a face; an axis through corners; an axis through
faces; one of the two tetrahedra on the corners; the whole cube. Faces and edges are given by their
middles, an axis by its two ends. -/
theorem things :
    stabilizer Turn (pt 1 0 0, pt 0 0 1) = K 0 ∧
    stabilizer Turn (pt 0 0 1, ends 1 0 0) = K 1 ∧
    stabilizer Turn (pt 1 1 0) = K 2 ∧
    stabilizer Turn (pt 1 1 1) = K 3 ∧
    stabilizer Turn (ends 1 0 0, ends 0 1 0, ends 0 0 1) = K 4 ∧
    stabilizer Turn (ends 1 1 0) = K 5 ∧
    stabilizer Turn (pt 0 0 1) = K 6 ∧
    stabilizer Turn (ends 1 1 1) = K 7 ∧
    stabilizer Turn (ends 0 0 1) = K 8 ∧
    stabilizer Turn ({pt 1 1 1, pt 1 (-1) (-1), pt (-1) 1 (-1), pt (-1) (-1) 1} : Finset Pt) = K 9 ∧
    stabilizer Turn (ends 1 1 1 ∪ ends 1 1 (-1) ∪ ends 1 (-1) 1 ∪ ends (-1) 1 1) = K 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · refine stab_eq _ _ ?_
    decide +kernel

/-! ### The table -/

/-- The table of marks. -/
def table : Fin 11 → Fin 11 → ℕ := ![
  ![24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![12, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![12, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
  ![8, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
  ![6, 6, 0, 0, 6, 0, 0, 0, 0, 0, 0],
  ![6, 2, 2, 0, 0, 2, 0, 0, 0, 0, 0],
  ![6, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0],
  ![4, 0, 2, 1, 0, 0, 0, 1, 0, 0, 0],
  ![3, 3, 1, 0, 3, 1, 1, 0, 1, 0, 0],
  ![2, 2, 0, 2, 2, 0, 0, 0, 0, 2, 0],
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]

/-- The orders of the eleven subgroups. -/
def size : Fin 11 → ℕ := ![1, 2, 2, 3, 4, 4, 4, 6, 8, 12, 24]

/-- They are the orders. -/
theorem card_K (i : Fin 11) : Nat.card (K i) = size i := by
  have key : ∀ i, (Finset.univ.filter fun n : Fin 24 => (sets (place i)).testBit n = true).card =
      size i := by decide +kernel
  rw [← key, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (number.subtypeEquiv fun n => ?_)).symm
  rw [K_eq]; exact (mem_sub _ n).symm

/-- Whether a column fits into a conjugate of a row can be read off the generators. -/
theorem le_conj (i j : Fin 11) (n : Fin 24) : K j ≤ MulAut.conj (t n) • K i ↔
    ∀ x ∈ gens j, (sets (place i)).testBit (prod (prod (back n) x) n) = true := by
  have bit : ∀ x : ℕ, ∀ h : x < 24, t ⟨x, h⟩ ∈ MulAut.conj (t n) • K i ↔
      (sets (place i)).testBit (prod (prod (back n) x) n) = true := fun x h => by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, K_eq]
    have : (MulAut.conj (t n))⁻¹ • t ⟨x, h⟩ = (t n)⁻¹ * t ⟨x, h⟩ * t n := by
      rw [← map_inv, MulAut.smul_def, MulAut.conj_apply, inv_inv]
    rw [this, t_back, t_mul, t_mul, mem_sub]
  constructor
  · intro h x hx
    obtain ⟨h1, h2⟩ := gens_in j x hx
    exact (bit x h1).mp (h (by rw [K_eq]; exact (mem_sub _ ⟨x, h1⟩).mpr h2))
  · intro h
    rw [K_eq j]
    exact of_grow _ (gens j) (fun x hx => ⟨(gens_in j x hx).1, (bit x _).mpr (h x hx)⟩) _ (grow_gens j)

/-- "How many things of `X` are left alone by every turn in `K`", for all eleven rows and columns. -/
theorem the_table (i j : Fin 11) : mark (K j) (Turn ⧸ K i) = table i j := by
  have key : ∀ i j, (Finset.univ.filter fun n : Fin 24 => ∀ x ∈ gens j,
      (sets (place i)).testBit (prod (prod (back n) x) n) = true).card = table i j * size i := by
    decide +kernel
  have pos : ∀ i, 0 < size i := by decide
  have h := mark_count (K j) (K i)
  rw [card_K] at h
  refine Nat.eq_of_mul_eq_mul_right (pos i) (h.trans ?_)
  rw [← key, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (number.subtypeEquiv fun n => (le_conj i j n).symm)).symm

/-- Rows of different kinds do not behave alike: they have different marks. -/
theorem kinds_differ {i j : Fin 11} (h : Alike Turn (Turn ⧸ K i) (Turn ⧸ K j)) : i = j := by
  have key : ∀ i j, (∀ l, table i l = table j l) → i = j := by decide +kernel
  exact key i j fun l => by rw [← the_table, ← the_table]; exact h.mark (K l)

/-- "The cube has 30 of them, in 11 classes" (30 is `Table.thirty`): every subgroup is conjugate to
exactly one of the eleven. -/
theorem classes (H : Subgroup Turn) : ∃! i, ∃ g : Turn, H = MulAut.conj g • K i := by
  obtain ⟨k, rfl⟩ := sub_surj H
  have first : sub k = MulAut.conj (t (through k)) • K (kind k) := by
    have key : ∀ k, ∀ n : Fin 24, (sets k).testBit n =
        (sets (place (kind k))).testBit (prod (prod (back (through k)) n) (through k)) := by
      decide +kernel
    ext A
    obtain ⟨n, rfl⟩ := t_surj A
    rw [mem_sub, key, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, K_eq]
    have : (MulAut.conj (t (through k)))⁻¹ • t n = (t (through k))⁻¹ * t n * t (through k) := by
      rw [← map_inv, MulAut.smul_def, MulAut.conj_apply, inv_inv]
    rw [this, t_back, t_mul, t_mul, mem_sub]
  refine ⟨kind k, ⟨_, first⟩, ?_⟩
  rintro j ⟨g, hg⟩
  have a := alike_of_conj (K j) g
  rw [← hg, first] at a
  exact kinds_differ (a.trans (alike_of_conj (K (kind k)) _).symm)

/-- "Any set on which the 24 turns act, if it is not empty and they can bring each thing to each other,
behaves like exactly one of these." -/
theorem eleven (X : Type*) [MulAction Turn X] [IsPretransitive Turn X] [Nonempty X] :
    ∃! i, Alike Turn X (Turn ⧸ K i) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨i, ⟨g, hg⟩, -⟩ := classes (stabilizer Turn x)
  have a : Alike Turn X (Turn ⧸ K i) :=
    (alike_cosets x).trans (hg ▸ (alike_of_conj (K i) g).symm)
  exact ⟨i, a, fun j hj => kinds_differ (hj.symm.trans a)⟩

/-- "A finite set on which the group acts, in one piece or in many, is determined by its eleven
marks." -/
theorem marks (X Y : Type*) [MulAction Turn X] [MulAction Turn Y] [Finite X] [Finite Y] :
    Alike Turn X Y ↔ ∀ i, mark (K i) X = mark (K i) Y := by
  refine ⟨fun h i => h.mark _, fun h => marks_aux _ X Y rfl fun H => ?_⟩
  obtain ⟨i, ⟨g, rfl⟩, -⟩ := classes H
  rw [mark_conj, mark_conj, h]

/-- Every finite set is made of `n i` copies of the row `i`, seen through its marks. -/
theorem pieces (m : ℕ) : ∀ (X : Type u) [MulAction Turn X] [Finite X], Nat.card X = m →
    ∃ n : Fin 11 → ℕ, ∀ j, mark (K j) X = ∑ i, n i * table i j := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro X _ _ hm
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · exact ⟨0, fun j => by simp [mark]⟩
  have lt : Nat.card (rest (G := Turn) x) < m := by
    rw [← hm]
    exact Finite.card_subtype_lt (x := x) (fun h => h (mem_orbit_self x))
  obtain ⟨n, hn⟩ := ih _ lt _ rfl
  obtain ⟨i, ⟨g, hg⟩, -⟩ := classes (stabilizer Turn x)
  have a : Alike Turn (orb (G := Turn) x) (Turn ⧸ K i) :=
    (alike_orb x).trans (hg ▸ (alike_of_conj (K i) g).symm)
  refine ⟨fun l => (if l = i then 1 else 0) + n l, fun j => ?_⟩
  rw [mark_split (orb x) (rest x) (fun _ => Iff.rfl), a.mark, the_table, hn]
  simp [add_mul, Finset.sum_add_distrib]

/-- "All numbers above the diagonal are zero. On the diagonal stands no zero", and each row is
divisible by its number there. -/
theorem shape : (∀ i j, i < j → mark (K j) (Turn ⧸ K i) = 0) ∧
    (∀ i, mark (K i) (Turn ⧸ K i) ≠ 0) ∧
    ∀ i j, mark (K i) (Turn ⧸ K i) ∣ mark (K j) (Turn ⧸ K i) := by
  simp only [the_table]
  decide +kernel

/-- "Seven of the eleven columns become equal. They are the columns of the subgroups with 1, 2, 4 or 8
elements." Modulo 3, the first column agrees with that of the third of a turn and with no other. In the
row of the three axes all seven numbers are odd. (The other four columns become equal in pairs modulo
2, so three different columns are left.) -/
theorem remainders :
    (∀ j, (∀ i, mark (K j) (Turn ⧸ K i) ≡ mark (K 0) (Turn ⧸ K i) [MOD 2]) ↔
      Nat.card (K j) ∈ ({1, 2, 4, 8} : Finset ℕ)) ∧
    Nat.card {j // Nat.card (K j) ∈ ({1, 2, 4, 8} : Finset ℕ)} = 7 ∧
    (∀ j, (∀ i, mark (K j) (Turn ⧸ K i) ≡ mark (K 0) (Turn ⧸ K i) [MOD 3]) ↔ j = 0 ∨ j = 3) ∧
    (∀ j, Nat.card (K j) ∈ ({1, 2, 4, 8} : Finset ℕ) → mark (K j) (Turn ⧸ K 8) % 2 = 1) ∧
    (∀ i, mark (K 3) (Turn ⧸ K i) ≡ mark (K 7) (Turn ⧸ K i) [MOD 2]) ∧
    ∀ i, mark (K 9) (Turn ⧸ K i) ≡ mark (K 10) (Turn ⧸ K i) [MOD 2] := by
  simp only [the_table, card_K, Nat.card_eq_fintype_card]
  unfold Nat.ModEq
  decide +kernel

/-! ### One turn at a time -/

/-- How many things of `X` the turn `g` leaves alone. -/
noncomputable def alone (g : Turn) (X : Type*) [MulAction Turn X] : ℕ :=
  Nat.card {x : X // g • x = x}

theorem alone_mark (g : Turn) (X : Type*) [MulAction Turn X] :
    alone g X = mark (Subgroup.closure {g}) X := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  exact ⟨fun h k hk => (Subgroup.closure_le (stabilizer Turn x)).mpr (by simpa using h) hk,
    fun h => h g (Subgroup.subset_closure rfl)⟩

/-- The five kinds of turn. -/
def turns : Fin 5 → Turn := ![1, half, edge, third, quarter]

/-- The columns that remain. -/
def cut : Fin 5 → Fin 11 := ![0, 1, 2, 3, 6]

theorem alone_cut (a : Fin 5) (X : Type*) [MulAction Turn X] :
    alone (turns a) X = mark (K (cut a)) X := by
  rw [alone_mark]
  congr 1
  fin_cases a
  · exact Subgroup.closure_singleton_one
  all_goals rfl

/-- Every turn is of one of the five kinds. -/
theorem five (g : Turn) : ∃ a, ∃ b : Turn, g = b * turns a * b⁻¹ := by
  have key : ∀ n : Fin 24, ∃ a : Fin 5, ∃ b : Fin 24,
      n.1 = prod (prod b ((![0, 3, 8, 16, 10] : Fin 5 → ℕ) a)) (back b) := by decide +kernel
  obtain ⟨n, rfl⟩ := t_surj g
  obtain ⟨a, b, h⟩ := key n
  have e : turns a = t ((![0, 3, 8, 16, 10] : Fin 5 → Fin 24) a) := by
    fin_cases a
    · exact t_zero.symm
    all_goals rfl
  refine ⟨a, t b, ?_⟩
  rw [e, t_back, t_mul, t_mul]
  refine congrArg t (Fin.ext (h.trans ?_))
  fin_cases a <;> rfl

theorem alone_conj (g b : Turn) (X : Type*) [MulAction Turn X] :
    alone (b * g * b⁻¹) X = alone g X := by
  refine (Nat.card_congr ((toPerm b).subtypeEquiv fun x => ?_)).symm
  simp only [toPerm_apply, mul_smul, inv_smul_smul, smul_left_cancel_iff]

/-- Two sets agree for every single turn exactly when they agree in the five columns. -/
theorem alone_iff (X Y : Type*) [MulAction Turn X] [MulAction Turn Y] :
    (∀ g, alone g X = alone g Y) ↔ ∀ a, mark (K (cut a)) X = mark (K (cut a)) Y := by
  constructor
  · intro h a; rw [← alone_cut, ← alone_cut, h]
  · intro h g
    obtain ⟨a, b, rfl⟩ := five g
    rw [alone_conj, alone_conj, alone_cut, alone_cut, h]

theorem alike_orbit {X : Type*} [MulAction Turn X] (x : X) {i : Fin 11}
    (h : stabilizer Turn x = K i) : Alike Turn (orbit Turn x) (Turn ⧸ K i) := h ▸ alike_orb x

theorem finite_orbit {X : Type*} [MulAction Turn X] (x : X) : Finite (orbit Turn x) :=
  Set.finite_range _

/-- The three axes through faces and the four axes through corners. -/
abbrev Left : Type := orbit Turn (ends 0 0 1) ⊕ orbit Turn (ends 1 1 1)

/-- The cube itself, given by its eight corners. -/
def whole : Finset Pt := ends 1 1 1 ∪ ends 1 1 (-1) ∪ ends 1 (-1) 1 ∪ ends (-1) 1 1

/-- The six axes through edges, and the cube itself. -/
abbrev Right : Type := orbit Turn (ends 1 1 0) ⊕ orbit Turn whole

instance {X : Type*} [MulAction Turn X] (x : X) : Finite (orbit Turn x) := finite_orbit x

theorem left_mark (j : Fin 11) : mark (K j) Left = table 8 j + table 7 j := by
  rw [mark_sum, (alike_orbit _ things.2.2.2.2.2.2.2.2.1).mark,
    (alike_orbit _ things.2.2.2.2.2.2.2.1).mark, the_table, the_table]

theorem right_mark (j : Fin 11) : mark (K j) Right = table 5 j + table 10 j := by
  rw [mark_sum, (alike_orbit _ things.2.2.2.2.2.1).mark,
    (alike_orbit whole things.2.2.2.2.2.2.2.2.2.2).mark, the_table, the_table]

theorem mark_zero (X : Type*) [MulAction Turn X] : mark (K 0) X = Nat.card X := by
  refine Nat.card_congr (Equiv.subtypeUnivEquiv fun _ k hk => ?_)
  rw [Subgroup.mem_bot.mp hk, one_smul]

theorem mark_top (X : Type*) [MulAction Turn X] : mark (K 10) X = Nat.card {x : X // ∀ g : Turn, g • x = x} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ => ⟨fun h g => h g (Subgroup.mem_top g), fun h g _ => h g⟩)

/-- "Every single turn leaves as many alone on the left as on the right." Both have seven things, the
numbers are 7, 3, 3, 1, 1, on the right there is one thing that all turns leave alone, on the left
none, and the two do not behave alike. -/
theorem seven :
    Nat.card Left = 7 ∧ Nat.card Right = 7 ∧ (∀ g : Turn, alone g Left = alone g Right) ∧
    (∀ a, alone (turns a) Left = (![7, 3, 3, 1, 1] : Fin 5 → ℕ) a) ∧
    Nat.card {x : Left // ∀ g : Turn, g • x = x} = 0 ∧
    Nat.card {x : Right // ∀ g : Turn, g • x = x} = 1 ∧ ¬ Alike Turn Left Right := by
  have l := left_mark
  have r := right_mark
  refine ⟨by rw [← mark_zero, l]; rfl, by rw [← mark_zero, r]; rfl, ?_, ?_,
    (mark_top Left).symm.trans (l 10), (mark_top Right).symm.trans (r 10), fun h => ?_⟩
  · rw [alone_iff]; intro a; rw [l, r]; revert a; decide
  · intro a; rw [alone_cut, l]; revert a; decide
  · have := h.mark (K 10)
    rw [l, r] at this
    exact absurd this (by decide)

/-- The five equations between sets of at most seven things. -/
theorem small_numbers {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : ℕ}
    (small : 24 * a0 + 12 * a1 + 12 * a2 + 8 * a3 + 6 * a4 + 6 * a5 + 6 * a6 + 4 * a7 + 3 * a8 +
      2 * a9 + a10 ≤ 7)
    (e0 : 24 * a0 + 12 * a1 + 12 * a2 + 8 * a3 + 6 * a4 + 6 * a5 + 6 * a6 + 4 * a7 + 3 * a8 +
      2 * a9 + a10 = 24 * b0 + 12 * b1 + 12 * b2 + 8 * b3 + 6 * b4 + 6 * b5 + 6 * b6 + 4 * b7 +
      3 * b8 + 2 * b9 + b10)
    (e1 : 4 * a1 + 6 * a4 + 2 * a5 + 2 * a6 + 3 * a8 + 2 * a9 + a10 =
      4 * b1 + 6 * b4 + 2 * b5 + 2 * b6 + 3 * b8 + 2 * b9 + b10)
    (e2 : 2 * a2 + 2 * a5 + 2 * a7 + a8 + a10 = 2 * b2 + 2 * b5 + 2 * b7 + b8 + b10)
    (e3 : 2 * a3 + a7 + 2 * a9 + a10 = 2 * b3 + b7 + 2 * b9 + b10)
    (e4 : 2 * a6 + a8 + a10 = 2 * b6 + b8 + b10) :
    ((a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0) ∧ (b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0)) ∧
    ((a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7 ∧ a8 = b8 ∧ a9 = b9 ∧ a10 = b10) ∨
    (a4 = 0 ∧ a5 = 0 ∧ a6 = 0 ∧ a7 = 1 ∧ a8 = 1 ∧ a9 = 0 ∧ a10 = 0 ∧
      b4 = 0 ∧ b5 = 1 ∧ b6 = 0 ∧ b7 = 0 ∧ b8 = 0 ∧ b9 = 0 ∧ b10 = 1) ∨
    (a4 = 0 ∧ a5 = 1 ∧ a6 = 0 ∧ a7 = 0 ∧ a8 = 0 ∧ a9 = 0 ∧ a10 = 1 ∧
      b4 = 0 ∧ b5 = 0 ∧ b6 = 0 ∧ b7 = 1 ∧ b8 = 1 ∧ b9 = 0 ∧ b10 = 0)) := by
  have small' := e0 ▸ small
  obtain ⟨rfl, rfl, rfl, rfl⟩ : a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
    clear e0 e1 e2 e3 e4 small'; omega
  obtain ⟨rfl, rfl, rfl, rfl⟩ : b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 := by
    clear e0 e1 e2 e3 e4 small; omega
  refine ⟨by simp, ?_⟩
  simp only [Nat.mul_zero, Nat.zero_add] at small small' e0 e1 e2 e3 e4
  have h6 : a6 = b6 := by linarith
  have h9 : a9 + a4 = b9 + b4 := by linarith
  have h7 : a7 + a5 = b7 + b5 := by linarith
  have h8 : a8 + a10 = b8 + b10 := by linarith
  have h : a7 + 2 * a9 + a10 = b7 + 2 * b9 + b10 := e3
  clear e0 e1 e2 e3 e4
  subst h6
  have p1 : a4 + a5 + a6 ≤ 1 := by clear h9 h7 h8 h small'; omega
  have p2 : b4 + b5 + a6 ≤ 1 := by clear h9 h7 h8 h small p1; omega
  have t1 : a7 = b7 ∨ a7 = b7 + 1 ∨ b7 = a7 + 1 := by clear small small' h9 h8 h; omega
  have t2 : a9 = b9 ∨ a9 = b9 + 1 ∨ b9 = a9 + 1 := by clear small small' h7 h8 h; omega
  rcases t1 with t1 | t1 | t1 <;> rcases t2 with t2 | t2 | t2
  · exact Or.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · have : a8 = b8 + 2 := by omega
    exfalso; omega
  · have : b8 = a8 + 2 := by omega
    exfalso; omega
  · have : a8 = b8 + 1 := by omega
    exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)
  · have : a8 = b8 + 3 := by omega
    exfalso; omega
  · have : b8 = a8 + 1 := by omega
    exfalso; omega
  · have : b8 = a8 + 1 := by omega
    exact Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)
  · have : a8 = b8 + 1 := by omega
    exfalso; omega
  · have : b8 = a8 + 3 := by omega
    exfalso; omega

/-- A sum of eleven terms, written out. -/
theorem expand (n : Fin 11 → ℕ) (j : Fin 11) : ∑ i, n i * table i j =
    n 0 * table 0 j + n 1 * table 1 j + n 2 * table 2 j + n 3 * table 3 j + n 4 * table 4 j +
      n 5 * table 5 j + n 6 * table 6 j + n 7 * table 7 j + n 8 * table 8 j + n 9 * table 9 j +
      n 10 * table 10 j := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  change n 0 * table 0 j + (n 1 * table 1 j + (n 2 * table 2 j + (n 3 * table 3 j +
    (n 4 * table 4 j + (n 5 * table 5 j + (n 6 * table 6 j + (n 7 * table 7 j + (n 8 * table 8 j +
    (n 9 * table 9 j + (n 10 * table 10 j + 0)))))))))) = _
  ring

/-- "This is the smallest." If two finite sets agree for every single turn and do not behave alike, each
has at least seven things, and with seven things they are the two sets above. -/
theorem smallest (X Y : Type*) [MulAction Turn X] [MulAction Turn Y] [Finite X] [Finite Y]
    (same : ∀ g : Turn, alone g X = alone g Y) (different : ¬ Alike Turn X Y) :
    7 ≤ Nat.card X ∧ (Nat.card X = 7 →
      (Alike Turn X Left ∧ Alike Turn Y Right) ∨ (Alike Turn X Right ∧ Alike Turn Y Left)) := by
  obtain ⟨n, hn⟩ := pieces _ X rfl
  obtain ⟨m, hm⟩ := pieces _ Y rfl
  rw [alone_iff] at same
  have size := mark_zero X
  have key : Nat.card X ≤ 7 →
      (Alike Turn X Left ∧ Alike Turn Y Right) ∨ (Alike Turn X Right ∧ Alike Turn Y Left) := by
    intro small
    simp only [marks, left_mark, right_mark, hn, hm, expand] at *
    have e0 := same 0
    have e1 := same 1
    have e2 := same 2
    have e3 := same 3
    have e4 := same 4
    simp only [cut, Matrix.cons_val] at e0 e1 e2 e3 e4
    have r : (∀ i, table i 0 = (![24, 12, 12, 8, 6, 6, 6, 4, 3, 2, 1] : Fin 11 → ℕ) i) ∧
        (∀ i, table i 1 = (![0, 4, 0, 0, 6, 2, 2, 0, 3, 2, 1] : Fin 11 → ℕ) i) ∧
        (∀ i, table i 2 = (![0, 0, 2, 0, 0, 2, 0, 2, 1, 0, 1] : Fin 11 → ℕ) i) ∧
        (∀ i, table i 3 = (![0, 0, 0, 2, 0, 0, 0, 1, 0, 2, 1] : Fin 11 → ℕ) i) ∧
        (∀ i, table i 6 = (![0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 1] : Fin 11 → ℕ) i) := by decide
    simp only [r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, Matrix.cons_val] at e0 e1 e2 e3 e4 size
    obtain ⟨⟨a, b⟩, h | h | h⟩ := small_numbers (a0 := n 0) (b0 := m 0) (a1 := n 1)
      (b1 := m 1) (a2 := n 2) (b2 := m 2) (a3 := n 3) (b3 := m 3) (a4 := n 4) (b4 := m 4)
      (a5 := n 5) (b5 := m 5) (a6 := n 6) (b6 := m 6) (a7 := n 7) (b7 := m 7) (a8 := n 8)
      (b8 := m 8) (a9 := n 9) (b9 := m 9) (a10 := n 10) (b10 := m 10)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    · exact absurd (fun j => by simp only [a, b, h]) different
    · left; constructor <;> intro j <;> simp only [a, b, h] <;> ring
    · right; constructor <;> intro j <;> simp only [a, b, h] <;> ring
  refine ⟨?_, fun h => key h.le⟩
  by_contra hlt
  rcases key (by omega) with h | h
  · have := h.1.mark (K 0)
    rw [mark_zero, left_mark] at this
    exact hlt (this ▸ by decide)
  · have := h.1.mark (K 0)
    rw [mark_zero, right_mark] at this
    exact hlt (this ▸ by decide)

/-- The relations between the five numbers in the eleven rows. -/
def Relations : Submodule ℚ (Fin 11 → ℚ) where
  carrier := {c | ∀ a : Fin 5, ∑ i, c i * table i (cut a) = 0}
  zero_mem' := by simp
  add_mem' := fun h k a => by simp [add_mul, Finset.sum_add_distrib, h a, k a]
  smul_mem' := fun r c h a => by simp [mul_assoc, ← Finset.mul_sum, h a]

/-- "The eleven rows, cut to five columns, obey six independent equations of this kind": the space of
all such equations has dimension six. -/
theorem six_relations : Module.finrank ℚ Relations = 6 := by
  let f : (Fin 11 → ℚ) →ₗ[ℚ] (Fin 5 → ℚ) :=
    { toFun := fun c a => ∑ i, c i * table i (cut a)
      map_add' := fun c d => by ext a; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by ext a; simp [mul_assoc, ← Finset.mul_sum] }
  have hk : LinearMap.ker f = Relations := by
    ext c; exact ⟨fun h a => congrFun h a, fun h => funext h⟩
  have hs : LinearMap.range f = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨![(y 0 - 12 * ((y 1 - y 4) / 4) - 6 * y 2 - 4 * y 3 - 3 * y 4) / 24,
      (y 1 - y 4) / 4, y 2 / 2, y 3 / 2, 0, 0, y 4 / 2, 0, 0, 0, 0], ?_⟩
    ext a
    change ∑ i, _ * (table i (cut a) : ℚ) = y a
    fin_cases a <;> simp [Fin.sum_univ_succ, table, cut]
    ring
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [hs, hk, finrank_top] at h
  simp at h
  omega

end Arche.Developments.Treatises.Table3
