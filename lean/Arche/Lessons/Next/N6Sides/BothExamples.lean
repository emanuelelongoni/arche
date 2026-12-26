import Arche.Lessons.Next.N6Sides.Both
import Mathlib.Analysis.Convex.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Sets.Opens
import Mathlib.Tactic

/-!
Families with best approximations from above, from below, from both sides and from neither: open
sets, subspaces, convex sets, finite sets, sets of integers closed under `a ↦ a + 1`, and the
abelian subgroups of `S₃`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Sides.BothExamples

open Both TopologicalSpace

/-! ### The open sets around a closed interval -/

/-- Step 1. The union of all open sets inside `A` is the greatest open set inside `A`. -/
theorem open_inside (A : Set ℝ) :
    IsGreatest {M | M ∈ {U : Set ℝ | IsOpen U} ∧ M ⊆ A} (⋃₀ {U | IsOpen U ∧ U ⊆ A}) :=
  ⟨⟨isOpen_sUnion (s := {U | IsOpen U ∧ U ⊆ A}) fun _ h => h.1,
      Set.sUnion_subset fun _ h => h.2⟩,
    fun _ h => Set.subset_sUnion_of_mem h⟩

/-- An open set around `[0, 1]` contains a point `t > 1`. -/
theorem point_beyond {U : Set ℝ} (hU : IsOpen U) (h : Set.Icc 0 1 ⊆ U) : ∃ t ∈ U, 1 < t := by
  obtain ⟨ε, hε, ball⟩ := Metric.isOpen_iff.mp hU 1 (h ⟨zero_le_one, le_rfl⟩)
  refine ⟨1 + ε / 2, ball ?_, by linarith⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
  linarith

/-- Step 2. Without `t` the set is still open, contains `[0, 1]` and is smaller. -/
theorem smaller {U : Set ℝ} (hU : IsOpen U) (h : Set.Icc 0 1 ⊆ U) :
    ∃ V, IsOpen V ∧ Set.Icc 0 1 ⊆ V ∧ V ⊂ U := by
  obtain ⟨t, ht, one_lt⟩ := point_beyond hU h
  refine ⟨U \ {t}, hU.sdiff isClosed_singleton, fun x hx => ⟨h hx, ?_⟩,
    Set.sdiff_subset, fun back => (back ht).2 rfl⟩
  rintro rfl
  exact absurd hx.2 (not_le.mpr one_lt)

/-- The intersection of all open sets around `[0, 1]` is `[0, 1]`: a point outside can be left
out. -/
theorem intersection : ⋂₀ {U : Set ℝ | IsOpen U ∧ Set.Icc 0 1 ⊆ U} = Set.Icc 0 1 := by
  refine Set.Subset.antisymm (fun x hx => ?_) (Set.subset_sInter fun _ h => h.2)
  by_contra outside
  exact hx {x}ᶜ ⟨isOpen_compl_singleton, fun y hy h => outside (h ▸ hy)⟩ rfl

/-- The greatest open set inside `[0, 1]` consists of all `t` with `0 < t < 1`. -/
theorem open_inside_interval :
    IsGreatest {M : Set ℝ | IsOpen M ∧ M ⊆ Set.Icc 0 1} (Set.Ioo 0 1) := by
  refine ⟨⟨isOpen_Ioo, Set.Ioo_subset_Icc_self⟩, fun M ⟨hM, inside⟩ x hx => ?_⟩
  obtain ⟨ε, hε, ball⟩ := Metric.isOpen_iff.mp hM x hx
  have near : ∀ y, |y - x| < ε → y ∈ Set.Icc (0 : ℝ) 1 := fun y hy =>
    inside (ball (by rwa [Metric.mem_ball, Real.dist_eq]))
  have low := (near (x - ε / 2) (by rw [abs_lt]; constructor <;> linarith)).1
  have high := (near (x + ε / 2) (by rw [abs_lt]; constructor <;> linarith)).2
  constructor <;> linarith

/-- Step 3. The infimum in the lattice of the open sets is the greatest open set inside the
intersection, so it consists of all `t` with `0 < t < 1`. -/
theorem infimum : ((sInf {U : Opens ℝ | Set.Icc 0 1 ⊆ (U : Set ℝ)} : Opens ℝ) : Set ℝ) =
    Set.Ioo 0 1 := by
  set I : Opens ℝ := sInf {U : Opens ℝ | Set.Icc 0 1 ⊆ (U : Set ℝ)}
  have greatest : IsGreatest {M : Set ℝ | IsOpen M ∧
      M ⊆ ⋂₀ {U : Set ℝ | IsOpen U ∧ Set.Icc 0 1 ⊆ U}} (I : Set ℝ) := by
    refine ⟨⟨I.isOpen, fun x hx U hU => ?_⟩, fun M ⟨hM, inside⟩ => ?_⟩
    · exact (sInf_le (show (⟨U, hU.1⟩ : Opens ℝ) ∈ _ from hU.2) : I ≤ ⟨U, hU.1⟩) hx
    · have : (⟨M, hM⟩ : Opens ℝ) ≤ I :=
        le_sInf fun U hU x hx => inside hx U ⟨U.isOpen, hU⟩
      exact this
  rw [intersection] at greatest
  exact greatest.unique open_inside_interval

/-- `cat.sides.false-least-around.witness`. The family of the open sets of the real line contains
the whole line, and every set has a greatest open set inside it. But no open set is the smallest
one around `[0, 1]`, since each contains a smaller one. The infimum of the open sets around `[0, 1]`
in the lattice of the open sets is `(0, 1)`, which does not contain `[0, 1]`. -/
theorem leastAround :
    (Set.univ ∈ {U : Set ℝ | IsOpen U} ∧
      ∀ A : Set ℝ, IsGreatest {M | M ∈ {U : Set ℝ | IsOpen U} ∧ M ⊆ A}
        (⋃₀ {U | IsOpen U ∧ U ⊆ A})) ∧
    (∀ U : Set ℝ, IsOpen U → Set.Icc 0 1 ⊆ U → ∃ V, IsOpen V ∧ Set.Icc 0 1 ⊆ V ∧ V ⊂ U) ∧
    (¬ ∃ M, IsLeast {M | M ∈ {U : Set ℝ | IsOpen U} ∧ Set.Icc 0 1 ⊆ M} M) ∧
    ⋂₀ {U : Set ℝ | IsOpen U ∧ Set.Icc 0 1 ⊆ U} = Set.Icc 0 1 ∧
    ((sInf {U : Opens ℝ | Set.Icc 0 1 ⊆ (U : Set ℝ)} : Opens ℝ) : Set ℝ) = Set.Ioo 0 1 ∧
    ¬ Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo 0 1 := by
  refine ⟨⟨by rw [Set.mem_ofPred_eq]; exact isOpen_univ, open_inside⟩, fun U => smaller, ?_, intersection, infimum,
    fun h => lt_irrefl _ (h ⟨le_rfl, zero_le_one⟩).1⟩
  rintro ⟨M, hM, least⟩
  obtain ⟨V, hV, around, lt⟩ := smaller hM.1 hM.2
  exact lt.2 (least ⟨hV, around⟩)

/-! ### Subspaces and convex sets of the plane -/

/-- The subspaces of `ℝ²`, as sets. -/
def Subspaces : Set (Set (ℝ × ℝ)) := {A | ∃ V : Submodule ℝ (ℝ × ℝ), (V : Set (ℝ × ℝ)) = A}

/-- Intersections of subspaces are subspaces; the intersection of none is the plane. -/
theorem subspaces_above : FromAbove Subspaces := by
  refine (fromAbove_iff _).mpr fun T hT => ⟨sInf {V | (V : Set (ℝ × ℝ)) ∈ T}, ?_⟩
  ext x
  simp only [SetLike.mem_coe, Submodule.mem_sInf]
  constructor
  · intro h A hA
    obtain ⟨V, rfl⟩ := hT hA
    exact h V hA
  · exact fun h V hV => h V hV

/-- A subspace that contains two different lines is the plane. -/
theorem two_lines {V W M : Submodule ℝ (ℝ × ℝ)} (hV : Module.finrank ℝ V = 1)
    (hW : Module.finrank ℝ W = 1) (different : V ≠ W) (hVM : V ≤ M) (hWM : W ≤ M) : M = ⊤ := by
  have lt : V < M := lt_of_le_of_ne hVM fun h =>
    different (Submodule.eq_of_le_of_finrank_eq (h ▸ hWM) (hW.trans hV.symm)).symm
  have more := Submodule.finrank_lt_finrank_of_lt lt
  have plane : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have := Submodule.finrank_le M
  exact Submodule.eq_top_of_finrank_eq (by omega)

/-- Inside the union of two different lines there is no greatest subspace. -/
theorem no_subspace_inside {V W : Submodule ℝ (ℝ × ℝ)} (hV : Module.finrank ℝ V = 1)
    (hW : Module.finrank ℝ W = 1) (different : V ≠ W) :
    ¬ ∃ M, IsGreatest {M | M ∈ Subspaces ∧ M ⊆ (V ∪ W : Set (ℝ × ℝ))} M := by
  rintro ⟨_, ⟨⟨M, rfl⟩, inside⟩, greatest⟩
  have top := two_lines hV hW different (greatest ⟨⟨V, rfl⟩, Set.subset_union_left⟩)
    (greatest ⟨⟨W, rfl⟩, Set.subset_union_right⟩)
  have hVW : ¬ V ≤ W := fun h =>
    different (Submodule.eq_of_le_of_finrank_eq h (hV.trans hW.symm))
  have hWV : ¬ W ≤ V := fun h =>
    different (Submodule.eq_of_le_of_finrank_eq h (hW.trans hV.symm)).symm
  obtain ⟨v, hv, hv'⟩ := not_le_iff_exists_mem_notMem.mp hVW
  obtain ⟨w, hw, hw'⟩ := not_le_iff_exists_mem_notMem.mp hWV
  have sum : v + w ∈ (V ∪ W : Set (ℝ × ℝ)) := inside (by rw [top]; trivial)
  rcases sum with h | h
  · exact hw' ((Submodule.add_mem_iff_right V hv).mp h)
  · exact hv' ((Submodule.add_mem_iff_left W hw).mp h)

/-- There are two different lines through `0`. -/
theorem lines_exist : ∃ V W : Submodule ℝ (ℝ × ℝ),
    Module.finrank ℝ V = 1 ∧ Module.finrank ℝ W = 1 ∧ V ≠ W := by
  refine ⟨Submodule.span ℝ {(1, 0)}, Submodule.span ℝ {(0, 1)},
    finrank_span_singleton (by simp), finrank_span_singleton (by simp), fun h => ?_⟩
  have : ((1, 0) : ℝ × ℝ) ∈ Submodule.span ℝ {((0, 1) : ℝ × ℝ)} :=
    h ▸ Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
  simpa using congrArg Prod.fst hc

/-- The convex subsets of the plane. -/
def ConvexSets : Set (Set (ℝ × ℝ)) := {A | Convex ℝ A}

theorem convex_above : FromAbove ConvexSets :=
  (fromAbove_iff _).mpr fun _ hT => convex_sInter fun _ hA => hT hA

/-- Inside a set of two points there is no greatest convex subset. -/
theorem no_convex_inside {p q : ℝ × ℝ} (different : p ≠ q) :
    ¬ ∃ M, IsGreatest {M | M ∈ ConvexSets ∧ M ⊆ {p, q}} M := by
  rintro ⟨M, ⟨convex, inside⟩, greatest⟩
  have hp : p ∈ M := greatest ⟨convex_singleton p, by simp⟩ rfl
  have hq : q ∈ M := greatest ⟨convex_singleton q, by simp⟩ rfl
  rcases inside (convex.midpoint_mem hp hq) with h | h
  · exact different ((midpoint_eq_left_iff ℝ).mp h)
  · exact different ((midpoint_eq_right_iff ℝ).mp h)

/-! ### Finite sets -/

/-- No finite set lies around `ℕ`, and to each finite set one can add a number. -/
theorem finite_sets : (¬ ∃ M : Set ℕ, M ∈ {A : Set ℕ | A.Finite} ∧ Set.univ ⊆ M) ∧
    ¬ ∃ M : Set ℕ, IsGreatest {M | M ∈ {A : Set ℕ | A.Finite} ∧ M ⊆ Set.univ} M := by
  constructor
  · rintro ⟨M, finite, around⟩
    exact Set.infinite_univ (finite.subset around)
  · rintro ⟨M, ⟨finite, -⟩, greatest⟩
    obtain ⟨n, hn⟩ := finite.exists_notMem
    exact hn (greatest ⟨finite.insert n, Set.subset_univ _⟩ (Set.mem_insert n M))

/-! ### The sets of integers with `a + 1 ∈ A` for all `a ∈ A` -/

/-- The class of part (d). -/
def Up : Set (Set ℤ) := {A | ∀ a ∈ A, a + 1 ∈ A}

/-- From `a` one reaches all larger integers step by step. -/
theorem up_eq : Up = Stay (fun x y : ℤ => x ≤ y) := by
  ext A
  constructor
  · intro h x y hx hxy
    obtain ⟨n, rfl⟩ := Int.le.dest hxy
    clear hxy
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      have next := h _ ih
      rwa [add_assoc] at next
  · exact fun h a ha => h a (a + 1) ha (by omega)

theorem up_around (A : Set ℤ) : IsLeast {M | M ∈ Up ∧ A ⊆ M} {y | ∃ a ∈ A, a ≤ y} :=
  up_eq ▸ least_around (r := fun x y : ℤ => x ≤ y) le_refl (fun _ _ _ => le_trans) A

theorem up_inside (A : Set ℤ) : IsGreatest {M | M ∈ Up ∧ M ⊆ A} {x | ∀ y, x ≤ y → y ∈ A} :=
  up_eq ▸ greatest_inside (r := fun x y : ℤ => x ≤ y) le_refl (fun _ _ _ => le_trans) A

/-- The approximations of `{0}` and of the natural numbers without `3`. -/
theorem up_values :
    IsLeast {M | M ∈ Up ∧ {0} ⊆ M} {z | 0 ≤ z} ∧ IsGreatest {M | M ∈ Up ∧ M ⊆ {0}} ∅ ∧
    IsLeast {M | M ∈ Up ∧ {z | 0 ≤ z ∧ z ≠ 3} ⊆ M} {z | 0 ≤ z} ∧
    IsGreatest {M | M ∈ Up ∧ M ⊆ {z | 0 ≤ z ∧ z ≠ 3}} {z | 4 ≤ z} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert up_around {0} using 1
    ext z
    simp
  · convert up_inside {0} using 1
    refine (Set.eq_empty_of_forall_notMem fun x hx => ?_).symm
    have h₀ : x = 0 := hx x le_rfl
    have h₁ : x + 1 = 0 := hx (x + 1) (by omega)
    omega
  · convert up_around {z | 0 ≤ z ∧ z ≠ 3} using 1
    ext z
    exact ⟨fun hz => ⟨0, ⟨le_rfl, by omega⟩, hz⟩, fun ⟨a, ha, h⟩ => ha.1.trans h⟩
  · convert up_inside {z | 0 ≤ z ∧ z ≠ 3} using 1
    ext z
    constructor
    · intro (hz : 4 ≤ z) y hy
      exact ⟨by omega, by omega⟩
    · intro hz
      have h₀ : 0 ≤ z := (hz z le_rfl).1
      by_contra h
      have h : ¬ 4 ≤ z := h
      exact (hz 3 (by omega)).2 rfl

/-! ### The abelian subgroups of `S₃` -/

/-- `S₃`. -/
abbrev S₃ := Equiv.Perm (Fin 3)

/-- The abelian subgroups. -/
def Abelian : Set (Subgroup S₃) := {H | ∀ a ∈ H, ∀ b ∈ H, a * b = b * a}

/-- The subgroup `{e, (1 2)}`; the three letters are `0`, `1`, `2` here. -/
def two : Subgroup S₃ := Subgroup.zpowers (Equiv.swap 0 1)

theorem two_eq : (two : Set S₃) = {1, Equiv.swap 0 1} := by
  ext g
  constructor
  · rintro ⟨n, rfl⟩
    have square : (Equiv.swap 0 1 : S₃) ^ (2 : ℤ) = 1 := by decide
    rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
    · left
      change (Equiv.swap 0 1 : S₃) ^ (2 * k) = 1
      rw [zpow_mul, square, one_zpow]
    · right
      change (Equiv.swap 0 1 : S₃) ^ (2 * k + 1) = Equiv.swap 0 1
      rw [zpow_add, zpow_mul, square, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact two.one_mem
    · exact Subgroup.mem_zpowers _

/-- A subgroup that contains `A₃` and `(1 2)` is `S₃`. -/
theorem generate {H : Subgroup S₃} (h₃ : alternatingGroup (Fin 3) ≤ H) (h₂ : two ≤ H) : H = ⊤ := by
  have swap_mem : Equiv.swap 0 1 ∈ H := h₂ (Subgroup.mem_zpowers _)
  refine (Subgroup.eq_top_iff' H).mpr fun g => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h
  · exact h₃ (Equiv.Perm.mem_alternatingGroup.mpr h)
  · have : g * Equiv.swap 0 1 ∈ H := h₃ (Equiv.Perm.mem_alternatingGroup.mpr (by
      rw [Equiv.Perm.sign_mul, h, Equiv.Perm.sign_swap (by decide)]; decide))
    exact (Subgroup.mul_mem_cancel_right H swap_mem).mp this

theorem top_not_abelian : (⊤ : Subgroup S₃) ∉ Abelian := fun h =>
  absurd (h (Equiv.swap 0 1) trivial (Equiv.swap 1 2) trivial) (by decide)

theorem abelian_A₃ : alternatingGroup (Fin 3) ∈ Abelian := by
  have : ∀ a b : S₃, Equiv.Perm.sign a = 1 → Equiv.Perm.sign b = 1 → a * b = b * a := by decide
  exact fun a ha b hb =>
    this a b (Equiv.Perm.mem_alternatingGroup.mp ha) (Equiv.Perm.mem_alternatingGroup.mp hb)

theorem abelian_two : two ∈ Abelian := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  exact (Commute.refl _).zpow_zpow m n

theorem subgroups : (¬ ∃ M, M ∈ Abelian ∧ ⊤ ≤ M) ∧
    ¬ ∃ M, IsGreatest {M | M ∈ Abelian ∧ M ≤ ⊤} M := by
  constructor
  · rintro ⟨M, hM, around⟩
    exact top_not_abelian (top_le_iff.mp around ▸ hM)
  · rintro ⟨M, ⟨hM, -⟩, greatest⟩
    exact top_not_abelian (generate (greatest ⟨abelian_A₃, le_top⟩)
      (greatest ⟨abelian_two, le_top⟩) ▸ hM)

/-- `x.cat.sides.which-side.solution`. (a), (b) Subspaces and convex sets of the plane have best
approximations from above; there is no greatest subspace inside the union of two different lines
(and there are such lines), and no greatest convex set inside a set of two points. (c) Finite sets
have neither, both times at the set of all natural numbers. (d) The sets with `a + 1 ∈ A` for all
`a ∈ A` have both, with the four values of the prose. (e) The abelian subgroups of `S₃` have
neither, both times at `S₃`. -/
theorem whichSide :
    ((∀ A, ∃ M, IsLeast {M | M ∈ Subspaces ∧ A ⊆ M} M) ∧
      (∀ V W : Submodule ℝ (ℝ × ℝ), Module.finrank ℝ V = 1 → Module.finrank ℝ W = 1 → V ≠ W →
        ¬ ∃ M, IsGreatest {M | M ∈ Subspaces ∧ M ⊆ (V ∪ W : Set (ℝ × ℝ))} M) ∧
      ∃ V W : Submodule ℝ (ℝ × ℝ), Module.finrank ℝ V = 1 ∧ Module.finrank ℝ W = 1 ∧ V ≠ W) ∧
    ((∀ A, ∃ M, IsLeast {M | M ∈ ConvexSets ∧ A ⊆ M} M) ∧
      ∀ p q : ℝ × ℝ, p ≠ q → ¬ ∃ M, IsGreatest {M | M ∈ ConvexSets ∧ M ⊆ {p, q}} M) ∧
    ((¬ ∃ M, IsLeast {M : Set ℕ | M.Finite ∧ Set.univ ⊆ M} M) ∧
      ¬ ∃ M, IsGreatest {M : Set ℕ | M.Finite ∧ M ⊆ Set.univ} M) ∧
    (((∀ A, ∃ M, IsLeast {M | M ∈ Up ∧ A ⊆ M} M) ∧
        ∀ A, ∃ M, IsGreatest {M | M ∈ Up ∧ M ⊆ A} M) ∧
      IsLeast {M | M ∈ Up ∧ {0} ⊆ M} {z | 0 ≤ z} ∧ IsGreatest {M | M ∈ Up ∧ M ⊆ {0}} ∅ ∧
      IsLeast {M | M ∈ Up ∧ {z | 0 ≤ z ∧ z ≠ 3} ⊆ M} {z | 0 ≤ z} ∧
      IsGreatest {M | M ∈ Up ∧ M ⊆ {z | 0 ≤ z ∧ z ≠ 3}} {z | 4 ≤ z}) ∧
    ((¬ ∃ M, IsLeast {M | M ∈ Abelian ∧ ⊤ ≤ M} M) ∧
      ¬ ∃ M, IsGreatest {M | M ∈ Abelian ∧ M ≤ ⊤} M) :=
  ⟨⟨subspaces_above, fun _ _ => no_subspace_inside, lines_exist⟩,
    ⟨convex_above, fun _ _ => no_convex_inside⟩,
    ⟨fun ⟨M, h, _⟩ => finite_sets.1 ⟨M, h⟩, finite_sets.2⟩,
    ⟨⟨fun A => ⟨_, up_around A⟩, fun A => ⟨_, up_inside A⟩⟩, up_values⟩,
    ⟨fun ⟨M, h, _⟩ => subgroups.1 ⟨M, h⟩, subgroups.2⟩⟩

end Arche.Lessons.Next.N6Sides.BothExamples
