import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.WallOfLamps

/-!
Certificates for the drills of
`library/drills/dev.grp.order.complete-lattice.wall-of-lamps.yaml`.
-/

/-! ### Find the best bound -/

/-- `u` is an upper bound of `S` in `P` for divisibility: an element of `P` that every element of `S`
divides. -/
def IsBound (P S : Set ℕ) (u : ℕ) : Prop := u ∈ P ∧ ∀ s ∈ S, s ∣ u

/-- `u` is the supremum of `S` in `P` for divisibility: an upper bound that divides all upper
bounds. -/
def IsSup (P S : Set ℕ) (u : ℕ) : Prop := IsBound P S u ∧ ∀ v, IsBound P S v → u ∣ v

/-- The set of the drill. -/
def P : Set ℕ := {1, 2, 3, 12, 18, 36}

theorem bound_iff (S : Set ℕ) (u : ℕ) :
    IsBound P S u ↔ (u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 12 ∨ u = 18 ∨ u = 36) ∧ ∀ s ∈ S, s ∣ u := Iff.rfl

/-- Drill `dev.grp.order.complete-lattice.wall-of-lamps/which-subsets-have-a-supremum`.
The five subsets lie in `P`. Options 1, 2 and 3 have a supremum, namely `36`, `12` and `18`; options 0
and 4 have none. The upper bounds of `{2, 3}` and of `{1, 2, 3}` are exactly `12`, `18` and `36`, and
neither of `12` and `18` divides the other. The only upper bound of `{12, 18}` is `36`. The number `6`
is not in `P`, and with `6` added to `P` it would be the supremum of both sets without one. -/
theorem which_subsets_have_a_supremum :
    (({2, 3} : Set ℕ) ⊆ P ∧ ({12, 18} : Set ℕ) ⊆ P ∧ ({2, 12} : Set ℕ) ⊆ P ∧
      ({2, 3, 18} : Set ℕ) ⊆ P ∧ ({1, 2, 3} : Set ℕ) ⊆ P) ∧
    ((¬ ∃ u, IsSup P {2, 3} u) ∧ (∃ u, IsSup P {12, 18} u) ∧ (∃ u, IsSup P {2, 12} u) ∧
      (∃ u, IsSup P {2, 3, 18} u) ∧ ¬ ∃ u, IsSup P {1, 2, 3} u) ∧
    ((∀ u, IsBound P {2, 3} u ↔ u = 12 ∨ u = 18 ∨ u = 36) ∧
      (∀ u, IsBound P {1, 2, 3} u ↔ u = 12 ∨ u = 18 ∨ u = 36) ∧
      ¬ 12 ∣ 18 ∧ ¬ 18 ∣ 12) ∧
    (∀ u, IsBound P {12, 18} u ↔ u = 36) ∧
    (IsSup P {12, 18} 36 ∧ IsSup P {2, 12} 12 ∧ IsSup P {2, 3, 18} 18) ∧
    (6 ∉ P ∧ IsSup (insert 6 P) {2, 3} 6 ∧ IsSup (insert 6 P) {1, 2, 3} 6) := by
  have b0 : ∀ u, IsBound P {2, 3} u ↔ u = 12 ∨ u = 18 ∨ u = 36 := by
    intro u
    rw [bound_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> simp at h ⊢
    · rintro (rfl | rfl | rfl) <;> simp
  have b4 : ∀ u, IsBound P {1, 2, 3} u ↔ u = 12 ∨ u = 18 ∨ u = 36 := by
    intro u
    rw [← b0]
    simp [IsBound]
  have b1 : ∀ u, IsBound P {12, 18} u ↔ u = 36 := by
    intro u
    rw [bound_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> simp at h ⊢
    · rintro rfl; simp
  have none : ∀ S, (∀ u, IsBound P S u ↔ u = 12 ∨ u = 18 ∨ u = 36) → ¬ ∃ u, IsSup P S u := by
    rintro S h ⟨u, hu, hl⟩
    have h1 := hl 12 ((h 12).2 (by simp))
    have h2 := hl 18 ((h 18).2 (by simp))
    rcases (h u).1 hu with rfl | rfl | rfl <;> omega
  have s1 : IsSup P {12, 18} 36 := ⟨(b1 36).2 rfl, fun v hv => by rw [(b1 v).1 hv]⟩
  have s2 : IsSup P {2, 12} 12 := ⟨by simp [IsBound, P], fun v hv => hv.2 12 (by simp)⟩
  have s3 : IsSup P {2, 3, 18} 18 := ⟨by simp [IsBound, P], fun v hv => hv.2 18 (by simp)⟩
  have six : ∀ v : ℕ, 2 ∣ v → 3 ∣ v → 6 ∣ v := fun v _ _ => by omega
  refine ⟨?_, ⟨none _ b0, ⟨_, s1⟩, ⟨_, s2⟩, ⟨_, s3⟩, none _ b4⟩, ⟨b0, b4, by omega, by omega⟩, b1,
    ⟨s1, s2, s3⟩, by simp [P], ?_, ?_⟩
  · simp [P, Set.insert_subset_iff]
  · exact ⟨by simp [IsBound], fun v hv => six v (hv.2 2 (by simp)) (hv.2 3 (by simp))⟩
  · exact ⟨by simp [IsBound], fun v hv => six v (hv.2 2 (by simp)) (hv.2 3 (by simp))⟩

/-- The seconds `0, n, 2n, 3n, ...` at which lamp `n` flashes. -/
def flashes (n : ℕ) : Set ℕ := {t | ∃ k, t = k * n}

/-- The seconds at which all lamps of `S` flash together. -/
def together (S : Set ℕ) : Set ℕ := {t | ∀ s ∈ S, t ∈ flashes s}

theorem mem_flashes {n t : ℕ} : t ∈ flashes n ↔ n ∣ t := dvd_iff_exists_eq_mul_left.symm

/-- Two lamps with the same flashes are the same lamp. -/
theorem flashes_injective {m n : ℕ} (h : flashes m = flashes n) : m = n :=
  Nat.dvd_antisymm (mem_flashes.1 (h ▸ mem_flashes.2 dvd_rfl))
    (mem_flashes.1 (h.symm ▸ mem_flashes.2 dvd_rfl))

theorem only_lamp {S : Set ℕ} {n : ℕ} (h : ∀ t, n ∣ t ↔ ∀ s ∈ S, s ∣ t) (m : ℕ) :
    flashes m = together S ↔ m = n := by
  have e : flashes n = together S := by
    ext t
    simp only [together, Set.mem_ofPred_eq, mem_flashes, h]
  rw [← e]
  exact ⟨flashes_injective, fun h => h ▸ rfl⟩

/-- Drill `dev.grp.order.complete-lattice.wall-of-lamps/one-lamp-for-many`. For each of the three sets
of lamps exactly one lamp `m` flashes at the moments at which all of them flash together: `30`, `72`
and `60`. These are the least common multiples, for any finite set of lamps the least common multiple
is the lamp, and the factorisations of the explanation are right. -/
theorem one_lamp_for_many :
    ((∀ m, flashes m = together {6, 10, 15} ↔ m = 30) ∧
      (∀ m, flashes m = together {8, 12, 18} ↔ m = 72) ∧
      (∀ m, flashes m = together {1, 2, 3, 4, 5, 6} ↔ m = 60)) ∧
    (∀ (S : Finset ℕ) (m : ℕ), flashes m = together (S : Set ℕ) ↔ m = S.lcm id) ∧
    ((30 = 2 * 3 * 5) ∧ (8 = 2 ^ 3 ∧ 12 = 2 ^ 2 * 3 ∧ 18 = 2 * 3 ^ 2 ∧ 2 ^ 3 * 3 ^ 2 = 72) ∧
      2 ^ 2 * 3 * 5 = 60) := by
  refine ⟨⟨only_lamp fun t => ?_, only_lamp fun t => ?_, only_lamp fun t => ?_⟩,
    fun S => only_lamp fun t => ?_, by norm_num⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]; omega
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]; omega
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]; omega
  · simp [Finset.lcm_dvd_iff]

/-! ### Every subset -/

/-- Every subset, the empty one and the infinite ones included, has a least upper bound. -/
def EverySup (Q : Type*) [Preorder Q] : Prop := ∀ S : Set Q, ∃ u, IsLUB S u

/-- Drill `dev.grp.order.complete-lattice.wall-of-lamps/which-are-complete`. The six ordered sets are
the subsets of `ℕ`, its finite subsets, `ℕ`, `ℕ` with one more element `∞` above, the real numbers from
`0` to `1`, and `ℝ`. Every subset has a least upper bound in options 0, 3 and 4 and not in the others.
Then the reasons: the union; largest elements, `0` and `∞` in option 3; `0` and the supremum of real
numbers in option 4; and the sets without any upper bound in options 1, 2 and 5. -/
theorem which_are_complete :
    (EverySup (Set ℕ) ∧ ¬ EverySup {A : Set ℕ // A.Finite} ∧ ¬ EverySup ℕ ∧ EverySup (WithTop ℕ) ∧
      EverySup (Set.Icc (0 : ℝ) 1) ∧ ¬ EverySup ℝ) ∧
    (∀ F : Set (Set ℕ), IsLUB F (⋃₀ F)) ∧
    ((∀ S : Set ℕ, S.Nonempty → BddAbove S →
        ∃ m, IsGreatest S m ∧ IsLUB ((↑) '' S : Set (WithTop ℕ)) (m : WithTop ℕ)) ∧
      IsLUB (∅ : Set (WithTop ℕ)) ((0 : ℕ) : WithTop ℕ) ∧
      (∀ S : Set (WithTop ℕ), S.Nonempty →
        (¬ ∃ T : Set ℕ, BddAbove T ∧ S = (↑) '' T) → IsLUB S ⊤)) ∧
    (IsLUB (∅ : Set (Set.Icc (0 : ℝ) 1)) ⟨0, by simp⟩ ∧
      ∀ S : Set (Set.Icc (0 : ℝ) 1), S.Nonempty →
        ∃ u, IsLUB S u ∧ IsLUB ((↑) '' S : Set ℝ) (u : ℝ)) ∧
    (¬ BddAbove (Set.range fun n : ℕ =>
        (⟨{n}, Set.finite_singleton n⟩ : {A : Set ℕ // A.Finite})) ∧
      ¬ BddAbove (Set.univ : Set ℕ) ∧ ¬ BddAbove (Set.univ : Set ℝ)) := by
  have n1 : ¬ BddAbove (Set.range fun n : ℕ =>
      (⟨{n}, Set.finite_singleton n⟩ : {A : Set ℕ // A.Finite})) := by
    rintro ⟨⟨A, hA⟩, h⟩
    refine Set.infinite_univ (hA.subset fun n _ => ?_)
    have := h (Set.mem_range_self n)
    exact Set.singleton_subset_iff.1 this
  have n2 : ¬ BddAbove (Set.univ : Set ℕ) := not_bddAbove_univ
  have n5 : ¬ BddAbove (Set.univ : Set ℝ) := not_bddAbove_univ
  have c4 : ∀ S : Set (Set.Icc (0 : ℝ) 1), S.Nonempty →
      ∃ u, IsLUB S u ∧ IsLUB ((↑) '' S : Set ℝ) (u : ℝ) := by
    rintro S ⟨x, hx⟩
    have hb : ∀ y ∈ ((↑) '' S : Set ℝ), y ≤ 1 := by
      rintro _ ⟨y, _, rfl⟩; exact y.2.2
    have hl := Real.isLUB_sSup (Set.Nonempty.image _ ⟨x, hx⟩) ⟨1, hb⟩
    refine ⟨⟨sSup ((↑) '' S : Set ℝ), x.2.1.trans (hl.1 ⟨x, hx, rfl⟩), hl.2 hb⟩, ⟨?_, ?_⟩, hl⟩
    · intro y hy; exact hl.1 ⟨y, hy, rfl⟩
    · intro v hv
      refine hl.2 ?_
      rintro _ ⟨y, hy, rfl⟩; exact hv hy
  have e4 : IsLUB (∅ : Set (Set.Icc (0 : ℝ) 1)) ⟨0, by simp⟩ :=
    ⟨by simp, fun v _ => v.2.1⟩
  have c3 : ∀ S : Set ℕ, S.Nonempty → BddAbove S →
      ∃ m, IsGreatest S m ∧ IsLUB ((↑) '' S : Set (WithTop ℕ)) (m : WithTop ℕ) := by
    intro S h1 h2
    have hm : IsGreatest S (sSup S) := ⟨Nat.sSup_mem h1 h2, fun _ h => le_csSup h2 h⟩
    refine ⟨_, hm, IsGreatest.isLUB ⟨⟨_, hm.1, rfl⟩, ?_⟩⟩
    rintro _ ⟨y, hy, rfl⟩
    exact WithTop.coe_le_coe.2 (hm.2 hy)
  have e3 : IsLUB (∅ : Set (WithTop ℕ)) ((0 : ℕ) : WithTop ℕ) := ⟨by simp, fun v _ => bot_le⟩
  have t3 : ∀ S : Set (WithTop ℕ), S.Nonempty →
      (¬ ∃ T : Set ℕ, BddAbove T ∧ S = (↑) '' T) → IsLUB S ⊤ := by
    intro S _ h
    refine ⟨fun _ _ => le_top, fun v hv => ?_⟩
    induction v with
    | top => exact le_rfl
    | coe k =>
      refine absurd ⟨{n : ℕ | (n : WithTop ℕ) ∈ S}, ⟨k, fun n hn => WithTop.coe_le_coe.1 (hv hn)⟩,
        ?_⟩ h
      ext x
      constructor
      · intro hx
        obtain ⟨n, rfl, _⟩ := WithTop.le_coe_iff.1 (hv hx)
        exact ⟨n, hx, rfl⟩
      · rintro ⟨n, hn, rfl⟩; exact hn
  have u0 : ∀ F : Set (Set ℕ), IsLUB F (⋃₀ F) := fun F => isLUB_sSup F
  refine ⟨⟨fun F => ⟨_, u0 F⟩, fun h => n1 ((h _).elim fun u hu => ⟨u, hu.1⟩),
    fun h => n2 ((h _).elim fun u hu => ⟨u, hu.1⟩), fun S => ?_, fun S => ?_,
    fun h => n5 ((h _).elim fun u hu => ⟨u, hu.1⟩)⟩, u0, ⟨c3, e3, t3⟩, ⟨e4, c4⟩, n1, n2, n5⟩
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨_, e3⟩
    · by_cases h : ∃ T : Set ℕ, BddAbove T ∧ S = (↑) '' T
      · obtain ⟨T, hT, rfl⟩ := h
        obtain ⟨m, _, hm⟩ := c3 T (Set.image_nonempty.1 hS) hT
        exact ⟨_, hm⟩
      · exact ⟨_, t3 S hS h⟩
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨_, e4⟩
    · obtain ⟨u, hu, _⟩ := c4 S hS
      exact ⟨u, hu⟩

/-- The set `X` of the drill. -/
def X : Set ℕ := {1, 2, 3, 4}

/-- `A` is the smallest subset of `X` that contains all members of the family `F`. -/
def IsFamilySup (F : Set (Set ℕ)) (A : Set ℕ) : Prop :=
  (A ⊆ X ∧ ∀ B ∈ F, B ⊆ A) ∧ ∀ C ⊆ X, (∀ B ∈ F, B ⊆ C) → A ⊆ C

/-- `A` is the largest subset of `X` that lies in all members of the family `F`. -/
def IsFamilyInf (F : Set (Set ℕ)) (A : Set ℕ) : Prop :=
  (A ⊆ X ∧ ∀ B ∈ F, A ⊆ B) ∧ ∀ C ⊆ X, (∀ B ∈ F, C ⊆ B) → C ⊆ A

/-- Drill `dev.grp.order.complete-lattice.wall-of-lamps/with-nothing-and-with-two`. In each row there
is exactly one such subset of `X`: `∅`, `X`, `{2, 3}` and `X`, with `0`, `4`, `2` and `4` elements. Every
subset contains all members of the empty family and lies in all of them. For the two sets the infimum
is the intersection and the supremum the union. -/
theorem with_nothing_and_with_two :
    ((∀ A, IsFamilySup ∅ A ↔ A = ∅) ∧ (∀ A, IsFamilyInf ∅ A ↔ A = X) ∧
      (∀ A, IsFamilyInf {{1, 2, 3}, {2, 3, 4}} A ↔ A = {2, 3}) ∧
      (∀ A, IsFamilySup {{1, 2, 3}, {2, 3, 4}} A ↔ A = X)) ∧
    ((∅ : Set ℕ).ncard = 0 ∧ X.ncard = 4 ∧ ({2, 3} : Set ℕ).ncard = 2) ∧
    (∀ C : Set ℕ, (∀ B ∈ (∅ : Set (Set ℕ)), B ⊆ C) ∧ ∀ B ∈ (∅ : Set (Set ℕ)), C ⊆ B) ∧
    (({1, 2, 3} : Set ℕ) ⊆ X ∧ ({2, 3, 4} : Set ℕ) ⊆ X ∧
      ({1, 2, 3} ∩ {2, 3, 4} : Set ℕ) = {2, 3} ∧ ({1, 2, 3} ∪ {2, 3, 4} : Set ℕ) = X) := by
  have us : ∀ {F A B}, IsFamilySup F A → IsFamilySup F B → A = B := fun h k =>
    (h.2 _ k.1.1 k.1.2).antisymm (k.2 _ h.1.1 h.1.2)
  have ui : ∀ {F A B}, IsFamilyInf F A → IsFamilyInf F B → A = B := fun h k =>
    (k.2 _ h.1.1 h.1.2).antisymm (h.2 _ k.1.1 k.1.2)
  have x1 : ({1, 2, 3} : Set ℕ) ⊆ X := by simp [X, Set.insert_subset_iff]
  have x2 : ({2, 3, 4} : Set ℕ) ⊆ X := by simp [X]
  have e1 : ({1, 2, 3} ∩ {2, 3, 4} : Set ℕ) = {2, 3} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  have e2 : ({1, 2, 3} ∪ {2, 3, 4} : Set ℕ) = X := by
    ext x; simp only [X, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  have a : IsFamilySup ∅ ∅ := ⟨by simp, by simp⟩
  have b : IsFamilyInf ∅ X := ⟨by simp, fun C h _ => h⟩
  have c' : IsFamilyInf {{1, 2, 3}, {2, 3, 4}} ({1, 2, 3} ∩ {2, 3, 4}) := by
    refine ⟨⟨Set.inter_subset_left.trans x1, ?_⟩, fun C _ h => Set.subset_inter
      (h _ (Set.mem_insert _ _)) (h _ (Set.mem_insert_of_mem _ rfl))⟩
    rintro B (rfl | rfl)
    exacts [Set.inter_subset_left, Set.inter_subset_right]
  have c : IsFamilyInf {{1, 2, 3}, {2, 3, 4}} {2, 3} := by rwa [e1] at c'
  have d : IsFamilySup {{1, 2, 3}, {2, 3, 4}} X := by
    refine ⟨⟨subset_rfl, ?_⟩, fun C _ h => e2 ▸ Set.union_subset
      (h _ (Set.mem_insert _ _)) (h _ (Set.mem_insert_of_mem _ rfl))⟩
    rintro B (rfl | rfl)
    exacts [x1, x2]
  refine ⟨⟨fun A => ⟨fun h => us h a, fun h => h ▸ a⟩, fun A => ⟨fun h => ui h b, fun h => h ▸ b⟩,
    fun A => ⟨fun h => ui h c, fun h => h ▸ c⟩, fun A => ⟨fun h => us h d, fun h => h ▸ d⟩⟩,
    ⟨Set.ncard_empty _, ?_, Set.ncard_pair (by norm_num)⟩, by simp, x1, x2, e1, e2⟩
  rw [show X = (({1, 2, 3, 4} : Finset ℕ) : Set ℕ) by simp [X], Set.ncard_coe_finset]
  rfl

end Arche.Drills.Items.WallOfLamps
