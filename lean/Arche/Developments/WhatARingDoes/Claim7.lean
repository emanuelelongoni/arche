import Arche.Lessons.First.W6Modules.Plane

set_option autoImplicit false

namespace Arche.Developments.WhatARingDoes.Claim7

/-!
Certificate for the claim `m7` of `dev.mod.first.action.what-a-ring-does`, stated in the section
"What the ring sees", with its table.

The group `ℤ²` is `Col = Fin 2 → ℤ`, and the pair `(x, y)` is `![x, y]`. `act m r a` is the product `ra`
for the module structure `m`, and `IsSub m S` says that the set `S` is a submodule for `m`. The four
structures on `ℤ²` are those of `mod.first.eg-plane`: `usual Col` for `ℤ`, `gauss` for `ℤ[i]` with the
quarter turn for `i`, `pairs` for `ℤ × ℤ`, and `columns ℤ` for `M₂(ℤ)`.
-/

open Arche.Lessons.First.W6Modules.Action Arche.Lessons.First.W6Modules.Numbers
  Arche.Lessons.First.W6Modules.Plane

/-- The quarter turn `T(x, y) = (-y, x)`. -/
def T (v : Col) : Col := ![-v 1, v 0]

/-- `E`, the set of all `(x, y)` in which `x` and `y` are even. `L`, `D` and `C` are `axis`,
`diagonal` and `evenSum`. -/
def bothEven : AddSubgroup Col where
  carrier := {v | Even (v 0) ∧ Even (v 1)}
  zero_mem' := ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
  add_mem' hv hw := ⟨hv.1.add hw.1, hv.2.add hw.2⟩
  neg_mem' hv := ⟨hv.1.neg, hv.2.neg⟩

/-- A submodule is a set that contains `0` and is closed under sums and under all scalars. -/
theorem isSub_iff_closed {R A : Type*} [Ring R] [AddCommGroup A] (m : Module R A) (S : Set A) :
    IsSub m S ↔ (0 : A) ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) ∧ ∀ r, ∀ a ∈ S, act m r a ∈ S := by
  let _ := m
  constructor
  · rintro ⟨N, rfl⟩
    exact ⟨N.zero_mem, fun a ha b hb => N.add_mem ha hb, fun r a ha => N.smul_mem r ha⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨{ carrier := S
             zero_mem' := h0
             add_mem' := fun {a b} ha hb => h1 a ha b hb
             smul_mem' := fun r a ha => h2 r a ha }, rfl⟩

/-- Such a set contains the negatives of its elements, because `-a = (-1)a`. -/
theorem neg_mem_of_closed {R A : Type*} [Ring R] [AddCommGroup A] (m : Module R A) (S : Set A)
    (h : IsSub m S) (a : A) (ha : a ∈ S) : -a ∈ S := by
  have h1 := ((isSub_iff_closed m S).1 h).2.2 (-1) a ha
  have h2 : act m (-1) a = -a := by
    have := act_intCast m (-1) a
    rwa [Int.cast_neg, Int.cast_one, neg_one_zsmul] at this
  rwa [h2] at h1

theorem mat_bothEven : IsSub (columns ℤ) (bothEven : Set Col) := by
  rw [isSub_iff]
  rintro r v ⟨h0, h1⟩
  rw [Matrix.eta_fin_two r, act_mat]
  exact ⟨(h0.mul_left _).add (h1.mul_left _), (h0.mul_left _).add (h1.mul_left _)⟩

theorem gauss_diagonal : ¬ IsSub gauss (diagonal : Set Col) := fun h => by
  have h1 : (-1 : ℤ) = 1 := (gauss_sub diagonal).1 h ![1, 1] rfl
  exact absurd h1 (by decide)

theorem pairs_even : ¬ IsSub pairs (evenSum : Set Col) := fun h => by
  have h1 : Even (1 * 1 + 0 * 1 : ℤ) := (isSub_iff pairs evenSum).1 h (1, 0) ![1, 1] ⟨1, rfl⟩
  revert h1; decide

/-- The claim `m7`. -/
theorem certificate :
    -- the four sets; that they are subgroups is part of their type
    ((∀ v : Col, v ∈ axis ↔ ∃ x, v = ![x, 0]) ∧ (∀ v : Col, v ∈ diagonal ↔ ∃ x, v = ![x, x]) ∧
      (∀ x y : ℤ, ![x, y] ∈ evenSum ↔ Even (x + y)) ∧
      (∀ x y : ℤ, ![x, y] ∈ bothEven ↔ Even x ∧ Even y)) ∧
    -- `T` maps `C` and `E` into themselves, and not `L` and `D`
    ((∀ x y : ℤ, T ![x, y] = ![-y, x]) ∧
      ¬ Set.MapsTo T axis axis ∧ ¬ Set.MapsTo T diagonal diagonal ∧
      Set.MapsTo T evenSum evenSum ∧ Set.MapsTo T bothEven bothEven) ∧
    -- the four actions
    ((∀ n v, act (usual Col) n v = n • v) ∧
      (∀ a b v, act gauss ⟨a, b⟩ v = a • v + b • T v) ∧
      (∀ a b x y : ℤ, act pairs (a, b) ![x, y] = ![a * x, b * y]) ∧
      (∀ r v, act (columns ℤ) r v = r.mulVec v)) ∧
    -- the table: the column of the integers, in which every subgroup is a submodule
    ((IsSub (usual Col) (axis : Set Col) ∧ IsSub (usual Col) (diagonal : Set Col) ∧
        IsSub (usual Col) (evenSum : Set Col) ∧ IsSub (usual Col) (bothEven : Set Col)) ∧
      -- the Gaussian integers
      (¬ IsSub gauss (axis : Set Col) ∧ ¬ IsSub gauss (diagonal : Set Col) ∧
        IsSub gauss (evenSum : Set Col) ∧ IsSub gauss (bothEven : Set Col)) ∧
      -- the pairs
      (IsSub pairs (axis : Set Col) ∧ ¬ IsSub pairs (diagonal : Set Col) ∧
        ¬ IsSub pairs (evenSum : Set Col) ∧ IsSub pairs (bothEven : Set Col)) ∧
      -- the matrices
      (¬ IsSub (columns ℤ) (axis : Set Col) ∧ ¬ IsSub (columns ℤ) (diagonal : Set Col) ∧
        ¬ IsSub (columns ℤ) (evenSum : Set Col) ∧ IsSub (columns ℤ) (bothEven : Set Col))) ∧
    -- in every module, over every ring: a set that contains `0` and is closed under sums and scalars is
    -- a submodule, and contains the negatives of its elements
    (∀ (R A : Type*) [Ring R] [AddCommGroup A] (m : Module R A) (S : Set A),
      (0 : A) ∈ S → (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) → (∀ r, ∀ a ∈ S, act m r a ∈ S) →
        IsSub m S ∧ ∀ a ∈ S, -a ∈ S) ∧
    -- an additive map between `ℤ[i]`-modules is linear iff it commutes with `i`
    (∀ (A B : Type*) [AddCommGroup A] [AddCommGroup B] (mA : Module GaussianInt A)
      (mB : Module GaussianInt B) (f : A →+ B),
      (∀ z a, f (act mA z a) = act mB z (f a)) ↔
        ∀ a, f (act mA ⟨0, 1⟩ a) = act mB ⟨0, 1⟩ (f a)) := by
  have hint : ∀ H : AddSubgroup Col, IsSub (usual Col) (H : Set Col) := fun H =>
    (isSub_int _ _).2 ⟨H, rfl⟩
  have turn : ∀ H : AddSubgroup Col, IsSub gauss (H : Set Col) ↔ Set.MapsTo T H H := gauss_sub
  have gE := isSub_of_hom _ gauss gaussMat gauss_act _ mat_bothEven
  refine ⟨⟨fun v => ?_, fun v => ?_, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩,
    ⟨fun _ _ => rfl, fun h => gauss_axis ((turn _).2 h), fun h => gauss_diagonal ((turn _).2 h),
      (turn _).1 gauss_even, (turn _).1 gE⟩,
    ⟨fun _ _ => rfl, fun a b v => ?_, fun _ _ _ _ => rfl, fun _ _ => rfl⟩,
    ⟨⟨hint _, hint _, hint _, hint _⟩, ⟨gauss_axis, gauss_diagonal, gauss_even, gE⟩,
      ⟨pairs_axis, pairs_diagonal, pairs_even, isSub_of_hom _ pairs pairMat pair_act _ mat_bothEven⟩,
      ⟨mat_axis, fun h => pairs_diagonal (isSub_of_hom _ pairs pairMat pair_act _ h), mat_even,
        mat_bothEven⟩⟩,
    fun R A _ _ m S h0 h1 h2 => ?_, fun A B _ _ mA mB f => ⟨fun h a => h _ a, fun h z a => ?_⟩⟩
  · constructor
    · intro h
      exact ⟨v 0, by rw [← mem_axis.1 h, col_eta]⟩
    · rintro ⟨x, rfl⟩; exact rfl
  · constructor
    · intro h
      refine ⟨v 0, ?_⟩
      conv_lhs => rw [← col_eta v, ← mem_diagonal.1 h]
    · rintro ⟨x, rfl⟩; exact rfl
  · rw [act_gaussCol]
    ext i; fin_cases i <;> simp [T] <;> ring
  · have h := (isSub_iff_closed m S).2 ⟨h0, h1, h2⟩
    exact ⟨h, neg_mem_of_closed m S h⟩
  · rw [act_gauss mA, act_gauss mB, map_add, map_zsmul, map_zsmul]
    exact congrArg (fun b => z.re • f a + z.im • b) (h a)

end Arche.Developments.WhatARingDoes.Claim7
