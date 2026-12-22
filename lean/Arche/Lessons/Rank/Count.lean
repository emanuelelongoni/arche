/-
The independent-list induction adapts Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
to all list lengths, including lengths above the dimension.
Copyright (c) 2024 Thomas Lanard. All rights reserved.
Released under Apache 2.0 license.
Authors: Chris Birkbeck, Inna Capdeboscq, Johan Commelin, Thomas Lanard, Peiran Wu
-/
import Mathlib

namespace Arche.Lessons.Rank.Count
open Matrix Module LinearMap
variable (K : Type*) [Field K] [Fintype K]
local notation "q" => Fintype.card K
local notation "Vec" d => Fin d → K

-- Step 1. The last choice is outside the span of the initial segment.
attribute [local instance] Fintype.ofFinite in
private theorem lists (W : Type*) [AddCommGroup W] [Module K W] [Finite W]
    (r : ℕ) :
    Nat.card {s : Fin r → W // LinearIndependent K s} =
      ∏ i : Fin r, (q ^ finrank K W - q ^ i.val) := by
  classical
  rw [Nat.card_eq_fintype_card]
  induction r with
  | zero =>
    have : Unique {s : Fin 0 → W // (⊤ : Submodule K (Fin 0 →₀ K)) = ⊥} :=
      uniqueOfSubsingleton ⟨0, Subsingleton.elim ..⟩
    simp_rw [linearIndependent_iff_ker, Finsupp.linearCombination_fin_zero, ker_zero,
      Finset.univ_eq_empty, Finset.prod_empty, Fintype.card_unique]
  | succ r ih =>
    have choices (s : {s : Fin r → W // LinearIndependent K s}) :
        Fintype.card ((Submodule.span K (Set.range s.val))ᶜ : Set W) =
          q ^ finrank K W - q ^ r := by
      rw [Fintype.card_compl_set, Module.card_eq_pow_finrank (K := K)
        (V := ((Submodule.span K (Set.range s.val)) : Set W))]
      simp only [SetLike.coe_sort_coe, finrank_span_eq_card s.property, Fintype.card_fin]
      rw [Module.card_eq_pow_finrank (K := K)]
    rw [Fintype.card_congr (equiv_linearIndependent r), Fintype.card_sigma,
      Finset.sum_congr rfl (fun s _ => choices s), Finset.sum_const, Finset.card_univ,
      smul_eq_mul, ih, Fin.prod_univ_castSucc]
    rfl

private abbrev planes (m r : ℕ) := {U : Submodule K (Vec m) // finrank K U = r}
private abbrev maps (m n r : ℕ) := {f : (Vec n) →ₗ[K] (Vec m) // finrank K (range f) = r}
private abbrev onto (m n : ℕ) (U : Submodule K (Vec m)) :=
  {f : (Vec n) →ₗ[K] U // Function.Surjective f}

omit [Fintype K] in
private theorem asMaps (m n r : ℕ) :
    Nat.card {A : Matrix (Fin m) (Fin n) K // A.rank = r} = Nat.card (maps K m n r) := by
  apply Nat.card_congr
  exact Equiv.subtypeEquiv Matrix.toLin'.toEquiv fun A => by
    change A.rank = r ↔ finrank K (range A.mulVecLin) = r
    rw [finrank_range_mulVecLin]

-- Partition by image. With n = r these fibers are the ordered bases of U.
private theorem partitionByImage (m n r c : ℕ)
    (hc : ∀ U : planes K m r, Nat.card (onto K m n U.val) = c) :
    Nat.card (maps K m n r) = Nat.card (planes K m r) * c := by
  classical
  let image : maps K m n r → planes K m r := fun f => ⟨range f.val, f.property⟩
  have fiber (U : planes K m r) : Nat.card {f // image f = U} = c := by
    rw [← hc U]
    let embed : onto K m n U.val → {f // image f = U} := fun g =>
      have eq : range (U.val.subtype.comp g.val) = U.val := by
        rw [range_comp_of_range_eq_top _ (range_eq_top.mpr g.property), Submodule.range_subtype]
      ⟨⟨_, eq.symm ▸ U.property⟩, Subtype.ext eq⟩
    symm
    apply Nat.card_congr
    apply Equiv.ofBijective embed
    constructor
    · intro a b h
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      exact Subtype.ext (congrArg (fun t => t.val.val x) h)
    · rintro ⟨f, hf⟩
      have eq : range f.val = U.val := congrArg Subtype.val hf
      let g := f.val.codRestrict U.val fun x => eq ▸ mem_range_self f.val x
      have sur : Function.Surjective g := by
        intro y
        have hy : y.val ∈ range f.val := eq.symm ▸ y.property
        obtain ⟨x,hx⟩ := hy
        exact ⟨x, Subtype.ext hx⟩
      exact ⟨⟨g,sur⟩, Subtype.ext (Subtype.ext rfl)⟩
  let _ : Finite ((Vec n) →ₗ[K] (Vec m)) := Finite.of_injective _ Matrix.toLin'.symm.injective
  let _ := Fintype.ofFinite (planes K m r)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv image), Nat.card_sigma,
    Finset.sum_congr rfl (fun U _ => fiber U), Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Nat.card_eq_fintype_card]

omit [Fintype K] in
private theorem coordinates (m n r : ℕ) (U : planes K m r) :
    Nat.card (onto K m n U.val) =
      Nat.card {A : Matrix (Fin r) (Fin n) K // A.rank = r} := by
  let e := LinearEquiv.ofFinrankEq (R := K) U.val (Vec r) (by simp [U.property])
  let a : ((Vec n) →ₗ[K] U.val) ≃ₗ[K] ((Vec n) →ₗ[K] (Vec r)) := (LinearEquiv.refl K (Vec n)).arrowCongr e
  symm
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Matrix.toLin'.toEquiv.trans a.symm.toEquiv)
  intro A
  change A.rank = r ↔ Function.Surjective (e.symm ∘ A.mulVec)
  have iff : Function.Surjective A.mulVec ↔ A.rank = r := by
    rw [mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
  rw [← iff]
  exact ⟨fun h => e.symm.surjective.comp h, fun h y => by
    obtain ⟨x,hx⟩ := h (e.symm y)
    exact ⟨x,e.symm.injective hx⟩⟩

private theorem frames (m r : ℕ) :
    Nat.card (maps K m r r) = ∏ i : Fin r, (q ^ m - q ^ i.val) := by
  rw [← asMaps]
  have h := lists K (Vec m) r
  rw [Module.finrank_pi, Fintype.card_fin] at h
  rw [← h]
  apply Nat.card_congr
  apply Equiv.subtypeEquiv ((Matrix.transposeAddEquiv _ _ K).toEquiv.trans Matrix.of.symm)
  intro A
  change A.rank = r ↔ LinearIndependent K A.col
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, finrank_span_range_col,
    Fintype.card_fin, eq_comm]

-- Step 2. Count the frames once in the ambient space and once in each image.
private theorem images (m r : ℕ) :
    (Nat.card (planes K m r) : ℚ) =
      (∏ i : Fin r, ((q ^ m - q ^ i.val : ℕ) : ℚ)) /
      (∏ i : Fin r, ((q ^ r - q ^ i.val : ℕ) : ℚ)) := by
  have pos : 1 < q := Fintype.one_lt_card
  have nz : (∏ i : Fin r, ((q ^ r - q ^ i.val : ℕ) : ℚ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact_mod_cast (Nat.sub_pos_of_lt (pow_lt_pow_right₀ pos i.isLt)).ne'
  apply (eq_div_iff nz).mpr
  have h := partitionByImage K m r r (∏ i : Fin r, (q ^ r - q ^ i.val))
    (fun U => by rw [coordinates, asMaps, frames])
  rw [frames] at h
  exact_mod_cast h.symm

-- Step 3. Coordinates in U turn surjections into matrices with independent rows.
private theorem surjections (m n r : ℕ) (U : planes K m r) :
    Nat.card (onto K m n U.val) = ∏ i : Fin r, (q ^ n - q ^ i.val) := by
  rw [coordinates]
  have h := lists K (Vec n) r
  rw [Module.finrank_pi, Fintype.card_fin] at h
  rw [← h]
  apply Nat.card_congr
  apply Equiv.subtypeEquiv Matrix.of.symm
  intro A
  change A.rank = r ↔ LinearIndependent K A.row
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, finrank_span_range_row,
    Fintype.card_fin, eq_comm]

/-- lin.rank.count.proof. The quotient is taken in the rationals. -/
theorem count (m n r : ℕ) (hr : r ≤ min m n) :
    (Nat.card {A : Matrix (Fin m) (Fin n) K // A.rank = r} : ℚ) =
      ∏ i : Fin r, (((q : ℚ)^m - q^i.val) * ((q : ℚ)^n - q^i.val) /
        ((q : ℚ)^r - q^i.val)) := by
  -- Step 4. Multiply the number of images by the common fiber size.
  rw [asMaps, partitionByImage K m n r _ (surjections K m n r), Nat.cast_mul,
    images, Nat.cast_prod, div_mul_eq_mul_div, ← Finset.prod_mul_distrib,
    ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have one : 1 ≤ q := Fintype.card_pos
  have h (d : ℕ) (hd : r ≤ d) : q^i.val ≤ q^d := pow_le_pow_right₀ one (i.isLt.le.trans hd)
  rw [Nat.cast_sub (h m (le_min_iff.mp hr).1), Nat.cast_sub (h n (le_min_iff.mp hr).2),
    Nat.cast_sub (h r le_rfl)]
  push_cast
  rfl

/-- lin.rank.count.proof, numerical illustration in lin.rank.count. -/
theorem binary :
    let N := fun r => Nat.card {A : Matrix (Fin 2) (Fin 2) (ZMod 2) // A.rank = r}
    N 0 = 1 ∧ N 1 = 9 ∧ N 2 = 6 ∧ N 0 + N 1 + N 2 = 2^4 := by
  intro N
  have a := count (ZMod 2) 2 2 0 (by decide)
  have b := count (ZMod 2) 2 2 1 (by decide)
  have c := count (ZMod 2) 2 2 2 (by decide)
  norm_num [ZMod.card, Fin.prod_univ_two] at a b c
  have ha : N 0 = 1 := by simp only [N, Nat.card_eq_fintype_card]; exact_mod_cast a
  have hb : N 1 = 9 := by simp only [N, Nat.card_eq_fintype_card]; exact_mod_cast b
  have hc : N 2 = 6 := by simp only [N, Nat.card_eq_fintype_card]; exact_mod_cast c
  exact ⟨ha,hb,hc,by rw [ha,hb,hc]; decide⟩

end Arche.Lessons.Rank.Count
