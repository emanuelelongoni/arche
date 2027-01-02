import Arche.Lessons.Next.N1Near.RankIdempotents
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.LocalProperties.Basic

/-!
# Rank zero, one and two in one matrix

Certificate for `x.ring.near.rank-modulo-thirty.solution`.
-/

open Polynomial Matrix
open Arche.Lessons.Next.N1Near.Idempotent Arche.Lessons.Next.N1Near.RankIdempotents

namespace Arche.Lessons.Next.N1Near.RankThirty

/-- The matrix of the problem. -/
def E : Matrix (Fin 2) (Fin 2) (ZMod 30) := !![16, 10; 0, 6]

/-- The matrix modulo a divisor `d` of `30`. -/
abbrev modulo (d : ℕ) (h : d ∣ 30) : Matrix (Fin 2) (Fin 2) (ZMod d) := E.map (ZMod.castHom h (ZMod d))

/-- Step 1. -/
theorem square : E * E = E := by decide

/-- Step 1, the determinant of the triangular matrix. -/
theorem determinant : (1 + (X - 1 : (ZMod 30)[X]) • E.map C).det = C 6 * X ^ 2 + C 10 * X + C 15 := by
  have h30 : (30 : (ZMod 30)[X]) = 0 := by
    change C (30 : ZMod 30) = 0
    rw [show (30 : ZMod 30) = 0 by decide, C_0]
  have h16 : (C 16 : (ZMod 30)[X]) = 16 := rfl
  have h6 : (C 6 : (ZMod 30)[X]) = 6 := rfl
  have h10 : (C 10 : (ZMod 30)[X]) = 10 := rfl
  have h15 : (C 15 : (ZMod 30)[X]) = 15 := rfl
  have : (1 + (X - 1 : (ZMod 30)[X]) • E.map C).det =
      (1 + C 16 * (X - 1)) * (1 + C 6 * (X - 1)) := by
    rw [Matrix.det_fin_two]
    simp [E]
    ring
  rw [this, h16, h6, h10, h15]
  linear_combination (3 * X ^ 2 - 6 * X + 2) * h30

/-- Step 1: a coefficient that is not `0` modulo `p` tells the rank. -/
theorem read (p : ℕ) [Fact p.Prime] (h : p ∣ 30) (s : ℕ)
    (hs : ZMod.castHom h (ZMod p) ((C 6 * X ^ 2 + C 10 * X + C 15 : (ZMod 30)[X]).coeff s) ≠ 0) :
    (modulo p h).rank = s := by
  by_contra hne
  have := at_field (ZMod.castHom h (ZMod p)) square s
  rw [ite_eq_right (Ne.symm hne), phi, determinant] at this
  exact hs this

theorem rank_two : (modulo 2 (by norm_num)).rank = 0 := by
  have key : ZMod.castHom (by norm_num : 2 ∣ 30) (ZMod 2) 15 ≠ 0 := by decide
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply read
  have : (C 6 * X ^ 2 + C 10 * X + C 15 : (ZMod 30)[X]).coeff 0 = 15 := by simp
  rw [this]; exact key

theorem rank_three : (modulo 3 (by norm_num)).rank = 1 := by
  have key : ZMod.castHom (by norm_num : 3 ∣ 30) (ZMod 3) 10 ≠ 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply read
  have : (C 6 * X ^ 2 + C 10 * X + C 15 : (ZMod 30)[X]).coeff 1 = 10 := by
    simp [coeff_C]
  rw [this]; exact key

theorem rank_five : (modulo 5 (by norm_num)).rank = 2 := by
  have key : ZMod.castHom (by norm_num : 5 ∣ 30) (ZMod 5) 6 ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply read
  have : (C 6 * X ^ 2 + C 10 * X + C 15 : (ZMod 30)[X]).coeff 2 = 6 := by
    simp
  rw [this]; exact key

/-- Step 2: the image of a matrix of rank `r` over the field with `p` elements has `p ^ r`
elements. -/
theorem card_field (p : ℕ) [Fact p.Prime] (A : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Nat.card (Set.range fun v => A *ᵥ v) = p ^ A.rank := by
  have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := LinearMap.range A.mulVecLin)
  rw [Nat.card_zmod, A.finrank_range_mulVecLin] at h
  exact h

/-- Step 2: the remainders modulo `2`, `3` and `5`. -/
def remainders (v : Fin 2 → ZMod 30) : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 3) × (Fin 2 → ZMod 5) :=
  (ZMod.castHom (by norm_num) (ZMod 2) ∘ v, ZMod.castHom (by norm_num) (ZMod 3) ∘ v,
    ZMod.castHom (by norm_num) (ZMod 5) ∘ v)

/-- Step 2: the Chinese remainder theorem for the two coordinates. -/
theorem remainders_bijective : Function.Bijective remainders := by
  have inj : ∀ a b : ZMod 30, ZMod.castHom (by norm_num : 2 ∣ 30) (ZMod 2) a =
        ZMod.castHom (by norm_num) (ZMod 2) b →
      ZMod.castHom (by norm_num : 3 ∣ 30) (ZMod 3) a = ZMod.castHom (by norm_num) (ZMod 3) b →
      ZMod.castHom (by norm_num : 5 ∣ 30) (ZMod 5) a = ZMod.castHom (by norm_num) (ZMod 5) b →
      a = b := by decide
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun v w h => funext fun i => ?_, ?_⟩
  · exact inj _ _ (congrFun (congrArg Prod.fst h) i)
      (congrFun (congrArg (fun q => q.2.1) h) i) (congrFun (congrArg (fun q => q.2.2) h) i)
  · simp

/-- Step 2: the image is the product of the images modulo `2`, `3` and `5`. -/
theorem image_product : remainders '' (Set.range fun v => E *ᵥ v) =
    (Set.range fun v => modulo 2 (by norm_num) *ᵥ v) ×ˢ
      (Set.range fun v => modulo 3 (by norm_num) *ᵥ v) ×ˢ
        (Set.range fun v => modulo 5 (by norm_num) *ᵥ v) := by
  have commute (v : Fin 2 → ZMod 30) : remainders (E *ᵥ v) =
      (modulo 2 (by norm_num) *ᵥ (remainders v).1, modulo 3 (by norm_num) *ᵥ (remainders v).2.1,
        modulo 5 (by norm_num) *ᵥ (remainders v).2.2) :=
    Prod.ext (funext fun i => RingHom.map_mulVec _ E v i)
      (Prod.ext (funext fun i => RingHom.map_mulVec _ E v i)
        (funext fun i => RingHom.map_mulVec _ E v i))
  ext ⟨a, b, c⟩
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, h⟩
    change remainders (E *ᵥ v) = _ at h
    rw [commute] at h
    rw [← h]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
    obtain ⟨v, hv⟩ := remainders_bijective.2 (x, y, z)
    refine ⟨_, ⟨v, rfl⟩, ?_⟩
    change remainders (E *ᵥ v) = _
    rw [commute, hv]
    exact Prod.ext hx (Prod.ext hy hz)

/-- Step 2. -/
theorem card_image : Nat.card (Set.range fun v => E *ᵥ v) = 75 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [← Nat.card_image_of_injective remainders_bijective.1, image_product,
    Nat.card_congr (Equiv.Set.prod _ _), Nat.card_prod, Nat.card_congr (Equiv.Set.prod _ _),
    Nat.card_prod, card_field, card_field, card_field, rank_two, rank_three, rank_five]
  norm_num

/-- Step 3: an idempotent matrix with the rank `0` at every prime ideal is `0`. -/
theorem zero {R : Type*} [CommRing R] {n : ℕ} (F : Matrix (Fin n) (Fin n) R) (hF : F * F = F)
    (h : ∀ (P : Ideal R) [P.IsPrime], (F.map (algebraMap R P.ResidueField)).rank = 0) : F = 0 := by
  ext i j
  refine eq_zero_of_localization _ fun P hP => ?_
  have := hP.isPrime
  obtain ⟨f, hf, ⟨W, W', h1, -, hW⟩, -⟩ := idempotent.{_, 0, 0}.1 R n F hF P
  -- `F = 0` over `R_f`
  have hz : F.map (algebraMap R (Localization.Away f)) = 0 := by
    have hd : W' * F.map (algebraMap R (Localization.Away f)) * W = 0 := by
      rw [hW, h P]; ext; simp [Matrix.diagonal_apply]
    calc F.map (algebraMap R (Localization.Away f))
        = (W * W') * F.map (algebraMap R (Localization.Away f)) * (W * W') := by
          rw [h1, Matrix.one_mul, Matrix.mul_one]
      _ = W * (W' * F.map (algebraMap R (Localization.Away f)) * W) * W' := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hd, Matrix.mul_zero, Matrix.zero_mul]
  -- so `F = 0` over `R_P`
  have hij : algebraMap R (Localization.Away f) (F i j) = 0 := congrFun (congrFun hz i) j
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) _ _).1 hij
  exact (IsLocalization.map_eq_zero_iff P.primeCompl _ _).2
    ⟨⟨f ^ m, fun hP' => hf (this.mem_of_pow_mem m hP')⟩, hm⟩

/-- Step 3: the prime ideals of `ℤ/4`. -/
theorem prime_four (P : Ideal (ZMod 4)) [hP : P.IsPrime] : (2 : ZMod 4) ∈ P := by
  have : (2 : ZMod 4) * 2 ∈ P := by
    rw [show (2 : ZMod 4) * 2 = 0 by decide]; exact P.zero_mem
  exact (hP.mem_or_mem this).elim id id

theorem unique_four : ∃! P : Ideal (ZMod 4), P.IsPrime := by
  have : Nontrivial (ZMod 4) := ⟨0, 1, by decide⟩
  have eq (P : Ideal (ZMod 4)) [hP : P.IsPrime] : P = Ideal.span {2} := by
    refine le_antisymm (fun x hx => ?_) ((Ideal.span_singleton_le_iff_mem _).2 (prime_four P))
    have cases : ∀ x : ZMod 4, x * x = 1 ∨ ∃ c, x = 2 * c := by decide
    rcases cases x with h | ⟨c, hc⟩
    · exact absurd ((Ideal.eq_top_iff_one _).2 (h ▸ P.mul_mem_left x hx)) hP.ne_top
    · exact Ideal.mem_span_singleton.2 ⟨c, hc⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (ZMod 4)
  have := hm.isPrime
  exact ⟨m, this, fun Q hQ => (eq Q).trans (eq m).symm⟩

/-- `x.ring.near.rank-modulo-thirty.solution`. -/
theorem rank_modulo_thirty :
    ((!![16, 10; 0, 6] * !![16, 10; 0, 6] : Matrix (Fin 2) (Fin 2) (ZMod 30)) = !![16, 10; 0, 6] ∧
      (1 + (X - 1 : (ZMod 30)[X]) •
        (!![16, 10; 0, 6] : Matrix (Fin 2) (Fin 2) (ZMod 30)).map C).det =
          C 6 * X ^ 2 + C 10 * X + C 15 ∧
      ((!![16, 10; 0, 6] : Matrix (Fin 2) (Fin 2) (ZMod 30)).map
        (ZMod.castHom (by norm_num) (ZMod 2))).rank = 0 ∧
      ((!![16, 10; 0, 6] : Matrix (Fin 2) (Fin 2) (ZMod 30)).map
        (ZMod.castHom (by norm_num) (ZMod 3))).rank = 1 ∧
      ((!![16, 10; 0, 6] : Matrix (Fin 2) (Fin 2) (ZMod 30)).map
        (ZMod.castHom (by norm_num) (ZMod 5))).rank = 2) ∧
    Nat.card (Set.range fun v : Fin 2 → ZMod 30 =>
      (!![16, 10; 0, 6] : Matrix (Fin 2) (Fin 2) (ZMod 30)) *ᵥ v) = 75 ∧
    (∀ (R : Type*) [CommRing R] (n : ℕ) (F : Matrix (Fin n) (Fin n) R), F * F = F →
      (∀ (P : Ideal R) [P.IsPrime], (F.map (algebraMap R P.ResidueField)).rank = 0) → F = 0) ∧
    ((∃! P : Ideal (ZMod 4), P.IsPrime) ∧
      (∀ (P : Ideal (ZMod 4)) [P.IsPrime], ((!![2] : Matrix (Fin 1) (Fin 1) (ZMod 4)).map
        (algebraMap _ P.ResidueField)).rank = 0) ∧
      (!![2] : Matrix (Fin 1) (Fin 1) (ZMod 4)) ≠ 0) := by
  refine ⟨⟨square, determinant, rank_two, rank_three, rank_five⟩, card_image,
    fun R _ n F hF h => zero F hF h, unique_four, fun P _ => ?_, by decide⟩
  have : (!![2] : Matrix (Fin 1) (Fin 1) (ZMod 4)).map (algebraMap _ P.ResidueField) = 0 := by
    ext i j
    fin_cases i; fin_cases j
    exact Ideal.algebraMap_residueField_eq_zero.2 (prime_four P)
  rw [this, Matrix.rank_zero]

end Arche.Lessons.Next.N1Near.RankThirty
