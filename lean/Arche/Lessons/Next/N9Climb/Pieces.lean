import Arche.Lessons.Next.N9Climb.PrimesBelow
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# A plane and a line, three axes, three points

Certificate for `x.ring.climb.pieces.solution`.  The minimal prime ideals are found with Step 2 of
the proof of `ring.climb.primes-below`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Climb.Pieces

open PrimesBelow

section axes

open MvPolynomial

variable (K : Type*) [Field K]

/-- The ideal of `K[x, y, z]` that the variables with places in `s` generate. -/
noncomputable def V (s : Set (Fin 3)) : Ideal (MvPolynomial (Fin 3) K) := Ideal.span (X '' s)

open Classical in
/-- The variables in `s` go to `0`, the others stay. -/
noncomputable def kill (s : Set (Fin 3)) :
    MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial {i // i ∉ s} K :=
  aeval fun i => if h : i ∈ s then 0 else X ⟨i, h⟩

theorem kill_surjective (s : Set (Fin 3)) : Function.Surjective (kill K s) := by
  intro f
  refine ⟨rename Subtype.val f, ?_⟩
  induction f using MvPolynomial.induction_on with
  | C c => simp [kill]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, hf, rename_X]
    simp [kill, i.2]

theorem kill_ker (s : Set (Fin 3)) : RingHom.ker (kill K s).toRingHom = V K s := by
  refine le_antisymm (fun f hf => ?_) (Ideal.span_le.mpr ?_)
  · have key : ∀ f, f - rename Subtype.val (kill K s f) ∈ V K s := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C c => simp [kill]
      | add f g hf hg =>
        rw [map_add, map_add, add_sub_add_comm]
        exact (V K s).add_mem hf hg
      | mul_X f i hf =>
        by_cases hi : i ∈ s
        · have h0 : kill K s (X i) = 0 := by simp [kill, hi]
          rw [map_mul, h0, mul_zero, map_zero, sub_zero]
          exact (V K s).mul_mem_left _ (Ideal.subset_span ⟨i, hi, rfl⟩)
        · have h0 : kill K s (X i) = X ⟨i, hi⟩ := by simp [kill, hi]
          rw [map_mul, h0, map_mul, rename_X, ← sub_mul]
          exact (V K s).mul_mem_right _ hf
    have h0 : kill K s f = 0 := hf
    have := key f
    rwa [h0, map_zero, sub_zero] at this
  · rintro _ ⟨i, hi, rfl⟩
    change kill K s (X i) = 0
    simp [kill, hi]

/-- The quotient by these variables is the polynomial ring in the others. -/
theorem quotient_poly (s : Set (Fin 3)) :
    Nonempty ((MvPolynomial (Fin 3) K ⧸ V K s) ≃+* MvPolynomial {i // i ∉ s} K) :=
  ⟨(Ideal.quotEquivOfEq (kill_ker K s).symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := (kill K s).toRingHom) (kill_surjective K s))⟩

/-- So the ideal is prime. -/
theorem V_prime (s : Set (Fin 3)) : (V K s).IsPrime := by
  obtain ⟨e⟩ := quotient_poly K s
  exact (Ideal.Quotient.isDomain_iff_prime _).mp e.toMulEquiv.isDomain

theorem X_mem_iff (s : Set (Fin 3)) (i : Fin 3) :
    (X i : MvPolynomial (Fin 3) K) ∈ V K s ↔ i ∈ s := by
  refine ⟨fun h => ?_, fun h => Ideal.subset_span ⟨i, h, rfl⟩⟩
  by_contra hi
  rw [← kill_ker] at h
  have h : kill K s (X i) = 0 := h
  exact X_ne_zero (R := K) (⟨i, hi⟩ : {i // i ∉ s}) (by simp [kill, hi] at h)

/-- One such ideal contains another only if it has all its variables. -/
theorem V_le_iff (s t : Set (Fin 3)) : V K s ≤ V K t ↔ s ⊆ t :=
  ⟨fun h i hi => (X_mem_iff K t i).mp (h ((X_mem_iff K s i).mpr hi)),
    fun h => Ideal.span_mono (Set.image_mono h)⟩

theorem V_one (i : Fin 3) : V K {i} = Ideal.span {X i} := by rw [V, Set.image_singleton]
theorem V_two (i j : Fin 3) : V K {i, j} = Ideal.span {X i, X j} := by rw [V, Set.image_pair]

/-- The ideal `(xy, xz)`. -/
noncomputable def Ia : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {X 0 * X 1, X 0 * X 2}

/-- The ideal `(xy, yz, zx)`. -/
noncomputable def Ib : Ideal (MvPolynomial (Fin 3) K) :=
  Ideal.span {X 0 * X 1, X 1 * X 2, X 2 * X 0}

/-- Step 1. `(x)(y, z) = (xy, xz)`. -/
theorem product_a : Ideal.span {X 0} * Ideal.span {X 1, X 2} = Ia K := by
  rw [Ideal.span_mul_span, Set.singleton_mul, Set.image_pair, Ia]

theorem below_a : Below (Ia K) ![V K {0}, V K {1, 2}] := by
  have h : V K {0} * V K {1, 2} = Ia K := by rw [V_one, V_two, product_a]
  refine ⟨fun i => ?_, by simp [Fin.prod_univ_two, h]⟩
  fin_cases i
  · exact ⟨V_prime K _, h ▸ Ideal.mul_le_left⟩
  · exact ⟨V_prime K _, h ▸ Ideal.mul_le_right⟩

theorem minimal_a : (Ia K).minimalPrimes = {Ideal.span {X 0}, Ideal.span {X 1, X 2}} := by
  rw [minimalPrimes_eq (below_a K), Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
    V_one, V_two, Set.union_empty, Set.singleton_union]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [V_le_iff, Set.subset_def]

/-- Step 2. Each product of one of `x, y`, one of `y, z` and one of `z, x` has two different
variables. -/
theorem product_b : V K {0, 1} * V K {1, 2} * V K {2, 0} ≤ Ib K := by
  have a : (X 0 * X 1 : MvPolynomial (Fin 3) K) ∈ Ib K := Ideal.subset_span (by simp)
  have b : (X 1 * X 2 : MvPolynomial (Fin 3) K) ∈ Ib K := Ideal.subset_span (by simp)
  have c : (X 2 * X 0 : MvPolynomial (Fin 3) K) ∈ Ib K := Ideal.subset_span (by simp)
  rw [V, V, V, Ideal.span_mul_span, Ideal.span_mul_span, Ideal.span_le]
  rintro _ ⟨_, ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩
  simp only [SetLike.mem_coe]
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hl with rfl | rfl
  · convert (Ib K).mul_mem_right (X 2) a using 1
  · convert (Ib K).mul_mem_right (X 0) a using 1
  · convert (Ib K).mul_mem_right (X 2) c using 1; ring
  · convert (Ib K).mul_mem_right (X 0) c using 1; ring
  · convert (Ib K).mul_mem_left (X 1) b using 1; ring
  · convert (Ib K).mul_mem_left (X 1) a using 1; ring
  · convert (Ib K).mul_mem_right (X 2) b using 1
  · convert (Ib K).mul_mem_right (X 0) b using 1

theorem below_b : Below (Ib K) ![V K {0, 1}, V K {1, 2}, V K {2, 0}] := by
  have h : ∀ i j, (X i : MvPolynomial (Fin 3) K) ∈ V K {i, j} ∧ X j ∈ V K {i, j} := fun i j =>
    ⟨(X_mem_iff K _ _).mpr (by simp), (X_mem_iff K _ _).mpr (by simp)⟩
  refine ⟨fun i => ?_, by simpa [Fin.prod_univ_three] using product_b K⟩
  fin_cases i <;> refine ⟨V_prime K _, Ideal.span_le.mpr ?_⟩ <;> rintro _ (rfl | rfl | rfl)
  · exact Ideal.mul_mem_left _ _ (h 0 1).2
  · exact Ideal.mul_mem_right _ _ (h 0 1).2
  · exact Ideal.mul_mem_left _ _ (h 0 1).1
  · exact Ideal.mul_mem_left _ _ (h 1 2).1
  · exact Ideal.mul_mem_left _ _ (h 1 2).2
  · exact Ideal.mul_mem_right _ _ (h 1 2).2
  · exact Ideal.mul_mem_right _ _ (h 2 0).2
  · exact Ideal.mul_mem_left _ _ (h 2 0).1
  · exact Ideal.mul_mem_left _ _ (h 2 0).2

theorem minimal_b : (Ib K).minimalPrimes =
    {Ideal.span {X 0, X 1}, Ideal.span {X 1, X 2}, Ideal.span {X 2, X 0}} := by
  rw [minimalPrimes_eq (below_b K), Matrix.range_cons, Matrix.range_cons, Matrix.range_cons,
    Matrix.range_empty, V_two, V_two, V_two, Set.union_empty, Set.singleton_union,
    Set.singleton_union]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [V_le_iff, Set.subset_def]

end axes

section points

open Polynomial

/-- The ideal `(p, X - a)` of `ℤ[X]`. -/
noncomputable def W (p : ℕ) (a : ℤ) : Ideal ℤ[X] := Ideal.span {C (p : ℤ), X - C a}

/-- The map `f ↦ f(a)` modulo `p`. -/
noncomputable def point (p : ℕ) (a : ℤ) : ℤ[X] →+* ZMod p :=
  (Int.castRingHom (ZMod p)).comp (evalRingHom a)

theorem point_surjective (p : ℕ) (a : ℤ) : Function.Surjective (point p a) := fun c => by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective c
  exact ⟨C n, by simp [point]⟩

theorem point_ker (p : ℕ) (a : ℤ) : RingHom.ker (point p a) = W p a := by
  refine le_antisymm (fun f hf => ?_) (Ideal.span_le.mpr ?_)
  · have h1 : (p : ℤ) ∣ f.eval a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hf
    obtain ⟨m, hm⟩ := h1
    obtain ⟨g, hg⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := f)
    refine Ideal.mem_span_pair.mpr ⟨C m, g, ?_⟩
    rw [hm, C_mul] at hg
    linear_combination -hg
  · rintro _ (rfl | rfl) <;> simp [point, RingHom.mem_ker]

/-- The quotient by `(p, X - a)` is the field with `p` elements. -/
theorem quotient_field (p : ℕ) (a : ℤ) : Nonempty ((ℤ[X] ⧸ W p a) ≃+* ZMod p) :=
  ⟨(Ideal.quotEquivOfEq (point_ker p a).symm).trans
    (RingHom.quotientKerEquivOfSurjective (point_surjective p a))⟩

/-- So the ideal is maximal. -/
theorem W_maximal (p : ℕ) [Fact p.Prime] (a : ℤ) : (W p a).IsMaximal :=
  point_ker p a ▸ RingHom.ker_isMaximal_of_surjective (point p a) (point_surjective p a)

theorem mem_W {p : ℕ} {a : ℤ} {f : ℤ[X]} : f ∈ W p a ↔ (p : ℤ) ∣ f.eval a := by
  rw [← point_ker]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ p

/-- The ideal `(12, X² - 1)`. -/
noncomputable def Ic : Ideal ℤ[X] := Ideal.span {C 12, X ^ 2 - 1}

theorem Ic_le {p : ℕ} {a : ℤ} (hp : (p : ℤ) ∣ 12) (ha : (p : ℤ) ∣ a ^ 2 - 1) : Ic ≤ W p a := by
  refine Ideal.span_le.mpr ?_
  rintro _ (rfl | rfl) <;> rw [SetLike.mem_coe, mem_W] <;> simpa

/-- `(3, X - 1)(3, X + 1) ⊆ (3, X² - 1)`. -/
theorem three : W 3 1 * W 3 (-1) ≤ Ideal.span {C 3, X ^ 2 - 1} := by
  rw [W, W, Ideal.span_pair_mul_span_pair, Ideal.span_le]
  rintro _ (rfl | rfl | rfl | rfl) <;> refine Ideal.mem_span_pair.mpr ?_
  · exact ⟨C 3, 0, by simp⟩
  · exact ⟨X - C (-1), 0, by push_cast; ring⟩
  · exact ⟨X - C 1, 0, by push_cast; ring⟩
  · exact ⟨0, 1, by simp only [map_neg, map_one]; ring⟩

/-- `(2, X - 1)² ⊆ (2(X - 1), 4, X² - 1)`, from `(X - 1)² = (X² - 1) - 2(X - 1)`. -/
theorem two_sq : W 2 1 * W 2 1 ≤ Ideal.span {C 2 * (X - 1), C 4, X ^ 2 - 1} := by
  rw [W, Ideal.span_pair_mul_span_pair, Ideal.span_le]
  have h4 : (C 4 : ℤ[X]) = 4 := rfl
  have h2 : (C 2 : ℤ[X]) = 2 := rfl
  rintro _ (rfl | rfl | rfl | rfl) <;> refine Submodule.mem_span_triple.mpr ?_ <;>
    simp only [smul_eq_mul, map_one, Nat.cast_ofNat, h4, h2]
  · exact ⟨0, 1, 0, by ring⟩
  · exact ⟨1, 0, 0, by ring⟩
  · exact ⟨1, 0, 0, by ring⟩
  · exact ⟨-1, 0, 1, by ring⟩

/-- `(2, X - 1)³ ⊆ (4, X² - 1)`, from `2(X - 1)² = 2(X² - 1) - 4(X - 1)`. -/
theorem two_cube : W 2 1 ^ 3 ≤ Ideal.span {C 4, X ^ 2 - 1} := by
  rw [pow_succ, sq]
  refine (Ideal.mul_mono_left two_sq).trans ?_
  have h4 : (C 4 : ℤ[X]) = 4 := rfl
  have h2 : (C 2 : ℤ[X]) = 2 := rfl
  rw [W, Ideal.span_mul_span, Ideal.span_le]
  rintro _ ⟨_, (rfl | rfl | rfl), _, (rfl | rfl), rfl⟩ <;> refine Ideal.mem_span_pair.mpr ?_ <;>
    simp only [map_one, Nat.cast_ofNat, h4, h2]
  · exact ⟨X - 1, 0, by ring⟩
  · exact ⟨-(X - 1), 2, by ring⟩
  · exact ⟨2, 0, by ring⟩
  · exact ⟨X - 1, 0, by ring⟩
  · exact ⟨0, 2, by ring⟩
  · exact ⟨0, X - 1, by ring⟩

/-- Step 3. The product of the two parts lies in `(12, X² - 1)`. -/
theorem product_c : W 2 1 ^ 3 * W 3 1 * W 3 (-1) ≤ Ic := by
  rw [mul_assoc]
  refine (Ideal.mul_mono two_cube three).trans ?_
  have h4 : (C 4 : ℤ[X]) = 4 := rfl
  have h3 : (C 3 : ℤ[X]) = 3 := rfl
  have h12 : (C 12 : ℤ[X]) = 12 := rfl
  rw [Ideal.span_pair_mul_span_pair, Ideal.span_le]
  rintro _ (rfl | rfl | rfl | rfl) <;> refine Ideal.mem_span_pair.mpr ?_ <;>
    simp only [h4, h3, h12]
  · exact ⟨1, 0, by ring⟩
  · exact ⟨0, 4, by ring⟩
  · exact ⟨0, 3, by ring⟩
  · exact ⟨0, X ^ 2 - 1, by ring⟩

theorem below_c : Below Ic ![W 2 1, W 2 1, W 2 1, W 3 1, W 3 (-1)] := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  constructor
  · intro i
    fin_cases i
    · exact ⟨(W_maximal 2 1).isPrime, Ic_le (by norm_num) (by norm_num)⟩
    · exact ⟨(W_maximal 2 1).isPrime, Ic_le (by norm_num) (by norm_num)⟩
    · exact ⟨(W_maximal 2 1).isPrime, Ic_le (by norm_num) (by norm_num)⟩
    · exact ⟨(W_maximal 3 1).isPrime, Ic_le (by norm_num) (by norm_num)⟩
    · exact ⟨(W_maximal 3 (-1)).isPrime, Ic_le (by norm_num) (by norm_num)⟩
  · refine le_trans (le_of_eq ?_) product_c
    simp [Fin.prod_univ_succ, pow_succ, mul_assoc]

/-- None of the three ideals contains another. -/
theorem apart : ¬ W 2 1 ≤ W 3 1 ∧ ¬ W 2 1 ≤ W 3 (-1) ∧ ¬ W 3 1 ≤ W 2 1 ∧ ¬ W 3 1 ≤ W 3 (-1) ∧
    ¬ W 3 (-1) ≤ W 2 1 ∧ ¬ W 3 (-1) ≤ W 3 1 := by
  have c : ∀ (p : ℕ) (a : ℤ), C (p : ℤ) ∈ W p a := fun p a => Ideal.subset_span (by simp)
  have d : ∀ (p : ℕ) (a : ℤ), X - C a ∈ W p a := fun p a => Ideal.subset_span (by simp)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := mem_W.mp (h (c _ _)); norm_num at this
  · have := mem_W.mp (h (c _ _)); norm_num at this
  · have := mem_W.mp (h (c _ _)); norm_num at this
  · have := mem_W.mp (h (d _ _)); norm_num at this
  · have := mem_W.mp (h (c _ _)); norm_num at this
  · have := mem_W.mp (h (d _ _)); norm_num at this

theorem minimal_c : Ic.minimalPrimes = {W 2 1, W 3 1, W 3 (-1)} := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := apart
  rw [minimalPrimes_eq below_c]
  · ext Q
    simp only [Set.mem_range, Fin.exists_fin_succ, Set.mem_insert_iff, Set.mem_singleton_iff]
    simp [eq_comm]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4, h5, h6]

theorem card_quotient (p : ℕ) (a : ℤ) : Nat.card (ℤ[X] ⧸ W p a) = p := by
  obtain ⟨e⟩ := quotient_field p a
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

end points

universe u

/-- Certificate for `x.ring.climb.pieces.solution`.  The variables `x, y, z` are `X 0, X 1, X 2`. -/
theorem pieces :
    (∀ (K : Type u) [Field K],
      -- (a)
      (Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 2} :
          Ideal (MvPolynomial (Fin 3) K)).minimalPrimes =
        {Ideal.span {MvPolynomial.X 0}, Ideal.span {MvPolynomial.X 1, MvPolynomial.X 2}} ∧
      (Ideal.span {MvPolynomial.X 0} * Ideal.span {MvPolynomial.X 1, MvPolynomial.X 2} :
          Ideal (MvPolynomial (Fin 3) K)) =
        Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 2} ∧
      -- (b)
      (Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 * MvPolynomial.X 2,
          MvPolynomial.X 2 * MvPolynomial.X 0} : Ideal (MvPolynomial (Fin 3) K)).minimalPrimes =
        {Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1},
          Ideal.span {MvPolynomial.X 1, MvPolynomial.X 2},
          Ideal.span {MvPolynomial.X 2, MvPolynomial.X 0}} ∧
      (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} *
          Ideal.span {MvPolynomial.X 1, MvPolynomial.X 2} *
          Ideal.span {MvPolynomial.X 2, MvPolynomial.X 0} : Ideal (MvPolynomial (Fin 3) K)) ≤
        Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 * MvPolynomial.X 2,
          MvPolynomial.X 2 * MvPolynomial.X 0}) ∧
    -- (c), where `W p a` is the ideal `(p, X - a)`
    (Ideal.span {12, Polynomial.X ^ 2 - 1} : Ideal (Polynomial ℤ)).minimalPrimes =
      {Ideal.span {2, Polynomial.X - 1}, Ideal.span {3, Polynomial.X - 1},
        Ideal.span {3, Polynomial.X + 1}} ∧
    (Ideal.span {2, Polynomial.X - 1} ^ 3 * Ideal.span {3, Polynomial.X - 1} *
        Ideal.span {3, Polynomial.X + 1} : Ideal (Polynomial ℤ)) ≤
      Ideal.span {12, Polynomial.X ^ 2 - 1} ∧
    Nat.card (Polynomial ℤ ⧸ (Ideal.span {2, Polynomial.X - 1} : Ideal (Polynomial ℤ))) = 2 ∧
    Nat.card (Polynomial ℤ ⧸ (Ideal.span {3, Polynomial.X - 1} : Ideal (Polynomial ℤ))) = 3 ∧
    Nat.card (Polynomial ℤ ⧸ (Ideal.span {3, Polynomial.X + 1} : Ideal (Polynomial ℤ))) = 3 := by
  have e1 : W 2 1 = Ideal.span {2, Polynomial.X - 1} := by simp [W]
  have e2 : W 3 1 = Ideal.span {3, Polynomial.X - 1} := by simp [W]
  have e3 : W 3 (-1) = Ideal.span {3, Polynomial.X + 1} := by simp [W]
  have e4 : Ic = Ideal.span {12, Polynomial.X ^ 2 - 1} := by simp [Ic]
  rw [← e1, ← e2, ← e3, ← e4]
  refine ⟨fun K _ => ⟨minimal_a K, product_a K, minimal_b K, ?_⟩, minimal_c, product_c,
    card_quotient _ _, card_quotient _ _, card_quotient _ _⟩
  have := product_b K
  rwa [V_two, V_two, V_two] at this

end Arche.Lessons.Next.N9Climb.Pieces
