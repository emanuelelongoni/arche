import Arche.Lessons.MissingAlgebra.Primary.Decomposition
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Two decompositions of `(X², 5X)` in `ℤ[X]` (x.ring.climb.hidden-point.solution). -/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Climb.HiddenPoint

open Polynomial Arche.Lessons.MissingAlgebra.Primary.Decomposition

noncomputable section

/-- `I = (X², 5X)`. -/
abbrev I : Ideal ℤ[X] := Ideal.span {X ^ 2, 5 * X}
/-- `L = (X)`. -/
abbrev L : Ideal ℤ[X] := Ideal.span {X}
/-- `Q = (5, X²)`. -/
abbrev Q : Ideal ℤ[X] := Ideal.span {5, X ^ 2}
/-- `Q' = (X + 5, X²)`. -/
abbrev Q' : Ideal ℤ[X] := Ideal.span {X + 5, X ^ 2}
/-- `M = (5, X)`. -/
abbrev M : Ideal ℤ[X] := Ideal.span {5, X}

theorem mem_L {f : ℤ[X]} : f ∈ L ↔ X ∣ f := Ideal.mem_span_singleton

theorem five : (5 : ℤ[X]) = C 5 := by simp

/-- If `X` divides `5g + Xk`, then it divides `g`. -/
theorem divides {g k : ℤ[X]} (h : X ∣ 5 * g + X * k) : X ∣ g := by
  rw [X_dvd_iff] at h ⊢
  rw [five, coeff_add, coeff_C_mul, coeff_X_mul_zero] at h
  omega

/-- Step 1. `I = (X) ∩ (5, X²)`. -/
theorem first : I = L ⊓ Q := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro f (rfl | rfl)
    · exact ⟨mem_L.mpr ⟨X, by ring⟩, Ideal.subset_span (by simp)⟩
    · exact ⟨mem_L.mpr ⟨5, by ring⟩, Ideal.mem_span_pair.mpr ⟨X, 0, by ring⟩⟩
  · rintro f ⟨h1, h2⟩
    obtain ⟨g, h, rfl⟩ := Ideal.mem_span_pair.mp h2
    obtain ⟨g₁, rfl⟩ := divides (g := g) (k := X * h) (by
      convert mem_L.mp h1 using 1; ring)
    exact Ideal.mem_span_pair.mpr ⟨h, g₁, by ring⟩

/-- Step 2. `I = (X) ∩ (X + 5, X²)`. -/
theorem second : I = L ⊓ Q' := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro f (rfl | rfl)
    · exact ⟨mem_L.mpr ⟨X, by ring⟩, Ideal.subset_span (by simp)⟩
    · exact ⟨mem_L.mpr ⟨5, by ring⟩, Ideal.mem_span_pair.mpr ⟨X, -1, by ring⟩⟩
  · rintro f ⟨h1, h2⟩
    obtain ⟨g, h, rfl⟩ := Ideal.mem_span_pair.mp h2
    obtain ⟨g₁, rfl⟩ := divides (g := g) (k := g + X * h) (by
      convert mem_L.mp h1 using 1; ring)
    exact Ideal.mem_span_pair.mpr ⟨g₁ + h, g₁, by ring⟩

/-- An ideal modulo which each element is nilpotent or a unit is primary. -/
theorem primary_of {J : Ideal ℤ[X]} (hJ : J ≠ ⊤)
    (h : ∀ b, b ^ 2 ∈ J ∨ ∃ c, b * c - 1 ∈ J) : PrimaryIdeal J := by
  refine ⟨hJ, fun a b hab => (h b).symm.imp ?_ fun hb => ⟨2, by norm_num, hb⟩⟩
  rintro ⟨c, hc⟩
  rw [show a = c * (a * b) - a * (b * c - 1) by ring]
  exact sub_mem (Ideal.mul_mem_left _ _ hab) (Ideal.mul_mem_left _ _ hc)

/-- Modulo `X²` each polynomial is `c + dX`. -/
theorem shape (f : ℤ[X]) : ∃ g, f = C (f.coeff 0) + C (f.coeff 1) * X + X ^ 2 * g := by
  refine ⟨f.divX.divX, ?_⟩
  have h1 := f.divX_mul_X_add
  have h2 := f.divX.divX_mul_X_add
  rw [coeff_divX, zero_add] at h2
  linear_combination -h1 - X * h2

/-- `f` lies in `(5, X²)` if and only if `5` divides its first two coefficients. -/
theorem mem_Q {f : ℤ[X]} : f ∈ Q ↔ 5 ∣ f.coeff 0 ∧ 5 ∣ f.coeff 1 := by
  constructor
  · intro h
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp h
    rw [five, coeff_add, coeff_add, coeff_mul_C, coeff_mul_C, coeff_mul_X_pow', coeff_mul_X_pow']
    simp
  · rintro ⟨⟨c, hc⟩, d, hd⟩
    obtain ⟨g, hg⟩ := shape f
    rw [hg, hc, hd]
    refine Ideal.mem_span_pair.mpr ⟨C c + C d * X, g, ?_⟩
    rw [C_mul, C_mul, five]
    ring

/-- Step 1. In `ℤ[X]/(5, X²)` the class of `c + dX` is nilpotent if `5 ∣ c` and a unit if not. -/
theorem nilpotent_or_unit (f : ℤ[X]) :
    (5 ∣ f.coeff 0 → f ^ 2 ∈ Q) ∧ (¬ 5 ∣ f.coeff 0 → ∃ g, f * g - 1 ∈ Q) := by
  obtain ⟨g, hg⟩ := shape f
  set c := f.coeff 0
  set d := f.coeff 1
  constructor
  · rintro ⟨k, hk⟩
    rw [hg, hk, C_mul, ← five]
    exact Ideal.mem_span_pair.mpr ⟨5 * C k ^ 2 + 2 * C k * (C d * X + X ^ 2 * g),
      (C d + X * g) ^ 2, by ring⟩
  · intro h
    obtain ⟨u, v, huv⟩ : IsCoprime c 5 :=
      ((Nat.prime_iff_prime_int.mp Nat.prime_five).coprime_iff_not_dvd.mpr h).symm
    have e : C u * C c + C v * 5 = (1 : ℤ[X]) := by
      rw [five, ← C_mul, ← C_mul, ← C_add, huv, C_1]
    refine ⟨C u - C u ^ 2 * C d * X, Ideal.mem_span_pair.mpr ⟨-C v + C v * C u * C d * X,
      g * (C u - C u ^ 2 * C d * X) - C u ^ 2 * C d ^ 2, ?_⟩⟩
    conv_rhs => rw [hg]
    linear_combination (-1 + C u * C d * X) * e

/-- Step 1. `(5, X²)` is primary. -/
theorem Q_primary : PrimaryIdeal Q := by
  refine primary_of (fun h => ?_) fun b => ?_
  · have : (1 : ℤ[X]) ∈ Q := h ▸ Submodule.mem_top
    have := (mem_Q.mp this).1
    norm_num at this
  · by_cases hb : (5 : ℤ) ∣ b.coeff 0
    · exact Or.inl ((nilpotent_or_unit b).1 hb)
    · exact Or.inr ((nilpotent_or_unit b).2 hb)

/-- Step 2. The map `ℤ[X] → ℤ/25` that writes `-5` for `X`. -/
def put : ℤ[X] →+* ZMod 25 := eval₂RingHom (Int.castRingHom (ZMod 25)) (-5)

theorem put_C (c : ℤ) : put (C c) = c := by simp [put]
theorem put_X : put X = -5 := by simp [put]
theorem put_five : put 5 = 5 := by rw [five, put_C]; norm_num

/-- Step 2. Its kernel is `(X + 5, X²)`. -/
theorem ker_put : Q' = RingHom.ker put := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro f (rfl | rfl)
    · change put (X + 5) = 0
      rw [map_add, put_X, put_five]; decide
    · change put (X ^ 2) = 0
      rw [map_pow, put_X]; decide
  · intro f hf
    obtain ⟨g, hg⟩ := X_sub_C_dvd_sub_C_eval (a := (-5 : ℤ)) (p := f)
    have hX : (X - C (-5 : ℤ) : ℤ[X]) = X + 5 := by simp
    rw [hX] at hg
    have h0 : put (C (f.eval (-5))) = 0 := by
      have h5 : put (X + 5) = 0 := by rw [map_add, put_X, put_five]; decide
      have := congrArg put hg
      rw [map_sub, map_mul, h5, zero_mul, (RingHom.mem_ker).mp hf, zero_sub, neg_eq_zero] at this
      exact this
    rw [put_C] at h0
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mp h0
    refine Ideal.mem_span_pair.mpr ⟨g - C k * (X - 5), C k, ?_⟩
    have hk' : C (f.eval (-5)) = 25 * C k := by
      rw [hk, C_mul]; simp
    rw [hk'] at hg
    linear_combination -hg

theorem mem_Q' {f : ℤ[X]} : f ∈ Q' ↔ put f = 0 := by rw [ker_put, RingHom.mem_ker]

theorem put_surjective : Function.Surjective put := fun t => by
  obtain ⟨c, rfl⟩ := ZMod.intCast_surjective t
  exact ⟨C c, put_C c⟩

/-- Step 2. `ℤ[X]/(X + 5, X²) ≅ ℤ/25`. -/
def quotientQ' : (ℤ[X] ⧸ Q') ≃+* ZMod 25 :=
  (Ideal.quotEquivOfEq ker_put).trans (RingHom.quotientKerEquivOfSurjective put_surjective)

/-- Step 2. The elements of `ℤ/25` are nilpotent or units, so `(X + 5, X²)` is primary. -/
theorem Q'_primary : PrimaryIdeal Q' := by
  refine primary_of (fun h => ?_) fun b => ?_
  · have : (1 : ℤ[X]) ∈ Q' := h ▸ Submodule.mem_top
    rw [mem_Q', map_one] at this
    exact absurd this (by decide)
  · have key : ∀ t : ZMod 25, t ^ 2 = 0 ∨ ∃ s, t * s = 1 := by decide
    refine (key (put b)).imp (fun h => mem_Q'.mpr (by rw [map_pow, h])) ?_
    rintro ⟨s, hs⟩
    obtain ⟨c, rfl⟩ := put_surjective s
    exact ⟨c, mem_Q'.mpr (by rw [map_sub, map_mul, hs, map_one, sub_self])⟩

/-- Step 2. `5 ∉ (X + 5, X²)`. -/
theorem five_notMem : (5 : ℤ[X]) ∉ Q' := by
  rw [mem_Q', put_five]; decide

theorem X_notMem_Q : (X : ℤ[X]) ∉ Q := fun h => by
  have := (mem_Q.mp h).2
  rw [coeff_X_one] at this
  norm_num at this

theorem X_notMem_Q' : (X : ℤ[X]) ∉ Q' := by
  rw [mem_Q', put_X]; decide

theorem X_notMem_I : (X : ℤ[X]) ∉ I := fun h => X_notMem_Q (first.le h).2

theorem five_notMem_L : (5 : ℤ[X]) ∉ L := by
  rw [mem_L, X_dvd_iff, five, coeff_C_zero]; norm_num

/-- `(X)` is prime. -/
theorem L_prime : L.IsPrime := (Ideal.span_singleton_prime X_ne_zero).mpr prime_X

/-- `(5, X)` is the kernel of `ℤ[X] → ℤ/5`, `f ↦ f(0)`, so it is maximal. -/
theorem M_maximal : M.IsMaximal := by
  let φ : ℤ[X] →+* ZMod 5 := (Int.castRingHom (ZMod 5)).comp constantCoeff
  have hφ : ∀ f, φ f = (f.coeff 0 : ZMod 5) := fun f => rfl
  have e : M = RingHom.ker φ := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro f (rfl | rfl)
      · change φ 5 = 0
        rw [hφ, five, coeff_C_zero]; decide
      · change φ X = 0
        rw [hφ, coeff_X_zero]; decide
    · intro f hf
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp ((hφ f).symm.trans hf)
      refine Ideal.mem_span_pair.mpr ⟨C k, f.divX, ?_⟩
      have h := f.divX_mul_X_add
      rw [hk, C_mul] at h
      rw [five]
      push_cast at h
      linear_combination h
  rw [e]
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine RingHom.ker_isMaximal_of_surjective φ fun t => ?_
  obtain ⟨c, rfl⟩ := ZMod.intCast_surjective t
  exact ⟨C c, by rw [hφ, coeff_C_zero]⟩

/-- Step 3. A proper ideal that contains a power of `X` and of `5` and lies in `(5, X)` has the
radical `(5, X)`. -/
theorem radical_eq {J : Ideal ℤ[X]} (hJ : J ≠ ⊤) (h5 : (5 : ℤ[X]) ^ 2 ∈ J)
    (hX : (X : ℤ[X]) ^ 2 ∈ J) : J.radical = M := by
  refine (M_maximal.eq_of_le (fun h => hJ (Ideal.radical_eq_top.mp h)) ?_).symm
  rw [Ideal.span_le]
  rintro f (rfl | rfl)
  exacts [⟨2, h5⟩, ⟨2, hX⟩]

theorem Q_radical : Q.radical = M :=
  radical_eq Q_primary.1 (Ideal.pow_mem_of_mem _ (Ideal.subset_span (by simp)) 2 two_pos)
    (Ideal.subset_span (by simp))

theorem Q'_radical : Q'.radical = M :=
  radical_eq Q'_primary.1 (by rw [mem_Q', map_pow, put_five]; decide)
    (Ideal.subset_span (by simp))

theorem L_radical : L.radical = L := L_prime.radical

theorem not_le : ¬ M ≤ L := fun h => five_notMem_L (h (Ideal.subset_span (by simp)))

theorem L_primary : PrimaryIdeal L :=
  ⟨L_prime.ne_top, fun _ _ h => (L_prime.mem_or_mem h).imp id fun hb => ⟨1, le_rfl, by simpa using hb⟩⟩

/-- Step 3. Both decompositions are minimal. -/
theorem minimal_of {J : Ideal ℤ[X]} (hJ : PrimaryIdeal J) (hr : J.radical = M) (h : I = L ⊓ J)
    {t : ℤ[X]} (htJ : t ∈ J) (htL : t ∉ L) : Minimal I ![L, J] := by
  have hne : L ≠ M := fun e => not_le e.ge
  refine ⟨fun i => ?_, ?_, fun i j => ?_, fun i hle => ?_⟩
  · fin_cases i
    exacts [L_primary, hJ]
  · rw [h]
    apply le_antisymm
    · refine le_iInf fun i => ?_
      fin_cases i
      exacts [inf_le_left, inf_le_right]
    · exact le_inf (iInf_le _ (0 : Fin 2)) (iInf_le _ (1 : Fin 2))
  · fin_cases i <;> fin_cases j
    · simp
    · exact fun h' => absurd (L_radical.symm.trans (h'.trans hr)) hne
    · exact fun h' => absurd (L_radical.symm.trans (h'.symm.trans hr)) hne
    · simp
  · fin_cases i
    · refine htL (hle ?_)
      simp only [Submodule.mem_iInf]
      intro j hj
      fin_cases j
      exacts [absurd rfl hj, htJ]
    · refine X_notMem_I (h ▸ ⟨mem_L.mpr dvd_rfl, hle ?_⟩)
      simp only [Submodule.mem_iInf]
      intro j hj
      fin_cases j
      exacts [mem_L.mpr dvd_rfl, absurd rfl hj]

theorem minimal_first : Minimal I ![L, Q] :=
  minimal_of Q_primary Q_radical first (t := 5) (Ideal.subset_span (by simp)) five_notMem_L

theorem minimal_second : Minimal I ![L, Q'] :=
  minimal_of Q'_primary Q'_radical second (t := X + 5) (Ideal.subset_span (by simp)) fun h =>
    five_notMem_L ((Ideal.add_mem_iff_right _ (mem_L.mpr dvd_rfl)).mp h)

/-- Step 3. Every minimal decomposition has the prime ideals `(X)` and `(5, X)`, and the component
for `(X)` is `(X)`; by parts (b) and (c) of `ring.primary.decomposition`. -/
theorem determined {r : ℕ} {T : Fin r → Ideal ℤ[X]} (hT : Minimal I T) :
    Set.range (fun i => (T i).radical) = {L, M} ∧ ∀ i, (T i).radical = L → T i = L := by
  have hD := (decomposition (R := ℤ[X])).2 I fun h => X_notMem_I (h ▸ Submodule.mem_top)
  have e0 := hD.2 2 _ minimal_first
  have eT := hD.2 r T hT
  have r0 : Set.range (fun i => ((![L, Q] : Fin 2 → Ideal ℤ[X]) i).radical) = {L, M} := by
    ext J
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one, L_radical, Q_radical, eq_comm]
  have range := eT.1.trans (e0.1.symm.trans r0)
  refine ⟨range, fun i hi => ?_⟩
  have h1 := eT.2 i fun j hj hle => by
    have : (T j).radical ∈ ({L, M} : Set (Ideal ℤ[X])) := range ▸ ⟨j, rfl⟩
    rcases this with h | h
    · exact hj (hT.radical j i (h.trans hi.symm))
    · rw [h, hi] at hle
      exact not_le hle
  have h2 := e0.2 (0 : Fin 2) fun j hj hle => by
    fin_cases j
    · exact hj rfl
    · exact not_le (Q_radical.symm.le.trans (hle.trans L_radical.le))
  have h2' : (L : Set ℤ[X]) = {a | ∃ s, s ∉ L.radical ∧ s * a ∈ I} := h2
  rw [L_radical] at h2'
  rw [hi] at h1
  exact SetLike.coe_injective (h1.trans h2'.symm)

/-- Step 4. On `V(I)` the number `5` is zero only at `(5, X)`. -/
theorem zero_at {p : Ideal ℤ[X]} (hp : p.IsPrime) (hI : I ≤ p) : (5 : ℤ[X]) ∈ p ↔ p = M := by
  refine ⟨fun h => (M_maximal.eq_of_le hp.ne_top ?_).symm, ?_⟩
  · rw [Ideal.span_le]
    rintro f (rfl | rfl)
    exacts [h, hp.mem_of_pow_mem 2 (hI (Ideal.subset_span (by simp)))]
  · rintro rfl
    exact Ideal.subset_span (by simp)

/-- Step 4. `V(I) = V(X)`. -/
theorem line : PrimeSpectrum.zeroLocus (I : Set ℤ[X]) = PrimeSpectrum.zeroLocus {X} := by
  ext p
  rw [PrimeSpectrum.mem_zeroLocus, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  constructor
  · exact fun h => p.2.mem_of_pow_mem 2 (h (Ideal.subset_span (by simp)))
  · intro h
    refine (first.le.trans inf_le_left).trans ?_
    rwa [Ideal.span_le, Set.singleton_subset_iff]

/-- x.ring.climb.hidden-point.solution, parts (a) to (d). -/
theorem hidden_point :
    -- (a)
    (I = L ⊓ Q ∧ PrimaryIdeal L ∧ PrimaryIdeal Q) ∧
    -- (b), with the quotient `ℤ/25`
    (I = L ⊓ Q' ∧ PrimaryIdeal Q' ∧ Q' ≠ Q ∧ Nonempty ((ℤ[X] ⧸ Q') ≃+* ZMod 25)) ∧
    -- (c) what everybody finds, and that the other component is not determined
    ((∀ (r : ℕ) (T : Fin r → Ideal ℤ[X]), Minimal I T →
        Set.range (fun i => (T i).radical) = {L, M} ∧ ∀ i, (T i).radical = L → T i = L) ∧
      Minimal I ![L, Q] ∧ Minimal I ![L, Q'] ∧ Q.radical = M ∧ Q'.radical = M) ∧
    -- (d) in the ring `ℤ[X]/I`, on the line, and in the two components
    ((5 * X ∈ I ∧ (5 : ℤ[X]) ∉ I ∧ X ∉ I) ∧
      PrimeSpectrum.zeroLocus (I : Set ℤ[X]) = PrimeSpectrum.zeroLocus {X} ∧
      M.IsMaximal ∧ I ≤ M ∧ (∀ p : Ideal ℤ[X], p.IsPrime → I ≤ p → (X ∈ p ∧ (5 ∈ p ↔ p = M))) ∧
      (X ∉ Q ∧ X ^ 2 ∈ Q) ∧ X ∉ Q' ∧ X ^ 2 ∈ Q') := by
  refine ⟨⟨first, L_primary, Q_primary⟩, ⟨second, Q'_primary, ?_, ⟨quotientQ'⟩⟩,
    ⟨fun r T => determined, minimal_first, minimal_second, Q_radical, Q'_radical⟩,
    ⟨Ideal.subset_span (by simp), fun h => five_notMem_L (first.le h).1, X_notMem_I⟩, line,
    M_maximal, ?_, fun p hp hI => ⟨hp.mem_of_pow_mem 2 (hI (Ideal.subset_span (by simp))),
      zero_at hp hI⟩, ⟨X_notMem_Q, Ideal.subset_span (by simp)⟩, X_notMem_Q',
    Ideal.subset_span (by simp)⟩
  · exact fun h => five_notMem (h ▸ Ideal.subset_span (by simp))
  · exact (first.le.trans inf_le_right).trans (Ideal.le_radical.trans Q_radical.le)

end

end Arche.Lessons.Next.N9Climb.HiddenPoint
