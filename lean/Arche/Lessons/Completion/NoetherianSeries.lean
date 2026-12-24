import Arche.Lessons.Completion.Complete
import Mathlib.RingTheory.MvPowerSeries.Equiv

/-! Power series over a Noetherian ring, by lowest coefficients, and the completion as a quotient
of a ring of power series. -/

namespace Arche.Lessons.Completion.NoetherianSeries

section OneVariable

open PowerSeries

variable {R : Type*} [CommRing R]

/-- The ideal `L_d` of the lowest coefficients: all `c` such that `𝔞` contains a series
`cX^d + (terms of higher degree)`. -/
def lowest (𝔞 : Ideal R⟦X⟧) (d : ℕ) : Ideal R where
  carrier := {c | ∃ f ∈ 𝔞, X ^ d ∣ f ∧ coeff d f = c}
  zero_mem' := ⟨0, 𝔞.zero_mem, dvd_zero _, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, hd, rfl⟩ ⟨g, hg, he, rfl⟩
    exact ⟨f + g, 𝔞.add_mem hf hg, dvd_add hd he, map_add _ _ _⟩
  smul_mem' := by
    rintro r _ ⟨f, hf, hd, rfl⟩
    exact ⟨C r * f, 𝔞.mul_mem_left _ hf, hd.mul_left _, by rw [coeff_C_mul, smul_eq_mul]⟩

theorem lowest_succ (𝔞 : Ideal R⟦X⟧) (d : ℕ) : lowest 𝔞 d ≤ lowest 𝔞 (d + 1) := by
  rintro _ ⟨f, hf, hd, rfl⟩
  exact ⟨X * f, 𝔞.mul_mem_left _ hf, by rw [pow_succ']; exact mul_dvd_mul_left _ hd,
    coeff_succ_X_mul _ _⟩

/-- Step 1. Finitely many series whose lowest coefficients generate every `L_d`, `d ≤ N`, and
`L_d = L_N` for `d ≥ N`. -/
theorem choose_series [IsNoetherianRing R] (𝔞 : Ideal R⟦X⟧) :
    ∃ (N : ℕ) (s : ℕ → ℕ) (f : ∀ d, Fin (s d) → R⟦X⟧),
      (∀ d, d ≤ N → ∀ j, f d j ∈ 𝔞 ∧ X ^ d ∣ f d j) ∧
      (∀ d, d ≤ N → Ideal.span (Set.range fun j => coeff d (f d j)) = lowest 𝔞 d) ∧
      ∀ d, N ≤ d → lowest 𝔞 d = lowest 𝔞 N := by
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstanceAs (IsNoetherian R R))
    ⟨lowest 𝔞, monotone_nat_of_le_succ (lowest_succ 𝔞)⟩
  have hfg : ∀ d, ∃ (s : ℕ) (c : Fin s → R), Ideal.span (Set.range c) = lowest 𝔞 d := fun d =>
    Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (lowest 𝔞 d))
  choose s c hc using hfg
  have hf : ∀ d j, ∃ f ∈ 𝔞, X ^ d ∣ f ∧ coeff d f = c d j := fun d j => by
    have : c d j ∈ lowest 𝔞 d := hc d ▸ Ideal.subset_span ⟨j, rfl⟩
    exact this
  choose f hf1 hf2 hf3 using hf
  exact ⟨N, s, f, fun d _ j => ⟨hf1 d j, hf2 d j⟩, fun d _ => by simp_rw [hf3, hc],
    fun d hd => (hN d hd).symm⟩

theorem dvd_succ {d : ℕ} {f : R⟦X⟧} (h : X ^ d ∣ f) (h0 : coeff d f = 0) : X ^ (d + 1) ∣ f := by
  rw [X_pow_dvd_iff] at h ⊢
  intro m hm
  rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h1 | rfl
  exacts [h m h1, h0]

/-- One subtraction in step 2: the term of degree `e + d` is removed with series that begin in
degree `d` and whose lowest coefficients generate the ideal of the coefficient. -/
theorem remove {𝔞 : Ideal R⟦X⟧} {d e s : ℕ} {f : Fin s → R⟦X⟧}
    (hf : ∀ j, f j ∈ 𝔞 ∧ X ^ d ∣ f j)
    (hL : lowest 𝔞 (e + d) = Ideal.span (Set.range fun j => coeff d (f j)))
    {g : R⟦X⟧} (hg : g ∈ 𝔞) (hd : X ^ (e + d) ∣ g) :
    ∃ r : Fin s → R, g - ∑ j, C (r j) * X ^ e * f j ∈ 𝔞 ∧
      X ^ (e + d + 1) ∣ g - ∑ j, C (r j) * X ^ e * f j := by
  have hc : coeff (e + d) g ∈ lowest 𝔞 (e + d) := ⟨g, hg, hd, rfl⟩
  rw [hL] at hc
  obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.1 hc
  refine ⟨r, sub_mem hg (sum_mem fun j _ => 𝔞.mul_mem_left _ (hf j).1), dvd_succ
    (dvd_sub hd (Finset.dvd_sum fun j _ => ?_)) ?_⟩
  · rw [mul_assoc, pow_add]
    exact (mul_dvd_mul_left _ (hf j).2).mul_left _
  · rw [map_sub, map_sum, ← hr, sub_eq_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, coeff_C_mul, add_comm e d, coeff_X_pow_mul]

/-- The infinite part of step 2: the multipliers together form series. -/
theorem tail {𝔞 : Ideal R⟦X⟧} {N s : ℕ} {f : Fin s → R⟦X⟧}
    (hf : ∀ j, f j ∈ 𝔞 ∧ X ^ N ∣ f j)
    (hL : ∀ d, N ≤ d → lowest 𝔞 d = Ideal.span (Set.range fun j => coeff N (f j)))
    {g : R⟦X⟧} (hg : g ∈ 𝔞) (hN : X ^ N ∣ g) : ∃ S : Fin s → R⟦X⟧, g = ∑ j, S j * f j := by
  have step : ∀ e (G : R⟦X⟧), ∃ r : Fin s → R, G ∈ 𝔞 ∧ X ^ (e + N) ∣ G →
      G - ∑ j, C (r j) * X ^ e * f j ∈ 𝔞 ∧
        X ^ (e + 1 + N) ∣ G - ∑ j, C (r j) * X ^ e * f j := by
    intro e G
    by_cases h : G ∈ 𝔞 ∧ X ^ (e + N) ∣ G
    · obtain ⟨r, hr⟩ := remove hf (hL (e + N) (Nat.le_add_left _ _)) h.1 h.2
      exact ⟨r, fun _ => by rwa [add_right_comm e 1 N]⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose r hr using step
  -- The remainders `g_{N+e}`.
  let G : ℕ → R⟦X⟧ := fun e => Nat.rec g (fun e G => G - ∑ j, C (r e G j) * X ^ e * f j) e
  have hG : ∀ e, G e ∈ 𝔞 ∧ X ^ (e + N) ∣ G e := by
    intro e
    induction e with
    | zero => exact ⟨hg, by rwa [zero_add]⟩
    | succ e ih => exact hr e _ ih
  have hsum : ∀ e, g - G e = ∑ j, (∑ i ∈ Finset.range e, C (r i (G i) j) * X ^ i) * f j := by
    intro e
    induction e with
    | zero => simp [G]
    | succ e ih =>
      have h1 : g - G (e + 1) = g - G e + ∑ j, C (r e (G e) j) * X ^ e * f j := by
        change g - (G e - _) = _
        ring
      rw [h1, ih, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_range_succ, add_mul]
  let S : Fin s → R⟦X⟧ := fun j => PowerSeries.mk fun e => r e (G e) j
  have hS : ∀ e j, X ^ e ∣ S j - ∑ i ∈ Finset.range e, C (r i (G i) j) * X ^ i := by
    intro e j
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, map_sum, sub_eq_zero, PowerSeries.coeff_mk]
    simp_rw [coeff_C_mul, coeff_X_pow]
    simp [hm]
  refine ⟨S, ?_⟩
  -- The difference of the two sides has no term of any degree.
  rw [← sub_eq_zero]
  ext n
  have hdiff : g - ∑ j, S j * f j = G (n + 1) -
      ∑ j, (S j - ∑ i ∈ Finset.range (n + 1), C (r i (G i) j) * X ^ i) * f j := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [← hsum (n + 1)]
    ring
  rw [hdiff, map_zero]
  have h1 : X ^ (n + 1) ∣ G (n + 1) -
      ∑ j, (S j - ∑ i ∈ Finset.range (n + 1), C (r i (G i) j) * X ^ i) * f j :=
    dvd_sub ((pow_dvd_pow _ (Nat.le_add_right _ _)).trans (hG (n + 1)).2)
      (Finset.dvd_sum fun j _ => (hS (n + 1) j).mul_right _)
  exact X_pow_dvd_iff.1 h1 n n.lt_succ_self

/-- Step 2. The chosen series generate the ideal. -/
theorem oneVariable (R : Type*) [CommRing R] [IsNoetherianRing R] : IsNoetherianRing R⟦X⟧ := by
  refine isNoetherianRing_iff.2 ⟨fun 𝔞 => ?_⟩
  obtain ⟨N, s, f, hf, hL, hN⟩ := choose_series 𝔞
  let T : Set R⟦X⟧ := ⋃ d ∈ Finset.range (N + 1), Set.range (f d)
  have hT : T.Finite := Set.Finite.biUnion (Finset.finite_toSet _) fun d _ => Set.finite_range _
  have hmem : ∀ d, d ≤ N → ∀ j, f d j ∈ Ideal.span T := fun d hd j =>
    Ideal.subset_span (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))
      ⟨j, rfl⟩)
  -- At most `N` subtractions lead to a remainder without terms of degree less than `N`.
  have low : ∀ g ∈ 𝔞, ∀ d, d ≤ N → ∃ h ∈ Ideal.span T, g - h ∈ 𝔞 ∧ X ^ d ∣ g - h := by
    intro g hg d
    induction d with
    | zero => exact fun _ => ⟨0, zero_mem _, by rwa [sub_zero], by simp⟩
    | succ d ih =>
      intro hd
      obtain ⟨h, hh, h1, h2⟩ := ih (by omega)
      obtain ⟨r, h3, h4⟩ := remove (e := 0) (hf d (by omega))
        (by rw [zero_add]; exact (hL d (by omega)).symm) h1 (by rwa [zero_add])
      rw [zero_add] at h4
      exact ⟨h + ∑ j, C (r j) * X ^ 0 * f d j,
        add_mem hh (sum_mem fun j _ => Ideal.mul_mem_left _ _ (hmem d (by omega) j)),
        by rwa [← sub_sub], by rwa [← sub_sub]⟩
  have key : 𝔞 = Ideal.span T := by
    apply le_antisymm
    · intro g hg
      obtain ⟨h, hh, h1, h2⟩ := low g hg N le_rfl
      obtain ⟨S, hS⟩ := tail (hf N le_rfl) (fun d hd => (hN d hd).trans (hL N le_rfl).symm) h1 h2
      have h3 : g - h ∈ Ideal.span T := by
        rw [hS]
        exact sum_mem fun j _ => Ideal.mul_mem_left _ _ (hmem N le_rfl j)
      simpa using add_mem h3 hh
    · rw [Ideal.span_le]
      intro x hx
      obtain ⟨d, hd, j, rfl⟩ := Set.mem_iUnion₂.1 hx
      exact (hf d (by simpa [Nat.lt_succ_iff] using hd) j).1
  rw [key]
  exact Submodule.fg_span hT

end OneVariable

section SeveralVariables

open MvPowerSeries

/-- Step 3. A series in `s + 1` variables is a series in one of them whose coefficients are series
in the other ones. -/
theorem severalVariables (R : Type*) [CommRing R] [IsNoetherianRing R] (s : ℕ) :
    IsNoetherianRing (MvPowerSeries (Fin s) R) := by
  induction s with
  | zero => exact isNoetherianRing_of_ringEquiv R (isEmptyEquiv (Fin 0) R).toRingEquiv.symm
  | succ s ih =>
    have := oneVariable (MvPowerSeries (Fin s) R)
    exact isNoetherianRing_of_ringEquiv _ (finSuccEquiv R s).toRingEquiv.symm

variable {R : Type*} [CommRing R] {s : ℕ} (b : Fin s → R)

/-- A polynomial without terms of degree less than `n` has a value in `Iⁿ`. -/
theorem value_mem {n : ℕ} {P : MvPolynomial (Fin s) R}
    (hP : P ∈ MvPolynomial.idealOfVars (Fin s) R ^ n) :
    MvPolynomial.eval b P ∈ Ideal.span (Set.range b) ^ n := by
  have h := Ideal.mem_map_of_mem (MvPolynomial.eval b) hP
  rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp] at h
  convert h using 5
  ext i; simp

/-- The value of a power series modulo `Iⁿ`: only the terms of degree less than `n` count. -/
noncomputable def valueMod (n : ℕ) :
    MvPowerSeries (Fin s) R →+* R ⧸ Ideal.span (Set.range b) ^ n where
  toFun p := Ideal.Quotient.mk _ (MvPolynomial.eval b (truncTotal n p))
  map_zero' := by simp
  map_add' p q := by simp
  map_one' := by
    rcases eq_or_ne n 0 with rfl | hn
    · have : Subsingleton (R ⧸ Ideal.span (Set.range b) ^ 0) :=
        Ideal.Quotient.subsingleton_iff.2 (by simp)
      exact Subsingleton.elim _ _
    · rw [truncTotal_one hn, map_one, map_one]
  map_mul' p q := by
    rw [← map_mul, ← map_mul, Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← map_sub]
    exact value_mem b (truncTotal_mul_sub_mul_truncTotal_mem_pow_idealOfVars p q)

theorem valueMod_compatible {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow (Ideal.span (Set.range b)) h).comp (valueMod b n) = valueMod b m :=
  RingHom.ext fun p => by
    change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← map_sub]
    exact value_mem b (truncTotal_sub_truncTotal_mem_pow_idealOfVars h le_rfl p)

/-- Putting `bᵢ` for `Xᵢ`: a ring homomorphism from the power series to the completion. -/
noncomputable def value :
    MvPowerSeries (Fin s) R →+* AdicCompletion (Ideal.span (Set.range b)) R :=
  AdicCompletion.liftRingHom _ (valueMod b) (valueMod_compatible b)

/-- An element of `Iᵏ` is the value of a homogeneous polynomial of degree `k`. -/
theorem homogeneous {k : ℕ} : ∀ {z : R}, z ∈ Ideal.span (Set.range b) ^ k →
    ∃ P : MvPolynomial (Fin s) R, P.IsHomogeneous k ∧ MvPolynomial.eval b P = z := by
  induction k with
  | zero => exact fun {z} _ => ⟨MvPolynomial.C z, MvPolynomial.isHomogeneous_C _ _, by simp⟩
  | succ k ih =>
    intro z hz
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro x hx y hy
      obtain ⟨P, hP, rfl⟩ := ih hx
      obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hy
      refine ⟨P * ∑ i, MvPolynomial.C (c i) * MvPolynomial.X i, hP.mul
        (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_), by simp⟩
      simpa using (MvPolynomial.isHomogeneous_C (Fin s) (c i)).mul (MvPolynomial.isHomogeneous_X R i)
    · rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
      exact ⟨P + Q, hP.add hQ, map_add _ _ _⟩

/-- Every element of the completion is the value of a power series. -/
theorem value_surjective : Function.Surjective (value b) := by
  intro x
  -- `x` is the sum of the differences `zₖ ∈ Iᵏ` of a sequence that begins with `0`.
  obtain ⟨y, hy, rfl, hy0⟩ := Complete.zeros (n := 0) (x := x) (by
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (x.val 0)
    rw [← hm, Submodule.Quotient.mk_eq_zero]
    simp)
  have hz : ∀ k, y (k + 1) - y k ∈ Ideal.span (Set.range b) ^ k := fun k => by
    simpa using hy k
  choose P hP hPz using fun k => homogeneous b (hz k)
  let p : MvPowerSeries (Fin s) R := fun d => (P d.degree).coeff d
  have htrunc : ∀ n, truncTotal n p = ∑ k ∈ Finset.range n, P k := by
    intro n
    ext d
    rw [coeff_truncTotal_eq_ite, MvPolynomial.coeff_sum]
    have h0 : ∀ k, k ≠ d.degree → (P k).coeff d = 0 := fun k hk =>
      (hP k).coeff_eq_zero (Ne.symm hk)
    split_ifs with h
    · rw [Finset.sum_eq_single d.degree (fun k _ hk => h0 k hk)
        (fun h' => absurd (Finset.mem_range.2 h) h')]
      rfl
    · exact (Finset.sum_eq_zero fun k hk => h0 k (by
        have := Finset.mem_range.1 hk; omega)).symm
  refine ⟨p, AdicCompletion.ext_evalₐ fun n => ?_⟩
  rw [value, AdicCompletion.evalₐ_liftRingHom _ _ (valueMod_compatible b)]
  change Ideal.Quotient.mk _ (MvPolynomial.eval b (truncTotal n p)) = Ideal.Quotient.mk _ (y n)
  rw [htrunc, map_sum]
  simp_rw [hPz]
  rw [Finset.sum_range_sub, hy0, sub_zero]

/-- Step 4. The completion is a quotient of a ring of power series, so it is Noetherian. -/
theorem completion [IsNoetherianRing R] (I : Ideal R) :
    IsNoetherianRing (AdicCompletion I R) := by
  obtain ⟨s, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
  have hb' : Ideal.span (Set.range b) = I := hb
  subst hb'
  have := severalVariables R s
  exact isNoetherianRing_of_surjective _ _ (value b) (value_surjective b)

end SeveralVariables

/-- ring.completion.noetherian.proof. Over a Noetherian ring (a) the rings of power series in one
variable and in `s` variables are Noetherian, and (b) so is the completion for every ideal. -/
theorem certificate (R : Type*) [CommRing R] [IsNoetherianRing R] :
    (IsNoetherianRing (PowerSeries R) ∧ ∀ s : ℕ, IsNoetherianRing (MvPowerSeries (Fin s) R)) ∧
    ∀ I : Ideal R, IsNoetherianRing (AdicCompletion I R) :=
  ⟨⟨oneVariable R, severalVariables R⟩, completion⟩

end Arche.Lessons.Completion.NoetherianSeries
