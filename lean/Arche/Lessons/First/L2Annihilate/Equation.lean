import Arche.Lessons.First.L2Invariant.Basics
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic

/-! What one polynomial equation says about an operator, and an operator without any equation. -/

namespace Arche.Lessons.First.L2Annihilate.Equation
open Module Polynomial
open Arche.Lessons.First.L2Invariant.Basics (Eigenvalue)

section Least
variable {K : Type*} [Field K]

/-- `m` is a monic polynomial of least degree in `I`. -/
def Least (I : Ideal K[X]) (m : K[X]) : Prop :=
  m.Monic ∧ m ∈ I ∧ ∀ p ∈ I, p.Monic → m.natDegree ≤ p.natDegree

/-- Dividing a nonzero polynomial by its leading coefficient keeps it in the ideal. -/
lemma monic_mem {I : Ideal K[X]} {r : K[X]} (hr : r ∈ I) (h0 : r ≠ 0) :
    ∃ p ∈ I, p.Monic ∧ p.natDegree = r.natDegree :=
  ⟨r * C r.leadingCoeff⁻¹, I.mul_mem_right _ hr, monic_mul_leadingCoeff_inv h0,
    natDegree_mul_leadingCoeff_inv r h0⟩

lemma least_exists {I : Ideal K[X]} {f : K[X]} (hf : f ∈ I) (h0 : f ≠ 0) : ∃ m, Least I m := by
  let S : Set ℕ := {n | ∃ p ∈ I, p.Monic ∧ p.natDegree = n}
  have hS : S.Nonempty := ⟨_, monic_mem hf h0⟩
  obtain ⟨m, hm, monic, deg⟩ := Nat.sInf_mem hS
  exact ⟨m, monic, hm, fun p hp hmon => deg ▸ Nat.sInf_le ⟨p, hp, hmon, rfl⟩⟩

/-- Division with remainder: the polynomials of the ideal are the multiples of `m`. -/
lemma least_dvd {I : Ideal K[X]} {m : K[X]} (hm : Least I m) (h : K[X]) : h ∈ I ↔ m ∣ h := by
  constructor
  · intro hh
    have hr : h %ₘ m ∈ I := by
      have : h %ₘ m = h - m * (h /ₘ m) := eq_sub_of_add_eq (modByMonic_add_div h m)
      rw [this]
      exact I.sub_mem hh (I.mul_mem_right _ hm.2.1)
    have r0 : h %ₘ m = 0 := by
      by_contra r0
      obtain ⟨p, hp, monic, deg⟩ := monic_mem hr r0
      have h1 := hm.2.2 p hp monic
      have h2 := natDegree_lt_natDegree r0 (degree_modByMonic_lt h hm.1)
      omega
    exact (modByMonic_eq_zero_iff_dvd hm.1).mp r0
  · rintro ⟨q, rfl⟩
    exact I.mul_mem_right _ hm.2.1

/-- Two monic polynomials that divide each other are equal. -/
lemma monic_eq {m m' : K[X]} (hm : m.Monic) (hm' : m'.Monic) (h : m ∣ m') (h' : m' ∣ m) :
    m = m' :=
  eq_of_monic_of_associated hm hm' (associated_of_dvd_dvd h h')

lemma least_iff {I : Ideal K[X]} {m : K[X]} :
    Least I m ↔ m.Monic ∧ ∀ h, h ∈ I ↔ m ∣ h :=
  ⟨fun hm => ⟨hm.1, least_dvd hm⟩, fun ⟨monic, h⟩ => ⟨monic, (h m).mpr dvd_rfl,
    fun p hp hmon => natDegree_le_of_dvd ((h p).mp hp) hmon.ne_zero⟩⟩

lemma least_unique {I : Ideal K[X]} {m m' : K[X]} (hm : Least I m) (hm' : Least I m') : m = m' :=
  monic_eq hm.1 hm'.1 ((least_dvd hm m').mp hm'.2.1) ((least_dvd hm' m).mp hm.2.1)

end Least

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `m` is a minimal polynomial of `T`: it is monic, and `h(T) = 0` exactly for its multiples. -/
def IsMinimal (T : End K V) (m : K[X]) : Prop := m.Monic ∧ ∀ h : K[X], aeval T h = 0 ↔ m ∣ h

/-- The equations of `T`. -/
noncomputable def equations (T : End K V) : Ideal K[X] := RingHom.ker (aeval T : K[X] →ₐ[K] End K V).toRingHom

lemma mem_equations (T : End K V) (h : K[X]) : h ∈ equations T ↔ aeval T h = 0 := Iff.rfl

lemma isMinimal_iff (T : End K V) (m : K[X]) : IsMinimal T m ↔ Least (equations T) m :=
  (least_iff (I := equations T)).symm

/-- A product of polynomials becomes a composition. -/
lemma aeval_mul_apply (T : End K V) (g h : K[X]) (v : V) :
    aeval T (g * h) v = aeval T g (aeval T h v) := by rw [map_mul]; rfl

/-- Step 1. On an eigenvector `f(T)` is the number `f(l)`. -/
lemma aeval_eigen (T : End K V) {l : K} {v : V} (h : T v = l • v) (f : K[X]) :
    aeval T f v = f.eval l • v := by
  have pow (i : ℕ) : (T ^ i) v = l ^ i • v := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h, smul_smul, pow_succ]
  rw [aeval_eq_sum_range, eval_eq_sum_range, LinearMap.sum_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.smul_apply, pow, smul_smul]

lemma root_of_eigenvalue (T : End K V) {f : K[X]} (hf : aeval T f = 0) {l : K}
    (h : Eigenvalue T l) : f.eval l = 0 := by
  obtain ⟨v, h0, hv⟩ := h
  have := aeval_eigen T hv f
  rw [hf, LinearMap.zero_apply] at this
  exact (smul_eq_zero.mp this.symm).resolve_right h0

/-- Step 2. With `f = c + t h` the inverse is `g(T)` for `g = -c⁻¹ h`. -/
lemma inverse (T : End K V) {f : K[X]} (hf : aeval T f = 0) (h0 : f.eval 0 ≠ 0) :
    ∃ g : K[X], (g = 0 ∨ g.natDegree < f.natDegree) ∧ T * aeval T g = 1 ∧ aeval T g * T = 1 := by
  set c := f.eval 0 with hc
  let h := f.divX
  have split : f = C c + X * h := by
    rw [hc, ← coeff_zero_eq_eval_zero, add_comm, mul_comm]; exact (divX_mul_X_add f).symm
  have left : T * aeval T h = -(algebraMap K (End K V) c) := by
    rw [split, map_add, map_mul, aeval_C, aeval_X] at hf
    exact eq_neg_of_add_eq_zero_right hf
  have comm : aeval T h * T = T * aeval T h := by
    have := congrArg (aeval T) (mul_comm h X)
    simpa only [map_mul, aeval_X] using this
  refine ⟨C (-c⁻¹) * h, ?_, ?_, ?_⟩
  · by_cases hd : f.natDegree = 0
    · left
      have : h = 0 := by
        change f.divX = 0
        rw [eq_C_of_natDegree_eq_zero hd, divX_C]
      rw [this, mul_zero]
    · right
      rw [natDegree_C_mul (neg_ne_zero.mpr (inv_ne_zero h0))]
      change f.divX.natDegree < _
      rw [natDegree_divX_eq_natDegree_tsub_one]
      omega
  · rw [map_mul, aeval_C, ← mul_assoc, ← Algebra.commutes, mul_assoc, left, mul_neg, ← map_mul,
      ← map_neg, neg_mul, neg_neg, inv_mul_cancel₀ h0, map_one]
  · rw [map_mul, aeval_C, mul_assoc, comm, left, mul_neg, ← map_mul,
      ← map_neg, neg_mul, neg_neg, inv_mul_cancel₀ h0, map_one]

lemma bijective_of_inverse {T S : End K V} (h : T * S = 1) (h' : S * T = 1) :
    Function.Bijective T :=
  Function.bijective_iff_has_inverse.mpr
    ⟨S, fun v => LinearMap.congr_fun h' v, fun v => LinearMap.congr_fun h v⟩

/-- Step 3. There is exactly one minimal polynomial. -/
lemma minimal_exists_unique (T : End K V) {f : K[X]} (h0 : f ≠ 0) (hf : aeval T f = 0) :
    ∃! m, IsMinimal T m := by
  obtain ⟨m, hm⟩ := least_exists ((mem_equations T f).mpr hf) h0
  exact ⟨m, (isMinimal_iff T m).mpr hm,
    fun m' hm' => least_unique ((isMinimal_iff T m').mp hm') hm⟩

/-- If the smallest equation loses a factor `t - l`, it fails at some vector. -/
lemma cofactor {T : End K V} {m : K[X]} (hm : IsMinimal T m) {l : K} (hl : m.eval l = 0) :
    ∃ q, m = (X - C l) * q ∧ aeval T q ≠ 0 := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hl
  refine ⟨q, hq, fun h => ?_⟩
  have q0 : q ≠ 0 := by rintro rfl; exact hm.1.ne_zero (by rw [hq, mul_zero])
  have h1 := natDegree_le_of_dvd ((hm.2 q).mp h) q0
  rw [hq, natDegree_mul (X_sub_C_ne_zero l) q0, natDegree_X_sub_C] at h1
  omega

/-- Step 4. The roots of the smallest equation are eigenvalues. -/
lemma eigenvalue_iff_root {T : End K V} {m : K[X]} (hm : IsMinimal T m) (l : K) :
    Eigenvalue T l ↔ m.eval l = 0 := by
  have zero : aeval T m = 0 := (hm.2 m).mpr dvd_rfl
  refine ⟨root_of_eigenvalue T zero, fun hl => ?_⟩
  obtain ⟨q, hq, hT⟩ := cofactor hm hl
  obtain ⟨u, hu⟩ : ∃ u, aeval T q u ≠ 0 := by
    by_contra h; push Not at h; exact hT (LinearMap.ext h)
  refine ⟨aeval T q u, hu, ?_⟩
  have h := aeval_mul_apply T (X - C l) q u
  rw [← hq, zero, map_sub, aeval_X, aeval_C] at h
  exact sub_eq_zero.mp h.symm

/-- Step 5. If `m(0) = 0`, then `T` is neither injective nor surjective. -/
lemma not_injective_not_surjective {T : End K V} {m : K[X]} (hm : IsMinimal T m)
    (h0 : m.eval 0 = 0) : ¬ Function.Injective T ∧ ¬ Function.Surjective T := by
  have zero : aeval T m = 0 := (hm.2 m).mpr dvd_rfl
  obtain ⟨q, hq, hT⟩ := cofactor hm h0
  rw [C_0, sub_zero] at hq
  have first (u : V) : T (aeval T q u) = 0 := by
    have h := aeval_mul_apply T X q u
    rw [← hq, zero, aeval_X] at h
    exact h.symm
  have second (u : V) : aeval T q (T u) = 0 := by
    have h := aeval_mul_apply T q X u
    rw [mul_comm, ← hq, zero, aeval_X] at h
    exact h.symm
  constructor
  · intro inj
    exact hT (LinearMap.ext fun u => inj ((first u).trans (map_zero T).symm))
  · intro surj
    refine hT (LinearMap.ext fun w => ?_)
    obtain ⟨u, rfl⟩ := surj w
    exact second u

/-- The last remark: the operators have dimension `n²`, so the powers of `T` are dependent. -/
lemma finite_equation [FiniteDimensional K V] (T : End K V) :
    finrank K (End K V) = finrank K V ^ 2 ∧ ¬ LinearIndependent K (fun i : ℕ => T ^ i) ∧
      ∃ f : K[X], f ≠ 0 ∧ aeval T f = 0 := by
  have dep : ¬ LinearIndependent K (fun i : ℕ => T ^ i) := fun h =>
    not_finite_iff_infinite.mpr (inferInstanceAs (Infinite ℕ)) h.finite
  refine ⟨by rw [Module.finrank_linearMap, sq], dep, ?_⟩
  rw [linearIndependent_iff'] at dep
  push Not at dep
  obtain ⟨s, g, sum, i, hi, hg⟩ := dep
  refine ⟨∑ j ∈ s, monomial j (g j), fun h => hg ?_, ?_⟩
  · have := congrArg (fun p : K[X] => p.coeff i) h
    simpa [finsetSum_coeff, coeff_monomial, Finsupp.single_apply, hi] using this
  · simpa [aeval_monomial, Algebra.smul_def] using sum

/-- lin.annihilate.equation.proof: parts (a) to (d) for an operator with an equation `f(T) = 0`,
`f ≠ 0`, in any dimension, and the remark that in finite dimension there always is one. -/
theorem equation (T : End K V) :
    (∀ f : K[X], f ≠ 0 → aeval T f = 0 →
      (∀ l, Eigenvalue T l → f.eval l = 0) ∧
      (f.eval 0 ≠ 0 → Function.Bijective T ∧
        ∃ g : K[X], (g = 0 ∨ g.natDegree < f.natDegree) ∧
          T * aeval T g = 1 ∧ aeval T g * T = 1) ∧
      ((∃! m : K[X], m.Monic ∧ ∀ h : K[X], aeval T h = 0 ↔ m ∣ h) ∧
        ∀ m, IsMinimal T m → ∀ l, Eigenvalue T l ↔ m.eval l = 0) ∧
      ∀ m, IsMinimal T m →
        (Function.Injective T ↔ Function.Surjective T) ∧
        (Function.Surjective T ↔ m.eval 0 ≠ 0)) ∧
    (FiniteDimensional K V → finrank K (End K V) = finrank K V ^ 2 ∧
      ¬ LinearIndependent K (fun i : ℕ => T ^ i) ∧ ∃ f : K[X], f ≠ 0 ∧ aeval T f = 0) := by
  refine ⟨fun f h0 hf => ⟨fun l => root_of_eigenvalue T hf, fun hc => ?_,
    ⟨minimal_exists_unique T h0 hf, fun m hm => eigenvalue_iff_root hm⟩, fun m hm => ?_⟩,
    fun _ => finite_equation T⟩
  · obtain ⟨g, deg, h, h'⟩ := inverse T hf hc
    exact ⟨bijective_of_inverse h h', g, deg, h, h'⟩
  · have bij (h : m.eval 0 ≠ 0) : Function.Bijective T := by
      obtain ⟨g, -, h, h'⟩ := inverse T ((hm.2 m).mpr dvd_rfl) h
      exact bijective_of_inverse h h'
    have inj : Function.Injective T → m.eval 0 ≠ 0 :=
      fun h h0 => (not_injective_not_surjective hm h0).1 h
    have surj : Function.Surjective T → m.eval 0 ≠ 0 :=
      fun h h0 => (not_injective_not_surjective hm h0).2 h
    exact ⟨⟨fun h => (bij (inj h)).2, fun h => (bij (surj h)).1⟩, surj, fun h => (bij h).2⟩

section Variable

/-- Multiplication by `t` on `K[t]`. -/
noncomputable def times (K : Type*) [Field K] : End K K[X] := LinearMap.mulLeft K X

/-- Applied to `g`, the operator `f(T)` multiplies by `f`. -/
lemma aeval_times (f g : K[X]) : aeval (times K) f g = f * g := by
  have pow (i : ℕ) : (times K ^ i) g = X ^ i * g := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_assoc]; rfl
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, add_mul]
  | monomial i a =>
    rw [aeval_monomial, mul_apply_eq_comp, pow, Module.algebraMap_end_apply,
      ← C_mul_X_pow_eq_monomial, smul_eq_C_mul, mul_assoc]

/-- lin.annihilate.false-always.witness: over every field, multiplication by `t` on `K[t]` has no
equation. Then the true statement in finite dimension, that every vector of the example is
`f(T)1`, and that for any operator without an equation `f ↦ f(T)` embeds `K[t]` in the operators. -/
theorem false_always (K : Type*) [Field K] :
    ((∀ f g : K[X], aeval (times K) f g = f * g) ∧ (∀ f : K[X], aeval (times K) f 1 = f) ∧
      (∀ f : K[X], aeval (times K) f = 0 → f = 0) ∧
      ¬ ∃ f : K[X], f ≠ 0 ∧ aeval (times K) f = 0) ∧
    (∀ (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : End K V),
      ∃ f : K[X], f ≠ 0 ∧ aeval T f = 0) ∧
    (∀ g : K[X], ∃ f : K[X], aeval (times K) f 1 = g) ∧
    ∀ (V : Type*) [AddCommGroup V] [Module K V] (T : End K V),
      (¬ ∃ f : K[X], f ≠ 0 ∧ aeval T f = 0) →
        Function.Injective (aeval T : K[X] →ₐ[K] End K V) := by
  have one (f : K[X]) : aeval (times K) f 1 = f := by rw [aeval_times, mul_one]
  have none (f : K[X]) (h : aeval (times K) f = 0) : f = 0 := by
    rw [← one f, h, LinearMap.zero_apply]
  refine ⟨⟨aeval_times, one, none, fun ⟨f, h0, h⟩ => h0 (none f h)⟩,
    fun V _ _ _ T => (finite_equation T).2.2, fun g => ⟨g, one g⟩, fun V _ _ T h => ?_⟩
  refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
  by_contra h0
  exact h ⟨f, h0, hf⟩

end Variable

end Arche.Lessons.First.L2Annihilate.Equation
