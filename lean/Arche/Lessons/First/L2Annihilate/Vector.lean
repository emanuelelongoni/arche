import Arche.Lessons.First.L2Annihilate.Equation
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! The minimal polynomial of one vector, a vector that knows the minimal polynomial of the
operator, and differentiation, where every vector has an equation and the operator has none. -/

namespace Arche.Lessons.First.L2Annihilate.Vector
open Module Polynomial
open Arche.Lessons.First.L2Annihilate.Equation

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `m` is a monic polynomial of least degree with `m(T)v = 0`. -/
def VectorMinimal (T : End K V) (v : V) (m : K[X]) : Prop :=
  m.Monic ∧ aeval T m v = 0 ∧ ∀ p : K[X], aeval T p v = 0 → p.Monic → m.natDegree ≤ p.natDegree

/-- The polynomials that annihilate `v`. -/
noncomputable def killers (T : End K V) (v : V) : Ideal K[X] where
  carrier := {p | aeval T p v = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq
    change aeval T (p + q) v = 0
    rw [map_add, LinearMap.add_apply, hp, hq, add_zero]
  smul_mem' := by
    intro q p hp
    change aeval T (q * p) v = 0
    rw [aeval_mul_apply, hp, map_zero]

/-- Step 1, division with remainder: the annihilating polynomials are the multiples of `m`. -/
lemma kills_iff {T : End K V} {v : V} {m : K[X]} (hm : VectorMinimal T v m) (h : K[X]) :
    aeval T h v = 0 ↔ m ∣ h := least_dvd (I := killers T v) hm h

lemma of_kills_iff {T : End K V} {v : V} {m : K[X]} (monic : m.Monic)
    (h : ∀ h : K[X], aeval T h v = 0 ↔ m ∣ h) : VectorMinimal T v m :=
  (least_iff (I := killers T v)).mpr ⟨monic, h⟩

lemma exists_unique_of {T : End K V} {v : V} {f : K[X]} (h0 : f ≠ 0) (hf : aeval T f v = 0) :
    ∃! m, VectorMinimal T v m := by
  obtain ⟨m, hm⟩ := least_exists (I := killers T v) hf h0
  exact ⟨m, hm, fun m' hm' => least_unique (I := killers T v) hm' hm⟩

lemma zero_vector (T : End K V) : VectorMinimal T 0 1 :=
  ⟨monic_one, map_zero _, fun p _ _ => by simp⟩

/-- Step 1: a relation between `v, …, T^(k-1) v` would be an equation of smaller degree. -/
lemma independent {T : End K V} {v : V} {m : K[X]} (hm : VectorMinimal T v m) :
    LinearIndependent K (fun i : Fin m.natDegree => (T ^ (i : ℕ)) v) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  let p : K[X] := ∑ i : Fin m.natDegree, C (g i) * X ^ (i : ℕ)
  have hp : aeval T p v = 0 := by
    rw [← hg]
    simp [p, map_sum, LinearMap.sum_apply, mul_apply_eq_comp, Module.algebraMap_end_apply]
  have deg : p.degree < m.degree := by
    rw [degree_eq_natDegree hm.1.ne_zero]
    exact degree_sum_fin_lt g
  have p0 : p = 0 := eq_zero_of_dvd_of_degree_lt ((kills_iff hm p).mp hp) deg
  have := congrArg (fun q : K[X] => q.coeff i) p0
  simpa [p, finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj] using this

/-- Step 1: every `h(T)v` is `r(T)v` for the remainder `r` of `h`, so the first `k` vectors
span all of them. -/
lemma span_eq {T : End K V} {v : V} {m : K[X]} (hm : VectorMinimal T v m) :
    Submodule.span K (Set.range fun i : ℕ => (T ^ i) v) =
      Submodule.span K (Set.range fun i : Fin m.natDegree => (T ^ (i : ℕ)) v) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    let r : K[X] := X ^ i %ₘ m
    have same : (T ^ i) v = aeval T r v := by
      have h := congrArg (fun p : K[X] => aeval T p v) (modByMonic_add_div (X ^ i) m)
      simp only [map_add, LinearMap.add_apply, map_pow, aeval_X] at h
      rw [(kills_iff hm _).mpr (dvd_mul_right m _), add_zero] at h
      exact h.symm
    have deg : r.degree < m.natDegree := by
      rw [← degree_eq_natDegree hm.1.ne_zero]; exact degree_modByMonic_lt _ hm.1
    change (T ^ i) v ∈ _
    rw [same, aeval_def, eval₂_eq_sum, sum_def, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun j hj => ?_
    have hjm : j < m.natDegree := by exact_mod_cast (le_degree_of_mem_supp j hj).trans_lt deg
    rw [mul_apply_eq_comp, Module.algebraMap_end_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hjm⟩, rfl⟩)
  · exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩)

lemma dimension {T : End K V} {v : V} {m : K[X]} (hm : VectorMinimal T v m) :
    finrank K (Submodule.span K (Set.range fun i : ℕ => (T ^ i) v)) = m.natDegree := by
  rw [span_eq hm, finrank_span_eq_card (independent hm), Fintype.card_fin]

/-- Step 2. Coprime equations are multiplied. -/
lemma coprime_add {T : End K V} {v w : V} {a b : K[X]} (ha : VectorMinimal T v a)
    (hb : VectorMinimal T w b) (hab : IsCoprime a b) : VectorMinimal T (v + w) (a * b) := by
  -- if `h` annihilates `v + w`, then `b h` annihilates `v`, and `a` divides `h`
  have half {v w : V} {a b : K[X]} (ha : VectorMinimal T v a) (hb : VectorMinimal T w b)
      (hab : IsCoprime a b) {h : K[X]} (hh : aeval T h (v + w) = 0) : a ∣ h := by
    have hw : aeval T (b * h) w = 0 := (kills_iff hb _).mpr (dvd_mul_right b h)
    have hv : aeval T (b * h) (v + w) = 0 := by rw [aeval_mul_apply, hh, map_zero]
    rw [map_add, hw, add_zero] at hv
    exact hab.dvd_of_dvd_mul_left ((kills_iff ha _).mp hv)
  refine of_kills_iff (ha.1.mul hb.1) fun h => ⟨fun hh => ?_, fun hh => ?_⟩
  · exact hab.mul_dvd (half ha hb hab hh) (half hb ha hab.symm (by rwa [add_comm]))
  · rw [map_add, (kills_iff ha h).mpr ((dvd_mul_right a b).trans hh),
      (kills_iff hb h).mpr ((dvd_mul_left b a).trans hh), add_zero]

/-- Step 3, one prime: if `m = p^(e+1) c` and `p` is irreducible, then `v = c(T)u` has the minimal
polynomial `p^(e+1)`, for a vector `u` with `(m/p)(T)u ≠ 0`. -/
lemma prime_power {T : End K V} {m p c : K[X]} {e : ℕ} (hm : IsMinimal T m) (hp : Irreducible p)
    (monic : p.Monic) (split : m = p ^ (e + 1) * c) : ∃ v, VectorMinimal T v (p ^ (e + 1)) := by
  have hm' : m = p * (p ^ e * c) := by rw [split, pow_succ']; ring
  have q0 : p ^ e * c ≠ 0 := by
    intro h; exact hm.1.ne_zero (by rw [hm', h, mul_zero])
  have notMultiple : ¬ m ∣ p ^ e * c := by
    intro h
    have h1 := natDegree_le_of_dvd h q0
    rw [hm', natDegree_mul hp.ne_zero q0] at h1
    have := hp.natDegree_pos
    omega
  obtain ⟨u, hu⟩ : ∃ u, aeval T (p ^ e * c) u ≠ 0 := by
    by_contra h; push Not at h
    exact notMultiple ((hm.2 _).mp (LinearMap.ext h))
  let v := aeval T c u
  have kills : aeval T (p ^ (e + 1)) v = 0 := by
    rw [← aeval_mul_apply, ← split, (hm.2 m).mpr dvd_rfl, LinearMap.zero_apply]
  have not_kills : aeval T (p ^ e) v ≠ 0 := by rwa [← aeval_mul_apply]
  obtain ⟨a, ha, -⟩ := exists_unique_of (monic.pow (e + 1)).ne_zero kills
  obtain ⟨i, hi, assoc⟩ := (dvd_prime_pow hp.prime _).mp ((kills_iff ha _).mp kills)
  have ai : a = p ^ i := eq_of_monic_of_associated ha.1 (monic.pow i) assoc
  have ie : i = e + 1 := by
    by_contra hne
    exact not_kills ((kills_iff ha _).mpr (ai ▸ pow_dvd_pow p (by omega)))
  exact ⟨v, by rw [← ie, ← ai]; exact ha⟩

/-- Step 3. Some vector knows the whole equation: add one vector for each prime power. -/
lemma cyclic_vector {T : End K V} {m : K[X]} (hm : IsMinimal T m) :
    ∃ v, VectorMinimal T v m := by
  classical
  let F := UniqueFactorizationMonoid.normalizedFactors m
  have prod : ∏ p ∈ F.toFinset, p ^ F.count p = m := by
    rw [← Finset.prod_multiset_count]
    rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq hm.1.ne_zero, hm.1.normalize_eq_self]
  have irr {p : K[X]} (hp : p ∈ F) : Irreducible p :=
    UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp
  have mon {p : K[X]} (hp : p ∈ F) : p.Monic := by
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor p hp]
    exact monic_normalize (irr hp).ne_zero
  have parts (p : K[X]) (hp : p ∈ F) : ∃ v, VectorMinimal T v (p ^ F.count p) := by
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (Multiset.count_ne_zero.mpr hp)
    rw [he]
    refine prime_power (c := ∏ q ∈ F.toFinset.erase p, q ^ F.count q) hm (irr hp) (mon hp) ?_
    rw [← Nat.succ_eq_add_one, ← he, Finset.mul_prod_erase _ (fun q => q ^ F.count q)
      (Multiset.mem_toFinset.mpr hp), prod]
  choose! w hw using parts
  have sums (s : Finset K[X]) : s ⊆ F.toFinset →
      VectorMinimal T (∑ p ∈ s, w p) (∏ p ∈ s, p ^ F.count p) := by
    induction s using Finset.induction_on with
    | empty => intro _; simpa using zero_vector T
    | insert p s hps ih =>
      intro hs
      have hp : p ∈ F := Multiset.mem_toFinset.mp (hs (Finset.mem_insert_self p s))
      have hs' : s ⊆ F.toFinset := (Finset.subset_insert p s).trans hs
      rw [Finset.sum_insert hps, Finset.prod_insert hps]
      refine coprime_add (hw p hp) (ih hs') (IsCoprime.prod_right fun q hq => ?_)
      have hqF : q ∈ F := Multiset.mem_toFinset.mp (hs' hq)
      refine IsCoprime.pow ((irr hp).coprime_iff_not_dvd.mpr fun hd => ?_)
      have : p = q := eq_of_monic_of_associated (mon hp) (mon hqF)
        ((irr hp).associated_of_dvd (irr hqF) hd)
      exact hps (this ▸ hq)
  exact ⟨_, prod ▸ sums _ subset_rfl⟩

/-- Step 4, first sentence: `v, …, T^(n-1) v` is a basis exactly when the degree is `n`. -/
lemma basis_iff [FiniteDimensional K V] {n : ℕ} (hn : finrank K V = n) {T : End K V} {v : V}
    {m : K[X]} (hm : VectorMinimal T v m) :
    (∃ b : Basis (Fin n) K V, ∀ i, b i = (T ^ (i : ℕ)) v) ↔ m.natDegree = n := by
  constructor
  · rintro ⟨b, hb⟩
    rw [← dimension hm, ← hn]
    have : Submodule.span K (Set.range fun i : ℕ => (T ^ i) v) = ⊤ := by
      rw [eq_top_iff, ← b.span_eq]
      exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i, (hb i).symm⟩)
    rw [this, finrank_top]
  · rintro rfl
    have top : Submodule.span K (Set.range fun i : Fin m.natDegree => (T ^ (i : ℕ)) v) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card (independent hm), Fintype.card_fin, hn])
    exact ⟨Basis.mk (independent hm) top.ge, fun i => Basis.mk_apply _ _ i⟩

/-- lin.annihilate.vector.proof: the minimal polynomials of the operator and of each vector exist
and are unique, that of `0` is `1`, and parts (a), (b), (c), (d) hold. -/
theorem vector [FiniteDimensional K V] (n : ℕ) (hn : finrank K V = n) (T : End K V) :
    (∃! m, IsMinimal T m) ∧ (∀ v, ∃! m, VectorMinimal T v m) ∧ VectorMinimal T 0 1 ∧
    ∀ m, IsMinimal T m →
      (∀ v a, VectorMinimal T v a → (∀ h : K[X], aeval T h v = 0 ↔ a ∣ h) ∧ a ∣ m ∧
        finrank K (Submodule.span K (Set.range fun i : ℕ => (T ^ i) v)) = a.natDegree) ∧
      (∀ v w a b, VectorMinimal T v a → VectorMinimal T w b → IsCoprime a b →
        VectorMinimal T (v + w) (a * b)) ∧
      (∃ v, VectorMinimal T v m) ∧
      ((∃ v, ∃ b : Basis (Fin n) K V, ∀ i, b i = (T ^ (i : ℕ)) v) ↔ m = T.charpoly) := by
  obtain ⟨f, f0, hf⟩ := (finite_equation T).2.2
  have each (v : V) : ∃! m, VectorMinimal T v m :=
    exists_unique_of f0 (by rw [hf, LinearMap.zero_apply])
  refine ⟨minimal_exists_unique T f0 hf, each, zero_vector T, fun m hm => ?_⟩
  have divides {v : V} {a : K[X]} (ha : VectorMinimal T v a) : a ∣ m :=
    (kills_iff ha m).mp (by rw [(hm.2 m).mpr dvd_rfl, LinearMap.zero_apply])
  refine ⟨fun v a ha => ⟨kills_iff ha, divides ha, dimension ha⟩,
    fun v w a b => coprime_add, cyclic_vector hm, ?_⟩
  -- Step 4
  have cayley : m ∣ T.charpoly := (hm.2 _).mp T.aeval_self_charpoly
  have monic : T.charpoly.Monic := T.charpoly_monic
  have deg : T.charpoly.natDegree = n := by rw [T.charpoly_natDegree, hn]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨a, ha, -⟩ := each v
    have da : a.natDegree = n := (basis_iff hn ha).mp hv
    have := natDegree_le_of_dvd (divides ha) hm.1.ne_zero
    exact (eq_of_monic_of_dvd_of_natDegree_le hm.1 monic cayley (by omega)).symm
  · intro h
    obtain ⟨v, hv⟩ := cyclic_vector hm
    exact ⟨v, (basis_iff hn hv).mpr (by rw [h, deg])⟩

section Derivative

/-- Differentiation on `ℚ[x]`. -/
noncomputable def D : End ℚ ℚ[X] := derivative

lemma D_pow (i : ℕ) (v : ℚ[X]) : (D ^ i) v = derivative^[i] v := by
  rw [pow_apply_eq_iterate]; rfl

/-- The constant term of `D^i x^k`. -/
lemma constant_term (i k : ℕ) :
    ((D ^ i) (X ^ k)).coeff 0 = if i = k then (k.factorial : ℚ) else 0 := by
  rw [D_pow, coeff_iterate_derivative, coeff_X_pow, zero_add]
  split_ifs with h
  · subst h; simp [Nat.descFactorial_self]
  · simp

/-- The constant term of `f(D) x^k` is `c_k k!`. -/
lemma constant_term_aeval (f : ℚ[X]) (k : ℕ) :
    (aeval D f (X ^ k)).coeff 0 = f.coeff k * k.factorial := by
  rw [aeval_def, eval₂_eq_sum, sum_def, LinearMap.sum_apply, finsetSum_coeff]
  simp only [mul_apply_eq_comp, Module.algebraMap_end_apply, smul_eq_C_mul, coeff_C_mul, constant_term,
    mul_ite, mul_zero, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, zero_mul]

lemma vanish {v : ℚ[X]} {d : ℕ} (h : v.natDegree ≤ d) : (D ^ (d + 1)) v = 0 := by
  rw [D_pow]; exact iterate_derivative_eq_zero (Nat.lt_succ_of_le h)

lemma no_equation {f : ℚ[X]} (h : aeval D f = 0) : f = 0 := by
  ext k
  have := constant_term_aeval f k
  rw [h, LinearMap.zero_apply, coeff_zero] at this
  rw [coeff_zero]
  exact (mul_eq_zero.mp this.symm).resolve_right (by exact_mod_cast k.factorial_ne_zero)

/-- The true statement: a product of equations of generators is an equation of the operator. -/
lemma finitely_many (T : End K V) {k : ℕ} (v : Fin k → V) (f : Fin k → K[X])
    (h0 : ∀ j, f j ≠ 0) (hf : ∀ j, aeval T (f j) (v j) = 0)
    (span : Submodule.span K (Set.range fun q : Fin k × ℕ => (T ^ q.2) (v q.1)) = ⊤) :
    ∏ j, f j ≠ 0 ∧ aeval T (∏ j, f j) = 0 := by
  refine ⟨Finset.prod_ne_zero_iff.mpr fun j _ => h0 j, LinearMap.ext_on_range span ?_⟩
  rintro ⟨j, i⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem f (Finset.mem_univ j)
  -- the product commutes with the powers of `T`
  have comm : (∏ j, f j) * X ^ i = X ^ i * (c * f j) := by rw [hc]; ring
  have := congrArg (fun p : K[X] => aeval T p (v j)) comm
  simp only [aeval_mul_apply, hf j, map_zero, map_pow, aeval_X] at this
  exact this

/-- lin.annihilate.false-vector-by-vector.witness: for differentiation on `ℚ[x]` every vector has
an equation and the operator has none. Then: finitely many vectors have a common nonzero multiple
of their polynomials and all vectors together have not; and the true statement for an operator with
finitely many generators. The last part: although `D` has no equation, no linear map from `ℚ[t]`
that turns multiplication by `t` into `D` is injective. -/
theorem false_vector_by_vector :
    ((∀ (d : ℕ) (v : ℚ[X]), v.natDegree ≤ d →
        (D ^ (d + 1)) v = 0 ∧ aeval D (X ^ (d + 1) : ℚ[X]) v = 0) ∧
      (∀ v, ∃ f : ℚ[X], f ≠ 0 ∧ aeval D f v = 0) ∧
      (∀ i k : ℕ, ((D ^ i) (X ^ k)).coeff 0 = if i = k then (k.factorial : ℚ) else 0) ∧
      (∀ (f : ℚ[X]) (k : ℕ), (aeval D f (X ^ k)).coeff 0 = f.coeff k * k.factorial) ∧
      (∀ f : ℚ[X], aeval D f = 0 → f = 0) ∧
      ¬ ∃ f : ℚ[X], f ≠ 0 ∧ ∀ v, aeval D f v = 0) ∧
    ((∀ s : Finset ℚ[X], ∃ f : ℚ[X], f ≠ 0 ∧ ∀ v ∈ s, aeval D f v = 0) ∧
      ∀ h : ℚ[X], (∀ v a, VectorMinimal D v a → a ∣ h) → h = 0) ∧
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (T : End K V) (k : ℕ)
      (v : Fin k → V) (f : Fin k → K[X]), (∀ j, f j ≠ 0) → (∀ j, aeval T (f j) (v j) = 0) →
      Submodule.span K (Set.range fun q : Fin k × ℕ => (T ^ q.2) (v q.1)) = ⊤ →
      ∏ j, f j ≠ 0 ∧ aeval T (∏ j, f j) = 0) ∧
    ∀ J : ℚ[X] →ₗ[ℚ] ℚ[X], (∀ g, J (X * g) = D (J g)) → ¬ Function.Injective J := by
  have eqn {d : ℕ} {v : ℚ[X]} (h : v.natDegree ≤ d) : aeval D (X ^ (d + 1) : ℚ[X]) v = 0 := by
    rw [map_pow, aeval_X, vanish h]
  have each (v : ℚ[X]) : ∃ f : ℚ[X], f ≠ 0 ∧ aeval D f v = 0 :=
    ⟨X ^ (v.natDegree + 1), pow_ne_zero _ X_ne_zero, eqn le_rfl⟩
  refine ⟨⟨fun d v h => ⟨vanish h, eqn h⟩, each, constant_term, constant_term_aeval,
    fun f => no_equation, fun ⟨f, h0, h⟩ => h0 (no_equation (LinearMap.ext h))⟩,
    ⟨fun s => ?_, fun h hh => ?_⟩, fun K V _ _ _ T k v f => finitely_many T v f, ?_⟩
  · choose f h0 hf using each
    refine ⟨∏ v ∈ s, f v, Finset.prod_ne_zero_iff.mpr fun v _ => h0 v, fun v hv => ?_⟩
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem f hv
    rw [hc, mul_comm, aeval_mul_apply, hf, map_zero]
  · refine no_equation (LinearMap.ext fun v => ?_)
    obtain ⟨f, f0, hf⟩ := each v
    obtain ⟨a, ha, -⟩ := exists_unique_of f0 hf
    exact (kills_iff ha h).mpr (hh v a ha)
  · intro J hJ inj
    have pow (i : ℕ) : J (X ^ i) = (D ^ i) (J 1) := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ', hJ, ih, pow_succ', mul_apply_eq_comp]
    have h := (pow ((J 1).natDegree + 1)).trans (vanish le_rfl)
    exact pow_ne_zero _ X_ne_zero (inj (h.trans (map_zero J).symm))

end Derivative

end Arche.Lessons.First.L2Annihilate.Vector
