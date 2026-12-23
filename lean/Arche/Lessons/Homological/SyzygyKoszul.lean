import Arche.Lessons.Homological.SharedB
import Arche.Lessons.Homological.Polynomial
import Arche.Lessons.Homological.Balance

/-! # Hilbert's syzygy theorem by the Koszul complex -/

noncomputable section

namespace Arche.Lessons.Homological.SyzygyKoszul

open Function TensorProduct MvPolynomial SharedA SharedB Koszul

universe u v w

variable {k : Type u} [Field k] {n : ℕ}

/-! ### Step 2. A minimal resolution -/

/-- A module of the resolution with the kernel that has to be covered next. -/
structure Stage (k : Type u) [Field k] (n : ℕ) where
  r : ℕ
  e : Fin r → ℕ
  K : Submodule (Poly k n) (Fin r → Poly k n)
  stable : ∀ a, ∀ v ∈ K, (free k n e).P a v ∈ K

/-- The kernel is graded and has finitely many generators by Hilbert's basis theorem. So it is
covered without superfluous generators. -/
theorem next (s : Stage k n) : ∃ (r : ℕ) (e : Fin r → ℕ)
    (d : (Fin r → Poly k n) →ₗ[Poly k n] (Fin s.r → Poly k n)), LinearMap.range d = s.K ∧
      (∀ a v, d ((free k n e).P a v) = (free k n s.e).P a (d v)) ∧
      LinearMap.ker d ≤ mM k n (Fin r → Poly k n) := by
  obtain ⟨r, e, ε, hε, hP, hker⟩ := cover ((free k n s.e).sub s.K s.stable)
  refine ⟨r, e, s.K.subtype ∘ₗ ε, ?_, fun a v => congrArg Subtype.val (hP a v), fun v hv =>
    hker v (Subtype.ext hv)⟩
  rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hε, Submodule.map_top,
    Submodule.range_subtype]

def nextRank (s : Stage k n) : ℕ := (next s).choose
def nextDeg (s : Stage k n) : Fin (nextRank s) → ℕ := (next s).choose_spec.choose
def nextMap (s : Stage k n) : (Fin (nextRank s) → Poly k n) →ₗ[Poly k n] (Fin s.r → Poly k n) :=
  (next s).choose_spec.choose_spec.choose

theorem nextMap_spec (s : Stage k n) : LinearMap.range (nextMap s) = s.K ∧
    (∀ a v, nextMap s ((free k n (nextDeg s)).P a v) = (free k n s.e).P a (nextMap s v)) ∧
      LinearMap.ker (nextMap s) ≤ mM k n (Fin (nextRank s) → Poly k n) :=
  (next s).choose_spec.choose_spec.choose_spec

def step (s : Stage k n) : Stage k n where
  r := nextRank s
  e := nextDeg s
  K := LinearMap.ker (nextMap s)
  stable := ker_stable _ _ _ (nextMap_spec s).2.1

/-- Repeat this with the kernel. -/
def seq (s : Stage k n) : ℕ → Stage k n
  | 0 => s
  | i + 1 => step (seq s i)

theorem seq_minimal (s : Stage k n) (h : s.K ≤ mM k n _) : ∀ i, (seq s i).K ≤ mM k n _
  | 0 => h
  | i + 1 => (nextMap_spec (seq s i)).2.2

/-- Step 2. A resolution by graded free modules of finite rank in which every map has its image in
`𝔪F`. -/
theorem minimal_resolution {M : Type u} [AddCommGroup M] [Module (Poly k n) M]
    [Module.Finite (Poly k n) M] (G : Grading k n M) :
    ∃ (rank : ℕ → ℕ) (deg : ∀ i, Fin (rank i) → ℕ)
      (d : ∀ i, (Fin (rank (i + 1)) → Poly k n) →ₗ[Poly k n] (Fin (rank i) → Poly k n))
      (ε : (Fin (rank 0) → Poly k n) →ₗ[Poly k n] M),
      Surjective ε ∧ Exact (d 0) ε ∧ (∀ i, Exact (d (i + 1)) (d i)) ∧
      (∀ a v, ε ((free k n (deg 0)).P a v) = G.P a (ε v)) ∧
      (∀ i a v, d i ((free k n (deg (i + 1))).P a v) = (free k n (deg i)).P a (d i v)) ∧
      ∀ i, LinearMap.range (d i) ≤ mM k n _ := by
  obtain ⟨r, e, ε, hε, hP, hker⟩ := cover G
  let s : Stage k n := ⟨r, e, LinearMap.ker ε, ker_stable _ _ _ hP⟩
  have h₀ : Exact (nextMap s) ε := LinearMap.exact_iff.mpr (nextMap_spec s).1.symm
  have h₁ : ∀ i, Exact (nextMap (step (seq s i))) (nextMap (seq s i)) := fun i =>
    LinearMap.exact_iff.mpr (nextMap_spec (step (seq s i))).1.symm
  exact ⟨fun i => (seq s i).r, fun i => (seq s i).e, fun i => nextMap (seq s i), ε, hε, h₀, h₁,
    hP, fun i => (nextMap_spec (seq s i)).2.1, fun i =>
      (nextMap_spec (seq s i)).1.le.trans (seq_minimal s hker i)⟩

/-! ### Step 3. Its length -/

/-- A map with values in `𝔪F` becomes `0` after `- ⊗ k`. -/
theorem tensor_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module (Poly k n) A]
    [Module (Poly k n) B] (f : A →ₗ[Poly k n] B) (hf : LinearMap.range f ≤ mM k n B) :
    f.rTensor (Polynomial.Residue k n) = 0 := by
  refine TensorProduct.ext' fun a t => ?_
  obtain ⟨g, hg⟩ := mem_part.mp (hf ⟨a, rfl⟩)
  rw [LinearMap.rTensor_tmul, ← hg, sum_tmul, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ t
  rw [smul_tmul, ← Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero _).mpr, tmul_zero]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- If `F ⊗ k = F/𝔪F` is `0`, then `F = 0`. -/
theorem rank_zero {r : ℕ} (h : Subsingleton ((Fin r → Poly k n) ⊗[Poly k n] Polynomial.Residue k n)) :
    r = 0 := by
  have all : ∀ v : Fin r → Poly k n, v ∈ mM k n (Fin r → Poly k n) := by
    intro v
    let I : Ideal (Poly k n) := Ideal.span (Set.range X)
    have := (TensorProduct.tensorQuotEquivQuotSMul (Fin r → Poly k n) I).symm.toEquiv.subsingleton
    have hv : v ∈ I • (⊤ : Submodule (Poly k n) (Fin r → Poly k n)) :=
      (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ _)
    refine Submodule.smul_le.mpr (fun s hs w _ => ?_) hv
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hs
    rw [Finset.sum_smul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_comm, mul_smul]
    exact X_smul_mem i _
  have zero := (free k n (fun _ : Fin r => 0)).nakayama_zero all
  by_contra hr
  have := congrFun (zero fun _ => 1) ⟨0, Nat.pos_of_ne_zero hr⟩
  exact one_ne_zero this

/-- Step 3. `F_p ⊗ k = Tor_p(M, k) ≅ Tor_p(k, M)`, and this is the homology of a complex that is
`0` beyond the degree `n`. -/
theorem raw (M : Type u) [AddCommGroup M] [Module (Poly k n) M] [Module.Finite (Poly k n) M]
    (G : Grading k n M) : Nonempty (Raw G n) := by
  obtain ⟨rank, deg, d, ε, surj, ex₀, ex, hε, hd, min⟩ := minimal_resolution G
  let P : Resolution.{u, u, u} (Poly k n) M :=
    { X := fun i => Fin (rank i) → Poly k n
      d := d, ε := ε, surj := surj, exact₀ := ex₀, exact := ex }
  refine ⟨⟨rank, deg, d, ε, surj, ex₀, ex, fun p hp => ?_, hε, hd⟩⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  -- `Tor_p(k, M)` vanishes for `p > n`, as the Koszul complex has no terms there
  obtain ⟨balance⟩ := Balance.certificate.{u, u, u, u} M (Polynomial.Residue k n) P
    (Polynomial.koszul k n) (q + 1)
  have := tor_of_length M (Polynomial.koszul_length k n) hp
  have tor : Subsingleton (Tor (Polynomial.Residue k n) P (q + 1)) :=
    balance.toEquiv.subsingleton
  -- `Tor_p(M, k) = F_p ⊗ k`, as all maps are `0`
  apply rank_zero (k := k) (n := n)
  refine ⟨fun x y => ?_⟩
  have low : (P.low (q + 1)).rTensor (Polynomial.Residue k n) = 0 := tensor_zero (d q) (min q)
  have up : (P.d (q + 1)).rTensor (Polynomial.Residue k n) = 0 :=
    tensor_zero (d (q + 1)) (min (q + 1))
  have h : cls ((P.d (q + 1)).rTensor (Polynomial.Residue k n))
      ((P.low (q + 1)).rTensor (Polynomial.Residue k n)) x (by rw [low]; rfl) =
      cls _ _ y (by rw [low]; rfl) := Subsingleton.elim _ _
  obtain ⟨t, ht⟩ := (cls_eq _ _).mp h
  rw [up] at ht
  exact (sub_eq_zero.mp ht.symm)

/-- mod.homological.syzygy.proof-by-koszul. A graded module `M = ⨁ M_d` with finitely many
generators over `S = k[x₁, …, xₙ]` has an exact sequence `0 → F_n → ⋯ → F_0 → M → 0`, where the
`F_i` are free with finite homogeneous bases and all maps preserve degrees. The proof takes a
minimal resolution and computes its ranks by `Tor`. -/
theorem certificate (k : Type u) [Field k] (n : ℕ) (M : Type v) [AddCommGroup M] [Module k M]
    [Module (MvPolynomial (Fin n) k) M] [IsScalarTower k (MvPolynomial (Fin n) k) M]
    [Module.Finite (MvPolynomial (Fin n) k) M] (𝓜 : ℕ → Submodule k M)
    (h𝓜 : DirectSum.IsInternal 𝓜)
    (hX : ∀ (i : Fin n) d, ∀ m ∈ 𝓜 d, (X i : MvPolynomial (Fin n) k) • m ∈ 𝓜 (d + 1)) :
    Nonempty (GradedFreeResolution (n := n) 𝓜 n) :=
  Raw.final 𝓜 h𝓜 hX fun G => small (fun M _ _ _ G => raw M G) G

end Arche.Lessons.Homological.SyzygyKoszul

