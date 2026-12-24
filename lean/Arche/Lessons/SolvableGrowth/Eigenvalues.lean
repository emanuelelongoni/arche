import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Module.PID
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Tactic

/-!
The algebra of step 5 of the proof of `grp.geometric.polynomial-growth`. If small combinations of
the powers of an integral matrix collide for every vector, its eigenvalues are roots of unity.
-/

namespace Arche.Lessons.SolvableGrowth.Eigenvalues

open Matrix Polynomial

variable {d : ℕ}

/-- The vectors `v, Pv, P²v, …` satisfy a relation with coefficients in `{-1, 0, 1}`. -/
def Collides (P : Matrix (Fin d) (Fin d) ℤ) : Prop :=
  ∀ v : Fin d → ℤ, ∃ (m : ℕ) (δ : ℕ → ℤ), (∀ k, |δ k| ≤ 1) ∧ δ m ≠ 0 ∧
    ∑ k ∈ Finset.range (m + 1), δ k • (P ^ k *ᵥ v) = 0

/-- The matrix over the complex numbers. -/
noncomputable def cx (P : Matrix (Fin d) (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℂ :=
  P.map (Int.castRingHom ℂ)

lemma cx_pow (P : Matrix (Fin d) (Fin d) ℤ) (k : ℕ) : cx (P ^ k) = cx P ^ k :=
  Matrix.map_pow P (Int.castRingHom ℂ) k

/-- If the powers collide, no eigenvalue has an absolute value of at least `2`. -/
lemma lt_two {P : Matrix (Fin d) (Fin d) ℤ} (hP : Collides P) {μ : ℂ}
    (hμ : (cx P).charpoly.IsRoot μ) : ‖μ‖ < 2 := by
  by_contra! h2
  -- an additive map `f(v) = u · v` with `f(Pv) = μ f(v)`
  obtain ⟨u, hu, hu2⟩ : ∃ u ≠ 0, u ᵥ* (scalar (Fin d) μ - cx P) = 0 := by
    rw [Matrix.exists_vecMul_eq_zero_iff, ← Matrix.eval_charpoly]; exact hμ
  have hu3 : u ᵥ* cx P = μ • u := by
    rw [vecMul_sub, sub_eq_zero] at hu2
    rw [← hu2]; ext i; simp [Matrix.scalar_apply, vecMul_diagonal, mul_comm]
  let f : (Fin d → ℤ) →+ ℂ :=
    { toFun := fun v => u ⬝ᵥ fun i => (v i : ℂ)
      map_zero' := by simp [dotProduct]
      map_add' := fun v w => by simp [dotProduct, mul_add, Finset.sum_add_distrib] }
  have hf (v : Fin d → ℤ) : f (P *ᵥ v) = μ * f v := by
    have : (fun i => ((P *ᵥ v) i : ℂ)) = cx P *ᵥ fun i => (v i : ℂ) := by
      ext i; simp [mulVec, dotProduct, cx]
    change u ⬝ᵥ (fun i => ((P *ᵥ v) i : ℂ)) = μ * (u ⬝ᵥ fun i => (v i : ℂ))
    rw [this, dotProduct_mulVec, hu3, smul_dotProduct, smul_eq_mul]
  have hfk (v : Fin d → ℤ) (k : ℕ) : f (P ^ k *ᵥ v) = μ ^ k * f v := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, hf, ih]; ring
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  have hv : f (Pi.single i 1) ≠ 0 := by
    have : f (Pi.single i 1) = u i := by
      change ∑ j, u j * ((Pi.single i 1 : Fin d → ℤ) j : ℂ) = u i
      rw [Finset.sum_eq_single i] <;> simp +contextual
    rw [this]; exact hi
  obtain ⟨m, δ, h1, hm, h3⟩ := hP (Pi.single i 1)
  have h4 : ∑ k ∈ Finset.range (m + 1), (δ k : ℂ) * μ ^ k = 0 := by
    have := congrArg f h3
    rw [map_sum, map_zero, Finset.sum_congr rfl fun k _ =>
      show f (δ k • (P ^ k *ᵥ Pi.single i 1)) = (δ k * μ ^ k) * f (Pi.single i 1) by
        rw [map_zsmul, hfk, zsmul_eq_mul, mul_assoc], ← Finset.sum_mul] at this
    exact (mul_eq_zero.1 this).resolve_right hv
  -- compare the largest power with the sum of the others
  have h5 : ‖μ‖ ^ m ≤ ∑ k ∈ Finset.range m, ‖μ‖ ^ k := by
    rw [Finset.sum_range_succ, add_comm, add_eq_zero_iff_eq_neg] at h4
    have h6 : (1 : ℝ) ≤ ‖(δ m : ℂ)‖ := by
      rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hm
    calc ‖μ‖ ^ m ≤ ‖(δ m : ℂ)‖ * ‖μ‖ ^ m := le_mul_of_one_le_left (by positivity) h6
      _ = ‖(δ m : ℂ) * μ ^ m‖ := by rw [norm_mul, norm_pow]
      _ ≤ ∑ k ∈ Finset.range m, ‖(δ k : ℂ) * μ ^ k‖ := by
        rw [h4, norm_neg]; exact norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun k _ => by
        rw [norm_mul, norm_pow]
        refine mul_le_of_le_one_left (by positivity) ?_
        rw [Complex.norm_intCast]; exact_mod_cast h1 k
  have h7 := geom_sum_mul ‖μ‖ m
  have h8 : 0 ≤ ∑ k ∈ Finset.range m, ‖μ‖ ^ k := by positivity
  nlinarith

/-- All eigenvalues of `P` have the absolute value `1`, if all powers of `P` collide. -/
lemma norm_eq_one {P : Matrix (Fin d) (Fin d) ℤ} (hu : IsUnit P)
    (hP : ∀ p, 1 ≤ p → Collides (P ^ p)) {μ : ℂ} (hμ : (cx P).charpoly.IsRoot μ) : ‖μ‖ = 1 := by
  -- none is greater than one, because a power would be at least two
  have hle : ∀ ν ∈ (cx P).charpoly.roots, ‖ν‖ ≤ 1 := by
    intro ν hν
    by_contra! h1
    obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt 2 h1
    have hp0 : 1 ≤ p := by
      rcases Nat.eq_zero_or_pos p with rfl | h
      · norm_num at hp
      · exact h
    have hroot : (cx (P ^ p)).charpoly.IsRoot (ν ^ p) := by
      rw [cx_pow, ← Matrix.mem_spectrum_iff_isRoot_charpoly]
      exact spectrum.pow_mem_pow _ _
        (Matrix.mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots hν))
    have := lt_two (hP p hp0) hroot
    rw [norm_pow] at this; linarith
  -- the product of all is `± 1`
  have hdet : ‖((cx P).charpoly.roots).prod‖ = 1 := by
    rw [← Matrix.det_eq_prod_roots_charpoly]
    have h1 : (cx P).det = (P.det : ℂ) := ((Int.castRingHom ℂ).map_det P).symm
    rw [h1, Complex.norm_intCast]
    have := Int.isUnit_iff.1 ((Matrix.isUnit_iff_isUnit_det _).1 hu)
    rcases this with h | h <;> simp [h]
  have hmem : μ ∈ (cx P).charpoly.roots := (mem_roots (charpoly_monic _).ne_zero).2 hμ
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hmem
  have hs1 : ‖s.prod‖ ≤ 1 := by
    have : ∀ s : Multiset ℂ, (∀ ν ∈ s, ‖ν‖ ≤ 1) → ‖s.prod‖ ≤ 1 := by
      intro s
      induction s using Multiset.induction with
      | empty => simp
      | cons a s ih =>
        intro h
        rw [Multiset.prod_cons, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (h a (by simp))).trans
          (ih fun ν hν => h ν (by simp [hν]))
    exact this s fun ν hν => hle ν (hs ▸ Multiset.mem_cons_of_mem hν)
  rw [hs, Multiset.prod_cons, norm_mul] at hdet
  refine le_antisymm (hle μ hmem) ?_
  nlinarith [norm_nonneg μ]

/-- The eigenvalues are roots of unity: only finitely many characteristic polynomials occur among
the powers of `P`, because their integral coefficients are bounded. -/
lemma root_of_unity {P : Matrix (Fin d) (Fin d) ℤ} (hu : IsUnit P)
    (hP : ∀ p, 1 ≤ p → Collides (P ^ p)) {μ : ℂ} (hμ : (cx P).charpoly.IsRoot μ) :
    ∃ q, 1 ≤ q ∧ μ ^ q = 1 := by
  classical
  have hbound (k : ℕ) (hk : 1 ≤ k) (i : ℕ) :
      (P ^ k).charpoly.coeff i ∈ Set.Icc (-(d.choose (d / 2) : ℤ)) (d.choose (d / 2)) := by
    have h1 : (cx (P ^ k)).charpoly = (P ^ k).charpoly.map (Int.castRingHom ℂ) :=
      Matrix.charpoly_map _ _
    have h2 := coeff_bdd_of_roots_le (B := 1) (d := d) (RingHom.id ℂ)
      (p := (cx (P ^ k)).charpoly) (charpoly_monic _) (IsAlgClosed.splits _)
      (by rw [charpoly_natDegree_eq_dim, Fintype.card_fin]) (fun z hz => by
        rw [Polynomial.map_id] at hz
        exact (norm_eq_one (hu.pow k) (fun p hp => by
          rw [← pow_mul]; exact hP _ (Nat.mul_pos hk hp)) (isRoot_of_mem_roots hz)).le) i
    rw [Polynomial.map_id, h1, coeff_map, max_self, one_pow, one_mul] at h2
    rw [Set.mem_Icc, ← abs_le]
    have h3 : ‖(((P ^ k).charpoly.coeff i : ℤ) : ℂ)‖ ≤ d.choose (d / 2) := h2
    rw [Complex.norm_intCast] at h3
    exact_mod_cast h3
  have hfin := bUnion_roots_finite (Int.castRingHom ℂ) d
    (Set.finite_Icc (-(d.choose (d / 2) : ℤ)) (d.choose (d / 2)))
  have hmem (k : ℕ) : μ ^ (k + 1) ∈ ⋃ (f : ℤ[X]) (_ : f.natDegree ≤ d ∧
      ∀ i, f.coeff i ∈ Set.Icc (-(d.choose (d / 2) : ℤ)) (d.choose (d / 2))),
        ((f.map (Int.castRingHom ℂ)).roots.toFinset : Set ℂ) := by
    refine Set.mem_iUnion₂.2 ⟨(P ^ (k + 1)).charpoly,
      ⟨by rw [charpoly_natDegree_eq_dim, Fintype.card_fin], hbound _ (by omega)⟩, ?_⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, ← Matrix.charpoly_map]
    refine (mem_roots (charpoly_monic _).ne_zero).2 ?_
    change (cx (P ^ (k + 1))).charpoly.IsRoot _
    rw [cx_pow, ← Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact spectrum.pow_mem_pow _ _ (Matrix.mem_spectrum_iff_isRoot_charpoly.2 hμ)
  -- two powers are equal
  have hμ0 : μ ≠ 0 := by
    intro h; have := norm_eq_one hu hP hμ; rw [h, norm_zero] at this; norm_num at this
  obtain ⟨i, -, j, -, hne, hij⟩ :=
    Set.infinite_univ.exists_ne_map_eq_of_mapsTo (fun k _ => hmem k) hfin
  have key {i j : ℕ} (h : i < j) (hij : μ ^ (i + 1) = μ ^ (j + 1)) : ∃ q, 1 ≤ q ∧ μ ^ q = 1 := by
    refine ⟨j - i, by omega, mul_left_cancel₀ (pow_ne_zero (i + 1) hμ0) ?_⟩
    rw [← pow_add, mul_one, hij]; congr 1; omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact key h hij
  · exact key h hij.symm

/-- Some power of `P` has only the eigenvalue `1`, so `P^q - 1` is nilpotent. -/
lemma matrix_unipotent {P : Matrix (Fin d) (Fin d) ℤ} (hu : IsUnit P)
    (hP : ∀ p, 1 ≤ p → Collides (P ^ p)) : ∃ q, 1 ≤ q ∧ (P ^ q - 1) ^ d = 0 := by
  classical
  have hq : ∀ s : Finset ℂ, (∀ μ ∈ s, ∃ q, 1 ≤ q ∧ μ ^ q = 1) →
      ∃ q, 1 ≤ q ∧ ∀ μ ∈ s, μ ^ q = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨1, le_rfl, by simp⟩
    | insert a s _ ih =>
      intro h
      obtain ⟨q, hq, h1⟩ := ih fun μ hμ => h μ (by simp [hμ])
      obtain ⟨q', hq', h2⟩ := h a (by simp)
      refine ⟨q * q', Nat.mul_pos hq hq', fun μ hμ => ?_⟩
      rcases Finset.mem_insert.1 hμ with rfl | hμ
      · rw [mul_comm, pow_mul, h2, one_pow]
      · rw [pow_mul, h1 μ hμ, one_pow]
  obtain ⟨q, hq1, hq2⟩ := hq (cx P).charpoly.roots.toFinset fun μ hμ =>
    root_of_unity hu hP (isRoot_of_mem_roots (Multiset.mem_toFinset.1 hμ))
  refine ⟨q, hq1, ?_⟩
  have hroots : ∀ ν ∈ (cx P ^ q).charpoly.roots, ν = 1 := by
    intro ν hν
    have h1 := Matrix.mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots hν)
    rw [spectrum.map_pow_of_pos (cx P) (by omega : 0 < q)] at h1
    obtain ⟨μ, hμ, rfl⟩ := h1
    exact hq2 μ (Multiset.mem_toFinset.2 ((mem_roots (charpoly_monic _).ne_zero).2
      (Matrix.mem_spectrum_iff_isRoot_charpoly.1 hμ)))
  have hsplit := IsAlgClosed.splits (cx P ^ q).charpoly
  have hchar : (cx P ^ q).charpoly = (X - C 1) ^ d := by
    have h1 := hsplit.eq_prod_roots_of_monic (charpoly_monic _)
    have hcard : Multiset.card (cx P ^ q).charpoly.roots = d := by
      rw [← hsplit.natDegree_eq_card_roots, charpoly_natDegree_eq_dim, Fintype.card_fin]
    rw [Multiset.eq_replicate.2 ⟨hcard, hroots⟩] at h1
    simpa using h1
  have h1 := Matrix.aeval_self_charpoly (cx P ^ q)
  rw [hchar, map_pow, map_sub, aeval_X, aeval_C, map_one] at h1
  have h2 : cx ((P ^ q - 1) ^ d) = 0 := by
    have e : cx (P ^ q - 1) = cx P ^ q - 1 := by
      rw [← cx_pow]
      exact map_sub (Int.castRingHom ℂ).mapMatrix (P ^ q) 1 |>.trans (by rw [map_one]; rfl)
    rw [cx_pow, e, h1]
  exact Matrix.map_injective (Int.castRingHom ℂ).injective_int
    (h2.trans (Matrix.map_zero _ (map_zero _)).symm)

/-- The version for a finitely generated abelian group `B`. The matrix is the one of the action on
`B` modulo its elements of finite order, and a further power acts trivially on these. -/
lemma unipotent {B : Type*} [AddCommGroup B] [Module.Finite ℤ B] (τ σ : Module.End ℤ B)
    (h1 : σ * τ = 1) (h2 : τ * σ = 1)
    (hcol : ∀ p, 1 ≤ p → ∀ v : B, ∃ (m : ℕ) (δ : ℕ → ℤ), (∀ k, |δ k| ≤ 1) ∧ δ m ≠ 0 ∧
      ∑ k ∈ Finset.range (m + 1), δ k • ((τ ^ p) ^ k) v = 0) :
    ∃ q s : ℕ, 1 ≤ q ∧ (τ ^ q - 1) ^ s = 0 := by
  classical
  let Tor := Submodule.torsion ℤ B
  have hle (f : Module.End ℤ B) : Tor ≤ Tor.comap f := by
    rintro x ⟨a, ha⟩
    refine ⟨a, ?_⟩
    have ha' : (a : ℤ) • x = 0 := ha
    change (a : ℤ) • f x = 0
    rw [← map_smul, ha', map_zero]
  -- the action on `A = B / Tor`
  let Q : Module.End ℤ B → Module.End ℤ (B ⧸ Tor) := fun f => Tor.mapQ Tor f (hle f)
  have hQ (f : Module.End ℤ B) (x : B) : Q f (Tor.mkQ x) = Tor.mkQ (f x) := rfl
  have hQmul (f g) : Q (f * g) = Q f * Q g := by ext x; rfl
  have hQone : Q 1 = 1 := by ext x; rfl
  have hQpow (f) (k : ℕ) : Q (f ^ k) = Q f ^ k := by
    induction k with
    | zero => rw [pow_zero, pow_zero, hQone]
    | succ k ih => rw [pow_succ, pow_succ, hQmul, ih]
  have : Module.IsTorsionFree ℤ (B ⧸ Tor) := inferInstance
  let b := Module.finBasis ℤ (B ⧸ Tor)
  let e := LinearMap.toMatrixAlgEquiv b
  set P := e (Q τ) with hP
  have hunit : IsUnit P := by
    refine ((IsUnit.of_mul_eq_one (Q σ) ?_)).map e
    rw [← hQmul, h2, hQone]
  have hPv (k : ℕ) (x : B) : P ^ k *ᵥ (b.repr (Tor.mkQ x)) = b.repr (Tor.mkQ ((τ ^ k) x)) := by
    rw [hP, ← map_pow, ← hQpow]
    exact LinearMap.toMatrix_mulVec_repr b b (Q (τ ^ k)) (Tor.mkQ x)
  obtain ⟨q, hq, hPq⟩ := matrix_unipotent hunit (fun p hp v => by
    obtain ⟨x, hx⟩ := Tor.mkQ_surjective (b.equivFun.symm v)
    have hv : ⇑(b.repr (Tor.mkQ x)) = v := by
      rw [hx]; exact b.equivFun.apply_symm_apply v
    obtain ⟨m, δ, h3, h4, h5⟩ := hcol p hp x
    refine ⟨m, δ, h3, h4, ?_⟩
    have h6 := congrArg (b.equivFun.toLinearMap ∘ₗ Tor.mkQ) h5
    rw [map_sum, map_zero] at h6
    rw [← h6]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hv, ← pow_mul, hPv, pow_mul, map_zsmul]; rfl)
  -- so `(τ^q - 1)^d` maps `B` to `Tor`
  obtain ⟨d, hQq⟩ : ∃ d, Q ((τ ^ q - 1) ^ d) = 0 := by
    refine ⟨Module.finrank ℤ (B ⧸ Tor), ?_⟩
    apply e.injective
    have h3 : Q (τ ^ q - 1) = Q τ ^ q - 1 := by rw [← hQpow]; ext x; rfl
    rw [hQpow, h3, map_pow, map_sub, map_pow, map_one, map_zero]; exact hPq
  have hTor (x : B) : ((τ ^ q - 1) ^ d) x ∈ Tor := by
    rw [← Submodule.Quotient.mk_eq_zero]
    exact congrArg (fun f : Module.End ℤ (B ⧸ Tor) => f (Tor.mkQ x)) hQq
  -- a power acts trivially on the finite group `Tor`
  have hfin : Finite Tor := by
    have : Module.IsTorsion ℤ Tor := Submodule.torsion_isTorsion
    exact Module.finite_of_fg_torsion Tor this
  have hσk (k : ℕ) (x : B) : (σ ^ k) ((τ ^ k) x) = x := by
    have hc : Commute σ τ := h1.trans h2.symm
    have : σ ^ k * τ ^ k = 1 := by rw [← hc.mul_pow, h1, one_pow]
    exact congrArg (fun f : Module.End ℤ B => f x) this
  obtain ⟨q', hq', hT⟩ : ∃ q', 1 ≤ q' ∧ ∀ x ∈ Tor, (τ ^ q') x = x := by
    let F : ℕ → Tor → Tor := fun k x => ⟨(τ ^ k) x, hle _ x.2⟩
    have key {i j : ℕ} (hij : i < j) (h : F i = F j) :
        ∃ q', 1 ≤ q' ∧ ∀ x ∈ Tor, (τ ^ q') x = x := by
      refine ⟨j - i, by omega, fun x hx => ?_⟩
      have h3 : (τ ^ i) x = (τ ^ j) x := congrArg Subtype.val (congrFun h ⟨x, hx⟩)
      rw [show j = i + (j - i) by omega, pow_add] at h3
      have h4 := congrArg (σ ^ i) h3
      rw [mul_apply_eq_comp, hσk, hσk] at h4
      exact h4.symm
    obtain ⟨i, j, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite F
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact key hl h
    · exact key hl h.symm
  have hT2 (n : ℕ) (x : B) (hx : x ∈ Tor) : ((τ ^ q') ^ n) x = x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, mul_apply_eq_comp, hT x hx, ih]
  refine ⟨q * q', d + 1, Nat.mul_pos hq hq', ?_⟩
  -- `τ^(qq') - 1` is a multiple of `τ^q - 1`
  obtain ⟨g, hg⟩ : ∃ g : Module.End ℤ B, τ ^ (q * q') - 1 = g * (τ ^ q - 1) ∧
      Commute g (τ ^ q - 1) := by
    refine ⟨∑ i ∈ Finset.range q', (τ ^ q) ^ i, ?_, ?_⟩
    · rw [pow_mul, geom_sum_mul]
    · exact Commute.sum_left _ _ _ fun i _ =>
        ((Commute.refl _).pow_left i).sub_right (Commute.one_right _)
  ext x
  rw [pow_succ', mul_apply_eq_comp]
  have h3 : ((τ ^ (q * q') - 1) ^ d) x ∈ Tor := by
    rw [hg.1, hg.2.mul_pow, mul_apply_eq_comp]
    exact hle _ (hTor x)
  change (τ ^ (q * q')) _ - _ = 0
  have h4 := hT2 q _ h3
  rw [← pow_mul, mul_comm q' q] at h4
  rw [h4]; exact sub_self _

end Arche.Lessons.SolvableGrowth.Eigenvalues
