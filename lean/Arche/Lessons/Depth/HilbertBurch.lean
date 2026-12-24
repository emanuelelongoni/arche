import Arche.Lessons.Depth.Minimal
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.Tactic

namespace Arche.Lessons.Depth.HilbertBurch
open Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- There are `a, b ∈ I` with `a` regular on `R` and `b` regular on `R/(a)`. -/
def GradeTwo (I : Ideal R) : Prop :=
  ∃ a ∈ I, ∃ b ∈ I, IsSMulRegular R a ∧ IsSMulRegular (R ⧸ Ideal.span {a}) b

/-- The signed minor without the row `i`. The rows are counted from `0`, so the sign of the text,
`(-1)^i` for `i = 1, …, n+1`, is `(-1)^(i+1)` here. -/
def minor (φ : Matrix (Fin (n + 1)) (Fin n) R) (i : Fin (n + 1)) : R :=
  (-1) ^ (i.val + 1) * (φ.submatrix i.succAbove id).det

/-- The map `u ↦ ∑ δᵢ uᵢ`. -/
def delta (φ : Matrix (Fin (n + 1)) (Fin n) R) : (Fin (n + 1) → R) →ₗ[R] R :=
  Fintype.linearCombination R (minor φ)

/-- The ideal `I(φ)` of the maximal minors. -/
def minorIdeal (φ : Matrix (Fin (n + 1)) (Fin n) R) : Ideal R :=
  Ideal.span (Set.range (minor φ))

lemma delta_apply (φ : Matrix (Fin (n + 1)) (Fin n) R) (u : Fin (n + 1) → R) :
    delta φ u = ∑ i, minor φ i * u i := by
  simp [delta, Fintype.linearCombination_apply, mul_comm]

lemma range_delta (φ : Matrix (Fin (n + 1)) (Fin n) R) :
    LinearMap.range (delta φ) = minorIdeal φ :=
  Fintype.range_linearCombination R (minor φ)

/-- The matrix with the columns of `φ` and the last column `u`. -/
def bordered (φ : Matrix (Fin (n + 1)) (Fin n) R) (u : Fin (n + 1) → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i => Fin.snoc (α := fun _ => R) (φ i) (u i)

omit [CommRing R] in
lemma bordered_sub (φ : Matrix (Fin (n + 1)) (Fin n) R) (u : Fin (n + 1) → R) (i : Fin (n + 1)) :
    (bordered φ u).submatrix i.succAbove (Fin.last n).succAbove = φ.submatrix i.succAbove id := by
  ext a b; simp [bordered]

-- Step 1. Expansion of the determinant by the last column.
lemma det_bordered (φ : Matrix (Fin (n + 1)) (Fin n) R) (u : Fin (n + 1) → R) :
    (bordered φ u).det = (-1) ^ (n + 1) * delta φ u := by
  rw [det_succ_column _ (Fin.last n), delta_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bordered_sub, minor]
  have h : (-1 : R) ^ (n + 1) * (-1) ^ (i.val + 1) = (-1) ^ (i.val + n) := by
    rw [← pow_add, show n + 1 + (i.val + 1) = i.val + n + 2 by ring, pow_add]; simp
  simp only [bordered, of_apply, Fin.snoc_last, Fin.val_last, ← h]
  ring

-- Step 1. The determinant with a repeated column is zero, so `δφ = 0`.
lemma delta_mulVec (φ : Matrix (Fin (n + 1)) (Fin n) R) (v : Fin n → R) :
    delta φ (φ *ᵥ v) = 0 := by
  have col (j : Fin n) : delta φ (fun i => φ i j) = 0 := by
    have h := det_bordered φ (fun i => φ i j)
    rw [det_zero_of_column_eq (Fin.castSucc_lt_last j).ne (fun i => by simp [bordered])] at h
    exact ((isUnit_one.neg.pow (n + 1)).mul_right_eq_zero.mp h.symm)
  have e : φ *ᵥ v = ∑ j, v j • fun i => φ i j := by
    ext i; simp [mulVec, dotProduct, mul_comm]
  rw [e, map_sum]
  simp [col]

-- Step 1. Cramer's rule: the cofactors of the row `i` of the bordered matrix.
lemma cramer (φ : Matrix (Fin (n + 1)) (Fin n) R) {u : Fin (n + 1) → R} (hu : delta φ u = 0)
    (i : Fin (n + 1)) : ∃ v, φ *ᵥ v = minor φ i • u := by
  obtain ⟨D, hD⟩ : ∃ D, D = bordered φ u := ⟨_, rfl⟩
  have zero : D * D.adjugate = 0 := by
    rw [mul_adjugate, hD, det_bordered, hu]; simp
  have last : D.adjugate (Fin.last n) i = (-1) ^ (n + 1) * minor φ i := by
    rw [adjugate_fin_succ_eq_det_submatrix, hD, bordered_sub, minor, ← mul_assoc, ← pow_add,
      show n + 1 + (i.val + 1) = i.val + n + 2 by ring, pow_add _ _ 2]
    simp
  refine ⟨fun j => (-1) ^ n * D.adjugate j.castSucc i, funext fun l => ?_⟩
  have h : ∑ j, D l j * D.adjugate j i = 0 := 
    (Matrix.mul_apply (M := D) (N := D.adjugate)).symm.trans (by rw [zero]; rfl)
  have left (j : Fin n) : D l j.castSucc = φ l j := by simp [hD, bordered]
  have right : D l (Fin.last n) = u l := by simp [hD, bordered]
  rw [Fin.sum_univ_castSucc, last, right] at h
  simp only [left] at h
  have sq : (-1 : R) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have e : ∑ j, φ l j * ((-1) ^ n * D.adjugate j.castSucc i)
      = (-1) ^ n * ∑ j, φ l j * D.adjugate j.castSucc i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  rw [pow_succ] at h
  linear_combination (-1) ^ n * h + (u l * minor φ i) * sq

-- Step 1. Multiply by the adjugate matrix.
lemma kernel (φ : Matrix (Fin (n + 1)) (Fin n) R) {v : Fin n → R} (hv : φ *ᵥ v = 0)
    (i : Fin (n + 1)) : minor φ i • v = 0 := by
  let A := φ.submatrix i.succAbove id
  have h : A *ᵥ v = 0 := funext fun l => congrFun hv (i.succAbove l)
  have k : A.det • v = 0 := by
    have := congrArg (A.adjugate *ᵥ ·) h
    simpa [mulVec_mulVec, adjugate_mul, smul_mulVec] using this
  rw [minor, mul_smul]
  exact (congrArg _ k).trans (smul_zero _)

-- The two statements of Step 1 for every element of `I(φ)`.
lemma cramer_mem (φ : Matrix (Fin (n + 1)) (Fin n) R) {u : Fin (n + 1) → R} (hu : delta φ u = 0)
    {a : R} (ha : a ∈ minorIdeal φ) : ∃ v, φ *ᵥ v = a • u := by
  induction ha using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact cramer φ hu i
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨v, hv⟩ := hx; obtain ⟨w, hw⟩ := hy
    exact ⟨v + w, by rw [mulVec_add, hv, hw, add_smul]⟩
  | smul c x _ hx => obtain ⟨v, hv⟩ := hx; exact ⟨c • v, by rw [mulVec_smul, hv, smul_assoc]⟩

lemma kernel_mem (φ : Matrix (Fin (n + 1)) (Fin n) R) {v : Fin n → R} (hv : φ *ᵥ v = 0)
    {a : R} (ha : a ∈ minorIdeal φ) : a • v = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact kernel φ hv i
  | zero => simp
  | add x y _ _ hx hy => rw [add_smul, hx, hy, add_zero]
  | smul c x _ hx => rw [smul_assoc, hx, smul_zero]

lemma dvd_of_regular {a b r : R} (hb : IsSMulRegular (R ⧸ Ideal.span {a}) b)
    (h : a ∣ b * r) : a ∣ r := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem] at h ⊢
  refine hb ?_
  change b • Ideal.Quotient.mk _ r = b • 0
  rw [smul_zero, ← h]; rfl

lemma cancel {m : ℕ} {a : R} (ha : IsSMulRegular R a) {v w : Fin m → R}
    (h : a • v = a • w) : v = w :=
  funext fun i => ha (congrFun h i)

/-- Step 2, part (a) of ring.depth.hilbert-burch: the sequence
`0 → Rⁿ → Rⁿ⁺¹ → R → R/I(φ) → 0` is exact. -/
theorem exactMinors (φ : Matrix (Fin (n + 1)) (Fin n) R) (h : GradeTwo (minorIdeal φ)) :
    Function.Injective φ.mulVecLin ∧ Function.Exact φ.mulVecLin (delta φ) ∧
      Function.Exact (delta φ) (minorIdeal φ).mkQ ∧
      Function.Surjective (minorIdeal φ).mkQ := by
  obtain ⟨a, ha, b, hb, ra, rb⟩ := h
  have inj : Function.Injective φ.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact cancel ra (by rw [kernel_mem φ hv ha, smul_zero])
  refine ⟨inj, fun u => ⟨fun hu => ?_, ?_⟩, ?_, Submodule.mkQ_surjective _⟩
  · obtain ⟨v, hv⟩ := cramer_mem φ hu ha
    obtain ⟨w, hw⟩ := cramer_mem φ hu hb
    have e : b • v = a • w := inj (by
      simp only [mulVecLin_apply, mulVec_smul, hv, hw]; exact smul_comm _ _ _)
    have d (i) : a ∣ v i := dvd_of_regular rb ⟨w i, congrFun e i⟩
    choose v' hv' using d
    refine ⟨v', cancel ra ?_⟩
    rw [← hv, mulVecLin_apply, ← mulVec_smul]
    exact congrArg _ (funext fun i => (hv' i).symm)
  · rintro ⟨v, rfl⟩; exact delta_mulVec φ v
  · rw [LinearMap.exact_iff, Submodule.ker_mkQ, range_delta]

-- Step 3. McCoy's argument with a largest minor that `s` does not kill.
lemma injectiveMatrix (φ : Matrix (Fin (n + 1)) (Fin n) R)
    (inj : ∀ v, φ *ᵥ v = 0 → v = 0) {s : R} (hs : ∀ i, s * minor φ i = 0) : s = 0 := by
  classical
  by_contra ne
  let good (r : ℕ) : Prop := ∃ (f : Fin r → Fin (n + 1)) (g : Fin r → Fin n),
    Function.Injective f ∧ Function.Injective g ∧ s * (φ.submatrix f g).det ≠ 0
  have bound {r} (h : good r) : r ≤ n := by
    obtain ⟨f, g, -, hg, -⟩ := h
    simpa using Fintype.card_le_of_injective g hg
  have g0 : good 0 := ⟨Fin.elim0, Fin.elim0, fun x => x.elim0, fun x => x.elim0, by simpa⟩
  let r := Nat.findGreatest good n
  have gr : good r := Nat.findGreatest_spec (Nat.zero_le n) g0
  have top : ¬ good (r + 1) := fun h =>
    absurd (Nat.le_findGreatest (bound h) h) (Nat.not_succ_le_self r)
  -- The minors with `n` rows are the `δᵢ` up to sign.
  have full : ¬ good n := by
    rintro ⟨f, g, hf, hg, h⟩
    obtain ⟨i, hi⟩ : ∃ i, i ∉ Set.range f := by
      by_contra! c
      have := Fintype.card_le_of_surjective f c
      simp at this
    have hx (l : Fin n) : ∃ m, i.succAbove m = f l :=
      Fin.exists_succAbove_eq fun e => hi ⟨l, e⟩
    choose f' hf' using hx
    have jf : Function.Injective f' := fun x y e => hf (by rw [← hf', ← hf', e])
    let ef := Equiv.ofBijective f' (Finite.injective_iff_bijective.mp jf)
    let eg := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
    have key : φ.submatrix f g = ((φ.submatrix i.succAbove id).submatrix ef id).submatrix id eg := by
      ext x y; simp [ef, eg, hf']
    apply h
    rw [key, det_permute', det_permute]
    have z : s * (φ.submatrix i.succAbove id).det = 0 := by
      have := hs i
      rw [minor, mul_left_comm] at this
      exact (isUnit_one.neg.pow _).mul_right_eq_zero.mp this
    linear_combination (↑↑(Equiv.Perm.sign eg) * ↑↑(Equiv.Perm.sign ef) : R) * z
  have lt : r < n := lt_of_le_of_ne (bound gr) fun e => full (e ▸ gr)
  obtain ⟨f, g, hf, hg, h⟩ := gr
  obtain ⟨c, hc⟩ : ∃ c, c ∉ Set.range g := by
    by_contra! c
    have := Fintype.card_le_of_surjective g c
    simp at this; omega
  let g' : Fin (r + 1) → Fin n := Fin.snoc (α := fun _ => Fin n) g c
  have hg' : Function.Injective g' := Fin.snoc_injective_iff.mpr ⟨hg, hc⟩
  -- The determinants with one more row `i`.
  have vanish (i : Fin (n + 1)) :
      s * (φ.submatrix (Fin.snoc (α := fun _ => Fin (n + 1)) f i) g').det = 0 := by
    by_cases hi : i ∈ Set.range f
    · obtain ⟨l, rfl⟩ := hi
      rw [det_zero_of_row_eq (Fin.castSucc_lt_last l).ne (by ext; simp), mul_zero]
    · by_contra k
      exact top ⟨_, g', Fin.snoc_injective_iff.mpr ⟨hf, hi⟩, hg', k⟩
  -- The coefficients of the last row do not depend on `i`.
  let k (j : Fin (r + 1)) : R := (-1) ^ (r + j.val) * (φ.submatrix f (g' ∘ j.succAbove)).det
  let v : Fin n → R := ∑ j, Pi.single (g' j) (s * k j)
  have hv : φ *ᵥ v = 0 := by
    ext i
    have e := vanish i
    rw [det_succ_row _ (Fin.last r), Finset.mul_sum] at e
    have : (φ *ᵥ v) i = ∑ j, φ i (g' j) * (s * k j) := by
      simp [v, mulVec_sum, Finset.sum_apply]
    rw [this, Pi.zero_apply, ← e]
    refine Finset.sum_congr rfl fun j _ => ?_
    have m : (φ.submatrix (Fin.snoc (α := fun _ => Fin (n + 1)) f i) g').submatrix
        (Fin.last r).succAbove j.succAbove = φ.submatrix f (g' ∘ j.succAbove) := by
      ext x y; simp
    rw [m]; simp [k]; ring
  have vc : v c = s * (φ.submatrix f g).det := by
    have l : g' (Fin.last r) = c := by simp [g']
    have z (j : Fin (r + 1)) (hj : j ≠ Fin.last r) :
        (Pi.single (g' j) (s * k j) : Fin n → R) c = 0 :=
      Pi.single_eq_of_ne (fun e => hj (hg' (by rw [l, e]))) _
    change (∑ j, Pi.single (g' j) (s * k j) : Fin n → R) c = _
    rw [Finset.sum_apply, Finset.sum_eq_single (Fin.last r) (fun j _ hj => z j hj) (by simp), l,
      Pi.single_eq_same]
    have m : g' ∘ Fin.castSucc = g := by ext x; simp [g']
    simp [k, m]
  exact h (by rw [← vc, inj v hv]; rfl)

-- Step 4. The factor `c`, first on `a` and then on all of `I`.
lemma factor (φ : Matrix (Fin (n + 1)) (Fin n) R) (ψ : (Fin (n + 1) → R) →ₗ[R] R)
    (ex : Function.Exact φ.mulVecLin ψ) (h : GradeTwo (LinearMap.range ψ)) :
    ∃ c : R, delta φ = c • ψ := by
  obtain ⟨a, ⟨ua, hua⟩, b, ⟨ub, hub⟩, ra, rb⟩ := h
  -- `θ(ψ u) = δ u` is well defined.
  have well (u) (hu : ψ u = 0) : delta φ u = 0 := by
    obtain ⟨v, rfl⟩ := (ex u).mp hu; exact delta_mulVec φ v
  have e : b * delta φ ua = a * delta φ ub := by
    have := well (b • ua - a • ub) (by simp [hua, hub, mul_comm])
    simpa [sub_eq_zero] using this
  obtain ⟨c, hc⟩ := dvd_of_regular rb ⟨_, e⟩
  refine ⟨c, LinearMap.ext fun u => ra ?_⟩
  have := well (a • u - ψ u • ua) (by simp [hua, mul_comm])
  simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [this, hc]; ring

/-- Step 5, part (b) of ring.depth.hilbert-burch. If `0 → Rⁿ → Rⁿ⁺¹ → R → R/I → 0` is exact with
the maps `φ` and `ψ`, then `I = I(φ)`, and `δ = cψ` with a unit `c`. -/
theorem idealOfMinors (I : Ideal R) (φ : Matrix (Fin (n + 1)) (Fin n) R)
    (ψ : (Fin (n + 1) → R) →ₗ[R] R) (h : GradeTwo I) (inj : Function.Injective φ.mulVecLin)
    (ex : Function.Exact φ.mulVecLin ψ) (ex' : Function.Exact ψ I.mkQ) :
    I = minorIdeal φ ∧ ∃ c : R, IsUnit c ∧ delta φ = c • ψ := by
  have rg : LinearMap.range ψ = I := by
    rw [← LinearMap.exact_iff.mp ex', Submodule.ker_mkQ]
  obtain ⟨c, hc⟩ := factor φ ψ ex (rg ▸ h)
  have entry (i) : minor φ i = c * ψ (Pi.single i 1) := by
    have := LinearMap.congr_fun hc (Pi.single i 1)
    simpa [delta_apply, Pi.single_apply] using this
  have reg (s : R) (hs : c * s = 0) : s = 0 :=
    injectiveMatrix φ (fun v hv => inj (hv.trans (map_zero φ.mulVecLin).symm)) fun i => by
      rw [entry]; linear_combination ψ (Pi.single i 1) * hs
  have unit : IsUnit c := by
    by_contra nu
    let q := Ideal.Quotient.mk (Ideal.span {c})
    have one : (1 : R ⧸ Ideal.span {c}) = 0 := by
      refine injectiveMatrix (φ.map q) (fun v hv => ?_) fun i => ?_
      · choose w hw using fun j => Ideal.Quotient.mk_surjective (v j)
        have d (i) : c ∣ (φ *ᵥ w) i := by
          rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
          have := congrFun hv i
          simp only [mulVec, dotProduct, map_apply, Pi.zero_apply] at this
          simpa [mulVec, dotProduct, hw] using this
        choose u hu using d
        have hu' : φ *ᵥ w = c • u := funext hu
        have z : ψ u = 0 := reg _ (by
          rw [← smul_eq_mul, ← map_smul, ← hu']
          exact (ex _).mpr ⟨w, rfl⟩)
        obtain ⟨v', hv'⟩ := (ex u).mp z
        have ew : w = c • v' := inj (by rw [map_smul, hv']; exact hu')
        ext j
        rw [← hw, ew, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact ⟨v' j, rfl⟩
      · have : minor (φ.map q) i = q (minor φ i) := by
          simp only [minor, map_mul, map_pow, map_neg, map_one, RingHom.map_det]; rfl
        rw [this, one_mul, entry, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact ⟨_, rfl⟩
    refine nu (Ideal.span_singleton_eq_top.mp ((Ideal.eq_top_iff_one _).mpr ?_))
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]; exact one
  refine ⟨?_, c, unit, hc⟩
  rw [← range_delta, hc, ← rg]
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨(↑unit.unit⁻¹ : R) • u, by simp [← mul_assoc]⟩
  · rintro ⟨u, rfl⟩; exact ⟨c • u, by simp⟩

section Ranks
universe u
variable {R : Type u} [CommRing R]

-- Step 6. Invert `a`. The sequence `0 → (F₂)ₐ → (F₁)ₐ → Rₐ → 0` is exact and splits, and the
-- ranks can be compared, because `Rₐ` is not zero.
lemma ranks [Nontrivial R] {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [Module.Free R A] [Module.Finite R A] [Module.Free R B] [Module.Finite R B]
    (f : A →ₗ[R] B) (g : B →ₗ[R] R) (inj : Function.Injective f) (ex : Function.Exact f g)
    {a : R} (ha : a ∈ LinearMap.range g) (reg : IsSMulRegular R a) :
    Module.finrank R B = Module.finrank R A + 1 := by
  let S := Submonoid.powers a
  have nt : Nontrivial (Localization S) := by
    rw [← not_subsingleton_iff_nontrivial, IsLocalization.subsingleton_iff (M := S)]
    rintro ⟨n, hn⟩
    have := reg.pow n
    exact one_ne_zero (this (a₁ := (1 : R)) (a₂ := 0) (by simpa using hn))
  let f' := LocalizedModule.map S f
  let g' := LocalizedModule.map S g
  have inj' : Function.Injective f' := LocalizedModule.map_injective S f inj
  have ex' : Function.Exact f' g' := LocalizedModule.map_exact S f g ex
  have sur' : Function.Surjective g' := by
    obtain ⟨e, he⟩ := ha
    intro y
    induction y using LocalizedModule.induction_on with
    | h r s =>
      refine ⟨LocalizedModule.mk (r • e) (s * ⟨a, 1, pow_one a⟩), ?_⟩
      rw [LocalizedModule.map_mk, map_smul, he, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul, smul_eq_mul]
      ring
  obtain ⟨l, hl⟩ := Module.projective_lifting_property g' LinearMap.id sur'
  obtain ⟨e, -⟩ := ex'.splitSurjectiveEquiv inj' ⟨l, hl⟩
  have loc (X : Type u) [AddCommGroup X] [Module R X] [Module.Free R X] :
      Module.finrank (Localization S) (LocalizedModule S X) = Module.finrank R X :=
    Module.finrank_of_isLocalizedModule_of_free _ S (LocalizedModule.mkLinearMap S X)
  have fr (X : Type u) [AddCommGroup X] [Module R X] [Module.Free R X] :
      Module.Free (Localization S) (LocalizedModule S X) :=
    Module.free_of_isLocalizedModule S (LocalizedModule.mkLinearMap S X)
  have := fr A
  have := fr R
  have := Module.Finite.of_isLocalizedModule S (Rₚ := Localization S)
    (LocalizedModule.mkLinearMap S A)
  have := Module.Finite.of_isLocalizedModule S (Rₚ := Localization S)
    (LocalizedModule.mkLinearMap S R)
  have h := e.finrank_eq
  rw [Module.finrank_prod, loc, loc, loc, Module.finrank_self] at h
  exact h

open IsLocalRing Arche.Lessons.Depth.SharedB Arche.Lessons.Depth.Minimal

/-- Step 6, part (c) of ring.depth.hilbert-burch. -/
theorem localCase [IsNoetherianRing R] [IsLocalRing R] (I : Ideal R) (proper : I ≠ ⊤)
    (h : GradeTwo I) (dim : pd R (R ⧸ I) ≤ (2 : ℕ)) :
    ∃ (n : ℕ) (φ : Matrix (Fin (n + 1)) (Fin n) R) (ψ : (Fin (n + 1) → R) →ₗ[R] R),
      1 ≤ n ∧ (∀ i j, φ i j ∈ maximalIdeal R) ∧ Function.Injective φ.mulVecLin ∧
        Function.Exact φ.mulVecLin ψ ∧ Function.Exact ψ I.mkQ ∧ I = minorIdeal φ := by
  -- The minimal resolution of `R/I` begins with `R → R/I`; `F` is the rest of it.
  have dimI : pd R I ≤ (1 : ℕ) := by
    have := (pd_ker I.mkQ (Submodule.mkQ_surjective I) 1).mp dim
    rwa [pd_congr (LinearEquiv.ofEq _ _ I.ker_mkQ)] at this
  obtain ⟨F, hF⟩ := existsMinimal (R := R) (M := I)
  have stop : Subsingleton (F.X 2) := (dimensionByTor F hF 1).2.mp dimI
  have := hF.free 0
  have := hF.free 1
  have := hF.finite 0
  have := hF.finite 1
  let f := F.d 0
  let g : F.X 0 →ₗ[R] R := I.subtype ∘ₗ F.ε
  have inj : Function.Injective f := (injective_iff_map_eq_zero _).mpr fun x hx => by
    obtain ⟨y, rfl⟩ := (F.exact 0 x).mp hx
    rw [Subsingleton.elim y 0, map_zero]
  have ex : Function.Exact f g := fun x => Submodule.coe_eq_zero.trans (F.exact₀ x)
  have rg : LinearMap.range g = I := by
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr F.surj, Submodule.map_top,
      Submodule.range_subtype]
  have rk : Module.finrank R (F.X 0) = Module.finrank R (F.X 1) + 1 := by
    obtain ⟨a, ha, b, hb, ra, rb⟩ := h
    exact ranks f g inj ex (rg.ge ha) ra
  let n := Module.finrank R (F.X 1)
  let v : Module.Basis (Fin n) R (F.X 1) := Module.finBasis R (F.X 1)
  let w : Module.Basis (Fin (n + 1)) R (F.X 0) := (Module.finBasis R (F.X 0)).reindex (finCongr rk)
  let φ := LinearMap.toMatrix v w f
  let ψ : (Fin (n + 1) → R) →ₗ[R] R := g ∘ₗ w.equivFun.symm.toLinearMap
  have hφ (x) : φ.mulVecLin x = w.equivFun (f (v.equivFun.symm x)) := by
    have := LinearMap.toMatrix_mulVec_repr v w f (v.equivFun.symm x)
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply] at this
    exact this
  have inj' : Function.Injective φ.mulVecLin := fun x y e => by
    rw [hφ, hφ] at e
    exact v.equivFun.symm.injective (inj (w.equivFun.injective e))
  have ex' : Function.Exact φ.mulVecLin ψ := fun y => by
    refine (ex (w.equivFun.symm y)).trans ⟨?_, ?_⟩
    · rintro ⟨x, hx⟩
      exact ⟨v.equivFun x, by rw [hφ, LinearEquiv.symm_apply_apply, hx,
        LinearEquiv.apply_symm_apply]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨v.equivFun.symm x, by rw [hφ, LinearEquiv.symm_apply_apply]⟩
  have ex'' : Function.Exact ψ I.mkQ := by
    rw [LinearMap.exact_iff, I.ker_mkQ, LinearMap.range_comp, LinearEquiv.range,
      Submodule.map_top, rg]
  have eq := (idealOfMinors I φ ψ h inj' ex' ex'').1
  refine ⟨n, φ, ψ, ?_, fun i j => ?_, inj', ex', ex'', eq⟩
  · by_contra z
    refine proper (eq.trans ((Ideal.eq_top_iff_one _).mpr ?_))
    have e : IsEmpty (Fin n) := by rw [show n = 0 by omega]; infer_instance
    have : minor φ 0 = -1 := by simp [minor, det_isEmpty]
    have m : minor φ 0 ∈ minorIdeal φ := Ideal.subset_span ⟨0, rfl⟩
    rw [this] at m
    simpa using neg_mem m
  · refine (congrArg (· ∈ maximalIdeal R) (LinearMap.toMatrix_apply v w f i j)).mpr ?_
    exact coord_small w (hF.small 0 ⟨_, rfl⟩) i

end Ranks

/-- ring.depth.hilbert-burch.proof, all parts. -/
theorem hilbertBurch {R : Type*} [CommRing R] :
    (∀ (n : ℕ) (φ : Matrix (Fin (n + 1)) (Fin n) R), GradeTwo (minorIdeal φ) →
      Function.Injective φ.mulVecLin ∧ Function.Exact φ.mulVecLin (delta φ) ∧
        Function.Exact (delta φ) (minorIdeal φ).mkQ ∧ Function.Surjective (minorIdeal φ).mkQ) ∧
    (∀ (I : Ideal R) (n : ℕ) (φ : Matrix (Fin (n + 1)) (Fin n) R)
      (ψ : (Fin (n + 1) → R) →ₗ[R] R), GradeTwo I → Function.Injective φ.mulVecLin →
      Function.Exact φ.mulVecLin ψ → Function.Exact ψ I.mkQ →
      I = minorIdeal φ ∧ ∃ c : R, IsUnit c ∧ delta φ = c • ψ) ∧
    ∀ [IsNoetherianRing R] [IsLocalRing R] (I : Ideal R), I ≠ ⊤ → GradeTwo I →
      SharedB.pd R (R ⧸ I) ≤ (2 : ℕ) →
      ∃ (n : ℕ) (φ : Matrix (Fin (n + 1)) (Fin n) R) (ψ : (Fin (n + 1) → R) →ₗ[R] R),
        1 ≤ n ∧ (∀ i j, φ i j ∈ IsLocalRing.maximalIdeal R) ∧ Function.Injective φ.mulVecLin ∧
          Function.Exact φ.mulVecLin ψ ∧ Function.Exact ψ I.mkQ ∧ I = minorIdeal φ :=
  ⟨fun _ => exactMinors, fun I _ φ ψ => idealOfMinors I φ ψ, fun I => localCase I⟩

end Arche.Lessons.Depth.HilbertBurch

