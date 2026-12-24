import Mathlib

noncomputable section
open Module Module.End Finset ComplexConjugate
open scoped InnerProductSpace

namespace Arche.Lessons.FiniteFourier.Midpoints

variable {n : ℕ} [NeZero n]

def mid : End ℂ (ZMod n → ℂ) where
  toFun z j := (z j + z (j+1)) / 2
  map_add' x y := by funext j; simp; ring
  map_smul' c x := by funext j; simp; ring

def value (χ : AddChar (ZMod n) ℂ) := (1 + χ 1) / 2

lemma oddCase (hn : Odd n) (m : ZMod n → ℂ) : ∃! z, mid z = m := by
  classical
  let b := AddChar.complexBasis (ZMod n)
  have eigen (χ : AddChar (ZMod n) ℂ) : mid (b χ) = value χ • b χ := by
    funext j
    simp only [b, AddChar.complexBasis_apply, Pi.smul_apply, smul_eq_mul]
    change (χ j + χ (j+1)) / 2 = _
    rw [χ.map_add_eq_mul, value]
    ring
  have nz (χ : AddChar (ZMod n) ℂ) : value χ ≠ 0 := by
    intro h
    have e : χ 1 = -1 := by unfold value at h; linear_combination 2 * h
    have p := χ.map_nsmul_eq_pow n 1
    rw [e, hn.neg_one_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      χ.map_zero_eq_one] at p
    norm_num at p
  have diag : LinearMap.toMatrix b b mid = Matrix.diagonal value := by
    ext i j
    rw [LinearMap.toMatrix_apply, eigen, map_smul, Basis.repr_self]
    simp [Finsupp.single_apply, Matrix.diagonal_apply, eq_comm]
    split <;> simp_all only
  have unit : IsUnit (LinearMap.det (mid (n := n))) := by
    rw [← LinearMap.det_toMatrix b, diag, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun i _ => nz i)
  let e := LinearMap.equivOfIsUnitDet unit
  have he (z) : e z = mid z := LinearMap.equivOfIsUnitDet_apply unit z
  refine ⟨e.symm m, (he _).symm.trans (e.apply_symm_apply _), fun z hz => ?_⟩
  exact e.injective (((he z).trans hz).trans (e.apply_symm_apply _).symm)

def alt (m : ZMod n → ℂ) (k : ℕ) := ∑ j ∈ range k, (-1 : ℂ)^j * m j

omit [NeZero n] in
lemma cancel (z : ZMod n → ℂ) (k : ℕ) :
    2 * alt (mid z) k = z 0 - (-1 : ℂ)^k * z k := by
  induction k with
  | zero => simp [alt]
  | succ k ih =>
    unfold alt at *
    rw [sum_range_succ, mul_add, ih, pow_succ, Nat.cast_succ]
    change _ + 2 * (_ * ((z k + z (k+1)) / 2)) = _
    ring

def chain (m : ZMod n → ℂ) (a : ℂ) : ℕ → ℂ
  | 0 => a
  | k+1 => 2 * m k - chain m a k

omit [NeZero n] in
lemma closes (hn : Even n) (m : ZMod n → ℂ) (h : alt m n = 0) (a : ℂ) :
    chain m a n = a := by
  have formula (k : ℕ) : chain m a k = (-1 : ℂ)^k * (a - 2 * alt m k) := by
    induction k with
    | zero => simp [chain,alt]
    | succ k ih =>
      unfold alt at *
      rw [chain, ih, sum_range_succ, pow_succ]
      have sq : ((-1 : ℂ)^k)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      linear_combination -2 * m k * sq
  rw [formula, hn.neg_one_pow, h]
  ring

def vertices (m : ZMod n → ℂ) (a : ℂ) (j : ZMod n) := chain m a j.val

lemma realize (hn : Even n) (m : ZMod n → ℂ) (h : alt m n = 0) (a : ℂ) :
    mid (vertices m a) = m := by
  funext j
  have next : vertices m a (j+1) = chain m a (j.val+1) := by
    have e : j+1 = ((j.val+1 : ℕ) : ZMod n) := by simp
    rw [e, vertices]
    by_cases hj : j.val+1 < n
    · rw [ZMod.val_natCast_of_lt hj]
    · have eq : j.val+1 = n := by have := j.val_lt; omega
      rw [eq, closes hn m h, ZMod.natCast_self, ZMod.val_zero, chain]
  change (vertices m a j + vertices m a (j+1))/2 = _
  rw [next, chain, ZMod.natCast_zmod_val, vertices]
  ring

/-- x.ana.finfourier.midpoints.solution -/
theorem midpoints (m : ZMod n → ℂ) :
    (Odd n → ∃! z, mid z = m) ∧
    (Even n → ((∃ z, mid z = m) ↔ alt m n = 0) ∧
      (alt m n = 0 → {z | mid z = m}.Infinite)) := by
  refine ⟨fun hn => oddCase hn m, fun hn => ⟨⟨?_,fun h => ⟨_,realize hn m h 0⟩⟩,?_⟩⟩
  · rintro ⟨z,rfl⟩
    have h := cancel z n
    rw [hn.neg_one_pow, ZMod.natCast_self] at h
    linear_combination h / 2
  · intro h
    have inj : Function.Injective (vertices m) := by
      intro a b hab
      simpa [vertices,chain] using congrFun hab 0
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨a,rfl⟩
    exact realize hn m h a

end Arche.Lessons.FiniteFourier.Midpoints
