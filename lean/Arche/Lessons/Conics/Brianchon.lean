import Mathlib
import Arche.Lessons.Conics.PascalProjection

/-!
# Brianchon's theorem

The coefficient vectors of the tangents of a conic lie on a conic of the dual plane, and Pascal's theorem is
used there. The tangent at `p` is the kernel of `F.polarBilin p`, the linear form whose coefficients are the
partial derivatives of `F` at `p`.
-/

namespace Arche.Lessons.Conics.Brianchon
open Matrix Module QuadraticMap
open Arche.Lessons.ProjectivePlanes.Pascal (Pt join Apart)
open Arche.Lessons.Conics.NormalForm

variable {K : Type*} [Field K]

/-! ### Step 1: the tangents in good coordinates -/

/-- The coefficients `(t², -2st, s²)`. -/
def tan (u : Fin 2 → K) : Pt K := ![u 1 ^ 2, -(2 * (u 0 * u 1)), u 0 ^ 2]

lemma tan_ne {u : Fin 2 → K} (h : u ≠ 0) : tan u ≠ 0 := by
  intro e
  apply h
  have h0 := congrFun e 0
  have h2 := congrFun e 2
  simp [tan] at h0 h2
  ext i; fin_cases i <;> simp [h0, h2]

/-- Step 1. If `F = c (y² - xz)` in the coordinates `E`, then the tangent at the point `k (s² : st : t²)` has
the coefficients `(t², -2st, s²)` up to the factor `-ck`. -/
lemma step_one {F : QuadraticForm K (Pt K)} {E : Pt K ≃ₗ[K] Pt K} {c : K}
    (eq : ∀ x, F x = c * C (E x)) {p : Pt K} {u : Fin 2 → K} {k : K} (hp : E p = k • par u)
    (x : Pt K) : F.polarBilin p x = -(c * k) * (tan u ⬝ᵥ E x) := by
  change F (p + x) - F p - F x = _
  rw [eq, eq, eq, map_add, hp]
  simp [C, par, tan, dotProduct, Fin.sum_univ_succ]
  ring

/-! ### Step 2: the tangents lie on a conic of the dual plane -/

/-- The form `B = v² - 4uw`. -/
def B : QuadraticForm K (Pt K) :=
  linMulLin (LinearMap.proj 1) (LinearMap.proj 1) -
    (4 : K) • linMulLin (LinearMap.proj 0) (LinearMap.proj 2)

lemma B_apply (v : Pt K) : B v = v 1 ^ 2 - 4 * (v 0 * v 2) := by
  simp [B, linMulLin_apply]; ring

lemma B_tan (u : Fin 2 → K) : B (tan u) = 0 := by
  rw [B_apply]; simp [tan]; ring

/-- The coefficients determine the parameter, because `2 ≠ 0`. -/
lemma tan_apart (two : (2 : K) ≠ 0) {u v : Fin 2 → K} (h : d u v ≠ 0) : Apart (tan u) (tan v) := by
  intro k e
  apply h
  have h0 := congrFun e 0
  have h1 := congrFun e 1
  have h2 := congrFun e 2
  simp [tan] at h0 h1 h2
  have h1' : u 0 * u 1 = k * (v 0 * v 1) := mul_left_cancel₀ two (by linear_combination h1)
  have : d u v ^ 2 = 0 := by
    unfold d
    linear_combination v 1 ^ 2 * h2 - 2 * v 0 * v 1 * h1' + v 0 ^ 2 * h0
  exact pow_eq_zero_iff two_ne_zero |>.mp this

/-- `B` is not a product of linear forms. Otherwise `y² - xz` is one, and it is zero at three points of a line,
against the normal form theorem. -/
lemma B_irr (two : (2 : K) ≠ 0) : ¬ ∃ l m : Pt K →ₗ[K] K, ∀ x, B x = l x * m x := by
  rintro ⟨l, m, h⟩
  have four : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero two two
  -- `u = x', v = 2y', w = z'`
  let S : Pt K →ₗ[K] Pt K :=
    { toFun := fun x => ![x 0, 2 * x 1, x 2]
      map_add' := by intros; ext i; fin_cases i <;> simp; ring
      map_smul' := by intros; ext i; fin_cases i <;> simp; ring }
  have hS (x : Pt K) : 4 * C x = l (S x) * m (S x) := by
    rw [← h, B_apply]; simp [S, C]; ring
  have rank : 1 < finrank K (LinearMap.ker (l.comp S)) := by
    have a := (l.comp S).finrank_range_add_finrank_ker
    have b := (LinearMap.range (l.comp S)).finrank_le
    simp at a b
    omega
  -- Three points of a line on which the first factor is zero.
  obtain ⟨a, na⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := K)).mp (zero_lt_one.trans rank)
  obtain ⟨b, hab⟩ := exists_linearIndependent_pair_of_one_lt_finrank rank na
  have ind := LinearIndependent.pair_iff.mp hab
  have zero (x : LinearMap.ker (l.comp S)) : C (x : Pt K) = 0 := by
    have hx : l (S x) = 0 := x.2
    have := hS x
    rw [hx, zero_mul] at this
    exact (mul_eq_zero.mp this).resolve_left four
  have key {i j i' j' : K} (h : i * j' - j * i' ≠ 0) :
      Apart ((i • a + j • b : LinearMap.ker (l.comp S)) : Pt K)
        ((i' • a + j' • b : LinearMap.ker (l.comp S)) : Pt K) := by
    intro k e
    have e' : i • a + j • b = k • (i' • a + j' • b) := Subtype.ext e
    obtain ⟨e₁, e₂⟩ := ind (i - k * i') (j - k * j') (by
      rw [sub_smul, sub_smul, mul_smul, mul_smul]
      rw [smul_add] at e'
      rw [sub_add_sub_comm, e', sub_self])
    exact h (by linear_combination j' * e₁ - i' * e₂)
  have ab := key (i := 1) (j := 0) (i' := 0) (j' := 1) (by simp)
  have ac := key (i := 1) (j := 0) (i' := 1) (j' := 1) (by simp)
  have bc := key (i := 0) (j := 1) (i' := 1) (j' := 1) (by simp)
  have ba := key (i := 0) (j := 1) (i' := 1) (j' := 0) (by simp)
  have ca := key (i := 1) (j := 1) (i' := 1) (j' := 0) (by simp)
  exact step_three' (by simpa using ab 0) (by simpa using ba 0) (by simpa using ca 0)
    (zero _) (zero _) (zero _) ab ac bc ⟨1, 1, by simp⟩

/-- At every nonzero solution some partial derivative of `B` is not zero. -/
lemma B_smooth (two : (2 : K) ≠ 0) {v : Pt K} (nv : v ≠ 0) : (B (K := K)).polarBilin v ≠ 0 := by
  have four : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero two two
  have val (x : Pt K) : (B (K := K)).polarBilin v x =
      -(4 * v 2) * x 0 + 2 * v 1 * x 1 - 4 * v 0 * x 2 := by
    change B (v + x) - B v - B x = _
    simp only [B_apply, Pi.add_apply]; ring
  intro z
  apply nv
  have a := val ![1, 0, 0]
  have b := val ![0, 1, 0]
  have c := val ![0, 0, 1]
  rw [z] at a b c
  simp [two, four] at a b c
  ext i; fin_cases i <;> simp [a, b, c]

/-! ### Step 3: Pascal's theorem for the tangents -/

/-- The dual line through two coefficient vectors consists of the lines through their common point. -/
lemma dual_line {a b y x : Pt K} (h : crossProduct a b ≠ 0) (ny : y ≠ 0) (ay : a ⬝ᵥ y = 0)
    (by' : b ⬝ᵥ y = 0) : join a b x ↔ y ⬝ᵥ x = 0 := by
  have c₁ : a ⬝ᵥ crossProduct a b = 0 := by simp
  have c₂ : b ⬝ᵥ crossProduct a b = 0 := by simp
  obtain ⟨k, hk⟩ := PascalProjection.common h h c₁ c₂ ay by'
  have nk : k ≠ 0 := by rintro rfl; exact ny (by rw [hk, zero_smul])
  rw [join_iff h, hk, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right nk]

/-- Step 3, in the coordinates of the normal form. -/
lemma step_three (two : (2 : K) ≠ 0) (u : Fin 6 → Fin 2 → K)
    (h : ∀ i j, i ≠ j → d (u i) (u j) ≠ 0) :
    ∃ O : Pt K, O ≠ 0 ∧ ∀ i j k l : Fin 6,
      (i, j, k, l) ∈ [((0 : Fin 6), (1 : Fin 6), (3 : Fin 6), (4 : Fin 6)), (1, 2, 4, 5), (2, 3, 5, 0)] →
      ∀ y z : Pt K, y ≠ 0 → z ≠ 0 → tan (u i) ⬝ᵥ y = 0 → tan (u j) ⬝ᵥ y = 0 →
        tan (u k) ⬝ᵥ z = 0 → tan (u l) ⬝ᵥ z = 0 → Apart y z ∧ join y z O := by
  have nt (i : Fin 6) : tan (u i) ≠ 0 := by
    have : ∃ j, i ≠ j := by fin_cases i <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩
    obtain ⟨j, hj⟩ := this
    exact tan_ne (ne_zero_of_d (h i j hj)).1
  have ap (i j : Fin 6) (ij : i ≠ j) : Apart (tan (u i)) (tan (u j)) := tan_apart two (h i j ij)
  -- Pascal's theorem in the dual plane gives a dual line, that is a point `O`.
  obtain ⟨Λ, nΛ, hΛ⟩ := PascalProjection.pascal B (tan (u 0)) (tan (u 1)) (tan (u 2)) (tan (u 3))
    (tan (u 4)) (tan (u 5)) (nt 0) (B_smooth two (nt 0)) (B_irr two)
    (by simp [B_tan]) (by simp; simp [ap])
  -- No three of the six points are on one dual line.
  have no := (normal_form B (tan (u 0)) (nt 0) (B_tan _) (B_smooth two (nt 0)) (B_irr two)).2.2.2
  let O : Pt K := fun i => Λ (Pi.single i 1)
  have hO (x : Pt K) : Λ x = O ⬝ᵥ x := by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp [O, dotProduct, map_sum, mul_comm]
  refine ⟨O, fun z => nΛ (LinearMap.ext fun x => by simp [hO, z]), ?_⟩
  intro i j k l mem y z ny nz iy jy kz lz
  have ne : i ≠ j ∧ k ≠ l ∧ i ≠ k ∧ j ≠ k := by
    simp at mem
    rcases mem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  have line₁ (x : Pt K) := dual_line (x := x) (cross_ne (nt j) (ap i j ne.1)) ny iy jy
  have line₂ (x : Pt K) := dual_line (x := x) (cross_ne (nt l) (ap k l ne.2.1)) nz kz lz
  have yz : Apart y z := by
    rintro r rfl
    have : tan (u k) ⬝ᵥ (r • z) = 0 := by rw [dotProduct_smul, kz, smul_zero]
    exact no _ _ _ (nt i) (nt j) (nt k) (B_tan _) (B_tan _) (B_tan _) (ap _ _ ne.1)
      (ap _ _ ne.2.2.1) (ap _ _ ne.2.2.2) ((line₁ _).mpr (by rw [dotProduct_comm]; exact this))
  have cr := cross_ne nz yz
  refine ⟨yz, (join_iff cr O).mpr ?_⟩
  -- The line through `y` and `z` is the common point of two dual lines.
  have j₁ := (line₁ (crossProduct y z)).mpr (by simp)
  have j₂ := (line₂ (crossProduct y z)).mpr (by simp)
  rw [dotProduct_comm, ← hO]
  apply hΛ _ cr
  have swap {a b x : Pt K} (h : join a b x) : join b a x := by
    obtain ⟨r, s, rfl⟩ := h; exact ⟨s, r, add_comm _ _⟩
  simp at mem
  rcases mem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact .inl ⟨j₁, j₂⟩
  · exact .inr (.inl ⟨j₁, j₂⟩)
  · exact .inr (.inr ⟨j₁, swap j₂⟩)

/-- geo.conics.brianchon.proof. The tangents at the six points `P 0, …, P 5` are the lines
`F.polarBilin (P i) = 0`. All points of the conic are smooth, two of the tangents have one common point, and
the three lines through opposite common points `y` and `z` pass through `O`. -/
theorem brianchon (two : (1 : K) + 1 ≠ 0) (F : QuadraticForm K (Pt K))
    (irr : ¬ ∃ l m : Pt K →ₗ[K] K, ∀ x, F x = l x * m x)
    (p : Pt K) (np : p ≠ 0) (hp : F p = 0) (smooth : F.polarBilin p ≠ 0) :
    (∀ q : Pt K, q ≠ 0 → F q = 0 → F.polarBilin q ≠ 0) ∧
    ∀ P : Fin 6 → Pt K, (∀ i, P i ≠ 0) → (∀ i, F (P i) = 0) → (∀ i j, i ≠ j → Apart (P i) (P j)) →
      (∀ i j, i ≠ j → ∃ y : Pt K, y ≠ 0 ∧ ∀ x,
        (F.polarBilin (P i) x = 0 ∧ F.polarBilin (P j) x = 0) ↔ ∃ k : K, x = k • y) ∧
      ∃ O : Pt K, O ≠ 0 ∧ ∀ i j k l : Fin 6,
        (i, j, k, l) ∈
          [((0 : Fin 6), (1 : Fin 6), (3 : Fin 6), (4 : Fin 6)), (1, 2, 4, 5), (2, 3, 5, 0)] →
        ∀ y z : Pt K, y ≠ 0 → z ≠ 0 →
          F.polarBilin (P i) y = 0 → F.polarBilin (P j) y = 0 →
          F.polarBilin (P k) z = 0 → F.polarBilin (P l) z = 0 → Apart y z ∧ join y z O := by
  rw [one_add_one_eq_two] at two
  obtain ⟨E, c, nc, eq⟩ := NormalForm.step_one F p np hp smooth irr
  have param (q : Pt K) (nq : q ≠ 0) (hq : F q = 0) :
      ∃ u : Fin 2 → K, u ≠ 0 ∧ ∃ k : K, k ≠ 0 ∧ E q = k • par u := by
    apply par_onto (by simpa using nq)
    rw [eq] at hq
    exact (mul_eq_zero.mp hq).resolve_left nc
  have tangent {q : Pt K} {u : Fin 2 → K} {k : K} (nk : k ≠ 0) (e : E q = k • par u) (x : Pt K) :
      F.polarBilin q x = 0 ↔ tan u ⬝ᵥ E x = 0 := by
    rw [step_one eq e, mul_eq_zero, or_iff_right (neg_ne_zero.mpr (mul_ne_zero nc nk))]
  constructor
  · intro q nq hq z
    obtain ⟨u, hu, k, nk, e⟩ := param q nq hq
    apply tan_ne hu
    ext i
    have := (tangent nk e (E.symm (Pi.single i 1))).mp (by rw [z]; rfl)
    simpa using this
  intro P nP hP ap
  choose u hu k nk e using fun i => param (P i) (nP i) (hP i)
  have h (i j) (ij : i ≠ j) : d (u i) (u j) ≠ 0 := by
    intro z
    obtain ⟨r, hr⟩ := (d_eq_zero (hu j)).mp z
    apply ap i j ij (k i * r ^ 2 / k j)
    apply E.injective
    rw [map_smul, e, e, ← hr, par_smul, smul_smul, smul_smul, div_mul_cancel₀ _ (nk j)]
  constructor
  · intro i j ij
    have cr := cross_ne (tan_ne (hu j)) (tan_apart two (h i j ij))
    refine ⟨E.symm (crossProduct (tan (u i)) (tan (u j))), by simpa using cr, fun x => ?_⟩
    rw [tangent (nk i) (e i), tangent (nk j) (e j)]
    constructor
    · rintro ⟨a, b⟩
      obtain ⟨r, hr⟩ := PascalProjection.common cr cr (by simp) (by simp) a b
      exact ⟨r, by rw [← map_smul, ← hr, E.symm_apply_apply]⟩
    · rintro ⟨r, rfl⟩
      simp
  · obtain ⟨O, nO, H⟩ := step_three two u h
    refine ⟨E.symm O, by simpa using nO, fun i j m l mem y z ny nz iy jy mz lz => ?_⟩
    obtain ⟨a, r, s, b⟩ := H i j m l mem (E y) (E z) (by simpa using ny) (by simpa using nz)
      ((tangent (nk i) (e i) y).mp iy) ((tangent (nk j) (e j) y).mp jy)
      ((tangent (nk m) (e m) z).mp mz) ((tangent (nk l) (e l) z).mp lz)
    exact ⟨fun t ht => a t (by rw [ht, map_smul]), r, s, by rw [b]; simp⟩

/-- geo.conics.brianchon, the last sentence. If `1 + 1 = 0`, then all tangents of `y² = xz` pass through the
point `(0 : 1 : 0)`. -/
theorem characteristic_two (two : (1 : K) + 1 = 0) :
    ∃ F : QuadraticForm K (Pt K), (∀ v, F v = v 1 ^ 2 - v 0 * v 2) ∧
      ∀ v, F v = 0 → v ≠ 0 → F.polarBilin v ≠ 0 ∧ F.polarBilin v ![0, 1, 0] = 0 := by
  rw [one_add_one_eq_two] at two
  let F : QuadraticForm K (Pt K) :=
    linMulLin (LinearMap.proj 1) (LinearMap.proj 1) - linMulLin (LinearMap.proj 0) (LinearMap.proj 2)
  have hF (v : Pt K) : F v = v 1 ^ 2 - v 0 * v 2 := by simp [F, linMulLin_apply]; ring
  have val (v x : Pt K) : F.polarBilin v x = 2 * v 1 * x 1 - v 0 * x 2 - v 2 * x 0 := by
    change F (v + x) - F v - F x = _
    simp only [hF, Pi.add_apply]; ring
  refine ⟨F, hF, fun v hv nv => ⟨fun z => nv ?_, by rw [val, two]; simp⟩⟩
  have a := val v ![1, 0, 0]
  have b := val v ![0, 0, 1]
  rw [z] at a b
  simp at a b
  rw [hF, a] at hv
  have c : v 1 = 0 := by simpa using hv
  ext i; fin_cases i <;> simp [a, b, c]

end Arche.Lessons.Conics.Brianchon
