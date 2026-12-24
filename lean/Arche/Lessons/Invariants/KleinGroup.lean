import Mathlib
namespace Arche.Lessons.Invariants.KleinGroup
noncomputable section
open Matrix Equiv Equiv.Perm
open scoped LinearAlgebra.Projectivization

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℂ
abbrev A5 := alternatingGroup (Fin 5)

/-! ### The fifth root of unity -/

/-- `ε = exp (2 π i / 5)`. -/
def ε : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

lemma prim : IsPrimitiveRoot ε 5 := by
  have := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  simpa [ε] using this

lemma eps_pow : ε ^ 5 = 1 := prim.pow_eq_one
lemma eps_ne : ε ≠ 0 := prim.ne_zero (by norm_num)

lemma eps_sum : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0 := by
  have h : (ε - 1) * (ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1) = 0 := by linear_combination eps_pow
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (prim.ne_one (by norm_num)))

/-- The square root of `5`. -/
abbrev r5 : ℂ := (Real.sqrt 5 : ℝ)

lemma r5_sq : r5 ^ 2 = 5 := by
  rw [r5, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma r5_ne : r5 ≠ 0 := by
  intro h; have := r5_sq; rw [h] at this; norm_num at this

/-! ### The two generators -/

/-- The first generator, the rotation `z ↦ ε z`. -/
def matA : SL := ⟨!![ε ^ 3, 0; 0, ε ^ 2], by
  rw [Matrix.det_fin_two_of]; linear_combination eps_pow⟩

/-- The second generator. -/
def matB : SL := ⟨(1 / r5) • !![ε ^ 4 - ε, ε ^ 2 - ε ^ 3; ε ^ 2 - ε ^ 3, ε - ε ^ 4], by
  have h := r5_ne
  rw [Matrix.det_smul, Matrix.det_fin_two_of, Fintype.card_fin]
  field_simp
  linear_combination ((-5) + (5)*ε + (-1)*ε^2 + (1)*ε^3 + (-1)*ε^4) * eps_sum - r5_sq⟩

/-- Klein's group. -/
def G : Subgroup SL := Subgroup.closure {matA, matB}

lemma A_mem : matA ∈ G := Subgroup.subset_closure (by simp)
lemma B_mem : matB ∈ G := Subgroup.subset_closure (by simp)

/-- The trace of `B` is `0`, so `B² = -1`. -/
lemma B_sq : matB * matB = -1 := by
  have hd := matB.det_coe
  rw [Matrix.det_fin_two] at hd
  have tr : matB.val 1 1 = - matB.val 0 0 := by simp [matB]; ring
  rw [tr] at hd
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [tr] <;> first | linear_combination -hd | ring

/-! ### Points of the sphere -/

/-- The points `x / y` of the sphere `ℂ ∪ {∞}`, as lines in `ℂ²`. -/
abbrev Pt := ℙ ℂ (Fin 2 → ℂ)

lemma mk_eq_iff {v w : Fin 2 → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    (Projectivization.mk ℂ v hv : Pt) = Projectivization.mk ℂ w hw ↔ v 0 * w 1 = v 1 * w 0 := by
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a, rfl⟩; simp; ring
  · intro h
    by_cases h0 : w 0 = 0
    · have h1 : w 1 ≠ 0 := fun h1 => hw (by ext i; fin_cases i <;> simp [h0, h1])
      have : v 0 = 0 := by
        have : v 0 * w 1 = 0 := by rw [h, h0, mul_zero]
        exact (mul_eq_zero.mp this).resolve_right h1
      refine ⟨v 1 / w 1, ?_⟩
      ext i; fin_cases i <;> simp [h0, this, h1]
    · refine ⟨v 0 / w 0, ?_⟩
      ext i; fin_cases i
      · simp [h0]
      · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one]; field_simp; linear_combination h

/-- An element with three fixed points on the sphere is `1` or `-1`. -/
lemma fix_three {g : SL} {p q r : Pt} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hp : g • p = p)
    (hq : g • q = q) (hr : g • r = r) : g = 1 ∨ g = -1 := by
  induction p using Projectivization.ind with | h u hu => ?_
  induction q using Projectivization.ind with | h v hv => ?_
  induction r using Projectivization.ind with | h w hw => ?_
  rw [ne_eq, mk_eq_iff] at hpq hpr hqr
  rw [Projectivization.smul_mk, mk_eq_iff, Matrix.SpecialLinearGroup.smul_def] at hp hq hr
  have hd := g.det_coe
  rw [Matrix.det_fin_two] at hd
  simp only [Matrix.smul_eq_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hp hq hr
  have hΔ : (u 0 * v 1 - u 1 * v 0) * (u 0 * w 1 - u 1 * w 0) * (v 0 * w 1 - v 1 * w 0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hpq) (sub_ne_zero.mpr hpr)) (sub_ne_zero.mpr hqr)
  have hc : g.val 1 0 = 0 := by
    apply (mul_eq_zero.mp _).resolve_right hΔ
    linear_combination -(v 0 * v 1 * w 1 ^ 2 - v 1 ^ 2 * (w 0 * w 1)) * hp +
      (u 0 * u 1 * w 1 ^ 2 - u 1 ^ 2 * (w 0 * w 1)) * hq -
      (u 0 * u 1 * v 1 ^ 2 - u 1 ^ 2 * (v 0 * v 1)) * hr
  have he : g.val 1 1 - g.val 0 0 = 0 := by
    apply (mul_eq_zero.mp _).resolve_right hΔ
    linear_combination (v 0 ^ 2 * w 1 ^ 2 - v 1 ^ 2 * w 0 ^ 2) * hp -
      (u 0 ^ 2 * w 1 ^ 2 - u 1 ^ 2 * w 0 ^ 2) * hq + (u 0 ^ 2 * v 1 ^ 2 - u 1 ^ 2 * v 0 ^ 2) * hr
  have hb : g.val 0 1 = 0 := by
    apply (mul_eq_zero.mp _).resolve_right hΔ
    linear_combination (v 0 ^ 2 * (w 0 * w 1) - v 0 * v 1 * w 0 ^ 2) * hp -
      (u 0 ^ 2 * (w 0 * w 1) - u 0 * u 1 * w 0 ^ 2) * hq +
      (u 0 ^ 2 * (v 0 * v 1) - u 0 * u 1 * v 0 ^ 2) * hr
  have hs : (g.val 0 0 - 1) * (g.val 0 0 + 1) = 0 := by
    rw [hc, mul_zero, sub_zero, sub_eq_zero.mp he] at hd
    linear_combination hd
  rcases mul_eq_zero.mp hs with h | h
  · left
    have h : g.val 0 0 = 1 := sub_eq_zero.mp h
    have h' : g.val 1 1 = 1 := (sub_eq_zero.mp he).trans h
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h, h', hb, hc]
  · right
    have h : g.val 0 0 = -1 := eq_neg_of_add_eq_zero_left h
    have h' : g.val 1 1 = -1 := (sub_eq_zero.mp he).trans h
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h, h', hb, hc]

/-- The twelve points `∞`, `0`, `ε ^ k (ε² + ε³)` and `ε ^ k (ε + ε⁴)`. -/
def vec (i : Fin 12) : Fin 2 → ℂ :=
  if i.val = 0 then ![1, 0] else if i.val = 1 then ![0, 1] else
    if i.val < 7 then ![ε ^ (i.val - 2) * (ε ^ 2 + ε ^ 3), 1] else ![ε ^ (i.val - 7) * (ε + ε ^ 4), 1]

lemma vec_ne (i : Fin 12) : vec i ≠ 0 := by
  unfold vec
  intro h
  split_ifs at h
  · simpa using congrFun h 0
  all_goals simpa using congrFun h 1

/-- The twelve points on the sphere. -/
def pt (i : Fin 12) : Pt := Projectivization.mk ℂ (vec i) (vec_ne i)

lemma v_ne : ε ^ 2 + ε ^ 3 ≠ 0 := by
  intro h; have : (0 : ℂ) = -1 := by
    linear_combination (ε + ε ^ 4) * h * (-1) + ((1) + (-1)*ε + (1)*ε^3) * eps_sum
  norm_num at this

lemma w_ne : ε + ε ^ 4 ≠ 0 := by
  intro h; have : (0 : ℂ) = -1 := by
    linear_combination (ε ^ 2 + ε ^ 3) * h * (-1) + ((1) + (-1)*ε + (1)*ε^3) * eps_sum
  norm_num at this

lemma ring_pow (k : ℕ) (z : ℂ) : (ε ^ k * z) ^ 5 = z ^ 5 := by
  rw [mul_pow, ← pow_mul, mul_comm k, pow_mul, eps_pow, one_pow, one_mul]

lemma ring_sum : (ε ^ 2 + ε ^ 3) ^ 5 + (ε + ε ^ 4) ^ 5 = -11 := by
  linear_combination ((11) + (-11)*ε + (12)*ε^5 + (-12)*ε^6 + (5)*ε^8 + (-5)*ε^9 + (13)*ε^10 + (2)*ε^11 + (-5)*ε^12 + (5)*ε^13 + (-1)*ε^15 + (1)*ε^16) * eps_sum

lemma ring_prod : (ε ^ 2 + ε ^ 3) ^ 5 * (ε + ε ^ 4) ^ 5 = -1 := by
  rw [← mul_pow, show (ε ^ 2 + ε ^ 3) * (ε + ε ^ 4) = -1 by
    linear_combination ((1) + (-1)*ε + (1)*ε^3) * eps_sum]
  norm_num

/-- The two rings of five points are different, since `z ^ 5` has the sum `-11` and the product `-1`. -/
lemma rings_ne (k l : ℕ) : ε ^ k * (ε ^ 2 + ε ^ 3) ≠ ε ^ l * (ε + ε ^ 4) := by
  intro h
  have h := congrArg (· ^ 5) h
  simp only [ring_pow] at h
  have sum := ring_sum
  have pr := ring_prod
  rw [← h] at sum pr
  have : ((-11 / 2 : ℂ)) ^ 2 = -1 := by
    rw [← pr]
    have : (ε ^ 2 + ε ^ 3) ^ 5 = -11 / 2 := by linear_combination sum / 2
    rw [this]; ring
  norm_num at this

lemma ring_inj {k l : ℕ} (hk : k < 5) (hl : l < 5) {z : ℂ} (hz : z ≠ 0)
    (h : ε ^ k * z = ε ^ l * z) : k = l := prim.pow_inj hk hl (mul_right_cancel₀ hz h)

lemma vec_cases (i : Fin 12) : (i.val = 0 ∧ vec i = ![1, 0]) ∨ (i.val = 1 ∧ vec i = ![0, 1]) ∨
    (∃ k < 5, i.val = 2 + k ∧ vec i = ![ε ^ k * (ε ^ 2 + ε ^ 3), 1]) ∨
    ∃ k < 5, i.val = 7 + k ∧ vec i = ![ε ^ k * (ε + ε ^ 4), 1] := by
  have := i.isLt
  unfold vec
  split_ifs with h0 h1 h2
  · exact Or.inl ⟨h0, rfl⟩
  · exact Or.inr (Or.inl ⟨h1, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i.val - 2, by omega, by omega, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i.val - 7, by omega, by omega, rfl⟩))

lemma vec_injective {i j : Fin 12} (h : vec i 0 * vec j 1 = vec i 1 * vec j 0) : i = j := by
  apply Fin.ext
  have hv (k : ℕ) : ε ^ k * (ε ^ 2 + ε ^ 3) ≠ 0 := mul_ne_zero (pow_ne_zero _ eps_ne) v_ne
  have hw (k : ℕ) : ε ^ k * (ε + ε ^ 4) ≠ 0 := mul_ne_zero (pow_ne_zero _ eps_ne) w_ne
  rcases vec_cases i with ⟨hi, ei⟩ | ⟨hi, ei⟩ | ⟨k, hk, hi, ei⟩ | ⟨k, hk, hi, ei⟩ <;>
  rcases vec_cases j with ⟨hj, ej⟩ | ⟨hj, ej⟩ | ⟨l, hl, hj, ej⟩ | ⟨l, hl, hj, ej⟩ <;>
  rw [ei, ej] at h <;>
  simp only [cons_val_zero, cons_val_one, cons_val_fin_one, mul_one, one_mul, mul_zero, zero_mul] at h
  · omega
  · exact absurd h one_ne_zero
  · exact absurd h one_ne_zero
  · exact absurd h one_ne_zero
  · exact absurd h.symm one_ne_zero
  · omega
  · exact absurd h.symm (hv l)
  · exact absurd h.symm (hw l)
  · exact absurd h.symm one_ne_zero
  · exact absurd h (hv k)
  · rw [hi, hj, ring_inj hk hl v_ne h]
  · exact absurd h (rings_ne k l)
  · exact absurd h.symm one_ne_zero
  · exact absurd h (hw k)
  · exact absurd h.symm (rings_ne l k)
  · rw [hi, hj, ring_inj hk hl w_ne h]

lemma pt_injective : Function.Injective pt := fun _ _ h => vec_injective ((mk_eq_iff _ _).mp h)

lemma smul_pt_iff (g : SL) (i j : Fin 12) :
    g • pt i = pt j ↔ (g.val 0 0 * vec i 0 + g.val 0 1 * vec i 1) * vec j 1 =
      (g.val 1 0 * vec i 0 + g.val 1 1 * vec i 1) * vec j 0 := by
  rw [pt, pt, Projectivization.smul_mk, mk_eq_iff, Matrix.SpecialLinearGroup.smul_def]
  simp only [Matrix.smul_eq_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `A` turns the two rings of five points and fixes `∞` and `0`. -/
lemma A_pt (i : Fin 12) : matA • pt i = pt (![0, 1, 3, 4, 5, 6, 2, 8, 9, 10, 11, 7] i) := by
  rw [smul_pt_iff]
  fin_cases i <;> simp [vec, matA] <;> first
    | ring1
    | linear_combination (ε ^ 4 + ε ^ 5) * eps_pow
    | linear_combination (ε ^ 3 + ε ^ 6) * eps_pow

/-- `B` permutes the twelve points. -/
lemma B_pt (i : Fin 12) : matB • pt i = pt (![2, 7, 0, 6, 9, 10, 3, 1, 11, 4, 5, 8] i) := by
  rw [smul_pt_iff]
  fin_cases i
  · simp [vec, matB]; linear_combination ((-1)*ε^1 + (1)*ε^2) * r5⁻¹ * eps_sum
  · simp [vec, matB]; linear_combination ((-1)*ε^3 + (1)*ε^4) * r5⁻¹ * eps_sum
  · simp [vec, matB]; linear_combination ((-1)*ε^1 + (1)*ε^2) * r5⁻¹ * eps_sum
  · simp [vec, matB]; linear_combination ((1)*ε^2 + (-2)*ε^3 + (1)*ε^6 + (1)*ε^7 + (-2)*ε^8 + (1)*ε^10) * r5⁻¹ * eps_sum
  · simp [vec, matB]; linear_combination ((1)*ε^2 + (-2)*ε^3 + (2)*ε^7 + (-1)*ε^8 + (-1)*ε^9 + (1)*ε^10) * r5⁻¹ * eps_sum
  · simp [vec, matB]; linear_combination ((1)*ε^2 + (-2)*ε^3 + (1)*ε^4 + (-1)*ε^5 + (1)*ε^7 + (-1)*ε^8 + (2)*ε^9 + (-1)*ε^10 + (-1)*ε^11 + (1)*ε^12) * r5⁻¹ * eps_sum
  · simp [vec, matB]; linear_combination ((1)*ε^2 + (-2)*ε^3 + (1)*ε^6 + (1)*ε^7 + (-2)*ε^8 + (1)*ε^10) * r5⁻¹ * eps_sum
  · simp [vec, matB]; linear_combination ((-1)*ε^3 + (1)*ε^4) * r5⁻¹ * eps_sum
  · simp [vec, matB]; linear_combination ((1)*ε^2 + (-3)*ε^3 + (2)*ε^4 + (-1)*ε^6 + (2)*ε^7 + (-3)*ε^8 + (2)*ε^9 + (1)*ε^10 + (-2)*ε^11 + (1)*ε^12) * r5⁻¹ * eps_sum
  · simp [vec, matB]; linear_combination ((1)*ε^2 + (-2)*ε^3 + (2)*ε^7 + (-1)*ε^8 + (-1)*ε^9 + (1)*ε^10) * r5⁻¹ * eps_sum
  · simp [vec, matB]; linear_combination ((1)*ε^2 + (-2)*ε^3 + (1)*ε^4 + (-1)*ε^5 + (1)*ε^7 + (-1)*ε^8 + (2)*ε^9 + (-1)*ε^10 + (-1)*ε^11 + (1)*ε^12) * r5⁻¹ * eps_sum
  · simp [vec, matB]; linear_combination ((1)*ε^2 + (-3)*ε^3 + (2)*ε^4 + (-1)*ε^6 + (2)*ε^7 + (-3)*ε^8 + (2)*ε^9 + (1)*ε^10 + (-2)*ε^11 + (1)*ε^12) * r5⁻¹ * eps_sum

lemma involution (u : SL) (h : u*u = 1) : u = 1 ∨ u = -1 := by
  let m := (u : Matrix (Fin 2) (Fin 2) ℂ)
  have e : m*m = 1 := by
    unfold m
    rw [← Matrix.SpecialLinearGroup.coe_mul,h,Matrix.SpecialLinearGroup.coe_one]
  have d : m 0 0 * m 1 1 - m 0 1 * m 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact u.det_coe
  have a := congrArg (fun M => M 0 0) e
  have b := congrArg (fun M => M 0 1) e
  have c := congrArg (fun M => M 1 0) e
  have f := congrArg (fun M => M 1 1) e
  simp [Matrix.mul_apply,Fin.sum_univ_two] at a b c f
  have hn : m 0 0 + m 1 1 ≠ 0 := by
    intro z
    grind
  have hb : m 0 1 = 0 := (mul_eq_zero.mp
    (show m 0 1 * (m 0 0+m 1 1) = 0 by linear_combination b)).resolve_right hn
  have hc : m 1 0 = 0 := (mul_eq_zero.mp
    (show m 1 0 * (m 0 0+m 1 1) = 0 by linear_combination c)).resolve_right hn
  have eq : m 0 0 = m 1 1 := by grind
  have alt : m 0 0 = 1 ∨ m 0 0 = -1 := by grind
  change (u.val 0 0 = 1 ∨ u.val 0 0 = -1) at alt
  unfold m at hb hc eq
  rcases alt with ht|ht
  · left
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [← eq,ht,hb,hc]
  · right
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [← eq,ht,hb,hc]


/-- In a subgroup of `SL₂(ℂ)` that is mapped onto `A₅` with kernel `±1`, the commutator subgroup is
mapped onto `A₅` and contains an element of order `2` modulo `±1`, hence `-1`. So it is the whole group
and all characters are trivial. -/
theorem characters (G : Subgroup SL) (π : G →* A5) (onto : Function.Surjective π)
    (ker : ∀ g : G, π g = 1 ↔ g.val = 1 ∨ g.val = -1)
    (χ : G →* ℂˣ) (g : G) : χ g = 1 := by
  have sur : (commutator G).map π = ⊤ := by
    rw [map_commutator_of_surjective onto,commutator_alternatingGroup_eq_top (by simp)]
  have lift (x : A5) : ∃ y ∈ commutator G, π y = x := by
    exact show x ∈ (commutator G).map π by rw [sur]; trivial
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card (G := A5) 2
    (by unfold A5; rw [card_alternatingGroup,Fintype.card_fin]; decide)
  obtain ⟨y,hy,ey⟩ := lift x
  have square : π (y*y) = 1 := by rw [map_mul,ey,← sq,← hx,pow_orderOf_eq_one]
  have neg : (y*y).val = -1 := by
    rcases (ker _).mp square with one|other
    · have h1 := (ker y).mpr (involution y.val one)
      simp [← ey,h1] at hx
    exact other
  have inc : ∀ z : G, π z = 1 → z ∈ commutator G := by
    intro z hz
    rcases (ker z).mp hz with h|h
    · rw [show z = 1 from Subtype.ext h]; exact Subgroup.one_mem _
    rw [show z = y*y from Subtype.ext (h.trans neg.symm)]
    exact Subgroup.mul_mem _ hy hy
  obtain ⟨z,hz,ez⟩ := lift (π g)
  have h := inc (g*z⁻¹) (by simp [ez])
  apply Group.Abelianization.commutator_le_ker χ
  simpa using Subgroup.mul_mem _ h hz


/-! ### The action on the vertices and the group `A₅`

The rotation by a fifth of a turn about a vertex is a `5`-cycle, and `cyc i` is the one for the
vertex `pt i`. So a rotation of the icosahedron permutes the vertices as an element of `A₅` permutes
these twelve cycles by conjugation. -/

/-- The cycles of the twelve vertices. -/
def cyc : Fin 12 → Fin 5 → Fin 5 :=
  ![![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], ![3, 0, 4, 2, 1], ![2, 4, 1, 0, 3], ![4, 3, 0, 2, 1],
    ![2, 0, 4, 1, 3], ![4, 3, 1, 0, 2], ![1, 4, 3, 0, 2], ![3, 2, 0, 4, 1], ![2, 4, 3, 1, 0],
    ![1, 3, 0, 4, 2], ![3, 2, 4, 1, 0]]

def tA : Perm (Fin 5) := ⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩
def tB : Perm (Fin 5) := ⟨![1, 0, 3, 2, 4], ![1, 0, 3, 2, 4], by decide, by decide⟩

lemma cyc_injective : Function.Injective cyc := by decide +kernel

lemma cyc_faithful : ∀ s : Perm (Fin 5), (∀ i x, s (cyc i x) = cyc i (s x)) → s = 1 := by
  decide +kernel

/-- `g` moves the vertices as `t` moves the cycles. -/
def Rel (g : SL) (t : Perm (Fin 5)) : Prop :=
  ∀ i, ∃ j, g • pt i = pt j ∧ ∀ x, t (cyc i x) = cyc j (t x)

lemma Rel.one : Rel 1 1 := fun i => ⟨i, one_smul _ _, fun _ => rfl⟩

lemma Rel.mul {g h : SL} {s t : Perm (Fin 5)} (hg : Rel g s) (hh : Rel h t) : Rel (g * h) (s * t) := by
  intro i
  obtain ⟨j, h1, h2⟩ := hh i
  obtain ⟨k, h3, h4⟩ := hg j
  exact ⟨k, by rw [mul_smul, h1, h3], fun x => by rw [Perm.mul_apply, h2, h4, Perm.mul_apply]⟩

lemma Rel.inv {g : SL} {s : Perm (Fin 5)} (hg : Rel g s) : Rel g⁻¹ s⁻¹ := by
  choose f h1 h2 using hg
  have inj : Function.Injective f := by
    intro i j h
    apply pt_injective
    apply MulAction.injective g
    change g • pt i = g • pt j
    rw [h1, h1, h]
  intro j
  obtain ⟨i, rfl⟩ := (Finite.injective_iff_surjective.mp inj) j
  refine ⟨i, by rw [← h1, inv_smul_smul], fun x => ?_⟩
  rw [Perm.inv_eq_iff_eq, h2, ← Perm.mul_apply s, mul_inv_cancel, Perm.one_apply]

lemma Rel.unique {g : SL} {s t : Perm (Fin 5)} (hs : Rel g s) (ht : Rel g t) : s = t := by
  rw [← inv_mul_eq_one]
  have h := hs.inv.mul ht
  rw [inv_mul_cancel] at h
  apply cyc_faithful
  intro i x
  obtain ⟨j, h1, h2⟩ := h i
  rw [one_smul] at h1
  rw [h2 x, pt_injective h1]

lemma rel_A : Rel matA tA := fun i => ⟨_, A_pt i, by revert i; decide +kernel⟩
lemma rel_B : Rel matB tB := fun i => ⟨_, B_pt i, by revert i; decide +kernel⟩

lemma exists_rel (g : G) : ∃ t : A5, Rel g.1 t.1 := by
  obtain ⟨g, hg⟩ := g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨⟨tA, mem_alternatingGroup.mpr (by decide)⟩, rel_A⟩
    · exact ⟨⟨tB, mem_alternatingGroup.mpr (by decide)⟩, rel_B⟩
  | one => exact ⟨1, Rel.one⟩
  | mul x y _ _ hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    exact ⟨s * t, hs.mul ht⟩
  | inv x _ hx =>
    obtain ⟨s, hs⟩ := hx
    exact ⟨s⁻¹, hs.inv⟩

/-- The action of `G` on the icosahedron as a homomorphism to `A₅`. -/
def π : G →* A5 where
  toFun g := (exists_rel g).choose
  map_one' := Subtype.ext (Rel.unique (exists_rel 1).choose_spec Rel.one)
  map_mul' g h := Subtype.ext (Rel.unique (exists_rel (g * h)).choose_spec
    ((exists_rel g).choose_spec.mul (exists_rel h).choose_spec))

lemma π_rel (g : G) : Rel g.1 (π g).1 := (exists_rel g).choose_spec

lemma π_A : (π ⟨matA, A_mem⟩).1 = tA := Rel.unique (π_rel _) rel_A
lemma π_B : (π ⟨matB, B_mem⟩).1 = tB := Rel.unique (π_rel _) rel_B

lemma neg_one_mem : (-1 : SL) ∈ G := by
  rw [← B_sq]; exact G.mul_mem B_mem B_mem

lemma smul_neg_one (p : Pt) : (-1 : SL) • p = p := by
  induction p using Projectivization.ind with | h v hv => ?_
  rw [Projectivization.smul_mk, mk_eq_iff, Matrix.SpecialLinearGroup.smul_def]
  simp [mul_comm]

/-- Only `1` and `-1` act trivially. -/
lemma π_eq_one (g : G) : π g = 1 ↔ g.1 = 1 ∨ g.1 = -1 := by
  constructor
  · intro h
    have fix (i : Fin 12) : g.1 • pt i = pt i := by
      obtain ⟨j, h1, h2⟩ := π_rel g i
      rw [h] at h2
      rw [h1, cyc_injective (show cyc i = cyc j from funext h2)]
    exact fix_three (pt_injective.ne (by decide : (0 : Fin 12) ≠ 1))
      (pt_injective.ne (by decide : (0 : Fin 12) ≠ 2)) (pt_injective.ne (by decide : (1 : Fin 12) ≠ 2))
      (fix 0) (fix 1) (fix 2)
  · intro h
    have : Rel g.1 1 := by
      rcases h with h | h
      · rw [h]; exact Rel.one
      · rw [h]; exact fun i => ⟨i, smul_neg_one _, fun _ => rfl⟩
    exact Subtype.ext (Rel.unique (π_rel g) this)

/-- The image has at least `6 · 5` elements: the powers of `A` fix `∞`, and `∞` has at least the six
images `∞` and `ε ^ k v`. The group `A₅` is simple, so it has no subgroup of index `2`. -/
lemma π_surjective : Function.Surjective π := by
  rw [← MonoidHom.range_eq_top]
  let K := π.range
  let a : K := ⟨π ⟨matA, A_mem⟩, ⟨_, rfl⟩⟩
  let b : K := ⟨π ⟨matB, B_mem⟩, ⟨_, rfl⟩⟩
  have ha : a.1.1 = tA := π_A
  have hb : b.1.1 = tB := π_B
  have table : Function.Injective fun p : Fin 6 × Fin 5 =>
      (if p.1 = 5 then 1 else tA ^ (p.1 : ℕ) * tB) * tA ^ (p.2 : ℕ) := by decide +kernel
  have inj : Function.Injective fun p : Fin 6 × Fin 5 =>
      (if p.1 = 5 then 1 else a ^ (p.1 : ℕ) * b) * a ^ (p.2 : ℕ) := by
    intro p q h
    apply table
    have := congrArg (fun k : K => k.1.1) h
    simp only [apply_ite (fun k : K => k.1.1), Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_one,
      ha, hb] at this
    simpa only [apply_ite (fun k : K => k.1.1), Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_one,
      ha, hb] using this
  have big : 30 ≤ Nat.card K := by
    simpa using Nat.card_le_card_of_injective _ inj
  have card : Nat.card A5 = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
  have mul := K.card_mul_index
  rw [card] at mul
  have ipos : K.index ≠ 0 := by rintro h; rw [h] at mul; omega
  have small : K.index ≤ 2 := by
    by_contra h
    have : 30 * 3 ≤ Nat.card K * K.index := Nat.mul_le_mul big (by omega)
    omega
  have : K.index = 1 ∨ K.index = 2 := by omega
  rcases this with h | h
  · exact Subgroup.index_eq_one.mp h
  · exfalso
    have := Subgroup.normal_of_index_eq_two h
    have simple : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
    rcases this.eq_bot_or_eq_top with h' | h'
    · rw [h', Subgroup.card_bot] at big; omega
    · rw [h', Subgroup.index_top] at h; omega

/-- The group has `120` elements. -/
lemma card_G : Nat.card G = 120 := by
  have card : Nat.card A5 = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
  have ker : Nat.card π.ker = 2 := by
    let n : G := ⟨-1, neg_one_mem⟩
    have ne : (1 : G) ≠ n := by
      intro h
      have := congrArg (fun g : G => g.1.val 0 0) h
      simp [n] at this
      norm_num [self_eq_neg] at this
    have e : (π.ker : Set G) = {1, n} := by
      ext g
      change π g = 1 ↔ g = 1 ∨ g = n
      rw [π_eq_one, Subtype.ext_iff, Subtype.ext_iff]
      rfl
    change Nat.card (π.ker : Set G) = 2
    rw [e, Nat.card_coe_set_eq, Set.ncard_pair ne]
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker, ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π π_surjective).toEquiv, card]

instance : Finite G := Nat.finite_of_card_ne_zero (by rw [card_G]; norm_num)

/-- Every character of `G` is trivial. -/
lemma character_trivial (χ : G →* ℂˣ) (g : G) : χ g = 1 := characters G π π_surjective π_eq_one χ g

end
end Arche.Lessons.Invariants.KleinGroup
