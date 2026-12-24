import Arche.Lessons.Forms.Inertia
import Arche.Lessons.Forms.Diagonal

/-!
# The normal forms of a quadratic equation

Certificate for `geo.conics.quadrics.proof`. The quadratic part is diagonalised, the linear
terms are absorbed by the squares, and what remains is a new coordinate or a constant. The
critical points separate the three types, and the law of inertia determines the signs.
-/

namespace Arche.Lessons.Conics.Quadrics

open Module Arche.Lessons.Forms

variable {n : ℕ}

/-- A polynomial function of degree two on `ℝⁿ`. -/
def DegreeTwo (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ (Q : QuadraticForm ℝ (Fin n → ℝ)) (l : (Fin n → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
    Q ≠ 0 ∧ ∀ x, f x = Q x + l x + c

/-- The form `y₁² + … + y_p² - y_{p+1}² - … - y_{p+q}²`. -/
def I (p q : ℕ) (y : Fin n → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < p), y i ^ 2 -
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => p ≤ (i : ℕ) ∧ (i : ℕ) < p + q), y i ^ 2

/-- The three types. -/
inductive Kind
  | one | two | three

/-- The three normal forms. The coordinate `y_{p+q+1}` has the index `p + q`, counted from
`0`; the value for `p + q ≥ n` is not used. -/
def normal : Kind → ℕ → ℕ → (Fin n → ℝ) → ℝ
  | .one, p, q, y => I p q y
  | .two, p, q, y => I p q y - 1
  | .three, p, q, y => I p q y - if h : p + q < n then y ⟨p + q, h⟩ else 0

/-- The conditions on `p` and `q` in the three types. -/
def Admissible (n : ℕ) : Kind → ℕ → ℕ → Prop
  | .one, p, q => 1 ≤ p + q ∧ p + q ≤ n ∧ q ≤ p
  | .two, p, q => 1 ≤ p + q ∧ p + q ≤ n
  | .three, p, q => 1 ≤ p + q ∧ p + q ≤ n ∧ q ≤ p ∧ p + q < n

/-- `g(y) = k f(φ(y))` for an affine bijection `φ` and a number `k ≠ 0`. -/
def Sim (f g : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ (φ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (k : ℝ), k ≠ 0 ∧ ∀ y, k * f (φ y) = g y

theorem Sim.symm {f g : (Fin n → ℝ) → ℝ} : Sim f g → Sim g f := by
  rintro ⟨φ, k, hk, h⟩
  refine ⟨φ.symm, k⁻¹, inv_ne_zero hk, fun y => ?_⟩
  rw [← h, φ.apply_symm_apply, inv_mul_cancel_left₀ hk]

theorem Sim.trans {f g h : (Fin n → ℝ) → ℝ} : Sim f g → Sim g h → Sim f h := by
  rintro ⟨φ, k, hk, h1⟩ ⟨ψ, m, hm, h2⟩
  refine ⟨ψ.trans φ, m * k, mul_ne_zero hm hk, fun y => ?_⟩
  rw [← h2, ← h1, mul_assoc]; rfl

/-- The coefficients of `I p q`. -/
noncomputable def sgn (p q : ℕ) (i : Fin n) : ℝ :=
  if (i : ℕ) < p then 1 else if (i : ℕ) < p + q then -1 else 0

theorem I_eq (p q : ℕ) (y : Fin n → ℝ) : I p q y = ∑ i, sgn p q i * y i ^ 2 := by
  rw [I, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold sgn
  split_ifs <;> first | omega | simp

/-- The coefficients `1`, `-1` and `0`. -/
def Signs (ε : Fin n → ℝ) : Prop := (∀ i, ε i = 1 ∨ ε i = -1 ∨ ε i = 0) ∧ ∃ i, ε i ≠ 0

/-- Multiply each coordinate by a number that is not `0`. -/
noncomputable def scale (w : Fin n → ℝ) (hw : ∀ i, w i ≠ 0) :
    (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfNeZero ℝ ℝ (w i) (hw i)

theorem scale_apply (w : Fin n → ℝ) (hw : ∀ i, w i ≠ 0) (y : Fin n → ℝ) (i : Fin n) :
    scale w hw y i = w i * y i := rfl

/-- Step 1. The quadratic part becomes a sum of squares with signs. -/
theorem step_one {f : (Fin n → ℝ) → ℝ} (hf : DegreeTwo f) :
    ∃ (ε b : Fin n → ℝ) (c : ℝ), Signs ε ∧
      Sim f fun y => ∑ i, (ε i * y i ^ 2 + b i * y i) + c := by
  obtain ⟨Q, l, c, hQ, hf⟩ := hf
  let B := QuadraticMap.associated (R := ℝ) Q
  have hB (x) : B x x = Q x := QuadraticMap.associated_eq_self_apply ℝ Q x
  obtain ⟨a', -, ha'⟩ := Diagonal.orthogonal (K := ℝ) two_ne_zero B
    (fun x y => QuadraticMap.associated_isSymm ℝ Q x y)
  let e : Fin (finrank ℝ (Fin n → ℝ)) ≃ Fin n := finCongr (finrank_fin_fun ℝ)
  let a : Basis (Fin n) ℝ (Fin n → ℝ) := a'.reindex e
  let d : Fin n → ℝ := fun i => B (a i) (a i)
  have ha (x) : Q x = ∑ i, d i * a.repr x i ^ 2 := by
    rw [← hB, ha', ← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [d, a]
  let w : Fin n → ℝ := fun i => if d i = 0 then 1 else (√|d i|)⁻¹
  have hw (i) : w i ≠ 0 := by
    by_cases h : d i = 0
    · simp [w, h]
    · simp only [w, h, ite_false]
      exact inv_ne_zero (Real.sqrt_ne_zero'.2 (abs_pos.2 h))
  let L := (scale w hw).trans a.equivFun.symm
  have hL (y) (i) : a.repr (L y) i = w i * y i := by
    have : a.equivFun (L y) = scale w hw y := a.equivFun.apply_symm_apply _
    exact congrFun this i
  refine ⟨fun i => d i * w i ^ 2, fun i => l (L (Pi.single i 1)), c, ⟨fun i => ?_, ?_⟩,
    L.toAffineEquiv, 1, one_ne_zero, fun y => ?_⟩
  · by_cases h : d i = 0
    · right; right; simp [h]
    · have h2 : w i ^ 2 = |d i|⁻¹ := by
        simp only [w, h, ite_false]
        rw [inv_pow, Real.sq_sqrt (abs_nonneg _)]
      simp only [h2]
      rcases lt_or_gt_of_ne h with h' | h'
      · right; left; rw [abs_of_neg h']; field_simp
      · left; rw [abs_of_pos h']; field_simp
  · by_contra! h
    apply hQ
    ext x
    rw [ha]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [(mul_eq_zero.1 (h i)).resolve_right (pow_ne_zero 2 (hw i)), zero_mul]
  · have hl : l (L y) = ∑ i, l (L (Pi.single i 1)) * y i := by
      have := (l ∘ₗ L.toLinearMap).pi_apply_eq_sum_univ y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, smul_eq_mul] at this
      rw [this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm]
      congr 3
      funext j
      simp [Pi.single_apply, eq_comm]
    rw [one_mul, LinearEquiv.coe_toAffineEquiv, hf, ha, hl]
    beta_reduce
    rw [Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hL]; ring

/-- Step 2. Complete the squares by a translation. -/
theorem step_two {ε : Fin n → ℝ} (hε : Signs ε) (b : Fin n → ℝ) (c : ℝ) :
    ∃ (b' : Fin n → ℝ) (c' : ℝ), (∀ i, ε i ≠ 0 → b' i = 0) ∧
      Sim (fun y => ∑ i, (ε i * y i ^ 2 + b i * y i) + c)
        fun y => ∑ i, (ε i * y i ^ 2 + b' i * y i) + c' := by
  refine ⟨fun i => if ε i = 0 then b i else 0, c - ∑ i, ε i * b i ^ 2 / 4,
    fun i hi => ite_eq_right hi,
    AffineEquiv.constVAdd ℝ _ (fun i => -(ε i * b i / 2)), 1, one_ne_zero, fun y => ?_⟩
  beta_reduce
  rw [one_mul, add_sub_assoc', add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change ε i * (-(ε i * b i / 2) + y i) ^ 2 + b i * (-(ε i * b i / 2) + y i) = _
  rcases hε.1 i with h | h | h <;> simp [h] <;> ring

/-- The number of indices with `a ≤ i < b`. -/
theorem card_between {a b : ℕ} (hb : b ≤ n) :
    (Finset.univ.filter fun i : Fin n => a ≤ (i : ℕ) ∧ (i : ℕ) < b).card = b - a := by
  rw [← Nat.card_Ico, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply, Finset.mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩

/-- Step 3, the order of the coordinates: first the plus signs, then the minus signs, then the
marked coordinates. -/
theorem order {ε : Fin n → ℝ} (hε : Signs ε) (m : Fin n → Prop) [DecidablePred m]
    (hm : ∀ i, m i → ε i = 0) {p q : ℕ}
    (hp : (Finset.univ.filter fun i => ε i = 1).card = p)
    (hq : (Finset.univ.filter fun i => ε i = -1).card = q) :
    1 ≤ p + q ∧ p + q + (Finset.univ.filter m).card ≤ n ∧ ∃ σ : Equiv.Perm (Fin n),
      (∀ i, ε (σ i) = sgn p q i) ∧
      ∀ i, m (σ i) ↔ p + q ≤ (i : ℕ) ∧ (i : ℕ) < p + q + (Finset.univ.filter m).card := by
  classical
  set r := (Finset.univ.filter m).card with hr
  let g : Fin n → Fin 4 := fun i =>
    if ε i = 1 then 0 else if ε i = -1 then 1 else if m i then 2 else 3
  have g0 (i) : g i = 0 ↔ ε i = 1 := by
    simp only [g]; split_ifs <;> simp_all
  have g1 (i) : g i = 1 ↔ ε i = -1 := by
    simp only [g]
    split_ifs with h1 h2 h3 <;> simp_all
    norm_num
  have g2 (i) : g i = 2 ↔ m i := by
    have := hm i
    simp only [g]
    split_ifs with h1 h2 h3 <;> simp_all
    · intro h; have := hm i h; rw [h1] at this; norm_num at this
    · intro h; have := hm i h; rw [h2] at this; norm_num at this
  have total : ∑ k : Fin 4, (Finset.univ.filter fun i => g i = k).card = n := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)),
      Finset.card_univ, Fintype.card_fin]
  rw [Fin.sum_univ_four] at total
  simp only [g0, g1, g2, hp, hq, ← hr] at total
  have bound : p + q + r ≤ n := by omega
  let s : Fin n → Fin 4 := fun i =>
    if (i : ℕ) < p then 0 else if (i : ℕ) < p + q then 1 else
      if (i : ℕ) < p + q + r then 2 else 3
  have s0 (i) : s i = 0 ↔ 0 ≤ (i : ℕ) ∧ (i : ℕ) < p := by
    simp only [s]; split_ifs <;> simp <;> omega
  have s1 (i) : s i = 1 ↔ p ≤ (i : ℕ) ∧ (i : ℕ) < p + q := by
    simp only [s]; split_ifs <;> simp <;> omega
  have s2 (i) : s i = 2 ↔ p + q ≤ (i : ℕ) ∧ (i : ℕ) < p + q + r := by
    simp only [s]; split_ifs <;> simp <;> omega
  have s3 (i) : s i = 3 ↔ p + q + r ≤ (i : ℕ) ∧ (i : ℕ) < n := by
    simp only [s]; split_ifs <;> simp <;> omega
  have same (k : Fin 4) : Fintype.card {i // s i = k} = Fintype.card {i // g i = k} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    fin_cases k
    · change (Finset.univ.filter fun i => s i = 0).card =
        (Finset.univ.filter fun i => g i = 0).card
      simp only [s0, g0, hp]; rw [card_between (by omega)]; omega
    · change (Finset.univ.filter fun i => s i = 1).card =
        (Finset.univ.filter fun i => g i = 1).card
      simp only [s1, g1, hq]; rw [card_between (by omega)]; omega
    · change (Finset.univ.filter fun i => s i = 2).card =
        (Finset.univ.filter fun i => g i = 2).card
      simp only [s2, g2, ← hr]; rw [card_between (by omega)]; omega
    · change (Finset.univ.filter fun i => s i = 3).card =
        (Finset.univ.filter fun i => g i = 3).card
      simp only [s3]; rw [card_between le_rfl]; omega
  let σ : Equiv.Perm (Fin n) := Equiv.ofFiberEquiv fun k => Fintype.equivOfCardEq (same k)
  have hσ (i) : g (σ i) = s i := Equiv.ofFiberEquiv_map _ i
  refine ⟨?_, bound, σ, fun i => ?_, fun i => by rw [← g2, hσ, s2]⟩
  · obtain ⟨i, hi⟩ := hε.2
    rcases hε.1 i with h | h | h
    · have : 0 < p := hp ▸ Finset.card_pos.2 ⟨i, by simp [h]⟩
      omega
    · have : 0 < q := hq ▸ Finset.card_pos.2 ⟨i, by simp [h]⟩
      omega
    · exact absurd h hi
  · unfold sgn
    split_ifs with h1 h2
    · rw [← g0, hσ, s0]; omega
    · rw [← g1, hσ, s1]; omega
    · rcases hε.1 (σ i) with h | h | h
      · rw [← g0, hσ, s0] at h; omega
      · rw [← g1, hσ, s1] at h; omega
      · exact h

theorem Signs.neg {ε : Fin n → ℝ} (hε : Signs ε) : Signs fun i => -ε i := by
  refine ⟨fun i => ?_, hε.2.imp fun i hi => neg_ne_zero.2 hi⟩
  rcases hε.1 i with h | h | h <;> simp [h]

/-- The change of the order of the coordinates. -/
theorem reorder (σ : Equiv.Perm (Fin n)) (g : (Fin n → ℝ) → ℝ) :
    Sim g fun y => g (y ∘ σ.symm) :=
  ⟨(LinearEquiv.funCongrLeft ℝ ℝ σ.symm).toAffineEquiv, 1, one_ne_zero, fun _ => one_mul _⟩

theorem reorder_sum {ε : Fin n → ℝ} {p q : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : ∀ i, ε (σ i) = sgn p q i) (y : Fin n → ℝ) :
    ∑ i, ε i * (y ∘ σ.symm) i ^ 2 = I p q y := by
  rw [I_eq, ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h, Function.comp_apply, σ.symm_apply_apply]

/-- Step 3, type 1. -/
theorem step_three_one {ε : Fin n → ℝ} (hε : Signs ε) :
    ∃ p q, Admissible n .one p q ∧ Sim (fun y => ∑ i, ε i * y i ^ 2) (normal .one p q) := by
  wlog hpq : (Finset.univ.filter fun i => ε i = -1).card ≤
      (Finset.univ.filter fun i => ε i = 1).card generalizing ε
  · -- multiply by `-1`
    obtain ⟨p, q, h1, h2⟩ := this hε.neg (by simp only [neg_eq_iff_eq_neg, neg_neg]; omega)
    refine ⟨p, q, h1, .trans ⟨AffineEquiv.refl ℝ _, -1, by norm_num, fun y => ?_⟩ h2⟩
    simp [Finset.sum_neg_distrib]
  obtain ⟨h1, h2, σ, h3, -⟩ := order hε (fun _ => False) (fun _ h => h.elim) rfl rfl
  refine ⟨_, _, ⟨h1, by omega, hpq⟩, (reorder σ _).trans
    ⟨AffineEquiv.refl ℝ _, 1, one_ne_zero, fun y => ?_⟩⟩
  rw [one_mul]; exact reorder_sum h3 y

/-- Step 3, type 2. -/
theorem step_three_two {ε : Fin n → ℝ} (hε : Signs ε) {c : ℝ} (hc : c ≠ 0) :
    ∃ p q, Admissible n .two p q ∧
      Sim (fun y => ∑ i, ε i * y i ^ 2 + c) (normal .two p q) := by
  -- multiply by `-1/c` and replace `y` by `√|c| y`
  have key : ∃ δ : Fin n → ℝ, Signs δ ∧
      Sim (fun y => ∑ i, ε i * y i ^ 2 + c) fun y => ∑ i, δ i * y i ^ 2 - 1 := by
    have hs : ∀ _ : Fin n, √|c| ≠ 0 := fun _ => Real.sqrt_ne_zero'.2 (abs_pos.2 hc)
    have h2 : √|c| ^ 2 = |c| := Real.sq_sqrt (abs_nonneg _)
    rcases lt_or_gt_of_ne hc with h | h
    · refine ⟨ε, hε, (scale _ hs).toAffineEquiv, -1 / c, by simp [hc], fun y => ?_⟩
      simp only [LinearEquiv.coe_toAffineEquiv, scale_apply, mul_pow, h2]
      rw [abs_of_neg h]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        field_simp
      · field_simp
    · refine ⟨_, hε.neg, (scale _ hs).toAffineEquiv, -1 / c, by simp [hc], fun y => ?_⟩
      simp only [LinearEquiv.coe_toAffineEquiv, scale_apply, mul_pow, h2]
      rw [abs_of_pos h]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        field_simp
      · field_simp
  obtain ⟨δ, hδ, hsim⟩ := key
  obtain ⟨h1, h2, σ, h3, -⟩ := order hδ (fun _ => False) (fun _ h => h.elim) rfl rfl
  refine ⟨_, _, ⟨h1, by omega⟩, (hsim.trans (reorder σ _)).trans
    ⟨AffineEquiv.refl ℝ _, 1, one_ne_zero, fun y => ?_⟩⟩
  rw [one_mul]; exact congrArg (· - 1) (reorder_sum h3 y)

/-- Step 3, type 3, first part: the remaining linear function is a coordinate. -/
theorem new_coordinate {ε b : Fin n → ℝ} (hb : ∀ i, ε i ≠ 0 → b i = 0) (c : ℝ) {j : Fin n}
    (hj : b j ≠ 0) :
    Sim (fun y => ∑ i, (ε i * y i ^ 2 + b i * y i) + c) fun y => ∑ i, ε i * y i ^ 2 - y j := by
  have hεj : ε j = 0 := by_contra fun h => hj (hb j h)
  -- the linear part of the change of coordinates
  let l : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i, b i • LinearMap.proj i
  have hl (y : Fin n → ℝ) : l y = ∑ i, b i * y i := by simp [l]
  let T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.id - (LinearMap.single ℝ (fun _ => ℝ) j) ∘ₗ (l + LinearMap.proj j)
  have Tj (y) : T y j = -l y := by simp [T]
  have Ti (y) {i} (hi : i ≠ j) : T y i = y i := by simp [T, hi]
  have inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hi {i} (hi : i ≠ j) : y i = 0 := by rw [← Ti y hi, hy]; rfl
    have h := Tj y
    rw [hy, hl, Finset.sum_eq_single j (fun i _ h => by rw [hi h, mul_zero]) (by simp)] at h
    have hyj : y j = 0 := by
      have h' : b j * y j = 0 := by simpa using h.symm
      exact (mul_eq_zero.1 h').resolve_left hj
    funext i
    by_cases h : i = j
    · rw [h, hyj]; rfl
    · exact hi h
  let ψ := (LinearEquiv.ofInjectiveEndo T inj).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ _ (Pi.single j (-c) : Fin n → ℝ))
  have ψj (y) : ψ y j = -(l y + c) := by
    change (Pi.single j (-c) : Fin n → ℝ) j + T y j = _
    rw [Tj, Pi.single_eq_same]; ring
  have ψi (y) {i} (hi : i ≠ j) : ψ y i = y i := by
    change (Pi.single j (-c) : Fin n → ℝ) i + T y i = _
    rw [Ti y hi, Pi.single_eq_of_ne hi, zero_add]
  refine Sim.symm ⟨ψ, 1, one_ne_zero, fun y => ?_⟩
  beta_reduce
  rw [one_mul, ψj, hl, Finset.sum_add_distrib, sub_neg_eq_add, add_assoc]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = j
  · rw [h, hεj, zero_mul, zero_mul]
  · rw [ψi y h]

/-- Step 3, type 3. -/
theorem step_three_three {ε : Fin n → ℝ} (hε : Signs ε) {j : Fin n} (hj : ε j = 0) :
    ∃ p q, Admissible n .three p q ∧
      Sim (fun y => ∑ i, ε i * y i ^ 2 - y j) (normal .three p q) := by
  wlog hpq : (Finset.univ.filter fun i => ε i = -1).card ≤
      (Finset.univ.filter fun i => ε i = 1).card generalizing ε
  · -- multiply by `-1` and change the sign of the coordinate `y_j`
    obtain ⟨p, q, h1, h2⟩ := this hε.neg (by rw [hj, neg_zero])
      (by simp only [neg_eq_iff_eq_neg, neg_neg]; omega)
    have hw : ∀ i, (if i = j then (-1 : ℝ) else 1) ≠ 0 := by
      intro i; split_ifs <;> norm_num
    refine ⟨p, q, h1, .trans ⟨(scale _ hw).toAffineEquiv, -1, by norm_num, fun y => ?_⟩ h2⟩
    simp only [LinearEquiv.coe_toAffineEquiv, scale_apply, ite_true]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    · ring
  obtain ⟨h1, h2, σ, h3, h4⟩ := order hε (fun i => i = j) (fun i h => h ▸ hj) rfl rfl
  have one : (Finset.univ.filter fun i : Fin n => i = j).card = 1 := by
    rw [Finset.filter_eq' Finset.univ j]; simp
  rw [one] at h2 h4
  refine ⟨_, _, ⟨h1, by omega, hpq, by omega⟩, (reorder σ _).trans
    ⟨AffineEquiv.refl ℝ _, 1, one_ne_zero, fun y => ?_⟩⟩
  rw [one_mul]
  simp only [AffineEquiv.refl_apply, normal]
  rw [reorder_sum h3, dite_eq_left (by omega)]
  congr 1
  rw [Function.comp_apply]
  congr 1
  rw [Equiv.symm_apply_eq, eq_comm, h4]
  simp

/-- Part (a). -/
theorem existence {f : (Fin n → ℝ) → ℝ} (hf : DegreeTwo f) :
    ∃ τ p q, Admissible n τ p q ∧ Sim f (normal τ p q) := by
  obtain ⟨ε, b₀, c₀, hε, h1⟩ := step_one hf
  obtain ⟨b, c, hb, h2⟩ := step_two hε b₀ c₀
  have h := h1.trans h2
  by_cases hj : ∃ j, b j ≠ 0
  · obtain ⟨j, hj⟩ := hj
    obtain ⟨p, q, h3, h4⟩ := step_three_three hε (by_contra fun h => hj (hb j h))
    exact ⟨_, p, q, h3, (h.trans (new_coordinate hb c hj)).trans h4⟩
  · push Not at hj
    simp only [hj, zero_mul, add_zero] at h
    by_cases hc : c = 0
    · obtain ⟨p, q, h3, h4⟩ := step_three_one hε
      simp only [hc, add_zero] at h
      exact ⟨_, p, q, h3, h.trans h4⟩
    · obtain ⟨p, q, h3, h4⟩ := step_three_two hε hc
      exact ⟨_, p, q, h3, h.trans h4⟩

/-- The gradient of `g` is `0` at `y`. -/
def Critical (g : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : Prop :=
  HasFDerivAt g (0 : (Fin n → ℝ) →L[ℝ] ℝ) y

/-- Step 4. An affine bijection and a factor send critical points to critical points and
multiply the critical value by the factor. -/
theorem critical {f g : (Fin n → ℝ) → ℝ} {φ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)} {k : ℝ}
    (h : ∀ y, k * f (φ y) = g y) {x : Fin n → ℝ} (hx : Critical f x) :
    Critical g (φ.symm x) ∧ g (φ.symm x) = k * f x := by
  refine ⟨?_, by rw [← h, φ.apply_symm_apply]⟩
  have d : HasFDerivAt φ (LinearMap.toContinuousLinearMap φ.linear.toLinearMap)
      (φ.symm x) := by
    have e : (φ : (Fin n → ℝ) → Fin n → ℝ) =
        fun y => LinearMap.toContinuousLinearMap φ.linear.toLinearMap y + φ 0 := by
      funext y
      have := φ.map_vadd 0 y
      simpa using this
    rw [e]
    exact (ContinuousLinearMap.hasFDerivAt _).add_const _
  rw [← φ.apply_symm_apply x] at hx
  have := (hx.comp (φ.symm x) d).const_mul k
  rw [ContinuousLinearMap.zero_comp, smul_zero] at this
  exact this.congr_of_eventuallyEq (.of_forall fun y => (h y).symm)

/-- At a critical point every derivative along a line is `0`. -/
theorem critical_line {g : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ} (h : Critical g y)
    (v : Fin n → ℝ) : HasDerivAt (fun t : ℝ => g (y + t • v)) 0 0 := by
  have d : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have h' : HasFDerivAt g (0 : (Fin n → ℝ) →L[ℝ] ℝ) (y + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]; exact h
  exact h'.comp_hasDerivAt (0 : ℝ) d

/-- The value of `I p q` on the line through `y` in the direction of a coordinate. -/
theorem I_line (p q : ℕ) (y : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    I p q (y + t • Pi.single i 1) = I p q y + sgn p q i * (2 * t * y i + t ^ 2) := by
  rw [I_eq, I_eq, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i]
  · simp; ring
  · intro j _ hj; simp [hj]
  · simp

/-- Step 4. Type 3 has no critical point: the derivative with respect to `y_{p+q+1}` is
`-1`. -/
theorem no_critical {p q : ℕ} (h : p + q < n) (y : Fin n → ℝ) :
    ¬ Critical (normal .three p q) y := by
  intro hy
  have h1 := critical_line hy (Pi.single ⟨p + q, h⟩ 1)
  have e : (fun t : ℝ => normal .three p q (y + t • Pi.single ⟨p + q, h⟩ 1)) =
      fun t => normal .three p q y + -t := by
    funext t
    have hs : sgn p q (⟨p + q, h⟩ : Fin n) = 0 := by simp [sgn]
    simp only [normal, I_line, hs, dite_eq_left h]
    simp
    ring
  rw [e] at h1
  have h2 := h1.unique ((hasDerivAt_neg (0 : ℝ)).const_add _)
  norm_num at h2

/-- The coordinate `y_i` as a continuous linear form. -/
def coordinate (i : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

/-- Step 4. The critical points of `I p q` are the zeros of the first `p + q` coordinates;
the value there is `0`. -/
theorem critical_I {p q : ℕ} (y : Fin n → ℝ) :
    Critical (I p q) y ↔ ∀ i : Fin n, (i : ℕ) < p + q → y i = 0 := by
  constructor
  · intro hy i hi
    have h1 := critical_line hy (Pi.single i 1)
    simp only [I_line] at h1
    have h2 : HasDerivAt (fun t : ℝ => I p q y + sgn p q i * (2 * t * y i + t ^ 2))
        (sgn p q i * (2 * y i)) 0 := by
      have a : HasDerivAt (fun t : ℝ => 2 * t * y i + t ^ 2) (2 * y i) 0 := by
        have a1 := ((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const (y i)
        have a2 := hasDerivAt_pow 2 (0 : ℝ)
        have a3 := a1.fun_add a2
        rwa [show (2 : ℝ) * 1 * y i + ((2 : ℕ) : ℝ) * 0 ^ (2 - 1) = 2 * y i by norm_num] at a3
      exact (a.const_mul (sgn p q i)).const_add (I p q y)
    have h3 := h1.unique h2
    have hs : sgn p q i ≠ 0 := by
      unfold sgn; split_ifs <;> norm_num
    have h4 := (mul_eq_zero.1 h3.symm).resolve_left hs
    linarith
  · intro h
    have a : HasFDerivAt (fun x : Fin n → ℝ => ∑ i, sgn p q i * x i ^ 2)
        (∑ i, sgn p q i • ((2 * y i) • coordinate i)) y := by
      refine HasFDerivAt.fun_sum fun i _ => ?_
      have := ((hasFDerivAt_apply (𝕜 := ℝ) i y).pow 2).const_mul (sgn p q i)
      simpa [coordinate] using this
    have e : (∑ i, sgn p q i • ((2 * y i) • coordinate i) :
        (Fin n → ℝ) →L[ℝ] ℝ) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : (i : ℕ) < p + q
      · rw [h i hi, mul_zero, zero_smul, smul_zero]
      · have : sgn p q i = 0 := by unfold sgn; split_ifs <;> first | omega | rfl
        rw [this, zero_smul]
    rw [e] at a
    exact a.congr_of_eventuallyEq (.of_forall fun x => I_eq p q x)

theorem critical_value {p q : ℕ} {y : Fin n → ℝ} (h : Critical (I p q) y) :
    I p q y = 0 := by
  rw [I_eq]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : (i : ℕ) < p + q
  · rw [(critical_I y).1 h i hi]; ring
  · have : sgn p q i = 0 := by unfold sgn; split_ifs <;> first | omega | rfl
    rw [this, zero_mul]

theorem critical_two {p q : ℕ} {y : Fin n → ℝ} :
    Critical (normal .two p q) y ↔ Critical (I p q) y := by
  constructor
  · intro h
    refine (HasFDerivAt.add_const (1 : ℝ) h).congr_of_eventuallyEq (.of_forall fun x => ?_)
    simp [normal]
  · intro h; exact HasFDerivAt.sub_const (1 : ℝ) h

/-- The quadratic part is a second difference. -/
theorem second_difference (τ : Kind) (p q : ℕ) (x v : Fin n → ℝ) :
    normal τ p q (x + v) + normal τ p q (x - v) - 2 * normal τ p q x = 2 * I p q v := by
  have h : I p q (x + v) + I p q (x - v) - 2 * I p q x = 2 * I p q v := by
    simp only [I_eq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  cases τ
  · exact h
  · simp only [normal]; linarith
  · simp only [normal]
    split_ifs
    · simp only [Pi.add_apply, Pi.sub_apply]; linarith
    · linarith

/-- Step 4. The quadratic part of `k f(φ(y))` is `k` times the quadratic part of `f` in new
linear coordinates. -/
theorem quadratic_part {τ τ' : Kind} {p q p' q' : ℕ} {φ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)}
    {k : ℝ} (h : ∀ y, k * normal τ p q (φ y) = normal τ' p' q' y) (v : Fin n → ℝ) :
    I p' q' v = k * I p q (φ.linear v) := by
  have h1 := second_difference τ' p' q' 0 v
  have h2 := second_difference τ p q (φ 0) (φ.linear v)
  have e1 : φ (0 + v) = φ 0 + φ.linear v := by
    have := φ.map_vadd 0 v
    simpa [add_comm] using this
  have e2 : φ (0 - v) = φ 0 - φ.linear v := by
    have := φ.map_vadd 0 (-v)
    rw [map_neg] at this
    simpa [sub_eq_neg_add] using this
  rw [← h, ← h, ← h, e1, e2] at h1
  linear_combination (-1 / 2) * h1 + k / 2 * h2

theorem card_pos {p q : ℕ} (h : p + q ≤ n) : (Inertia.pos (sgn (n := n) p q)).card = p := by
  have : Inertia.pos (sgn (n := n) p q) =
      Finset.univ.filter fun i : Fin n => 0 ≤ (i : ℕ) ∧ (i : ℕ) < p := by
    refine Finset.filter_congr fun i _ => ?_
    unfold sgn; split_ifs <;> norm_num <;> omega
  rw [this, card_between (by omega), Nat.sub_zero]

theorem card_negs {p q : ℕ} (h : p + q ≤ n) :
    (Inertia.negs (sgn (n := n) p q)).card = q := by
  have : Inertia.negs (sgn (n := n) p q) =
      Finset.univ.filter fun i : Fin n => p ≤ (i : ℕ) ∧ (i : ℕ) < p + q := by
    refine Finset.filter_congr fun i _ => ?_
    unfold sgn; split_ifs <;> norm_num <;> omega
  rw [this, card_between h, Nat.add_sub_cancel_left]

/-- Step 4. By the law of inertia the factor keeps the numbers of signs if it is positive and
exchanges them if it is negative. -/
theorem signs_determined {p q p' q' : ℕ} (h : p + q ≤ n) (h' : p' + q' ≤ n)
    (L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) {k : ℝ}
    (hI : ∀ v, I p' q' v = k * I p q (L v)) :
    (0 < k → p = p' ∧ q = q') ∧ (k < 0 → q = p' ∧ p = q') := by
  have inert := Inertia.inertia (Pi.basisFun ℝ (Fin n)) (fun v => I p' q' v) (sgn p' q')
    (fun v => by simp [I_eq]) ((Pi.basisFun ℝ (Fin n)).map L.symm) (fun i => k * sgn p q i)
    (fun v => by simp [hI, I_eq, Finset.mul_sum, mul_assoc])
  have h1 := inert.2.1
  have h2 := inert.2.2.1
  rw [card_pos h'] at h1
  rw [card_negs h'] at h2
  constructor <;> intro hk0
  · have e1 : Inertia.pos (fun i => k * sgn (n := n) p q i) = Inertia.pos (sgn p q) :=
      Finset.filter_congr fun i _ => by simp [hk0]
    have e2 : Inertia.negs (fun i => k * sgn (n := n) p q i) = Inertia.negs (sgn p q) :=
      Finset.filter_congr fun i _ => by simp [mul_neg_iff, hk0, hk0.not_gt]
    rw [e1, card_pos h] at h1
    rw [e2, card_negs h] at h2
    exact ⟨h1.symm, h2.symm⟩
  · have e1 : Inertia.pos (fun i => k * sgn (n := n) p q i) = Inertia.negs (sgn p q) :=
      Finset.filter_congr fun i _ => by simp [mul_pos_iff, hk0, hk0.not_gt]
    have e2 : Inertia.negs (fun i => k * sgn (n := n) p q i) = Inertia.pos (sgn p q) :=
      Finset.filter_congr fun i _ => by simp [mul_neg_iff, hk0, hk0.not_gt]
    rw [e1, card_negs h] at h1
    rw [e2, card_pos h] at h2
    exact ⟨h1.symm, h2.symm⟩

/-- Step 4. The number `0` is a critical point in types 1 and 2. -/
theorem critical_zero (p q : ℕ) : Critical (I (n := n) p q) 0 :=
  (critical_I _).2 fun _ _ => rfl

/-- Step 4. Two normal forms of one function are the same. -/
theorem step_four {τ τ' : Kind} {p q p' q' : ℕ} (h : Admissible n τ p q)
    (h' : Admissible n τ' p' q') (hs : Sim (normal (n := n) τ p q) (normal τ' p' q')) :
    τ = τ' ∧ p = p' ∧ q = q' := by
  have hs' := hs.symm
  obtain ⟨φ, k, hk, hφ⟩ := hs
  obtain ⟨ψ, m, hm, hψ⟩ := hs'
  have hI := signs_determined (p := p) (q := q) (p' := p') (q' := q') (n := n)
  rcases τ with _ | _ | _ <;> rcases τ' with _ | _ | _
  · obtain ⟨-, h1, h2⟩ := h
    obtain ⟨-, h3, h4⟩ := h'
    have := hI h1 h3 φ.linear (quadratic_part hφ)
    rcases lt_or_gt_of_ne hk with hk | hk
    · have := this.2 hk; exact ⟨rfl, by omega, by omega⟩
    · exact ⟨rfl, this.1 hk⟩
  · -- the critical values are `0` and `-1`
    obtain ⟨h1, h2⟩ := critical hφ (critical_zero p q)
    have h3 := critical_value (critical_two.1 h1)
    have h4 : I (n := n) p q 0 = 0 := critical_value (critical_zero p q)
    simp only [normal, h3, h4] at h2
    norm_num at h2
  · exact absurd (critical hφ (critical_zero p q)).1 (no_critical h'.2.2.2 _)
  · obtain ⟨h1, h2⟩ := critical hψ (critical_zero p' q')
    have h3 := critical_value (critical_two.1 h1)
    have h4 : I (n := n) p' q' 0 = 0 := critical_value (critical_zero p' q')
    simp only [normal, h3, h4] at h2
    norm_num at h2
  · -- the sign of `k` is determined by the critical values
    obtain ⟨h1, h2⟩ := critical hφ (critical_two.2 (critical_zero p q))
    have h3 := critical_value (critical_two.1 h1)
    have h4 : I (n := n) p q 0 = 0 := critical_value (critical_zero p q)
    simp only [normal, h3, h4] at h2
    exact ⟨rfl, (hI h.2 h'.2 φ.linear (quadratic_part hφ)).1 (by linarith)⟩
  · exact absurd (critical hφ (critical_two.2 (critical_zero p q))).1
      (no_critical h'.2.2.2 _)
  · exact absurd (critical hψ (critical_zero p' q')).1 (no_critical h.2.2.2 _)
  · exact absurd (critical hψ (critical_two.2 (critical_zero p' q'))).1
      (no_critical h.2.2.2 _)
  · obtain ⟨-, h1, h2, -⟩ := h
    obtain ⟨-, h3, h4, -⟩ := h'
    have := hI h1 h3 φ.linear (quadratic_part hφ)
    rcases lt_or_gt_of_ne hk with hk | hk
    · have := this.2 hk; exact ⟨rfl, by omega, by omega⟩
    · exact ⟨rfl, this.1 hk⟩

/-- `geo.conics.quadrics.proof`. (a) Every polynomial function of degree two has a normal
form, and its set of zeros is the image of the standard set; (b) the type and `p`, `q` are
determined. The last part: the set is empty for type 2 with `p = 0`. -/
theorem quadrics (n : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : DegreeTwo f) :
    (∃ τ p q, Admissible n τ p q ∧
      ∃ (φ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (k : ℝ), k ≠ 0 ∧
        (∀ y, k * f (φ y) = normal τ p q y) ∧ {x | f x = 0} = φ '' {y | normal τ p q y = 0}) ∧
    (∀ τ p q τ' p' q', Admissible n τ p q → Admissible n τ' p' q' →
      Sim f (normal τ p q) → Sim f (normal τ' p' q') → τ = τ' ∧ p = p' ∧ q = q') ∧
    ∀ q, {y : Fin n → ℝ | normal .two 0 q y = 0} = ∅ := by
  refine ⟨?_, fun τ p q τ' p' q' h h' h1 h2 => step_four h h' (h1.symm.trans h2), fun q => ?_⟩
  · obtain ⟨τ, p, q, h, φ, k, hk, e⟩ := existence hf
    refine ⟨τ, p, q, h, φ, k, hk, e, ?_⟩
    ext x
    constructor
    · intro hx
      have hx : f x = 0 := hx
      refine ⟨φ.symm x, ?_, φ.apply_symm_apply x⟩
      change normal τ p q (φ.symm x) = 0
      rw [← e, φ.apply_symm_apply, hx, mul_zero]
    · rintro ⟨y, hy, rfl⟩
      have hy : normal τ p q y = 0 := hy
      rw [← e] at hy
      exact (mul_eq_zero.1 hy).resolve_left hk
  · rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    have hy : I 0 q y - 1 = 0 := hy
    have : I 0 q y ≤ 0 := by
      rw [I]
      simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, zero_sub]
      exact neg_nonpos.2 (Finset.sum_nonneg fun i _ => sq_nonneg _)
    linarith

end Arche.Lessons.Conics.Quadrics
