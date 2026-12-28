import Mathlib
import Arche.Lessons.CertFour.LinIwasawa.Shared

/-! `PGL₂(F)` on the projective line `F ∪ {∞}`: what the atoms on the projective line use.
Mathlib's `OnePoint F` carries the action of `GL₂(F)` on the lines of `F²`, in the coordinates
`z = ⟨(z,1)⟩` and `∞ = ⟨(1,0)⟩`. -/

set_option linter.unusedSectionVars false

namespace Arche.Lessons.CertFour.LinIwasawa.Line

open Matrix OnePoint MulAction
open Matrix.ProjGenLinGroup (mk)
open scoped MatrixGroups

variable {F : Type*} [Field F] [DecidableEq F]

theorem scalar_smul (u : Fˣ) (x : OnePoint F) : GeneralLinearGroup.scalar (Fin 2) u • x = x := by
  induction x using OnePoint.rec with
  | infty => rw [smul_infty_eq_self_iff]; simp
  | coe z => rw [smul_some_eq_ite]; simp

/-- The action of `PGL₂(F)` on the line: `gZ · x = g · x`. -/
instance pglAction : MulAction PGL(2, F) (OnePoint F) := ProjGenLinGroup.mulActionOfGL scalar_smul

theorem mk_smul (g : GL (Fin 2) F) (x : OnePoint F) : mk g • x = g • x := rfl

/-- The invertible matrix with rows `(a, b)` and `(c, d)`. -/
def mat (a b c d : F) (h : a * d - b * c ≠ 0) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by rwa [det_fin_two_of])

/-- The class of the matrix with rows `(a, b)` and `(0, 1)`. -/
def aff (a : Fˣ) (b : F) : PGL(2, F) := mk (mat a b 0 1 (by simp))

theorem aff_infty (a : Fˣ) (b : F) : aff a b • (∞ : OnePoint F) = ∞ := by
  rw [aff, mk_smul, smul_infty_eq_self_iff]; rfl

theorem aff_coe (a : Fˣ) (b z : F) : aff a b • (z : OnePoint F) = ((a * z + b : F) : OnePoint F) := by
  rw [aff, mk_smul, smul_some_eq_ite]
  change (if (0 : F) * z + 1 = 0 then ∞ else (((a * z + b) / (0 * z + 1) : F) : OnePoint F)) = _
  simp

/-- The composition rule. -/
theorem aff_mul (a a' : Fˣ) (b b' : F) :
    aff a b * aff a' b' = aff (a * a') (a * b' + b) := by
  rw [aff, aff, aff, ← map_mul]
  congr 1
  ext i j
  change ((!![(a : F), b; 0, 1] : Matrix _ _ F) * !![(a' : F), b'; 0, 1]) i j =
    (!![((a * a' : Fˣ) : F), a * b' + b; 0, 1] : Matrix _ _ F) i j
  fin_cases i <;> fin_cases j <;> simp

/-- The entries of a matrix with the same class as another one are proportional to its entries. -/
theorem mk_eq {A B : GL (Fin 2) F} : mk A = mk B ↔ ∃ u : Fˣ, ∀ i j, A i j * u = B i j := by
  rw [ProjGenLinGroup.mk_eq_mk_iff]
  refine exists_congr fun u => ?_
  have h : ∀ i j, (A * GeneralLinearGroup.scalar (Fin 2) u) i j = A i j * u := by
    intro i j
    simp
  constructor
  · intro e i j
    rw [← h, e]
  · intro e
    ext i j
    rw [h, e]

theorem aff_injective {a a' : Fˣ} {b b' : F} (h : aff a b = aff a' b') : a = a' ∧ b = b' := by
  obtain ⟨u, hu⟩ := mk_eq.1 h
  have h1 : (1 : F) * u = 1 := hu 1 1
  have h2 : (a : F) * u = a' := hu 0 0
  have h3 : b * u = b' := hu 0 1
  rw [one_mul] at h1
  rw [h1, mul_one] at h2 h3
  exact ⟨Units.ext h2, h3⟩

theorem det_ne (A : GL (Fin 2) F) : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by
  have := A.det_ne_zero
  rwa [det_fin_two] at this

/-- The condition to fix `∞`, on the entries. -/
theorem fix_infty (A : GL (Fin 2) F) : mk A • (∞ : OnePoint F) = ∞ ↔ A 1 0 = 0 :=
  smul_infty_eq_self_iff

/-- A class that fixes `∞` is the class of `z ↦ (a/d) z + b/d`. -/
theorem eq_aff {A : GL (Fin 2) F} (h : A 1 0 = 0) :
    ∃ (a : Fˣ) (b : F), (a : F) = A 0 0 / A 1 1 ∧ b = A 0 1 / A 1 1 ∧ mk A = aff a b := by
  have hd := det_ne A
  rw [h, mul_zero, sub_zero] at hd
  have h0 := left_ne_zero_of_mul hd
  have h1 := right_ne_zero_of_mul hd
  refine ⟨Units.mk0 _ (div_ne_zero h0 h1), _, rfl, rfl, (mk_eq.2 ⟨Units.mk0 _ h1, ?_⟩).symm⟩
  intro i j
  fin_cases i <;> fin_cases j
  · exact div_mul_cancel₀ _ h1
  · exact div_mul_cancel₀ _ h1
  · exact (zero_mul _).trans h.symm
  · exact one_mul _

/-- An element that fixes `∞`, `0` and `1` is trivial. -/
theorem eq_one_of_fix {g : PGL(2, F)} (h1 : g • (∞ : OnePoint F) = ∞)
    (h2 : g • ((0 : F) : OnePoint F) = (0 : F)) (h3 : g • ((1 : F) : OnePoint F) = (1 : F)) :
    g = 1 := by
  obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective g
  obtain ⟨a, b, -, -, e⟩ := eq_aff ((fix_infty A).1 h1)
  rw [e] at h2 h3 ⊢
  rw [aff_coe, coe_eq_coe, mul_zero, zero_add] at h2
  rw [aff_coe, coe_eq_coe, h2, add_zero, mul_one] at h3
  have ha : a = 1 := Units.ext h3
  rw [h2, ha]
  have := aff_mul (1 : Fˣ) 1 (0 : F) 0
  rw [one_mul, mul_zero, add_zero] at this
  exact mul_eq_left.1 this

/-- `H = π(SL₂(F))`, the copy of `PSL₂(F)` in `PGL₂(F)`. -/
def H (F : Type*) [Field F] : Subgroup PGL(2, F) :=
  ((mk : GL (Fin 2) F →* PGL(2, F)).comp SpecialLinearGroup.toGL).range

/-- The translation `z ↦ z + b` is in `H`. -/
theorem translation_mem (b : F) : aff 1 b ∈ H F := by
  refine ⟨⟨!![1, b; 0, 1], by simp⟩, ?_⟩
  change ProjGenLinGroup.mk _ = ProjGenLinGroup.mk _
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `z ↦ -1/z`. -/
def flip (F : Type*) [Field F] : PGL(2, F) := mk (mat 0 (-1) 1 0 (by simp))

theorem flip_mem : flip F ∈ H F := by
  refine ⟨⟨!![0, -1; 1, 0], by simp⟩, ?_⟩
  change ProjGenLinGroup.mk _ = ProjGenLinGroup.mk _
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem flip_infty : flip F • (∞ : OnePoint F) = ((0 : F) : OnePoint F) := by
  rw [flip, mk_smul, smul_infty_eq_ite]
  change (if (1 : F) = 0 then ∞ else ((0 / 1 : F) : OnePoint F)) = _
  simp

/-- `H` moves `∞` to any point. -/
theorem from_infty (x : OnePoint F) : ∃ h ∈ H F, h • (∞ : OnePoint F) = x := by
  induction x using OnePoint.rec with
  | infty => exact ⟨1, one_mem _, one_smul _ _⟩
  | coe b =>
    refine ⟨aff 1 b * flip F, mul_mem (translation_mem b) flip_mem, ?_⟩
    rw [mul_smul, flip_infty, aff_coe]
    simp

/-- Ordered triples of distinct points of the line. -/
abbrev Triple (F : Type*) := Fin 3 ↪ OnePoint F

/-- The triple `(∞, 0, 1)`. -/
def std (F : Type*) [Field F] : Triple F :=
  ⟨![∞, ((0 : F) : OnePoint F), ((1 : F) : OnePoint F)], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩

theorem eq_std {T : Triple F} (h0 : T 0 = ∞) (h1 : T 1 = ((0 : F) : OnePoint F))
    (h2 : T 2 = ((1 : F) : OnePoint F)) : T = std F := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem to_std (T : Triple F) : ∃ g : PGL(2, F), g • T = std F := by
  obtain ⟨h, -, hh⟩ := from_infty (T 0)
  have h0 : (h⁻¹ • T) 0 = ∞ := by
    change h⁻¹ • T 0 = ∞
    rw [← hh, inv_smul_smul]
  obtain ⟨u, hu⟩ := ne_infty_iff_exists.1 (fun e => (by decide : (1 : Fin 3) ≠ 0)
    ((h⁻¹ • T).injective (e.trans h0.symm)))
  obtain ⟨v, hv⟩ := ne_infty_iff_exists.1 (fun e => (by decide : (2 : Fin 3) ≠ 0)
    ((h⁻¹ • T).injective (e.trans h0.symm)))
  have huv : v - u ≠ 0 := by
    intro e
    rw [sub_eq_zero.1 e, hu] at hv
    exact (by decide : (1 : Fin 3) ≠ 2) ((h⁻¹ • T).injective hv)
  let a : Fˣ := (Units.mk0 _ huv)⁻¹
  refine ⟨aff a (-(a * u)) * h⁻¹, ?_⟩
  rw [mul_smul]
  apply eq_std
  · change aff a (-(a * u)) • (h⁻¹ • T) 0 = _
    rw [h0, aff_infty]
  · change aff a (-(a * u)) • (h⁻¹ • T) 1 = _
    rw [← hu, aff_coe]
    simp
  · change aff a (-(a * u)) • (h⁻¹ • T) 2 = _
    rw [← hv, aff_coe, coe_eq_coe, ← sub_eq_add_neg, ← mul_sub]
    exact inv_mul_cancel₀ huv

theorem eq_one_of_smul {T : Triple F} {g : PGL(2, F)} (h : g • T = T) : g = 1 := by
  obtain ⟨k, hk⟩ := to_std T
  have h1 : (k * g * k⁻¹) • std F = std F := by
    rw [← hk, mul_smul, mul_smul, inv_smul_smul, h]
  have h2 : k * g * k⁻¹ = 1 := eq_one_of_fix (DFunLike.congr_fun h1 0) (DFunLike.congr_fun h1 1)
    (DFunLike.congr_fun h1 2)
  exact conj_eq_one_iff.1 h2

theorem smul_left_cancel {T : Triple F} {g k : PGL(2, F)} (h : g • T = k • T) : g = k := by
  have : (k⁻¹ * g) • T = T := by rw [mul_smul, h, inv_smul_smul]
  exact (inv_mul_eq_one.1 (eq_one_of_smul this)).symm

/-- `PGL₂(F)` is sharply three-transitive. -/
theorem sharp (T T' : Triple F) : ∃! g : PGL(2, F), g • T = T' := by
  obtain ⟨g, hg⟩ := to_std T
  obtain ⟨k, hk⟩ := to_std T'
  have h : (k⁻¹ * g) • T = T' := by rw [mul_smul, hg, ← hk, inv_smul_smul]
  exact ⟨_, h, fun m hm => smul_left_cancel (hm.trans h.symm)⟩

/-- Any two distinct points are the first two of a triple. -/
theorem exists_triple {x y : OnePoint F} (h : x ≠ y) : ∃ T : Triple F, T 0 = x ∧ T 1 = y := by
  obtain ⟨g, -, hg⟩ := from_infty x
  have hy : g⁻¹ • y ≠ ∞ := fun e => h (by rw [← hg, ← e, smul_inv_smul])
  obtain ⟨u, hu⟩ := ne_infty_iff_exists.1 hy
  have hxz : x ≠ g • ((u + 1 : F) : OnePoint F) := by
    rw [← hg]
    exact fun e => infty_ne_coe _ ((MulAction.injective g) e)
  have hyz : y ≠ g • ((u + 1 : F) : OnePoint F) := by
    intro e
    have : g⁻¹ • y = ((u + 1 : F) : OnePoint F) := by rw [e, inv_smul_smul]
    rw [← hu, coe_eq_coe] at this
    simp at this
  refine ⟨⟨![x, y, g • ((u + 1 : F) : OnePoint F)], ?_⟩, rfl, rfl⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]

/-! ### Finite fields -/

theorem card_line [Finite F] : Nat.card (OnePoint F) = Nat.card F + 1 :=
  Finite.card_option

theorem card_triple [Finite F] :
    Nat.card (Triple F) = (Nat.card F + 1) * Nat.card F * (Nat.card F - 1) := by
  have : Finite (OnePoint F) := inferInstanceAs (Finite (Option F))
  have := Fintype.ofFinite (OnePoint F)
  rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, ← Nat.card_eq_fintype_card, card_line,
    Fintype.card_fin]
  simp [Nat.descFactorial, mul_comm, mul_assoc]

/-- `|PGL₂(F_q)|` is the number of triples. -/
theorem card_pgl [Finite F] :
    Nat.card PGL(2, F) = (Nat.card F + 1) * Nat.card F * (Nat.card F - 1) := by
  rw [← card_triple]
  exact Nat.card_congr (Equiv.ofBijective (fun g => g • std F) ⟨fun _ _ => smul_left_cancel,
    fun T => (sharp (std F) T).exists⟩)

instance [Finite F] : Finite PGL(2, F) :=
  Finite.of_surjective _ ProjGenLinGroup.mk_surjective

/-- An orbit of a subgroup on the triples has as many elements as the subgroup. -/
theorem card_orbit (S : Subgroup PGL(2, F)) (T : Triple F) :
    Nat.card (orbit S T) = Nat.card S :=
  (Nat.card_congr (Equiv.ofInjective (fun s : S => s • T) fun _ _ h =>
    Subtype.ext (smul_left_cancel h))).symm

/-! ### The determinant modulo squares -/

/-- The squares in `F*`. -/
def squares (F : Type*) [Field F] : Subgroup Fˣ := (powMonoidHom 2 : Fˣ →* Fˣ).range

/-- The class of the determinant modulo squares. -/
def δ (F : Type*) [Field F] : PGL(2, F) →* Fˣ ⧸ squares F :=
  ProjGenLinGroup.lift ((QuotientGroup.mk' (squares F)).comp GeneralLinearGroup.det) (by
    ext u
    refine (QuotientGroup.eq_one_iff _).2 ⟨u, ?_⟩
    ext
    simp [pow_two])

theorem δ_mk (A : GL (Fin 2) F) : δ F (mk A) = (GeneralLinearGroup.det A : Fˣ ⧸ squares F) := rfl

omit [DecidableEq F] in
theorem δ_ker : (δ F).ker = H F := by
  ext g
  obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective g
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    -- `det A = μ²`, so `μ⁻¹A` has determinant one
    obtain ⟨μ, hμ⟩ := (QuotientGroup.eq_one_iff _).1 h
    have hμ' : (μ : F) ^ 2 = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
      have := congrArg Units.val hμ
      rwa [GeneralLinearGroup.val_det_apply, det_fin_two] at this
    refine ⟨⟨!![A 0 0 / μ, A 0 1 / μ; A 1 0 / μ, A 1 1 / μ], ?_⟩, ?_⟩
    · rw [det_fin_two_of]
      have := μ.ne_zero
      field_simp
      linear_combination -hμ'
    · classical
      refine mk_eq.2 ⟨μ, fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> exact div_mul_cancel₀ _ μ.ne_zero
  · rintro ⟨S, hS⟩
    rw [← hS]
    refine (QuotientGroup.eq_one_iff _).2 ⟨1, ?_⟩
    ext
    simp

theorem δ_aff (a : Fˣ) (b : F) : δ F (aff a b) = (a : Fˣ ⧸ squares F) := by
  rw [aff, δ_mk]
  congr 1
  ext
  rw [GeneralLinearGroup.val_det_apply]
  simp [mat, GeneralLinearGroup.mkOfDetNeZero]

theorem δ_surjective : Function.Surjective (δ F) := fun q => by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨aff a 0, δ_aff a 0⟩

/-- In characteristic two every unit is a square. -/
theorem squares_even [Finite F] (h : Even (Nat.card F)) : squares F = ⊤ := by
  have h2 : ringChar F = 2 := by
    have := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card] at h
    exact FiniteField.even_card_iff_char_two.2 (Nat.even_iff.1 h)
  have : CharP F 2 := h2 ▸ ringChar.charP F
  refine MonoidHom.range_eq_top.2 (Finite.injective_iff_surjective.1 fun x y hxy => ?_)
  -- `x² = y²` gives `(x - y)² = 0`
  have h1 : (x : F) ^ 2 = y ^ 2 := congrArg Units.val hxy
  have h3 : ((x : F) - y) ^ 2 = 0 := by rw [sub_pow_char, h1, sub_self]
  exact Units.ext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))

theorem one_ne_neg [Finite F] (h : Odd (Nat.card F)) : (1 : F) ≠ -1 := by
  have := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at h
  have h2 : ringChar F ≠ 2 := fun e =>
    Nat.not_even_iff_odd.2 h (Nat.even_iff.2 (FiniteField.even_card_iff_char_two.1 e))
  exact fun e => Ring.neg_one_ne_one_of_char_ne_two h2 e.symm

/-- For odd `q` the squares have index two. -/
theorem squares_odd [Finite F] (h : Odd (Nat.card F)) : (squares F).index = 2 := by
  -- the kernel of squaring is `{1, -1}`
  have hk : Nat.card (powMonoidHom 2 : Fˣ →* Fˣ).ker = 2 := by
    have e : (((powMonoidHom 2 : Fˣ →* Fˣ).ker : Subgroup Fˣ) : Set Fˣ) = {1, -1} := by
      ext x
      change x ^ 2 = 1 ↔ _
      rw [Set.mem_insert_iff, Set.mem_singleton_iff, Units.ext_iff, Units.ext_iff, Units.ext_iff]
      push_cast
      exact sq_eq_one_iff
    rw [← SetLike.coe_sort_coe, e, Nat.card_coe_set_eq, Set.ncard_pair]
    exact fun e => one_ne_neg h (congrArg Units.val e)
  have h1 := (powMonoidHom 2 : Fˣ →* Fˣ).ker.card_mul_index
  rw [Subgroup.index_ker, hk] at h1
  have h2 := (squares F).card_mul_index
  rw [← h1, mul_comm] at h2
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h2

omit [DecidableEq F] in
theorem index_H [DecidableEq F] : (H F).index = (squares F).index := by
  rw [← δ_ker, Subgroup.index_ker, MonoidHom.range_eq_top.2 δ_surjective, Subgroup.card_top]
  rfl

end Arche.Lessons.CertFour.LinIwasawa.Line
