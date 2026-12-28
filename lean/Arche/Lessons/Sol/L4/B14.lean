import Mathlib
import Arche.Lessons.Astra.LinearUnitriangularAndHeisenberg1.Orders

/-! Witnesses of false claims about linear groups. -/

namespace Arche.Lessons.Sol.L4.B14

open Matrix

/-! ### Transvections do not generate `GL_n` -/

/-- `g = I + u f` with `u ≠ 0`, `f ≠ 0`, `f u = 0`. -/
def IsTransvection {n : ℕ} {F : Type*} [Field F] (g : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ u f : Fin n → F, u ≠ 0 ∧ f ≠ 0 ∧ f ⬝ᵥ u = 0 ∧ g = 1 + vecMulVec u f

lemma det_of_isTransvection {n : ℕ} {F : Type*} [Field F] {g : Matrix (Fin n) (Fin n) F}
    (h : IsTransvection g) : g.det = 1 := by
  obtain ⟨u, f, -, -, hfu, rfl⟩ := h
  rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, hfu, add_zero]

lemma det_one_of_mem_closure {n : ℕ} {F : Type*} [Field F] (g : GL (Fin n) F)
    (h : g ∈ Subgroup.closure {g : GL (Fin n) F | IsTransvection g.val}) : g.val.det = 1 := by
  have le : Subgroup.closure {g : GL (Fin n) F | IsTransvection g.val} ≤
      (GeneralLinearGroup.det : GL (Fin n) F →* Fˣ).ker := by
    rw [Subgroup.closure_le]
    intro x hx
    exact Units.ext (det_of_isTransvection hx)
  exact congrArg Units.val (le h)

/-- `grp.linear.false-transvections-generate-gl.witness` -/
theorem transvections_not_generate_gl :
    (∃ g : GL (Fin 2) (ZMod 3), g.val = !![2, 0; 0, 1] ∧ g.val.det = 2 ∧ (2 : ZMod 3) ≠ 1 ∧
      g ∉ Subgroup.closure {g : GL (Fin 2) (ZMod 3) | IsTransvection g.val}) ∧
    (∀ (n : ℕ) (F : Type) [Field F], ∀ g ∈ Subgroup.closure {g : GL (Fin n) F |
      IsTransvection g.val}, g.val.det = 1) ∧
    (∀ (n : ℕ) (F : Type) [Field F], 1 ≤ n →
      ((∀ g : GL (Fin n) F, g.val.det = 1) ↔ ∀ a : F, a = 0 ∨ a = 1)) ∧
    ¬ ∀ (n : ℕ) (F : Type) [Field F],
      Subgroup.closure {g : GL (Fin n) F | IsTransvection g.val} = ⊤ := by
  have d : (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 3)).det = 2 := by
    rw [det_fin_two_of]; decide
  have ne : (2 : ZMod 3) ≠ 1 := by decide
  let g : GL (Fin 2) (ZMod 3) :=
    GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 1] (by rw [d]; decide)
  have gv : g.val = !![2, 0; 0, 1] := rfl
  have notmem : g ∉ Subgroup.closure {g : GL (Fin 2) (ZMod 3) | IsTransvection g.val} := by
    intro h
    have := det_one_of_mem_closure g h
    rw [gv, d] at this
    exact ne this
  refine ⟨⟨g, gv, by rw [gv, d], ne, notmem⟩, fun n F _ g h => det_one_of_mem_closure g h,
    ?_, fun h => notmem (by rw [h 2 (ZMod 3)]; trivial)⟩
  intro n F _ hn
  constructor
  · intro h a
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    let i : Fin n := ⟨0, hn⟩
    have e : (diagonal (Function.update (fun _ : Fin n => (1 : F)) i a)).det = a := by
      rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
      simp
    have := h (GeneralLinearGroup.mkOfDetNeZero _ (e.symm ▸ ha))
    exact e.symm.trans this
  · intro h g
    exact (h g.val.det).resolve_left (GeneralLinearGroup.det_ne_zero g)

/-! ### The triangular group -/

/-- The invertible upper triangular matrices. -/
def B (n : ℕ) (F : Type*) [Field F] : Subgroup (GL (Fin n) F) where
  carrier := {g | g.val.BlockTriangular id}
  one_mem' := blockTriangular_one
  mul_mem' := fun ha hb => BlockTriangular.mul ha hb
  inv_mem' := by
    intro g hg
    haveI : Invertible g.val := g.invertible
    change (g⁻¹).val.BlockTriangular id
    rw [coe_units_inv]
    exact blockTriangular_inv_of_blockTriangular hg

lemma transvection_upper {n : ℕ} {F : Type*} [Field F] {i j : Fin n} (h : i < j) (c : F) :
    (transvection i j c).BlockTriangular id :=
  blockTriangular_transvection h.le c

/-- `E_ij(c)` as an element of `GL_n`. -/
noncomputable def E {n : ℕ} {F : Type*} [Field F] (i j : Fin n) (h : i ≠ j) (c : F) :
    GL (Fin n) F :=
  GeneralLinearGroup.mkOfDetNeZero (transvection i j c)
    (by rw [det_transvection_of_ne i j h]; exact one_ne_zero)

lemma two_dim {F : Type*} [Field F] (two : ∀ x : F, x = 0 ∨ x = 1) (g : B 2 F) :
    g.val.val = 1 ∨ g.val.val = !![1, 1; 0, 1] := by
  have low : g.val.val 1 0 = 0 := g.2 (show (0 : Fin 2) < 1 by decide)
  have d := GeneralLinearGroup.det_ne_zero g.val
  rw [det_fin_two, low, mul_zero, sub_zero] at d
  have h0 := (two (g.val.val 0 0)).resolve_left (left_ne_zero_of_mul d)
  have h1 := (two (g.val.val 1 1)).resolve_left (right_ne_zero_of_mul d)
  rcases two (g.val.val 0 1) with h | h
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h, low]
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h, low]

lemma comm_iff (n : ℕ) (hn : 2 ≤ n) (F : Type*) [Field F] :
    (∀ a b : B n F, a * b = b * a) ↔ n = 2 ∧ ∀ x : F, x = 0 ∨ x = 1 := by
  constructor
  · intro comm
    have key : ∀ a b : GL (Fin n) F, a.val.BlockTriangular id → b.val.BlockTriangular id →
        a.val * b.val = b.val * a.val := by
      intro a b ha hb
      have := comm ⟨a, ha⟩ ⟨b, hb⟩
      exact congrArg (fun g : B n F => g.val.val) this
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have ij : i < j := Fin.mk_lt_mk.2 Nat.zero_lt_one
    constructor
    · by_contra h2
      let k : Fin n := ⟨2, by omega⟩
      have jk : j < k := Fin.mk_lt_mk.2 Nat.one_lt_two
      have ik : i < k := ij.trans jk
      have := key (E i j ij.ne 1) (E j k jk.ne 1) (transvection_upper ij 1)
        (transvection_upper jk 1)
      change transvection i j (1 : F) * transvection j k 1 =
        transvection j k 1 * transvection i j 1 at this
      simp only [transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        single_mul_single_same, single_mul_single_of_ne _ _ _ _ ik.ne', mul_one, add_zero] at this
      have e := congrFun (congrFun this i) k
      simp [Matrix.add_apply, Matrix.one_apply_ne ik.ne, single_apply, ij.ne, jk.ne, ik.ne,
        ij.ne', jk.ne'] at e
    · intro a
      by_contra ha
      rw [not_or] at ha
      let v : Fin n → F := Function.update (fun _ => (1 : F)) i a
      have dv : (diagonal v).det ≠ 0 := by
        rw [det_diagonal, Finset.prod_ne_zero_iff]
        intro x _
        by_cases hx : x = i
        · simp [v, hx, ha.1]
        · simp [v, hx]
      have := key (GeneralLinearGroup.mkOfDetNeZero _ dv) (E i j ij.ne 1)
        (blockTriangular_diagonal v) (transvection_upper ij 1)
      change diagonal v * transvection i j (1 : F) = transvection i j 1 * diagonal v at this
      have e := congrFun (congrFun this i) j
      simp [transvection, Matrix.mul_add, Matrix.add_mul, diagonal_apply_ne _ ij.ne,
        v, ij.ne', Matrix.one_apply_ne ij.ne] at e
      exact ha.2 e
  · rintro ⟨rfl, two⟩ a b
    apply Subtype.ext
    apply Units.ext
    change a.val.val * b.val.val = b.val.val * a.val.val
    rcases two_dim two a with h | h <;> rcases two_dim two b with k | k <;> simp [h, k]

/-- `grp.linear.false-triangular-group-always-non-abelian.witness` -/
theorem triangular_group_abelian_exception :
    (∃ u : B 2 (ZMod 2), u.val.val = !![1, 1; 0, 1] ∧ u ≠ 1 ∧ ∀ g : B 2 (ZMod 2), g = 1 ∨ g = u) ∧
    Nat.card (B 2 (ZMod 2)) = 2 ∧
    (∀ a b : B 2 (ZMod 2), a * b = b * a) ∧
    (∀ (n : ℕ) (F : Type) [Field F], 2 ≤ n →
      ((∀ a b : B n F, a * b = b * a) ↔ n = 2 ∧ ∀ x : F, x = 0 ∨ x = 1)) ∧
    (∀ (F : Type) [Field F] (a : F), !![a, 0; 0, 1] * !![1, 1; 0, 1] = !![a, a; 0, 1] ∧
      !![1, 1; 0, 1] * !![a, 0; 0, 1] = !![a, 1; 0, 1]) ∧
    ¬ ∀ (n : ℕ) (F : Type) [Field F], 2 ≤ n → ¬ ∀ a b : B n F, a * b = b * a := by
  have two : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have comm : ∀ a b : B 2 (ZMod 2), a * b = b * a := (comm_iff 2 le_rfl (ZMod 2)).2 ⟨rfl, two⟩
  have d : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)).det ≠ 0 := by
    rw [det_fin_two_of]; decide
  have up : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)).BlockTriangular id := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  let u : B 2 (ZMod 2) := ⟨GeneralLinearGroup.mkOfDetNeZero _ d, up⟩
  have uv : u.val.val = !![1, 1; 0, 1] := rfl
  have ne : u ≠ 1 := by
    intro h
    have := congrArg (fun g : B 2 (ZMod 2) => g.val.val 0 1) h
    change (1 : ZMod 2) = 0 at this
    exact one_ne_zero this
  have all : ∀ g : B 2 (ZMod 2), g = 1 ∨ g = u := by
    intro g
    rcases two_dim two g with h | h
    · exact Or.inl (Subtype.ext (Units.ext h))
    · exact Or.inr (Subtype.ext (Units.ext h))
  refine ⟨⟨u, uv, ne, all⟩, ?_, comm, fun n F _ hn => comm_iff n hn F, ?_,
    fun h => h 2 (ZMod 2) le_rfl comm⟩
  · rw [Nat.card_eq_two_iff]
    refine ⟨1, u, ne.symm, ?_⟩
    ext g
    simpa using all g
  · intro F _ a
    constructor <;> simp [Matrix.mul_fin_two]

/-- The matrix reversing the basis. -/
def w0 (n : ℕ) (F : Type*) [Field F] : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if i = j.rev then 1 else 0

lemma w0_mul {n : ℕ} {F : Type*} [Field F] (A : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    (w0 n F * A) i j = A i.rev j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
  · simp [w0]
  · intro k _ hk
    have : i ≠ k.rev := fun h => hk (by rw [h, Fin.rev_rev])
    simp [w0, this]
  · simp

lemma mul_w0 {n : ℕ} {F : Type*} [Field F] (A : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    (A * w0 n F) i j = A i j.rev := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j.rev]
  · simp [w0]
  · intro k _ hk
    simp [w0, hk]
  · simp

lemma conj_w0 {n : ℕ} {F : Type*} [Field F] (A : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    (w0 n F * A * w0 n F) i j = A i.rev j.rev := by
  rw [mul_w0, w0_mul]

lemma w0_sq (n : ℕ) (F : Type*) [Field F] : w0 n F * w0 n F = 1 := by
  ext i j
  rw [w0_mul]
  change (if i.rev = j.rev then (1 : F) else 0) = _
  simp [Matrix.one_apply, Fin.rev_inj]

/-- `grp.linear.false-triangular-normal-in-gl.witness` -/
theorem triangular_not_normal :
    (∀ (n : ℕ) (F : Type) [Field F], ∃ w : GL (Fin n) F,
      w.val = w0 n F ∧ w⁻¹ = w ∧
      (∀ j : Fin n, w.val *ᵥ Pi.single j 1 = Pi.single j.rev 1) ∧
      (∀ (A : Matrix (Fin n) (Fin n) F) (i j), (w.val * A * w⁻¹.val) i j = A i.rev j.rev) ∧
      (∀ A : Matrix (Fin n) (Fin n) F, A.BlockTriangular id ↔
        (w.val * A * w⁻¹.val).BlockTriangular OrderDual.toDual)) ∧
    (∀ (F : Type) [Field F],
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) F) * !![1, 1; 0, 1] * !![0, 1; 1, 0] =
        !![1, 0; 1, 1] ∧
      ¬ (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) F).BlockTriangular id) ∧
    (∀ (n : ℕ) (F : Type) [Field F], 2 ≤ n → ¬ (B n F).Normal) := by
  have W : ∀ (n : ℕ) (F : Type) [Field F], ∃ w : GL (Fin n) F,
      w.val = w0 n F ∧ w⁻¹ = w ∧
      (∀ j : Fin n, w.val *ᵥ Pi.single j 1 = Pi.single j.rev 1) ∧
      (∀ (A : Matrix (Fin n) (Fin n) F) (i j), (w.val * A * w⁻¹.val) i j = A i.rev j.rev) ∧
      (∀ A : Matrix (Fin n) (Fin n) F, A.BlockTriangular id ↔
        (w.val * A * w⁻¹.val).BlockTriangular OrderDual.toDual) := by
    intro n F _
    let w : GL (Fin n) F := ⟨w0 n F, w0 n F, w0_sq n F, w0_sq n F⟩
    have conj : ∀ (A : Matrix (Fin n) (Fin n) F) (i j),
        (w.val * A * w⁻¹.val) i j = A i.rev j.rev := fun A i j => conj_w0 A i j
    refine ⟨w, rfl, rfl, ?_, conj, ?_⟩
    · intro j
      ext i
      rw [mulVec_single_one]
      change (if i = j.rev then (1 : F) else 0) = _
      simp [Pi.single_apply]
    · intro A
      constructor
      · intro h i j lt
        rw [conj]
        exact h (show j.rev < i.rev from Fin.rev_lt_rev.2 (OrderDual.toDual_lt_toDual.1 lt))
      · intro h i j lt
        have := h (i := i.rev) (j := j.rev)
          (OrderDual.toDual_lt_toDual.2 (Fin.rev_lt_rev.2 lt))
        rwa [conj, Fin.rev_rev, Fin.rev_rev] at this
  refine ⟨W, ?_, ?_⟩
  · intro F _
    constructor
    · simp [Matrix.mul_fin_two]
    · intro h
      have := h (show (0 : Fin 2) < 1 by decide)
      exact one_ne_zero (α := F) this
  · intro n F _ hn normal
    obtain ⟨w, -, -, -, conj, -⟩ := W n F
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have ij : i < j := Fin.mk_lt_mk.2 Nat.zero_lt_one
    have mem := normal.conj_mem (E i j ij.ne 1) (transvection_upper ij 1) w
    have z := mem (show id j.rev < id i.rev from Fin.rev_lt_rev.2 ij)
    change (w.val * transvection i j (1 : F) * w⁻¹.val) i.rev j.rev = 0 at z
    rw [conj, Fin.rev_rev, Fin.rev_rev] at z
    simp [transvection, Matrix.one_apply_ne ij.ne] at z

/-! ### Two points do not determine an isometry -/

abbrev P := EuclideanSpace ℝ (Fin 2)

/-- The reflection in the `x₁`-axis. -/
noncomputable def refl (x : P) : P := !₂[x 0, -(x 1)]

noncomputable def e1 : P := !₂[1, 0]
noncomputable def e2 : P := !₂[0, 1]

lemma dist_sq (x y : P) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

lemma coords {x y : P} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

/-- `grp.linear.false-two-points-determine-an-isometry.witness` -/
theorem two_points_do_not_determine :
    Isometry refl ∧ refl 0 = 0 ∧ refl e1 = e1 ∧ refl e2 = -e2 ∧ refl ((2 : ℝ) • e1) = (2 : ℝ) • e1 ∧
    refl ≠ id ∧
    (¬ ∀ f : P → P, Isometry f → f 0 = 0 → f e1 = e1 → f = id) ∧
    (¬ ∀ f : P → P, Isometry f → f 0 = 0 → f e1 = e1 → f ((2 : ℝ) • e1) = (2 : ℝ) • e1 → f = id) ∧
    (∀ x : P, dist x e2 = dist x (-e2) ↔ x 1 = 0) ∧
    (∀ f : P ≃ₗᵢ[ℝ] P, f e1 = e1 → f e2 = e2 ∨ f e2 = -e2) ∧
    (∀ f g : P →ₗ[ℝ] P, f e1 = g e1 → f e2 = g e2 → f = g) := by
  have iso : Isometry refl := by
    refine Isometry.of_dist_eq fun x y => ?_
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [dist_sq, dist_sq]
    simp [refl]
    ring
  have r0 : refl 0 = 0 := by apply coords <;> simp [refl]
  have r1 : refl e1 = e1 := by apply coords <;> simp [refl, e1]
  have r2 : refl e2 = -e2 := by apply coords <;> simp [refl, e2]
  have r3 : refl ((2 : ℝ) • e1) = (2 : ℝ) • e1 := by apply coords <;> simp [refl, e1]
  have rne : refl ≠ id := by
    intro h
    have := congrArg (fun f : P → P => f e2 1) h
    simp [refl, e2] at this
    norm_num at this
  refine ⟨iso, r0, r1, r2, r3, rne, fun h => rne (h _ iso r0 r1),
    fun h => rne (h _ iso r0 r1 r3), ?_, ?_, ?_⟩
  · intro x
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq, dist_sq]
    simp [e2]
    constructor
    · intro h; nlinarith
    · intro h; rw [h]; ring
  · intro f h
    have a := f.dist_map e2 0
    have b := f.dist_map e2 e1
    rw [map_zero] at a
    rw [h] at b
    have a' := congrArg (· ^ 2) a
    have b' := congrArg (· ^ 2) b
    simp only [dist_sq] at a' b'
    simp [e1, e2] at a' b'
    have z0 : f e2 0 = 0 := by simp only [e2]; nlinarith
    have z1 : (f e2 1 - 1) * (f e2 1 + 1) = 0 := by
      have : f e2 0 ^ 2 = 0 := by rw [z0]; ring
      simp only [e2] at this ⊢
      nlinarith
    rcases mul_eq_zero.1 z1 with h1 | h1
    · left
      apply coords
      · rw [z0]; simp [e2]
      · rw [sub_eq_zero.1 h1]; simp [e2]
    · right
      apply coords
      · rw [z0]; simp [e2]
      · rw [eq_neg_of_add_eq_zero_left h1]; simp [e2]
  · intro f g h1 h2
    refine LinearMap.ext fun x => ?_
    have : x = x 0 • e1 + x 1 • e2 := by apply coords <;> simp [e1, e2]
    rw [this, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, h2]

/-! ### Two transvections need not generate `SL_2` -/

/-- `grp.linear.false-two-transvections-generate-sl2.witness` -/
theorem two_transvections_do_not_generate :
    (∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = 4) ∧
    (∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 4 →
      ∀ a b : SpecialLinearGroup (Fin 2) F, a.val = !![1, 1; 0, 1] → b.val = !![1, 0; 1, 1] →
        (∃ H : Subgroup (SpecialLinearGroup (Fin 2) F),
          Nonempty (SpecialLinearGroup (Fin 2) (ZMod 2) ≃* H) ∧ Nat.card H = 6 ∧
          Subgroup.closure {a, b} ≤ H) ∧
        Nat.card (SpecialLinearGroup (Fin 2) F) = 60 ∧
        (∀ g ∈ Subgroup.closure {a, b}, ∀ i j, g.val i j = 0 ∨ g.val i j = 1) ∧
        (∀ w : F, w ≠ 0 → w ≠ 1 → ∀ g : SpecialLinearGroup (Fin 2) F,
          g.val = !![1, w; 0, 1] → g ∉ Subgroup.closure {a, b}) ∧
        (∃ w : F, w ≠ 0 ∧ w ≠ 1) ∧
        Subgroup.closure {a, b} ≠ ⊤) := by
  constructor
  · letI := Fintype.ofFinite (GaloisField 2 2)
    refine ⟨GaloisField 2 2, inferInstance, this, ?_⟩
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 two_ne_zero]
    norm_num
  intro F _ _ card a b ha hb
  haveI : CharP F 2 := charP_of_card_eq_prime_pow (p := 2) (f := 2) (by rw [card]; norm_num)
  let φ : ZMod 2 →+* F := ZMod.castHom (dvd_refl 2) F
  let Φ : SpecialLinearGroup (Fin 2) (ZMod 2) →* SpecialLinearGroup (Fin 2) F :=
    SpecialLinearGroup.map φ
  have inj : Function.Injective Φ := by
    intro x y h
    apply Subtype.ext
    ext i j
    exact φ.injective (congrArg (fun g : SpecialLinearGroup (Fin 2) F => g.val i j) h)
  have le : Subgroup.closure {a, b} ≤ Φ.range := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · refine ⟨⟨!![1, 1; 0, 1], by rw [det_fin_two_of]; decide⟩, Subtype.ext ?_⟩
      rw [ha]
      ext i j
      change φ ((!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) i j) = _
      fin_cases i <;> fin_cases j <;> simp
    · refine ⟨⟨!![1, 0; 1, 1], by rw [det_fin_two_of]; decide⟩, Subtype.ext ?_⟩
      rw [hb]
      ext i j
      change φ ((!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) i j) = _
      fin_cases i <;> fin_cases j <;> simp
  have small : Nat.card (SpecialLinearGroup (Fin 2) (ZMod 2)) = 6 := by
    rw [Matrix.card_SL_field, ZMod.card, Fin.prod_univ_two]; decide
  have six : Nat.card Φ.range = 6 := by
    rw [← small]
    exact (Nat.card_congr (MonoidHom.ofInjective inj).toEquiv).symm
  have sixty : Nat.card (SpecialLinearGroup (Fin 2) F) = 60 := by
    rw [Matrix.card_SL_field, card, Fin.prod_univ_two]; decide
  have entries : ∀ g ∈ Subgroup.closure {a, b}, ∀ i j, g.val i j = 0 ∨ g.val i j = 1 := by
    intro g hg i j
    obtain ⟨x, rfl⟩ := le hg
    have two : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
    change φ (x.val i j) = 0 ∨ φ (x.val i j) = 1
    rcases two (x.val i j) with h | h <;> simp [h]
  have notmem : ∀ w : F, w ≠ 0 → w ≠ 1 → ∀ g : SpecialLinearGroup (Fin 2) F,
      g.val = !![1, w; 0, 1] → g ∉ Subgroup.closure {a, b} := by
    intro w h0 h1 g hg mem
    rcases entries g mem 0 1 with h | h <;> rw [hg] at h
    · exact h0 h
    · exact h1 h
  have ex : ∃ w : F, w ≠ 0 ∧ w ≠ 1 := by
    classical
    by_contra h
    push Not at h
    have : Fintype.card F ≤ ({0, 1} : Finset F).card := by
      rw [← Finset.card_univ]
      apply Finset.card_le_card
      intro x _
      by_cases hx : x = 0
      · simp [hx]
      · simp [h x hx]
    have := this.trans Finset.card_le_two
    omega
  refine ⟨⟨Φ.range, ⟨MonoidHom.ofInjective inj⟩, six, le⟩, sixty, entries, notmem, ex, ?_⟩
  intro top
  obtain ⟨w, h0, h1⟩ := ex
  exact notmem w h0 h1 ⟨!![1, w; 0, 1], by rw [det_fin_two_of]; simp⟩ rfl (by rw [top]; trivial)

/-! ### A unipotent matrix that is not a transvection -/

def J : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 1, 0; 0, 1, 1; 0, 0, 1]
def G : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 0, 0; 0, 0, 1; 0, 1, 1]

lemma transvection_order {n : ℕ} (g : Matrix (Fin n) (Fin n) (ZMod 2))
    (h : IsTransvection g) : orderOf g = 2 := by
  obtain ⟨u, f, hu, hf, hfu, rfl⟩ := h
  have nz : vecMulVec u f ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hf
    exact mul_ne_zero hi hj (congrFun (congrFun h i) j)
  have sq : vecMulVec u f * vecMulVec u f = 0 := by
    rw [vecMulVec_mul_vecMulVec, hfu, zero_smul, vecMulVec_zero]
  refine orderOf_eq_prime ?_ ?_
  · have dbl : vecMulVec u f + vecMulVec u f = 0 := by
      ext i j
      exact CharTwo.add_self_eq_zero _
    rw [pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, sq, add_zero, add_assoc, dbl, add_zero]
  · intro h
    exact nz (by simpa using h)

/-- `grp.linear.false-unipotent-is-a-transvection.witness` -/
theorem unipotent_not_transvection :
    (J = 1 + (single 0 1 1 + single 1 2 1) ∧ IsUnit J ∧ (J - 1) ^ 2 = single 0 2 1 ∧
      (J - 1) ^ 3 = 0 ∧ (J - 1) ^ 2 ≠ 0 ∧ ¬ IsTransvection J ∧ J ≠ 1 ∧
      (∀ v : Fin 3 → ZMod 2, J *ᵥ v = v ↔ v 1 = 0 ∧ v 2 = 0) ∧
      J ^ 2 = 1 + single 0 2 1 ∧ J ^ 2 ≠ 1 ∧ J ^ 4 = 1 ∧ orderOf J = 4 ∧
      (∀ t : Matrix (Fin 3) (Fin 3) (ZMod 2), IsTransvection t → orderOf t = 2)) ∧
    (G *ᵥ ![1, 0, 0] = ![1, 0, 0] ∧ G.det = 1 ∧
      (∀ a : ZMod 2, (G - a • (1 : Matrix (Fin 3) (Fin 3) (ZMod 2))).det = 0 ↔ a = 1) ∧
      G.charpoly = (Polynomial.X - 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) ∧
      (G - 1).submatrix Fin.succ Fin.succ = !![1, 1; 1, 0] ∧
      (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)).det = 1 ∧
      (∀ m : ℕ, (G - 1) ^ m ≠ 0) ∧ orderOf G = 3) ∧
    ¬ ∀ g : Matrix (Fin 3) (Fin 3) (ZMod 2), IsUnit g → IsNilpotent (g - 1) →
      IsTransvection g ∨ g = 1 := by
  have jform : J = 1 + (single 0 1 1 + single 1 2 1) := by decide
  have ju : IsUnit J := by
    rw [isUnit_iff_isUnit_det, det_fin_three]
    simp [J]
  have n2 : (J - 1) ^ 2 = single 0 2 1 := by decide
  have n3 : (J - 1) ^ 3 = 0 := by decide
  have n2ne : (J - 1) ^ 2 ≠ 0 := by decide
  have nt : ¬ IsTransvection J := by
    rintro ⟨u, f, -, -, hfu, h⟩
    apply n2ne
    rw [h, add_sub_cancel_left, pow_two, vecMulVec_mul_vecMulVec, hfu, zero_smul, vecMulVec_zero]
  have jne : J ≠ 1 := by decide
  have fixed : ∀ v : Fin 3 → ZMod 2, J *ᵥ v = v ↔ v 1 = 0 ∧ v 2 = 0 := by unfold J; decide
  have j2 : J ^ 2 = 1 + single 0 2 1 := by decide
  have j2ne : J ^ 2 ≠ 1 := by decide
  have j4 : J ^ 4 = 1 := by decide
  have ord : orderOf J = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) j2ne j4
  have nonil : ∀ m : ℕ, (G - 1) ^ m ≠ 0 := by
    intro m h
    have idem : ((G - 1) ^ 3) * ((G - 1) ^ 3) = (G - 1) ^ 3 := by decide
    have ne : (G - 1) ^ 3 ≠ 0 := by decide
    have : ∀ k, ((G - 1) ^ 3) ^ (k + 1) = (G - 1) ^ 3 := by
      intro k
      induction k with
      | zero => rw [zero_add, pow_one]
      | succ k ih => rw [pow_succ, ih, idem]
    apply ne
    rw [← this m, ← pow_mul]
    exact pow_eq_zero_of_le (by omega) h
  have g3 : orderOf G = 3 := by
      exact orderOf_eq_prime (by decide) (by decide)
  refine ⟨⟨jform, ju, n2, n3, n2ne, nt, jne, fixed, j2, j2ne, j4, ord,
    fun t h => transvection_order t h⟩, ⟨by unfold G; decide, ?_, ?_, ?_, by decide, ?_,
    nonil, g3⟩, ?_⟩
  · rw [det_fin_three]; simp [G]
  · intro a
    rw [det_fin_three]
    revert a
    unfold G
    decide
  · have two : (2 : Polynomial (ZMod 2)) = 0 := CharTwo.two_eq_zero
    rw [Matrix.charpoly, det_fin_three]
    simp [G, charmatrix_apply]
    linear_combination (-(Polynomial.X : Polynomial (ZMod 2)) ^ 2 + 1) * two
  · rw [det_fin_two_of]; decide
  · intro h
    rcases h J ju ⟨3, n3⟩ with t | t
    · exact nt t
    · exact jne t

/-! ### A unipotent matrix of infinite order -/

/-- `grp.linear.false-unipotent-matrices-have-finite-order.witness` -/
theorem unipotent_infinite_order :
    let g : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 1]
    IsUnit g ∧ g.charpoly = (Polynomial.X - 1) ^ 2 ∧
    (∀ k : ℕ, g ^ k = !![1, (k : ℚ); 0, 1]) ∧ (∀ k : ℕ, 1 ≤ k → g ^ k ≠ 1) ∧
    orderOf g = 0 ∧ ¬ IsOfFinOrder g ∧
    ¬ ∀ (n : ℕ) (h : Matrix (Fin n) (Fin n) ℚ), h.charpoly = (Polynomial.X - 1) ^ n →
      IsOfFinOrder h := by
  intro g
  have pows : ∀ k : ℕ, g ^ k = !![1, (k : ℚ); 0, 1] := by
    intro k
    induction k with
    | zero => simp [Matrix.one_fin_two]
    | succ k ih =>
      rw [pow_succ, ih]
      simp [g, Matrix.mul_fin_two, add_comm]
  have cp : g.charpoly = (Polynomial.X - 1) ^ 2 := by
    rw [Matrix.charpoly, det_fin_two]
    simp [g, charmatrix_apply]
    ring
  have ne : ∀ k : ℕ, 1 ≤ k → g ^ k ≠ 1 := by
    intro k hk h
    rw [pows] at h
    have := congrFun (congrFun h 0) 1
    simp at this
    omega
  have inf : ¬ IsOfFinOrder g := by
    rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨k, hk, h⟩
    exact ne k hk h
  refine ⟨?_, cp, pows, ne, orderOf_eq_zero inf, inf, fun h => inf (h 2 g cp)⟩
  rw [isUnit_iff_isUnit_det, det_fin_two_of]
  simp

/-! ### The unitriangular group need not have exponent `p` -/

open Arche.Lessons.Astra.LinearGlAndSl1.Shared (U)
open Arche.Lessons.Astra.LinearUnitriangularAndHeisenberg1

/-- `grp.linear.false-unitriangular-has-exponent-p.witness` -/
theorem unitriangular_not_exponent_p :
    (∃ g : U 3 (ZMod 2), g.val.val = !![1, 1, 0; 0, 1, 1; 0, 0, 1] ∧ orderOf g = 4) ∧
    Monoid.exponent (U 3 (ZMod 2)) ≠ 2 ∧
    (∀ (p n : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharP F p], p < n →
      orderOf (Orders.jordan n F) = p ^ Nat.clog p n ∧
      IsLeast {j : ℕ | n ≤ p ^ j} (Nat.clog p n) ∧ p ^ 2 ≤ p ^ Nat.clog p n ∧
      Monoid.exponent (U n F) ≠ p) ∧
    (∀ [Fact (Nat.Prime 3)], orderOf (Orders.jordan 4 (ZMod 3)) = 9) ∧
    (∀ (p n : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharP F p] (N : Matrix (Fin n) (Fin n) F),
      (1 + N) ^ p = 1 + N ^ p) ∧
    (∀ (n : ℕ) (F : Type) [Field F], 2 ≤ n → ∃ N : Matrix (Fin n) (Fin n) F,
      (∀ i j, j ≤ i → N i j = 0) ∧ N ^ (n - 1) ≠ 0) ∧
    ¬ ∀ (p n : ℕ) [Fact p.Prime], 2 ≤ n → Monoid.exponent (U n (ZMod p)) = p := by
  have gen : ∀ (p n : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharP F p], p < n →
      orderOf (Orders.jordan n F) = p ^ Nat.clog p n ∧
      IsLeast {j : ℕ | n ≤ p ^ j} (Nat.clog p n) ∧ p ^ 2 ≤ p ^ Nat.clog p n ∧
      Monoid.exponent (U n F) ≠ p := by
    intro p n hp F _ _ h
    obtain ⟨-, least, -, -, order, -, precisely⟩ := (Orders.certificate n F).1 p
    have two : 2 ≤ Nat.clog p n := by
      by_contra c
      have := (Nat.clog_le_iff_le_pow hp.out.one_lt).mp (show Nat.clog p n ≤ 1 by omega)
      rw [pow_one] at this
      omega
    refine ⟨order, least, Nat.pow_le_pow_right hp.out.pos two, fun e => ?_⟩
    have := (precisely (by have := hp.out.two_le; omega)).1 e
    omega
  have c32 : Nat.clog 2 3 = 2 := by decide
  have c43 : Nat.clog 3 4 = 2 := by decide
  have J3 := gen 2 3 (ZMod 2) (by omega)
  refine ⟨?_, J3.2.2.2, gen, ?_, ?_, ?_, fun h => J3.2.2.2 (h 2 3 (by omega))⟩
  · have val : (Orders.jordan 3 (ZMod 2)).val.val = !![1, 1, 0; 0, 1, 1; 0, 0, 1] := by
      obtain ⟨-, -, v, -⟩ := (Orders.certificate 3 (ZMod 2)).1 2
      rw [v]
      decide
    refine ⟨Orders.jordan 3 (ZMod 2), val, ?_⟩
    rw [J3.1, c32]
    rfl
  · intro _
    rw [(gen 3 4 (ZMod 3) (by omega)).1, c43]
    rfl
  · intro p n hp F _ _ N
    obtain ⟨k, hk⟩ : ∃ k : ℕ, k = p := ⟨p, rfl⟩
    cases n with
    | zero => exact Subsingleton.elim _ _
    | succ n =>
      haveI : CharP (Matrix (Fin (n + 1)) (Fin (n + 1)) F) p := inferInstance
      rw [add_pow_char_of_commute p (Commute.one_left N), one_pow]
  · intro n F _ hn
    refine ⟨Orders.shift n F, ?_, ?_⟩
    · intro i j h
      simp [Orders.shift]
      omega
    · intro h
      have := (Orders.exact_nil (F := F) (n := n) (n - 1)).1 h
      omega

end Arche.Lessons.Sol.L4.B14
