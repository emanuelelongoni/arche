import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Complete flags, triangular and unitriangular matrices over a finite field

What the two proofs of the theorem on the Sylow `p`-subgroups of `GL_n(𝔽_q)` share: complete flags
and the action of the matrices on them, the stabiliser of the standard flag, the orders of the
triangular groups, and the passage from Sylow subgroups to flags.
-/

namespace Arche.Lessons.Catalogue.Sylow.SharedS08Flags

open Matrix Module Subgroup

/-- A complete flag `0 = W₀ ⊆ W₁ ⊆ ⋯ ⊆ W_n` with `dim W_j = j`. In a space of dimension `n` the last
one is the whole space, so the flag is the chain `W₁ ⊂ ⋯ ⊂ W_{n-1}` with its two ends added. -/
@[ext]
structure CompleteFlag (F V : Type*) [Field F] [AddCommGroup V] [Module F V] (n : ℕ) where
  /-- The subspaces of the chain. -/
  space : Fin (n + 1) → Submodule F V
  mono : Monotone space
  finrank_space : ∀ j, finrank F (space j) = j

instance {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Finite V] {n : ℕ} :
    Finite (CompleteFlag F V n) :=
  Finite.of_injective CompleteFlag.space fun _ _ h => CompleteFlag.ext h

variable {F : Type*} [Field F] {n : ℕ}

theorem mulVecLin_injective (g : GL (Fin n) F) : Function.Injective (mulVecLin g.1) :=
  mulVec_injective_iff_isUnit.2 g.isUnit

/-- `g` applied to a flag: the subspaces `g W_j`. -/
instance : MulAction (GL (Fin n) F) (CompleteFlag F (Fin n → F) n) where
  smul g W :=
    { space := fun j => (W.space j).map (mulVecLin g.1)
      mono := fun _ _ h => Submodule.map_mono (W.mono h)
      finrank_space := fun j =>
        (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (mulVecLin_injective g)
          (W.space j))).symm.trans (W.finrank_space j) }
  one_smul W := CompleteFlag.ext (funext fun j => by
    change (W.space j).map (mulVecLin (1 : Matrix (Fin n) (Fin n) F)) = _
    rw [mulVecLin_one, Submodule.map_id])
  mul_smul g h W := CompleteFlag.ext (funext fun j => by
    change (W.space j).map (mulVecLin (g.1 * h.1)) = ((W.space j).map _).map _
    rw [mulVecLin_mul, Submodule.map_comp])

theorem smul_space (g : GL (Fin n) F) (W : CompleteFlag F (Fin n → F) n) (j : Fin (n + 1)) :
    (g • W).space j = (W.space j).map (mulVecLin g.1) := rfl

/-- A matrix that maps every subspace of a flag into itself fixes the flag. -/
theorem smul_eq_of_le {g : GL (Fin n) F} {W : CompleteFlag F (Fin n → F) n}
    (h : ∀ j, ∀ v ∈ W.space j, g.1 *ᵥ v ∈ W.space j) : g • W = W := by
  refine CompleteFlag.ext (funext fun j => Submodule.eq_of_le_of_finrank_eq ?_ ?_)
  · rintro _ ⟨v, hv, rfl⟩
    exact h j v hv
  · rw [(g • W).finrank_space, W.finrank_space]

theorem mulVec_mem_of_smul_eq {g : GL (Fin n) F} {W : CompleteFlag F (Fin n → F) n} (h : g • W = W)
    (j : Fin (n + 1)) {v : Fin n → F} (hv : v ∈ W.space j) : g.1 *ᵥ v ∈ W.space j := by
  have h1 : (g • W).space j = W.space j := by rw [h]
  rw [← h1]
  exact ⟨v, hv, rfl⟩

/-- `V_j = ⟨e_1, …, e_j⟩`. -/
def stdSpace (F : Type*) [Field F] (n j : ℕ) : Submodule F (Fin n → F) :=
  Submodule.span F ((fun i => Pi.single i 1) '' {i : Fin n | i.val < j})

theorem mem_stdSpace {j : ℕ} {v : Fin n → F} :
    v ∈ stdSpace F n j ↔ ∀ i : Fin n, j ≤ i.val → v i = 0 := by
  constructor
  · intro h
    refine Submodule.span_induction (p := fun v _ => ∀ i : Fin n, j ≤ i.val → v i = 0)
      ?_ ?_ ?_ ?_ h
    · rintro _ ⟨k, hk, rfl⟩ i hi
      have hk' : k.val < j := hk
      exact Pi.single_eq_of_ne (fun h => by rw [h] at hi; omega) _
    · exact fun _ _ => rfl
    · intro x y _ _ hx hy i hi
      rw [Pi.add_apply, hx i hi, hy i hi, add_zero]
    · intro c x _ hx i hi
      rw [Pi.smul_apply, hx i hi, smul_zero]
  · intro h
    rw [pi_eq_sum_univ' v]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i.val < j
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [h i (not_lt.1 hi), zero_smul]
      exact Submodule.zero_mem _

theorem single_mem_stdSpace {j : ℕ} {i : Fin n} (h : i.val < j) :
    (Pi.single i 1 : Fin n → F) ∈ stdSpace F n j :=
  Submodule.subset_span ⟨i, h, rfl⟩

theorem finrank_stdSpace {j : ℕ} (hj : j ≤ n) : finrank F (stdSpace F n j) = j := by
  have h1 : LinearIndependent F (fun i : Fin j => (Pi.single (Fin.castLE hj i) 1 : Fin n → F)) := by
    have h2 := (Pi.basisFun F (Fin n)).linearIndependent.comp _ (Fin.castLE_injective hj)
    simpa [Function.comp_def] using h2
  have h3 : (fun i => Pi.single i 1 : Fin n → Fin n → F) '' {i : Fin n | i.val < j} =
      Set.range (fun i : Fin j => (Pi.single (Fin.castLE hj i) 1 : Fin n → F)) := by
    ext v
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.castLE hj i, i.2, rfl⟩
  rw [stdSpace, h3, finrank_span_eq_card h1, Fintype.card_fin]

/-- The standard flag. -/
def std (F : Type*) [Field F] (n : ℕ) : CompleteFlag F (Fin n → F) n where
  space j := stdSpace F n j
  mono _ _ h := Submodule.span_mono (Set.image_mono fun i (hi : i.val < _) =>
    show i.val < _ from lt_of_lt_of_le hi (Fin.le_def.1 h))
  finrank_space j := finrank_stdSpace (Nat.lt_succ_iff.1 j.2)

theorem isUpper_inv {g : GL (Fin n) F} (h : g.1.IsUpperTriangular) :
    (g⁻¹).1.IsUpperTriangular := by
  have := g.invertible
  rw [coe_units_inv]
  exact blockTriangular_inv_of_blockTriangular h

theorem diag_mul {M N : Matrix (Fin n) (Fin n) F} (hM : M.IsUpperTriangular)
    (hN : N.IsUpperTriangular) (i : Fin n) : (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hM h, zero_mul]
    · rw [hN h, mul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- The invertible upper triangular matrices. -/
def B (F : Type*) [Field F] (n : ℕ) : Subgroup (GL (Fin n) F) where
  carrier := {g | ∀ i j, j < i → g.1 i j = 0}
  one_mem' := fun _ _ h => Matrix.one_apply_ne h.ne'
  mul_mem' := fun {a b} ha hb _ _ h =>
    BlockTriangular.mul (M := a.1) (N := b.1) (b := id) (fun _ _ h => ha _ _ h)
      (fun _ _ h => hb _ _ h) h
  inv_mem' := fun {_} ha _ _ h => isUpper_inv (fun _ _ h => ha _ _ h) h

theorem mem_B {g : GL (Fin n) F} : g ∈ B F n ↔ ∀ i j, j < i → g.1 i j = 0 := Iff.rfl

theorem upper {g : GL (Fin n) F} (h : g ∈ B F n) : g.1.IsUpperTriangular := fun i j hij => h i j hij

/-- The upper unitriangular matrices. -/
def U (F : Type*) [Field F] (n : ℕ) : Subgroup (GL (Fin n) F) where
  carrier := {g | (∀ i j, j < i → g.1 i j = 0) ∧ ∀ i, g.1 i i = 1}
  one_mem' := ⟨(B F n).one_mem, fun _ => Matrix.one_apply_eq _⟩
  mul_mem' := fun {a b} ha hb => ⟨(B F n).mul_mem ha.1 hb.1, fun i => by
    change (a.1 * b.1) i i = 1
    rw [diag_mul (upper ha.1) (upper hb.1), ha.2, hb.2, one_mul]⟩
  inv_mem' := fun {a} ha => ⟨(B F n).inv_mem ha.1, fun i => by
    have h1 := diag_mul (upper ha.1) (upper ((B F n).inv_mem ha.1)) i
    rw [← Units.val_mul, mul_inv_cancel, ha.2, one_mul] at h1
    rw [← h1]
    exact Matrix.one_apply_eq _⟩

theorem mem_U {g : GL (Fin n) F} :
    g ∈ U F n ↔ (∀ i j, j < i → g.1 i j = 0) ∧ ∀ i, g.1 i i = 1 := Iff.rfl

theorem U_le_B : U F n ≤ B F n := fun _ h => h.1

/-- The homomorphism from `B` to the diagonal entries. -/
def diagonal : B F n →* (Fin n → F)ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun b i => b.1.1 i i
      map_one' := funext fun _ => Matrix.one_apply_eq _
      map_mul' := fun a b => funext fun i => diag_mul (upper a.2) (upper b.2) i }

theorem diagonal_eq_one {b : B F n} : diagonal b = 1 ↔ b.1 ∈ U F n := by
  rw [Units.ext_iff, funext_iff]
  exact ⟨fun h => ⟨b.2, h⟩, fun h => h.2⟩

theorem ker_diagonal : (diagonal (F := F) (n := n)).ker = (U F n).subgroupOf (B F n) := by
  ext b
  rw [MonoidHom.mem_ker, diagonal_eq_one, mem_subgroupOf]

/-- `U` is normal in `B`. -/
theorem conj_mem_U {b u : GL (Fin n) F} (hb : b ∈ B F n) (hu : u ∈ U F n) :
    b * u * b⁻¹ ∈ U F n := by
  have h1 := (diagonal_eq_one (b := ⟨u, U_le_B hu⟩)).2 hu
  have h2 : diagonal ((⟨b, hb⟩ : B F n) * (⟨u, U_le_B hu⟩ : B F n) * (⟨b, hb⟩ : B F n)⁻¹) = 1 := by
    rw [map_mul, map_mul, h1, mul_one, map_inv, mul_inv_cancel]
  exact diagonal_eq_one.1 h2

theorem diagonal_surjective : Function.Surjective (diagonal (F := F) (n := n)) := by
  intro u
  have h1 : ∀ i, (u : Fin n → F) i ≠ 0 := fun i h0 => by
    have h2 := congrFun u.mul_inv i
    rw [Pi.mul_apply, h0, zero_mul] at h2
    exact zero_ne_one h2
  have h2 : (Matrix.diagonal (u : Fin n → F)).det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => h1 i
  refine ⟨⟨GeneralLinearGroup.mkOfDetNeZero _ h2, fun i j hij => diagonal_apply_ne _ hij.ne'⟩, ?_⟩
  exact Units.ext (funext fun i => diagonal_apply_eq _ _)

/-- The stabiliser of the standard flag is `B`. -/
theorem smul_std_iff {g : GL (Fin n) F} : g • std F n = std F n ↔ g ∈ B F n := by
  constructor
  · intro h i j hij
    have h1 : g.1 *ᵥ Pi.single j 1 ∈ stdSpace F n (j.val + 1) :=
      mulVec_mem_of_smul_eq h ⟨j.val + 1, by omega⟩
        (show Pi.single j 1 ∈ stdSpace F n (j.val + 1) from single_mem_stdSpace (Nat.lt_succ_self _))
    have h2 := mem_stdSpace.1 h1 i hij
    rwa [mulVec_single_one] at h2
  · intro h
    refine smul_eq_of_le fun j v hv => ?_
    change g.1 *ᵥ v ∈ stdSpace F n j
    refine mem_stdSpace.2 fun i hi => ?_
    change ∑ k, g.1 i k * v k = 0
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge k i with hk | hk
    · rw [h i k hk, zero_mul]
    · rw [mem_stdSpace.1 hv k (hi.trans hk), mul_zero]

/-- The matrices act transitively on the complete flags: choose `w_j` in `W_j` outside `W_{j-1}`
and take the matrix with these columns. -/
theorem exists_smul_std (W : CompleteFlag F (Fin n → F) n) : ∃ g : GL (Fin n) F, g • std F n = W := by
  have hlt : ∀ j : Fin n, W.space j.castSucc < W.space j.succ := fun j =>
    lt_of_le_of_ne (W.mono (Fin.castSucc_lt_succ).le) fun h => by
      have h1 := W.finrank_space j.castSucc
      rw [h, W.finrank_space] at h1
      simp at h1
  choose w hw hw' using fun j => exists_mem_notMem_of_lt (hlt j)
  -- The first `j` of the vectors span `W_j`.
  have hspan : ∀ j (hj : j ≤ n), Submodule.span F (w '' {i : Fin n | i.val < j}) =
      W.space ⟨j, Nat.lt_succ_of_le hj⟩ := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 : finrank F (W.space ⟨0, Nat.succ_pos n⟩) = 0 := W.finrank_space _
      rw [Submodule.finrank_eq_zero.1 h1]
      simp
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      have hsub : Submodule.span F (w '' {i : Fin n | i.val < j + 1}) ≤
          W.space ⟨j + 1, Nat.lt_succ_of_le hj⟩ := by
        rw [Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        exact W.mono (Fin.mk_le_mk.2 (Nat.succ_le_of_lt hi)) (hw i)
      have hlt' : W.space ⟨j, by omega⟩ < Submodule.span F (w '' {i : Fin n | i.val < j + 1}) := by
        rw [← ih]
        refine lt_of_le_of_ne (Submodule.span_mono (Set.image_mono fun i hi =>
          Nat.lt_succ_of_lt hi)) fun h => ?_
        apply hw' ⟨j, hj⟩
        change _ ∈ W.space ⟨j, _⟩
        rw [← ih, h]
        exact Submodule.subset_span ⟨⟨j, hj⟩, Nat.lt_succ_self j, rfl⟩
      have h1 := Submodule.finrank_lt_finrank_of_lt hlt'
      rw [W.finrank_space] at h1
      exact Submodule.eq_of_le_of_finrank_le hsub (by rw [W.finrank_space]; exact h1)
  have htop : ⊤ ≤ Submodule.span F (Set.range w) := by
    have h1 := hspan n le_rfl
    have h2 : W.space ⟨n, Nat.lt_succ_self n⟩ = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [W.finrank_space, finrank_fin_fun]
    rw [h2] at h1
    rw [← h1]
    exact Submodule.span_mono (Set.image_subset_range _ _)
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank htop (by simp)
  have hu : IsUnit (Matrix.of fun i j => w j i) := linearIndependent_col_iff_isUnit.1 hli
  refine ⟨hu.unit, CompleteFlag.ext (funext fun j => ?_)⟩
  rw [smul_space]
  change (stdSpace F n j).map (mulVecLin hu.unit.1) = _
  rw [stdSpace, Submodule.map_span, ← Set.image_comp, ← hspan j (Nat.lt_succ_iff.1 j.2)]
  congr 2
  funext i
  change hu.unit.1 *ᵥ Pi.single i 1 = w i
  rw [mulVec_single_one]
  rfl

section Finite

variable [Finite F]

omit [Finite F] in
/-- The strictly upper triangular entries are free: `|U| = q ^ (n (n - 1) / 2)`. -/
theorem card_U : Nat.card (U F n) = Nat.card F ^ (n * (n - 1) / 2) := by
  classical
  let I := Σ j : Fin n, Fin j.val
  let M (f : I → F) : Matrix (Fin n) (Fin n) F := Matrix.of fun i j =>
    if h : i.val < j.val then f ⟨j, ⟨i.val, h⟩⟩ else if i = j then 1 else 0
  have hM0 : ∀ f i j, j < i → M f i j = 0 := fun f i j h => by
    have h1 : ¬ i.val < j.val := not_lt.2 (le_of_lt h)
    simp only [M, Matrix.of_apply, dite_eq_right h1, ite_eq_right h.ne']
  have hM1 : ∀ f i, M f i i = 1 := fun f i => by simp [M]
  have hdet : ∀ f, (M f).det ≠ 0 := fun f => by
    rw [det_of_isUpperTriangular (fun i j h => hM0 f i j h)]
    simp [hM1]
  let e : U F n ≃ (I → F) :=
    { toFun := fun u x => u.1.1 ⟨x.2.val, x.2.2.trans x.1.2⟩ x.1
      invFun := fun f => ⟨GeneralLinearGroup.mkOfDetNeZero (M f) (hdet f), hM0 f, hM1 f⟩
      left_inv := fun u => by
        refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
        let f : I → F := fun x => u.1.1 ⟨x.2.val, x.2.2.trans x.1.2⟩ x.1
        change M f i j = u.1.1 i j
        rcases lt_trichotomy i j with h | h | h
        · have h1 : i.val < j.val := h
          simp only [M, f, Matrix.of_apply, dite_eq_left h1]
        · subst h
          exact (hM1 f _).trans (u.2.2 _).symm
        · exact (hM0 f _ _ h).trans (u.2.1 _ _ h).symm
      right_inv := fun f => by
        funext ⟨j, i⟩
        change M f _ _ = _
        simp only [M, Matrix.of_apply, dite_eq_left i.2] }
  have hI : Nat.card I = n * (n - 1) / 2 := by
    rw [Nat.card_sigma]
    simp only [Nat.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]
  rw [Nat.card_congr e, Nat.card_fun, hI]

omit [Finite F] in
theorem card_diagonals : Nat.card (Fin n → F)ˣ = (Nat.card F - 1) ^ n := by
  rw [Nat.card_congr MulEquiv.piUnits.toEquiv, Nat.card_fun, Nat.card_units, Nat.card_fin]

omit [Finite F] in
/-- `|B| = (q - 1) ^ n q ^ (n (n - 1) / 2)`. -/
theorem card_B : Nat.card (B F n) = (Nat.card F - 1) ^ n * Nat.card F ^ (n * (n - 1) / 2) := by
  have h1 := (diagonal (F := F) (n := n)).ker.card_mul_index
  rw [index_ker, MonoidHom.range_eq_top.2 diagonal_surjective, card_top, card_diagonals,
    ker_diagonal, Nat.card_congr (subgroupOfEquivOfLe U_le_B).toEquiv, card_U] at h1
  rw [← h1, mul_comm]

variable {p : ℕ} [hp : Fact p.Prime] [CharP F p]

omit hp in
theorem dvd_card : p ∣ Nat.card F := by
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨e, -, he⟩ := FiniteField.card F p
  rw [Nat.card_eq_fintype_card, he]
  exact dvd_pow_self p e.ne_zero

/-- `q ^ i - 1` is `-1` modulo `p` for `i ≥ 1`. -/
theorem not_dvd_pow_sub_one {i : ℕ} (hi : i ≠ 0) : ¬ p ∣ Nat.card F ^ i - 1 := by
  intro h
  have h1 : 1 ≤ Nat.card F ^ i := Nat.one_le_pow _ _ Nat.card_pos
  have h2 : p ∣ Nat.card F ^ i := (dvd_card (F := F)).trans (dvd_pow_self _ hi)
  have h3 := (Nat.dvd_sub_iff_right h1 h2).1 h
  exact hp.out.not_dvd_one h3

theorem not_dvd_prod : ¬ p ∣ ∏ i ∈ Finset.range n, (Nat.card F ^ (i + 1) - 1) := by
  rw [Prime.dvd_finsetProd_iff hp.out.prime]
  rintro ⟨i, -, h⟩
  exact not_dvd_pow_sub_one (Nat.succ_ne_zero i) h

omit hp in
theorem isPGroup_U : IsPGroup p (U F n) := by
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨e, -, he⟩ := FiniteField.card F p
  exact IsPGroup.of_card (n := e * (n * (n - 1) / 2))
    (by rw [card_U, Nat.card_eq_fintype_card, he, pow_mul])

/-- `U` is a Sylow `p`-subgroup because of its order. -/
theorem exists_sylow_U (hG : Nat.card (GL (Fin n) F) =
    Nat.card F ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.range n, (Nat.card F ^ (i + 1) - 1)) :
    ∃ S : Sylow p (GL (Fin n) F), (S : Subgroup _) = U F n := by
  refine ⟨(isPGroup_U (F := F) (n := n)).toSylow ?_, rfl⟩
  have h1 := (U F n).card_mul_index
  rw [hG, card_U] at h1
  rw [Nat.eq_of_mul_eq_mul_left (pow_pos Nat.card_pos _) h1]
  exact not_dvd_prod

/-- Every `p`-subgroup of `B` lies in `U`, because `B / U` has order `(q - 1) ^ n`. -/
theorem le_U_of_le_B {Q : Subgroup (GL (Fin n) F)} (hQ : IsPGroup p Q) (h : Q ≤ B F n) :
    Q ≤ U F n := by
  intro x hx
  obtain ⟨c, hc⟩ := hQ ⟨x, hx⟩
  have hx' : x ^ p ^ c = 1 := congrArg Subtype.val hc
  have hc' : (⟨x, h hx⟩ : B F n) ^ p ^ c = 1 := Subtype.ext hx'
  have h1 : orderOf (diagonal ⟨x, h hx⟩) ∣ p ^ c :=
    orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hc', map_one])
  have h2 : orderOf (diagonal ⟨x, h hx⟩) ∣ (Nat.card F - 1) ^ n := by
    rw [← card_diagonals]
    exact orderOf_dvd_natCard _
  have h3 : Nat.Coprime (p ^ c) ((Nat.card F - 1) ^ n) := by
    refine Nat.Coprime.pow _ _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 ?_)
    simpa using not_dvd_pow_sub_one (F := F) (p := p) one_ne_zero
  exact diagonal_eq_one.1 (orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes h3 h1 h2))

end Finite

/-- `P` fixes the flag `W`. -/
def Fixes (P : Subgroup (GL (Fin n) F)) (W : CompleteFlag F (Fin n → F) n) : Prop := ∀ g ∈ P, g • W = W

theorem fixes_smul {p : ℕ} (S : Sylow p (GL (Fin n) F)) (g : GL (Fin n) F)
    (W : CompleteFlag F (Fin n → F) n) : Fixes (g • S : Sylow p _) W ↔ Fixes S (g⁻¹ • W) := by
  constructor
  · intro h s hs
    have h1 := h (g * s * g⁻¹) ⟨s, hs, rfl⟩
    rw [eq_inv_smul_iff, smul_smul, smul_smul, h1]
  · rintro h _ ⟨s, hs, rfl⟩
    change (g * s * g⁻¹) • W = W
    rw [mul_smul, mul_smul, h s hs, smul_inv_smul]

theorem U_fixes_std : Fixes (U F n) (std F n) := fun _ h => smul_std_iff.2 (U_le_B h)

/-- From Sylow subgroups to flags: if the Sylow `p`-subgroups are the conjugates of `U`, and `U`
fixes only the standard flag, then sending a Sylow `p`-subgroup to the flag that it fixes is a
bijection compatible with the actions. -/
theorem flags_of_sylow {p : ℕ} (S : Sylow p (GL (Fin n) F)) (hS : (S : Subgroup _) = U F n)
    (hconj : ∀ P : Sylow p (GL (Fin n) F), ∃ g : GL (Fin n) F, P = g • S)
    (honly : ∀ W : CompleteFlag F (Fin n → F) n, Fixes (U F n) W → W = std F n) :
    (∀ P : Sylow p (GL (Fin n) F), ∃! W, Fixes (P : Subgroup (GL (Fin n) F)) W) ∧
      ∃ φ : Sylow p (GL (Fin n) F) ≃ CompleteFlag F (Fin n → F) n,
        (∀ P : Sylow p (GL (Fin n) F), Fixes (P : Subgroup (GL (Fin n) F)) (φ P)) ∧ ∀ (g : GL (Fin n) F) P, φ (g • P) = g • φ P := by
  have hfix : ∀ (g : GL (Fin n) F) W, Fixes (g • S : Sylow p _) W ↔ W = g • std F n := by
    intro g W
    rw [fixes_smul, hS]
    constructor
    · intro h
      rw [← honly _ h, smul_inv_smul]
    · rintro rfl
      rw [inv_smul_smul]
      exact U_fixes_std
  have hex : ∀ P : Sylow p (GL (Fin n) F), ∃! W, Fixes (P : Subgroup (GL (Fin n) F)) W := by
    intro P
    obtain ⟨g, rfl⟩ := hconj P
    exact ⟨g • std F n, (hfix g _).2 rfl, fun W hW => (hfix g W).1 hW⟩
  refine ⟨hex, ?_⟩
  choose φ hφ hφ' using hex
  have hval : ∀ g : GL (Fin n) F, φ (g • S) = g • std F n := fun g => (hfix g _).1 (hφ _)
  refine ⟨Equiv.ofBijective φ ⟨fun P Q hPQ => ?_, fun W => ?_⟩, hφ, fun g P => ?_⟩
  · obtain ⟨g, rfl⟩ := hconj P
    obtain ⟨h, rfl⟩ := hconj Q
    rw [hval, hval] at hPQ
    have h1 : h⁻¹ * g ∈ B F n := by
      rw [← smul_std_iff, mul_smul, hPQ, inv_smul_smul]
    have h2 : (h⁻¹ * g) • S = S := by
      rw [Sylow.smul_eq_iff_mem_normalizer]
      refine mem_normalizer_iff.2 fun u => ?_
      rw [hS]
      refine ⟨conj_mem_U h1, fun hu => ?_⟩
      have h3 := conj_mem_U ((B F n).inv_mem h1) hu
      simpa [mul_assoc] using h3
    calc g • S = h • (h⁻¹ * g) • S := by rw [smul_smul, mul_inv_cancel_left]
      _ = h • S := by rw [h2]
  · obtain ⟨g, rfl⟩ := exists_smul_std W
    exact ⟨g • S, hval g⟩
  · obtain ⟨h, rfl⟩ := hconj P
    change φ (g • h • S) = g • φ (h • S)
    rw [smul_smul, hval, hval, mul_smul]

/-- The theorem on the Sylow `p`-subgroups of `GL_n(𝔽_q)`, with `q = |F|`. -/
structure SylowOfGL (F : Type*) [Field F] (n p : ℕ) : Prop where
  /-- Part 1. -/
  card_GL : Nat.card (GL (Fin n) F) =
    Nat.card F ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.range n, (Nat.card F ^ (i + 1) - 1)
  not_dvd : ¬ p ∣ ∏ i ∈ Finset.range n, (Nat.card F ^ (i + 1) - 1)
  card_U : Nat.card (U F n) = Nat.card F ^ (n * (n - 1) / 2)
  sylow_U : ∃ S : Sylow p (GL (Fin n) F), (S : Subgroup _) = U F n
  /-- Part 2. -/
  normalizer_U : normalizer (U F n : Set (GL (Fin n) F)) = B F n
  /-- Part 3. -/
  fixes_one : ∀ P : Sylow p (GL (Fin n) F), ∃! W, Fixes (P : Subgroup (GL (Fin n) F)) W
  U_fixes : Fixes (U F n) (std F n)
  bijection : ∃ φ : Sylow p (GL (Fin n) F) ≃ CompleteFlag F (Fin n → F) n,
    (∀ P : Sylow p (GL (Fin n) F), Fixes (P : Subgroup (GL (Fin n) F)) (φ P)) ∧ ∀ (g : GL (Fin n) F) P, φ (g • P) = g • φ P
  card_sylow : Nat.card (Sylow p (GL (Fin n) F)) =
    ∏ i ∈ Finset.range n, (Nat.card F ^ (i + 1) - 1) / (Nat.card F - 1)
  card_sylow_sum : Nat.card (Sylow p (GL (Fin n) F)) =
    ∏ i ∈ Finset.range n, ∑ t ∈ Finset.range (i + 1), Nat.card F ^ t
  card_flags : Nat.card (CompleteFlag F (Fin n → F) n) = Nat.card (Sylow p (GL (Fin n) F))

theorem quotient_eq_sum [Finite F] (i : ℕ) :
    (Nat.card F ^ (i + 1) - 1) / (Nat.card F - 1) = ∑ t ∈ Finset.range (i + 1), Nat.card F ^ t :=
  (Nat.geomSum_eq (Finite.one_lt_card (α := F)) (i + 1)).symm

end Arche.Lessons.Catalogue.Sylow.SharedS08Flags
