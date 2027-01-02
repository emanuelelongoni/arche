import Arche.Lessons.CertFour.LinBasics.OrderByBases

namespace Arche.Lessons.CertFour.LinBasics.OrderSLByColumns

open Matrix Module Shared

variable {F : Type*} [Field F] {n : ℕ}

/-- The matrix with columns `c₁, …, c_n, v`. -/
def withLast (c : Fin n → Fin (n + 1) → F) (v : Fin (n + 1) → F) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) F := (of (Fin.snoc c v : Fin (n + 1) → Fin (n + 1) → F))ᵀ

omit [Field F] in
@[simp] theorem withLast_castSucc (c : Fin n → Fin (n + 1) → F) (v : Fin (n + 1) → F) (i) (j : Fin n) :
    withLast c v i j.castSucc = c j i := congrFun (Fin.snoc_castSucc (α := fun _ => _) v c j) i

omit [Field F] in
@[simp] theorem withLast_last (c : Fin n → Fin (n + 1) → F) (v : Fin (n + 1) → F) (i) :
    withLast c v i (Fin.last n) = v i := congrFun (Fin.snoc_last (α := fun _ => _) v c) i

theorem withLast_eq (c : Fin n → Fin (n + 1) → F) (w : Fin (n + 1) → F) :
    withLast c w = (withLast c 0).updateCol (Fin.last n) w := by
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

/-- `λ(v) = det(c₁, …, c_n, v)`, which is linear because the determinant is linear in a column. -/
def lam (c : Fin n → Fin (n + 1) → F) : (Fin (n + 1) → F) →ₗ[F] F where
  toFun v := (withLast c v).det
  map_add' u v := by
    rw [withLast_eq c (u + v), withLast_eq c u, withLast_eq c v, det_updateCol_add]
  map_smul' a v := by
    rw [withLast_eq c (a • v), withLast_eq c v, det_updateCol_smul]
    rfl

/-- `λ` is not zero: complete the columns to a basis. -/
theorem lam_ne_zero (c : Tuples F (n + 1) n) : lam c.1 ≠ 0 := by
  obtain ⟨b, hb⟩ := RegularAction.extends_to_basis (Nat.le_succ n) c
  have eq : withLast c.1 (b.1 (Fin.last n)) = (RegularAction.M b).val := by
    ext i j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [RegularAction.M_val, RegularAction.columns]
    · have : b.1 j.castSucc = c.1 j := hb j
      simp [RegularAction.M_val, RegularAction.columns, this]
  intro h
  have : (withLast c.1 (b.1 (Fin.last n))).det = 0 := LinearMap.congr_fun h _
  rw [eq] at this
  exact (RegularAction.M b).det_ne_zero this

/-- `λ` takes the value 1 on a translate of its kernel, which has `q^n` elements. -/
theorem card_fibre [Finite F] (c : Tuples F (n + 1) n) :
    Nat.card {v // lam c.1 v = 1} = Nat.card F ^ n := by
  have onto : Function.Surjective (lam c.1) := LinearMap.surjective (lam_ne_zero c)
  obtain ⟨v₀, h₀⟩ := onto 1
  let translate : LinearMap.ker (lam c.1) ≃ {v // lam c.1 v = 1} :=
    (Equiv.addLeft v₀).subtypeEquiv fun v => by
      rw [LinearMap.mem_ker, Equiv.coe_addLeft, map_add, h₀, add_eq_left]
  have dim : finrank F (LinearMap.ker (lam c.1)) = n := by
    have h := (lam c.1).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto, finrank_top, finrank_self, finrank_fin_fun] at h
    omega
  rw [← Nat.card_congr translate, Module.natCard_eq_pow_finrank (K := F), dim]

/-- A matrix of determinant 1 is a list of `n` independent columns and a last column on which `λ`
is 1. -/
def choose : SpecialLinearGroup (Fin (n + 1)) F ≃ Σ c : Tuples F (n + 1) n, {v // lam c.1 v = 1} where
  toFun A :=
    have whole : withLast (fun j => A.val.col j.castSucc) (A.val.col (Fin.last n)) = A.val := by
      ext i j
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
    have ind : LinearIndependent F A.val.col :=
      linearIndependent_col_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (by
        rw [A.det_coe]; exact isUnit_one))
    ⟨⟨fun j => A.val.col j.castSucc, ind.comp _ (Fin.castSucc_injective n)⟩,
      A.val.col (Fin.last n), (congrArg Matrix.det whole).trans A.det_coe⟩
  invFun p := ⟨withLast p.1.1 p.2.1, p.2.2⟩
  left_inv A := Subtype.ext (by
    ext i j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp)
  right_inv := by
    rintro ⟨⟨c, hc⟩, ⟨v, hv⟩⟩
    have a : (fun j : Fin n => (withLast c v).col j.castSucc) = c := by
      funext j i
      simp
    have b : (withLast c v).col (Fin.last n) = v := by
      funext i
      simp
    refine Sigma.ext (Subtype.ext a) ?_
    refine (Subtype.heq_iff_coe_eq ?_).mpr b
    intro w
    dsimp only
    rw [a]

theorem card_choices [Finite F] : Nat.card (SpecialLinearGroup (Fin (n + 1)) F) =
    N (Nat.card F) (n + 1) n * Nat.card F ^ n := by
  have := Fintype.ofFinite (Tuples F (n + 1) n)
  rw [Nat.card_congr choose, Nat.card_sigma, Finset.sum_congr rfl fun c _ => card_fibre c,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul,
    CountTuples.count F (n + 1) n (Nat.le_succ n)]
  rfl

/-- grp.linear.order-of-sl.proof-last-column-on-an-affine-hyperplane.

The same statement `OrderOfSL F n`, counting column by column. -/
theorem order (F : Type*) [Field F] [Finite F] (n : ℕ) (hn : 1 ≤ n) : OrderOfSL F n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine order_of_quotient hn (OrderByBases.order F _) ?_
  -- the missing factor `q^n - q^(n-1)` is `(q - 1) q^(n-1)`
  have last : Nat.card F ^ (m + 1) - Nat.card F ^ m = (Nat.card F - 1) * Nat.card F ^ m := by
    rw [Nat.sub_mul, one_mul, pow_succ']
  rw [card_choices, (OrderByBases.order F (m + 1)).1, Finset.prod_range_succ, last, N]
  ring

end Arche.Lessons.CertFour.LinBasics.OrderSLByColumns
