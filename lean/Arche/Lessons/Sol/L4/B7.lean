import Mathlib
import Arche.Lessons.CertFour.LinEuclidean.Conjugation
import Arche.Lessons.CertFour.LinEuclidean.RulesMatrices
import Arche.Lessons.Linear.OrthogonalSplit

/-! Witnesses for eight false claims about linear groups. -/

namespace Arche.Lessons.Sol.L4.B7

open Matrix
open scoped commutatorElement Pointwise MatrixGroups

/-! ## The centre of SL_n -/

/-- grp.linear.false-centre-of-sl-has-order-n.witness -/
theorem centreOfSL :
    ((-1 : SpecialLinearGroup (Fin 2) (ZMod 2)) = 1) ∧
    Subgroup.center (SpecialLinearGroup (Fin 2) (ZMod 2)) = ⊥ ∧
    Subgroup.center (SpecialLinearGroup (Fin 3) (ZMod 3)) = ⊥ ∧
    ¬ (∀ (F : Type) [Field F] [Finite F] (n : ℕ), 1 ≤ n →
        Nat.card (Subgroup.center (SpecialLinearGroup (Fin n) F)) = n) ∧
    (∀ (F : Type*) [Field F] [Finite F] (n : ℕ), 1 ≤ n →
        Nat.card (Subgroup.center (SpecialLinearGroup (Fin n) F)) = Nat.gcd n (Nat.card F - 1)) ∧
    (∀ (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] (a : F), a ^ p = 1 → a = 1) := by
  have count : ∀ (F : Type) [Field F] [Finite F] (n : ℕ), 1 ≤ n →
      Nat.card (Subgroup.center (SpecialLinearGroup (Fin n) F)) = Nat.gcd n (Nat.card F - 1) := by
    intro F _ _ n hn
    have e := Nat.card_congr
      (SpecialLinearGroup.center_equiv_rootsOfUnity (n := Fin n) (R := F)).toEquiv
    rw [e, Fintype.card_fin, max_eq_left hn]
    have : rootsOfUnity n F = (powMonoidHom n : Fˣ →* Fˣ).ker := by
      ext x; simp [mem_rootsOfUnity, MonoidHom.mem_ker]
    rw [this, IsCyclic.card_powMonoidHom_ker, Nat.card_units, Nat.gcd_comm]
  have h2 : Subgroup.center (SpecialLinearGroup (Fin 2) (ZMod 2)) = ⊥ := by
    apply Subgroup.card_eq_one.mp
    rw [count (ZMod 2) 2 (by norm_num), Nat.card_zmod]; decide
  have h3 : Subgroup.center (SpecialLinearGroup (Fin 3) (ZMod 3)) = ⊥ := by
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    apply Subgroup.card_eq_one.mp
    rw [count (ZMod 3) 3 (by norm_num), Nat.card_zmod]; decide
  refine ⟨by decide, h2, h3, ?_, ?_, ?_⟩
  · intro h
    have := h (ZMod 2) 2 (by norm_num)
    rw [h2, Subgroup.card_bot] at this
    omega
  · intro F _ _ n hn
    have e := Nat.card_congr
      (SpecialLinearGroup.center_equiv_rootsOfUnity (n := Fin n) (R := F)).toEquiv
    rw [e, Fintype.card_fin, max_eq_left hn]
    have : rootsOfUnity n F = (powMonoidHom n : Fˣ →* Fˣ).ker := by
      ext x; simp [mem_rootsOfUnity, MonoidHom.mem_ker]
    rw [this, IsCyclic.card_powMonoidHom_ker, Nat.card_units, Nat.gcd_comm]
  · intro F _ p _ _ a ha
    have h : (a - 1) ^ p = 0 := by rw [sub_pow_char, ha, one_pow, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)

/-! ## Diagonal matrices, transvections -/

section
variable {F : Type*} [Field F] {n : ℕ}

/-- The diagonal matrix with `a` in place `i` and `1` elsewhere. -/
def dg (i : Fin n) (a : Fˣ) : GL (Fin n) F where
  val := diagonal (Function.update 1 i (a : F))
  inv := diagonal (Function.update 1 i ((a⁻¹ : Fˣ) : F))
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext k
    by_cases h : k = i
    · subst h; simp
    · simp [h]
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext k
    by_cases h : k = i
    · subst h; simp
    · simp [h]

/-- The transvection `E_ij(c)`. -/
def E (i j : Fin n) (h : i ≠ j) (c : F) : GL (Fin n) F where
  val := 1 + single i j c
  inv := 1 + single i j (-c)
  val_inv := by
    rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
      single_mul_single_of_ne (h := h.symm), add_zero, add_assoc, ← single_add]
    simp
  inv_val := by
    rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
      single_mul_single_of_ne (h := h.symm), add_zero, add_assoc, ← single_add]
    simp

lemma commutator_dg_E (i j : Fin n) (h : i ≠ j) (a : Fˣ) (c : F) :
    ⁅dg i a, E i j h c⁆ = E i j h (((a : F) - 1) * c) := by
  have key : dg i a * E i j h c = E i j h ((a : F) * c) * dg i a := by
    apply Units.ext
    change diagonal (Function.update 1 i (a : F)) * (1 + single i j c)
      = (1 + single i j ((a : F) * c)) * diagonal (Function.update 1 i (a : F))
    rw [mul_add, add_mul, mul_one, one_mul]
    congr 1
    ext k l
    rw [diagonal_mul, mul_diagonal]
    by_cases hk : i = k
    · by_cases hl : j = l
      · subst hk hl; simp [h.symm]
      · simp [hl]
    · simp [hk]
  have inv : (E i j h c)⁻¹ = E i j h (-c) := Units.ext rfl
  rw [commutatorElement_def, key, mul_inv_cancel_right, inv]
  apply Units.ext
  change (1 + single i j ((a : F) * c)) * (1 + single i j (-c))
    = 1 + single i j (((a : F) - 1) * c)
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
    single_mul_single_of_ne (h := h.symm), add_zero, add_assoc, ← single_add]
  congr 2; ring

/-- Upper triangular invertible matrices. -/
def Bor (F : Type*) [Field F] (n : ℕ) : Subgroup (GL (Fin n) F) where
  carrier := {g | (g.val).BlockTriangular id}
  one_mem' := blockTriangular_one
  mul_mem' ha hb := BlockTriangular.mul ha hb
  inv_mem' := by
    intro g hg
    have := g.invertible
    change ((g⁻¹ : GL (Fin n) F).val).BlockTriangular id
    rw [coe_units_inv]
    exact blockTriangular_inv_of_blockTriangular hg

/-- Lower triangular invertible matrices. -/
def Low (F : Type*) [Field F] (n : ℕ) : Subgroup (GL (Fin n) F) where
  carrier := {g | (g.val).BlockTriangular OrderDual.toDual}
  one_mem' := blockTriangular_one
  mul_mem' ha hb := BlockTriangular.mul ha hb
  inv_mem' := by
    intro g hg
    have := g.invertible
    change ((g⁻¹ : GL (Fin n) F).val).BlockTriangular OrderDual.toDual
    rw [coe_units_inv]
    exact blockTriangular_inv_of_blockTriangular hg

/-- Invertible diagonal matrices. -/
def Tor (F : Type*) [Field F] (n : ℕ) : Subgroup (GL (Fin n) F) := Bor F n ⊓ Low F n

lemma mem_Tor (g : GL (Fin n) F) : g ∈ Tor F n ↔ ∀ i j, i ≠ j → g.val i j = 0 := by
  constructor
  · intro h i j hij
    rcases lt_or_gt_of_ne hij with hl | hl
    · exact h.2 (show OrderDual.toDual j < OrderDual.toDual i from hl)
    · exact h.1 (show id j < id i from hl)
  · intro h
    exact ⟨fun i j (hij : j < i) => h i j (ne_of_gt hij),
      fun i j (hij : OrderDual.toDual j < OrderDual.toDual i) => h i j (ne_of_lt hij)⟩

end

lemma unit_two (u : (ZMod 2)ˣ) : u = 1 := by
  revert u; decide

lemma torus_two (n : ℕ) : Tor (ZMod 2) n = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  have off := (mem_Tor g).1 hg
  have diag : g.val = diagonal (fun i => g.val i i) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · rw [diagonal_apply_ne _ h]; exact off i j h
  have det : g.val.det ≠ 0 := ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  rw [diag, det_diagonal, Finset.prod_ne_zero_iff] at det
  have two : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  apply Units.ext
  rw [diag, Units.val_one, ← diagonal_one]
  congr 1
  funext i
  exact two _ (det i (Finset.mem_univ i))

/-! ## The derived subgroup of GL_2(F_2) -/

def r : GL (Fin 2) (ZMod 2) :=
  GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 1] (by rw [det_fin_two_of]; decide)

/-- grp.linear.false-derived-subgroup-of-gl2-f2.witness -/
theorem derivedGL2F2 :
    (∀ g : GL (Fin 2) (ZMod 2), GeneralLinearGroup.det g = 1) ∧
    (GeneralLinearGroup.det : GL (Fin 2) (ZMod 2) →* (ZMod 2)ˣ).ker = ⊤ ∧
    Nat.card (GL (Fin 2) (ZMod 2)) = 6 ∧
    Nat.card (commutator (GL (Fin 2) (ZMod 2))) = 3 ∧
    commutator (GL (Fin 2) (ZMod 2)) ≠
      (GeneralLinearGroup.det : GL (Fin 2) (ZMod 2) →* (ZMod 2)ˣ).ker ∧
    (∀ (F : Type*) [Field F] (a : Fˣ) (x : F),
      ⁅dg (0 : Fin 2) a, E (0 : Fin 2) 1 (by decide) x⁆ = E 0 1 (by decide) (((a : F) - 1) * x)) ∧
    (∀ a : (ZMod 2)ˣ, a = 1) := by
  have det : ∀ g : GL (Fin 2) (ZMod 2), GeneralLinearGroup.det g = 1 := fun g => unit_two _
  have ker : (GeneralLinearGroup.det : GL (Fin 2) (ZMod 2) →* (ZMod 2)ˣ).ker = ⊤ := by
    rw [eq_top_iff]; intro g _; exact det g
  have six : Nat.card (GL (Fin 2) (ZMod 2)) = 6 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [card_GL_field, ZMod.card]; decide
  have three : orderOf r = 3 := by
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have all : ∀ g h : GL (Fin 2) (ZMod 2), ⁅g, h⁆ = 1 ∨ ⁅g, h⁆ = r ∨ ⁅g, h⁆ = r ^ 2 := by
    decide
  have eq : commutator (GL (Fin 2) (ZMod 2)) = Subgroup.zpowers r := by
    apply le_antisymm
    · rw [commutator_def, Subgroup.commutator_le]
      intro g _ h _
      rcases all g h with e | e | e <;> rw [e]
      · exact one_mem _
      · exact Subgroup.mem_zpowers r
      · exact pow_mem (Subgroup.mem_zpowers r) 2
    · rw [Subgroup.zpowers_le]
      have : ∃ g h : GL (Fin 2) (ZMod 2), ⁅g, h⁆ = r := by decide
      obtain ⟨g, h, e⟩ := this
      rw [← e, commutator_def]
      exact Subgroup.commutator_mem_commutator trivial trivial
  have c3 : Nat.card (commutator (GL (Fin 2) (ZMod 2))) = 3 := by
    rw [eq, Nat.card_zpowers, three]
  refine ⟨det, ker, six, c3, ?_, fun F _ a x => commutator_dg_E _ _ _ a x, unit_two⟩
  intro h
  rw [h, ker, Subgroup.card_top, six] at c3
  omega

/-! ## The derived subgroup of B_n(F_2) -/

/-- Upper unitriangular matrices. -/
def Uni (F : Type*) [Field F] (n : ℕ) : Set (GL (Fin n) F) :=
  {g | g ∈ Bor F n ∧ ∀ i, g.val i i = 1}

lemma bor_two_eq_uni (n : ℕ) : (Bor (ZMod 2) n : Set (GL (Fin n) (ZMod 2))) = Uni (ZMod 2) n := by
  ext g
  refine ⟨fun h => ⟨h, fun i => ?_⟩, fun h => h.1⟩
  have det : g.val.det ≠ 0 := ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  rw [det_of_isUpperTriangular h, Finset.prod_ne_zero_iff] at det
  have two : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact two _ (det i (Finset.mem_univ i))

def M3 (a b c : ZMod 2) : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, a, c; 0, 1, b; 0, 0, 1]

def H (a b c : ZMod 2) : GL (Fin 3) (ZMod 2) :=
  GeneralLinearGroup.mkOfDetNeZero (M3 a b c) (by simp [M3, det_fin_three])

lemma H_val (a b c : ZMod 2) : (H a b c).val = M3 a b c := rfl

lemma H_mem (a b c : ZMod 2) : H a b c ∈ Bor (ZMod 2) 3 := by
  intro i j h
  change j < i at h
  change M3 a b c i j = 0
  fin_cases i <;> fin_cases j <;> simp [M3] at h ⊢

lemma eq_H {g : GL (Fin 3) (ZMod 2)} (hg : g ∈ Bor (ZMod 2) 3) :
    g = H (g.val 0 1) (g.val 1 2) (g.val 0 2) := by
  have u : g ∈ Uni (ZMod 2) 3 := bor_two_eq_uni 3 ▸ hg
  have z : ∀ i j : Fin 3, j < i → g.val i j = 0 := fun i j h => hg h
  apply Units.ext
  rw [H_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M3, u.2, z]

lemma H_mul (a b c a' b' c' : ZMod 2) :
    H a b c * H a' b' c' = H (a + a') (b + b') (c + c' + a * b') := by
  apply Units.ext
  rw [Units.val_mul, H_val, H_val, H_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M3, mul_apply, Fin.sum_univ_three] <;> ring

lemma H_zero : H 0 0 0 = 1 := by
  apply Units.ext
  rw [H_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M3]

def z3 : GL (Fin 3) (ZMod 2) := H 0 0 1

lemma z3_order : orderOf z3 = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime ?_ ?_
  · rw [pow_two, z3, H_mul, ← H_zero]; congr 1
  · intro h
    have := congrArg (fun g : GL (Fin 3) (ZMod 2) => g.val 0 2) h
    simp [z3, H_val, M3] at this

lemma H_comm (a b c a' b' c' : ZMod 2) :
    ⁅H a b c, H a' b' c'⁆ = H 0 0 (a * b' - a' * b) := by
  have key : H a b c * H a' b' c' = H 0 0 (a * b' - a' * b) * H a' b' c' * H a b c := by
    rw [H_mul, H_mul, H_mul]; congr 1 <;> ring
  rw [commutatorElement_def, key]; group

lemma mem_z3 (x : ZMod 2) : H 0 0 x ∈ Subgroup.zpowers z3 := by
  have two : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  rcases two x with h | h <;> rw [h]
  · rw [H_zero]; exact one_mem _
  · exact Subgroup.mem_zpowers z3

/-- grp.linear.false-derived-subgroup-of-triangular-always-unitriangular.witness -/
theorem derivedTriangular :
    (Bor (ZMod 2) 3 : Set (GL (Fin 3) (ZMod 2))) = Uni (ZMod 2) 3 ∧
    Nat.card (Bor (ZMod 2) 3) = 8 ∧
    ⁅Bor (ZMod 2) 3, Bor (ZMod 2) 3⁆ = Subgroup.zpowers (H 0 0 1) ∧
    Nat.card (⁅Bor (ZMod 2) 3, Bor (ZMod 2) 3⁆ : Subgroup (GL (Fin 3) (ZMod 2))) = 2 ∧
    (∀ g ∈ Bor (ZMod 2) 3,
      (∀ h ∈ Bor (ZMod 2) 3, h * g = g * h) ↔ g ∈ Subgroup.zpowers (H 0 0 1)) ∧
    ((⁅Bor (ZMod 2) 3, Bor (ZMod 2) 3⁆ : Subgroup (GL (Fin 3) (ZMod 2))) : Set (GL (Fin 3) (ZMod 2))) ≠ Uni (ZMod 2) 3 ∧
    (Bor (ZMod 2) 2 : Set (GL (Fin 2) (ZMod 2))) = Uni (ZMod 2) 2 ∧
    Nat.card (Bor (ZMod 2) 2) = 2 ∧
    ⁅Bor (ZMod 2) 2, Bor (ZMod 2) 2⁆ = ⊥ ∧
    (∀ (F : Type*) [Field F] (n : ℕ) (i j : Fin n) (h : i ≠ j) (l : Fˣ) (c : F),
      ⁅dg i l, E i j h c⁆ = E i j h (((l : F) - 1) * c) ∧
      ((l : F) ≠ 1 → c ≠ 0 → E i j h (((l : F) - 1) * c) ≠ 1)) ∧
    (∀ n, Tor (ZMod 2) n = ⊥) := by
  have z3d : ⁅Bor (ZMod 2) 3, Bor (ZMod 2) 3⁆ = Subgroup.zpowers z3 := by
    apply le_antisymm
    · rw [Subgroup.commutator_le]
      intro g hg h hh
      rw [eq_H hg, eq_H hh, H_comm]; exact mem_z3 _
    · rw [Subgroup.zpowers_le]
      have : z3 = ⁅H 1 0 0, H 0 1 0⁆ := by
        rw [H_comm, z3]; congr 1
      rw [this]
      exact Subgroup.commutator_mem_commutator (H_mem _ _ _) (H_mem _ _ _)
  have card2 : Nat.card (⁅Bor (ZMod 2) 3, Bor (ZMod 2) 3⁆ : Subgroup (GL (Fin 3) (ZMod 2))) = 2 := by
    rw [z3d, Nat.card_zpowers, z3_order]
  have e : (ZMod 2 × ZMod 2 × ZMod 2) ≃ Bor (ZMod 2) 3 :=
    { toFun := fun t => ⟨H t.1 t.2.1 t.2.2, H_mem _ _ _⟩
      invFun := fun g => (g.1.val 0 1, g.1.val 1 2, g.1.val 0 2)
      left_inv := fun t => by simp [H_val, M3]
      right_inv := fun g => Subtype.ext (eq_H g.2).symm }
  have card8 : Nat.card (Bor (ZMod 2) 3) = 8 := by
    rw [← Nat.card_congr e]; simp
  have centre : ∀ g ∈ Bor (ZMod 2) 3,
      (∀ h ∈ Bor (ZMod 2) 3, h * g = g * h) ↔ g ∈ Subgroup.zpowers z3 := by
    intro g hg
    constructor
    · intro c
      have hx := c _ (H_mem 1 0 0)
      have hy := c _ (H_mem 0 1 0)
      rw [eq_H hg, H_mul, H_mul] at hx hy
      have b0 : g.val 1 2 = 0 := by
        have := congrArg (fun k : GL (Fin 3) (ZMod 2) => k.val 0 2) hx
        simpa [H_val, M3, add_comm] using this
      have a0 : g.val 0 1 = 0 := by
        have := congrArg (fun k : GL (Fin 3) (ZMod 2) => k.val 0 2) hy
        simpa [H_val, M3, add_comm] using this
      rw [eq_H hg, a0, b0]; exact mem_z3 _
    · intro hz h hh
      have : Commute h z3 := by
        change h * z3 = z3 * h
        rw [eq_H hh, z3, H_mul, H_mul]; congr 1 <;> ring
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
      exact this.zpow_right k
  have ne : ((⁅Bor (ZMod 2) 3, Bor (ZMod 2) 3⁆ : Subgroup (GL (Fin 3) (ZMod 2))) : Set (GL (Fin 3) (ZMod 2))) ≠ Uni (ZMod 2) 3 := by
    intro h
    rw [← bor_two_eq_uni, SetLike.coe_set_eq] at h
    rw [h] at card2
    omega
  have two : Nat.card (Bor (ZMod 2) 2) = 2 := by
    let e2 : Bor (ZMod 2) 2 ≃ {m : Matrix (Fin 2) (Fin 2) (ZMod 2) // m 1 0 = 0 ∧ m.det ≠ 0} :=
      { toFun := fun g => ⟨g.1.val, g.2 (show (0 : Fin 2) < 1 by decide),
          ((isUnit_iff_isUnit_det _).1 g.1.isUnit).ne_zero⟩
        invFun := fun m => ⟨GeneralLinearGroup.mkOfDetNeZero m.1 m.2.2, by
          intro i j h
          change j < i at h
          change m.1 i j = 0
          fin_cases i <;> fin_cases j <;> simp at h ⊢
          exact m.2.1⟩
        left_inv := fun g => Subtype.ext (Units.ext rfl)
        right_inv := fun m => Subtype.ext rfl }
    rw [Nat.card_congr e2, Nat.card_eq_fintype_card]; decide
  have triv : ⁅Bor (ZMod 2) 2, Bor (ZMod 2) 2⁆ = ⊥ := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic (Bor (ZMod 2) 2) := isCyclic_of_prime_card two
    rw [eq_bot_iff, Subgroup.commutator_le]
    intro g hg h hh
    letI := IsCyclic.commGroup (α := Bor (ZMod 2) 2)
    have : g * h = h * g := congrArg Subtype.val (mul_comm (⟨g, hg⟩ : Bor (ZMod 2) 2) ⟨h, hh⟩)
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]; exact this
  refine ⟨bor_two_eq_uni 3, card8, z3d, card2, centre, ne, bor_two_eq_uni 2, two, triv, ?_,
    torus_two⟩
  intro F _ n i j h l c
  refine ⟨commutator_dg_E i j h l c, fun hl hc he => ?_⟩
  have := congrArg (fun k : GL (Fin n) F => k.val i j) he
  change (1 + single i j (((l : F) - 1) * c) : Matrix (Fin n) (Fin n) F) i j
    = (1 : Matrix (Fin n) (Fin n) F) i j at this
  rw [Matrix.add_apply, one_apply_ne h, zero_add, single_apply_same] at this
  exact mul_ne_zero (sub_ne_zero.mpr hl) hc this

/-! ## The diagonal subgroup is not normal -/

lemma diag_conj {F : Type*} [Field F] (m : ℕ) (x : Fin (m + 2) → F) :
    (1 + single (0 : Fin (m+2)) 1 (1 : F)) * diagonal x * (1 + single 0 1 (-1))
      = diagonal x + single 0 1 (x 1 - x 0) := by
  have h10 : (1 : Fin (m+2)) ≠ 0 := by simp [Fin.ext_iff]
  have a : single (0 : Fin (m+2)) 1 (1 : F) * diagonal x = single 0 1 (x 1) := by
    refine Matrix.ext fun k l => ?_
    rw [mul_diagonal]
    by_cases h : (0 : Fin (m+2)) = k ∧ (1 : Fin (m+2)) = l
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [single_apply_of_ne _ _ _ _ _ h, single_apply_of_ne _ _ _ _ _ h, zero_mul]
  have b : diagonal x * single (0 : Fin (m+2)) (1 : Fin (m+2)) (-1 : F)
      = single (0 : Fin (m+2)) (1 : Fin (m+2)) (-x 0) := by
    refine Matrix.ext fun k l => ?_
    rw [diagonal_mul]
    by_cases h : (0 : Fin (m+2)) = k ∧ (1 : Fin (m+2)) = l
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [single_apply_of_ne _ _ _ _ _ h, single_apply_of_ne _ _ _ _ _ h, mul_zero]
  rw [add_mul, one_mul, a, mul_add, mul_one, add_mul, b,
    single_mul_single_of_ne (h := h10), add_zero, add_assoc, ← single_add, ← sub_eq_add_neg]

lemma conj_witness (F : Type*) [Field F] (m : ℕ) (a d : Fˣ) (had : (a : F) ≠ d) :
    ∃ D : GL (Fin (m+2)) F, ∃ X : GL (Fin (m+2)) F,
      D ∈ Tor F (m+2) ∧ X ∈ Bor F (m+2) ∧
      D.val = diagonal (Function.update (Function.update 1 0 (a : F)) 1 (d : F)) ∧
      X.val = 1 + single 0 1 1 ∧
      (X * D * X⁻¹).val = D.val + single 0 1 ((d : F) - a) ∧
      X * D * X⁻¹ ∉ Tor F (m+2) := by
  have h01 : (0 : Fin (m+2)) ≠ 1 := by simp [Fin.ext_iff]
  set D : GL (Fin (m+2)) F := dg 1 d * dg 0 a with hD
  set X : GL (Fin (m+2)) F := E 0 1 h01 1 with hX
  have Dval : D.val = diagonal (Function.update (Function.update 1 0 (a : F)) 1 (d : F)) := by
    change diagonal (Function.update 1 1 (d : F)) * diagonal (Function.update 1 0 (a : F)) = _
    rw [diagonal_mul_diagonal]
    congr 1; funext k
    by_cases h1 : k = 1
    · subst h1; simp
    · simp [h1]
  have DT : D ∈ Tor F (m+2) := by
    rw [mem_Tor]; intro i j h; rw [Dval, diagonal_apply_ne _ h]
  have XB : X ∈ Bor F (m+2) := by
    intro i j (h : j < i)
    change (1 + single (0 : Fin (m+2)) 1 (1 : F)) i j = 0
    rw [Matrix.add_apply, one_apply_ne (ne_of_gt h), zero_add, single_apply_of_ne]
    rintro ⟨rfl, rfl⟩
    exact absurd h (by simp)
  have conj : (X * D * X⁻¹).val = D.val + single 0 1 ((d : F) - a) := by
    change (1 + single (0 : Fin (m+2)) 1 (1 : F)) * D.val * (1 + single 0 1 (-1)) = _
    rw [Dval, diag_conj]
    simp
  refine ⟨D, X, DT, XB, Dval, rfl, conj, fun h => ?_⟩
  have := (mem_Tor _).1 h 0 1 h01
  rw [conj, Dval, Matrix.add_apply, diagonal_apply_ne _ h01, zero_add,
    single_apply_same, sub_eq_zero] at this
  exact had this.symm

/-- grp.linear.false-diagonal-normal-in-triangular.witness -/
theorem diagonalNotNormal :
    (∀ (F : Type*) [Field F] (m : ℕ), (∃ x : F, x ≠ 0 ∧ x ≠ 1) →
      ¬ ((Tor F (m+2)).subgroupOf (Bor F (m+2))).Normal) ∧
    (∀ (F : Type*) [Field F] (m : ℕ) (a d : Fˣ), (a : F) ≠ d →
      ∃ D : GL (Fin (m+2)) F, ∃ X : GL (Fin (m+2)) F,
        D ∈ Tor F (m+2) ∧ X ∈ Bor F (m+2) ∧
        D.val = diagonal (Function.update (Function.update 1 0 (a : F)) 1 (d : F)) ∧
        X.val = 1 + single 0 1 1 ∧
        (X * D * X⁻¹).val = D.val + single 0 1 ((d : F) - a) ∧
        X * D * X⁻¹ ∉ Tor F (m+2)) ∧
    (!![1, 1; 0, 1] * !![1, 0; 0, 2] * !![1, -1; 0, 1] = (!![1, 1; 0, 2] : Matrix (Fin 2) (Fin 2) (ZMod 3))) ∧
    (∀ (F : Type*) [Field F], Tor F 1 = ⊤ ∧ Bor F 1 = ⊤ ∧ ((Tor F 1).subgroupOf (Bor F 1)).Normal ∧
      Nonempty (GL (Fin 1) F ≃* Fˣ)) ∧
    (∀ n, Tor (ZMod 2) n = ⊥ ∧ ((Tor (ZMod 2) n).subgroupOf (Bor (ZMod 2) n)).Normal) := by
  refine ⟨?_, fun F _ m a d h => conj_witness F m a d h, by decide, ?_, ?_⟩
  · intro F _ m ⟨x, x0, x1⟩ hn
    obtain ⟨D, X, DT, XB, _, _, _, out⟩ := conj_witness F m 1 (Units.mk0 x x0) (by simpa using x1.symm)
    have DB : D ∈ Bor F (m+2) := DT.1
    have := hn.conj_mem ⟨D, DB⟩ (Subgroup.mem_subgroupOf.mpr DT) ⟨X, XB⟩
    exact out (Subgroup.mem_subgroupOf.mp this)
  · intro F _
    have all : ∀ g : GL (Fin 1) F, g ∈ Tor F 1 := fun g =>
      (mem_Tor g).2 fun i j h => absurd (Subsingleton.elim i j) h
    have T : Tor F 1 = ⊤ := eq_top_iff.mpr fun g _ => all g
    have B : Bor F 1 = ⊤ := eq_top_iff.mpr fun g _ => (all g).1
    refine ⟨T, B, ?_, ⟨Units.mapEquiv (uniqueRingEquiv (m := Fin 1) (A := F)).toMulEquiv⟩⟩
    have : (Tor F 1).subgroupOf (Bor F 1) = ⊤ := by
      rw [T]; exact Subgroup.top_subgroupOf _
    rw [this]; infer_instance
  · intro n
    refine ⟨torus_two n, ?_⟩
    rw [torus_two, Subgroup.bot_subgroupOf]; infer_instance

/-! ## Double cosets in GL_2 -/

section
variable {F : Type*} [Field F]

def sw : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [det_fin_two_of])

lemma mem_Bor2 (g : GL (Fin 2) F) : g ∈ Bor F 2 ↔ g.val 1 0 = 0 := by
  constructor
  · intro h; exact h (show (0 : Fin 2) < 1 by decide)
  · intro h i j (hij : j < i)
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    exact h

lemma big_cell :
    DoubleCoset.doubleCoset (sw : GL (Fin 2) F) (Bor F 2) (Bor F 2)
      = (Bor F 2 : Set (GL (Fin 2) F))ᶜ := by
  ext g
  rw [DoubleCoset.mem_doubleCoset, Set.mem_compl_iff, SetLike.mem_coe, mem_Bor2]
  constructor
  · rintro ⟨b, hb, b', hb', rfl⟩
    have hb1 : b.val 1 0 = 0 := (mem_Bor2 _).1 hb
    have hb2 : b'.val 1 0 = 0 := (mem_Bor2 _).1 hb'
    have d1 : b.val.det ≠ 0 := ((isUnit_iff_isUnit_det _).1 b.isUnit).ne_zero
    have d2 : b'.val.det ≠ 0 := ((isUnit_iff_isUnit_det _).1 b'.isUnit).ne_zero
    rw [det_fin_two, hb1, mul_zero, sub_zero] at d1
    rw [det_fin_two, hb2, mul_zero, sub_zero] at d2
    have : (b * sw * b').val 1 0 = b.val 1 1 * b'.val 0 0 := by
      change (b.val * (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) F) * b'.val) 1 0 = _
      simp [Matrix.mul_apply, Fin.sum_univ_two, hb1, hb2]
    rw [this]
    exact mul_ne_zero (right_ne_zero_of_mul d1) (left_ne_zero_of_mul d2)
  · intro hc
    have dg' : g.val.det ≠ 0 := ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
    rw [det_fin_two] at dg'
    set a := g.val 0 0 with ha
    set b := g.val 0 1 with hb
    set c := g.val 1 0 with hcc
    set d := g.val 1 1 with hd
    have e0 : b - a * d / c ≠ 0 := by
      intro h
      apply dg'
      rw [sub_eq_zero, eq_div_iff hc] at h
      rw [h, sub_self]
    let X : GL (Fin 2) F := GeneralLinearGroup.mkOfDetNeZero !![1, a / c; 0, 1]
      (by simp [det_fin_two_of])
    let Y : GL (Fin 2) F := GeneralLinearGroup.mkOfDetNeZero !![c, d; 0, b - a * d / c]
      (by rw [det_fin_two_of]; simpa using mul_ne_zero hc e0)
    refine ⟨X, (mem_Bor2 _).2 rfl, Y, (mem_Bor2 _).2 rfl, Units.ext ?_⟩
    change g.val = !![1, a / c; 0, 1] * !![0, 1; 1, 0] * !![c, d; 0, b - a * d / c]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
    · rw [div_mul_cancel₀ a hc]
    · rw [← hb]; ring
    · exact hcc.symm
    · exact hd.symm

end

lemma card_Bor2 (F : Type*) [Field F] :
    Nat.card (Bor F 2) =
      Nat.card {m : Matrix (Fin 2) (Fin 2) F // m 1 0 = 0 ∧ m.det ≠ 0} := by
  refine Nat.card_congr
    { toFun := fun g => ⟨g.1.val, (mem_Bor2 _).1 g.2,
        ((isUnit_iff_isUnit_det _).1 g.1.isUnit).ne_zero⟩
      invFun := fun m => ⟨GeneralLinearGroup.mkOfDetNeZero m.1 m.2.2, (mem_Bor2 _).2 m.2.1⟩
      left_inv := fun g => Subtype.ext (Units.ext rfl)
      right_inv := fun m => Subtype.ext rfl }

lemma bor2_two : Nat.card (Bor (ZMod 2) 2) = 2 := by
  rw [card_Bor2, Nat.card_eq_fintype_card]; decide

lemma bor2_three : Nat.card (Bor (ZMod 3) 2) = 12 := by
  rw [card_Bor2, Nat.card_eq_fintype_card]; decide +kernel

lemma card_GL2_two : Nat.card (GL (Fin 2) (ZMod 2)) = 6 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [card_GL_field, ZMod.card]; decide

lemma card_GL2_three : Nat.card (GL (Fin 2) (ZMod 3)) = 48 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [card_GL_field, ZMod.card]; decide

lemma ncard_big {F : Type*} [Field F] [Finite F] :
    (DoubleCoset.doubleCoset (sw : GL (Fin 2) F) (Bor F 2) (Bor F 2)).ncard
      = Nat.card (GL (Fin 2) F) - Nat.card (Bor F 2) := by
  rw [big_cell, Set.ncard_compl, ← Nat.card_coe_set_eq]
  rfl

/-- The right cosets `B g b'` inside the double coset `B g B` are counted by `[B : B ∩ g⁻¹Bg]`. -/
lemma right_cosets {G : Type*} [Group G] (B : Subgroup G) (g : G) :
    Nat.card (Set.range fun b' : B => (fun b : G => b * g * b') '' (B : Set G))
      = ((B.comap (MulAut.conj g).toMonoidHom).subgroupOf B).index := by
  let x : G ⧸ B := QuotientGroup.mk g⁻¹
  have stab : MulAction.stabilizer B x = (B.comap (MulAut.conj g).toMonoidHom).subgroupOf B := by
    ext b
    rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf, Subgroup.mem_comap]
    change ((b : G) • (QuotientGroup.mk g⁻¹ : G ⧸ B)) = QuotientGroup.mk g⁻¹ ↔ _
    rw [MulAction.Quotient.smul_mk, eq_comm, QuotientGroup.eq]
    simp [MulAut.conj_apply, mul_assoc]
  rw [← stab, MulAction.index_stabilizer, ← Nat.card_coe_set_eq]
  let f : G ⧸ B → Set G := fun q => {y | (QuotientGroup.mk y⁻¹ : G ⧸ B) = q}
  have inj : Function.Injective f := by
    intro p q h
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective p
    have : y⁻¹ ∈ f (QuotientGroup.mk y) := by simp [f]
    rw [h] at this
    simpa [f] using this
  have val : ∀ b' : B, f (b'⁻¹ • x) = (fun b : G => b * g * b') '' (B : Set G) := by
    intro b'
    have e : b'⁻¹ • x = QuotientGroup.mk ((b' : G)⁻¹ * g⁻¹) := rfl
    ext y
    change (QuotientGroup.mk y⁻¹ : G ⧸ B) = b'⁻¹ • x ↔ _
    rw [e, QuotientGroup.eq]
    constructor
    · intro h
      refine ⟨y * (b' : G)⁻¹ * g⁻¹, ?_, by group⟩
      have : y⁻¹⁻¹ * ((b' : G)⁻¹ * g⁻¹) = y * (b' : G)⁻¹ * g⁻¹ := by group
      rwa [this] at h
    · rintro ⟨b, hb, rfl⟩
      have : (b * g * (b' : G))⁻¹⁻¹ * ((b' : G)⁻¹ * g⁻¹) = b := by group
      rw [this]; exact hb
  have range : (Set.range fun b' : B => (fun b : G => b * g * b') '' (B : Set G))
      = f '' MulAction.orbit B x := by
    ext S
    constructor
    · rintro ⟨b', rfl⟩
      exact ⟨b'⁻¹ • x, MulAction.mem_orbit _ _, val b'⟩
    · rintro ⟨q, ⟨b, rfl⟩, rfl⟩
      refine ⟨b⁻¹, ?_⟩
      have := val b⁻¹
      rw [inv_inv] at this
      exact this.symm
  rw [range]
  exact Nat.card_image_of_injective inj _

/-- grp.linear.false-double-cosets-equal-size.witness -/
theorem doubleCosetSizes :
    Nat.card (Bor (ZMod 2) 2) = 2 ∧
    (DoubleCoset.doubleCoset (sw : GL (Fin 2) (ZMod 2)) (Bor (ZMod 2) 2) (Bor (ZMod 2) 2)).ncard = 4 ∧
    Nat.card (Bor (ZMod 3) 2) = 12 ∧
    (DoubleCoset.doubleCoset (sw : GL (Fin 2) (ZMod 3)) (Bor (ZMod 3) 2) (Bor (ZMod 3) 2)).ncard = 36 ∧
    Nat.card (GL (Fin 2) (ZMod 3)) = 48 ∧ ¬ (36 ∣ 48) ∧
    DoubleCoset.doubleCoset (1 : GL (Fin 2) (ZMod 2)) (Bor (ZMod 2) 2) (Bor (ZMod 2) 2)
      = (Bor (ZMod 2) 2 : Set _) ∧
    (∀ (G : Type*) [Group G] (B : Subgroup G) (g : G),
      Function.Injective (fun b : B => (b : G) * g) ∧
      (∀ b' : B, Set.BijOn (fun b : G => b * g * b') B ((fun b : G => b * g * b') '' (B : Set G))) ∧
      DoubleCoset.doubleCoset g B B = ⋃ b' : B, (fun b : G => b * g * b') '' (B : Set G) ∧
      Nat.card (Set.range fun b' : B => (fun b : G => b * g * b') '' (B : Set G))
        = ((B.comap (MulAut.conj g).toMonoidHom).subgroupOf B).index) := by
  refine ⟨bor2_two, ?_, bor2_three, ?_, card_GL2_three, by decide, ?_, ?_⟩
  · rw [ncard_big, card_GL2_two, bor2_two]
  · have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    rw [ncard_big, card_GL2_three, bor2_three]
  · ext g
    rw [DoubleCoset.mem_doubleCoset]
    constructor
    · rintro ⟨b, hb, b', hb', rfl⟩
      exact mul_mem (mul_mem hb (one_mem _)) hb'
    · intro hg
      exact ⟨g, hg, 1, one_mem _, by simp⟩
  · intro G _ B g
    refine ⟨fun a b h => Subtype.ext (mul_right_cancel h), fun b' => ?_, ?_, right_cosets B g⟩
    · exact Set.InjOn.bijOn_image fun a _ b _ h => mul_right_cancel (mul_right_cancel h)
    · ext y
      rw [DoubleCoset.mem_doubleCoset, Set.mem_iUnion]
      constructor
      · rintro ⟨b, hb, b', hb', rfl⟩
        exact ⟨⟨b', hb'⟩, b, hb, rfl⟩
      · rintro ⟨b', b, hb, rfl⟩
        exact ⟨b, hb, b', b'.2, rfl⟩

def u2 : GL (Fin 2) (ZMod 2) :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by rw [det_fin_two_of]; decide)

/-- grp.linear.false-double-cosets-multiply.witness -/
theorem doubleCosetsDoNotMultiply :
    let B := Bor (ZMod 2) 2
    let C := DoubleCoset.doubleCoset (sw : GL (Fin 2) (ZMod 2)) B B
    let Ce := DoubleCoset.doubleCoset (1 : GL (Fin 2) (ZMod 2)) B B
    (sw * sw : GL (Fin 2) (ZMod 2)) = 1 ∧
    sw * u2 * sw ∈ C * C ∧
    (sw * u2 * sw : GL (Fin 2) (ZMod 2)).val = !![1, 0; 1, 1] ∧
    sw * u2 * sw ∉ B ∧
    C * C = Set.univ ∧ Nat.card (GL (Fin 2) (ZMod 2)) = 6 ∧
    Ce = (B : Set _) ∧ Nat.card B = 2 ∧
    C * C ≠ Ce ∧
    C * C = Ce ∪ C ∧
    (∀ g : GL (Fin 2) (ZMod 2), (∀ b, b ∈ B ↔ g * b * g⁻¹ ∈ B) → g ∈ B) ∧
    (sw : GL (Fin 2) (ZMod 2)) ∉ B := by
  intro B C Ce
  have memC : ∀ g, g ∈ C ↔ g ∉ B := fun g => by
    change g ∈ DoubleCoset.doubleCoset _ _ _ ↔ _
    rw [big_cell]; rfl
  have swB : (sw : GL (Fin 2) (ZMod 2)) ∉ B := by
    rw [mem_Bor2]; decide
  have uB : u2 ∈ B := (mem_Bor2 _).2 rfl
  have s2 : (sw * sw : GL (Fin 2) (ZMod 2)) = 1 := by decide
  have val : (sw * u2 * sw : GL (Fin 2) (ZMod 2)).val = !![1, 0; 1, 1] := by decide
  have out : sw * u2 * sw ∉ B := by
    rw [mem_Bor2, val]; decide
  have mem : sw * u2 * sw ∈ C * C := by
    refine Set.mul_mem_mul ((memC _).2 fun h => swB ?_) ((memC _).2 swB)
    have := mul_mem h (inv_mem uB)
    rwa [mul_inv_cancel_right] at this
  have pairs : ∀ x : GL (Fin 2) (ZMod 2), x.val 1 0 ≠ 0 →
      ∃ y z : GL (Fin 2) (ZMod 2), y.val 1 0 ≠ 0 ∧ z.val 1 0 ≠ 0 ∧ y * z = x := by decide
  have univ : C * C = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    by_cases hx : x ∈ B
    · have : sw * (sw * x) = x := by rw [← mul_assoc, s2, one_mul]
      rw [← this]
      refine Set.mul_mem_mul ((memC _).2 swB) ((memC _).2 fun h => swB ?_)
      have := mul_mem h (inv_mem hx)
      rwa [mul_inv_cancel_right] at this
    · obtain ⟨y, z, hy, hz, e⟩ := pairs x (fun h => hx ((mem_Bor2 _).2 h))
      rw [← e]
      exact Set.mul_mem_mul ((memC _).2 fun h => hy ((mem_Bor2 _).1 h))
        ((memC _).2 fun h => hz ((mem_Bor2 _).1 h))
  have ce : Ce = (B : Set _) := doubleCosetSizes.{0}.2.2.2.2.2.2.1
  refine ⟨s2, mem, val, out, univ, card_GL2_two, ce, bor2_two, ?_, ?_, ?_, swB⟩
  · intro h
    rw [h, ce] at mem
    exact out mem
  · rw [univ, ce]
    ext x
    simp only [Set.mem_univ, Set.mem_union, SetLike.mem_coe, memC, true_iff]
    exact em _
  · have nb : ∀ g : GL (Fin 2) (ZMod 2),
        (∀ b : GL (Fin 2) (ZMod 2), b.val 1 0 = 0 ↔ (g * b * g⁻¹).val 1 0 = 0) → g.val 1 0 = 0 := by
      decide
    intro g h
    exact (mem_Bor2 _).2 (nb g fun b => by rw [← mem_Bor2, ← mem_Bor2]; exact h b)

/-! ## The Euclidean group of the plane -/

section
open Arche.Lessons.CertFour.LinEuclidean
open Shared FollowBasis Decomposition

lemma rot_pi (x : Plane) : (RulesMatrices.rot Real.pi).1 x = -x := by
  change act (Rot Real.pi) x = -x
  apply plane_ext <;> simp [act_zero_coord, act_one_coord, Rot]

/-- grp.linear.false-euclidean-group-is-a-direct-product.witness -/
theorem euclideanNotDirect :
    let ρ := RulesMatrices.rot Real.pi
    ρ.1 * tp e₁ = tp (-e₁) * ρ.1 ∧
    (tp e₁ * ρ.1) 0 = e₁ ∧ (ρ.1 * tp e₁) 0 = -e₁ ∧
    ρ.1 * tp e₁ ≠ tp e₁ * ρ.1 ∧
    (∀ (a b : Plane) (s r : orth),
      (tp a * s.1) * (tp b * r.1) = tp (a + s.1 b) * (s.1 * r.1)) ∧
    (tp 0 * ρ.1) * (tp e₁ * 1) ≠ tp (0 + e₁) * (ρ.1 * 1) ∧
    T.Normal ∧ ¬ O.Normal ∧ T ⊓ O = ⊥ ∧ (∀ g : euclid, ∃ n ∈ T, ∃ s ∈ O, g = n * s) ∧
    ¬ (T.Normal ∧ O.Normal ∧ (∀ g : euclid, ∃ n ∈ T, ∃ s ∈ O, g = n * s) ∧ T ⊓ O = ⊥) := by
  intro ρ
  have e0 : e₁ ≠ 0 := by
    intro h
    have := congrArg (fun v : Plane => v 0) h
    simp [e₁] at this
  have ne : -e₁ ≠ e₁ := by
    intro h
    have := congrArg (fun v : Plane => v 0) h
    simp [e₁] at this
    norm_num at this
  have conj : ρ.1 * tp e₁ = tp (-e₁) * ρ.1 := by
    rw [Conjugation.past ρ.2, rot_pi]
  have v1 : (tp e₁ * ρ.1) 0 = e₁ := by
    change ρ.1 0 + e₁ = e₁
    rw [rot_pi]; simp
  have v2 : (ρ.1 * tp e₁) 0 = -e₁ := by
    change ρ.1 (0 + e₁) = -e₁
    rw [rot_pi, zero_add]
  have nc : ρ.1 * tp e₁ ≠ tp e₁ * ρ.1 := fun h => by
    rw [h, v1] at v2; exact ne v2.symm
  have law : ∀ (a b : Plane) (s r : orth),
      (tp a * s.1) * (tp b * r.1) = tp (a + s.1 b) * (s.1 * r.1) := by
    intro a b s r
    calc _ = tp a * (s.1 * tp b) * r.1 := by simp only [mul_assoc]
      _ = _ := by rw [Conjugation.past s.2, ← tp_mul]; simp only [mul_assoc]
  have nh : (tp 0 * ρ.1) * (tp e₁ * 1) ≠ tp (0 + e₁) * (ρ.1 * 1) := by
    rw [tp_zero, one_mul, mul_one, mul_one, zero_add]; exact nc
  have nO : ¬ O.Normal := by
    intro h
    let r' : euclid := ⟨ρ.1, orth_le ρ.2⟩
    let t' : euclid := ⟨tp e₁, transl_le (tp_mem _)⟩
    have hr : r' ∈ O := ρ.2
    have := h.conj_mem r' hr t'
    have z : (tp e₁ * ρ.1 * (tp e₁)⁻¹) 0 = 0 := (show tp e₁ * ρ.1 * (tp e₁)⁻¹ ∈ orth from this).2
    have c : tp e₁ * ρ.1 * (tp e₁)⁻¹ = tp e₁ * tp e₁ * ρ.1 := by
      rw [tp_inv, mul_assoc, Conjugation.past ρ.2, rot_pi, neg_neg, ← mul_assoc]
    rw [c, tp_mul] at z
    change ρ.1 0 + (e₁ + e₁) = 0 at z
    rw [rot_pi, neg_zero, zero_add] at z
    have := congrArg (fun v : Plane => v 0) z
    simp [e₁] at this
  exact ⟨conj, v1, v2, nc, law, nh, Conjugation.normal, nO, T_inf_O, T_mul_O, fun h => nO h.2.1⟩

end

/-! ## Even orthogonal groups -/

section
open Arche.Lessons.Linear.OrthogonalSplit
open Arche.Lessons.CertFour.LinEuclidean
open Shared

/-- grp.linear.false-even-orthogonal-groups-split.witness -/
theorem evenOrthogonal :
    (minusId 2).val = Rot Real.pi ∧ (minusId 2).val.det = 1 ∧ minusId 2 ≠ 1 ∧
    minusId 2 ∈ rotations 2 ⊓ Subgroup.center (orthogonalGroup (Fin 2) ℝ) ∧
    (∀ A : orthogonalGroup (Fin 2) ℝ,
      A ∈ Subgroup.center (orthogonalGroup (Fin 2) ℝ) ↔ A.val = 1 ∨ A.val = -1) ∧
    (∃ R : orthogonalGroup (Fin 2) ℝ, R.val = Ref 0 ∧ R.val.det = -1 ∧
      ∀ B ∈ rotations 2, ∀ C ∈ Subgroup.center (orthogonalGroup (Fin 2) ℝ), R ≠ B * C) ∧
    Ref 0 * Rot (Real.pi / 2) * Ref 0 = Rot (-(Real.pi / 2)) ∧
    Rot (-(Real.pi / 2)) ≠ Rot (Real.pi / 2) ∧
    (¬ ∀ A B : orthogonalGroup (Fin 2) ℝ, A * B = B * A) ∧
    (∀ A B : specialOrthogonalGroup (Fin 2) ℝ, A * B = B * A) ∧
    IsEmpty (orthogonalGroup (Fin 2) ℝ ≃*
      (specialOrthogonalGroup (Fin 2) ℝ × Multiplicative (ZMod 2))) ∧
    (∀ n : ℕ, 1 ≤ n → Even n → IsEmpty (orthogonalGroup (Fin n) ℝ ≃*
      (specialOrthogonalGroup (Fin n) ℝ × Multiplicative (ZMod 2)))) ∧
    (∀ (n : ℕ), ∀ B ∈ specialOrthogonalGroup (Fin n) ℝ, B.det = 1 ∧ (-B).det = (-1) ^ n) ∧
    (∀ n : ℕ, 1 ≤ n → Odd n → ∀ A : orthogonalGroup (Fin n) ℝ,
      ∃ B ∈ rotations n, A = B ∨ A.val = -B.val) ∧
    (∀ n : ℕ, Even n → ∀ A : orthogonalGroup (Fin n) ℝ, A.val.det = -1 →
      ∀ B ∈ specialOrthogonalGroup (Fin n) ℝ, A.val ≠ B ∧ A.val ≠ -B) ∧
    ¬ (∀ n : ℕ, 1 ≤ n → (rotations n).Normal ∧
      (Subgroup.center (orthogonalGroup (Fin n) ℝ)).Normal ∧
      rotations n ⊓ Subgroup.center (orthogonalGroup (Fin n) ℝ) = ⊥ ∧
      ∀ A : orthogonalGroup (Fin n) ℝ, ∃ B ∈ rotations n,
        ∃ C ∈ Subgroup.center (orthogonalGroup (Fin n) ℝ), A = B * C) := by
  have h2 : (1 : ℕ) ≤ 2 := by norm_num
  have ev : Even 2 := by decide
  have mv : (minusId 2).val = -1 := rfl
  have rp : (minusId 2).val = Rot Real.pi := by
    rw [mv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Rot]
  have mdet : (minusId 2).val.det = 1 := by rw [mv, det_neg]; simp
  have cen : ∀ A : orthogonalGroup (Fin 2) ℝ,
      A ∈ Subgroup.center (orthogonalGroup (Fin 2) ℝ) ↔ A.val = 1 ∨ A.val = -1 :=
    fun A => (orthogonalSplit h2).1 A
  have mem : minusId 2 ∈ rotations 2 ⊓ Subgroup.center (orthogonalGroup (Fin 2) ℝ) :=
    ⟨even_sign ev, (cen _).mpr (Or.inr mv)⟩
  have refmem : Ref 0 ∈ orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff, FollowBasis.ref_transpose]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ref, mul_apply, Fin.sum_univ_two]
  have refdet : (Ref 0).det = -1 := FollowBasis.det_ref 0
  have prod : ∀ B ∈ rotations 2, ∀ C ∈ Subgroup.center (orthogonalGroup (Fin 2) ℝ),
      (⟨Ref 0, refmem⟩ : orthogonalGroup (Fin 2) ℝ) ≠ B * C := by
    intro B hB C hC h
    have CR : C ∈ rotations 2 := by
      rw [mem_rotations, mem_specialOrthogonalGroup_iff]
      refine ⟨C.2, ?_⟩
      rcases (cen C).mp hC with e | e <;> rw [e]
      · simp
      · rw [det_neg]; simp
    have := (mem_rotations _).mp ((rotations 2).mul_mem hB CR)
    rw [← h, mem_specialOrthogonalGroup_iff] at this
    have d := this.2
    change (Ref 0).det = 1 at d
    rw [refdet] at d
    norm_num at d
  have r3 : Ref 0 * Rot (Real.pi / 2) * Ref 0 = Rot (-(Real.pi / 2)) :=
    RulesMatrices.r3_zero _
  have rne : Rot (-(Real.pi / 2)) ≠ Rot (Real.pi / 2) := by
    intro h
    have := congrFun (congrFun h 1) 0
    simp [Rot] at this
    norm_num at this
  have nab : ¬ ∀ A B : orthogonalGroup (Fin 2) ℝ, A * B = B * A := by
    obtain ⟨R, S, _, _, h⟩ := plane_noncommuting
    exact fun c => h (c R S)
  have iso : ∀ n : ℕ, 1 ≤ n → Even n → IsEmpty (orthogonalGroup (Fin n) ℝ ≃*
      (specialOrthogonalGroup (Fin n) ℝ × Multiplicative (ZMod 2))) :=
    fun n hn he => noIso hn he
  refine ⟨rp, mdet, minus_ne h2, mem, cen, ⟨⟨Ref 0, refmem⟩, rfl, refdet, prod⟩, r3, rne, nab,
    plane_comm, iso 2 h2 ev, iso, ?_, ?_, ?_, ?_⟩
  · intro n B hB
    have d := (mem_specialOrthogonalGroup_iff.mp hB).2
    refine ⟨d, ?_⟩
    rw [det_neg, d, mul_one, Fintype.card_fin]
  · intro n hn ho A
    obtain ⟨B, hB, C, hC, e⟩ := (odd_split hn ho).2.2.2 A
    rcases ((orthogonalSplit hn).1 C).mp hC with h | h
    · have : C = 1 := Subtype.ext h
      exact ⟨B, hB, Or.inl (by rw [e, this, mul_one])⟩
    · refine ⟨B, hB, Or.inr ?_⟩
      rw [e]
      change B.val * C.val = -B.val
      rw [h, mul_neg, mul_one]
  · intro n he A hA B hB
    have d := (mem_specialOrthogonalGroup_iff.mp hB).2
    constructor
    · intro h; rw [h, d] at hA; norm_num at hA
    · intro h
      rw [h, det_neg, d, mul_one, Fintype.card_fin, he.neg_one_pow] at hA
      norm_num at hA
  · intro h
    have := (h 2 h2).2.2.1
    rw [this, Subgroup.mem_bot] at mem
    exact minus_ne h2 mem

end

end Arche.Lessons.Sol.L4.B7
