import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.NormalComplement

/-!
Certificates for the drills of `library/drills/dev.grp.products.direct.normal-complement.yaml`.

`S₃` is `Equiv.Perm (Fin 3)`, with the things `0, 1, 2` in place of `1, 2, 3`, and its products are
read from right to left. The quaternion group is `QuaternionGroup 2`, where `i = a 1`, `-1 = a 2`
and `j = xa 0`. The symmetries of the hexagon and of the square are `DihedralGroup 6` and
`DihedralGroup 4`, with the rotations `r k` and the reflections `sr k`. The residues modulo `n` and
the integers, under addition, are `Multiplicative (ZMod n)` and `Multiplicative ℤ` where a
multiplicative group is needed.
-/

/-- The group of the permutations of three things. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

/-- The quaternion group. -/
abbrev Q8 : Type := QuaternionGroup 2

/-- The map respects multiplication. -/
def Respects {G K : Type*} [Group G] [Group K] (f : G → K) : Prop := ∀ x y, f (x * y) = f x * f y

section General

variable {G : Type*} [Group G]

/-- The map `(h, k) ↦ h k` from the group of pairs `H × K` to the large group. -/
def mulMap (H K : Subgroup G) : H × K → G := fun p => p.1 * p.2

/-- Every element of `H` commutes with every element of `K`. -/
def Commuting (H K : Subgroup G) : Prop := ∀ h ∈ H, ∀ k ∈ K, h * k = k * h

/-- `(h, k) ↦ h k` respects multiplication exactly when the two subgroups commute. -/
theorem respects_iff (H K : Subgroup G) : Respects (mulMap H K) ↔ Commuting H K := by
  constructor
  · intro r h hh k hk
    have := r (1, ⟨k, hk⟩) (⟨h, hh⟩, 1)
    simpa [mulMap] using this
  · rintro c ⟨⟨h, hh⟩, ⟨k, hk⟩⟩ ⟨⟨h', hh'⟩, ⟨k', hk'⟩⟩
    change h * h' * (k * k') = h * k * (h' * k')
    rw [mul_assoc, ← mul_assoc h', c h' hh' k hk, mul_assoc, mul_assoc]

/-- `(h, k) ↦ h k` reaches no element twice exactly when only the identity is in both. -/
theorem injective_iff (H K : Subgroup G) : Function.Injective (mulMap H K) ↔ H ⊓ K = ⊥ := by
  refine ⟨fun h => ?_, fun h => Subgroup.mul_injective_of_disjoint (disjoint_iff.2 h)⟩
  rw [eq_bot_iff]
  rintro x ⟨hH, hK⟩
  have e : mulMap H K (⟨x, hH⟩, 1) = mulMap H K (1, ⟨x, hK⟩) := by simp [mulMap]
  exact congrArg (fun p => (p.1 : G)) (h e)

/-- Two subgroups meet only in the identity if every common element is the identity. -/
theorem inf_eq_bot {H K : Subgroup G} (h : ∀ x, x ∈ H → x ∈ K → x = 1) : H ⊓ K = ⊥ :=
  eq_bot_iff.2 fun x hx => Subgroup.mem_bot.2 (h x hx.1 hx.2)

/-- The commutator of `h` and `k` is the identity exactly when they commute. -/
theorem commutator_iff (h k : G) : h * k * h⁻¹ * k⁻¹ = 1 ↔ h * k = k * h := by
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]

/-- The commutator lies in both of two normal subgroups. -/
theorem commutator_mem {H K : Subgroup G} (hH : H.Normal) (hK : K.Normal) {h k : G}
    (hh : h ∈ H) (hk : k ∈ K) :
    (h * k * h⁻¹ * k⁻¹ = h * (k * h⁻¹ * k⁻¹) ∧ k * h⁻¹ * k⁻¹ ∈ H ∧ h * k * h⁻¹ * k⁻¹ ∈ H) ∧
    (h * k * h⁻¹ ∈ K ∧ h * k * h⁻¹ * k⁻¹ ∈ K) := by
  have a := hH.conj_mem _ (H.inv_mem hh) k
  have b := hK.conj_mem _ hk h
  have e : h * k * h⁻¹ * k⁻¹ = h * (k * h⁻¹ * k⁻¹) := by simp only [mul_assoc]
  exact ⟨⟨e, a, e ▸ H.mul_mem hh a⟩, b, K.mul_mem b (K.inv_mem hk)⟩

/-- Two normal subgroups with only the identity in common commute. -/
theorem commuting_of_normal {H K : Subgroup G} (hH : H.Normal) (hK : K.Normal)
    (d : H ⊓ K = ⊥) : Commuting H K := fun h hh k hk => by
  have m := commutator_mem hH hK hh hk
  have : h * k * h⁻¹ * k⁻¹ ∈ H ⊓ K := ⟨m.1.2.2, m.2.2⟩
  rw [d, Subgroup.mem_bot] at this
  exact (commutator_iff h k).1 this

/-- Two normal subgroups with `H K = G` and only the identity in common give an isomorphism. -/
noncomputable def fromInside {H K : Subgroup G} (hH : H.Normal) (hK : K.Normal) (d : H ⊓ K = ⊥)
    (s : Function.Surjective (mulMap H K)) : H × K ≃* G :=
  MulEquiv.ofBijective
    (MonoidHom.mk' (mulMap H K) ((respects_iff H K).2 (commuting_of_normal hH hK d)))
    ⟨(injective_iff H K).2 d, s⟩

end General

/-! ### Subgroups of the small groups -/

/-- `{1, -1, i, -i}` in the quaternion group. -/
def withI : Subgroup Q8 where
  carrier := {x | x = 1 ∨ x = .a 2 ∨ x = .a 1 ∨ x = .a 3}
  one_mem' := by decide
  mul_mem' {x y} := by revert x y; decide
  inv_mem' {x} := by revert x; decide

/-- `{1, -1, j, -j}` in the quaternion group. -/
def withJ : Subgroup Q8 where
  carrier := {x | x = 1 ∨ x = .a 2 ∨ x = .xa 0 ∨ x = .xa 2}
  one_mem' := by decide
  mul_mem' {x y} := by revert x y; decide
  inv_mem' {x} := by revert x; decide

/-- `{1, -1}` in the quaternion group. -/
def signs : Subgroup Q8 where
  carrier := {x | x = 1 ∨ x = .a 2}
  one_mem' := by decide
  mul_mem' {x y} := by revert x y; decide
  inv_mem' {x} := by revert x; decide

/-- `{e, (0 1)}` in `S₃`. -/
def oneSwap : Subgroup S3 where
  carrier := {x | x = 1 ∨ x = Equiv.swap 0 1}
  one_mem' := by decide
  mul_mem' {x y} := by revert x y; decide
  inv_mem' {x} := by revert x; decide

instance : DecidablePred (· ∈ withI) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = .a 2 ∨ x = .a 1 ∨ x = .a 3))
instance : DecidablePred (· ∈ withJ) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = .a 2 ∨ x = .xa 0 ∨ x = .xa 2))
instance : DecidablePred (· ∈ signs) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = .a 2))
instance : DecidablePred (· ∈ oneSwap) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = Equiv.swap 0 1))

/-- In `QuaternionGroup 2` the elements `i = a 1`, `j = xa 0` and `-1 = a 2` satisfy
`i² = j² = -1`, `(-1)² = 1`, `-1 ≠ 1` and `i j = -(j i)`; `-i = a 3` and `-j = xa 2`; and `-1`
commutes with everything. -/
theorem quaternion_names :
    (.a 1 * .a 1 : Q8) = .a 2 ∧ (.xa 0 * .xa 0 : Q8) = .a 2 ∧ (.a 2 * .a 2 : Q8) = 1 ∧
    (.a 2 : Q8) ≠ 1 ∧ (.a 1 * .xa 0 : Q8) = .a 2 * (.xa 0 * .a 1) ∧
    (.a 2 * .a 1 : Q8) = .a 3 ∧ (.a 2 * .xa 0 : Q8) = .xa 2 ∧
    (∀ x : Q8, .a 2 * x = x * .a 2) := by decide

/-- `multiply-the-pairs`: the map `(h, k) ↦ h k` is a homomorphism for the first, the third and the
fifth pair of subgroups, and not for the second and the fourth. For every group and all subgroups
it is a homomorphism exactly when every element of `H` commutes with every element of `K`, and it
reaches some element twice exactly when more than the identity is in both, which is so in all three
keyed lines. The even permutations are the powers of one of them, and `-1` commutes with every
quaternion. -/
theorem multiply_the_pairs :
    Respects (mulMap (alternatingGroup (Fin 3)) (alternatingGroup (Fin 3))) ∧
    ¬ Respects (mulMap (alternatingGroup (Fin 3)) oneSwap) ∧
    Respects (mulMap (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)))
      (Subgroup.zpowers (Multiplicative.ofAdd (3 : ℤ)))) ∧
    ¬ Respects (mulMap (⊤ : Subgroup S3) ⊤) ∧
    Respects (mulMap withI signs) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      (Respects (mulMap H K) ↔ ∀ h ∈ H, ∀ k ∈ K, h * k = k * h) ∧
      (Function.Injective (mulMap H K) ↔ H ⊓ K = ⊥)) ∧
    ((alternatingGroup (Fin 3)) ⊓ (alternatingGroup (Fin 3)) ≠ ⊥ ∧
      Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)) ⊓
        Subgroup.zpowers (Multiplicative.ofAdd (3 : ℤ)) ≠ ⊥ ∧
      withI ⊓ signs ≠ ⊥) ∧
    (∃ c ∈ alternatingGroup (Fin 3), ∀ x ∈ alternatingGroup (Fin 3), x = 1 ∨ x = c ∨ x = c ^ 2) ∧
    (∀ x : Q8, .a 2 * x = x * .a 2) ∧
    (∀ n x : ℤ, Multiplicative.ofAdd x ∈ Subgroup.zpowers (Multiplicative.ofAdd n) ↔ n ∣ x) := by
  have mem : ∀ n x : ℤ,
      Multiplicative.ofAdd x ∈ Subgroup.zpowers (Multiplicative.ofAdd n) ↔ n ∣ x := by
    intro n x
    rw [Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨k, hk⟩
      have : k * n = x := by simpa using congrArg Multiplicative.toAdd hk
      exact ⟨k, by rw [← this, mul_comm]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by rw [← ofAdd_zsmul, smul_eq_mul, mul_comm]⟩
  have ne : ∀ {G : Type} [Group G] (H : Subgroup G) (x : G), x ∈ H → x ≠ 1 → H ≠ ⊥ :=
    fun H x hx h1 h => h1 (by rwa [h, Subgroup.mem_bot] at hx)
  refine ⟨(respects_iff _ _).2 ?_, fun h => ?_, (respects_iff _ _).2 fun _ _ _ _ => mul_comm _ _,
    fun h => ?_, (respects_iff _ _).2 ?_, fun G _ H K => ⟨respects_iff H K, injective_iff H K⟩,
    ⟨?_, ?_, ?_⟩, ?_, by decide, mem⟩
  · unfold Commuting; simp only [Equiv.Perm.mem_alternatingGroup]; decide
  · have := (respects_iff _ _).1 h
    unfold Commuting at this
    simp only [Equiv.Perm.mem_alternatingGroup] at this
    revert this; decide
  · have := (respects_iff _ _).1 h
    exact absurd (this (Equiv.swap 0 1) trivial (Equiv.swap 0 2) trivial) (by decide)
  · unfold Commuting; decide
  · refine ne _ (Equiv.swap 0 1 * Equiv.swap 1 2) ?_ (by decide)
    rw [Subgroup.mem_inf, Equiv.Perm.mem_alternatingGroup]; decide
  · refine ne _ (Multiplicative.ofAdd 6) ?_ (by decide)
    rw [Subgroup.mem_inf, mem, mem]; decide
  · exact ne _ (.a 2) (Subgroup.mem_inf.2 ⟨by decide, by decide⟩) (by decide)
  · refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, ?_, ?_⟩ <;>
      simp only [Equiv.Perm.mem_alternatingGroup] <;> decide

theorem withI_normal : withI.Normal := ⟨by decide⟩

theorem withJ_normal : withJ.Normal := ⟨by decide⟩

/-- `normal-is-not-enough`: for all normal subgroups `H`, `K` of every group the first three lines
are right, so the commutator `c` lies in both, and the last line follows from `c = e`. The line
`c = e` does not follow: in the quaternion group `{1, -1, i, -i}` and `{1, -1, j, -j}` are normal
and `i j i⁻¹ j⁻¹ = -1`. If only the identity is in both, it does follow. -/
theorem normal_is_not_enough :
    (∀ (G : Type*) [Group G] (H K : Subgroup G), H.Normal → K.Normal → ∀ h ∈ H, ∀ k ∈ K,
      (h * k * h⁻¹ * k⁻¹ = h * (k * h⁻¹ * k⁻¹) ∧ k * h⁻¹ * k⁻¹ ∈ H ∧ h * k * h⁻¹ * k⁻¹ ∈ H) ∧
      (h * k * h⁻¹ ∈ K ∧ h * k * h⁻¹ * k⁻¹ ∈ K) ∧
      (h * k * h⁻¹ * k⁻¹ = 1 → h * k = k * h) ∧
      (H ⊓ K = ⊥ → h * k * h⁻¹ * k⁻¹ = 1)) ∧
    (withI.Normal ∧ withJ.Normal ∧ .a 1 ∈ withI ∧ .xa 0 ∈ withJ ∧
      (.a 1 * .xa 0 * (.a 1)⁻¹ * (.xa 0)⁻¹ : Q8) = .a 2 ∧ (.a 2 : Q8) ≠ 1 ∧
      (.a 1 * .xa 0 : Q8) ≠ .xa 0 * .a 1) := by
  refine ⟨fun G _ H K hH hK h hh k hk => ?_, withI_normal, withJ_normal, by decide, by decide,
    by decide, by decide, by decide⟩
  have m := commutator_mem hH hK hh hk
  exact ⟨m.1, m.2, (commutator_iff h k).1,
    fun d => (commutator_iff h k).2 (commuting_of_normal hH hK d h hh k hk)⟩

/-- Two subgroups whose numbers of elements have no common divisor except `1` have only the
identity in common. -/
theorem inf_of_coprime {G : Type*} [Group G] (H K : Subgroup G)
    (c : (Nat.card H).Coprime (Nat.card K)) : H ⊓ K = ⊥ :=
  Subgroup.card_eq_one.1 (Nat.eq_one_of_dvd_coprimes c (Subgroup.card_dvd_of_le inf_le_left)
    (Subgroup.card_dvd_of_le inf_le_right))

/-- Two different subgroups with `p` elements each, `p` a prime, have only the identity in
common. -/
theorem inf_of_prime {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (H K : Subgroup G)
    (hH : Nat.card H = p) (hK : Nat.card K = p) (ne : H ≠ K) : H ⊓ K = ⊥ := by
  have fH : Finite H := Nat.finite_of_card_ne_zero (hH ▸ hp.ne_zero)
  have fK : Finite K := Nat.finite_of_card_ne_zero (hK ▸ hp.ne_zero)
  have d : Nat.card (H ⊓ K : Subgroup G) ∣ p := hH ▸ Subgroup.card_dvd_of_le inf_le_left
  rcases (Nat.dvd_prime hp).1 d with e | e
  · exact Subgroup.card_eq_one.1 e
  · refine absurd ?_ ne
    have a : H ⊓ K = H := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hH, e])
    have b : H ⊓ K = K := Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hK, e])
    exact a.symm.trans b

/-- `sure-to-commute`: let `H`, `K` be normal subgroups of any group, finite or not. If they have
`4` and `9` elements, or `5` elements each and are different, then only the identity is in both and
every element of `H` commutes with every element of `K`. The two other conditions do not make sure
of it: in the quaternion group `{1, -1, i, -i}` and `{1, -1, j, -j}` are normal, different, abelian,
have four elements each, and every element is a product `h k`, but `i j ≠ j i`. -/
theorem sure_to_commute :
    (∀ (G : Type*) [Group G] (H K : Subgroup G), H.Normal → K.Normal →
      (H ⊓ K = ⊥ → Commuting H K) ∧
      (Nat.card H = 4 → Nat.card K = 9 → H ⊓ K = ⊥ ∧ Commuting H K) ∧
      (Nat.card H = 5 → Nat.card K = 5 → H ≠ K → H ⊓ K = ⊥ ∧ Commuting H K)) ∧
    (withI.Normal ∧ withJ.Normal ∧ withI ≠ withJ ∧
      Nat.card withI = 4 ∧ Nat.card withJ = 4 ∧
      Commuting withI withI ∧ Commuting withJ withJ ∧
      (∀ g : Q8, ∃ h ∈ withI, ∃ k ∈ withJ, g = h * k) ∧
      (.a 1 * .xa 0 : Q8) = .a 2 * (.xa 0 * .a 1) ∧
      ¬ Commuting withI withJ) := by
  refine ⟨fun G _ H K hH hK => ⟨commuting_of_normal hH hK, fun h4 h9 => ?_, fun h5 h5' ne => ?_⟩,
    withI_normal, withJ_normal, fun h => ?_, ?_, ?_, ?_, ?_, by decide, by decide, ?_⟩
  · have d := inf_of_coprime H K (by rw [h4, h9]; decide)
    exact ⟨d, commuting_of_normal hH hK d⟩
  · have d := inf_of_prime Nat.prime_five H K h5 h5' ne
    exact ⟨d, commuting_of_normal hH hK d⟩
  · have : (.a 1 : Q8) ∈ withJ := h ▸ (by decide : (.a 1 : Q8) ∈ withI)
    revert this; decide
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_eq_fintype_card]; decide
  · unfold Commuting; decide
  · unfold Commuting; decide
  · unfold Commuting; decide

/-! ### The determinant -/

open Matrix

/-- The invertible `2 × 2` matrices with real entries. -/
abbrev GL2 : Type := GL (Fin 2) ℝ

/-- The matrix with `a` and `1` on the diagonal and `0` elsewhere, for `a ≠ 0`. -/
def corner : ℝˣ →* GL2 where
  toFun a := ⟨!![(a : ℝ), 0; 0, 1], !![((a⁻¹ : ℝˣ) : ℝ), 0; 0, 1],
    by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The subgroup `N` of the matrices with `a ≠ 0` and `1` on the diagonal and `0` elsewhere. -/
def cornerGroup : Subgroup GL2 := corner.range

/-- The map `f` that sends `A` to the matrix in `N` with `a = det A`. -/
def keepDet : GL2 →* cornerGroup := corner.rangeRestrict.comp Matrix.GeneralLinearGroup.det

theorem det_corner (a : ℝˣ) : Matrix.GeneralLinearGroup.det (corner a) = a := by
  ext; simp [corner]

/-- The matrix `(1 1; 0 1)`. -/
def shear : GL2 := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
  by simp [Matrix.one_fin_two],
  by simp [Matrix.one_fin_two]⟩

/-- `keep-the-determinant`: `N` consists of the matrices `(a 0; 0 1)` with `a ≠ 0`, and `f`, which
sends `A` to the one with `a = det A`, is a homomorphism to `N` that leaves every element of `N` in
place. Its kernel `K` consists of the matrices with determinant `1`. The kernel is normal, only the
identity matrix lies in both, and `A = f(A) · f(A)⁻¹A` with the second factor in `K`. But `N` is not
normal and does not commute with `K`; the matrix `(1 1; 0 1)` shows both. So `(n, k) ↦ n k` is not
a homomorphism from `N × K`. -/
theorem keep_the_determinant :
    (∀ A : GL2, A ∈ cornerGroup ↔
      ∃ a : ℝ, a ≠ 0 ∧ (A : Matrix (Fin 2) (Fin 2) ℝ) = !![a, 0; 0, 1]) ∧
    (∀ A : GL2, ((keepDet A : GL2) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(A : Matrix (Fin 2) (Fin 2) ℝ).det, 0; 0, 1]) ∧
    (∀ n : cornerGroup, keepDet n = n) ∧
    (∀ A : GL2, A ∈ keepDet.ker ↔ (A : Matrix (Fin 2) (Fin 2) ℝ).det = 1) ∧
    keepDet.ker.Normal ∧
    cornerGroup ⊓ keepDet.ker = ⊥ ∧
    (∀ A : GL2, ∃ n ∈ cornerGroup, ∃ k ∈ keepDet.ker, A = n * k) ∧
    (∀ A : GL2, A = (keepDet A : GL2) * ((keepDet A : GL2)⁻¹ * A) ∧
      (keepDet A : GL2)⁻¹ * A ∈ keepDet.ker) ∧
    ¬ cornerGroup.Normal ∧
    (∃ n ∈ cornerGroup, shear * n * shear⁻¹ ∉ cornerGroup) ∧
    (shear ∈ keepDet.ker ∧ (shear : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 1; 0, 1] ∧
      ∃ n ∈ cornerGroup, n * shear ≠ shear * n) ∧
    ¬ Respects (mulMap cornerGroup keepDet.ker) := by
  have two : (2 : ℝ) ≠ 0 := two_ne_zero
  have mem : ∀ A : GL2, A ∈ cornerGroup ↔
      ∃ a : ℝ, a ≠ 0 ∧ (A : Matrix (Fin 2) (Fin 2) ℝ) = !![a, 0; 0, 1] := by
    intro A
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a, a.ne_zero, rfl⟩
    · rintro ⟨a, ha, h⟩; exact ⟨Units.mk0 a ha, Units.ext h.symm⟩
  have fix : ∀ n : cornerGroup, keepDet n = n := by
    rintro ⟨_, a, rfl⟩
    refine Subtype.ext ?_
    change corner (Matrix.GeneralLinearGroup.det (corner a)) = corner a
    rw [det_corner]
  have inj : Function.Injective corner := fun a b h => by rw [← det_corner a, h, det_corner]
  have ker : ∀ A : GL2, A ∈ keepDet.ker ↔ (A : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    intro A
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    change corner (Matrix.GeneralLinearGroup.det A) = 1 ↔ _
    rw [← map_one corner, inj.eq_iff, Units.ext_iff]
    rfl
  have fac : ∀ A : GL2, A = (keepDet A : GL2) * ((keepDet A : GL2)⁻¹ * A) ∧
      (keepDet A : GL2)⁻¹ * A ∈ keepDet.ker := fun A => by
    refine ⟨by simp, ?_⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, fix, inv_mul_cancel]
  have sh : shear ∈ keepDet.ker := (ker _).2 (by simp [shear])
  have m2 : corner (Units.mk0 2 two) ∈ cornerGroup := ⟨_, rfl⟩
  have nc : corner (Units.mk0 2 two) * shear ≠ shear * corner (Units.mk0 2 two) := by
    intro h
    have := congrArg (fun A : GL2 => (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h
    simp [corner, shear, Matrix.mul_apply, Fin.sum_univ_two] at this
  have nn : shear * corner (Units.mk0 2 two) * shear⁻¹ ∉ cornerGroup := by
    rw [mem]
    rintro ⟨a, -, h⟩
    have h' := congrArg (· * (shear : Matrix (Fin 2) (Fin 2) ℝ)) h
    rw [← Units.val_mul, inv_mul_cancel_right] at h'
    have e1 := congrFun (congrFun h' 0) 0
    have e2 := congrFun (congrFun h' 0) 1
    simp [corner, shear, Matrix.mul_apply, Fin.sum_univ_two] at e1 e2
    linarith
  refine ⟨mem, fun A => rfl, fix, ker, inferInstance, ?_,
    fun A => ⟨_, (keepDet A).2, _, (fac A).2, (fac A).1⟩, fac,
    fun h => nn (h.conj_mem _ m2 _), ⟨_, m2, nn⟩, ⟨sh, rfl, _, m2, nc⟩,
    fun h => nc ((respects_iff _ _).1 h _ m2 _ sh)⟩
  rw [eq_bot_iff]
  rintro A ⟨hN, hK⟩
  have := fix ⟨A, hN⟩
  rw [MonoidHom.mem_ker.1 hK] at this
  exact (congrArg Subtype.val this).symm

/-! ### Three rows -/

/-- The group of all rows of three residues modulo `2`, added place by place. -/
abbrev Rows : Type := Fin 3 → ZMod 2

/-- The map `(h₁, h₂, h₃) ↦ h₁ + h₂ + h₃` from the direct product of the subgroups that three rows
generate. -/
def addMap (x y z : Rows) :
    AddSubgroup.zmultiples x × AddSubgroup.zmultiples y × AddSubgroup.zmultiples z →+ Rows where
  toFun p := p.1 + p.2.1 + p.2.2
  map_zero' := by simp
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add]; abel

theorem mem_row (x y : Rows) : y ∈ AddSubgroup.zmultiples x ↔ y = 0 ∨ y = x := by
  constructor
  · rintro ⟨k, rfl⟩
    have d : x + x = 0 := by revert x; decide
    change k • x = 0 ∨ k • x = x
    rcases Int.even_or_odd' k with ⟨c, rfl | rfl⟩
    · left; rw [mul_comm, mul_smul, two_smul, d, smul_zero]
    · right; rw [add_smul, mul_comm, mul_smul, two_smul, d, smul_zero, zero_add, one_smul]
  · rintro (rfl | rfl)
    · exact AddSubgroup.zero_mem _
    · exact AddSubgroup.mem_zmultiples _

theorem card_row {x : Rows} (hx : x ≠ 0) : Nat.card (AddSubgroup.zmultiples x) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.card_zmultiples]
  exact addOrderOf_eq_prime (by revert x; decide) hx

/-- For three different rows, none of them `0`, the map is an isomorphism exactly when the third is
not the sum of the first two. -/
theorem rows_iff {x y z : Rows} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (xy : x ≠ y) (xz : x ≠ z)
    (yz : y ≠ z) : Function.Bijective (addMap x y z) ↔ z ≠ x + y := by
  have neg : ∀ a b : Rows, a + b = 0 → a = b := by decide
  constructor
  · rintro ⟨i, -⟩ rfl
    have h : addMap x y (x + y) (⟨x, (mem_row _ _).2 (.inr rfl)⟩, ⟨y, (mem_row _ _).2 (.inr rfl)⟩,
        ⟨x + y, (mem_row _ _).2 (.inr rfl)⟩) = addMap x y (x + y) 0 := by
      rw [map_zero]
      change x + y + (x + y) = 0
      generalize x + y = w
      revert w; decide
    exact hx (congrArg (fun p => (p.1 : Rows)) (i h))
  · intro ne
    have i : Function.Injective (addMap x y z) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ h
      change a + b + c = 0 at h
      have goal : a = 0 ∧ b = 0 ∧ c = 0 := by
        rcases (mem_row _ _).1 ha with rfl | rfl <;> rcases (mem_row _ _).1 hb with rfl | rfl <;>
          rcases (mem_row _ _).1 hc with rfl | rfl <;>
          try simp only [zero_add, add_zero] at h
        · exact ⟨rfl, rfl, rfl⟩
        · exact absurd h hz
        · exact absurd h hy
        · exact absurd (neg _ _ h) yz
        · exact absurd h hx
        · exact absurd (neg _ _ h) xz
        · exact absurd (neg _ _ h) xy
        · exact absurd (neg _ _ h).symm ne
      obtain ⟨rfl, rfl, rfl⟩ := goal
      rfl
    have := Fintype.ofFinite (AddSubgroup.zmultiples x × AddSubgroup.zmultiples y ×
      AddSubgroup.zmultiples z)
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨i, ?_⟩
    rw [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_prod, card_row hx, card_row hy,
      card_row hz]
    decide

/-- `three-rows`: the map, which respects addition, is an isomorphism for the first, the third and
the fourth line, and not for the second and the fifth. Each element named generates a subgroup with
two elements, and both groups have eight. For any three different rows, none of them `0`, the
question is whether the third is the sum of the first two. The sums are those of the drill. -/
theorem three_rows :
    Function.Bijective (addMap ![1, 0, 0] ![0, 1, 0] ![1, 1, 1]) ∧
    ¬ Function.Bijective (addMap ![1, 1, 0] ![0, 1, 1] ![1, 0, 1]) ∧
    Function.Bijective (addMap ![1, 0, 0] ![1, 1, 0] ![1, 1, 1]) ∧
    Function.Bijective (addMap ![1, 1, 0] ![0, 1, 1] ![0, 0, 1]) ∧
    ¬ Function.Bijective (addMap ![1, 0, 0] ![0, 1, 1] ![1, 1, 1]) ∧
    (∀ x y z : Rows, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ y → x ≠ z → y ≠ z →
      (Function.Bijective (addMap x y z) ↔ z ≠ x + y) ∧
      Nat.card (AddSubgroup.zmultiples x × AddSubgroup.zmultiples y ×
        AddSubgroup.zmultiples z) = 8) ∧
    (∀ x : Rows, x ≠ 0 → Nat.card (AddSubgroup.zmultiples x) = 2) ∧
    Fintype.card Rows = 8 ∧
    ((![1, 0, 0] + ![0, 1, 0] : Rows) = ![1, 1, 0] ∧ (![1, 1, 0] + ![0, 1, 1] : Rows) = ![1, 0, 1] ∧
      (![1, 0, 0] + ![1, 1, 0] : Rows) = ![0, 1, 0] ∧
      (![1, 0, 0] + ![0, 1, 1] : Rows) = ![1, 1, 1]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun x y z hx hy hz xy xz yz => ⟨rows_iff hx hy hz xy xz yz, by
    rw [Nat.card_prod, Nat.card_prod, card_row hx, card_row hy, card_row hz]⟩,
    fun x hx => card_row hx, by decide, by decide⟩ <;>
  · rw [rows_iff (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    decide

/-! ### Which groups split -/

/-- If any two elements different from the identity have a common power different from the identity,
the group is not isomorphic to a direct product of two groups with more than one element each. -/
theorem not_split_of_common_power {G A B : Type*} [Group G] [Group A] [Group B] [Nontrivial A]
    [Nontrivial B] (h : ∀ x y : G, x ≠ 1 → y ≠ 1 → ∃ m n : ℤ, x ^ m = y ^ n ∧ x ^ m ≠ 1) :
    ¬ Nonempty (A × B ≃* G) := by
  rintro ⟨e⟩
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  obtain ⟨b, hb⟩ := exists_ne (1 : B)
  obtain ⟨m, n, h1, h2⟩ := h (e (a, 1)) (e (1, b))
    (fun h => ha (congrArg Prod.fst (e.injective (h.trans (map_one e).symm))))
    (fun h => hb (congrArg Prod.snd (e.injective (h.trans (map_one e).symm))))
  rw [← map_zpow, ← map_zpow] at h1
  have p := e.injective h1
  have q : a ^ m = 1 := by simpa using congrArg Prod.fst p
  apply h2
  rw [← map_zpow, ← map_one e]
  congr 1
  ext
  · exact q
  · simp

/-- A group with two or four elements is abelian. -/
theorem abelian_of_two_or_four {A : Type*} [Group A] (h : Nat.card A = 2 ∨ Nat.card A = 4)
    (x y : A) : x * y = y * x := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases h with h | h
  · have := isCyclic_of_prime_card h
    exact IsCyclic.commGroup.mul_comm x y
  · exact (IsPGroup.commGroupOfCardEqPrimeSq (p := 2) (by rw [h]; norm_num)).mul_comm x y

/-- A group with eight elements that is isomorphic to a product of two groups with more than one
element each is abelian, since the factors have `2` and `4` elements. -/
theorem abelian_of_split {G A B : Type*} [Group G] [Group A] [Group B] [Nontrivial A] [Nontrivial B]
    (h : Nat.card G = 8) (e : A × B ≃* G) :
    ((Nat.card A = 2 ∧ Nat.card B = 4) ∨ (Nat.card A = 4 ∧ Nat.card B = 2)) ∧
    ∀ x y : G, x * y = y * x := by
  have c : Nat.card A * Nat.card B = 8 := by rw [← Nat.card_prod, Nat.card_congr e.toEquiv, h]
  have fA : Finite A := Nat.finite_of_card_ne_zero fun h => by simp [h] at c
  have fB : Finite B := Nat.finite_of_card_ne_zero fun h => by simp [h] at c
  have a1 := Finite.one_lt_card (α := A)
  have b1 := Finite.one_lt_card (α := B)
  have sizes : (Nat.card A = 2 ∧ Nat.card B = 4) ∨ (Nat.card A = 4 ∧ Nat.card B = 2) := by
    generalize Nat.card A = m at *
    generalize Nat.card B = n at *
    have : m ≤ 4 := by nlinarith
    interval_cases m <;> omega
  refine ⟨sizes, fun x y => ?_⟩
  have cA : Nat.card A = 2 ∨ Nat.card A = 4 := by omega
  have cB : Nat.card B = 2 ∨ Nat.card B = 4 := by omega
  have c : e.symm x * e.symm y = e.symm y * e.symm x :=
    Prod.ext (abelian_of_two_or_four cA _ _) (abelian_of_two_or_four cB _ _)
  simpa using congrArg e c

/-- What a symmetry of the hexagon does with its six corners `0, …, 5`: `r k` turns by `k` corners,
and `sr k` does the same and then reflects. -/
def onCorners : DihedralGroup 6 → ZMod 6 → ZMod 6
  | .r k, x => k + x
  | .sr k, x => -(k + x)

/-- The symmetries of the hexagon that keep the triangle with the corners `0, 2, 4` in place. -/
def triangle : Subgroup (DihedralGroup 6) where
  carrier := {g | ∀ x : ZMod 6, x = 0 ∨ x = 2 ∨ x = 4 →
    onCorners g x = 0 ∨ onCorners g x = 2 ∨ onCorners g x = 4}
  one_mem' := by decide
  mul_mem' {x y} := by revert x y; decide +kernel
  inv_mem' {x} := by revert x; decide

/-- The identity and the half-turn. -/
def halfTurn : Subgroup (DihedralGroup 6) where
  carrier := {g | g = 1 ∨ g = .r 3}
  one_mem' := by decide
  mul_mem' {x y} := by revert x y; decide
  inv_mem' {x} := by revert x; decide

/-- `{0, 3}` in the residues modulo `6`. -/
def zeroThree : Subgroup (Multiplicative (ZMod 6)) where
  carrier := {g | g = .ofAdd 0 ∨ g = .ofAdd 3}
  one_mem' := by decide
  mul_mem' {x y} := by revert x y; decide
  inv_mem' {x} := by revert x; decide

/-- `{0, 2, 4}` in the residues modulo `6`. -/
def zeroTwoFour : Subgroup (Multiplicative (ZMod 6)) where
  carrier := {g | g = .ofAdd 0 ∨ g = .ofAdd 2 ∨ g = .ofAdd 4}
  one_mem' := by decide
  mul_mem' {x y} := by revert x y; decide
  inv_mem' {x} := by revert x; decide

instance : DecidablePred (· ∈ triangle) := fun g =>
  inferInstanceAs (Decidable (∀ x : ZMod 6, x = 0 ∨ x = 2 ∨ x = 4 →
    onCorners g x = 0 ∨ onCorners g x = 2 ∨ onCorners g x = 4))
instance : DecidablePred (· ∈ halfTurn) := fun g => inferInstanceAs (Decidable (g = 1 ∨ g = .r 3))
instance : DecidablePred (· ∈ zeroThree) := fun g =>
  inferInstanceAs (Decidable (g = .ofAdd 0 ∨ g = .ofAdd 3))
instance : DecidablePred (· ∈ zeroTwoFour) := fun g =>
  inferInstanceAs (Decidable (g = .ofAdd 0 ∨ g = .ofAdd 2 ∨ g = .ofAdd 4))

/-- The residues modulo `6` as a direct product of `{0, 3}` and `{0, 2, 4}`. -/
noncomputable def splitSix : zeroThree × zeroTwoFour ≃* Multiplicative (ZMod 6) :=
  fromInside inferInstance inferInstance (inf_eq_bot (by decide +kernel))
    (by unfold Function.Surjective mulMap; decide)

/-- The symmetries of the hexagon as a direct product of the group of the half-turn and the group of
the triangle. -/
noncomputable def splitHexagon : halfTurn × triangle ≃* DihedralGroup 6 :=
  fromInside ⟨by decide⟩ ⟨by decide +kernel⟩ (inf_eq_bot (by decide +kernel))
    (by unfold Function.Surjective mulMap; decide +kernel)

universe u v

/-- `which-groups-split`: the residues modulo `6` and the symmetries of the hexagon are isomorphic
to a direct product of two groups with more than one element each: `(h, k) ↦ h k` is an isomorphism
from the product of `{0, 3}` and `{0, 2, 4}`, and from the product of the half-turn with the
identity and the six symmetries that keep an inscribed triangle in place. The residues modulo `8`,
the symmetries of the square and the integers are not isomorphic to any product `A × B` where `A`
and `B` have more than one element each, whatever their universes. The reasons of the drill hold: in
the residues modulo `8` every subgroup with more than one element contains `4`; two subgroups of the
integers that contain `a` and `b` both contain `a b`; the factors of a group with eight elements
have `2` and `4`, so they and the product are abelian; and the group of the square is not. -/
theorem which_groups_split :
    ((∃ e : zeroThree × zeroTwoFour ≃* Multiplicative (ZMod 6), ∀ p, e p = p.1 * p.2) ∧
      Nontrivial zeroThree ∧ Nontrivial zeroTwoFour) ∧
    (∀ (A : Type u) (B : Type v) [Group A] [Group B], Nontrivial A → Nontrivial B →
      ¬ Nonempty (A × B ≃* Multiplicative (ZMod 8))) ∧
    ((∃ e : halfTurn × triangle ≃* DihedralGroup 6, ∀ p, e p = p.1 * p.2) ∧
      Nontrivial halfTurn ∧ Nontrivial triangle) ∧
    (∀ (A : Type u) (B : Type v) [Group A] [Group B], Nontrivial A → Nontrivial B →
      ¬ Nonempty (A × B ≃* DihedralGroup 4)) ∧
    (∀ (A : Type u) (B : Type v) [Group A] [Group B], Nontrivial A → Nontrivial B →
      ¬ Nonempty (A × B ≃* Multiplicative ℤ)) ∧
    (Nat.card triangle = 6 ∧
      (∀ g h x, onCorners (g * h) x = onCorners g (onCorners h x)) ∧
      (∀ g h, onCorners g = onCorners h → g = h) ∧ ∀ x, onCorners (.r 3) x = x + 3) ∧
    (∀ H : AddSubgroup (ZMod 8), H ≠ ⊥ → (4 : ZMod 8) ∈ H) ∧
    (∀ (H K : AddSubgroup ℤ) (a b : ℤ), a ∈ H → b ∈ K → a * b ∈ H ∧ a * b ∈ K) ∧
    (∀ (G : Type*) (A : Type u) (B : Type v) [Group G] [Group A] [Group B], Nontrivial A →
      Nontrivial B → Nat.card G = 8 → A × B ≃* G →
      ((Nat.card A = 2 ∧ Nat.card B = 4) ∨ (Nat.card A = 4 ∧ Nat.card B = 2)) ∧
        ∀ x y : G, x * y = y * x) ∧
    (Nat.card (DihedralGroup 4) = 8 ∧
      (.r 1 * .sr 0 : DihedralGroup 4) ≠ .sr 0 * .r 1) := by
  have square : Nat.card (DihedralGroup 4) = 8 := DihedralGroup.nat_card
  have four : ∀ x : ZMod 8, x ≠ 0 → ∃ m : Fin 8, (m : ℕ) • x = 4 := by decide
  refine ⟨⟨⟨splitSix, fun _ => rfl⟩, ⟨⟨1, ⟨.ofAdd 3, by decide⟩, by decide⟩⟩,
      ⟨⟨1, ⟨.ofAdd 2, by decide⟩, by decide⟩⟩⟩, fun A B _ _ _ _ => ?_,
    ⟨⟨splitHexagon, fun _ => rfl⟩, ⟨⟨1, ⟨.r 3, by decide⟩, by decide⟩⟩,
      ⟨⟨1, ⟨.r 2, by decide⟩, by decide⟩⟩⟩, fun A B _ _ _ _ => ?_, fun A B _ _ _ _ => ?_,
    ⟨by rw [Nat.card_eq_fintype_card]; decide, ?_, ?_, by decide⟩, fun H hH => ?_,
    fun H K a b ha hb => ⟨?_, ?_⟩,
    fun G A B _ _ _ _ _ h e => abelian_of_split h e, square, by decide⟩
  · refine not_split_of_common_power fun x y hx hy => ?_
    obtain ⟨m, hm⟩ := four x.toAdd hx
    obtain ⟨n, hn⟩ := four y.toAdd hy
    have hm' : x ^ (m : ℕ) = .ofAdd 4 := hm
    have hn' : y ^ (n : ℕ) = .ofAdd 4 := hn
    refine ⟨(m : ℕ), (n : ℕ), ?_, ?_⟩
    · rw [zpow_natCast, zpow_natCast, hm', hn']
    · rw [zpow_natCast, hm']; decide
  · rintro ⟨e⟩
    exact absurd ((abelian_of_split square e).2 (.r 1) (.sr 0)) (by decide)
  · refine not_split_of_common_power fun x y hx hy => ⟨y.toAdd, x.toAdd, ?_, ?_⟩
    · change y.toAdd * x.toAdd = x.toAdd * y.toAdd
      exact mul_comm _ _
    · change ¬ (y.toAdd * x.toAdd = 0)
      exact mul_ne_zero hy hx
  · rintro (k | k) (l | l) x <;> simp [onCorners] <;> ring
  · intro g h e
    have a := congrFun e 0
    have b := congrFun e 1
    revert g h
    decide +kernel
  · obtain ⟨⟨x, hx⟩, h0⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.1 hH
    obtain ⟨m, hm⟩ := four x fun h => h0 (Subtype.ext h)
    exact hm ▸ H.nsmul_mem hx _
  · rw [mul_comm]; exact H.zsmul_mem ha b
  · exact K.zsmul_mem hb a

end Arche.Drills.Items.NormalComplement
