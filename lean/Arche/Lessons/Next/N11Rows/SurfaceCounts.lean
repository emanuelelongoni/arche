import Arche.Lessons.GroupProofs.ExtensionsCharacters1.CharacterValues
import Arche.Lessons.Next.N11Rows.Tables
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-!
`grp.rows.surfaces.proof`, Steps 1, 2 and 4: the numbers of solutions of `∏ xᵢyᵢxᵢ⁻¹yᵢ⁻¹ = e` and of
`∏ xᵢ² = e`, and the two groups with eight elements.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N11Rows.SurfaceCounts
open Module Representation Finset
open Arche.Lessons.GroupProofs.ExtensionsCharacters1
open Coefficient Tables
open scoped ComplexConjugate

/-- The commutator of a pair. -/
def comm {G : Type*} [Group G] (p : G × G) : G := p.1 * p.2 * p.1⁻¹ * p.2⁻¹

/-- The number of `(x₁, y₁, …, x_g, y_g)` with `∏ xᵢyᵢxᵢ⁻¹yᵢ⁻¹ = e`. -/
def handleCount (G : Type*) [Group G] (g : ℕ) : ℕ :=
  Nat.card {p : Fin g → G × G // (List.ofFn fun i => comm (p i)).prod = 1}

/-- The number of `(x₁, …, x_k)` with `x₁² ⋯ x_k² = e`. -/
def squareCount (G : Type*) [Group G] (k : ℕ) : ℕ :=
  Nat.card {x : Fin k → G // (List.ofFn fun i => x i ^ 2).prod = 1}

/-- `ν(χ) = |G|⁻¹ ∑ χ(g²)`. -/
def nu {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ g, ρ.character (g ^ 2)

section
variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ G V)

omit [Fintype G] in
/-- A map that commutes with all `ρ(h)` is a number, and its trace tells which one. -/
lemma scalar (hρ : IsIrreducible ρ) (S : End ℂ V) (comm : ∀ h, S * ρ h = ρ h * S) :
    S = (LinearMap.trace ℂ V S / ρ.character 1) • 1 := by
  let T : IntertwiningMap ρ ρ := ⟨S, comm⟩
  obtain ⟨a, ha⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).2 T
  have e : S = a • (1 : End ℂ V) := congrArg IntertwiningMap.toLinearMap ha.symm
  have ne : ρ.character 1 ≠ 0 := by
    have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
    rw [char_one]; exact_mod_cast finrank_pos.ne'
  have t : LinearMap.trace ℂ V S = a * ρ.character 1 := by
    rw [e, map_smul, smul_eq_mul, character, map_one ρ]
  rw [t, mul_div_cancel_right₀ _ ne]; exact e

/-- `∑_y ρ(y x⁻¹ y⁻¹)` is the number `|G| conj χ(x) / χ(e)`. -/
lemma average (hρ : IsIrreducible ρ) (x : G) : ∑ y, ρ (y * x⁻¹ * y⁻¹) =
    ((Nat.card G : ℂ) / ρ.character 1 * conj (ρ.character x)) • (1 : End ℂ V) := by
  rw [scalar ρ hρ (∑ y, ρ (y * x⁻¹ * y⁻¹)) fun h => ?_]
  · congr 1
    rw [map_sum]
    change (∑ y, ρ.character (y * x⁻¹ * y⁻¹)) / _ = _
    simp only [char_conj, sum_const, card_univ, nsmul_eq_mul, CharacterValues.inverse,
      Nat.card_eq_fintype_card]
    ring
  · rw [sum_mul, mul_sum, ← Equiv.sum_comp (Equiv.mulLeft h)]
    refine sum_congr rfl fun y _ => ?_
    rw [← map_mul, ← map_mul, Equiv.coe_mulLeft]
    congr 1; group

/-- `∑_x conj χ(x) ρ(x)` is the number `|G| / χ(e)`. -/
lemma weighted (hρ : IsIrreducible ρ) : ∑ x, conj (ρ.character x) • ρ x =
    ((Nat.card G : ℂ) / ρ.character 1) • (1 : End ℂ V) := by
  rw [scalar ρ hρ (∑ x, conj (ρ.character x) • ρ x) fun h => ?_]
  · congr 2
    have := (CharacterDetermines.test (ρ := ρ)).mp hρ
    rw [Shared.ip, inv_mul_eq_one₀ (Shared.card_ne G)] at this
    rw [Nat.card_eq_fintype_card, this, map_sum]
    exact sum_congr rfl fun x _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
  · rw [sum_mul, mul_sum, ← Equiv.sum_comp (MulAut.conj h).toEquiv]
    refine sum_congr rfl fun x _ => ?_
    change conj (ρ.character (h * x * h⁻¹)) • ρ (h * x * h⁻¹) * ρ h = _
    rw [char_conj, smul_mul_assoc, mul_smul_comm, ← map_mul, ← map_mul]
    congr 2; group

/-- Step 1: the sum of the commutators acts as `(|G| / χ(e))²`. -/
lemma commutators_act (hρ : IsIrreducible ρ) : ∑ p : G × G, ρ (comm p) =
    ((Nat.card G : ℂ) / ρ.character 1) ^ 2 • (1 : End ℂ V) := by
  calc
    _ = ∑ x, ρ x * ∑ y, ρ (y * x⁻¹ * y⁻¹) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [← map_mul]; unfold comm; congr 1; group
    _ = ((Nat.card G : ℂ) / ρ.character 1) • ∑ x, conj (ρ.character x) • ρ x := by
      rw [smul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [average ρ hρ, mul_smul_comm, mul_one, mul_smul]
    _ = _ := by rw [weighted ρ hρ, smul_smul, sq]

/-- Step 2: the sum of the squares acts as `|G| ν(χ) / χ(e)`. -/
lemma squares_act (hρ : IsIrreducible ρ) : ∑ x, ρ (x ^ 2) =
    ((Nat.card G : ℂ) * nu ρ / ρ.character 1) • (1 : End ℂ V) := by
  rw [scalar ρ hρ (∑ x, ρ (x ^ 2)) fun h => ?_]
  · congr 2
    have ne : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    rw [nu, mul_inv_cancel_left₀ ne, map_sum]; rfl
  · rw [sum_mul, mul_sum, ← Equiv.sum_comp (MulAut.conj h).toEquiv]
    refine sum_congr rfl fun x _ => ?_
    change ρ ((h * x * h⁻¹) ^ 2) * ρ h = _
    rw [← map_mul, ← map_mul, conj_pow]
    congr 1; group
end

section
variable {G : Type*} [Group G] [Fintype G]
  {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)]
  [∀ j, FiniteDimensional ℂ (X j)] {τ : ∀ j, Representation ℂ G (X j)}

/-- Part (a). -/
theorem handle_formula (H : Complete τ) {g : ℕ} (hg : 1 ≤ g) : (handleCount G g : ℂ) =
    Nat.card G * ∑ j, ((Nat.card G : ℂ) / (τ j).character 1) ^ (2 * g - 2) := by
  classical
  have ne : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have w := words H comm (fun _ : Fin g => univ) _ (fun j _ => commutators_act (τ j) (H.irr j)) 1
  rw [Fintype.piFinset_univ, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at w
  rw [handleCount, w, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have nd := degree_ne H j
  rw [prod_const, card_univ, Fintype.card_fin, inv_one, ← pow_mul]
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  rw [show 2 * (m + 1) - 2 = 2 * m by omega, show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
  field_simp

/-- Part (b). -/
theorem crosscap_formula (H : Complete τ) {k : ℕ} (hk : 1 ≤ k) : (squareCount G k : ℂ) =
    (Nat.card G : ℂ) ^ (k - 1) * ∑ j, nu (τ j) ^ k * (τ j).character 1 ^ (2 - (k : ℤ)) := by
  classical
  have ne : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have w := words H (fun x : G => x ^ 2) (fun _ : Fin k => univ) _
    (fun j _ => squares_act (τ j) (H.irr j)) 1
  rw [Fintype.piFinset_univ, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at w
  rw [squareCount, w, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have nd := degree_ne H j
  rw [prod_const, card_univ, Fintype.card_fin, inv_one, zpow_sub₀ nd, zpow_natCast]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, div_pow, mul_pow, pow_succ (Nat.card G : ℂ)]
  norm_cast
  field_simp
  push_cast
  ring
end

/-! ### Step 4: the two groups with eight elements -/

/-- The degrees of the five rows. -/
def deg : Fin 5 → ℕ := ![1, 1, 1, 1, 2]

/-- The two signs of a row of degree 1. -/
def signs : Fin 5 → GaussianInt × GaussianInt := ![(1, 1), (1, -1), (-1, 1), (-1, -1), (1, 1)]

/-- The matrices for the group of the square: a turn goes to a power of the turn by 90 degrees. -/
def matD : ∀ j : Fin 5, DihedralGroup 4 → Matrix (Fin (deg j)) (Fin (deg j)) GaussianInt
  | 0 => line 0 | 1 => line 1 | 2 => line 2 | 3 => line 3
  | 4 => fun
    | .r i => (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) GaussianInt) ^ i.val
    | .sr i => (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) GaussianInt) * !![0, -1; 1, 0] ^ i.val
where
  /-- A row of degree 1. -/
  line (j : Fin 5) : DihedralGroup 4 → Matrix (Fin 1) (Fin 1) GaussianInt
    | .r i => Matrix.of fun _ _ => (signs j).1 ^ i.val
    | .sr i => Matrix.of fun _ _ => (signs j).2 * (signs j).1 ^ i.val

/-- The matrices for the quaternion group. -/
def matQ : ∀ j : Fin 5, QuaternionGroup 2 → Matrix (Fin (deg j)) (Fin (deg j)) GaussianInt
  | 0 => line 0 | 1 => line 1 | 2 => line 2 | 3 => line 3
  | 4 => fun
    | .a i => (!![⟨0, 1⟩, 0; 0, ⟨0, -1⟩] : Matrix (Fin 2) (Fin 2) GaussianInt) ^ (ZMod.val (n := 4) i)
    | .xa i => (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) GaussianInt) *
        !![⟨0, 1⟩, 0; 0, ⟨0, -1⟩] ^ (ZMod.val (n := 4) i)
where
  /-- A row of degree 1. -/
  line (j : Fin 5) : QuaternionGroup 2 → Matrix (Fin 1) (Fin 1) GaussianInt
    | .a i => Matrix.of fun _ _ => (signs j).1 ^ (ZMod.val (n := 4) i)
    | .xa i => Matrix.of fun _ _ => (signs j).2 * (signs j).1 ^ (ZMod.val (n := 4) i)

/-- The five homomorphisms from the group of the square. -/
def homD (j : Fin 5) : DihedralGroup 4 →* Matrix (Fin (deg j)) (Fin (deg j)) GaussianInt where
  toFun := matD j
  map_one' := by revert j; decide +kernel
  map_mul' := by revert j; decide +kernel

/-- The five homomorphisms from the quaternion group. -/
def homQ (j : Fin 5) : QuaternionGroup 2 →* Matrix (Fin (deg j)) (Fin (deg j)) GaussianInt where
  toFun := matQ j
  map_one' := by revert j; decide +kernel
  map_mul' := by revert j; decide +kernel

lemma completeD : Complete fun j => lin (homD j) := by
  refine complete homD ?_ ?_ ?_
  · change ∀ j, ∑ g, (matD j g).trace * star (matD j g).trace = _
    decide +kernel
  · change ∀ i j, (∀ g, (matD i g).trace = (matD j g).trace) → i = j
    decide +kernel
  · decide +kernel

lemma completeQ : Complete fun j => lin (homQ j) := by
  refine complete homQ ?_ ?_ ?_
  · change ∀ j, ∑ g, (matQ j g).trace * star (matQ j g).trace = _
    decide +kernel
  · change ∀ i j, (∀ g, (matQ i g).trace = (matQ j g).trace) → i = j
    decide +kernel
  · decide +kernel

lemma cardD : Nat.card (DihedralGroup 4) = 8 := by rw [Nat.card_eq_fintype_card]; decide +kernel
lemma cardQ : Nat.card (QuaternionGroup 2) = 8 := by rw [Nat.card_eq_fintype_card]; decide +kernel

/-- `ν = 1` in all rows of the group of the square. -/
lemma nuD (j : Fin 5) : nu (lin (homD j)) = 1 := by
  have h : ∀ j, ∑ g, (matD j (g ^ 2)).trace = ((8 : ℤ) : GaussianInt) := by decide +kernel
  have := congrArg GaussianInt.toComplex (h j)
  rw [map_sum, map_intCast] at this
  rw [nu, cardD, sum_congr rfl fun g _ => character_lin (homD j) (g ^ 2)]
  refine (congrArg _ this).trans ?_
  norm_num

/-- `ν = 1` in the rows of degree 1 of the quaternion group, and `ν = -1` in the row of degree 2. -/
lemma nuQ (j : Fin 5) : nu (lin (homQ j)) = (![1, 1, 1, 1, -1] : Fin 5 → ℂ) j := by
  have h : ∀ j, ∑ g, (matQ j (g ^ 2)).trace = ((8 * (![1, 1, 1, 1, -1] : Fin 5 → ℤ) j : ℤ) : GaussianInt) := by
    decide +kernel
  have := congrArg GaussianInt.toComplex (h j)
  rw [map_sum, map_intCast] at this
  rw [nu, cardQ, sum_congr rfl fun g _ => character_lin (homQ j) (g ^ 2)]
  refine (congrArg _ this).trans ?_
  fin_cases j <;> norm_num

lemma degrees {G : Type*} [Group G] (M : ∀ j, G →* Matrix (Fin (deg j)) (Fin (deg j)) GaussianInt)
    (j : Fin 5) : (lin (M j)).character 1 = (![1, 1, 1, 1, 2] : Fin 5 → ℂ) j := by
  rw [char_one, finrank_fin_fun]; fin_cases j <;> simp [deg]

lemma squaresD {k : ℕ} (hk : 1 ≤ k) :
    (squareCount (DihedralGroup 4) k : ℂ) = 8 ^ (k - 1) * (4 + 2 ^ (2 - (k : ℤ))) := by
  rw [crosscap_formula completeD hk, cardD]
  simp only [nuD, degrees homD, Fin.sum_univ_five]
  simp; norm_num

lemma squaresQ {k : ℕ} (hk : 1 ≤ k) :
    (squareCount (QuaternionGroup 2) k : ℂ) = 8 ^ (k - 1) * (4 + (-1) ^ k * 2 ^ (2 - (k : ℤ))) := by
  rw [crosscap_formula completeQ hk, cardQ]
  simp only [nuQ, degrees homQ, Fin.sum_univ_five]
  simp; norm_num

/-- The example. -/
theorem eight :
    (∀ g ≥ 1, handleCount (DihedralGroup 4) g = handleCount (QuaternionGroup 2) g) ∧
    (∀ k ≥ 1, Even k → squareCount (DihedralGroup 4) k = squareCount (QuaternionGroup 2) k) ∧
    squareCount (DihedralGroup 4) 3 = 288 ∧ squareCount (QuaternionGroup 2) 3 = 224 := by
  refine ⟨fun g hg => ?_, fun k hk even => ?_, ?_, ?_⟩
  · have a := handle_formula completeD hg
    have b := handle_formula completeQ hg
    simp only [cardD, cardQ, degrees] at a b
    exact_mod_cast a.trans b.symm
  · have a := squaresD hk
    have b := squaresQ hk
    rw [even.neg_one_pow, one_mul] at b
    exact_mod_cast a.trans b.symm
  · have a := squaresD (k := 3) (by norm_num)
    norm_num [zpow_neg] at a
    exact_mod_cast a
  · have a := squaresQ (k := 3) (by norm_num)
    norm_num [zpow_neg] at a
    exact_mod_cast a

end Arche.Lessons.Next.N11Rows.SurfaceCounts
