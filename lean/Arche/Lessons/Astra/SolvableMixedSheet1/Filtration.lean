import Arche.Lessons.Astra.LinearUnitriangularAndHeisenberg1.Solvable
namespace Arche.Lessons.Astra.SolvableMixedSheet1.Filtration
open Set
noncomputable section
open Matrix Subgroup
open scoped commutatorElement
open Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Shared
open Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Powers
open Arche.Lessons.Astra.LinearUnitriangularAndHeisenberg1.Solvable
open Arche.Lessons.Astra.LinearGlAndSl1.Split (onto)
variable {F : Type*} [Field F] {n k : ℕ}

/-- Coordinates for reduction modulo N(2k). Coordinates below the band are zero. -/
abbrev Band (n k : ℕ) := {p : Fin n × Fin n // p.2.val < p.1.val + (k+k)}

def theta (F : Type*) [Field F] (n k : ℕ) :
    level F n k →* Multiplicative (Band n k → F) :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd fun p => (V g.val - 1) p.val.1 p.val.2) (by
    intro g h
    apply Multiplicative.toAdd.injective
    funext p
    change (V (g.val*h.val)-1) p.val.1 p.val.2 =
      (V g.val-1) p.val.1 p.val.2 + (V h.val-1) p.val.1 p.val.2
    have e := ((level_mem.mp g.property).mul (level_mem.mp h.property)) _ _ p.property
    rw [show (V g.val-1)*(V h.val-1) =
        (V (g.val*h.val)-1) - ((V g.val-1)+(V h.val-1)) by rw [Vmul]; noncomm_ring,
      Matrix.sub_apply, Matrix.add_apply, sub_eq_zero] at e
    exact e)

lemma kernel (g : level F n k) :
    g ∈ (theta F n k).ker ↔ g.val ∈ level F n (k+k) := by
  rw [MonoidHom.mem_ker,level_mem]
  constructor
  · intro h i j l
    exact congrFun (congrArg Multiplicative.toAdd h) ⟨(i,j),l⟩
  · intro h
    exact Multiplicative.toAdd.injective (funext fun p => h _ _ p.property)

lemma twice : ⁅level F n k,level F n k⁆ ≤ level F n (k+k) := by
  rw [commutator_le]
  intro x hx y hy
  let a : level F n k := ⟨x,hx⟩
  let b : level F n k := ⟨y,hy⟩
  exact (kernel ⁅a,b⁆).mp (Group.Abelianization.commutator_le_ker (theta F n k)
    (commutator_mem_commutator (mem_top a) (mem_top b)))

lemma bound (d : ℕ) : Subgroup.derivedSeries (B F n) (d+1) ≤
    (level F n (2^d)).map (emb F n) := by
  induction d with
  | zero =>
    rw [pow_zero,first,← MonoidHom.range_eq_map,
      Arche.Lessons.Astra.LinearUnitriangularAndHeisenberg1.Solvable.range,
      Subgroup.derivedSeries_one]
    exact Group.Abelianization.commutator_le_ker (diagMap F n)
  | succ d ih =>
    rw [Subgroup.derivedSeries_succ,pow_succ,mul_two]
    apply (commutator_mono ih ih).trans
    rw [← map_commutator]
    exact Subgroup.map_mono twice

/-- Inverse closure by factoring out the diagonal. Gap.inv sums the finite
geometric series for the remaining unitriangular matrix. -/
lemma inverseUpper (g : B F n) : Gap 0 (g.val⁻¹).val := by
  let D := GeneralLinearGroup.diagonal (diagMap F n g)
  have d : Gap 0 (D⁻¹).val := by
    intro i j h
    dsimp only [D]
    rw [← map_inv,GeneralLinearGroup.coe_diagonal_apply_apply,ite_eq_right (by omega)]
  have hg : Gap 0 g.val.val := fun i j h => g.property i j (by omega)
  have u : Gap 1 ((D⁻¹*g.val).val-1) := by
    apply (gap_iff _).mpr
    refine ⟨fun i j h => (d.mul hg) i j (by omega),?_⟩
    intro i
    rw [Units.val_mul,Matrix.mul_apply,Finset.sum_eq_single i]
    · dsimp only [D]
      rw [← map_inv,GeneralLinearGroup.coe_diagonal_apply_apply,ite_eq_left rfl]
      exact (diagMap F n g i).inv_val
    · intro j _ h
      dsimp only [D]
      rw [← map_inv,GeneralLinearGroup.coe_diagonal_apply_apply,ite_eq_right h.symm,zero_mul]
    · simp
  have e := (gap_iff _).mp (Gap.inv (g := D⁻¹*g.val) u Nat.zero_lt_one)
  have v : Gap 0 ((D⁻¹*g.val)⁻¹).val := fun i j h => e.1 i j (by omega)
  have w := v.mul d
  rw [← Units.val_mul,_root_.mul_inv_rev,inv_inv,mul_inv_cancel_right] at w
  exact w

theorem certificate (n : ℕ) (F : Type*) [Field F] (hn : 1 ≤ n) :
    (∀ g, g ∈ B F n ↔ ∀ i j, j < i → g.val i j = 0) ∧
    (∀ g : B F n, Gap 0 (g.val⁻¹).val) ∧ Function.Surjective (diagMap F n) ∧
    Group.IsSolvable (B F n) ∧ Subgroup.derivedSeries (B F n) (1 + Nat.clog 2 n) = ⊥ ∧
    ((∃ a : F, a ≠ 0 ∧ a ≠ 1) → Length (B F n) (1 + Nat.clog 2 n)) := by
  have he : Subgroup.derivedSeries (B F n) (1 + Nat.clog 2 n) = ⊥ := by
    rw [add_comm]
    have h := bound (F := F) (n := n) (Nat.clog 2 n)
    rw [last F (Nat.le_pow_clog (by decide : 1 < 2) n),Subgroup.map_bot] at h
    exact eq_bot_iff.mpr h
  refine ⟨fun _ => Iff.rfl,inverseUpper,onto _ _,⟨_,he⟩,he,?_⟩
  -- The lower bound uses the elementary commutators from the exact series calculation.
  rintro ⟨a,ha,h1⟩
  refine ⟨he,?_⟩
  rintro (_|d) hd
  · exact (nontrivialB hn a ha h1 hd).elim
  · change Subgroup.derivedSeries (B F n) (d+1) = ⊥ at hd
    rw [series_eq a ha h1,map_eq_bot_iff_of_injective _ inj,vanish] at hd
    rw [add_comm]
    exact Nat.succ_le_succ ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hd)
end
end Arche.Lessons.Astra.SolvableMixedSheet1.Filtration
