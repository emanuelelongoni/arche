import Arche.Lessons.GroupProofs.FreeGraphs1.SchreierBasis
import Arche.Lessons.GroupProofs.FreeGraphs1.ConjugatesReadOff
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Int.TypeTags

namespace Arche.Lessons.Astra.FreeSchreierIndexFormula2.Grid

open FreeGroup hiding map_one map_mul map_inv
open Arche.Lessons.GroupProofs.FreeUniversal2.CoreGraphs
open Arche.Lessons.GroupProofs.FreeWords1.Shared
open Arche.Lessons.GroupProofs.FreeGraphs1.SchreierBasis
open Arche.Lessons.GroupProofs.FreeGraphs1.ConjugatesReadOff
open Multiplicative

abbrev F := FreeGroup Bool
abbrev a : F := of false
abbrev b : F := of true
abbrev Point := ℤ × ℤ
abbrev Index := ℤ × {n : ℤ // n ≠ 0}

def σ : F →* Multiplicative Point :=
  lift fun i => ofAdd (if i then (0,1) else (1,0))

def K := σ.ker
def T (p : Point) := a ^ p.1 * b ^ p.2
def C (i : Index) := a ^ i.1 * b ^ (i.2.val) * a * b ^ (-i.2.val) * a ^ (-(i.1+1))

@[simp] lemma sa : σ a = ofAdd (1,0) := lift_apply_of
@[simp] lemma sb : σ b = ofAdd (0,1) := lift_apply_of

@[simp] lemma section_eq (p : Point) : (σ (T p)).toAdd = p := by
  ext <;> simp [T, map_mul, map_zpow]

lemma same (g h : F) : coset K g = coset K h ↔ (σ g).toAdd = (σ h).toAdd := by
  rw [coset_eq, K, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one,
    toAdd.injective.eq_iff, eq_comm]

def grid : Cosets K ≃ Point where
  toFun := Quotient.lift (fun g => (σ g).toAdd) (fun g h hg => (same g h).mp (Quotient.sound hg))
  invFun p := coset K (T p)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ g => exact (same _ g).mpr (section_eq _)
  right_inv := section_eq

def rep (q : Cosets K) := T (grid q)

lemma grid_edge (q : Cosets K) (i : Bool) :
    grid (move K (of i) q) = grid q + if i then (0,1) else (1,0) := by
  induction q using Quotient.inductionOn with
  | _ g =>
    change (σ (g * of i)).toAdd = (σ g).toAdd + _
    rw [map_mul, toAdd_mul, σ, lift_apply_of]
    rfl

/-- Words on distinct axes meet without cancellation. -/
lemma two_blocks {i j : Bool} (h : i ≠ j) (m n : ℤ) :
    IsReduced (block i m ++ block j n) := by
  refine isReduced_append.mpr ⟨isReduced_toWord, isReduced_toWord, ?_⟩
  intro u hu v hv e
  have eu := fst_of_mem_block i m u (List.mem_of_mem_getLast? hu)
  have ev := fst_of_mem_block j n v (List.mem_of_mem_head? hv)
  exact h (eu.symm.trans ((congrArg Prod.fst e).symm.trans ev))

lemma prefix_power (i : Bool) (m : ℤ) (l t : List (Bool × Bool))
    (h : block i m = l ++ t) : ∃ k : ℤ, mk l = of i ^ k := by
  have e := congrArg (List.take l.length) h
  rw [block, toWord_of_zpow, List.take_replicate, List.take_left] at e
  rw [← e]
  generalize min l.length m.natAbs = n
  cases hs : decide (0 ≤ m)
  · refine ⟨-(n : ℤ), ?_⟩
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [List.replicate_succ, pow_succ', ← ih, ← mk_eq_inv_of, mul_mk]
      rfl
  · exact ⟨n, by rw [zpow_natCast, ← toWord_of_pow, mk_toWord]⟩

lemma range_rep : Set.range rep = Set.range T := by
  exact grid.surjective.range_comp T

theorem transversal : IsSchreier K rep := by
  refine ⟨grid.left_inv, ?_⟩
  intro q l t hr he
  rw [range_rep]
  have eq : block false (grid q).1 ++ block true (grid q).2 = l ++ t := by
    apply eq_of_mk (two_blocks (by decide) _ _) hr
    rw [← mul_mk, block, block, mk_toWord, mk_toWord]
    exact he
  rcases List.append_eq_append_iff.mp eq with ⟨u, rfl, h⟩ | ⟨u, h, _⟩
  · obtain ⟨k, hk⟩ := prefix_power _ _ _ _ h
    exact ⟨((grid q).1,k), by rw [← mul_mk, block, mk_toWord, hk]; rfl⟩
  · obtain ⟨k, hk⟩ := prefix_power _ _ _ _ h
    exact ⟨(k,0), by simp [T, hk, a]⟩


lemma next_a (q : Cosets K) :
    rep (move K a q) = a ^ ((grid q).1 + 1) * b ^ (grid q).2 := by
  simp [rep, T, grid_edge, a]

lemma next_b (q : Cosets K) : rep q * b ∈ Set.range rep := by
  refine ⟨move K b q, ?_⟩
  simp [rep, T, grid_edge, b, zpow_add, mul_assoc]

/-- After cancelling the common horizontal prefix, a vertical block commutes with
    the next horizontal step only when the block is empty. -/
lemma leaves (q : Cosets K) : rep q * a ∉ Set.range rep ↔ (grid q).2 ≠ 0 := by
  constructor
  · intro hn h
    apply hn
    refine ⟨move K a q, ?_⟩
    rw [next_a, rep, T, h, zpow_add, zpow_one, zpow_zero, mul_one, mul_one]
  intro hn hm
  have he := transversal.rep_of_mem hm
  rw [← transversal.move_rep, next_a, rep, T, zpow_add, zpow_one, mul_assoc, mul_assoc] at he
  have hc : a * b ^ (grid q).2 = b ^ (grid q).2 * a := mul_left_cancel he
  have eq := eq_of_mk (two_blocks (i := false) (j := true) (by decide) 1 (grid q).2)
    (two_blocks (i := true) (j := false) (by decide) (grid q).2 1)
    (by simp only [← mul_mk, block, mk_toWord, zpow_one]; exact hc)
  have nonempty := block_ne_nil true hn
  change block true (grid q).2 ≠ [] at nonempty
  have first : block false 1 = [(false,true)] := by simp [block]
  rw [first] at eq
  have h := congrArg List.head? eq
  rw [List.head?_append_of_ne_nil _ nonempty] at h
  have := fst_of_mem_block true (grid q).2 (false,true) (List.mem_of_mem_head? h.symm)
  contradiction

def edge (i : Index) : Pairs rep :=
  ⟨(grid.symm (i.1, i.2.val),false), (leaves _).mpr (by simpa using i.2.property)⟩

lemma edge_bij : Function.Bijective edge := by
  constructor
  · intro i j h
    have e := grid.symm.injective (congrArg (fun p : Pairs rep => p.val.1) h :
      grid.symm (i.1, i.2.val) = grid.symm (j.1, j.2.val))
    exact Prod.ext (congrArg (fun p : Point => p.1) e) (Subtype.ext (congrArg (fun p : Point => p.2) e))
  · rintro ⟨⟨q, i⟩, h⟩
    cases i
    · refine ⟨((grid q).1, ⟨(grid q).2, (leaves q).mp h⟩), Subtype.ext ?_⟩
      simp [edge]
    · exact (h (next_b q)).elim

theorem basis : ∃ B : FreeGroupBasis Index K, ∀ i, (B i : F) = C i := by
  obtain ⟨D, hD⟩ := transversal.exists_basis
  let e := Equiv.ofBijective edge edge_bij
  refine ⟨D.reindex e.symm, fun i => ?_⟩
  change (D (edge i) : F) = C i
  rw [hD, gen]
  let q := grid.symm (i.1, i.2.val)
  change rep q * a * (rep (move K a q))⁻¹ = C i
  rw [next_a, rep, T, show grid q = _ from grid.apply_symm_apply _, mul_inv_rev, C]
  simp only [zpow_neg, mul_assoc]

abbrev Parity := Multiplicative (ZMod 2)

def test (i : Index) : FreeGroup Index →* Parity :=
  lift fun j => if i = j then ofAdd 1 else 1

/-- A word uses finitely many basis letters, so only finitely many tests can detect it. -/
lemma finite_support (g : FreeGroup Index) : {i | test i g ≠ 1}.Finite := by
  induction g using FreeGroup.induction_on with
  | one => simp
  | of j =>
    apply (Set.finite_singleton j).subset
    intro i hi
    by_contra h
    exact hi (by simp [test, show i ≠ j from h])
  | inv_of j ih => simpa [map_inv] using ih
  | mul x y hx hy =>
    apply (hx.union hy).subset
    intro i hi
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hi (by rw [map_mul, h.1, h.2, one_mul])

local instance : Infinite Index := Infinite.of_injective (fun m : ℤ => ((m,⟨1,one_ne_zero⟩) : Index))
  (fun _ _ h => congrArg Prod.fst h)

/-- Choose a letter outside the combined finite supports and test parity at that letter. -/
theorem not_fg (B : FreeGroupBasis Index K) : ¬ K.FG := by
  intro fg
  obtain ⟨S, hS, fin⟩ := Group.fg_iff.mp ((Group.fg_iff_subgroup_fg K).mpr fg)
  have finite := fin.biUnion (fun x _ => finite_support (B.repr x))
  obtain ⟨i, hi⟩ := finite.exists_notMem
  let φ := (test i).comp B.repr.toMonoidHom
  have inc : Subgroup.closure S ≤ φ.ker := by
    refine (Subgroup.closure_le _).mpr (fun x hx => ?_)
    change test i (B.repr x) = 1
    by_contra h
    exact hi (Set.mem_biUnion hx h)
  rw [hS] at inc
  have e : test i (B.repr (B i)) = 1 := inc (Subgroup.mem_top _)
  rw [B.repr_apply_coe, test, lift_apply_of, ite_eq_left rfl] at e
  exact one_ne_zero (show (1 : ZMod 2) = 0 from congrArg toAdd e)


/-- In the abelianization each word reduces to the two powers of its exponent sums. -/
theorem derived : K = commutator F := by
  let f : Multiplicative Point →* Group.Abelianization F :=
    { toFun := fun p => Group.Abelianization.of (T p.toAdd)
      map_one' := by change Group.Abelianization.of (T (0,0)) = 1; simp [T]
      map_mul' := by
        intro p q
        simp only [T, toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, map_mul]
        ac_rfl }
  have e : f.comp σ = Group.Abelianization.of := by
    ext i
    change f (σ (of i)) = Group.Abelianization.of (of i)
    cases i
    · rw [show σ (of false) = _ from sa]
      change Group.Abelianization.of (T (1,0)) = _
      simp [T, a]
    · rw [show σ (of true) = _ from sb]
      change Group.Abelianization.of (T (0,1)) = _
      simp [T, b]
  refine le_antisymm ?_ (Group.Abelianization.commutator_le_ker σ)
  rw [← Group.Abelianization.ker_of, ← e]
  intro g hg
  change σ g = 1 at hg
  change f (σ g) = 1
  rw [hg, map_one]

/-- The grid transversal, its distinct Schreier basis and the infinite-rank kernel. -/
theorem certificate :
    σ a = ofAdd (1,0) ∧ σ b = ofAdd (0,1) ∧
    IsSchreier K rep ∧ Set.range rep = Set.range T ∧
    (∀ g h, coset K g = coset K h ↔ (σ g).toAdd = (σ h).toAdd) ∧
    (∀ q i, grid (move K (of i) q) = grid q + if i then (0,1) else (1,0)) ∧
    (∃ B : FreeGroupBasis Index K, ∀ i, (B i : F) = C i) ∧ Function.Injective C ∧
    Countable Index ∧ Infinite Index ∧ ¬ K.FG ∧ K = commutator F := by
  obtain ⟨B,hB⟩ := basis
  refine ⟨sa, sb, transversal, range_rep, same, grid_edge, ⟨B,hB⟩, ?_,
    inferInstance, inferInstance, not_fg B, derived⟩
  intro i j h
  exact B.injective (Subtype.ext ((hB i).trans (h.trans (hB j).symm)))

end Arche.Lessons.Astra.FreeSchreierIndexFormula2.Grid
