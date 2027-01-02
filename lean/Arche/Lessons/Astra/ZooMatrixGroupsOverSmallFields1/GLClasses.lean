import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Lines
import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Cyclic

namespace Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.GLClasses
open Matrix Matrix.SpecialLinearGroup OnePoint
open Special (F u a)
open Lines

def d : L := ⟨!![1,0;0,-1],!![1,0;0,-1],by decide,by decide⟩
def h : L := ⟨!![0,1;1,1],!![-1,1;1,0],by decide,by decide⟩
def reps : Fin 8 → L := ![1,-1,d,toGL u,-toGL u,toGL a,h,h⁻¹]
def traces : Fin 8 → F := ![-1,1,0,-1,1,0,1,-1]
def dets : Fin 8 → F := ![1,1,-1,1,1,1,-1,-1]
def sizes : Fin 8 → ℕ := ![1,1,12,8,8,6,6,6]
def orders : Fin 8 → ℕ := ![1,2,2,3,6,4,8,8]
def types : Fin 8 → Multiset ℕ := ![0,0,{2},{3},{3},{2,2},{4},{4}]

lemma card : Nat.card L = 48 := by rw [Matrix.card_GL_field]; decide

lemma act (g : L) (σ : S) (e : ∀ i, g • point i = point (σ i)) : π g = σ := by
  apply Equiv.ext; intro i
  exact labels.injective ((four_lines.1 g i).trans (e i))

lemma pi_d : π d = Equiv.swap 2 3 := by
  apply act
  decide +kernel

lemma pi_u : π (toGL u) = [1,2,3].formPerm := by
  apply act
  decide +kernel

lemma pi_a : π (toGL a) = Equiv.swap 0 1 * Equiv.swap 2 3 := by
  apply act
  decide +kernel

lemma pi_h : π h = [0,1,2,3].formPerm := by
  apply act
  decide +kernel

lemma pi_minus : π (-1) = 1 := (kernel _).mpr (Or.inr rfl)

lemma images (i : Fin 8) : (π (reps i)).cycleType = types i := by
  have neg : π (-toGL u) = π (toGL u) := by
    rw [← neg_one_mul, map_mul,pi_minus,one_mul]
  have e : π h⁻¹ = (π h)⁻¹ := map_inv π h
  fin_cases i <;> simp only [reps,Fin.reduceFinMk,Fin.isValue,Fin.zero_eta,Fin.mk_one,
    Matrix.cons_val_zero,Matrix.cons_val, map_one,pi_minus,pi_d,neg,
    pi_u,pi_a,e,pi_h] <;> decide +kernel

lemma invariants : ∀ i, (reps i).val.trace = traces i ∧ (reps i).val.det = dets i := by
  decide +kernel

def NS (g : L) : Prop := ∀ t : F, g.val ≠ t • (1 : Matrix (Fin 2) (Fin 2) F)

lemma nonscalar : ∀ i : Fin 8, 2 ≤ i.val → NS (reps i) := by
  unfold NS; decide +kernel

lemma classify (g k : L) (hg : NS g) (hk : NS k) :
    IsConj g k ↔ g.val.charpoly = k.val.charpoly := by
  constructor
  · intro h
    obtain ⟨v,rfl⟩ := isConj_iff.mp h
    rw [Units.val_mul, Units.val_mul, GeneralLinearGroup.coe_inv, Matrix.charpoly_units_conj]
  · intro e
    apply (Cyclic.normal_form g.val hg).2.1 g k hg hk
    · rw [trace_eq_neg_charpoly_coeff,trace_eq_neg_charpoly_coeff,e]
    · rw [det_eq_sign_charpoly_coeff,det_eq_sign_charpoly_coeff,e]

-- The two last rows use Cayley–Hamilton before squaring a second time.
lemma fourth (g : L) (hg : g = h ∨ g = h⁻¹) : g^4 = -1 := by
  have hc := Matrix.aeval_self_charpoly g.val
  have hd : g.val.det = -1 := by rcases hg with rfl|rfl <;> decide +kernel
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,show 4 = 2*2 by rfl,pow_mul]
  rcases hg with rfl|rfl
  · have ht : h.val.trace = 1 := by decide
    rw [Matrix.charpoly_fin_two,ht,hd] at hc
    simp only [map_sub,map_pow,map_one,map_neg,Polynomial.aeval_X,
      one_mul,← sub_eq_add_neg,sub_eq_zero] at hc
    rw [sub_eq_iff_eq_add.mp hc]
    decide +kernel
  · have ht : (h⁻¹).val.trace = -1 := by decide
    rw [Matrix.charpoly_fin_two,ht,hd] at hc
    simp only [map_sub,map_pow,map_one,map_neg,Polynomial.aeval_X,
      one_mul,neg_mul,← sub_eq_add_neg,sub_eq_zero] at hc
    rw [sub_eq_iff_eq_add.mp hc]
    decide +kernel

set_option maxHeartbeats 1000000 in
lemma ord (i : Fin 8) : orderOf (reps i) = orders i := by
  by_cases hi : 6 ≤ i.val
  · have hg := (by decide : ∀ j : Fin 8, 6 ≤ j.val → (reps j = h ∨ reps j = h⁻¹) ∧ orders j = 8) i hi
    have he := fourth _ hg.1
    rw [hg.2]
    apply orderOf_eq_prime_pow (p:=2) (n:=2)
    · change reps i ^ 4 ≠ 1; rw [he]; decide
    · change reps i ^ (4*2) = 1; rw [pow_mul,he]; decide
  have H : ∀ i : Fin 8, ¬ 6 ≤ i.val → 0 < orders i ∧ orders i ≤ 8 ∧ reps i ^ orders i = 1 ∧
      ∀ j : Fin 8, j.val < orders i → 0 < j.val → reps i ^ j.val ≠ 1 := by decide +kernel
  obtain ⟨hp,hl,h1,h2⟩ := H i hi
  exact (orderOf_eq_iff hp).mpr ⟨h1, fun m hm => h2 ⟨m,hm.trans_le hl⟩ hm⟩

lemma constant {x y : L} (c : IsConj x y) :
    x.val.trace = y.val.trace ∧ x.val.det = y.val.det ∧ orderOf x = orderOf y ∧
      (π x).cycleType = (π y).cycleType := by
  obtain ⟨v,rfl⟩ := isConj_iff.mp c
  have e : x.val.charpoly = (v*x*v⁻¹).val.charpoly := by
    rw [Units.val_mul, Units.val_mul, GeneralLinearGroup.coe_inv, Matrix.charpoly_units_conj]
  refine ⟨?_,?_, ((MulAut.conj v).orderOf_eq x).symm, Equiv.Perm.isConj_iff_cycleType_eq.mp ?_⟩
  · rw [trace_eq_neg_charpoly_coeff,trace_eq_neg_charpoly_coeff,e]
  · rw [det_eq_sign_charpoly_coeff,det_eq_sign_charpoly_coeff,e]
  · exact isConj_iff.mpr ⟨π v,by rw [map_mul,map_mul,map_inv]⟩

def row (i : Fin 8) := conjugatesOf (reps i)

lemma unique {i j : Fin 8} {x : L} (h : x ∈ row i) (k : x ∈ row j) : i = j := by
  have hs : ∀ i j, traces i = traces j → dets i = dets j → orders i = orders j → i = j :=
    by decide +kernel
  have c := constant ((show IsConj (reps i) x from h).trans (IsConj.symm k))
  rw [(invariants i).1,(invariants j).1,(invariants i).2,(invariants j).2,ord,ord] at c
  exact hs i j c.1 c.2.1 c.2.2.1

lemma central {g : L} (h : g ∈ Subgroup.center L) : conjugatesOf g = {g} := by
  ext x
  constructor
  · intro hx
    obtain ⟨k,rfl⟩ := isConj_iff.mp (show IsConj g x from hx)
    rw [Subgroup.mem_center_iff.mp h k,mul_inv_cancel_right]
    rfl
  · rintro (rfl : x = g)
    exact mem_conjugatesOf_self

lemma scalar {i : Fin 8} (hi : i.val < 2) : reps i ∈ Subgroup.center L := by
  have h : reps i = 1 ∨ reps i = -1 := (by decide : ∀ j : Fin 8,
    j.val < 2 → reps j = 1 ∨ reps j = -1) i hi
  rcases h with e|e
  · rw [e]; exact Subgroup.one_mem _
  · rw [e,Subgroup.mem_center_iff]; intro k; simp

def cents : Fin 8 → ℕ := ![48,48,4,6,6,8,8,8]

lemma row_size (i : Fin 8) : (row i).ncard = sizes i := by
  by_cases hi : i.val < 2
  · rw [row, central (scalar hi), Set.ncard_singleton]
    exact (by decide : ∀ j : Fin 8, j.val < 2 → 1 = sizes j) i hi
  have hn := nonscalar i (le_of_not_gt hi)
  have hc : Nat.card (Subgroup.centralizer ({reps i} : Set L)) = cents i := by
    have e : Nat.card (Subgroup.centralizer ({reps i} : Set L)) =
        Nat.card {x : L // x.val * (reps i).val = (reps i).val * x.val} := by
      apply Nat.card_congr
      apply Equiv.subtypeEquiv (Equiv.refl L)
      intro x
      rw [Subgroup.mem_centralizer_singleton_iff]
      exact ⟨fun h => congrArg Units.val h.eq, fun h => Units.ext h⟩
    rw [e,(Cyclic.normal_form (reps i).val hn).2.2.2.2.2.1,(invariants i).1,(invariants i).2,
      Nat.card_eq_fintype_card]
    exact (by decide +kernel : ∀ j : Fin 8, 2 ≤ j.val →
      Fintype.card {p : F × F // p.1^2 + traces j*p.1*p.2 + dets j*p.2^2 ≠ 0} = cents j)
      i (le_of_not_gt hi)
  have he := (Subgroup.centralizer ({reps i} : Set L)).index_mul_card
  rw [Subgroup.index_centralizer_eq_ncard,hc,card] at he
  have t := (by decide : ∀ j : Fin 8, 0 < cents j ∧ sizes j * cents j = 48) i
  exact Nat.eq_of_mul_eq_mul_right t.1 (he.trans t.2.symm)

lemma disj : Pairwise (Function.onFun Disjoint row) :=
  fun _ _ h => Set.disjoint_left.mpr fun _ a b => h (unique a b)

lemma all_rows (x : L) : ∃! i, IsConj (reps i) x := by
  have E : (⋃ i, row i) = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [Set.ncard_univ,card,Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) disj,
      finsum_eq_sum_of_fintype]
    simp_rw [row_size]
    decide +kernel
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ i, row i by rw [E]; trivial)
  exact ⟨i,hi,fun _ hj => unique hj hi⟩

lemma centre : (Subgroup.center L : Set L) = {1,-1} := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,-⟩ := all_rows x
    have e := row_size i
    rw [row,hi.conjugatesOf_eq,central hx,Set.ncard_singleton] at e
    have hp := (by decide : ∀ i, 1 = sizes i → reps i = 1 ∨ reps i = -1) i e
    have ex : reps i ∈ conjugatesOf x := hi.conjugatesOf_eq ▸ mem_conjugatesOf_self
    rw [central hx,Set.mem_singleton_iff] at ex
    rw [← ex]; exact hp
  · rintro (rfl|rfl)
    · exact scalar (i:=0) (by decide)
    · exact scalar (i:=1) (by decide)

lemma count (k : ℕ) :
    {x : L | orderOf x = k}.ncard = ∑ i, if orders i = k then sizes i else 0 := by
  let s (i : Fin 8) := if orders i = k then row i else ∅
  have sub (i : Fin 8) : s i ⊆ row i := by unfold s; split <;> simp
  have ds : Pairwise (Function.onFun Disjoint s) :=
    fun i j h => Disjoint.mono (sub i) (sub j) (disj h)
  have he : {x : L | orderOf x = k} = ⋃ i, s i := by
    ext x; rw [Set.mem_iUnion,Set.mem_ofPred_eq]
    constructor
    · intro hx
      obtain ⟨i,hi,-⟩ := all_rows x
      have e := (ord i).symm.trans ((constant hi).2.2.1.trans hx)
      exact ⟨i,by rw [show s i = row i from ite_eq_left e]; exact hi⟩
    · rintro ⟨i,hi⟩
      have e := (constant (show IsConj (reps i) x from sub i hi)).2.2.1
      unfold s at hi
      split at hi
      · rename_i h; exact e.symm.trans ((ord i).trans h)
      · contradiction
  rw [he,Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) ds, finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro i _
  unfold s; split <;> simp [row_size]

def counts : Fin 6 → ℕ := ![1,13,8,6,8,12]
def keys : Fin 6 → ℕ := ![1,2,3,4,6,8]

lemma counted (j : Fin 6) : {x : L | orderOf x = keys j}.ncard = counts j := by
  rw [count]
  revert j
  decide +kernel

open Polynomial in
def Data : Prop :=
  (∀ g k : L, NS g → NS k → (IsConj g k ↔ g.val.charpoly = k.val.charpoly)) ∧
  (∀ x : L, ∃! i, IsConj (reps i) x) ∧
  (∀ i, (row i).ncard = sizes i ∧ ∀ x ∈ row i,
    x.val.charpoly = X^2 - C (traces i)*X + C (dets i) ∧
    orderOf x = orders i ∧ x.val.det = dets i ∧ (π x).cycleType = types i) ∧
  Nat.card L = 48 ∧ (∑ i, sizes i) = 48 ∧
  (∀ j, {x : L | orderOf x = keys j}.ncard = counts j) ∧
  (Subgroup.center L : Set L) = {1,-1}

theorem data : Data := by
  refine ⟨classify,all_rows,fun i => ⟨row_size i,?_⟩,card,by decide +kernel,counted,centre⟩
  intro x hx
  obtain ⟨ht,hd,ho,hπ⟩ := constant (show IsConj (reps i) x from hx)
  rw [Matrix.charpoly_fin_two,← ht,← hd,← ho,← hπ,(invariants i).1,(invariants i).2,
    ord,images]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.GLClasses
