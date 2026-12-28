import Arche.Lessons.Characters.EightElements
import Arche.Lessons.Induction.Support

noncomputable section
namespace Arche.Lessons.Astra.ClaimsCharacters1.Eight

open Arche.Lessons.Characters.EightElements Arche.Lessons.Induction.Support
open DihedralGroup QuaternionGroup Representation Matrix

def table : Fin 5 → Fin 5 → ℤ :=
  ![![1,1,1,1,1], ![1,1,1,-1,-1], ![1,1,-1,1,-1],
    ![1,1,-1,-1,1], ![2,-2,0,0,0]]

def cols : Fin 8 → Fin 5 := ![0,1,2,2,3,3,4,4]
def rep : Fin 5 → Fin 8 := ![0,1,2,4,6]

def colD : D → Fin 5
  | r i => if i = 0 then 0 else if i = 2 then 1 else 2
  | sr i => if i = 0 ∨ i = 2 then 3 else 4

def colQ : Q → Fin 5
  | a i => if i = 0 then 0 else if i = 2 then 1 else 2
  | xa i => if i = 0 ∨ i = 2 then 3 else 4

def cardsD : Fin 8 → D := ![r 0, r 2, r 1, r 3, sr 0, sr 2, sr 1, sr 3]
def cardsQ : Fin 8 → Q := ![a 0, a 2, a 1, a 3, xa 0, xa 2, xa 1, xa 3]

variable {G : Type} [Group G]

structure Columns (G : Type) [Group G] where
  col : G → Fin 5
  e : Fin 8 ≃ G
  labels : ∀ i, col (e i) = cols i
  first : e 0 = 1
  conj : ∀ x y, col x = col y ↔ ∃ g : G, g*x*g⁻¹ = y
  inv : ∀ x, col x⁻¹ = col x
  signs : ∀ (i : Fin 4) x y, table i.castSucc (col (x*y)) =
    table i.castSucc (col x) * table i.castSucc (col y)

set_option maxHeartbeats 1000000 in
def square : Columns D where
  col := colD
  e := Equiv.ofBijective cardsD (by
    apply (Fintype.bijective_iff_injective_and_card cardsD).mpr
    exact ⟨by unfold Function.Injective; decide, by decide⟩)
  labels := by change ∀ i, colD (cardsD i) = cols i; decide
  first := rfl
  conj := by decide
  inv := by decide
  signs := by decide

set_option maxHeartbeats 1000000 in
def quaternion : Columns Q where
  col := colQ
  e := Equiv.ofBijective cardsQ (by
    apply (Fintype.bijective_iff_injective_and_card cardsQ).mpr
    exact ⟨by unfold Function.Injective; decide, by decide⟩)
  labels := by change ∀ i, colQ (cardsQ i) = cols i; decide
  first := rfl
  conj := by decide
  inv := by decide
  signs := by decide

namespace Columns
variable (C : Columns G)

def row (i : Fin 5) (x : G) : ℂ := table i (C.col x)

lemma one : C.col 1 = 0 := C.first ▸ C.labels 0

lemma value (i : Fin 5) (j : Fin 8) : C.row i (C.e j) = table i (cols j) := by
  rw [row,C.labels]

lemma separates : Function.Injective C.row := by
  intro i j h
  have aux : ∀ i j, (∀ t : Fin 8, table i (cols t) = table j (cols t)) → i = j := by decide
  apply aux
  intro t
  have eq := congrFun h (C.e t)
  rw [value,value] at eq
  exact_mod_cast eq

def line (i : Fin 4) : G →* ℂ where
  toFun := C.row i.castSucc
  map_one' := by
    have h : ∀ i : Fin 4, table i.castSucc 0 = 1 := by decide
    simp [row, C.one,h]
  map_mul' x y := by simp [row, C.signs]

lemma linear (i : Fin 4) : C.row i.castSucc ∈ Lin G := by
  let L : Representation ℂ G ℂ :=
    { toFun := fun x => C.line i x • LinearMap.id
      map_one' := by rw [map_one,one_smul]; rfl
      map_mul' := by intro x y; rw [map_mul,mul_smul]; ext; simp [mul_comm] }
  refine ⟨L, funext fun x => ?_⟩
  change LinearMap.trace ℂ ℂ (C.line i x • LinearMap.id) = C.line i x
  simp [LinearMap.trace_id]

variable [Finite G]
open scoped Classical
attribute [local instance 2000] Fintype.ofFinite

omit [Finite G] in
include C in
lemma order : Nat.card G = 8 := by
  rw [← Nat.card_congr C.e, Nat.card_fin]

lemma linearIrr (i : Fin 4) : C.row i.castSucc ∈ Irr ℂ G := by
  change (⇑(C.line i)) ∈ Irr ℂ G
  refine irr_of_norm (AddSubgroup.subset_closure (lin_sub (C.linear i))) ?_ (n := 1)
    (by simp)
  have h (x : G) : C.line i x * C.line i x⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  unfold pr
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, C.order]
  norm_num

lemma orth {f g : G → ℂ} (hf : f ∈ Irr ℂ G) (hg : g ∈ Irr ℂ G) (h : f ≠ g) :
    pr f g = 0 := by
  obtain ⟨_,ρ,_,rfl⟩ := hf
  obtain ⟨_,σ,_,rfl⟩ := hg
  exact pr_ne σ ρ h

omit [Finite G] in
lemma by_classes {f : G → ℂ} (hf : f ∈ Irr ℂ G) (x y : G) (h : C.col x = C.col y) :
    f x = f y := by
  obtain ⟨g,rfl⟩ := (C.conj _ _).mp h
  exact (virt_conj (AddSubgroup.subset_closure (irr_sub hf)) g x).symm

lemma pairing {f : G → ℂ} (hf : f ∈ Irr ℂ G) (g : G → ℂ) :
    pr f g = (8:ℂ)⁻¹ * ∑ i : Fin 8, f (C.e i) * g (C.e i) := by
  rw [pr_symm, pr, C.order, ← Equiv.sum_comp C.e, Nat.cast_ofNat]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [C.by_classes hf _ _ (C.inv _),mul_comm]

lemma last {f : G → ℂ} (hf : f ∈ Irr ℂ G)
    (h : ∀ i : Fin 4, f ≠ C.row i.castSucc) : f = C.row 4 := by
  have c (i j : Fin 8) (h : cols i = cols j) : f (C.e i) = f (C.e j) :=
    C.by_classes hf _ _ (by rw [C.labels, C.labels,h])
  have h3 := c 3 2 rfl
  have h5 := c 5 4 rfl
  have h7 := c 7 6 rfl
  have H (i : Fin 4) := orth hf (C.linearIrr i) (h i)
  simp_rw [C.pairing hf,Fin.sum_univ_succ,C.value] at H
  have t := H 0
  have u := H 1
  have v := H 2
  have w := H 3
  norm_num [table,cols,Fin.castSucc,h3,h5,h7] at t u v w
  have a : f (C.e 1) = -f (C.e 0) := by linear_combination (t + u + v + w) / 4
  have b : f (C.e 2) = 0 := by linear_combination (t + u - v - w) / 8
  have d : f (C.e 4) = 0 := by linear_combination (t - u + v - w) / 8
  have e : f (C.e 6) = 0 := by linear_combination (t - u - v + w) / 8
  have s := pr_self hf
  rw [C.pairing hf] at s
  norm_num [Fin.sum_univ_succ,h3,h5,h7,a,b,d,e] at s
  have sq : (f (C.e 0) - 2) * (f (C.e 0) + 2) = 0 := by linear_combination 4*s
  have f0 : f (C.e 0) = 2 := by
    rcases mul_eq_zero.mp sq with h0 | h0
    · exact sub_eq_zero.mp h0
    obtain ⟨m,hm,he⟩ := irr_one hf
    rw [C.first,he] at h0
    have : m + 2 = 0 := by exact_mod_cast h0
    omega
  funext x
  obtain ⟨i,rfl⟩ := C.e.surjective x
  rw [C.value]
  fin_cases i <;> norm_num [table,cols,h3,h5,h7,a,b,d,e,f0]


/-- Some simple summand of the regular representation distinguishes the
two singleton classes. None of the four linear rows can do this. -/
lemma lastIrr : C.row 4 ∈ Irr ℂ G := by
  by_contra bad
  let z := C.e 1
  have ne : z ≠ 1 := by rw [← C.first]; exact C.e.injective.ne (by decide)
  have same {f : G → ℂ} (hf : f ∈ Irr ℂ G) : f 1 = f z := by
    by_cases h : ∃ i : Fin 4, f = C.row i.castSucc
    · obtain ⟨i,rfl⟩ := h
      change C.row _ 1 = C.row _ (C.e 1)
      rw [← C.first,C.value,C.value]
      exact congrArg Int.cast (show table i.castSucc (cols 0) = table i.castSucc (cols 1)
        from (by fin_cases i <;> rfl))
    · exact (bad (C.last hf (not_exists.mp h) ▸ hf)).elim
  let i : Unit →* G := 1
  have reg : ind i (1 : Unit → ℂ) ∈ AddSubgroup.closure (Irr ℂ G) :=
    chars_sub (chars_ind i chars_one)
  have he (f : G → ℂ) (h : f ∈ AddSubgroup.closure (Irr ℂ G)) : f 1 = f z := by
    induction h using AddSubgroup.closure_induction with
    | mem a h => exact same h
    | zero => rfl
    | add a b _ _ ha hb => simp [ha,hb]
    | neg a _ ha => simp [ha]
  have e := he _ reg
  have hz (g : G) : 1 ≠ g*z*g⁻¹ := by
    intro E
    apply ne
    calc
      z = g⁻¹*(g*z*g⁻¹)*g := by group
      _ = 1 := by rw [← E]; group
  rw [ind_one i (Function.injective_of_subsingleton i)] at e
  rw [C.order] at e
  norm_num [Arche.Lessons.Induction.Support.ind,i,hz] at e

lemma all_rows : Set.range C.row = Irr ℂ G := by
  ext f
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.lastCases C.lastIrr (fun i => C.linearIrr i) i
  · intro hf
    by_cases h : ∃ i : Fin 4, f = C.row i.castSucc
    · obtain ⟨i,rfl⟩ := h
      exact ⟨_,rfl⟩
    exact ⟨4,(C.last hf (not_exists.mp h)).symm⟩

end Columns

/-- The column labels enumerate all conjugacy classes, and the rows are
the complete list of distinct irreducible characters. -/
def FullTable (C : Columns G) : Prop :=
  Function.Surjective C.col ∧
  (∀ x y, C.col x = C.col y ↔ ∃ g : G, g*x*g⁻¹ = y) ∧
  (∀ i, C.col (C.e i) = cols i) ∧ Function.Injective C.row ∧
  Set.range C.row = Irr ℂ G ∧ C.row 4 1 = 2

lemma full [Finite G] (C : Columns G) : FullTable C := by
  refine ⟨fun t => ⟨C.e (rep t), ?_⟩, C.conj,C.labels,C.separates,C.all_rows,?_⟩
  · rw [C.labels]
    fin_cases t <;> rfl
  · norm_num [Columns.row,C.one,table]

lemma last_row [DecidableEq G] (C : Columns G) : C.row 4 = chi (C.e 1) := by
  funext x
  obtain ⟨i,rfl⟩ := C.e.surjective x
  rw [C.value,chi,← C.first]
  simp only [C.e.injective.eq_iff]
  fin_cases i <;> norm_num [table,cols]

theorem certificate : FullTable square ∧ FullTable quaternion ∧
    nu (square.row 4) = 1 ∧ nu (quaternion.row 4) = -1 := by
  refine ⟨full _, full _, ?_, ?_⟩
  · rw [last_row]
    change nu (chi (r 2 : D)) = 1
    rw [indicator _ (by decide),squaresD.1,squaresD.2.1,show Fintype.card D = 8 by decide]
    norm_num
  · rw [last_row]
    change nu (chi (a 2 : Q)) = -1
    rw [indicator _ (by decide),squaresQ.1,squaresQ.2.1,show Fintype.card Q = 8 by decide]
    norm_num

end Arche.Lessons.Astra.ClaimsCharacters1.Eight

