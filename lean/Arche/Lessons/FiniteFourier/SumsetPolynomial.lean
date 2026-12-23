import Mathlib
noncomputable section
open Finset ComplexConjugate
namespace Arche.Lessons.FiniteFourier.SumsetPolynomial
open Polynomial
open scoped Pointwise
variable {F : Type*} [Field F] [DecidableEq F]

def weight (A : Finset F) (x : F) := (∏ y ∈ A.erase x, (x-y))⁻¹

lemma moment (A : Finset F) {i : ℕ} (hi : i < #A) :
    ∑ x ∈ A, x^i * weight A x = if i = #A-1 then 1 else 0 := by
  have h := Lagrange.coeff_eq_sum (s := A) (v := id) (P := X^i)
    (Set.injOn_id _) (by rw [degree_X_pow]; exact_mod_cast hi)
  simpa [weight, coeff_X_pow, div_eq_mul_inv, eq_comm] using h.symm

def grid (A B : Finset F) : (F → F → F) →ₗ[F] F where
  toFun f := ∑ x ∈ A, ∑ y ∈ B, f x y * weight A x * weight B y
  map_add' := by simp [add_mul, sum_add_distrib]
  map_smul' := by simp [mul_sum, mul_assoc]

lemma monoGrid (A B : Finset F) (i j : ℕ) (pa : 0 < #A) (pb : 0 < #B) (h : i+j ≤ #A-1+(#B-1)) :
    grid A B (fun x y => x^i*y^j) = if i = #A-1 ∧ j = #B-1 then 1 else 0 := by
  have e : grid A B (fun x y => x^i*y^j) =
      (∑ x ∈ A, x^i * weight A x) * ∑ y ∈ B, y^j * weight B y := by
    simp [grid, mul_sum, mul_comm, mul_assoc, mul_left_comm]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e]
  by_cases a : i < #A-1
  · rw [moment A (by omega : i < #A)]
    simp [a.ne]
  by_cases b : j < #B-1
  · rw [moment B (by omega : j < #B)]
    simp [b.ne]
  have ai : i = #A-1 := by omega
  have bj : j = #B-1 := by omega
  rw [moment A (by omega : i < #A), moment B (by omega : j < #B)]
  simp [ai,bj]

lemma powerGrid (A B : Finset F) (m : ℕ) (pa : 0 < #A) (pb : 0 < #B) (hm : m ≤ #A-1+(#B-1)) :
    grid A B (fun x y => (x+y)^m) =
      if m = #A-1+(#B-1) then (m.choose (#A-1) : F) else 0 := by
  have e : (fun x y : F => (x+y)^m) = ∑ i ∈ range (m+1),
      (m.choose i : F) • (fun x y : F => x^i*y^(m-i)) := by
    funext x y
    simp [add_pow, mul_comm]
  rw [e,map_sum]
  simp only [map_smul, smul_eq_mul]
  by_cases eq : m = #A-1+(#B-1)
  · rw [ite_eq_left eq, sum_eq_single_of_mem (#A-1) (mem_range.mpr (by omega))]
    · rw [monoGrid _ _ _ _ pa pb (by omega), ite_eq_left ⟨rfl,by omega⟩, mul_one]
    intro i hi ne
    rw [mem_range] at hi
    rw [monoGrid _ _ _ _ pa pb (by omega), ite_eq_right (by tauto), mul_zero]
  rw [ite_eq_right eq]
  apply sum_eq_zero
  intro i hi
  rw [mem_range] at hi
  rw [monoGrid _ _ _ _ pa pb (by omega), ite_eq_right (by omega), mul_zero]

variable {p : ℕ} [Fact p.Prime]

lemma small (A B : Finset (ZMod p)) (ha : 0 < #A) (hb : 0 < #B)
    (h : #A+#B ≤ p+1) : #A+#B-1 ≤ #(A+B) := by
  by_contra! bad
  let d := #A-1+(#B-1)
  obtain ⟨S,hs,_,hc⟩ := exists_subsuperset_card_eq (subset_univ (A+B))
    (n := d) (by unfold d; omega) (by rw [card_univ,ZMod.card]; unfold d; omega)
  let q := Lagrange.nodal S id
  have hd : q.natDegree = d := Lagrange.natDegree_nodal.trans hc
  have zero : grid A B (fun x y => q.eval (x+y)) = 0 := by
    change (∑ x ∈ A, ∑ y ∈ B, _ ) = _
    apply sum_eq_zero
    intro x hx
    apply sum_eq_zero
    intro y hy
    have z : q.eval (x+y) = 0 := Lagrange.eval_nodal_at_node (v := id)
      (hs (mem_add.mpr ⟨x,hx,y,hy,rfl⟩))
    simp [z]
  have e : (fun x y => q.eval (x+y)) =
      ∑ m ∈ range (d+1), q.coeff m • (fun x y : ZMod p => (x+y)^m) := by
    funext x y
    simp [eval_eq_sum_range,hd]
  rw [e,map_sum,sum_eq_single_of_mem d (mem_range.mpr (by omega))] at zero
  · have top : q.coeff d = 1 := hd ▸ (show q.coeff q.natDegree = 1 from
      Lagrange.nodal_monic)
    rw [map_smul, top, one_smul, powerGrid _ _ _ ha hb le_rfl, ite_eq_left rfl,
      ZMod.natCast_eq_zero_iff] at zero
    have dvd := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left zero (#B-1).factorial) (#A-1).factorial
    rw [Nat.add_comm (#A-1), Nat.add_choose_mul_factorial_mul_factorial] at dvd
    have := (Fact.out : p.Prime).dvd_factorial.mp dvd
    omega
  intro m hm ne
  rw [mem_range] at hm
  rw [map_smul,powerGrid _ _ _ ha hb (show m ≤ d by omega),ite_eq_right ne,smul_zero]

/-- ana.finfourier.cauchy-davenport.proof-by-polynomials -/
theorem sumset (A B : Finset (ZMod p)) (ha : A.Nonempty) (hb : B.Nonempty) :
    min p (#A+#B-1) ≤ #(A+B) := by
  have hp := card_le_univ A
  rw [ZMod.card] at hp
  have := card_pos.mpr ha
  have := card_pos.mpr hb
  obtain ⟨D,_,sub,sz⟩ := exists_subsuperset_card_eq (empty_subset B) (by simp) (min_le_left #B (p+1-#A))
  exact le_trans (by omega : min p (#A+#B-1) ≤ #A+#D-1)
    ((small A D (by omega) (by omega) (by omega)).trans
      (card_le_card (add_subset_add (Subset.refl _) sub)))


def initial (p n : ℕ) := (range n).image (Nat.cast : ℕ → ZMod p)

omit [Fact p.Prime] in
lemma size {n : ℕ} (h : n ≤ p) : #(initial p n) = n := by
  unfold initial
  rw [card_image_of_injOn,card_range]
  intro i hi j hj eq
  rw [mem_coe,mem_range] at hi hj
  simpa only [ZMod.val_natCast_of_lt (by omega : i < p),
    ZMod.val_natCast_of_lt (by omega : j < p)] using congrArg ZMod.val eq

lemma zero {n : ℕ} (h : 0 < n) : (0 : ZMod p) ∈ initial p n :=
  mem_image.mpr ⟨0,mem_range.mpr h,Nat.cast_zero⟩

/-- ana.finfourier.cauchy-davenport.proof-by-polynomials, interval equality in the target statement. -/
theorem intervals (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (kp : k ≤ p) (lp : l ≤ p) :
    #(initial p k + initial p l) = min p (k+l-1) := by
  have lower := sumset (initial p k) (initial p l) ⟨0,zero hk⟩ ⟨0,zero hl⟩
  rw [size kp,size lp] at lower
  apply le_antisymm _ lower
  apply le_min
  · simpa [ZMod.card] using card_le_univ (initial p k + initial p l)
  have sub : initial p k + initial p l ⊆ initial p (k+l-1) := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    rw [mem_range] at hi hj
    exact mem_image.mpr ⟨i+j,mem_range.mpr (by omega),Nat.cast_add _ _⟩
  exact (card_le_card sub).trans (card_image_le.trans (card_range _).le)

