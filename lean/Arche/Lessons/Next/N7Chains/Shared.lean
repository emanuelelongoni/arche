import Arche.Lessons.Matchings.Mobius

/-! Tools around `series`, the certified Möbius function of `comb.order.mobius`: its defining
equations, their uniqueness on one row and on one column, and the reversed order. -/

namespace Arche.Lessons.Next.N7Chains.Shared
open Finset IncidenceAlgebra Matchings.Mobius

variable {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [LocallyFiniteOrderBot P]
  [DecidableEq P] [DecidableLE P]

/-- The Möbius function `μ(y, x)` of `comb.order.mobius`. -/
def mu (y x : P) : ℤ := series y x

/-- The defining equations of `comb.order.mobius`. -/
lemma mu_row {y x : P} (_ : y ≤ x) : ∑ z ∈ Icc y x, mu y z = if y = x then 1 else 0 := by
  have e := congrArg (fun a : IncidenceAlgebra ℤ P => a y x) (inverse (P := P)).1
  simp only [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply] at e
  rw [← e]
  exact sum_congr rfl fun z hz => by simp [mu, (mem_Icc.mp hz).2]

lemma mu_col {y x : P} (_ : y ≤ x) : ∑ z ∈ Icc y x, mu z x = if y = x then 1 else 0 := by
  have e := congrArg (fun a : IncidenceAlgebra ℤ P => a y x) (inverse (P := P)).2
  simp only [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply] at e
  rw [← e]
  exact sum_congr rfl fun z hz => by simp [mu, (mem_Icc.mp hz).1]

@[simp] lemma mu_self (x : P) : mu x x = 1 := by simpa using mu_row (le_refl x)

lemma mu_not_le {y x : P} (h : ¬ y ≤ x) : mu y x = 0 :=
  IncidenceAlgebra.apply_eq_zero_of_not_le h _

/-- Only `μ(y, ·)` satisfies the equations of the row of `y`. -/
lemma row_unique (y : P) (r : P → ℤ)
    (hr : ∀ x, y ≤ x → ∑ z ∈ Icc y x, r z = if y = x then 1 else 0) (x : P) (h : y ≤ x) :
    mu y x = r x := by
  have swap : ∑ z ∈ Icc y x, (∑ w ∈ Icc y z, r w) * mu z x
      = ∑ w ∈ Icc y x, r w * ∑ z ∈ Icc w x, mu z x := by
    simp only [sum_mul, mul_sum, sum_sigma']
    apply sum_nbij' (fun ⟨a, b⟩ => ⟨b, a⟩) (fun ⟨a, b⟩ => ⟨b, a⟩) <;>
      simp <;> aesop (add unsafe le_trans)
  have left : ∑ z ∈ Icc y x, (∑ w ∈ Icc y z, r w) * mu z x = mu y x := by
    rw [sum_congr rfl fun z hz => by rw [hr z (mem_Icc.mp hz).1]]
    simp [h]
  have right : ∑ w ∈ Icc y x, r w * ∑ z ∈ Icc w x, mu z x = r x := by
    rw [sum_congr rfl fun w hw => by rw [mu_col (mem_Icc.mp hw).2]]
    simp [h]
  rw [← left, swap, right]

/-- Only `μ(·, x)` satisfies the equations of the column of `x`. -/
lemma col_unique (x : P) (r : P → ℤ)
    (hr : ∀ y, y ≤ x → ∑ z ∈ Icc y x, r z = if y = x then 1 else 0) (y : P) (h : y ≤ x) :
    mu y x = r y := by
  have swap : ∑ z ∈ Icc y x, mu y z * (∑ w ∈ Icc z x, r w)
      = ∑ w ∈ Icc y x, (∑ z ∈ Icc y w, mu y z) * r w := by
    simp only [sum_mul, mul_sum, sum_sigma']
    apply sum_nbij' (fun ⟨a, b⟩ => ⟨b, a⟩) (fun ⟨a, b⟩ => ⟨b, a⟩) <;>
      simp <;> aesop (add unsafe le_trans)
  have left : ∑ z ∈ Icc y x, mu y z * (∑ w ∈ Icc z x, r w) = mu y x := by
    rw [sum_congr rfl fun z hz => by rw [hr z (mem_Icc.mp hz).2]]
    simp [h]
  have right : ∑ w ∈ Icc y x, (∑ z ∈ Icc y w, mu y z) * r w = r y := by
    rw [sum_congr rfl fun w hw => by rw [mu_row (mem_Icc.mp hw).1]]
    simp [h]
  rw [← left, swap, right]

/-- `comb.order.mobius` (b): the signed count of chains, up to any sufficient length. -/
lemma mu_chains (y x : P) (m : ℕ) (h : #(Iic x) ≤ m) :
    mu y x = ∑ k ∈ range m, (-1 : ℤ) ^ k * chains y k x := by
  rw [mu, truncate y x m h]
  let ev : IncidenceAlgebra ℤ P →+ ℤ :=
    { toFun := fun f => f y x, map_zero' := rfl, map_add' := by intros; rfl }
  change ev _ = _
  rw [map_sum]
  exact sum_congr rfl fun k _ => signed k y x

/-- `comb.order.mobius` (a), for one abelian group. -/
lemma invert {A : Type*} [AddCommGroup A] (f g : P → A) :
    (∀ x, f x = ∑ y ∈ Iic x, g y) ↔ ∀ x, g x = ∑ y ∈ Iic x, mu y x • f y :=
  (inversion (P := P) (G := A)).2.2.2.2 f g

/-- The number of lists of `k` elements of `G` that generate `G`. -/
noncomputable def tuples (k : ℕ) (G : Type*) [Group G] : ℕ :=
  Nat.card {h : Fin k → G // Subgroup.closure (Set.range h) = ⊤}

/-- The subgroups of a finite group as a finite ordered set. -/
noncomputable instance subgroupsLFO {G : Type*} [Group G] [Finite G] :
    LocallyFiniteOrder (Subgroup G) := by
  classical
  have := Fintype.ofFinite (Subgroup G)
  exact Fintype.toLocallyFiniteOrder

noncomputable instance subgroupsLFOB {G : Type*} [Group G] [Finite G] :
    LocallyFiniteOrderBot (Subgroup G) := by
  classical
  have := Fintype.ofFinite (Subgroup G)
  exact LocallyFiniteOrderBot.ofIic' _ (fun n => univ.filter (· ≤ n)) (by simp)

end Arche.Lessons.Next.N7Chains.Shared
