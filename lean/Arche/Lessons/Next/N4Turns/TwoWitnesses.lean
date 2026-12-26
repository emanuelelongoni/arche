import Mathlib
import Arche.Lessons.Next.N4Turns.CircleIntegers
import Arche.Lessons.Next.N4Turns.TwoNails
import Arche.Lessons.Next.N4Turns.FalseZeroWinding

/-!
`x.top.turns.two-witnesses.solution`: what the permutation of the roots of `z³ - 3z = w` and the
degrees around `2` and `-2` tell about a loop at `0` in the plane without `2` and `-2`.
-/

open scoped unitInterval
noncomputable section
namespace Arche.Lessons.Next.N4Turns.TwoWitnesses
open Arche.Lessons.Loops Lifting FollowRoots TwoNails CircleIntegers FalseZeroWinding

/-! ### The permutation of a loop -/

/-- The three roots for `w = 0`. By `TwoNails.roots_zero` they are `0`, `√3` and `-√3`. -/
abbrev Roots := {z : ℂ // cub z = 0}
def x₀ : Roots := ⟨0, roots_zero.mpr (.inl rfl)⟩
def x₁ : Roots := ⟨r, roots_zero.mpr (.inr (.inl rfl))⟩
def x₂ : Roots := ⟨-r, roots_zero.mpr (.inr (.inr rfl))⟩

lemma each (z : Roots) : z = x₀ ∨ z = x₁ ∨ z = x₂ := by
  simpa [Subtype.ext_iff, x₀, x₁, x₂] using roots_zero.mp z.2

/-- Along a loop at `0` each of the three roots can be followed, and it ends at one of them. -/
lemma arrives (α : Path O O) (z : Roots) : ∃ z' : Roots, Leads α z z' := by
  obtain ⟨Z, h0, h⟩ := (follow_path α.toContinuousMap z
    (z.2.trans (congrArg Subtype.val α.source).symm)).exists
  exact ⟨⟨Z 1, (h 1).trans (congrArg Subtype.val α.target)⟩, Z, h0, rfl, h⟩

def goal (α : Path O O) (z : Roots) : Roots := (arrives α z).choose
lemma leads_goal (α : Path O O) (z : Roots) : Leads α z (goal α z) := (arrives α z).choose_spec

/-- The permutation of the three roots along a loop at `0`. -/
def perm (α : Path O O) : Equiv.Perm Roots where
  toFun := goal α
  invFun := goal α.symm
  left_inv z := Subtype.ext ((leads_goal α.symm _).unique (leads_goal α z).symm)
  right_inv z := Subtype.ext ((leads_goal α _).unique
    (by simpa using (leads_goal α.symm z).symm))

lemma leads_perm (α : Path O O) (z : Roots) : Leads α z (perm α z) := leads_goal α z

lemma perm_eq {α : Path O O} {z z' : Roots} (h : Leads α z z') : perm α z = z' :=
  Subtype.ext ((leads_perm α z).unique h)

/-! ### Step 1 -/

/-- Homotopic loops at `0` give the same permutation: the root over the square is constant on the
sides `s = 0` and `s = 1`. -/
lemma perm_homotopic {α β : Path O O} (h : α.Homotopic β) : perm α = perm β := by
  obtain ⟨H⟩ := h
  ext1 z
  obtain ⟨Z, h0, hZ⟩ := film H z.2
  have left := side (Z := fun t => Z (0, t)) (by fun_prop)
    (fun t => (hZ 0 t).trans (congrArg Subtype.val (H.source t))) 1 0
  have right := side (Z := fun t => Z (1, t)) (by fun_prop)
    (fun t => (hZ 1 t).trans (congrArg Subtype.val (H.target t))) 0 1
  have first : Leads α z (Z (1, 0)) := ⟨⟨fun s => Z (s, 0), by fun_prop⟩, h0, rfl,
    fun s => (hZ s 0).trans (congrArg Subtype.val (H.apply_zero s))⟩
  have second : Leads β z (Z (1, 1)) := ⟨⟨fun s => Z (s, 1), by fun_prop⟩, left.trans h0, rfl,
    fun s => (hZ s 1).trans (congrArg Subtype.val (H.apply_one s))⟩
  exact Subtype.ext (((leads_perm α z).unique first).trans
    (right.trans (second.unique (leads_perm β z))))

/-- For a product of loops one permutation is carried out after the other. -/
lemma perm_trans (α β : Path O O) : perm (α.trans β) = (perm α).trans (perm β) :=
  Equiv.ext fun z => perm_eq ((leads_perm α z).trans (leads_perm β _))

/-- The numbers `0, 1, 2` as names of the roots `0`, `√3`, `-√3`. -/
def names : Fin 3 ≃ Roots := Equiv.ofBijective ![x₀, x₁, x₂] (by
  have h01 : x₀ ≠ x₁ := fun h => r_ne (congrArg Subtype.val h).symm
  have h02 : x₀ ≠ x₂ := fun h => r_ne (neg_eq_zero.mp (congrArg Subtype.val h).symm)
  have h12 : x₁ ≠ x₂ := fun h => r_ne (self_eq_neg.mp (congrArg Subtype.val h))
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro z
    rcases each z with h | h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩)

/-- `a` exchanges `0` and `-√3`. -/
lemma perm_a : perm a = names.permCongr (Equiv.swap 0 2) := by
  ext1 z
  obtain ⟨i, rfl⟩ := names.surjective z
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  fin_cases i
  · exact perm_eq (z := x₀) (z' := x₂) along_a.2.1
  · exact perm_eq (z := x₁) (z' := x₁) along_a.1
  · exact perm_eq (z := x₂) (z' := x₀) along_a.2.2

/-- `b` exchanges `0` and `√3`. -/
lemma perm_b : perm b = names.permCongr (Equiv.swap 0 1) := by
  ext1 z
  obtain ⟨i, rfl⟩ := names.surjective z
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  fin_cases i
  · exact perm_eq (z := x₀) (z' := x₁) leads_b.2.1
  · exact perm_eq (z := x₁) (z' := x₀) leads_b.2.2
  · exact perm_eq (z := x₂) (z' := x₂) leads_b.1

/-- Two such exchanges generate all six permutations of three things. -/
lemma six : ∀ τ : Equiv.Perm (Fin 3),
    let u := Equiv.swap (0 : Fin 3) 2
    let v := Equiv.swap (0 : Fin 3) 1
    τ = u.trans u ∨ τ = u ∨ τ = v ∨ τ = u.trans v ∨ τ = v.trans u ∨ τ = (u.trans v).trans u := by
  decide

lemma all_occur (τ : Equiv.Perm Roots) : ∃ α : Path O O, perm α = τ := by
  obtain ⟨τ, rfl⟩ := names.permCongr.surjective τ
  have comp (s t : Equiv.Perm (Fin 3)) :
      (names.permCongr s).trans (names.permCongr t) = names.permCongr (s.trans t) := by
    ext1 z; simp [Equiv.permCongr_apply]
  rcases six τ with h | h | h | h | h | h
  · exact ⟨a.trans a, by rw [perm_trans, perm_a, comp, h]⟩
  · exact ⟨a, by rw [perm_a, h]⟩
  · exact ⟨b, by rw [perm_b, h]⟩
  · exact ⟨a.trans b, by rw [perm_trans, perm_a, perm_b, comp, h]⟩
  · exact ⟨b.trans a, by rw [perm_trans, perm_a, perm_b, comp, h]⟩
  · exact ⟨(a.trans b).trans a, by rw [perm_trans, perm_trans, perm_a, perm_b, comp, comp, h]⟩

/-! ### Step 2 -/

/-- The degree around the point `2`. -/
def around (α : Path O O) : ℤ := turns (α.map intoA.continuous)

lemma around_homotopic {α β : Path O O} (h : α.Homotopic β) : around α = around β :=
  turns_homotopic (h.map intoA)

lemma around_trans (α β : Path O O) : around (α.trans β) = around α + around β := by
  unfold around; rw [Path.map_trans, turns_trans]

lemma around_refl : around (Path.refl O) = 0 := turns_refl

/-- The map `w ↦ (w-2)/|w-2|` sends `a` to the loop `-e(s)`, which has the degree `1`. -/
lemma around_a : around a = 1 := by
  have value (s : I) : (direction 2 (intoA (a s)) : ℂ) = -(e s : ℂ) := by
    have h : (a s).1 - 2 = -2 * (e s : ℂ) := by rw [a_apply]; ring
    rw [direction_apply, show (intoA (a s)).1 = (a s).1 from rfl, h, norm_mul, Circle.norm_coe]
    norm_num
    ring
  have start : (direction 2 (intoA O) : ℂ) = -1 := by
    have := value 0
    rw [a.source] at this
    simpa using this
  unfold around turns
  rw [← step3 (b := direction 2 (intoA O)) 1]
  congr 1
  ext s
  change (direction 2 (intoA (a s)) : ℂ) = ((direction 2 (intoA O) * e ((1 : ℤ) * s) : Circle) : ℂ)
  rw [value, Circle.coe_mul, start]
  simp

/-- Along `a · a` the exchange is carried out twice, so nothing is moved. -/
lemma perm_aa : perm (a.trans a) = Equiv.refl Roots := by
  ext1 z
  rcases each z with rfl | rfl | rfl
  · exact perm_eq (along_a.2.1.trans along_a.2.2)
  · exact perm_eq (along_a.1.trans along_a.1)
  · exact perm_eq (along_a.2.2.trans along_a.2.1)

lemma aa_not_trivial : ¬ (a.trans a).Homotopic (Path.refl O) := fun h => by
  have := around_homotopic h
  rw [around_trans, around_a, around_refl] at this
  norm_num at this

/-! ### Step 3 -/

/-- `b` lies in the disc `|w + 2| ≤ 2`, so its degree around `2` is `0`. -/
lemma around_b : around b = 0 := by
  refine (turns_homotopic (contract (by norm_num) rfl _ fun s => ?_)).trans turns_refl
  change (b s).1 ∈ _
  rw [b_apply, Metric.mem_closedBall, dist_eq_norm,
    show -2 + 2 * (e s : ℂ) - -2 = 2 * (e s : ℂ) by ring, norm_mul, Circle.norm_coe, mul_one]

/-- Both loops of (c) fix `0` and exchange `√3` and `-√3`. -/
lemma same_perm : perm ((a.trans b).trans a) = perm ((b.trans a).trans b) := by
  obtain ⟨a1, a0, a2⟩ := along_a
  obtain ⟨b2, b0, b1⟩ := leads_b
  ext1 z
  rcases each z with rfl | rfl | rfl
  · exact (perm_eq (z' := x₀) ((a0.trans b2).trans a2)).trans
      (perm_eq (z' := x₀) ((b0.trans a1).trans b1)).symm
  · exact (perm_eq (z' := x₂) ((a1.trans b1).trans a0)).trans
      (perm_eq (z' := x₂) ((b1.trans a0).trans b2)).symm
  · exact (perm_eq (z' := x₁) ((a2.trans b0).trans a1)).trans
      (perm_eq (z' := x₁) ((b2.trans a2).trans b0)).symm

lemma not_homotopic : ¬ ((a.trans b).trans a).Homotopic ((b.trans a).trans b) := fun h => by
  have := around_homotopic h
  simp only [around_trans, around_a, around_b] at this
  norm_num at this

/-! ### Step 4 -/

/-- The map `f` from `X` to the torus. -/
def f : C(X, Circle × Circle) :=
  ⟨fun w => (direction 2 (intoA w), direction (-2) (intoB w)), by fun_prop⟩

lemma f_apply (w : X) : ((f w).1 : ℂ) = (w.1 - 2) / (‖w.1 - 2‖ : ℂ) ∧
    ((f w).2 : ℂ) = (w.1 + 2) / (‖w.1 + 2‖ : ℂ) := by
  refine ⟨rfl, ?_⟩
  change (w.1 - -2) / (‖w.1 - -2‖ : ℂ) = _
  rw [sub_neg_eq_add]

/-- The torus is a topological group, so `f_*[γ]` is a commutator in a commutative group. -/
lemma f_γ : (γ.map f.continuous).Homotopic (Path.refl (f O)) := by
  unfold γ
  simp only [Path.map_trans, ← Path.map_symm]
  exact commutator (loops_commute (group_commutes (f O)) _ _)

lemma f_not_injective : ¬ Function.Injective (FundamentalGroup.map f O) := fun h => by
  have same : FundamentalGroup.map f O (FundamentalGroup.fromPath (.mk γ)) =
      FundamentalGroup.map f O (FundamentalGroup.fromPath (.mk (Path.refl O))) :=
    congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr f_γ)
  exact γ_not_trivial (Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath (h same)))

/-- `x.top.turns.two-witnesses.solution`. The permutation `perm α` is the one that following the
roots along `α` gives.
(a) Homotopic loops at `0` give the same permutation of the three numbers `0`, `√3`, `-√3`, and all
six permutations occur.
(b) `a · a` gives the permutation that moves nothing and is not homotopic to a constant loop.
(c) `(a · b) · a` and `(b · a) · b` give the same permutation and are not homotopic.
(d) `f ∘ γ` is homotopic to a constant loop in the torus, and `f_*` is not injective. -/
theorem two_witnesses :
    ((∀ z : ℂ, cub z = 0 ↔ z = 0 ∨ z = (√3 : ℝ) ∨ z = -(√3 : ℝ)) ∧
      ∀ (α : Path O O) (z z' : Roots), perm α z = z' ↔ Leads α z z') ∧
    ((∀ α β : Path O O, α.Homotopic β → perm α = perm β) ∧
      (∀ τ : Equiv.Perm Roots, ∃ α : Path O O, perm α = τ) ∧ Nat.card (Equiv.Perm Roots) = 6) ∧
    (perm (a.trans a) = Equiv.refl Roots ∧ ¬ (a.trans a).Homotopic (Path.refl O)) ∧
    (perm ((a.trans b).trans a) = perm ((b.trans a).trans b) ∧
      ¬ ((a.trans b).trans a).Homotopic ((b.trans a).trans b)) ∧
    (∀ w : X, ((f w).1 : ℂ) = (w.1 - 2) / (‖w.1 - 2‖ : ℂ) ∧
      ((f w).2 : ℂ) = (w.1 + 2) / (‖w.1 + 2‖ : ℂ)) ∧
    (γ.map f.continuous).Homotopic (Path.refl (f O)) ∧
    ¬ Function.Injective (FundamentalGroup.map f O) := by
  refine ⟨⟨fun _ => roots_zero, fun α z z' => ⟨?_, perm_eq⟩⟩,
    ⟨fun _ _ => perm_homotopic, all_occur, ?_⟩, ⟨perm_aa, aa_not_trivial⟩,
    ⟨same_perm, not_homotopic⟩, f_apply, f_γ, f_not_injective⟩
  · rintro rfl
    exact leads_perm α z
  · have := Finite.of_equiv _ names
    rw [Nat.card_perm, ← Nat.card_congr names, Nat.card_fin]
    rfl

end Arche.Lessons.Next.N4Turns.TwoWitnesses
