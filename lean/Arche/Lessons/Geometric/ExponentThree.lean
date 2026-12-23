import Mathlib

namespace Arche.Lessons.Geometric.ExponentThree

variable {G : Type*} [Group G] (cube : ∀ g : G, g^3 = 1)
include cube in
lemma shorten (x h : G) : x*h*x = h⁻¹*x⁻¹*h⁻¹ := by
  apply mul_right_cancel (b := h*x*h)
  calc
    _ = (x*h)^3 := by simp [pow_succ,mul_assoc]
    _ = 1 := cube _
    _ = _ := by group

include cube in
lemma triple (x h k : G) :
    x*h*x⁻¹*k*x = h⁻¹*x⁻¹*(h⁻¹*k⁻¹)*x⁻¹*k⁻¹ := by
  have e : x⁻¹ = x*x := by
    apply inv_eq_of_mul_eq_one_right
    simpa [pow_succ,mul_assoc] using cube x
  calc
    _ = (x*h*x)*(x*k*x) := by rw [e]; group
    _ = _ := by rw [shorten cube x h, shorten cube x k]; group

variable (H : Subgroup G) (x : G)

inductive Expr : ℕ → G → Prop
  | base (a : H) : Expr 0 a.val
  | step {n g} (a : H) (u : G) (hu : u = x ∨ u = x⁻¹)
      (tail : Expr n g) : Expr (n+1) (a.val*u*g)

lemma prepend {n g} (a : H) (e : Expr H x n g) : Expr H x n (a.val*g) := by
  cases e with
  | base b => exact .base (a*b)
  | step b u hu t =>
    simpa only [Subgroup.coe_mul,mul_assoc] using
      Expr.step (H := H) (a*b) u hu t

lemma existsExpr {s : Set G} (hs : s ⊆ H) {g : G}
    (hg : g ∈ Subgroup.closure (insert x s)) : ∃ n, Expr H x n g := by
  have add (u : G) (hu : u = x ∨ u = x⁻¹ ∨ u ∈ H) {n g} (e : Expr H x n g) :
      ∃ m, Expr H x m (u*g) := by
    rcases (or_assoc.mpr hu) with h|h
    · exact ⟨_, by simpa using Expr.step (1 : H) u h e⟩
    · exact ⟨_, prepend H x ⟨u,h⟩ e⟩
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨0,.base 1⟩
  | mul_left u hu g _ ih =>
    obtain ⟨n,e⟩ := ih
    exact add u (hu.imp_right fun h => Or.inr (hs h)) e
  | inv_mul_cancel u hu g _ ih =>
    obtain ⟨n,e⟩ := ih
    exact add u⁻¹ (.inr (hu.imp (congrArg Inv.inv) (fun h => H.inv_mem (hs h)))) e

lemma opposite {u v : G} (hu : u = x ∨ u = x⁻¹) (hv : v = x ∨ v = x⁻¹)
    (h : u ≠ v) : v = u⁻¹ := by
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp_all

include cube in
lemma pairReduce {n g} (a b : H) (u : G) (hu : u = x ∨ u = x⁻¹)
    (e : Expr H x n g) : Expr H x (n+1) (a.val*u*(b.val*u*g)) := by
  have hi : u⁻¹ = x ∨ u⁻¹ = x⁻¹ := by rcases hu with rfl|rfl <;> simp
  rw [show a.val*u*(b.val*u*g) = a.val*(u*b.val*u)*g by group, shorten cube]
  simpa only [Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc] using
    Expr.step (a*b⁻¹) u⁻¹ hi (prepend H x b⁻¹ e)

include cube in
lemma bound {n g} (e : Expr H x n g) (least : ∀ m, Expr H x m g → n ≤ m) : n ≤ 2 := by
  cases e with
  | base => decide
  | step a u hu t =>
    cases t with
    | base => decide
    | step b v hv t =>
      by_cases h : u = v
      · subst v
        have := least _ (pairReduce cube H x a b u hu t)
        omega
      cases t with
      | base => decide
      | step c w hw t =>
        by_cases k : v = w
        · subst w
          have := least _ (.step a u hu (pairReduce cube H x b c v hv t))
          omega
        have ev := opposite x hu hv h
        have ew := opposite x hv hw k
        subst w
        subst v
        rw [inv_inv] at least
        have reduced := Expr.step (H := H) (x := x) (a*b⁻¹) u⁻¹ hv
          (.step (b⁻¹*c⁻¹) u⁻¹ hv (prepend H x c⁻¹ t))
        simp only [Subgroup.coe_mul,Subgroup.coe_inv] at reduced
        rw [show ∀ z : G, a.val*u*(b.val*u⁻¹*(c.val*u*z)) =
            a.val*(u*b.val*u⁻¹*c.val*u)*z by intro; group, triple cube] at least
        simp only [mul_assoc] at least reduced
        have := least _ reduced
        omega

include cube in
lemma finiteStep {s : Set G} (hs : s ⊆ H) (fin : (H : Set G).Finite) :
    (Subgroup.closure (insert x s) : Set G).Finite ∧
    (Subgroup.closure (insert x s) : Set G).ncard ≤
      Nat.card H + 2*(Nat.card H)^2 + 2*(Nat.card H)^3 := by
  classical
  have : Finite H := fin
  let sign := fun b : Bool => if b then x else x⁻¹
  have pick (u : G) (hu : u = x ∨ u = x⁻¹) : ∃ b, sign b = u := by
    rcases hu with h|h
    · exact ⟨true,h.symm⟩
    · exact ⟨false,h.symm⟩
  let one := fun p : H × Bool × H => p.1.val * sign p.2.1 * p.2.2.val
  let two := fun p : H × Bool × H × H =>
    p.1.val * sign p.2.1 * (p.2.2.1.val * (sign p.2.1)⁻¹ * p.2.2.2.val)
  have sub : (Subgroup.closure (insert x s) : Set G) ⊆
      (H : Set G) ∪ (Set.range one ∪ Set.range two) := by
    intro g hg
    have ex := existsExpr H x hs hg
    have aux {n y} (e : Expr H x n y) (least : ∀ m, Expr H x m y → n ≤ m) :
        y ∈ (H : Set G) ∪ (Set.range one ∪ Set.range two) := by
      have le := bound cube H x e least
      cases e with
      | base a => exact .inl a.property
      | step a u hu t =>
        obtain ⟨i,hi⟩ := pick u hu
        cases t with
        | base b => exact .inr (.inl ⟨(a,i,b), by simp [one,hi]⟩)
        | step b v hv t =>
          have ne : u ≠ v := by
            intro h
            subst v
            have := least _ (pairReduce cube H x a b u hu t)
            omega
          have ev := opposite x hu hv ne
          cases t with
          | base c => exact .inr (.inr ⟨(a,i,b,c), by simp [two,hi,ev]⟩)
          | step => omega
    exact aux (Nat.find_spec ex) (fun _ => Nat.find_min' ex)
  have cover := fin.union ((Set.finite_range one).union (Set.finite_range two))
  refine ⟨cover.subset sub, (Set.ncard_le_ncard sub cover).trans ?_⟩
  apply (Set.ncard_union_le _ _).trans
  apply (Nat.add_le_add_left (Set.ncard_union_le _ _) _).trans
  have h1 : (Set.range one).ncard ≤ Nat.card (H × Bool × H) := Finite.card_range_le one
  have h2 : (Set.range two).ncard ≤ Nat.card (H × Bool × H × H) := Finite.card_range_le two
  apply (Nat.add_le_add_left (Nat.add_le_add h1 h2) _).trans
  change Nat.card H + _ ≤ _
  simp only [Nat.card_prod, show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]]
  exact le_of_eq (by ring)

/-- grp.geometric.exponent-three.proof. Adjoin generators by shortest expressions. -/
theorem finiteOfCubes (fg : Group.FG G) (h : ∀ g : G, g^3 = 1) : Finite G := by
  classical
  obtain ⟨_,s,_,hs⟩ := Group.fg_iff'.mp fg
  have fin (t : Finset G) : (Subgroup.closure (t : Set G) : Set G).Finite := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert y t _ ih =>
      rw [Finset.coe_insert]
      exact (finiteStep h _ y Subgroup.subset_closure ih).1
  have := fin s
  rw [hs] at this
  exact Set.finite_univ_iff.mp this
end Arche.Lessons.Geometric.ExponentThree
