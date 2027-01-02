import Mathlib.ModelTheory.Skolem
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Tactic
import TauCeti.ModelTheory.Algebra.Group.Basic

/-! Countable simple subgroups of an infinite simple group. -/

namespace Arche.Lessons.Next.N8Compact.SimpleSubgroups

open FirstOrder FirstOrder.Language Cardinal TauCeti.Group
universe u

attribute [local instance] structureOfGroup

/-- The language of groups has three symbols. -/
theorem card_group : Language.group.card ≤ ℵ₀ := by
  have hf : Countable (Σ n, Language.group.Functions n) := by
    refine Function.Injective.countable
      (f := fun s : (Σ n, Language.group.Functions n) => s.1) ?_
    rintro ⟨n, f⟩ ⟨m, g⟩ (rfl : n = m)
    cases f <;> cases g <;> rfl
  have hr : IsEmpty (Σ n, Language.group.Relations n) := ⟨fun x => nomatch x.2⟩
  have : Countable Language.group.Symbols := by
    unfold Language.Symbols; infer_instance
  exact mk_le_aleph0

variable {G : Type u} [Group G]

/-- The product `x₁ g^{e₁} x₁⁻¹ ⋯ x_k g^{e_k} x_k⁻¹`; the sign `true` stands for `1`, and `false`
for `-1`. -/
def conjProd {M : Type*} [One M] [Mul M] [Inv M] (g : M) :
    (k : ℕ) → (Fin k → Bool) → (Fin k → M) → M
  | 0, _, _ => 1
  | k + 1, e, x => x 0 * (if e 0 then g else g⁻¹) * (x 0)⁻¹ *
      conjProd g k (fun i => e i.succ) (fun i => x i.succ)

/-- Every element of the smallest normal subgroup that contains `g` is such a product. -/
theorem exists_conjProd {g h : G} (hh : h ∈ Subgroup.normalClosure {g}) :
    ∃ (k : ℕ) (e : Fin k → Bool) (x : Fin k → G), h = conjProd g k e x := by
  unfold Subgroup.normalClosure at hh
  have step (b : Bool) (c y : G) (hy : ∃ (k : ℕ) (e : Fin k → Bool) (x : Fin k → G),
      y = conjProd g k e x) : ∃ (k : ℕ) (e : Fin k → Bool) (x : Fin k → G),
      c * (if b then g else g⁻¹) * c⁻¹ * y = conjProd g k e x := by
    obtain ⟨k, e, x, rfl⟩ := hy
    exact ⟨k + 1, Fin.cons b e, Fin.cons c x, by simp [conjProd]⟩
  induction hh using Subgroup.closure_induction_left with
  | one => exact ⟨0, Fin.elim0, Fin.elim0, rfl⟩
  | mul_left a ha y _ ih =>
    obtain ⟨c, hc⟩ := isConj_iff.mp
      (show a ∈ conjugatesOf g by simpa [Group.conjugatesOfSet] using ha)
    simpa [hc] using step true c y ih
  | inv_mul_cancel a ha y _ ih =>
    obtain ⟨c, hc⟩ := isConj_iff.mp
      (show a ∈ conjugatesOf g by simpa [Group.conjugatesOfSet] using ha)
    have := step false c y ih
    simpa [← hc, mul_assoc] using this

/-- Such a product lies in every normal subgroup that contains `g`. -/
theorem conjProd_mem {N : Subgroup G} (hN : N.Normal) {g : G} (hg : g ∈ N) :
    ∀ (k : ℕ) (e : Fin k → Bool) (x : Fin k → G), conjProd g k e x ∈ N
  | 0, _, _ => N.one_mem
  | k + 1, e, x => by
    refine N.mul_mem (hN.conj_mem _ ?_ _) (conjProd_mem hN hg k _ _)
    split
    · exact hg
    · exact N.inv_mem hg

/-- The formula "there are `x₁, …, x_k` with `h = x₁ g^{e₁} x₁⁻¹ ⋯ x_k g^{e_k} x_k⁻¹`" with the
free variables `g` (number `0`) and `h` (number `1`). -/
noncomputable def expresses (k : ℕ) (e : Fin k → Bool) : Language.group.Formula (Fin 2) :=
  Formula.iExs (Fin k) (Term.equal (.var (.inl 1))
    (conjProd (.var (.inl 0)) k e fun i => .var (.inr i)))

theorem realize_conjProd {α : Type*} (v : α → G) (g : Language.group.Term α) :
    ∀ (k : ℕ) (e : Fin k → Bool) (x : Fin k → Language.group.Term α),
      (conjProd g k e x).realize v = conjProd (g.realize v) k e fun i => (x i).realize v
  | 0, _, _ => rfl
  | k + 1, e, x => by
    have ih := realize_conjProd v g k (fun i => e i.succ) (fun i => x i.succ)
    cases h : e 0 <;> simp [conjProd, h, ih]

theorem realize_expresses (k : ℕ) (e : Fin k → Bool) (v : Fin 2 → G) :
    (expresses k e).Realize v ↔ ∃ x : Fin k → G, v 1 = conjProd (v 0) k e x := by
  simp [expresses, Formula.realize_iExs, realize_conjProd]

/-- The elementary substructure as a subgroup: it is closed under the operations. -/
def toSubgroup (S : Language.group.ElementarySubstructure G) : Subgroup G where
  carrier := S
  one_mem' := by
    exact S.toSubstructure.fun_mem oneFunc Fin.elim0 (fun i => i.elim0)
  mul_mem' {a b} ha hb := by
    exact S.toSubstructure.fun_mem mulFunc ![a, b]
      (fun i => by fin_cases i <;> assumption)
  inv_mem' {a} ha := by
    exact S.toSubstructure.fun_mem invFunc ![a] (fun i => by fin_cases i; assumption)

/-- A formula has the same truth value in the subgroup and in the group. -/
theorem transfer (S : Language.group.ElementarySubstructure G) {α : Type}
    (φ : Language.group.Formula α) (v : α → toSubgroup S) :
    φ.Realize v ↔ φ.Realize fun a => (v a : G) := by
  have e : (structureOfGroup (toSubgroup S) : Language.group.Structure (toSubgroup S)) =
      (inferInstanceAs (Language.group.Structure S)) := by
    apply Language.Structure.ext
    · funext n f x
      cases f <;> rfl
    · funext n r
      cases r
  rw [e]
  exact (S.subtype.map_formula φ v).symm

/-- `logic.compact.simple-subgroups.proof`. An infinite simple group `G` has, for each countable
subset `A`, a countable infinite simple subgroup that contains `A`. -/
theorem simple_subgroups (G : Type u) [Group G] [Infinite G] [IsSimpleGroup G] (A : Set G)
    (hA : A.Countable) :
    ∃ H : Subgroup G, A ⊆ H ∧ Countable H ∧ Infinite H ∧ IsSimpleGroup H := by
  -- Step 1: Löwenheim–Skolem
  obtain ⟨S, hAS, hS⟩ := exists_elementarySubstructure_card_eq Language.group A (ℵ₀ : Cardinal.{0})
    le_rfl (by simpa using hA.le_aleph0) (by simpa using card_group) (by simp)
  have hS' : #(toSubgroup S) = ℵ₀ := by
    have : #S = ℵ₀ := by simpa using hS
    exact this
  have hc : Countable (toSubgroup S) := mk_le_aleph0_iff.mp hS'.le
  have hi : Infinite (toSubgroup S) := infinite_iff.mpr hS'.ge
  refine ⟨toSubgroup S, hAS, hc, hi, ⟨?_⟩⟩
  -- Step 2
  intro N hN
  by_cases hb : N = ⊥
  · exact .inl hb
  right
  obtain ⟨g, hgN, hg⟩ := N.bot_or_exists_ne_one.resolve_left hb
  rw [Subgroup.eq_top_iff']
  intro h
  have top : Subgroup.normalClosure {(g : G)} = ⊤ := by
    have hn : (Subgroup.normalClosure {(g : G)}).Normal := Subgroup.normalClosure_normal
    refine hn.eq_bot_or_eq_top.resolve_left fun hbot => hg ?_
    have : (g : G) ∈ Subgroup.normalClosure {(g : G)} :=
      Subgroup.subset_normalClosure rfl
    rw [hbot, Subgroup.mem_bot] at this
    exact Subtype.ext this
  obtain ⟨k, e, x, hx⟩ := exists_conjProd (g := (g : G)) (h := h)
    (top ▸ Subgroup.mem_top _)
  have inG : (expresses k e).Realize fun i => ((![g, h] i : toSubgroup S) : G) :=
    (realize_expresses k e _).mpr ⟨x, hx⟩
  obtain ⟨y, hy⟩ := (realize_expresses k e _).mp ((transfer S _ _).mpr inG)
  have hy' : h = conjProd g k e y := hy
  rw [hy']
  exact conjProd_mem hN hgN k e y

end Arche.Lessons.Next.N8Compact.SimpleSubgroups
