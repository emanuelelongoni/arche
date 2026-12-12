import Mathlib
import TauCeti.GroupTheory.Coprod.NormalForm

namespace Arche.Lessons.Free.KernelOfFreeProduct

open Monoid Monoid.Coprod
open scoped commutatorElement

variable (G H : Type*) [Group G] [Group H]

/-- grp.free.kernel-of-free-product-to-direct-product, the nonidentity pairs. -/
abbrev Pairs := {g : G // g ≠ 1} × {h : H // h ≠ 1}

/-- grp.free.kernel-of-free-product-to-direct-product, the natural kernel. -/
abbrev K := (toProd : G ∗ H →* G × H).ker

variable {G H}

/-- grp.free.kernel-of-free-product-to-direct-product, the proposed basis. -/
def c (p : Pairs G H) : G ∗ H := ⁅(inl p.1.val : G ∗ H), (inr p.2.val : G ∗ H)⁆

/-- grp.free.kernel-of-free-product-to-direct-product.proof-commutators-by-normal-forms, in-kernel. -/
private theorem inKernel :
    Subgroup.closure (Set.range (@c G H _ _)) ≤ K G H ∧
    ∀ g : G, ∀ h : H, (⁅(inl g : G ∗ H), (inr h : G ∗ H)⁆ : G ∗ H) ∈ Subgroup.closure (Set.range c) := by
  constructor
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨p, rfl⟩
    simp [K, MonoidHom.mem_ker, c, commutatorElement_def, Prod.ext_iff]
  · intro g h
    by_cases hg : g = 1
    · simp [hg]
    by_cases hh : h = 1
    · simp [hh]
    exact Subgroup.subset_closure ⟨(⟨g, hg⟩, ⟨h, hh⟩), rfl⟩

/-- grp.free.kernel-of-free-product-to-direct-product.proof-commutators-by-normal-forms, normal. -/
private theorem normal : (Subgroup.closure (Set.range (@c G H _ _))).Normal := by
  let N : Subgroup (G ∗ H) := Subgroup.closure (Set.range c)
  have hc := (inKernel (G := G) (H := H)).2
  let good (z : G ∗ H) := ∀ n ∈ N, z * n * z⁻¹ ∈ N
  have extend (z : G ∗ H) (hz : ∀ p : Pairs G H, z * c p * z⁻¹ ∈ N) : good z := by
    change N ≤ N.comap (MulAut.conj z).toMonoidHom
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨p, rfl⟩
    exact hz p
  have all (z : G ∗ H) : good z := by
    -- Mathlib Monoid.Coprod.induction_on: the two factors generate.
    induction z using Monoid.Coprod.induction_on with
    | inl x =>
      apply extend
      rintro ⟨⟨g, _⟩, ⟨h, _⟩⟩
      -- (a)
      convert N.mul_mem (hc (x*g) h) (N.inv_mem (hc x h)) using 1
      simp only [c, commutatorElement_def, map_mul]
      group
    | inr y =>
      apply extend
      rintro ⟨⟨g, _⟩, ⟨h, _⟩⟩
      -- (b)
      convert N.mul_mem (N.inv_mem (hc g y)) (hc g (y*h)) using 1
      simp only [c, commutatorElement_def, map_mul]
      group
    | mul z t hz ht =>
      intro n hn
      simpa only [mul_inv_rev, mul_assoc] using hz _ (ht n hn)
  exact ⟨fun n hn z => all z n hn⟩

/-- grp.free.kernel-of-free-product-to-direct-product.proof-commutators-by-normal-forms, generate. -/
private theorem generate : Subgroup.closure (Set.range c) = K G H := by
  let N : Subgroup (G ∗ H) := Subgroup.closure (Set.range c)
  obtain ⟨leK, hc⟩ := inKernel (G := G) (H := H)
  have hn : N.Normal := normal
  have sort (w : G ∗ H) : ∃ n ∈ N, ∃ g : G, ∃ h : H, w = n * inl g * inr h := by
    -- Mathlib Monoid.Coprod.induction_on': build by left multiplication.
    induction w using Monoid.Coprod.induction_on' with
    | one => exact ⟨1, N.one_mem, 1, 1, by simp⟩
    | inl_mul x w ih =>
      obtain ⟨n, h, g, t, rfl⟩ := ih
      refine ⟨_, hn.conj_mem n h (inl x), x*g, t, ?_⟩
      rw [map_mul]
      group
    | inr_mul y w ih =>
      obtain ⟨n, h, g, t, rfl⟩ := ih
      refine ⟨_, N.mul_mem (hn.conj_mem n h (inr y)) (N.inv_mem (hc g y)), g, y*t, ?_⟩
      rw [map_mul, commutatorElement_def]
      group
  refine le_antisymm leK ?_
  intro w hw
  obtain ⟨n, h, g, t, rfl⟩ := sort w
  have e : toProd n = 1 := leK h
  change toProd (n * inl g * inr t) = 1 at hw
  rw [map_mul, map_mul, e, one_mul, toProd_apply_inl, toProd_apply_inr] at hw
  simp [Prod.ext_iff] at hw
  simpa [hw.1, hw.2] using h

/-- grp.free.kernel-of-free-product-to-direct-product.proof-commutators-by-normal-forms, letters.
The positive orientation has (a,b) = (g⁻¹,h⁻¹), the negative one swaps them. -/
private def kappa (p : Pairs G H) (s : Bool) : List (G ⊕ H) :=
  if s then [.inl p.1.val, .inr p.2.val, .inl p.1.val⁻¹, .inr p.2.val⁻¹]
  else [.inr p.2.val, .inl p.1.val, .inr p.2.val⁻¹, .inl p.1.val⁻¹]

/-- grp.free.kernel-of-free-product-to-direct-product.proof-commutators-by-normal-forms, letters. -/
private def value (l : List (G ⊕ H)) : G ∗ H := mk (FreeMonoid.ofList l)

/-- grp.free.kernel-of-free-product-to-direct-product.proof-commutators-by-normal-forms, letters. -/
private theorem letters (p : Pairs G H) (s : Bool) :
    value (kappa p s) = (if s then c p else (c p)⁻¹) ∧
    ((kappa p s).map Sum.isRight).IsChain (· ≠ ·) ∧
    Sum.inl 1 ∉ kappa p s ∧ Sum.inr 1 ∉ kappa p s := by
  obtain ⟨⟨g, hg⟩, ⟨h, hh⟩⟩ := p
  cases s <;> simp [value, kappa, FreeMonoid.ofList_cons, c, commutatorElement_def,
    mul_inv_rev, mul_assoc, Ne.symm hg, Ne.symm hh, hg, hh]

/-- grp.free.kernel-of-free-product-to-direct-product.proof-commutators-by-normal-forms, letters.
TauCeti Monoid.Coprod.mk_ofList_inj and Monoid.Coprod.mk_ofList_ne_one. -/
private theorem distinct : Function.Injective (@c G H _ _) ∧ ∀ p : Pairs G H, c p ≠ 1 := by
  constructor
  · intro p q eq
    obtain ⟨ep, ap, bp, dp⟩ := letters p true
    obtain ⟨eq', aq, bq, dq⟩ := letters q true
    have same := (mk_ofList_inj ap bp dp aq bq dq).mp (ep.trans (eq.trans eq'.symm))
    simp [kappa] at same
    exact Prod.ext (Subtype.ext same.1) (Subtype.ext same.2.1)
  · intro p
    obtain ⟨ep, ap, bp, dp⟩ := letters p true
    exact fun h => mk_ofList_ne_one (by simp [kappa]) ap bp dp (ep.trans h)

/-- grp.free.kernel-of-free-product-to-direct-product.proof-commutators-by-normal-forms, last-two-terms.
The prefix is reduced and can accept a term from the indicated factor. -/
private def Ready (l : List (G ⊕ H)) (side : Bool) : Prop :=
  (l.map Sum.isRight ++ [side]).IsChain (· ≠ ·) ∧ Sum.inl 1 ∉ l ∧ Sum.inr 1 ∉ l

/-- grp.free.kernel-of-free-product-to-direct-product.proof-commutators-by-normal-forms, last-two-terms. -/
private def lastPair (p : Pairs G H) (s : Bool) : List (G ⊕ H) :=
  if s then [.inl p.1.val⁻¹, .inr p.2.val⁻¹] else [.inr p.2.val⁻¹, .inl p.1.val⁻¹]

/-- grp.free.kernel-of-free-product-to-direct-product.proof-commutators-by-normal-forms, last-two-terms. The invariant P_r. -/
private def Ends (w : G ∗ H) (p : Pairs G H) (s : Bool) : Prop :=
  ∃ l, Ready l (!s) ∧ w = value (l ++ lastPair p s)

/-- grp.free.kernel-of-free-product-to-direct-product.proof-commutators-by-normal-forms, last-two-terms. -/
private theorem ends_ne_one {w : G ∗ H} {p : Pairs G H} {s : Bool}
    (hw : Ends w p s) : w ≠ 1 := by
  obtain ⟨l, ⟨ha, hb, hd⟩, rfl⟩ := hw
  obtain ⟨⟨g, hg⟩, ⟨h, hh⟩⟩ := p
  apply mk_ofList_ne_one
  all_goals cases s <;> simp_all [lastPair, List.isChain_append_cons_cons, eq_comm (a := (1 : G)),
    eq_comm (a := (1 : H))]

/-- grp.free.kernel-of-free-product-to-direct-product.proof-commutators-by-normal-forms, last-two-terms, base case. -/
private theorem start (p : Pairs G H) (s : Bool) :
    Ends (if s then c p else (c p)⁻¹) p s := by
  rw [← (letters p s).1]
  obtain ⟨⟨g, hg⟩, ⟨h, hh⟩⟩ := p
  cases s
  · exact ⟨[.inr h, .inl g], by simp [Ready, Ne.symm hg, Ne.symm hh], rfl⟩
  · exact ⟨[.inl g, .inr h], by simp [Ready, Ne.symm hg, Ne.symm hh], rfl⟩

/-- grp.free.kernel-of-free-product-to-direct-product.proof-commutators-by-normal-forms, last-two-terms. Each case supplies
the new prefix, checks alternation and nonidentity, then checks the product. -/
private theorem junction {w : G ∗ H} {p q : Pairs G H} {s t : Bool}
    (hw : Ends w p s) (red : p = q → s = t) :
    Ends (w * (if t then c q else (c q)⁻¹)) q t := by
  obtain ⟨l, hl, rfl⟩ := hw
  obtain ⟨⟨g, hg⟩, ⟨h, hh⟩⟩ := p
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := q
  cases s <;> cases t
  case' false.false => -- A, two negative letters
    refine ⟨l ++ [.inr h⁻¹, .inl g⁻¹, .inr y, .inl x], ?_, ?_⟩
  case' false.true =>
    by_cases e : g = x
    case' pos => -- C, cancel g⁻¹ x. Reducedness prevents the second cancellation.
      subst x
      have ne : h⁻¹ * y ≠ 1 := by
        intro he
        have eq : h = y := inv_mul_eq_one.mp he
        subst y
        exact Bool.false_ne_true (red rfl)
      refine ⟨l ++ [.inr (h⁻¹ * y)], ?_, ?_⟩
    case' neg => -- B, merge g⁻¹ x
      have ne : g⁻¹ * x ≠ 1 := mt inv_mul_eq_one.mp e
      refine ⟨l ++ [.inr h⁻¹, .inl (g⁻¹ * x), .inr y], ?_, ?_⟩
  case' true.false =>
    by_cases e : h = y
    case' pos => -- C, cancel h⁻¹ y
      subst y
      have ne : g⁻¹ * x ≠ 1 := by
        intro he
        have eq : g = x := inv_mul_eq_one.mp he
        subst x
        exact Bool.false_ne_true (red rfl).symm
      refine ⟨l ++ [.inl (g⁻¹ * x)], ?_, ?_⟩
    case' neg => -- B, merge h⁻¹ y
      have ne : h⁻¹ * y ≠ 1 := mt inv_mul_eq_one.mp e
      refine ⟨l ++ [.inl g⁻¹, .inr (h⁻¹ * y), .inl x], ?_, ?_⟩
  case' true.true => -- A, two positive letters
    refine ⟨l ++ [.inl g⁻¹, .inr h⁻¹, .inl x, .inr y], ?_, ?_⟩
  all_goals
    first
    | (obtain ⟨ha, hb, hd⟩ := hl
       solve | simp_all [Ready, List.isChain_append_cons_cons, eq_comm (a := (1 : G)),
          eq_comm (a := (1 : H))])
    | (simp [value, lastPair, FreeMonoid.ofList_append, FreeMonoid.ofList_cons,
          c, commutatorElement_def, mul_inv_rev, mul_assoc])

/-- grp.free.kernel-of-free-product-to-direct-product.proof-commutators-by-normal-forms, last-two-terms.
Read the remaining letters from left to right with the prefix product w. -/
private theorem lastTwoTerms (l : List (Pairs G H × Bool)) (w : G ∗ H)
    (p : Pairs G H) (s : Bool) (hw : Ends w p s) (hr : FreeGroup.IsReduced ((p,s) :: l)) :
    w * (l.map fun a => cond a.2 (c a.1) (c a.1)⁻¹).prod ≠ 1 := by
  induction l generalizing w p s with
  | nil => simpa using ends_ne_one hw
  | cons a l ih =>
    obtain ⟨q,t⟩ := a
    obtain ⟨red, rest⟩ := FreeGroup.isReduced_cons_cons.mp hr
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    apply ih _ q t _ rest
    cases t <;> exact junction hw red

/-- grp.free.kernel-of-free-product-to-direct-product.proof-commutators-by-normal-forms, basis-rank-index.
Mathlib FreeGroup.mk_toWord, FreeGroup.isReduced_toWord, FreeGroup.lift_mk
and FreeGroup.isReduced_cons_cons implement the reduced-word test. -/
private theorem faithful : Function.Injective (FreeGroup.lift (@c G H _ _)) := by
  classical
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply eq_bot_iff.mpr
  intro u hu
  change FreeGroup.lift c u = 1 at hu
  change u = 1
  have hr := FreeGroup.isReduced_toWord (x := u)
  rw [← FreeGroup.mk_toWord (x := u), FreeGroup.lift_mk] at hu
  rw [← FreeGroup.mk_toWord (x := u)]
  cases e : u.toWord with
  | nil => rfl
  | cons a l =>
    rw [e] at hr hu
    obtain ⟨p,s⟩ := a
    exact (lastTwoTerms l _ p s (start p s) hr (by cases s <;> exact hu)).elim

/-- grp.free.kernel-of-free-product-to-direct-product, all three claims by
grp.free.kernel-of-free-product-to-direct-product.proof-commutators-by-normal-forms, basis-rank-index. -/
theorem kernelOfFreeProduct (G H : Type*) [Group G] [Group H] :
    Function.Injective (@c G H _ _) ∧ (∀ p : Pairs G H, c p ≠ 1) ∧
    (∃ b : FreeGroupBasis (Pairs G H) (K G H), ∀ p, (b p : G ∗ H) = c p) ∧
    Function.Surjective (toProd : G ∗ H →* G × H) ∧
    Nonempty (((G ∗ H) ⧸ K G H) ≃* G × H) ∧
    (K G H).index = Nat.card G * Nat.card H ∧
    (∀ [Finite G] [Finite H], Nat.card (Pairs G H) = (Nat.card G - 1) * (Nat.card H - 1)) := by
  classical
  obtain ⟨inj, nontriv⟩ := distinct (G := G) (H := H)
  refine ⟨inj, nontriv, ?_, ?_⟩
  · -- Basis criterion via FreeGroup.range_lift_eq_closure, MonoidHom.ofInjective,
    -- MulEquiv.subgroupCongr, FreeGroupBasis.ofRepr and FreeGroup.lift_apply_of.
    have range : (FreeGroup.lift c).range = K G H := by
      rw [FreeGroup.range_lift_eq_closure, generate]
    let e := (MonoidHom.ofInjective faithful).trans (MulEquiv.subgroupCongr range)
    refine ⟨FreeGroupBasis.ofRepr e.symm, fun p => ?_⟩
    change FreeGroup.lift c (FreeGroup.of p) = c p
    exact FreeGroup.lift_apply_of
  · have onto : Function.Surjective (toProd : G ∗ H →* G × H) := by
      intro p
      exact ⟨inl p.1 * inr p.2, by rw [map_mul, toProd_apply_inl, toProd_apply_inr,
        Prod.fst_mul_snd]⟩
    -- First isomorphism theorem: QuotientGroup.quotientKerEquivOfSurjective.
    let iso := QuotientGroup.quotientKerEquivOfSurjective _ onto
    refine ⟨onto, ⟨iso⟩, ?_, ?_⟩
    · exact (Subgroup.index_eq_card _).trans
        ((Nat.card_congr iso.toEquiv).trans (Nat.card_prod G H))
    · intro _ _
      let := Fintype.ofFinite G
      let := Fintype.ofFinite H
      unfold Pairs
      rw [Nat.card_prod]
      simp only [Nat.card_eq_fintype_card, ne_eq, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq]

end Arche.Lessons.Free.KernelOfFreeProduct
