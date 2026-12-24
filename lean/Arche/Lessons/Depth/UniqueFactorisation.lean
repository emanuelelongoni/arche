import Arche.Lessons.Depth.Serre
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

namespace Arche.Lessons.Depth.UniqueFactorisation
open IsLocalRing
open Arche.Lessons.Depth.SharedB Arche.Lessons.Depth.Shared Arche.Lessons.Depth.Minimal
universe u
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]

/-- Step 1. Two generators of `𝔪` are a regular sequence, so `depth R = 2`. -/
lemma depth_two (dim : ringKrullDim R = 2) : depth R R = 2 := by
  obtain ⟨s, card, gen⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal R).fg_of_isNoetherianRing
  have c : s.card = 2 := by
    have := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
    rw [dim, ← card] at this
    exact_mod_cast this
  have gen' : Ideal.ofList s.toList = maximalIdeal R := by
    rw [← gen, Ideal.ofList]; congr 1; ext; simp
  have reg := Serre.regular_sequence 2 R s.toList (s.length_toList.trans c) gen' dim
  obtain ⟨ts, hts⟩ := Depth.extend (R := R) (M := R) s.toList
    ⟨reg, fun r hr => gen' ▸ Ideal.subset_span hr⟩
  have low := (Depth.depthTheorem (R := R) (M := R)).2.1 _ hts
  rw [List.length_append, s.length_toList, c] at low
  obtain ⟨P, hP, -⟩ := Associated.largest (R := R) (M := R) one_ne_zero
  have up := (CohenMacaulay.partA hP).1.trans (ringKrullDim_quotient_le P)
  rw [dim] at up
  have up' : depth R R ≤ 2 := by exact_mod_cast up
  omega

/-- Step 1. A free ideal of a domain that is not zero has one generator. -/
lemma principal_of_free (P : Ideal R) (hP : P ≠ ⊥) [Module.Free R P] : ∃ b, P = Ideal.span {b} := by
  let v := Module.Free.chooseBasis R P
  have : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hP
  obtain ⟨i⟩ := v.index_nonempty
  -- The relation `b·a - a·b = 0` for two members of a basis.
  have one (j) : j = i := by
    by_contra ne
    have rel : (v i).1 • v j = (v j).1 • v i := Subtype.ext (mul_comm _ _)
    have h := congrArg (fun w => v.repr w j) rel
    simp [Ne.symm ne] at h
    exact v.ne_zero i h
  refine ⟨(v i).1, le_antisymm (fun a ha => ?_) ((Ideal.span_singleton_le_iff_mem _).mpr (v i).2)⟩
  have h := v.sum_repr ⟨a, ha⟩
  rw [Finset.sum_eq_single i (fun j _ hj => (hj (one j)).elim) (by simp)] at h
  exact Ideal.mem_span_singleton'.mpr ⟨_, congrArg Subtype.val h⟩

/-- Step 1. Every prime ideal of height one is principal. -/
theorem heightOne (dim : ringKrullDim R = 2) (P : Ideal R) [prime : P.IsPrime] (hP : P.height = 1) :
    ∃ b, P = Ideal.span {b} := by
  have ne : P ≠ maximalIdeal R := fun e => by
    have := maximalIdeal_height_eq_ringKrullDim (R := R)
    rw [← e, hP, dim] at this
    exact absurd this (by decide)
  obtain ⟨y, hy, yP⟩ : ∃ y ∈ maximalIdeal R, y ∉ P := by
    by_contra! all
    exact ne (le_antisymm (le_maximalIdeal Ideal.IsPrime.ne_top') all)
  have : Nontrivial (R ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr Ideal.IsPrime.ne_top'
  -- `y` is regular on `R/P`, so the depth is positive.
  have pos : depth R (R ⧸ P) ≠ 0 := fun z => by
    obtain ⟨v, hv, k⟩ := Depth.depth_eq_zero_iff.mp z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective v
    have h : Ideal.Quotient.mk P (y * r) = 0 := k y hy
    rw [Ideal.Quotient.eq_zero_iff_mem] at h
    exact hv (Ideal.Quotient.eq_zero_iff_mem.mpr ((prime.mem_or_mem h).resolve_left yP))
  have all := ((Serre.serre (R := R)).1.out 1 2).mp ‹IsRegularLocalRing R›
  have fin : pd R (R ⧸ P) ≠ ⊤ := all (R ⧸ P)
  have formula := (AuslanderBuchsbaum.auslanderBuchsbaum (R ⧸ P) fin).1
  rw [depth_two dim] at formula
  have le : pd R (R ⧸ P) ≤ (1 : ℕ) := by
    obtain ⟨d, hd⟩ := CohenMacaulay.summand formula
    rw [hd] at formula ⊢
    norm_cast at formula ⊢
    omega
  have pr := (pd_ker P.mkQ P.mkQ_surjective 0).mp le
  rw [pd_congr (LinearEquiv.ofEq _ _ P.ker_mkQ)] at pr
  have := pd_zero.mp pr
  have := freeOfProjective (R := R) (M := P)
  refine principal_of_free P fun e => ?_
  subst e
  rw [Ideal.height_bot] at hP
  exact absurd hP (by decide)

omit [IsRegularLocalRing R] in
/-- Step 2. In a Noetherian domain each element that is neither zero nor a unit is a product of
irreducible elements: take a largest ideal `(a)` without this property. -/
lemma factors [IsDomain R] [IsNoetherianRing R] (a : R) (h0 : a ≠ 0) (hu : ¬ IsUnit a) :
    ∃ f : Multiset R, (∀ q ∈ f, Irreducible q) ∧ f.prod = a := by
  let good (a : R) : Prop := ∃ f : Multiset R, (∀ q ∈ f, Irreducible q) ∧ f.prod = a
  by_contra bad
  let C : Set (Ideal R) := {I | ∃ a, a ≠ 0 ∧ ¬ IsUnit a ∧ ¬ good a ∧ I = Ideal.span {a}}
  obtain ⟨_, ⟨a, a0, au, ag, rfl⟩, max⟩ :=
    set_has_maximal_iff_noetherian.mpr ‹IsNoetherianRing R› C ⟨_, a, h0, hu, bad, rfl⟩
  have red : ¬ Irreducible a := fun i => ag ⟨{a}, by simpa using i, by simp⟩
  rw [irreducible_iff] at red
  push Not at red
  obtain ⟨b, c, rfl, bu, cu⟩ := red au
  obtain ⟨b0, c0⟩ := mul_ne_zero_iff.mp a0
  have gb : good b := by
    by_contra g
    exact max _ ⟨b, b0, bu, g, rfl⟩ (Ideal.span_singleton_lt_span_singleton.mpr ⟨b0, c, cu, rfl⟩)
  have gc : good c := by
    by_contra g
    exact max _ ⟨c, c0, cu, g, rfl⟩
      (Ideal.span_singleton_lt_span_singleton.mpr ⟨c0, b, bu, mul_comm b c⟩)
  obtain ⟨f, hf, rfl⟩ := gb
  obtain ⟨g, hg, rfl⟩ := gc
  exact ag ⟨f + g, fun q hq => (Multiset.mem_add.mp hq).elim (hf q) (hg q), Multiset.prod_add f g⟩

/-- Step 2. Every irreducible element generates a prime ideal. -/
lemma prime_of_irreducible (dim : ringKrullDim R = 2) {q : R} (hq : Irreducible q) : Prime q := by
  have proper : Ideal.span {q} ≠ ⊤ := fun h => hq.not_isUnit (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes proper
  have pr : P.IsPrime := hP.isPrime
  have qP : q ∈ P := hP.1.2 (Ideal.mem_span_singleton_self q)
  have up : P.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP
  have low : P.height ≠ 0 := fun h => by
    rw [Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot,
      Set.mem_singleton_iff] at h
    rw [h] at qP; exact hq.ne_zero qP
  obtain ⟨b, rfl⟩ := heightOne dim P (le_antisymm up (Order.one_le_iff_pos.mpr
    (pos_iff_ne_zero.mpr low)))
  have bu : ¬ IsUnit b := fun h => pr.ne_top (Ideal.span_singleton_eq_top.mpr h)
  have ass : Associated b q := (hq.dvd_iff.mp (Ideal.mem_span_singleton.mp qP)).resolve_left bu |>.symm
  have b0 : b ≠ 0 := fun h => hq.ne_zero (ass.eq_zero_iff.mp h)
  exact ass.prime ((Ideal.span_singleton_prime b0).mp pr)

omit [IsRegularLocalRing R] in
/-- Step 2. Uniqueness of the factorisation up to order and units, by cancelling one factor. -/
lemma unique [IsDomain R] (pr : ∀ q : R, Irreducible q → Prime q) (f : Multiset R) :
    ∀ g : Multiset R, (∀ q ∈ f, Irreducible q) → (∀ q ∈ g, Irreducible q) →
      Associated f.prod g.prod → Multiset.Rel Associated f g := by
  classical
  induction f using Multiset.induction_on with
  | empty =>
    intro g _ hg h
    rcases Multiset.empty_or_exists_mem g with rfl | ⟨b, hb⟩
    · exact .zero
    · have u : IsUnit g.prod := by simpa using h.symm.isUnit_iff.mpr (by simp)
      exact ((hg b hb).not_isUnit (isUnit_of_dvd_unit (Multiset.dvd_prod hb) u)).elim
  | cons q f ih =>
    intro g hf hg h
    have hq := hf q (Multiset.mem_cons_self _ _)
    have pq := pr q hq
    rw [Multiset.prod_cons] at h
    obtain ⟨b, hb, d⟩ := pq.exists_mem_multiset_dvd ((dvd_mul_right q f.prod).trans h.dvd)
    have ass : Associated q b := hq.associated_of_dvd (hg b hb) d
    obtain ⟨g, rfl⟩ := Multiset.exists_cons_of_mem hb
    rw [Multiset.prod_cons] at h
    exact .cons ass (ih g (fun p hp => hf p (Multiset.mem_cons_of_mem hp))
      (fun p hp => hg p (Multiset.mem_cons_of_mem hp)) (h.of_mul_left ass hq.ne_zero))

/-- ring.depth.unique-factorisation.proof: in a regular local ring of dimension two each prime
ideal of height one is principal, and the ring is a factorial domain. -/
theorem uniqueFactorisation (dim : ringKrullDim R = 2) :
    (∀ P : Ideal R, P.IsPrime → P.height = 1 → ∃ b, P = Ideal.span {b}) ∧
    IsDomain R ∧ UniqueFactorizationMonoid R ∧
    (∀ a : R, a ≠ 0 → ¬ IsUnit a → ∃ f : Multiset R, (∀ q ∈ f, Irreducible q) ∧ f.prod = a) ∧
    ∀ f g : Multiset R, (∀ q ∈ f, Irreducible q) → (∀ q ∈ g, Irreducible q) →
      Associated f.prod g.prod → Multiset.Rel Associated f g := by
  have uni := unique (R := R) fun q => prime_of_irreducible dim
  refine ⟨fun P hP => heightOne dim P, inferInstance, ?_, factors, uni⟩
  refine UniqueFactorizationMonoid.of_existsUnique_irreducible_factors (fun a h0 => ?_) uni
  by_cases hu : IsUnit a
  · exact ⟨0, by simp, by simpa using (associated_one_iff_isUnit.mpr hu).symm⟩
  · obtain ⟨f, hf, e⟩ := factors a h0 hu
    exact ⟨f, hf, e ▸ .refl _⟩

end Arche.Lessons.Depth.UniqueFactorisation
