import Arche.Lessons.Next.N9Extensions.OneRule
import Arche.Lessons.Next.N9Extensions.Move
import Arche.Lessons.Next.N9Extensions.SharedGroups

/-! `x.mod.glue.sum.solution`: sums of extensions of `ℤ/6` by `ℤ`, and two general facts. -/

noncomputable section

namespace Arche.Lessons.Next.N9Extensions.SumSolution

open Function
open Arche.Lessons.Homological.BaerSum (Extension ExtGroup exists_classes represents_add)
open Arche.Lessons.Homological.BaerSum.Extension (pair)
open Arche.Lessons.ExactSequences.Extensions (restrictions represents)
open OneRule (Rule incl new proj)
open SharedGroups (Ext add_mk)

universe u w

/-! ### Steps 1 and 2: rules -/

section Rules

variable {A : Type} [AddCommGroup A]

/-- The extension of the rule `m x = a`. -/
@[reducible] def ruled {m : ℕ} (hm : 1 ≤ m) (a : A) : Extension ℤ A (ZMod m) where
  E := Rule m a
  i := incl m a
  p := proj m a
  inj := (OneRule.isExtension hm a).1
  exact := (OneRule.isExtension hm a).2.1
  surj := (OneRule.isExtension hm a).2.2

/-- An extension `E` in which an element `x` over `1` satisfies `m x = a` is that of the rule: send
`b + n x` to `b + n x`. -/
theorem maps_of_rule {m : ℕ} (hm : 1 ≤ m) {a : A} {E : Type} [AddCommGroup E] (i : A →ₗ[ℤ] E)
    (p : E →ₗ[ℤ] ZMod m) (hi : Injective i) (ex : Exact i p) (x : E) (hx : p x = 1)
    (h : (m : ℤ) • x = i a) :
    OneRule.Equivalent (incl m a) (proj m a) i p := by
  let f : Rule m a →ₗ[ℤ] E := (Submodule.span ℤ _).liftQ
    (i.coprod (LinearMap.toSpanSingleton ℤ E x)) (by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      change i a + (-(m : ℤ)) • x = 0
      rw [neg_smul, h, add_neg_cancel])
  have fi (b : A) : f (incl m a b) = i b := by
    change i b + (0 : ℤ) • x = i b
    rw [zero_smul, add_zero]
  have fn : f (new m a) = x := by
    change i 0 + (1 : ℤ) • x = x
    rw [map_zero, one_smul, zero_add]
  have comp (z) : p (f z) = proj m a z := by
    obtain ⟨b, n, rfl⟩ := OneRule.exists_form m a z
    rw [map_add, map_smul, fi, fn, map_add, map_smul, ex.apply_apply_eq_zero, hx, map_add,
      map_smul, OneRule.proj_incl, OneRule.proj_new]
  have inj : Injective f := (injective_iff_map_eq_zero f).mpr fun z hz => by
    have pz : proj m a z = 0 := by rw [← comp, hz, map_zero]
    obtain ⟨b, rfl⟩ := ((OneRule.isExtension hm a).2.1 z).mp pz
    rw [fi] at hz
    rw [hi (hz.trans (map_zero i).symm), map_zero]
  have sur : Surjective f := fun e => by
    obtain ⟨z, hz⟩ := (OneRule.isExtension hm a).2.2 (p e)
    obtain ⟨b, hb⟩ := (ex (e - f z)).mp (by rw [map_sub, comp, hz, sub_self])
    exact ⟨incl m a b + z, by rw [map_add, fi, hb, sub_add_cancel]⟩
  exact ⟨LinearEquiv.ofBijective f ⟨inj, sur⟩, fi, comp⟩

/-- The same for the structure `Extension`; a group has only one structure of a `ℤ`-module. -/
theorem of_rule {m : ℕ} (hm : 1 ≤ m) {a : A} (S : Extension ℤ A (ZMod m)) (x : S.E)
    (hx : S.p x = 1) (h : (m : ℤ) • x = S.i a) : ruled hm a ≈ S := by
  obtain ⟨E, i, p, hi, ex, sp⟩ := S
  rename_i grp mod
  obtain rfl : mod = AddCommGroup.toIntModule E := Subsingleton.elim _ _
  exact maps_of_rule hm i p hi ex x hx h

variable {m : ℕ} (hm : 1 ≤ m)

theorem same (a b : A) : (ruled hm a).p (new m a) = (ruled hm b).p (new m b) :=
  (OneRule.proj_new m a).trans (OneRule.proj_new m b).symm

/-- The rule for the class of `(x, y)` in the sum of two extensions. -/
theorem pair_rule (a b : A) :
    (m : ℤ) • pair (ruled hm a) (ruled hm b) (new m a) (new m b) (same hm a b) =
      ((ruled hm a).add (ruled hm b)).i (a + b) := by
  have h₁ : (m : ℤ) • pair (ruled hm a) (ruled hm b) (new m a) (new m b) (same hm a b) =
      pair (ruled hm a) (ruled hm b) (incl m a a) (incl m b b)
        ((OneRule.proj_incl m a a).trans (OneRule.proj_incl m b b).symm) := by
    simp_rw [← OneRule.rule]
    exact (map_smul (Submodule.mkQ _) _ _).symm
  rw [h₁, map_add]
  -- `[(a, b)] = [(a, 0)] + [(0, b)]` and `[(0, b)] = [(b, 0)]`
  have h₂ := Extension.sumI_apply (ruled hm a) (ruled hm b) a
    (by rw [(ruled hm a).exact.apply_apply_eq_zero, map_zero])
  have h₃ := Extension.sumI_apply' (ruled hm a) (ruled hm b) b
    (by rw [(ruled hm b).exact.apply_apply_eq_zero, map_zero])
  change _ = Extension.sumI _ _ a + Extension.sumI _ _ b
  rw [h₂, h₃]
  refine (Extension.pair_eq_iff _ _).mpr ⟨0, ?_, ?_⟩
  · rw [map_zero]; change 0 = incl m a a - (incl m a a + 0); rw [add_zero, sub_self]
  · rw [map_zero, neg_zero]; change 0 = incl m b b - (0 + incl m b b); rw [zero_add, sub_self]

/-- The sum is the extension of the rule `m z = a + b`. -/
theorem add_ruled (a b : A) : (ruled hm a).add (ruled hm b) ≈ ruled hm (a + b) :=
  Setoid.symm (of_rule hm _ _ (OneRule.proj_new m a) (pair_rule hm a b))

theorem ext_add (a b : A) :
    (⟦ruled hm a⟧ + ⟦ruled hm b⟧ : Ext (ZMod m) A) = ⟦ruled hm (a + b)⟧ :=
  (add_mk _ _).trans (Quotient.sound (add_ruled hm a b))

/-- The sum of `k` copies belongs to the rule `m z = k a`. -/
theorem ext_nsmul (a : A) (k : ℕ) (hk : 1 ≤ k) :
    (k • ⟦ruled hm a⟧ : Ext (ZMod m) A) = ⟦ruled hm (k • a)⟧ := by
  induction k, hk using Nat.le_induction with
  | base => rw [one_nsmul, one_nsmul]
  | succ k _ ih => rw [succ_nsmul, ih, ext_add, succ_nsmul]

end Rules

/-! ### Step 3 -/

section General

variable {R : Type u} [CommRing R] {A C K P : Type w} [AddCommGroup A] [Module R A]
  [AddCommGroup C] [Module R C] [AddCommGroup K] [Module R K] [AddCommGroup P] [Module R P]
  {k : K →ₗ[R] P} {π : P →ₗ[R] C}

variable (k π) in
/-- The class of `S` is given by `u`. -/
def Rep (S : Extension R A C) (u : K →ₗ[R] A) : Prop := represents k π S.i S.p u

theorem exists_rep [Module.Projective R P] (ep : Exact k π) (S : Extension R A C) :
    ∃ u, Rep k π S u := ExactSequences.Extensions.lift k π ep S.i S.p S.inj S.exact S.surj

theorem rep_split [Module.Projective R P] (ep : Exact k π) (sp : Surjective π)
    {S : Extension R A C} {u : K →ₗ[R] A} (h : Rep k π S u) :
    S.Splits ↔ (restrictions k A).mkQ u = 0 :=
  ExactSequences.Extensions.split k π ep sp S.i S.p S.inj S.exact h

/-- If multiplication by `r` is `0` on `C`, then `r` times the class of `E` is the class of `Er`,
formed with the map `0`, which lifts to `E`. So `Er` splits, and the class is `0`. -/
theorem killed [Module.Projective R P] (ep : Exact k π) (sp : Surjective π) (r : R)
    (hr : ∀ c : C, r • c = 0) {S : Extension R A C} {u : K →ₗ[R] A} (h : Rep k π S u) :
    (restrictions k A).mkQ (Move.mul r (mul_comm r) A ∘ₗ u) = 0 := by
  have top := Move.scalar_top S.exact r (mul_comm r) ep h
  have spl := (Move.pull_split S.p (Move.mul r (mul_comm r) C)).mpr ⟨0, fun x => by
    rw [Move.mul_apply, hr, LinearMap.zero_apply, map_zero]⟩
  obtain ⟨h₁, h₂, -⟩ := Move.pull_extension S.inj S.exact S.surj (Move.mul r (mul_comm r) C)
  exact (ExactSequences.Extensions.split k π ep sp _ _ h₁ h₂ top).mp spl

/-- The extension with the inclusion `a ↦ -a`. -/
@[reducible] def negate (S : Extension R A C) : Extension R A C where
  E := S.E
  i := -S.i
  p := S.p
  inj := fun a b h => S.inj (neg_injective h)
  exact := fun e => (S.exact e).trans
    ⟨fun ⟨a, ha⟩ => ⟨-a, by rw [LinearMap.neg_apply, map_neg, neg_neg, ha]⟩,
      fun ⟨a, ha⟩ => ⟨-a, by rw [map_neg]; exact ha⟩⟩
  surj := S.surj

/-- Step 4. The same lift gives `-u`. -/
theorem negate_rep {S : Extension R A C} {u : K →ₗ[R] A} (h : Rep k π S u) :
    Rep k π (negate S) (-u) := by
  obtain ⟨φ, h₁, h₂⟩ := h
  refine ⟨φ, h₁, fun x => (h₂ x).trans ?_⟩
  change S.i (u x) = -S.i (-u x)
  rw [map_neg, neg_neg]

end General

theorem exists_presentation (R : Type u) [Ring R] (C : Type w) [AddCommGroup C] [Module R C] :
    Surjective (Finsupp.linearCombination R (id : C → C)) := fun x =>
  ⟨Finsupp.single x 1, by simp⟩

/-- The class of an extension in `Hom(K, A)` modulo restrictions, as an isomorphism of groups. -/
theorem exists_hom {A C : Type w} [AddCommGroup A] [AddCommGroup C] {K P : Type w} [AddCommGroup K]
    [AddCommGroup P] [Module.Projective ℤ P] {k : K →ₗ[ℤ] P} {π : P →ₗ[ℤ] C} (ik : Injective k)
    (ep : Exact k π) (sp : Surjective π) : ∃ c : Ext C A ≃+ ExtGroup k A,
      ∀ (S : Extension ℤ A C) (u : K →ₗ[ℤ] A), Rep k π S u →
        c ⟦S⟧ = (restrictions k A).mkQ u := by
  obtain ⟨c, hc⟩ := exists_classes (A := A) k π ik ep sp
  refine ⟨{ c with map_add' := ?_ }, hc⟩
  rintro ⟨S⟩ ⟨T⟩
  obtain ⟨u, hu⟩ := exists_rep ep S
  obtain ⟨v, hv⟩ := exists_rep ep T
  change c (⟦S⟧ + ⟦T⟧) = c ⟦S⟧ + c ⟦T⟧
  rw [add_mk, hc S u hu, hc T v hv, hc _ _ (represents_add k π S T hu hv), map_add]

/-- If multiplication by `n` is `0` on `C`, then `n` times the class of `E` is the class of `En`,
formed with the map `0`, which lifts to `E`; so it is `0`. -/
theorem nsmul_class {A C : Type w} [AddCommGroup A] [AddCommGroup C] (n : ℕ)
    (hn : ∀ c : C, n • c = 0) (S : Extension ℤ A C) : (n • ⟦S⟧ : Ext C A) = 0 := by
  let π := Finsupp.linearCombination ℤ (id : C → C)
  have sp := exists_presentation ℤ C
  have ep : Exact (LinearMap.ker π).subtype π := LinearMap.exact_subtype_ker_map π
  obtain ⟨c, hc⟩ := exists_hom (A := A) (LinearMap.ker π).injective_subtype ep sp
  obtain ⟨u, hu⟩ := exists_rep ep S
  have zero := killed ep sp (n : ℤ) (fun x => (natCast_zsmul x n).trans (hn x)) hu
  apply c.injective
  rw [map_nsmul, map_zero, hc S u hu, ← map_nsmul, ← zero]
  congr 1
  ext x
  exact (natCast_zsmul (u x) n).symm

/-! ### Step 4 -/

theorem negate_class {A C : Type w} [AddCommGroup A] [AddCommGroup C] (S : Extension ℤ A C) :
    (⟦negate S⟧ : Ext C A) = -⟦S⟧ := by
  let π := Finsupp.linearCombination ℤ (id : C → C)
  have ep : Exact (LinearMap.ker π).subtype π := LinearMap.exact_subtype_ker_map π
  obtain ⟨c, hc⟩ := exists_hom (A := A) (LinearMap.ker π).injective_subtype ep
    (exists_presentation ℤ C)
  obtain ⟨u, hu⟩ := exists_rep ep S
  apply c.injective
  rw [map_neg, hc S u hu, hc _ _ (negate_rep hu), map_neg]

/-- The zero of `Ext` is the class of the split extensions. -/
theorem zero_iff {A C : Type w} [AddCommGroup A] [AddCommGroup C] (S : Extension ℤ A C) :
    (⟦S⟧ : Ext C A) = 0 ↔ S.Splits := by
  let π := Finsupp.linearCombination ℤ (id : C → C)
  have sp := exists_presentation ℤ C
  have ep : Exact (LinearMap.ker π).subtype π := LinearMap.exact_subtype_ker_map π
  obtain ⟨c, hc⟩ := exists_hom (A := A) (LinearMap.ker π).injective_subtype ep sp
  obtain ⟨u, hu⟩ := exists_rep ep S
  rw [rep_split ep sp hu, ← hc S u hu]
  exact c.map_eq_zero_iff.symm

/-! ### The problem -/

/-- `ℤ` with `x`, `6x = a`. -/
abbrev six (a : ℤ) : Extension ℤ ℤ (ZMod 6) := ruled (by decide : 1 ≤ 6) a

/-- The extension of the rule `6x = a` splits if and only if `6` divides `a`. -/
theorem six_splits (a : ℤ) : (⟦six a⟧ : Ext (ZMod 6) ℤ) = 0 ↔ 6 ∣ a := by
  have zero : (⟦six 0⟧ : Ext (ZMod 6) ℤ) = 0 := by
    have := ext_add (by decide : 1 ≤ 6) (0 : ℤ) 0
    rw [add_zero] at this
    exact add_eq_left.mp this
  rw [← zero]
  refine ⟨fun h => ?_, fun ⟨c, hc⟩ => ?_⟩
  · obtain ⟨c, hc⟩ := (OneRule.equivalent_iff (by decide : 1 ≤ 6) a 0).mp (Quotient.exact h)
    exact ⟨c, by simpa using hc⟩
  · exact Quotient.sound ((OneRule.equivalent_iff (by decide : 1 ≤ 6) a 0).mpr
      ⟨c, by simpa using hc⟩)

/-- `x.mod.glue.sum.solution`. The sum of extensions is that of `mod.homological.baer-sum`, and
`Ext C A` is the group of the classes.
(a) In the sum of the extensions of the rules `6x = 2` and `6y = 3` the class `z` of `(x, y)` lies
over `1` and satisfies `6z = 5`. The sum is the extension of the rule `6z = 5`, its middle group is
isomorphic to `ℤ`, and only `0` has a finite order. The element `3x - 1` has the order `2` and lies
over `3`, and no `y'` over `3` makes the double of the class of `(3x - 1, y')` zero.
(b) The sum of `k ≥ 1` copies of the first extension belongs to the rule `6z = 2k`, and it splits if
and only if `3` divides `k`. So it splits for `k = 3` for the first time.
(c) If the abelian group `C` has `n` elements, `n` times every class of extensions of `C` by an
abelian group is `0`, that is, the class of the split extensions.
(d) The extension with the inclusion `a ↦ -a` represents the negative class: over every
commutative ring it is
given by `-u` if the extension is given by `u : K → A`; and over `ℤ` it is the negative in `Ext`. -/
theorem sum_solution :
    -- (a)
    (∃ z : ((six 2).add (six 3)).E,
      z = pair (six 2) (six 3) (new 6 2) (new 6 3) (same _ 2 3) ∧
      ((six 2).add (six 3)).p z = 1 ∧ (6 : ℤ) • z = ((six 2).add (six 3)).i 5) ∧
    (six 2).add (six 3) ≈ six 5 ∧ Nonempty (((six 2).add (six 3)).E ≃ₗ[ℤ] ℤ) ∧
    (∀ z : ((six 2).add (six 3)).E, IsOfFinAddOrder z ↔ z = 0) ∧
    (∃ t : (six 2).E, t = (3 : ℤ) • new 6 (2 : ℤ) - incl 6 (2 : ℤ) 1 ∧ addOrderOf t = 2 ∧
      (six 2).p t = 3 ∧ ∀ (y : (six 3).E) (h : (six 2).p t = (six 3).p y),
        (2 : ℤ) • pair (six 2) (six 3) t y h ≠ 0) ∧
    -- (b)
    (∀ k : ℕ, 1 ≤ k → (k • ⟦six 2⟧ : Ext (ZMod 6) ℤ) = ⟦six (2 * k)⟧ ∧
      ((six (2 * k)).Splits ↔ 3 ∣ k)) ∧
    IsLeast {k : ℕ | 1 ≤ k ∧ (k • ⟦six 2⟧ : Ext (ZMod 6) ℤ) = 0} 3 ∧
    -- (c)
    (∀ (A C : Type w) [AddCommGroup A] [AddCommGroup C] [Finite C],
      (∀ c : Ext C A, Nat.card C • c = 0) ∧
      ∀ S : Extension ℤ A C, (⟦S⟧ : Ext C A) = 0 ↔ S.Splits) ∧
    -- (d)
    (∀ (R : Type u) [CommRing R] (A C : Type w) [AddCommGroup A] [Module R A] [AddCommGroup C]
      [Module R C] (S : Extension R A C), (∀ a, (negate S).i a = S.i (-a)) ∧
        (∀ e, (negate S).p e = S.p e) ∧
        ∀ (K P : Type w) [AddCommGroup K] [Module R K] [AddCommGroup P] [Module R P]
          (k : K →ₗ[R] P) (π : P →ₗ[R] C) (u : K →ₗ[R] A),
          represents k π S.i S.p u → represents k π (negate S).i (negate S).p (-u)) ∧
    ∀ (A C : Type w) [AddCommGroup A] [AddCommGroup C] (S : Extension ℤ A C),
      (⟦negate S⟧ : Ext C A) = -⟦S⟧ := by
  have equiv : (six 2).add (six 3) ≈ six 5 := add_ruled _ 2 3
  obtain ⟨e⟩ : Nonempty (((six 2).add (six 3)).E ≃ₗ[ℤ] ℤ) := by
    obtain ⟨h, -⟩ := equiv
    obtain ⟨f⟩ := OneRule.integers (by decide : 1 ≤ 6) (5 : ℤ)
    have : Int.gcd 5 ((6 : ℕ) : ℤ) = 1 := by decide
    rw [this] at f
    have : Unique (ZMod 1) := inferInstanceAs (Unique (Fin 1))
    exact ⟨(h.trans f).trans (LinearEquiv.prodUnique (R := ℤ) (M := ℤ) (M₂ := ZMod 1))⟩
  have free : ∀ (z : ((six 2).add (six 3)).E) (n : ℤ), n ≠ 0 → n • z = 0 → z = 0 := by
    intro z n hn h
    have h : n * e z = 0 := by rw [← smul_eq_mul, ← map_smul, h, map_zero]
    exact e.injective (((mul_eq_zero.mp h).resolve_left hn).trans (map_zero e).symm)
  have multiples (k : ℕ) (hk : 1 ≤ k) :
      (k • ⟦six 2⟧ : Ext (ZMod 6) ℤ) = ⟦six (2 * k)⟧ := by
    rw [ext_nsmul _ _ k hk, nsmul_eq_mul, mul_comm]
  have split (k : ℕ) : (⟦six (2 * k)⟧ : Ext (ZMod 6) ℤ) = 0 ↔ 3 ∣ k := by
    rw [six_splits]
    omega
  -- the element `3x - 1`
  have lies : (six 2).p ((3 : ℤ) • new 6 (2 : ℤ) - incl 6 (2 : ℤ) 1) = 3 := by
    change proj 6 (2 : ℤ) _ = 3
    rw [map_sub, map_smul, OneRule.proj_new, OneRule.proj_incl]
    decide
  have three : (six 2).p ((3 : ℤ) • new 6 (2 : ℤ) - incl 6 (2 : ℤ) 1) ≠ 0 := by
    rw [lies]
    decide
  have double : 2 • ((3 : ℤ) • new 6 (2 : ℤ) - incl 6 (2 : ℤ) 1) = 0 := by
    have h := OneRule.rule 6 (2 : ℤ)
    have h' : incl 6 (2 : ℤ) 2 = (2 : ℤ) • incl 6 (2 : ℤ) 1 := by rw [← map_smul]; rfl
    rw [h'] at h
    rw [← natCast_zsmul, smul_sub, smul_smul]
    exact sub_eq_zero.mpr h
  refine ⟨⟨_, rfl, OneRule.proj_new 6 2, pair_rule _ 2 3⟩, equiv, ⟨e⟩, fun z => ⟨fun h => ?_, ?_⟩,
    ⟨_, rfl, ?_, ?_, fun y h => ?_⟩, fun k hk => ⟨multiples k hk, ?_⟩, ⟨⟨by decide, ?_⟩, ?_⟩,
    fun A C _ _ _ => ⟨?_, zero_iff⟩, fun R _ A C _ _ _ _ S => ⟨fun a => (map_neg S.i a).symm,
      fun _ => rfl, fun K P _ _ _ _ k π u => negate_rep⟩, fun A C _ _ => negate_class⟩
  · obtain ⟨n, hn, h⟩ := h.exists_nsmul_eq_zero
    exact free z n (by omega) (by rw [natCast_zsmul, h])
  · rintro rfl
    exact IsOfFinAddOrder.zero
  · exact addOrderOf_eq_prime double fun h0 => three (h0 ▸ map_zero _)
  · exact lies
  · intro h0
    have := congrArg ((six 2).add (six 3)).p (free _ 2 (by decide) h0)
    exact three (this.trans (map_zero _))
  · rw [← zero_iff, split]
  · rw [multiples 3 (by decide), split]
  · rintro k ⟨hk, h⟩
    rw [multiples k hk, split] at h
    exact Nat.le_of_dvd hk h
  · rintro ⟨S⟩
    exact nsmul_class _ (fun c => card_nsmul_eq_zero') S

end Arche.Lessons.Next.N9Extensions.SumSolution
