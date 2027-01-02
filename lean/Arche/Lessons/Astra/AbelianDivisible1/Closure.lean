import Arche.Lessons.Astra.AbelianDivisible1.Shared

namespace Arche.Lessons.Astra.AbelianDivisible1.Closure

open Shared
open scoped DirectSum

variable {A B ι : Type*} [AddCommGroup A] [AddCommGroup B]

theorem image (f : A →+ B) (hf : Function.Surjective f) (ha : Divisible A) :
    Divisible B := by
  intro n hn b
  obtain ⟨a, rfl⟩ := hf b
  obtain ⟨x, rfl⟩ := ha n hn a
  exact ⟨f x, (map_nsmul f n x).symm⟩

theorem quotient (N : AddSubgroup A) (ha : Divisible A) : Divisible (A ⧸ N) :=
  image (QuotientAddGroup.mk' N) QuotientAddGroup.mk_surjective ha

theorem generated (D : ι → AddSubgroup A) (h : ∀ i, Divisible (D i)) :
    Divisible (⨆ i, D i : AddSubgroup A) := by
  intro n hn x
  obtain ⟨y, hy⟩ : ∃ y : (⨆ i, D i : AddSubgroup A), n • y.val = x.val := by
    refine AddSubgroup.iSup_induction D
      (C := fun x => ∃ y : (⨆ i, D i : AddSubgroup A), n • y.val = x) x.property ?_ ?_ ?_
    · intro i a ha
      obtain ⟨z, hz⟩ := h i n hn ⟨a, ha⟩
      exact ⟨⟨z.val, (le_iSup D i) z.property⟩, congrArg Subtype.val hz⟩
    · exact ⟨0, smul_zero _⟩
    · rintro a b ⟨y, rfl⟩ ⟨z, rfl⟩
      exact ⟨y + z, smul_add n y.val z.val⟩
  exact ⟨y, Subtype.ext hy⟩

private theorem bezout {q t : ℕ} (h : q.Coprime t) {x : A} (hx : t • x = 0) :
    q • (q.gcdA t • x) = x := by
  have hz := Nat.gcd_eq_gcd_ab q t
  rw [h.gcd_eq_one, Nat.cast_one, mul_comm (t : ℤ)] at hz
  have he := congrArg (fun a : ℤ => a • x) hz
  simp only [one_smul, add_smul, mul_smul, natCast_zsmul, hx, smul_zero, add_zero] at he
  exact he.symm

theorem primary {p : ℕ} (hp : p.Prime) (hA : ∀ x : A, ∃ m : ℕ, p ^ m • x = 0) :
    (∀ q : ℕ, q.Prime → q ≠ p → Function.Bijective (fun x : A => q • x)) ∧
    (Divisible A ↔ Function.Surjective (fun x : A => p • x)) := by
  have aux (q : ℕ) (hq : q.Prime) (hne : q ≠ p) (x : A) :
      ∃ a : ℤ, q • (a • x) = x := by
    obtain ⟨m, hm⟩ := hA x
    exact ⟨_, bezout (((Nat.coprime_primes hq hp).mpr hne).pow_right m) hm⟩
  have bij (q : ℕ) (hq : q.Prime) (hne : q ≠ p) :
      Function.Bijective (fun x : A => q • x) := by
    constructor
    · intro x y h
      obtain ⟨a, ha⟩ := aux q hq hne (x-y)
      rw [smul_comm, smul_sub, show q • x = q • y from h, sub_self, smul_zero] at ha
      exact sub_eq_zero.mp ha.symm
    · intro x
      obtain ⟨a, ha⟩ := aux q hq hne x
      exact ⟨a • x, ha⟩
  refine ⟨bij, fun h => h p hp.pos, fun h => (primes A).mpr ?_⟩
  intro q hq
  by_cases he : q = p
  · exact he.symm ▸ h
  · exact (bij q hq he).2

theorem product (F : ι → Type*) [∀ i, AddCommGroup (F i)] :
    Divisible ((i : ι) → F i) ↔ ∀ i, Divisible (F i) := by
  classical
  constructor
  · intro h i
    exact image (Pi.evalAddMonoidHom F i) (fun x => ⟨Pi.single i x, Pi.single_eq_same _ _⟩) h
  · intro h n hn x
    choose y hy using fun i => h i n hn (x i)
    exact ⟨y, funext hy⟩

theorem sum (F : ι → Type*) [∀ i, AddCommGroup (F i)] :
    Divisible (⨁ i, F i) ↔ ∀ i, Divisible (F i) := by
  classical
  constructor
  · intro h i
    exact image (DFinsupp.evalAddMonoidHom i)
      (fun x => ⟨DirectSum.of F i x, DirectSum.of_eq_same i x⟩) h
  · intro h n hn x
    choose y hy using fun i => h i n hn (x i)
    refine ⟨DirectSum.mk F x.support (fun i => y i), DirectSum.ext ?_⟩
    intro i
    rw [DFinsupp.nsmul_apply]
    by_cases hi : i ∈ x.support
    · rw [DirectSum.mk_apply_of_mem hi]
      exact hy i
    · rw [DirectSum.mk_apply_of_notMem hi, smul_zero, DFinsupp.notMem_support_iff.mp hi]

theorem finite_trivial [Finite A] (ha : Divisible A) : Subsingleton A := by
  have all_zero (x : A) : x = 0 := by
    obtain ⟨y, rfl⟩ := ha (Nat.card A) Nat.card_pos x
    exact card_nsmul_eq_zero'
  exact ⟨fun x y => (all_zero x).trans (all_zero y).symm⟩

theorem fg_trivial [IsAddFG A] (ha : Divisible A) : Subsingleton A := by
  classical
  obtain ⟨s, κ, _, p, hp, e, ⟨iso⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  let C := ⨁ i, ZMod (p i ^ e i)
  have hs : s = 0 := by
    by_contra h
    let i : Fin s := ⟨0, Nat.pos_of_ne_zero h⟩
    let f : A →+ ℤ := (FunLike.evalAddMonoidHom (Fin s →₀ ℤ) i).comp
      ((AddMonoidHom.fst (Fin s →₀ ℤ) C).comp iso.toAddMonoidHom)
    have surj : Function.Surjective f := by
      intro z
      refine ⟨iso.symm (Finsupp.single i z, 0), ?_⟩
      change (iso (iso.symm (Finsupp.single i z, 0))).1 i = z
      rw [iso.apply_symm_apply, Finsupp.single_eq_same]
    obtain ⟨z, hz⟩ := image f surj ha 2 (by decide) 1
    change (2 : ℕ) • z = 1 at hz
    rw [two_nsmul] at hz
    omega
  subst s
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have : Finite C := Finite.of_injective
    (fun x : C => fun i => x i) (fun _ _ h => DirectSum.ext (congrFun h))
  have : Finite A := Finite.of_equiv _ iso.symm.toEquiv
  exact finite_trivial ha

theorem finite_nontrivial [Finite A] [Nontrivial A] : ¬ Divisible A :=
  fun h => not_subsingleton A (finite_trivial h)

theorem rat_quotient (N : AddSubgroup ℚ) : Divisible (ℚ ⧸ N) := by
  apply quotient N
  intro n hn x
  refine ⟨x / n, ?_⟩
  change n • (x / n) = x
  rw [nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]

/-- The five closure assertions, together with the rational quotient example. -/
theorem certificate (A B : Type*) [AddCommGroup A] [AddCommGroup B]
    (F : ι → Type*) [∀ i, AddCommGroup (F i)] :
    (∀ f : A →+ B, Function.Surjective f → Divisible A → Divisible B) ∧
    (∀ N : AddSubgroup A, Divisible A → Divisible (A ⧸ N)) ∧
    (Divisible ((i : ι) → F i) ↔ ∀ i, Divisible (F i)) ∧
    (Divisible (⨁ i, F i) ↔ ∀ i, Divisible (F i)) ∧
    (∀ D : ι → AddSubgroup A, (∀ i, Divisible (D i)) →
      Divisible (⨆ i, D i : AddSubgroup A)) ∧
    (∀ p : ℕ, p.Prime → (∀ x : A, ∃ m : ℕ, p ^ m • x = 0) →
      (∀ q : ℕ, q.Prime → q ≠ p → Function.Bijective (fun x : A => q • x)) ∧
      (Divisible A ↔ Function.Surjective (fun x : A => p • x))) ∧
    (IsAddFG A → Divisible A → Subsingleton A) ∧
    (Finite A → Nontrivial A → ¬ Divisible A) ∧
    (∀ N : AddSubgroup ℚ, Divisible (ℚ ⧸ N)) :=
  ⟨image, quotient, product F, sum F, generated, fun _ => primary,
    fun _ => fg_trivial, fun _ _ => finite_nontrivial, rat_quotient⟩

end Arche.Lessons.Astra.AbelianDivisible1.Closure
