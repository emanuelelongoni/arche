import Arche.Lessons.GroupProofs.ExtensionsCohomology2.Shared
import Arche.Lessons.GroupProofs.ExtensionsCohomology2.FreeQuotient

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! The statement of the theorem on `H²` of a finite cyclic group, and what both of its proofs use:
the class of a split extension, and the passage from an isomorphism `[f] ↦ Φ(f) + N(A)` to the
whole statement. -/

namespace Arche.Lessons.GroupProofs.ExtensionsCohomology2.CyclicQuotient

open Arche.Sections Arche.Lessons.LowDegree.BaerSum Shared Finset

noncomputable section

universe u v w u' v'

section Split
variable {Q : Type u} {A : Type v} {G : Type w} [Group Q] [AddCommGroup A] [DistribMulAction Q A]
  [Group G]

/-- The factor set of a homomorphic section is zero, so a split extension has class zero. -/
theorem class_of_splitting (S : GroupExtension (Multiplicative A) G Q) [Acts S]
    (s : S.Splitting) : cls S = 0 := by
  have h1 : s.toSection 1 = 1 := s.map_one'
  rw [anySection s.toSection h1, ← QuotientAddGroup.mk_zero]
  refine congrArg _ (Subtype.ext (funext fun x => funext fun y => ?_))
  change factor s.toSection x y = 0
  apply inj (S := S)
  rw [entry, inc_zero]
  have : s.toSection (x * y) = s.toSection x * s.toSection y := s.map_mul' x y
  rw [this, mul_inv_cancel]

/-- The class of the group of a cocycle. -/
theorem class_twist (f : Z2 Q A) : cls (Twist.ext' f) = (f : H2 Q A) := by
  rw [anySection (Twist.sect f) rfl]
  exact congrArg _ (Subtype.ext (funext fun x => funext fun y => Twist.factor_eq f x y))

/-- For an infinite cyclic group every extension splits, so `H²` is zero. -/
theorem infinite_cyclic [Infinite Q] (t : Q) (ht : ∀ q, q ∈ Subgroup.zpowers t) (h : H2 Q A) :
    h = 0 := by
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective h
  obtain ⟨b, hb⟩ := FreeQuotient.basis_of_infinite_cyclic t ht
  rw [← class_twist f]
  exact class_of_splitting _ (FreeQuotient.liftBasis _ b (fun _ => Twist.sect f (b ()))
    fun x => (Twist.sect f).rightHom_section _)

end Split

variable {Q : Type u} {A : Type v} [Group Q] [AddCommGroup A] [DistribMulAction Q A] [Finite Q]
  {t : Q}

/-- The theorem on `H²` of a finite cyclic group `Q` with generator `t` and order `n = |Q|`, for a
`Q`-module `A`. Here `fixed A t` is `A^Q`, `norm t` is `N`, `normRange A t` is `N(A)` as a subgroup
of `A^Q`, `inc S` is the inclusion of `A` in the middle group, `Acts S` says that the extension has
the given action, `cls S` is its class, and `carryCocycle ht a` is `f_a`. -/
structure Statement (ht : ∀ q : Q, q ∈ Subgroup.zpowers t) : Prop where
  /-- An element fixed by `t` is fixed by all of `Q`. -/
  fixed_all : ∀ a : A, a ∈ fixed A t ↔ ∀ q : Q, q • a = a
  /-- The homomorphism `N` is given by the sum of the text. -/
  norm_sum : ∀ a : A, norm t a = ∑ i ∈ range (Nat.card Q), t ^ i • a
  /-- `N(A) ≤ A^Q`. -/
  norm_fixed : ∀ a : A, norm t a ∈ fixed A t
  /-- Item 1: the `n`-th power of a lift, the change of the lift, and the coset. -/
  lift : ∀ {G : Type w} [Group G] (S : GroupExtension (Multiplicative A) G Q) [Acts S] (g : G),
    S.rightHom g = t → ∃ a : fixed A t, g ^ Nat.card Q = inc S a.1 ∧
      (∀ b : A, (inc S b * g) ^ Nat.card Q = inc S (a.1 + norm t b)) ∧
      ∀ (g' : G) (a' : fixed A t), S.rightHom g' = t → g' ^ Nat.card Q = inc S a'.1 →
        (a' : fixed A t ⧸ normRange A t) = a
  /-- The homomorphism `Φ : Z² → A^Q` is given by the sum of the text. -/
  phi_sum : ∀ f : Z2 Q A, (phi t f).1 = ∑ k ∈ Ico 1 (Nat.card Q), f.1 (t ^ k) t
  /-- Item 2: `f ↦ Φ(f) + N(A)` is surjective. -/
  surjective : Function.Surjective ((QuotientAddGroup.mk' (normRange A t)).comp (phi t))
  /-- Item 2: its kernel is `B²`. -/
  kernel : ((QuotientAddGroup.mk' (normRange A t)).comp (phi t)).ker = B2 Q A
  /-- Item 2: the induced isomorphism; its values on extensions and on carry cocycles. -/
  iso : ∃ e : H2 Q A ≃+ fixed A t ⧸ normRange A t, (∀ f : Z2 Q A, e f = phi t f) ∧
    (∀ {G : Type w} [Group G] (S : GroupExtension (Multiplicative A) G Q) [Acts S] (g : G)
      (a : fixed A t), S.rightHom g = t → g ^ Nat.card Q = inc S a.1 → e (cls S) = a) ∧
    ∀ a : fixed A t, e (carryCocycle ht a) = a
  /-- Item 3: the values of `f_a`, which is a normalised cocycle by its type. -/
  carry_value : ∀ (a : fixed A t) (i j : ℕ), i < Nat.card Q → j < Nat.card Q →
    (carryCocycle ht a).1 (t ^ i) (t ^ j) = if Nat.card Q ≤ i + j then a.1 else 0
  /-- Item 3: `f_a + f_b = f_{a + b}`. -/
  carry_add : ∀ a b : fixed A t, carryCocycle ht a + carryCocycle ht b = carryCocycle ht (a + b)
  /-- Item 3: every class is the class of a carry cocycle. -/
  carry_every : ∀ h : H2 Q A, ∃ a : fixed A t, h = carryCocycle ht a
  /-- Item 3: when two carry cocycles have the same class. -/
  carry_eq : ∀ a b : fixed A t, (carryCocycle ht a : H2 Q A) = carryCocycle ht b ↔
    ∃ c : A, norm t c = a.1 - b.1

theorem mk_eq_of_sub {a b : fixed A t} (h : a - b ∈ normRange A t) :
    (a : fixed A t ⧸ normRange A t) = b := by
  rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub]
  exact (QuotientAddGroup.eq_zero_iff _).2 h

/-- Everything follows from an isomorphism `[f] ↦ Φ(f) + N(A)` and the formulas for lifts, norms
and carries. -/
theorem assemble (ht : ∀ q : Q, q ∈ Subgroup.zpowers t)
    (e : H2 Q A ≃+ fixed A t ⧸ normRange A t) (he : ∀ f : Z2 Q A, e f = phi t f) :
    Statement.{u, v, w} (A := A) ht := by
  have hc (a : fixed A t) : e (carryCocycle ht a) = a := by
    rw [he]; exact mk_eq_of_sub (phi_carry_sub ht a)
  have hl {G : Type w} [Group G] (S : GroupExtension (Multiplicative A) G Q) [Acts S] (g : G)
      (hg : S.rightHom g = t) : ∃ a : fixed A t, g ^ Nat.card Q = inc S a.1 ∧
      (∀ b : A, (inc S b * g) ^ Nat.card Q = inc S (a.1 + norm t b)) ∧
      ∀ (g' : G) (a' : fixed A t), S.rightHom g' = t → g' ^ Nat.card Q = inc S a'.1 →
        (a' : fixed A t ⧸ normRange A t) = a := by
    obtain ⟨a, ha⟩ := lift_power S hg
    have change (b : A) : (inc S b * g) ^ Nat.card Q = inc S (a.1 + norm t b) := by
      rw [change_lift S hg, ha, ← inc_add, add_comm]
    refine ⟨a, ha, change, fun g' a' hg' ha' => ?_⟩
    obtain ⟨b, hb⟩ := LowDegree.BaerSum.kernel S (e := g' * g⁻¹) (by rw [map_mul, map_inv, hg, hg',
      mul_inv_cancel])
    have hb' : g' = inc S b * g := by rw [hb, inv_mul_cancel_right]
    apply mk_eq_of_sub
    refine ⟨b, ?_⟩
    rw [hb', change] at ha'
    have := inj ha'
    change norm t b = a'.1 - a.1
    rw [← this, add_sub_cancel_left]
  refine ⟨fixed_iff ht, partialNorm_apply t _, norm_mem, hl, fun _ => rfl, ?_, ?_,
    ⟨e, he, ?_, hc⟩, carryCocycle_pow ht, fun a b => (map_add (carryCocycle ht) a b).symm, ?_, ?_⟩
  · intro x
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨carryCocycle ht a, (he _).symm.trans (hc a)⟩
  · ext f
    rw [AddMonoidHom.mem_ker, ← QuotientAddGroup.eq_zero_iff, ← map_eq_zero_iff e e.injective, he]
    rfl
  · intro G _ S _ g a hg ha
    obtain ⟨s, hs⟩ := normalised S
    obtain ⟨a₀, -, -, h₀⟩ := hl S (s t) (s.rightHom_section t)
    rw [anySection s hs, he, h₀ g a hg ha]
    exact h₀ (s t) _ (s.rightHom_section t) (section_card S s hs)
  · intro h
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (e h)
    exact ⟨a, e.injective (ha.symm.trans (hc a).symm)⟩
  · intro a b
    rw [← e.injective.eq_iff, hc, hc, ← sub_eq_zero, ← QuotientAddGroup.mk_sub,
      QuotientAddGroup.eq_zero_iff]
    rfl

end

end Arche.Lessons.GroupProofs.ExtensionsCohomology2.CyclicQuotient
