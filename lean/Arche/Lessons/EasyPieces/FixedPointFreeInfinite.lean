import Mathlib

/-! Certificate of `grp.homs.false-fixed-point-free-infinite.witness`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/

namespace Arche.Lessons.EasyPieces.FixedPointFreeInfinite

/-- The additive automorphism `a ↦ -a` of `ℤ`. -/
def negAut : ℤ ≃+ ℤ := AddEquiv.neg ℤ

/-- The map `a ↦ -a + f(a)` from the entry. -/
def phi : ℤ → ℤ := fun a => -a + negAut a

lemma negAut_apply (a : ℤ) : negAut a = -a := rfl

lemma negAut_fixes_only_zero (a : ℤ) : negAut a = a ↔ a = 0 := by
  rw [negAut_apply]
  omega

lemma negAut_self_compose : negAut.trans negAut = AddEquiv.refl ℤ := by
  ext
  simp [negAut_apply]

lemma negAut_apply_twice (a : ℤ) : negAut (negAut a) = a := by
  simp [negAut_apply]

lemma phi_apply (a : ℤ) : phi a = -2 * a := by
  rw [phi, negAut_apply]
  ring

lemma phi_injective : Function.Injective phi := by
  intro a b h
  rw [phi_apply, phi_apply] at h
  omega

lemma phi_range_eq_even (y : ℤ) :
    (∃ a : ℤ, phi a = y) ↔ ∃ k : ℤ, y = 2 * k := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨-a, ?_⟩
    rw [phi_apply]
    ring
  · rintro ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    rw [phi_apply]
    ring

lemma one_not_in_phi_range : ¬ ∃ a : ℤ, phi a = 1 := by
  rintro ⟨a, ha⟩
  rw [phi_apply] at ha
  omega

lemma phi_not_surjective : ¬ Function.Surjective phi := by
  intro h
  obtain ⟨a, ha⟩ := h 1
  exact one_not_in_phi_range ⟨a, ha⟩

/-- For an arbitrary group and automorphism, a fibre of `x ↦ x⁻¹ f x` is a right
coset of the fixed-point set of `f`. -/
lemma phi_fibre_eq_rightCoset (G : Type) [Group G] (f : G ≃* G) (x z : G) :
    z⁻¹ * f z = x⁻¹ * f x ↔
      ∃ h : G, f h = h ∧ z = h * x := by
  constructor
  · intro hφ
    have hfz : f z = z * x⁻¹ * f x := by
      have h1 := congrArg (fun t => z * t) hφ
      simpa [mul_assoc] using h1
    have hfix : f (z * x⁻¹) = z * x⁻¹ := by
      calc
        f (z * x⁻¹) = f z * (f x)⁻¹ := by simp
        _ = (z * x⁻¹ * f x) * (f x)⁻¹ := by rw [hfz]
        _ = z * x⁻¹ := by group
    exact ⟨z * x⁻¹, hfix, by group⟩
  · rintro ⟨h, hh, rfl⟩
    calc
      (h * x)⁻¹ * f (h * x) = (x⁻¹ * h⁻¹) * (f h * f x) := by simp
      _ = (x⁻¹ * h⁻¹) * (h * f x) := by rw [hh]
      _ = x⁻¹ * f x := by group

/-- Injectivity of `x ↦ x⁻¹ f x` needs no finiteness assumption. -/
lemma general_phi_injective (G : Type) [Group G] (f : G ≃* G)
    (hfix : ∀ x : G, f x = x → x = 1) :
    Function.Injective (fun x : G => x⁻¹ * f x) := by
  intro x z hxz
  obtain ⟨h, hh, hzx⟩ :=
    (phi_fibre_eq_rightCoset G f x z).mp (by simpa [eq_comm] using hxz)
  have hh1 : h = 1 := hfix h hh
  rw [hh1, one_mul] at hzx
  exact hzx.symm

lemma negAut_refutes_additive_claim :
    ¬ ∀ (G : Type) [AddGroup G] (f : G ≃+ G),
        (∀ x : G, f x = x → x = 0) →
        Function.Surjective (fun x : G => -x + f x) := by
  intro h
  have hfix : ∀ x : ℤ, negAut x = x → x = 0 :=
    fun x => (negAut_fixes_only_zero x).mp
  obtain ⟨a, ha⟩ := h ℤ negAut hfix 1
  change -a + negAut a = 1 at ha
  change -a + -a = 1 at ha
  omega

/-- The corresponding multiplicative automorphism on `Multiplicative ℤ`. -/
def negMulAut : Multiplicative ℤ ≃* Multiplicative ℤ :=
  (AddEquiv.toMultiplicative (G := ℤ) (H := ℤ)) negAut

lemma negMulAut_ofAdd (n : ℤ) :
    negMulAut (Multiplicative.ofAdd n) = Multiplicative.ofAdd (-n) := by
  rfl

lemma negMulAut_fixes_only_one (x : Multiplicative ℤ) :
    negMulAut x = x → x = 1 := by
  induction x using Multiplicative.rec with
  | ofAdd n =>
      intro hx
      rw [negMulAut_ofAdd] at hx
      have hn : -n = n := Multiplicative.ofAdd.injective hx
      have hzero : n = 0 := by omega
      subst hzero
      rfl

lemma negMulAut_refutes_multiplicative_claim_surj :
    ¬ ∀ (G : Type) [Group G] (f : G ≃* G),
        (∀ x : G, f x = x → x = 1) →
        Function.Surjective (fun x : G => x⁻¹ * f x) := by
  intro h
  obtain ⟨x, hx⟩ := h (Multiplicative ℤ) negMulAut
    negMulAut_fixes_only_one (Multiplicative.ofAdd (1 : ℤ))
  induction x using Multiplicative.rec with
  | ofAdd n =>
      simp only [negMulAut_ofAdd] at hx
      change Multiplicative.ofAdd (-n) * Multiplicative.ofAdd (-n) =
        Multiplicative.ofAdd (1 : ℤ) at hx
      have h' : -n + -n = (1 : ℤ) :=
        Multiplicative.ofAdd.injective (by simpa using hx)
      omega

lemma negMulAut_refutes_multiplicative_claim_bijective :
    ¬ ∀ (G : Type) [Group G] (f : G ≃* G),
        (∀ x : G, f x = x → x = 1) →
        Function.Bijective (fun x : G => x⁻¹ * f x) := by
  intro h
  have hsurj : ∀ (G : Type) [Group G] (f : G ≃* G),
      (∀ x : G, f x = x → x = 1) →
      Function.Surjective (fun x : G => x⁻¹ * f x) :=
    fun G _ f hf => (h G f hf).2
  exact negMulAut_refutes_multiplicative_claim_surj hsurj

lemma int_infinite : Infinite ℤ := inferInstance

lemma int_not_finite : ¬ Finite ℤ := (inferInstance : Infinite ℤ).not_finite

theorem main :
    (∀ a : ℤ, negAut a = -a) ∧
    (∀ a : ℤ, negAut a = a ↔ a = 0) ∧
    (∀ a : ℤ, phi a = -2 * a) ∧
    Function.Injective phi ∧
    (∀ y : ℤ, (∃ a : ℤ, phi a = y) ↔ ∃ k : ℤ, y = 2 * k) ∧
    (¬ ∃ a : ℤ, phi a = 1) ∧
    (¬ Function.Surjective phi) ∧
    negAut.trans negAut = AddEquiv.refl ℤ ∧
    (∀ a : ℤ, negAut (negAut a) = a) ∧
    (∀ a b : ℤ, a + b = b + a) ∧
    Infinite ℤ ∧
    ¬ Finite ℤ ∧
    (∀ (G : Type) [Group G] (f : G ≃* G) (x z : G),
        z⁻¹ * f z = x⁻¹ * f x ↔
          ∃ h : G, f h = h ∧ z = h * x) ∧
    (∀ (G : Type) [Group G] (f : G ≃* G),
        (∀ x : G, f x = x → x = 1) →
        Function.Injective (fun x : G => x⁻¹ * f x)) ∧
    (¬ ∀ (G : Type) [AddGroup G] (f : G ≃+ G),
        (∀ x : G, f x = x → x = 0) →
        Function.Surjective (fun x : G => -x + f x)) ∧
    (¬ ∀ (G : Type) [Group G] (f : G ≃* G),
        (∀ x : G, f x = x → x = 1) →
        Function.Surjective (fun x : G => x⁻¹ * f x)) ∧
    (¬ ∀ (G : Type) [Group G] (f : G ≃* G),
        (∀ x : G, f x = x → x = 1) →
        Function.Bijective (fun x : G => x⁻¹ * f x)) := by
  refine ⟨negAut_apply, negAut_fixes_only_zero, phi_apply, phi_injective,
    phi_range_eq_even, one_not_in_phi_range, phi_not_surjective,
    negAut_self_compose, negAut_apply_twice, add_comm, int_infinite,
    int_not_finite, phi_fibre_eq_rightCoset, general_phi_injective,
    negAut_refutes_additive_claim,
    negMulAut_refutes_multiplicative_claim_surj,
    negMulAut_refutes_multiplicative_claim_bijective⟩

end Arche.Lessons.EasyPieces.FixedPointFreeInfinite
