import Arche.Developments.LagrangeEqualCosets.Claim4
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Group

set_option autoImplicit false

namespace Arche.Drills.Claims.Cosets

open Pointwise Arche.Developments.LagrangeEqualCosets.Shared

/-!
Certificates for claims of `docs/proposals/mastery/claims.yaml` that say what a coset is:
`only-cosets`, `left-is-right`, `coset-without-subgroup`, `not-a-fibre`, `never-overlap` and
`odd-integers`; and for remarks of the pages: `conjugates`, `right_mirror` and
`disjoint_iff_criterion`. The left coset `gH` is `g • H`, and the right coset `Hg` is the image of `H` under
`h ↦ hg`. The proofs are those of the pages.
-/

/-- The claim `only-cosets`: an equivalence relation that multiplication on the left respects has a
subgroup `H` as the class of `e` and the left cosets of `H` as its classes; and each subgroup gives
such a relation, with `aH` as the class of `a`. -/
theorem only_cosets (G : Type*) [Group G] :
    (∀ r : G → G → Prop, Equivalence r → (∀ a b g : G, r a b → r (g * a) (g * b)) →
      ∃ H : Subgroup G, (H : Set G) = {x | r x 1} ∧ ∀ a : G, {b | r b a} = a • (H : Set G)) ∧
    ∀ H : Subgroup G,
      Equivalence (fun a b : G => a • (H : Set G) = b • (H : Set G)) ∧
      (∀ a b g : G, a • (H : Set G) = b • (H : Set G) →
        (g * a) • (H : Set G) = (g * b) • (H : Set G)) ∧
      ∀ a : G, {b : G | b • (H : Set G) = a • (H : Set G)} = a • (H : Set G) := by
  refine ⟨fun r eqv left => ?_, fun H => ⟨⟨fun _ => rfl, Eq.symm, Eq.trans⟩, ?_, ?_⟩⟩
  · refine ⟨{
      carrier := {x | r x 1}
      one_mem' := eqv.refl 1
      mul_mem' := fun {k h} hk hh => by
        have := left h 1 k hh
        rw [mul_one] at this
        exact eqv.trans this hk
      inv_mem' := fun {h} hh => by
        have := left h 1 h⁻¹ hh
        rw [mul_one, inv_mul_cancel] at this
        exact eqv.symm this }, rfl, fun a => ?_⟩
    ext b
    rw [mem_translate]
    constructor
    · intro h
      have := left b a a⁻¹ h
      rwa [inv_mul_cancel] at this
    · intro h
      have := left (a⁻¹ * b) 1 a h
      rwa [mul_inv_cancel_left, mul_one] at this
  · intro a b g h
    rw [mul_smul, mul_smul, h]
  · intro a
    ext b
    exact eq_comm.trans (coset_eq_iff H a b)

/-- The claim `left-is-right`: `gH = Kg` for the subgroup `K = gHg⁻¹`, and for no other. -/
theorem left_is_right (G : Type*) [Group G] (H : Subgroup G) (g : G) :
    (∃ K : Subgroup G, (K : Set G) = (fun h => g * h * g⁻¹) '' H ∧
      g • (H : Set G) = (fun k => k * g) '' K) ∧
    ∀ K : Subgroup G, g • (H : Set G) = (fun k => k * g) '' K →
      (K : Set G) = (fun h => g * h * g⁻¹) '' H := by
  constructor
  · refine ⟨H.map (MulAut.conj g).toMonoidHom, rfl, ?_⟩
    ext x
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨g * h * g⁻¹, ⟨h, hh, rfl⟩, inv_mul_cancel_right _ _⟩
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨h, hh, (inv_mul_cancel_right _ _).symm⟩
  · intro K e
    ext k
    constructor
    · intro hk
      have : k * g ∈ g • (H : Set G) := e ▸ ⟨k, hk, rfl⟩
      obtain ⟨h, hh, e'⟩ := this
      exact ⟨h, hh, by simp only [smul_eq_mul] at e'; simp [e']⟩
    · rintro ⟨h, hh, rfl⟩
      have : g * h ∈ (fun k => k * g) '' (K : Set G) := e ▸ ⟨h, hh, rfl⟩
      obtain ⟨k, hk, e'⟩ := this
      have : g * h * g⁻¹ = k := by rw [← e']; exact mul_inv_cancel_right k g
      show g * h * g⁻¹ ∈ K
      rw [this]
      exact hk

/-- The subgroup is found again from its coset: if `s` lies in `gH`, then `s⁻¹(gH) = H`. -/
theorem recover {G : Type*} [Group G] (H : Subgroup G) (g s : G) (hs : s ∈ g • (H : Set G)) :
    s⁻¹ • (g • (H : Set G)) = H := by
  rw [(coset_eq_iff H g s).2 hs, inv_smul_smul]

/-- The claim `coset-without-subgroup`. The last part says that `s⁻¹S` is the subgroup of which `S`
is a left coset, for every `s` in `S`. -/
theorem coset_without_subgroup (G : Type*) [Group G] (S : Set G) (ne : S.Nonempty) :
    ((∃ (H : Subgroup G) (g : G), S = g • (H : Set G)) ↔
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a * b⁻¹ * c ∈ S) ∧
    ((∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a * b⁻¹ * c ∈ S) →
      ∀ s ∈ S, ∃ H : Subgroup G, (H : Set G) = s⁻¹ • S ∧ S = s • (H : Set G)) ∧
    ∀ (H : Subgroup G) (g : G), S = g • (H : Set G) → ∀ s ∈ S, s⁻¹ • S = H := by
  have main (cl : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a * b⁻¹ * c ∈ S) (s : G) (hs : s ∈ S) :
      ∃ H : Subgroup G, (H : Set G) = s⁻¹ • S ∧ S = s • (H : Set G) := by
    have mem (x : G) : x ∈ s⁻¹ • S ↔ s * x ∈ S := by rw [mem_translate, inv_inv]
    refine ⟨{
      carrier := s⁻¹ • S
      one_mem' := by rw [mem, mul_one]; exact hs
      mul_mem' := fun {x y} hx hy => by
        rw [mem] at *
        have := cl _ hx _ hs _ hy
        rwa [show s * x * s⁻¹ * (s * y) = s * (x * y) by group] at this
      inv_mem' := fun {x} hx => by
        rw [mem] at *
        have := cl _ hs _ hx _ hs
        rwa [show s * (s * x)⁻¹ * s = s * x⁻¹ by group] at this }, rfl, ?_⟩
    exact (smul_inv_smul s S).symm
  refine ⟨⟨?_, fun cl => ?_⟩, main, ?_⟩
  · rintro ⟨H, g, rfl⟩ a ha b hb c hc
    rw [mem_translate] at *
    have := H.mul_mem (H.mul_mem ha (H.inv_mem hb)) hc
    rwa [show g⁻¹ * a * (g⁻¹ * b)⁻¹ * (g⁻¹ * c) = g⁻¹ * (a * b⁻¹ * c) by group] at this
  · obtain ⟨s, hs⟩ := ne
    obtain ⟨H, -, e⟩ := main cl s hs
    exact ⟨H, s, e⟩
  · rintro H g rfl s hs
    exact recover H g s hs

/-- The fibre of a homomorphism `f` over `f(a)` is `a · ker f`. -/
theorem fibre {G K : Type*} [Group G] [Group K] (f : G →* K) (a : G) :
    f ⁻¹' {f a} = a • (f.ker : Set G) := by
  ext x
  rw [mem_translate]
  show f x = f a ↔ f (a⁻¹ * x) = 1
  rw [map_mul, map_inv, inv_mul_eq_one, eq_comm]

/-- The claim `not-a-fibre`. -/
theorem not_a_fibre (G : Type*) [Group G] :
    (∀ (K : Type*) [Group K] (f : G →* K) (y : K), (f ⁻¹' {y}).Nonempty →
      ∃ a : G, f ⁻¹' {y} = a • (f.ker : Set G)) ∧
    ∀ H : Subgroup G, ¬ H.Normal →
      ∀ (a : G) (K : Type*) [Group K] (f : G →* K) (y : K), a • (H : Set G) ≠ f ⁻¹' {y} := by
  constructor
  · rintro K _ f y ⟨a, rfl⟩
    exact ⟨a, fibre f a⟩
  · intro H nn a K _ f y e
    have ha : f a = y := by
      have : a ∈ f ⁻¹' {y} := e ▸ self_mem H a
      exact this
    subst ha
    rw [fibre] at e
    have : H = f.ker := SetLike.coe_injective (smul_left_cancel a e)
    exact nn (this ▸ f.normal_ker)

/-- The claim `never-overlap`. The case in which `S` contains `e` is the claim `m4` of the reading. -/
theorem never_overlap (G : Type*) [Group G] (S : Set G) :
    (S.Nonempty →
      ((∀ a b : G, a • S = b • S ∨ Disjoint (a • S) (b • S)) ↔
        ∃ (H : Subgroup G) (g : G), S = g • (H : Set G))) ∧
    ((1 : G) ∈ S →
      ((∀ a b : G, a • S = b • S ∨ Disjoint (a • S) (b • S)) ↔
        ∃ H : Subgroup G, (H : Set G) = S)) := by
  have contains (T : Set G) (h1 : (1 : G) ∈ T) :
      (∀ a b : G, a • T = b • T ∨ Disjoint (a • T) (b • T)) ↔ ∃ H : Subgroup G, (H : Set G) = T := by
    rw [Arche.Developments.LagrangeEqualCosets.Claim4.certificate G T h1]
    refine forall₂_congr fun a b => ?_
    rw [← Set.not_disjoint_iff_nonempty_inter]
    tauto
  refine ⟨?_, contains S⟩
  rintro ⟨s, hs⟩
  -- `S' = s⁻¹S` contains `e` and has the same translates as `S`
  have h1 : (1 : G) ∈ s⁻¹ • S := ⟨s, hs, inv_mul_cancel s⟩
  have same : (∀ a b : G, a • S = b • S ∨ Disjoint (a • S) (b • S)) ↔
      ∀ a b : G, a • (s⁻¹ • S) = b • (s⁻¹ • S) ∨ Disjoint (a • (s⁻¹ • S)) (b • (s⁻¹ • S)) := by
    constructor
    · intro h a b
      rw [← mul_smul, ← mul_smul]
      exact h _ _
    · intro h a b
      have := h (a * s) (b * s)
      rwa [mul_smul, mul_smul, smul_inv_smul] at this
  rw [same, contains _ h1]
  constructor
  · rintro ⟨H, e⟩
    exact ⟨H, s, by rw [e, smul_inv_smul]⟩
  · rintro ⟨H, g, rfl⟩
    exact ⟨H, (recover H g s hs).symm⟩

/-- The set of odd integers. -/
def O : Set ℤ := {n | n % 2 = 1}

/-- `x` lies in `n + O` exactly when `x - n` is odd. -/
theorem mem_shift (n x : ℤ) : x ∈ n +ᵥ O ↔ (x - n) % 2 = 1 := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem]
  show (-n + x) % 2 = 1 ↔ _
  omega

/-- The claim `odd-integers`. -/
theorem odd_integers :
    (∀ n : ℤ, n % 2 = 0 → n +ᵥ O = O) ∧
    (∀ n : ℤ, n % 2 = 1 → n +ᵥ O = {x | x % 2 = 0}) ∧
    Set.range (fun n : ℤ => n +ᵥ O) = {O, {x : ℤ | x % 2 = 0}} ∧
    Disjoint O {x : ℤ | x % 2 = 0} ∧ O ∪ {x : ℤ | x % 2 = 0} = Set.univ ∧
    (∀ a : ℤ, {b : ℤ | b +ᵥ O = a +ᵥ O} = {b : ℤ | b % 2 = a % 2}) ∧
    (∀ a : ℤ, {b : ℤ | b +ᵥ O = a +ᵥ O} ≠ a +ᵥ O) ∧
    ∀ a : ℤ, a ∉ a +ᵥ O := by
  have even (n : ℤ) (h : n % 2 = 0) : n +ᵥ O = O := by
    ext x
    rw [mem_shift]
    show _ ↔ x % 2 = 1
    omega
  have odd (n : ℤ) (h : n % 2 = 1) : n +ᵥ O = {x | x % 2 = 0} := by
    ext x
    rw [mem_shift]
    show _ ↔ x % 2 = 0
    omega
  have out (a : ℤ) : a ∉ a +ᵥ O := by
    rw [mem_shift]
    omega
  refine ⟨even, odd, ?_, ?_, ?_, ?_, ?_, out⟩
  · ext T
    constructor
    · rintro ⟨n, rfl⟩
      rcases Int.emod_two_eq_zero_or_one n with h | h
      · exact Or.inl (even n h)
      · exact Or.inr (odd n h)
    · rintro (rfl | rfl)
      · exact ⟨0, even 0 rfl⟩
      · exact ⟨1, odd 1 rfl⟩
  · rw [Set.disjoint_left]
    intro x (h : x % 2 = 1) (h' : x % 2 = 0)
    omega
  · ext x
    exact iff_true_intro (Int.emod_two_eq_zero_or_one x).symm
  · intro a
    ext b
    constructor
    · intro (h : b +ᵥ O = a +ᵥ O)
      have := (mem_shift b (b + 1)).2 (by omega)
      rw [h, mem_shift] at this
      show b % 2 = a % 2
      omega
    · intro (h : b % 2 = a % 2)
      show b +ᵥ O = a +ᵥ O
      ext x
      rw [mem_shift, mem_shift]
      omega
  · intro a e
    exact out a (e ▸ (rfl : a +ᵥ O = a +ᵥ O))

/-- The conjugate `gHg⁻¹`. -/
def conj {G : Type*} [Group G] (H : Subgroup G) (g : G) : Set G := (fun h => g * h * g⁻¹) '' H

/-- Conjugates against cosets. All conjugates of `H` contain `e`, so no two of them are disjoint. If
`H = G` there is only one, and `H = G` is the only case in which the conjugates cut `G` into parts.
And `h` carries `aH` onto itself exactly when `a⁻¹ha` lies in `H`. -/
theorem conjugates (G : Type*) [Group G] (H : Subgroup G) :
    (∀ g : G, (1 : G) ∈ conj H g) ∧ (∀ g g' : G, ¬ Disjoint (conj H g) (conj H g')) ∧
    Set.range (conj (⊤ : Subgroup G)) = {Set.univ} ∧
    (((∀ x : G, ∃ g, x ∈ conj H g) ∧
      ∀ g g' : G, conj H g ≠ conj H g' → Disjoint (conj H g) (conj H g')) ↔ H = ⊤) ∧
    ∀ a h : G, h • (a • (H : Set G)) = a • (H : Set G) ↔ a⁻¹ * h * a ∈ H := by
  have one (H : Subgroup G) (g : G) : (1 : G) ∈ conj H g := ⟨1, H.one_mem, by simp⟩
  have meet (H : Subgroup G) (g g' : G) : ¬ Disjoint (conj H g) (conj H g') :=
    fun d => Set.disjoint_left.1 d (one H g) (one H g')
  have top (g : G) : conj (⊤ : Subgroup G) g = Set.univ :=
    Set.eq_univ_of_forall fun x => ⟨g⁻¹ * x * g, trivial, by group⟩
  refine ⟨one H, meet H, ?_, ⟨?_, ?_⟩, fun a h => ?_⟩
  · ext S
    constructor
    · rintro ⟨g, rfl⟩
      exact top g
    · rintro rfl
      exact ⟨1, top 1⟩
  · rintro ⟨cover, dis⟩
    refine (Subgroup.eq_top_iff' H).2 fun x => ?_
    obtain ⟨g, hg⟩ := cover x
    have same : conj H g = conj H 1 := by
      by_contra ne
      exact meet H g 1 (dis g 1 ne)
    rw [same] at hg
    obtain ⟨h, hh, rfl⟩ := hg
    simpa using hh
  · rintro rfl
    exact ⟨fun x => ⟨1, by rw [top]; trivial⟩, fun g g' ne => absurd ((top g).trans (top g').symm) ne⟩
  · rw [← mul_smul, eq_comm, coset_eq_iff, mem_translate, mul_assoc, SetLike.mem_coe]

/-- `x` lies in `Ha` exactly when `xa⁻¹` lies in `H`. -/
theorem mem_right {G : Type*} [Group G] (H : Subgroup G) (a x : G) :
    x ∈ (fun h => h * a) '' (H : Set G) ↔ x * a⁻¹ ∈ H := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    simpa using hh
  · exact fun hx => ⟨x * a⁻¹, hx, inv_mul_cancel_right x a⟩

/-- The criterion for right cosets: `Ha = Hb` exactly when `ab⁻¹` lies in `H`. -/
theorem right_eq_iff {G : Type*} [Group G] (H : Subgroup G) (a b : G) :
    (fun h => h * a) '' (H : Set G) = (fun h => h * b) '' H ↔ a * b⁻¹ ∈ H := by
  constructor
  · intro e
    rw [← mem_right, ← e, mem_right, mul_inv_cancel]
    exact H.one_mem
  · intro hb
    ext x
    rw [mem_right, mem_right, ← H.mul_mem_cancel_right (y := x * a⁻¹) hb, mul_assoc,
      inv_mul_cancel_left]

/-- The mirror image of `only-cosets`: an equivalence relation that multiplication on the right
respects has a subgroup `H` as the class of `e` and the right cosets of `H` as its classes, and each
subgroup gives such a relation. For `H = {e, (1 2)}` in `S₃` multiplication on the left does not
respect it. -/
theorem right_mirror :
    (∀ (G : Type*) [Group G],
      (∀ r : G → G → Prop, Equivalence r → (∀ a b g : G, r a b → r (a * g) (b * g)) →
        ∃ H : Subgroup G, (H : Set G) = {x | r x 1} ∧
          ∀ a : G, {b | r b a} = (fun h => h * a) '' (H : Set G)) ∧
      ∀ H : Subgroup G,
        Equivalence (fun a b : G => (fun h => h * a) '' (H : Set G) = (fun h => h * b) '' H) ∧
        (∀ a b g : G, (fun h => h * a) '' (H : Set G) = (fun h => h * b) '' H →
          (fun h => h * (a * g)) '' (H : Set G) = (fun h => h * (b * g)) '' H) ∧
        ∀ a : G, {b : G | (fun h => h * b) '' (H : Set G) = (fun h => h * a) '' H} =
          (fun h => h * a) '' (H : Set G)) ∧
    ∃ H : Subgroup (Equiv.Perm (Fin 3)), (H : Set (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1} ∧
      ∃ a b g : Equiv.Perm (Fin 3), (fun h => h * a) '' (H : Set (Equiv.Perm (Fin 3))) =
          (fun h => h * b) '' H ∧
        (fun h => h * (g * a)) '' (H : Set (Equiv.Perm (Fin 3))) ≠ (fun h => h * (g * b)) '' H := by
  refine ⟨fun G _ => ⟨fun r eqv right => ?_, fun H => ⟨⟨fun _ => rfl, Eq.symm, Eq.trans⟩, ?_, ?_⟩⟩, ?_⟩
  · refine ⟨{
      carrier := {x | r x 1}
      one_mem' := eqv.refl 1
      mul_mem' := fun {h k} hh hk => by
        have := right h 1 k hh
        rw [one_mul] at this
        exact eqv.trans this hk
      inv_mem' := fun {h} hh => by
        have := right h 1 h⁻¹ hh
        rw [one_mul, mul_inv_cancel] at this
        exact eqv.symm this }, rfl, fun a => ?_⟩
    ext b
    rw [mem_right]
    constructor
    · intro h
      have := right b a a⁻¹ h
      rwa [mul_inv_cancel] at this
    · intro h
      have := right (b * a⁻¹) 1 a h
      rwa [inv_mul_cancel_right, one_mul] at this
  · intro a b g h
    rw [right_eq_iff] at h ⊢
    simpa [mul_assoc] using h
  · intro a
    ext b
    exact (right_eq_iff H b a).trans (mem_right H a b).symm
  · let H : Subgroup (Equiv.Perm (Fin 3)) := {
      carrier := {1, Equiv.swap 0 1}
      one_mem' := by simp
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl) <;> simp
      inv_mem' := by
        rintro a (rfl | rfl) <;> simp }
    refine ⟨H, rfl, Equiv.swap 0 1, 1, Equiv.swap 0 2, (right_eq_iff H _ _).2 (Or.inr (mul_one _)), ?_⟩
    rw [ne_eq, right_eq_iff]
    show ¬ (_ = _ ∨ _ = _)
    decide

/-- If `x` lies in `aH` and in `bH`, then both are `xH`. So two left cosets are equal exactly when
they meet. -/
theorem disjoint_iff_criterion (G : Type*) [Group G] (H : Subgroup G) (a b : G) :
    (∀ x ∈ a • (H : Set G) ∩ b • (H : Set G),
      a • (H : Set G) = x • (H : Set G) ∧ x • (H : Set G) = b • (H : Set G)) ∧
    (a • (H : Set G) = b • (H : Set G) ↔ ¬ Disjoint (a • (H : Set G)) (b • (H : Set G))) := by
  have main : ∀ x ∈ a • (H : Set G) ∩ b • (H : Set G),
      a • (H : Set G) = x • (H : Set G) ∧ x • (H : Set G) = b • (H : Set G) :=
    fun x hx => ⟨(coset_eq_iff H a x).2 hx.1, ((coset_eq_iff H b x).2 hx.2).symm⟩
  refine ⟨main, fun e d => ?_, fun d => ?_⟩
  · exact Set.disjoint_left.1 d (self_mem H a) (e ▸ self_mem H a)
  · obtain ⟨x, hx⟩ := Set.not_disjoint_iff_nonempty_inter.1 d
    exact (main x hx).1.trans (main x hx).2

end Arche.Drills.Claims.Cosets
