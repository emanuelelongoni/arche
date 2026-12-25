import Arche.Lessons.First.W2Sequences.Ends
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.OrderOfElement

/-! Short exact sequences: other names, counting, generators, and two sequences with the same ends
and different middles. -/

namespace Arche.Lessons.First.W2Sequences.Short

open Function Ends

section Modules

variable {R : Type*} [Ring R]
variable {A : Type*} [AddCommGroup A] [Module R A]
variable {B : Type*} [AddCommGroup B] [Module R B]
variable {C : Type*} [AddCommGroup C] [Module R C]

/-- Step 1: the maps `α : A → N` and `γ : C → B/N` for `N = f(A)`. -/
theorem names (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : ShortExact f g) :
    ∃ (α : A ≃ₗ[R] LinearMap.range f) (γ : C ≃ₗ[R] B ⧸ LinearMap.range f),
      (∀ a, (α a : B) = f a) ∧ ∀ b, γ (g b) = (LinearMap.range f).mkQ b := by
  obtain ⟨h0, h1, h2⟩ := h
  have inj := (exact_left f).mp h0
  have sur := (exact_right g).mp h2
  -- the isomorphism `B/N → C`, `b + N ↦ g b`
  let δ : (B ⧸ LinearMap.range f) ≃ₗ[R] C :=
    (Submodule.quotEquivOfEq _ _ h1).trans (g.quotKerEquivOfSurjective sur)
  have hδ : ∀ b, δ ((LinearMap.range f).mkQ b) = g b := fun _ => rfl
  refine ⟨LinearEquiv.ofInjective f inj, δ.symm, fun _ => rfl, fun b => ?_⟩
  rw [← hδ, LinearEquiv.symm_apply_apply]

/-- `B` is the disjoint union of the classes of `N`, and each class is a copy of `N`. -/
noncomputable def classes (N : Submodule R B) : B ≃ (B ⧸ N) × N :=
  AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := N.toAddSubgroup)

/-- Step 2: counting. -/
theorem counting (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : ShortExact f g) :
    (Finite B → Finite A ∧ Finite C ∧ Nat.card B = Nat.card A * Nat.card C) ∧
    (Finite A → Finite C → Finite B ∧ Nat.card B = Nat.card A * Nat.card C) := by
  obtain ⟨α, γ, -, -⟩ := names f g h
  have card : Nat.card B = Nat.card A * Nat.card C := by
    rw [Nat.card_congr (classes (LinearMap.range f)), Nat.card_prod, ← Nat.card_congr α.toEquiv,
      ← Nat.card_congr γ.toEquiv, Nat.mul_comm]
  refine ⟨fun _ => ⟨Finite.of_injective f ((exact_left f).mp h.1),
    Finite.of_surjective g ((exact_right g).mp h.2.2), card⟩, fun _ _ => ⟨?_, card⟩⟩
  have := Finite.of_equiv A α.toEquiv
  have := Finite.of_equiv C γ.toEquiv
  exact Finite.of_equiv _ (classes (LinearMap.range f)).symm

/-- Step 3: generators. -/
theorem generators (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : ShortExact f g) {m n : ℕ}
    (a : Fin m → A) (c : Fin n → C) (b : Fin n → B) (ha : Submodule.span R (Set.range a) = ⊤)
    (hc : Submodule.span R (Set.range c) = ⊤) (hb : ∀ j, g (b j) = c j) :
    Submodule.span R (Set.range (fun i => f (a i)) ∪ Set.range b) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
    (hc ▸ Submodule.mem_top : g x ∈ Submodule.span R (Set.range c))
  have zero : g (x - ∑ j, r j • b j) = 0 := by
    simp only [map_sub, map_sum, map_smul, hb, hr, sub_self]
  obtain ⟨y, hy⟩ := (h.2.1.mem_iff _).mp zero
  obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
    (ha ▸ Submodule.mem_top : y ∈ Submodule.span R (Set.range a))
  have eq : x = ∑ i, s i • f (a i) + ∑ j, r j • b j := by
    rw [← sub_eq_iff_eq_add, ← hy, ← hs]
    simp only [map_sum, map_smul]
  rw [eq]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
  · exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  · exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)

/-- Certifies `mod.sequences.short.proof`: parts (a), (b) and (c). In (a) the sequence
`0 → N → B → B/N → 0` is exact too, and `α`, the identity of `B` and `γ` carry one sequence to the
other. -/
theorem short (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : ShortExact f g) :
    ((∃ (α : A ≃ₗ[R] LinearMap.range f) (γ : C ≃ₗ[R] B ⧸ LinearMap.range f),
        (∀ a, (α a : B) = f a) ∧ ∀ b, γ (g b) = (LinearMap.range f).mkQ b) ∧
      ShortExact (LinearMap.range f).subtype (LinearMap.range f).mkQ) ∧
    ((Finite B → Finite A ∧ Finite C ∧ Nat.card B = Nat.card A * Nat.card C) ∧
      (Finite A → Finite C → Finite B ∧ Nat.card B = Nat.card A * Nat.card C)) ∧
    (∀ (m n : ℕ) (a : Fin m → A) (c : Fin n → C) (b : Fin n → B),
      Submodule.span R (Set.range a) = ⊤ → Submodule.span R (Set.range c) = ⊤ →
      (∀ j, g (b j) = c j) →
      Submodule.span R (Set.range (fun i => f (a i)) ∪ Set.range b) = ⊤) := by
  refine ⟨⟨names f g h, (exact_left _).mpr Subtype.val_injective, ?_,
    (exact_right _).mpr (Submodule.mkQ_surjective _)⟩, counting f g h,
    fun m n a c b => generators f g h a c b⟩
  exact (Submodule.range_subtype _).trans (Submodule.ker_mkQ _).symm

/-- Once a preimage `s c` of each `c` has been chosen, each `b` is `f a + s c` for exactly one pair
`(a, c)`. -/
theorem known_from (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : ShortExact f g) (s : C → B)
    (hs : ∀ c, g (s c) = c) : Bijective fun p : A × C => f p.1 + s p.2 := by
  have gf : ∀ a, g (f a) = 0 := fun a => (h.2.1.mem_iff _).mpr ⟨a, rfl⟩
  constructor
  · rintro ⟨a, c⟩ ⟨a', c'⟩ e
    have e' : f a + s c = f a' + s c' := e
    have hc : c = c' := by simpa [gf, hs] using congrArg g e'
    subst hc
    rw [(exact_left f).mp h.1 (add_right_cancel e')]
  · intro b
    obtain ⟨a, ha⟩ := (h.2.1.mem_iff (b - s (g b))).mp (by rw [map_sub, hs, sub_self])
    exact ⟨(a, g b), by simp [ha]⟩

end Modules

section Witness

/-- `ℤ/2 → ℤ/4`, `1 ↦ 2`. -/
def two : ZMod 2 →ₗ[ℤ] ZMod 4 :=
  (AddMonoidHom.mk' (fun x : ZMod 2 => ((2 * x.val : ℕ) : ZMod 4)) (by decide)).toIntLinearMap

/-- `ℤ/4 → ℤ/2`, `1 ↦ 1`. -/
def rem2 : ZMod 4 →ₗ[ℤ] ZMod 2 :=
  (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toIntLinearMap

/-- `ℤ → ℤ`, `1 ↦ n`. -/
def times (n : ℤ) : ℤ →ₗ[ℤ] ℤ := LinearMap.mulLeft ℤ n

/-- `ℤ → ℤ/n`. -/
def residue (n : ℕ) : ℤ →ₗ[ℤ] ZMod n := (Int.castAddHom (ZMod n)).toIntLinearMap

theorem exact_times (n : ℕ) (hn : n ≠ 0) : ShortExact (times n) (residue n) := by
  refine ⟨(exact_left _).mpr ?_, Submodule.ext fun x => ?_, (exact_right _).mpr ?_⟩
  · exact fun x y e => mul_left_cancel₀ (Int.natCast_ne_zero.mpr hn) e
  · change (∃ y : ℤ, (n : ℤ) * y = x) ↔ ((x : ℤ) : ZMod n) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨y, e⟩ => ⟨y, e.symm⟩, fun ⟨y, e⟩ => ⟨y, e.symm⟩⟩
  · exact ZMod.intCast_surjective

/-- `0 → A → A ⊕ C → C → 0`. -/
theorem exact_sum (A C : Type*) [AddCommGroup A] [AddCommGroup C] :
    ShortExact (LinearMap.inl ℤ A C) (LinearMap.snd ℤ A C) :=
  ⟨(exact_left _).mpr LinearMap.inl_injective, LinearMap.range_inl ℤ A C,
    (exact_right _).mpr LinearMap.snd_surjective⟩

theorem exact_four : ShortExact two rem2 := by
  have i : (LinearMap.range two : Set (ZMod 4)) = {0, 2} := range_eq_of _ _ (by decide)
  have k : (LinearMap.ker rem2 : Set (ZMod 4)) = {0, 2} := ker_eq_of _ _ (by decide)
  exact ⟨(exact_left _).mpr (by decide), SetLike.coe_injective (i.trans k.symm),
    (exact_right _).mpr (by decide)⟩

/-- `1 ∈ ℤ/4` has order `4`, and `2x = 0` for all `x ∈ ℤ/2 ⊕ ℤ/2`. -/
theorem not_iso : IsEmpty (ZMod 4 ≃+ ZMod 2 × ZMod 2) := by
  refine ⟨fun e => ?_⟩
  have h : (2 : ℕ) • (1 : ZMod 4) = 0 := e.injective (by
    rw [map_nsmul, map_zero]
    exact (by decide : ∀ x : ZMod 2 × ZMod 2, (2 : ℕ) • x = 0) _)
  exact absurd h (by decide)

/-- Certifies `mod.sequences.false-ends.witness`: the two sequences with middles `ℤ/4` and
`ℤ/2 ⊕ ℤ/2`, the negation of the claim, the infinite groups, and the place where the argument
breaks. -/
theorem false_ends :
    -- the two sequences
    (two 1 = 2 ∧ rem2 1 = 1 ∧ ShortExact two rem2 ∧
      ShortExact (LinearMap.inl ℤ (ZMod 2) (ZMod 2)) (LinearMap.snd ℤ (ZMod 2) (ZMod 2)) ∧
      (LinearMap.range two : Set (ZMod 4)) = {0, 2} ∧
      (LinearMap.range (LinearMap.inl ℤ (ZMod 2) (ZMod 2)) : Set (ZMod 2 × ZMod 2)) =
        {(0, 0), (1, 0)} ∧
      addOrderOf (1 : ZMod 4) = 4 ∧ (∀ x : ZMod 2 × ZMod 2, (2 : ℕ) • x = 0) ∧
      IsEmpty (ZMod 4 ≃+ ZMod 2 × ZMod 2)) ∧
    -- the claim is false
    (¬ ∀ (A B B' C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup B'] [AddCommGroup C]
      (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (f' : A →ₗ[ℤ] B') (g' : B' →ₗ[ℤ] C),
      ShortExact f g → ShortExact f' g' → Nonempty (B ≃ₗ[ℤ] B')) ∧
    -- infinite groups
    (ShortExact (times 2) (residue 2) ∧
      ShortExact (LinearMap.inl ℤ ℤ (ZMod 2)) (LinearMap.snd ℤ ℤ (ZMod 2)) ∧
      (¬ ∃ x : ℤ, addOrderOf x = 2) ∧ (∃ x : ℤ × ZMod 2, addOrderOf x = 2) ∧
      IsEmpty (ℤ ≃+ ℤ × ZMod 2)) ∧
    -- where the argument breaks
    (∀ s : ZMod 2 → ZMod 4, s 0 = 0 → s 1 = 1 → (∀ c, rem2 (s c) = c) ∧
      s 1 + s 1 = 2 ∧ s (1 + 1) = 0 ∧ s 1 + s 1 ≠ s (1 + 1)) := by
  have o2 : addOrderOf ((0, 1) : ℤ × ZMod 2) = 2 :=
    addOrderOf_eq_prime (by decide) (by decide)
  have noZ : ¬ ∃ x : ℤ, addOrderOf x = 2 := by
    rintro ⟨x, hx⟩
    have h : 2 • x = 0 := hx ▸ addOrderOf_nsmul_eq_zero x
    have : x = 0 := by simpa using h
    rw [this, addOrderOf_zero] at hx
    omega
  refine ⟨⟨by decide, by decide, exact_four, exact_sum _ _, range_eq_of _ _ (by decide),
    range_eq_of _ _ (by decide), ZMod.addOrderOf_one 4, by decide, not_iso⟩, fun claim => ?_,
    ⟨exact_times 2 (by norm_num), exact_sum _ _, noZ, ⟨_, o2⟩, ⟨fun e => noZ ⟨e.symm (0, 1), ?_⟩⟩⟩,
    ?_⟩
  · obtain ⟨e⟩ := claim _ _ _ _ _ _ _ _ exact_four (exact_sum (ZMod 2) (ZMod 2))
    exact not_iso.false e.toAddEquiv
  · rw [AddEquiv.addOrderOf_eq, o2]
  · intro s h0 h1
    have e : s (1 + 1) = 0 := h0
    refine ⟨fun c => ?_, by rw [h1]; decide, e, by rw [e, h1]; decide⟩
    obtain rfl | rfl := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c
    · rw [h0]; decide
    · rw [h1]; decide

end Witness

end Arche.Lessons.First.W2Sequences.Short
