import Arche.Developments.LockAndCounter.Claim2
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false

namespace Arche.Drills.Items.LockAndCounter

open Function Module
open Arche.Lessons.First.W2Sequences.Ends Arche.Lessons.First.W2Sequences.Short
open Arche.Developments.LockAndCounter

/-!
Certificates for the drills of
`library/drills/dev.mod.sequences.short.lock-and-counter.yaml`.

Commutative groups are modules over `ℤ`, and `ShortExact f g` says that `0 → A → B → C → 0` is exact: `f` is
injective, `g` is surjective, and `g` sends exactly the values of `f` to `0`. `Nat.card` is the number of
elements, and it is `0` for an infinite set. So a set with a positive number of elements is finite.
-/

/-! ### From the ends to the middle -/

/-- `ShortExact` in the words of the drills. -/
theorem shortExact_iff {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) :
    ShortExact f g ↔ Injective f ∧ Surjective g ∧ ∀ b, g b = 0 ↔ ∃ a, f a = b := by
  refine ⟨fun h => ⟨(exact_left f).mp h.1, (exact_right g).mp h.2.2, h.2.1.mem_iff⟩,
    fun h => ⟨(exact_left f).mpr h.1, Submodule.ext fun b => ?_, (exact_right g).mpr h.2.1⟩⟩
  exact (h.2.2 b).symm

/-- The map `a ↦ 6a` from `ℤ/5` to `ℤ/30`. -/
def six : ZMod 5 →ₗ[ℤ] ZMod 30 :=
  (AddMonoidHom.mk' (fun a : ZMod 5 => ((6 * a.val : ℕ) : ZMod 30)) (by decide)).toIntLinearMap

/-- Drill `dev.mod.sequences.short.lock-and-counter/find-the-size`. In every short exact sequence the
three missing numbers are `4`, `35` and `5`. Over each element of `C` lie `|A|` elements of `B`, so
`|B| = |A| |C|`. In the last row the values of `A → B` are `0, 6, 12, 18, 24`. Sequences with the numbers
of the three rows exist. -/
theorem find_the_size :
    (∀ (A B C : Type*) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C), Injective f → Surjective g →
      (∀ b, g b = 0 ↔ ∃ a, f a = b) →
      (Nat.card A = 6 → Nat.card B = 24 → Nat.card C = 4) ∧
      (Nat.card A = 5 → Nat.card C = 7 → Nat.card B = 35) ∧
      (∀ c, Nat.card {b : B // g b = c} = Nat.card A) ∧
      Nat.card B = Nat.card A * Nat.card C) ∧
    (∀ (A : Type*) [AddCommGroup A] (f : A →ₗ[ℤ] ZMod 30), Injective f →
      (∀ b, (∃ a, f a = b) ↔ ∃ m : ℤ, b = m * 6) →
      Nat.card A = 5 ∧ Set.range f = {0, 6, 12, 18, 24}) ∧
    -- the three rows occur
    ((∃ (f : ZMod 6 →ₗ[ℤ] ZMod 6 × ZMod 4) (g : ZMod 6 × ZMod 4 →ₗ[ℤ] ZMod 4),
        ShortExact f g ∧ Nat.card (ZMod 6 × ZMod 4) = 24) ∧
      (∃ (f : ZMod 5 →ₗ[ℤ] ZMod 5 × ZMod 7) (g : ZMod 5 × ZMod 7 →ₗ[ℤ] ZMod 7), ShortExact f g) ∧
      ShortExact six (LinearMap.range six).mkQ ∧
      ∀ b, (∃ a, six a = b) ↔ ∃ m : ℤ, b = m * 6) := by
  have mult : ∀ b : ZMod 30, (∃ m : ℤ, b = m * 6) ↔ b ∈ ({0, 6, 12, 18, 24} : Finset (ZMod 30)) := by
    intro b
    constructor
    · rintro ⟨m, rfl⟩
      generalize (m : ZMod 30) = z
      revert z
      decide
    · intro h
      obtain ⟨z, rfl⟩ : ∃ z : ZMod 30, b = z * 6 := by
        revert b
        decide
      exact ⟨z.val, by simp⟩
  have hsix : Injective six := by decide
  refine ⟨?_, ?_, ⟨⟨_, _, exact_sum _ _, by simp⟩, ⟨_, _, exact_sum _ _⟩,
    ⟨(exact_left _).mpr hsix, (Submodule.ker_mkQ _).symm,
      (exact_right _).mpr (Submodule.mkQ_surjective _)⟩, fun b => ?_⟩⟩
  · intro A B C _ _ _ f g hf hg hfg
    have h := (shortExact_iff f g).mpr ⟨hf, hg, hfg⟩
    have fib := Claim2.card_over f g h
    have card : Nat.card B = Nat.card A * Nat.card C := by
      obtain ⟨α, γ, -, -⟩ := names f g h
      rw [Nat.card_congr (classes (LinearMap.range f)), Nat.card_prod, ← Nat.card_congr α.toEquiv,
        ← Nat.card_congr γ.toEquiv, Nat.mul_comm]
    refine ⟨fun a b => ?_, fun a c => ?_, fib, card⟩
    · rw [a, b] at card
      omega
    · rw [card, a, c]
  · intro A _ f hf h
    have r : Set.range f = (({0, 6, 12, 18, 24} : Finset (ZMod 30)) : Set (ZMod 30)) :=
      Set.ext fun b => (h b).trans (mult b)
    refine ⟨?_, by rw [r]; simp⟩
    rw [Nat.card_congr (Equiv.ofInjective f hf), r, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  · rw [mult]
    revert b
    decide

/-- The group `B` can stand in the middle of `0 → ℤ/2 → B → ℤ/4 → 0`. -/
def Middle (B : Type) [AddCommGroup B] : Prop :=
  ∃ (f : ZMod 2 →ₗ[ℤ] B) (g : B →ₗ[ℤ] ZMod 4),
    Injective f ∧ Surjective g ∧ ∀ b, g b = 0 ↔ ∃ a, f a = b

/-- The map `a ↦ 4a` from `ℤ/2` to `ℤ/8`. -/
def four : ZMod 2 →ₗ[ℤ] ZMod 8 :=
  (AddMonoidHom.mk' (fun a : ZMod 2 => ((4 * a.val : ℕ) : ZMod 8)) (by decide)).toIntLinearMap

/-- The remainder modulo `4` on `ℤ/8`. -/
def rem : ZMod 8 →ₗ[ℤ] ZMod 4 :=
  (ZMod.castHom (by norm_num : 4 ∣ 8) (ZMod 4)).toAddMonoidHom.toIntLinearMap

theorem middle_card {B : Type} [AddCommGroup B] (h : Middle B) : Nat.card B = 8 := by
  obtain ⟨f, g, h⟩ := h
  have := ((counting f g ((shortExact_iff f g).mpr h)).2 inferInstance inferInstance).2
  rwa [Nat.card_zmod, Nat.card_zmod] at this

/-- Drill `dev.mod.sequences.short.lock-and-counter/possible-middles`. Options 0 and 1, `ℤ/8` and
`ℤ/2 ⊕ ℤ/4`, can stand in the middle; options 2, 3 and 4 cannot. Every group in the middle has `8`
elements, and `ℤ/6` and `ℤ/16` have `6` and `16`. In `ℤ/8` the part is `{0, 4}`, in `ℤ/2 ⊕ ℤ/4` it is the
first component. In `(ℤ/2)³`, which has `8` elements, `2b = 0` for all `b`; this stays true in each
quotient, and it is false in `ℤ/4`. -/
theorem possible_middles :
    (Middle (ZMod 8) ∧ Middle (ZMod 2 × ZMod 4) ∧ ¬ Middle (ZMod 2 × ZMod 2 × ZMod 2) ∧
      ¬ Middle (ZMod 6) ∧ ¬ Middle (ZMod 16)) ∧
    (∀ (B : Type) [AddCommGroup B], Middle B → Nat.card B = 8) ∧
    (Nat.card (ZMod 2 × ZMod 2 × ZMod 2) = 8 ∧ Nat.card (ZMod 6) = 6 ∧ Nat.card (ZMod 16) = 16) ∧
    (ShortExact four rem ∧ Set.range four = {0, 4} ∧
      ShortExact (LinearMap.inl ℤ (ZMod 2) (ZMod 4)) (LinearMap.snd ℤ (ZMod 2) (ZMod 4))) ∧
    ((∀ b : ZMod 2 × ZMod 2 × ZMod 2, 2 • b = 0) ∧
      (∀ (N : Submodule ℤ (ZMod 2 × ZMod 2 × ZMod 2)) (q : (ZMod 2 × ZMod 2 × ZMod 2) ⧸ N),
        2 • q = 0) ∧
      ¬ ∀ c : ZMod 4, 2 • c = 0) := by
  have e8 : ShortExact four rem :=
    (shortExact_iff _ _).mpr ⟨by decide, by decide, by decide⟩
  have two0 : ∀ b : ZMod 2 × ZMod 2 × ZMod 2, 2 • b = 0 := by decide
  have no : ¬ ∀ c : ZMod 4, 2 • c = 0 := by decide
  refine ⟨⟨⟨_, _, (shortExact_iff _ _).mp e8⟩, ⟨_, _, (shortExact_iff _ _).mp (exact_sum _ _)⟩,
    ?_, fun h => ?_, fun h => ?_⟩, fun B _ => middle_card, by simp, ⟨e8, ?_, exact_sum _ _⟩,
    two0, ?_, no⟩
  · rintro ⟨f, g, -, hg, -⟩
    refine no fun c => ?_
    obtain ⟨b, rfl⟩ := hg c
    rw [← map_nsmul, two0, map_zero]
  · have := middle_card h
    rw [Nat.card_zmod] at this
    omega
  · have := middle_card h
    rw [Nat.card_zmod] at this
    omega
  · refine Set.ext fun y => ?_
    change (∃ a, four a = y) ↔ _
    revert y
    decide
  · intro N q
    obtain ⟨b, rfl⟩ := N.mkQ_surjective q
    rw [← map_nsmul, two0, map_zero]

/-! ### Look for the carry -/

/-- One begins at `0` and adds `x` again and again; after `n` steps one is back for the first time. -/
def FirstBack {G : Type*} [AddCommGroup G] (x : G) (n : ℕ) : Prop :=
  IsLeast {m : ℕ | 0 < m ∧ m • x = 0} n

/-- The number `n` of steps is the order of `x`. -/
theorem firstBack_of {G : Type*} [AddCommGroup G] {x : G} {n : ℕ} (hn : 0 < n) (h : n • x = 0)
    (h' : ∀ m < n, 0 < m → m • x ≠ 0) : FirstBack x n :=
  ⟨⟨hn, h⟩, fun _ hm => not_lt.mp fun lt => h' _ lt hm.1 hm.2⟩

/-- Drill `dev.mod.sequences.short.lock-and-counter/steps-until-back`. The counter is `ℤ/100`, and the
lock is `ℤ/10 × ℤ/10` with the left digit first. One is back at `00` for the first time after `20` steps
of `05` on the counter, `2` steps of `05` on the lock, `10` steps of `30` on the counter, and `10` steps of
`25` on the lock. On one wheel the digit `2` needs `5` steps and the digit `5` needs `2`. -/
theorem steps_until_back :
    (FirstBack (5 : ZMod 100) 20 ∧ FirstBack ((0, 5) : ZMod 10 × ZMod 10) 2 ∧
      FirstBack (30 : ZMod 100) 10 ∧ FirstBack ((2, 5) : ZMod 10 × ZMod 10) 10) ∧
    (20 * 5 = 100 ∧ 10 * 30 = 300) ∧
    (FirstBack (5 : ZMod 10) 2 ∧ FirstBack (2 : ZMod 10) 5) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, by norm_num, ?_, ?_⟩ <;>
    exact firstBack_of (by norm_num) (by decide) (by decide)

/-- The remainder modulo `3` of an hour in `ℤ/9`: its class. -/
def cls (h : ZMod 9) : ZMod 3 := ((h.val % 3 : ℕ) : ZMod 3)

/-- The chosen hour of a class: `0`, `1` or `2`. -/
def chosen (r : ZMod 3) : ZMod 9 := (r.val : ZMod 9)

/-- An hour is chosen if it is the chosen hour of some class. -/
def IsChosen (h : ZMod 9) : Prop := ∃ r, chosen r = h

/-- Drill `dev.mod.sequences.short.lock-and-counter/where-is-the-carry`. The sums `1 + 2` and `2 + 2` are
not chosen hours, the sums `1 + 1` and `0 + 2` are. The chosen hours are `0`, `1`, `2`, one in each class.
`1 + 2 = 3` lies in the class of `0`, and `2 + 2 = 4` in the class of `1`; each differs by `3` from the
chosen hour of its class. -/
theorem where_is_the_carry :
    (¬ ¬ IsChosen (1 + 1) ∧ ¬ IsChosen (1 + 2) ∧ ¬ IsChosen (2 + 2) ∧ ¬ ¬ IsChosen (0 + 2)) ∧
    ((∀ r, cls (chosen r) = r) ∧ chosen 0 = 0 ∧ chosen 1 = 1 ∧ chosen 2 = 2) ∧
    ((1 + 2 : ZMod 9) = 3 ∧ cls 3 = 0 ∧ (3 : ZMod 9) - chosen 0 = 3) ∧
    ((2 + 2 : ZMod 9) = 4 ∧ cls 4 = 1 ∧ (4 : ZMod 9) - chosen 1 = 3) ∧
    ((1 + 1 : ZMod 9) = 2 ∧ (0 + 2 : ZMod 9) = 2) := by
  unfold IsChosen
  decide

/-! ### Cut it -/

section Groups

/-- What dies times what goes on is the size. The groups need not be commutative. -/
theorem card_dies_goes {G H : Type*} [AddGroup G] [AddGroup H] (f : G →+ H) :
    Nat.card G = Nat.card f.ker * Nat.card f.range := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv, Nat.mul_comm]

theorem card_range_injective {G H : Type*} [AddGroup G] [AddGroup H] (f : G →+ H)
    (hf : Injective f) : Nat.card f.range = Nat.card G :=
  (Nat.card_congr (Equiv.ofInjective f hf)).symm

theorem card_range_surjective {G H : Type*} [AddGroup G] [AddGroup H] (f : G →+ H)
    (hf : Surjective f) : Nat.card f.range = Nat.card H := by
  rw [AddMonoidHom.range_eq_top.mpr hf]
  exact Nat.card_congr AddSubgroup.topEquiv.toEquiv

/-- `ℤ/m → ℤ/n`, `x ↦ ax`, where `n` divides `am`. -/
def scale (m n a : ℕ) (h : ∀ x y : ZMod m,
    ((a * (x + y).val : ℕ) : ZMod n) = ((a * x.val : ℕ) : ZMod n) + ((a * y.val : ℕ) : ZMod n)) :
    ZMod m →+ ZMod n :=
  AddMonoidHom.mk' (fun x => ((a * x.val : ℕ) : ZMod n)) h

end Groups

/-- Drill `dev.mod.sequences.short.lock-and-counter/find-the-missing-size`. In every exact sequence with
the numbers of a row the missing number is `15`, `4` and `4`. The groups may be commutative or not, and
the vector spaces may be over any field. Exactness is written out: the first map is injective, the values
of each map are the kernel of the next, and the last map is surjective. The sizes and dimensions of these
kernels are those of the explanation. Sequences with the numbers of the three rows exist. -/
theorem find_the_missing_size :
    (∀ (M₁ M₂ M₃ M₄ : Type*) [AddGroup M₁] [AddGroup M₂] [AddGroup M₃] [AddGroup M₄]
      (f₁ : M₁ →+ M₂) (f₂ : M₂ →+ M₃) (f₃ : M₃ →+ M₄),
      Injective f₁ → f₁.range = f₂.ker → f₂.range = f₃.ker → Surjective f₃ →
      Nat.card M₁ = 2 → Nat.card M₂ = 6 → Nat.card M₄ = 5 →
      Nat.card M₃ = 15 ∧ Nat.card f₂.ker = 2 ∧ Nat.card f₂.range = 3 ∧ Nat.card f₃.ker = 3 ∧
        Nat.card f₃.range = 5) ∧
    (∀ (M₁ M₂ M₃ M₄ M₅ : Type*) [AddGroup M₁] [AddGroup M₂] [AddGroup M₃] [AddGroup M₄]
      [AddGroup M₅] (f₁ : M₁ →+ M₂) (f₂ : M₂ →+ M₃) (f₃ : M₃ →+ M₄) (f₄ : M₄ →+ M₅),
      Injective f₁ → f₁.range = f₂.ker → f₂.range = f₃.ker → f₃.range = f₄.ker → Surjective f₄ →
      Nat.card M₁ = 2 → Nat.card M₂ = 4 → Nat.card M₄ = 6 → Nat.card M₅ = 3 →
      Nat.card M₃ = 4 ∧ Nat.card f₂.range = 2 ∧ Nat.card f₃.range = 2) ∧
    (∀ (K V₁ V₂ V₃ V₄ : Type*) [Field K] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
      [Module K V₂] [AddCommGroup V₃] [Module K V₃] [AddCommGroup V₄] [Module K V₄]
      (f₁ : V₁ →ₗ[K] V₂) (f₂ : V₂ →ₗ[K] V₃) (f₃ : V₃ →ₗ[K] V₄),
      Injective f₁ → LinearMap.range f₁ = LinearMap.ker f₂ → LinearMap.range f₂ = LinearMap.ker f₃ →
      Surjective f₃ → finrank K V₁ = 3 → finrank K V₂ = 5 → finrank K V₄ = 2 →
      FiniteDimensional K V₃ ∧ finrank K V₃ = 4 ∧ finrank K (LinearMap.range f₂) = 2 ∧
        finrank K (LinearMap.range f₃) = 2) ∧
    -- the three rows occur
    (∃ (f₁ : ZMod 2 →+ ZMod 6) (f₂ : ZMod 6 →+ ZMod 15) (f₃ : ZMod 15 →+ ZMod 5),
      Injective f₁ ∧ f₁.range = f₂.ker ∧ f₂.range = f₃.ker ∧ Surjective f₃) ∧
    (∃ (f₁ : ZMod 2 →+ ZMod 4) (f₂ : ZMod 4 →+ ZMod 4) (f₃ : ZMod 4 →+ ZMod 6)
      (f₄ : ZMod 6 →+ ZMod 3), Injective f₁ ∧ f₁.range = f₂.ker ∧ f₂.range = f₃.ker ∧
        f₃.range = f₄.ker ∧ Surjective f₄) ∧
    (∀ (K : Type*) [Field K], ∃ (f₁ : (Fin 3 → K) →ₗ[K] (Fin 3 → K) × (Fin 2 → K))
      (f₂ : (Fin 3 → K) × (Fin 2 → K) →ₗ[K] (Fin 2 → K) × (Fin 2 → K))
      (f₃ : (Fin 2 → K) × (Fin 2 → K) →ₗ[K] (Fin 2 → K)),
      Injective f₁ ∧ LinearMap.range f₁ = LinearMap.ker f₂ ∧
        LinearMap.range f₂ = LinearMap.ker f₃ ∧ Surjective f₃ ∧
        finrank K (Fin 3 → K) = 3 ∧ finrank K ((Fin 3 → K) × (Fin 2 → K)) = 5 ∧
        finrank K (Fin 2 → K) = 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M₁ M₂ M₃ M₄ _ _ _ _ f₁ f₂ f₃ i e₁ e₂ s c₁ c₂ c₄
    have h₂ := card_dies_goes f₂
    have h₃ := card_dies_goes f₃
    have k₂ := card_range_injective f₁ i
    have r₃ := card_range_surjective f₃ s
    rw [e₁, c₁] at k₂
    rw [c₄] at r₃
    rw [c₂, k₂] at h₂
    have r₂ : Nat.card f₂.range = 3 := by omega
    have k₃ : Nat.card f₃.ker = 3 := by rw [← e₂, r₂]
    rw [k₃, r₃] at h₃
    exact ⟨h₃, k₂, r₂, k₃, r₃⟩
  · intro M₁ M₂ M₃ M₄ M₅ _ _ _ _ _ f₁ f₂ f₃ f₄ i e₁ e₂ e₃ s c₁ c₂ c₄ c₅
    have h₂ := card_dies_goes f₂
    have h₃ := card_dies_goes f₃
    have h₄ := card_dies_goes f₄
    have k₂ := card_range_injective f₁ i
    have r₄ := card_range_surjective f₄ s
    rw [e₁, c₁] at k₂
    rw [c₂, k₂] at h₂
    rw [r₄, c₄, c₅, ← e₃] at h₄
    have r₂ : Nat.card f₂.range = 2 := by omega
    have r₃ : Nat.card f₃.range = 2 := by omega
    rw [← e₂, r₂, r₃] at h₃
    exact ⟨h₃, r₂, r₃⟩
  · intro K V₁ V₂ V₃ V₄ _ _ _ _ _ _ _ _ _ f₁ f₂ f₃ i e₁ e₂ s d₁ d₂ d₄
    have : FiniteDimensional K V₂ := Module.finite_of_finrank_pos (by omega)
    have : FiniteDimensional K V₄ := Module.finite_of_finrank_pos (by omega)
    have h₂ := f₂.finrank_range_add_finrank_ker
    rw [← e₁, LinearMap.finrank_range_of_inj i, d₁, d₂] at h₂
    have r₂ : finrank K (LinearMap.range f₂) = 2 := by omega
    have r₃ : finrank K (LinearMap.range f₃) = 2 := by
      rw [LinearMap.range_eq_top.mpr s, finrank_top, d₄]
    have fk : (LinearMap.ker f₃).FG := e₂ ▸ Module.Finite.iff_fg.mp inferInstance
    have : FiniteDimensional K V₃ := ⟨Submodule.fg_of_fg_map_of_fg_inf_ker f₃
      (IsNoetherian.noetherian _) (by rwa [top_inf_eq])⟩
    have h₃ := f₃.finrank_range_add_finrank_ker
    rw [← e₂, r₂, r₃] at h₃
    exact ⟨this, h₃.symm, r₂, r₃⟩
  · refine ⟨scale 2 6 3 (by decide), scale 6 15 5 (by decide), scale 15 5 1 (by decide), by decide,
      AddSubgroup.ext ?_, AddSubgroup.ext ?_, by decide⟩
    · change ∀ y, (∃ x, scale 2 6 3 _ x = y) ↔ scale 6 15 5 _ y = 0
      decide
    · change ∀ y, (∃ x, scale 6 15 5 _ x = y) ↔ scale 15 5 1 _ y = 0
      decide
  · refine ⟨scale 2 4 2 (by decide), scale 4 4 2 (by decide), scale 4 6 3 (by decide),
      scale 6 3 1 (by decide), by decide, AddSubgroup.ext ?_, AddSubgroup.ext ?_,
      AddSubgroup.ext ?_, by decide⟩
    · change ∀ y, (∃ x, scale 2 4 2 _ x = y) ↔ scale 4 4 2 _ y = 0
      decide
    · change ∀ y, (∃ x, scale 4 4 2 _ x = y) ↔ scale 4 6 3 _ y = 0
      decide
    · change ∀ y, (∃ x, scale 4 6 3 _ x = y) ↔ scale 6 3 1 _ y = 0
      decide
  · intro K _
    refine ⟨LinearMap.inl K _ _, LinearMap.inl K _ _ ∘ₗ LinearMap.snd K _ _, LinearMap.snd K _ _,
      LinearMap.inl_injective, ?_, ?_, LinearMap.snd_surjective, by simp, by simp, by simp⟩
    · rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr LinearMap.inl_injective)]
      exact LinearMap.range_inl K _ _
    · rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
        LinearMap.snd_surjective)]
      exact LinearMap.range_inl K _ _

/-- Drill `dev.mod.sequences.short.lock-and-counter/injective-into-itself`. The answer is no: on `ℤ` the
map `x ↦ 2x` is injective and not surjective, and its cokernel is `ℤ/2`, which is not `0`. If `M` is
finite, or a vector space of finite dimension, kernel and cokernel of every linear map from `M` to itself
have the same size or the same dimension, and an injective one is surjective. -/
theorem injective_into_itself :
    (¬ ∀ (R M : Type) [Ring R] [AddCommGroup M] [Module R M] (f : M →ₗ[R] M),
      Injective f → Surjective f) ∧
    ((∀ x, times 2 x = 2 * x) ∧ Injective (times 2) ∧ ¬ Surjective (times 2) ∧
      Nonempty ((ℤ ⧸ LinearMap.range (times 2)) ≃+ ZMod 2) ∧ Nontrivial (ZMod 2)) ∧
    (∀ (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] [Finite M] (f : M →ₗ[R] M),
      Nat.card (LinearMap.ker f) = Nat.card (M ⧸ LinearMap.range f) ∧
        (Injective f → Surjective f)) ∧
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (f : V →ₗ[K] V), finrank K (LinearMap.ker f) = finrank K (V ⧸ LinearMap.range f) ∧
        (Injective f → Surjective f)) := by
  have ex := exact_times 2 (by norm_num)
  have inj : Injective (times 2) := (exact_left _).mp ex.1
  have sur : ¬ Surjective (times 2) := by
    intro h
    obtain ⟨x, hx⟩ := h 1
    change 2 * x = 1 at hx
    omega
  refine ⟨fun h => sur (h ℤ ℤ (times 2) inj), ⟨fun _ => rfl, inj, sur, ?_, inferInstance⟩, ?_, ?_⟩
  · obtain ⟨-, γ, -, -⟩ := names _ _ ex
    exact ⟨γ.symm.toAddEquiv⟩
  · intro R M _ _ _ _ f
    refine ⟨?_, fun h => Finite.surjective_of_injective h⟩
    have h1 := card_dies_goes f.toAddMonoidHom
    have h2 := Submodule.card_eq_card_quotient_mul_card (LinearMap.range f)
    have pos : 0 < Nat.card (LinearMap.range f) := Nat.card_pos
    refine Nat.eq_of_mul_eq_mul_right pos ?_
    rw [Nat.mul_comm (Nat.card (M ⧸ _))]
    exact h1.symm.trans h2
  · intro K V _ _ _ _ f
    refine ⟨?_, LinearMap.injective_iff_surjective.mp⟩
    have h1 := f.finrank_range_add_finrank_ker
    have h2 := (LinearMap.range f).finrank_quotient_add_finrank
    omega

end Arche.Drills.Items.LockAndCounter
