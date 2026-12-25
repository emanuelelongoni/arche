import Arche.Developments.NotYetRight.Claim1
import Arche.Developments.TwiceOnFourHours.Claim4

set_option autoImplicit false

namespace Arche.Drills.Items.NotYetRight

/-!
Certificates for the drills of `library/drills/dev.mod.sequences.short-five.not-yet-right.yaml`.

`ExactAt f g` says that what arrives under `f` is exactly what `g` sends to `0`, and `ShortExact f g` says
this at the three places of `0 → A → B → C → 0`.
-/

open Function Arche.Lessons.First.W2Sequences.Ends Arche.Lessons.First.W2Sequences.Short
open Arche.Developments.TwiceOnFourHours.Claim4 (mapsEquiv)

/-! ### Two ways round -/

/-- Drill `dev.mod.sequences.short-five.not-yet-right/the-missing-side`. For all whole numbers the square
commutes exactly if `β f = f' α`. In the three cases this is so for `α = 3`, `α = 2` and `α = 10`, and for
no other `α`. -/
theorem the_missing_side :
    ((∀ α : ℤ, (∀ x : ℤ, 9 * (2 * x) = 6 * (α * x)) ↔ α = 3) ∧
      (∀ α : ℤ, (∀ x : ℤ, 4 * (5 * x) = 10 * (α * x)) ↔ α = 2) ∧
      (∀ α : ℤ, (∀ x : ℤ, 5 * (4 * x) = 2 * (α * x)) ↔ α = 10)) ∧
    (∀ f f' α β : ℤ, (∀ x : ℤ, β * (f * x) = f' * (α * x)) ↔ β * f = f' * α) ∧
    (9 * 2 = 18 ∧ 18 / 6 = 3 ∧ 4 * 5 = 20 ∧ 20 / 10 = 2 ∧ 5 * 4 = 20 ∧ 20 / 2 = 10) := by
  have key : ∀ f f' α β : ℤ, (∀ x : ℤ, β * (f * x) = f' * (α * x)) ↔ β * f = f' * α := by
    intro f f' α β
    constructor
    · intro h; simpa using h 1
    · intro h x; rw [← mul_assoc, h, mul_assoc]
  refine ⟨⟨fun α => ?_, fun α => ?_, fun α => ?_⟩, key, by norm_num⟩ <;> rw [key] <;> omega

/-- The two conditions of the drill, with `f(x) = (x, 0)` and `g(x, y) = y`: `β(f(x)) = f(x)` for all `x`,
and `g(β(b)) = g(b)` for all `b`. -/
def Fits (β : ℝ × ℝ → ℝ × ℝ) : Prop := (∀ x : ℝ, β (x, 0) = (x, 0)) ∧ ∀ b : ℝ × ℝ, (β b).2 = b.2

/-- Drill `dev.mod.sequences.short-five.not-yet-right/which-fit-in-the-middle`. All five maps are linear.
Options 0, 1 and 4 satisfy both conditions. Option 2 changes the second entry `1` into `2`, and option 3
sends `(1, 0)` to `(1, 1)`. The linear maps that satisfy both conditions are exactly the maps
`(x, y) ↦ (x + ty, y)`. -/
theorem which_fit_in_the_middle :
    (Fits (fun p => (p.1 + p.2, p.2)) ∧ Fits (fun p => (p.1, p.2)) ∧ ¬ Fits (fun p => (p.1, 2 * p.2)) ∧
      ¬ Fits (fun p => (p.1, p.1 + p.2)) ∧ Fits (fun p => (p.1 - 7 * p.2, p.2))) ∧
    (IsLinearMap ℝ (fun p : ℝ × ℝ => (p.1 + p.2, p.2)) ∧ IsLinearMap ℝ (fun p : ℝ × ℝ => (p.1, p.2)) ∧
      IsLinearMap ℝ (fun p : ℝ × ℝ => (p.1, 2 * p.2)) ∧
      IsLinearMap ℝ (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) ∧
      IsLinearMap ℝ (fun p : ℝ × ℝ => (p.1 - 7 * p.2, p.2))) ∧
    (∀ β : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ, Fits β ↔ ∃ t : ℝ, ∀ x y, β (x, y) = (x + t * y, y)) ∧
    ((fun p : ℝ × ℝ => (p.1, 2 * p.2)) (0, 1) = (0, 2) ∧
      (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) (1, 0) = (1, 1)) := by
  refine ⟨⟨⟨fun x => by simp, fun _ => rfl⟩, ⟨fun _ => rfl, fun _ => rfl⟩, fun h => ?_, fun h => ?_,
      ⟨fun x => by simp, fun _ => rfl⟩⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, fun β => ⟨fun h => ?_, ?_⟩, ?_⟩
  · have := h.2 (0, 1); norm_num at this
  · have := h.1 1; norm_num at this
  · constructor <;> intros <;> ext <;> simp <;> ring
  · constructor <;> intros <;> rfl
  · constructor <;> intros <;> ext <;> simp <;> ring
  · constructor <;> intros <;> ext <;> simp <;> ring
  · constructor <;> intros <;> ext <;> simp <;> ring
  · refine ⟨(β (0, 1)).1, fun x y => ?_⟩
    have e : ((x, y) : ℝ × ℝ) = (x, 0) + y • (0, 1) := by simp
    have h1 := h.1 x
    have h2 := h.2 (x, y)
    refine Prod.ext ?_ h2
    rw [e, map_add, map_smul, h1]
    simp [mul_comm]
  · rintro ⟨t, h⟩
    exact ⟨fun x => by rw [h]; simp, fun ⟨x, y⟩ => by rw [h]⟩
  · norm_num

/-! ### Follow the element -/

/-- Drill `dev.mod.sequences.short-five.not-yet-right/first-try-and-repair`. The equations have exactly the
solution `x = 1`, `y = 2`. The second equation alone gives `y = 2`. For `x = 0` the first one then gives
`6`, so that `4` is missing, and the second one stays true whatever `x` is. -/
theorem first_try_and_repair :
    (∀ x y : ℝ, 4 * x + 3 * y = 10 ∧ 2 * y = 4 ↔ x = 1 ∧ y = 2) ∧
    (∀ y : ℝ, 2 * y = 4 ↔ y = 2) ∧
    ((4 * 0 + 3 * 2 : ℝ) = 6 ∧ (10 - (4 * 0 + 3 * 2) : ℝ) = 4) ∧
    ∀ x : ℝ, 4 * x + 3 * 2 = 10 ↔ 4 * x = 4 := by
  refine ⟨fun x y => ⟨fun h => ?_, ?_⟩, fun y => ?_, by norm_num, fun x => ?_⟩
  · constructor <;> linarith [h.1, h.2]
  · rintro ⟨rfl, rfl⟩; norm_num
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

section Needed

variable {R A B C A' B' C' : Type*} [Ring R]
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
variable [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
variable [AddCommGroup C'] [Module R C']

/-- The six options of the drill, in their order, as assumptions on two rows and three maps. -/
def Assumption (f : A →ₗ[R] B) (g : B →ₗ[R] C) (f' : A' →ₗ[R] B') (g' : B' →ₗ[R] C')
    (β : B →ₗ[R] B') (γ : C →ₗ[R] C') : Fin 6 → Prop
  | 0 => ∀ b, γ (g b) = g' (β b)
  | 1 => Injective f
  | 2 => ∀ b, g b = 0 → ∃ a, f a = b
  | 3 => Surjective g
  | 4 => Injective f'
  | 5 => Surjective g'

/-- What the theorem assumes besides the six options: `g` kills `f(A)`, the lower row is exact in the
middle, the left square commutes, and `α` and `γ` are injective. -/
def Rest (f : A →ₗ[R] B) (g : B →ₗ[R] C) (f' : A' →ₗ[R] B') (g' : B' →ₗ[R] C')
    (α : A →ₗ[R] A') (β : B →ₗ[R] B') (γ : C →ₗ[R] C') : Prop :=
  (∀ a, g (f a) = 0) ∧ ExactAt f' g' ∧ (∀ a, β (f a) = f' (α a)) ∧ Injective α ∧ Injective γ

/-- The six options and the rest together are the assumptions of the theorem. -/
theorem all_assumptions (f : A →ₗ[R] B) (g : B →ₗ[R] C) (f' : A' →ₗ[R] B') (g' : B' →ₗ[R] C')
    (α : A →ₗ[R] A') (β : B →ₗ[R] B') (γ : C →ₗ[R] C') :
    (Rest f g f' g' α β γ ∧ ∀ i, Assumption f g f' g' β γ i) ↔
      ShortExact f g ∧ ShortExact f' g' ∧ (∀ a, β (f a) = f' (α a)) ∧ (∀ b, γ (g b) = g' (β b)) ∧
        Injective α ∧ Injective γ := by
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h⟩
    exact ⟨⟨(exact_left f).2 (h 1), Submodule.ext fun b => ⟨by rintro ⟨a, rfl⟩; exact h1 a, h 2 b⟩,
      (exact_right g).2 (h 3)⟩, ⟨(exact_left f').2 (h 4), h2, (exact_right g').2 (h 5)⟩, h3, h 0, h4, h5⟩
  · rintro ⟨u, l, h3, h0, h4, h5⟩
    refine ⟨⟨fun a => (u.2.1.mem_iff _).2 ⟨a, rfl⟩, l.2.1, h3, h4, h5⟩, fun i => ?_⟩
    fin_cases i
    · exact h0
    · exact (exact_left f).1 u.1
    · exact fun b => (u.2.1.mem_iff b).1
    · exact (exact_right g).1 u.2.2
    · exact (exact_left f').1 l.1
    · exact (exact_right g').1 l.2.2

/-- The chase of the explanation. It uses the two squares, that `g` sends only elements of `f(A)` to `0`,
and that `f'`, `α` and `γ` are injective. -/
theorem chase (f : A →ₗ[R] B) (g : B →ₗ[R] C) (f' : A' →ₗ[R] B') (g' : B' →ₗ[R] C')
    (α : A →ₗ[R] A') (β : B →ₗ[R] B') (γ : C →ₗ[R] C')
    (left : ∀ a, β (f a) = f' (α a)) (right : ∀ b, γ (g b) = g' (β b))
    (ex : ∀ b, g b = 0 → ∃ a, f a = b) (hf' : Injective f') (hα : Injective α) (hγ : Injective γ) :
    Injective β := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  have h1 : γ (g b) = 0 := by rw [right, hb, map_zero]
  obtain ⟨a, rfl⟩ := ex b (hγ (h1.trans (map_zero γ).symm))
  have h2 : f' (α a) = 0 := by rw [← left, hb]
  have h3 : a = 0 := hα ((hf' (h2.trans (map_zero f').symm)).trans (map_zero α).symm)
  rw [h3, map_zero]

end Needed

/-- The theorem of the drill still holds, for all modules over all rings, when the options in `S` are left
out of its assumptions. -/
def CanLeaveOut.{u, v} (S : Set (Fin 6)) : Prop :=
  ∀ (R : Type u) (A B C A' B' C' : Type v) [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (f' : A' →ₗ[R] B') (g' : B' →ₗ[R] C')
    (α : A →ₗ[R] A') (β : B →ₗ[R] B') (γ : C →ₗ[R] C'),
    Rest f g f' g' α β γ → (∀ i, i ∉ S → Assumption f g f' g' β γ i) → Injective β

theorem canLeaveOut_of_subset.{u, v} {S : Set (Fin 6)} (hS : S ⊆ {1, 3, 5}) : CanLeaveOut.{u, v} S := by
  intro R A B C A' B' C' _ _ _ _ _ _ _ _ _ _ _ _ _ f g f' g' α β γ r h
  have n : ∀ i : Fin 6, i ∉ ({1, 3, 5} : Set (Fin 6)) → i ∉ S := fun i hi hiS => hi (hS hiS)
  exact chase f g f' g' α β γ r.2.2.1 (h 0 (n 0 (by decide))) (h 2 (n 2 (by decide)))
    (h 4 (n 4 (by decide))) r.2.2.2.1 r.2.2.2.2

/-- The map `0` from `ℤ` is not injective. -/
theorem zero_not_injective {M : Type*} [AddCommGroup M] : ¬ Injective (0 : ℤ →ₗ[ℤ] M) :=
  fun h => absurd (@h 0 1 rfl) (by norm_num)

/-- Drill `dev.mod.sequences.short-five.not-yet-right/what-is-not-needed`. A set of options can be left out
exactly if it is contained in `{1, 3, 5}`: these three can be left out, even all together, and each of the
options 0, 2 and 4 is needed even if everything else is assumed. The examples that show this are maps
between `ℤ` and `0`, with `β = 0`. -/
theorem what_is_not_needed.{u, v} :
    (∀ S : Set (Fin 6), CanLeaveOut.{0, 0} S ↔ S ⊆ {1, 3, 5}) ∧ CanLeaveOut.{u, v} {1, 3, 5} := by
  refine ⟨fun S => ⟨fun H => ?_, canLeaveOut_of_subset⟩, canLeaveOut_of_subset subset_rfl⟩
  have inj0 : ∀ {M : Type} [AddCommGroup M] (f : PUnit.{1} →ₗ[ℤ] M), Injective f :=
    fun f => injective_of_subsingleton f
  have sur0 : ∀ {M : Type} [AddCommGroup M] (f : M →ₗ[ℤ] PUnit.{1}), Surjective f :=
    fun f _ => ⟨0, Subsingleton.elim _ _⟩
  have h0 : (0 : Fin 6) ∉ S := fun hS => by
    -- `0 → 0 → ℤ → ℤ → 0` twice, with the identity on the right: the right square does not commute
    refine zero_not_injective (H ℤ PUnit ℤ ℤ PUnit ℤ ℤ 0 LinearMap.id 0 LinearMap.id 0 0 LinearMap.id
      ⟨fun _ => rfl, ?_, fun _ => rfl, inj0 _, injective_id⟩ fun i hi => ?_)
    · unfold ExactAt; rw [LinearMap.range_zero, LinearMap.ker_id]
    · fin_cases i
      · exact absurd hS hi
      · exact inj0 _
      · exact fun b hb => ⟨0, hb.symm⟩
      · exact surjective_id
      · exact inj0 _
      · exact surjective_id
  have h2 : (2 : Fin 6) ∉ S := fun hS => by
    -- above `0 → 0 → ℤ → 0 → 0`, below only `0`: `g` kills `1`, which does not come from the left
    refine zero_not_injective (H ℤ PUnit ℤ PUnit PUnit PUnit PUnit 0 0 0 0 0 0 0
      ⟨fun _ => rfl, Subsingleton.elim _ _, fun _ => rfl, inj0 _, inj0 _⟩ fun i hi => ?_)
    fin_cases i
    · exact fun _ => rfl
    · exact inj0 _
    · exact absurd hS hi
    · exact sur0 _
    · exact inj0 _
    · exact sur0 _
  have h4 : (4 : Fin 6) ∉ S := fun hS => by
    -- above `0 → ℤ → ℤ → 0 → 0`, below `ℤ → 0 → 0 → 0`: `f'` is not injective
    refine zero_not_injective (H ℤ ℤ ℤ PUnit ℤ PUnit PUnit LinearMap.id 0 0 0 LinearMap.id 0 0
      ⟨fun _ => rfl, Subsingleton.elim _ _, fun _ => rfl, injective_id, inj0 _⟩ fun i hi => ?_)
    fin_cases i
    · exact fun _ => rfl
    · exact injective_id
    · exact fun b _ => ⟨b, rfl⟩
    · exact sur0 _
    · exact absurd hS hi
    · exact sur0 _
  intro i hi
  fin_cases i
  · exact absurd hi h0
  · decide
  · exact absurd hi h2
  · decide
  · exact absurd hi h4
  · decide

/-! ### Is there one, or many? -/

section Count

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- The maps that the drill counts: `β : B → B` respects addition, `β(f(a)) = f(a)` for all `a`, and
`g(β(b)) = g(b)` for all `b`. -/
def Middle (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) : Type _ :=
  {β : B →+ B // (∀ a, β (f a) = f a) ∧ ∀ b, g (β b) = g b}

/-- If `0 → A → B → C → 0` is exact, these maps are the maps `b ↦ b + f(h(g(b)))`, one for each additive
map `h` from `C` to `A`. -/
theorem card_middle {f : A →ₗ[ℤ] B} {g : B →ₗ[ℤ] C} (e : ShortExact f g) :
    Nat.card (Middle f g) = Nat.card (C →+ A) := by
  have inj := (exact_left f).1 e.1
  have sur := (exact_right g).1 e.2.2
  have gf : ∀ a, g (f a) = 0 := fun a => (e.2.1.mem_iff _).2 ⟨a, rfl⟩
  let F : (C →+ A) → Middle f g := fun h =>
    ⟨AddMonoidHom.id B + f.toAddMonoidHom.comp (h.comp g.toAddMonoidHom),
      fun a => by simp [gf], fun b => by simp [gf]⟩
  have hF : ∀ h b, (F h).1 b = b + f (h (g b)) := fun _ _ => rfl
  refine (Nat.card_congr (Equiv.ofBijective F ⟨fun h h' E => ?_, fun β => ?_⟩)).symm
  · ext c
    obtain ⟨b, rfl⟩ := sur c
    have := DFunLike.congr_fun (congrArg Subtype.val E) b
    rw [hF, hF] at this
    exact inj (add_left_cancel this)
  · obtain ⟨β, h1, h2⟩ := β
    obtain ⟨k, hk, -⟩ := lift_left f g e.1 e.2.1 (β.toIntLinearMap - LinearMap.id)
      (LinearMap.ext fun b => by simp [h2])
    have hk' : ∀ b, f (k b) = β b - b := fun b => LinearMap.congr_fun hk b
    obtain ⟨h, hh, -⟩ := lift_right f g e.2.1 e.2.2 k
      (LinearMap.ext fun a => inj (by simp [hk', h1]))
    have hh' : ∀ b, h (g b) = k b := fun b => LinearMap.congr_fun hh b
    refine ⟨h.toAddMonoidHom, Subtype.ext (AddMonoidHom.ext fun b => ?_)⟩
    rw [hF]
    change b + f (h (g b)) = β b
    rw [hh', hk', add_sub_cancel]

end Count

/-- The remainder modulo `3` on `ℤ/12`. -/
def rem3 : ZMod 12 →ₗ[ℤ] ZMod 3 :=
  (ZMod.castHom (by norm_num : 3 ∣ 12) (ZMod 3)).toAddMonoidHom.toIntLinearMap

/-- `0 → ℤ/4 → ℤ/12 → ℤ/3 → 0` is exact. -/
theorem exact_twelve : ShortExact three rem3 := by
  have i : (LinearMap.range three : Set (ZMod 12)) = {0, 3, 6, 9} := range_eq_of _ _ (by decide)
  have k : (LinearMap.ker rem3 : Set (ZMod 12)) = {0, 3, 6, 9} := ker_eq_of _ _ (by decide)
  exact ⟨(exact_left _).2 (by decide), SetLike.coe_injective (i.trans k.symm),
    (exact_right _).2 (by decide)⟩

/-- An additive map from `ℤ/n` is multiplication by its value at `1`. -/
theorem eq_mul {n : ℕ} [NeZero n] (β : ZMod n →+ ZMod n) (x : ZMod n) : β x = β 1 * x := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← nsmul_one, map_nsmul, nsmul_eq_mul,
    ZMod.natCast_zmod_val, mul_comm]

/-- Drill `dev.mod.sequences.short-five.not-yet-right/count-the-middle-maps`. The three numbers are `3`, `2`
and `1`. In the first case the maps are `(x, y) ↦ (x + ty, y)`. In the second `β(1)` is `1` or `3`, and
both are possible. In the third only the identity is left, since `3b = 3` in `ℤ/12` says that `b` leaves the
remainder `1` modulo `4`, and `b` has to leave the remainder `1` modulo `3` too. -/
theorem count_the_middle_maps :
    (Nat.card (Middle (LinearMap.inl ℤ (ZMod 3) (ZMod 3)) (LinearMap.snd ℤ (ZMod 3) (ZMod 3))) = 3 ∧
      Nat.card (Middle two rem2) = 2 ∧ Nat.card (Middle three rem3) = 1) ∧
    -- the maps `f` and `g` of the second and the third case
    ((two 1 = 2 ∧ rem2 1 = 1) ∧ three 1 = 3 ∧ rem3 1 = 1) ∧
    -- which maps these are
    (∀ β : ZMod 3 × ZMod 3 →+ ZMod 3 × ZMod 3,
      ((∀ x, β (x, 0) = (x, 0)) ∧ ∀ p, (β p).2 = p.2) ↔ ∃ t, ∀ x y, β (x, y) = (x + t * y, y)) ∧
    (∀ b : ZMod 4, (∃ β : Middle two rem2, β.1 1 = b) ↔ b = 1 ∨ b = 3) ∧
    (∀ β : Middle three rem3, β.1 = AddMonoidHom.id _) ∧
    ((∀ b : ℕ, (3 * b : ZMod 12) = 3 ↔ b % 4 = 1) ∧
      ∀ b : ZMod 12, 3 * b = 3 ∧ rem3 b = 1 ↔ b = 1) := by
  have key : ∀ b : ZMod 12, 3 * b = 3 ∧ rem3 b = 1 ↔ b = 1 := by decide
  refine ⟨⟨?_, ?_, ?_⟩, ⟨by decide, by decide⟩, fun β => ⟨fun h => ?_, ?_⟩, fun b => ⟨?_, fun h => ?_⟩,
    fun β => ?_, fun b => ?_, key⟩
  · rw [card_middle (exact_sum _ _), Nat.card_congr (mapsEquiv _ _), Nat.card_eq_fintype_card]; decide
  · rw [card_middle exact_four, Nat.card_congr (mapsEquiv _ _), Nat.card_eq_fintype_card]; decide
  · rw [card_middle exact_twelve, Nat.card_congr (mapsEquiv _ _), Nat.card_eq_fintype_card]; decide
  · refine ⟨(β (0, 1)).1, fun x y => Prod.ext ?_ (h.2 _)⟩
    have e : ((x, y) : ZMod 3 × ZMod 3) = (x, 0) + y.val • (0, 1) := by simp
    rw [e, map_add, map_nsmul, h.1]
    simp [mul_comm]
  · rintro ⟨t, h⟩
    exact ⟨fun x => by rw [h]; simp, fun ⟨x, y⟩ => by rw [h]⟩
  · rintro ⟨⟨β, h1, -⟩, rfl⟩
    have := h1 1
    rw [eq_mul, show two 1 = 2 by decide] at this
    revert this
    change β 1 * 2 = 2 → β 1 = 1 ∨ β 1 = 3
    generalize β 1 = b
    revert b; decide
  · refine ⟨⟨AddMonoidHom.mulLeft b, ?_⟩, mul_one b⟩
    rcases h with rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  · obtain ⟨β, h1, h2⟩ := β
    have a1 := h1 1
    rw [eq_mul, show three 1 = 3 by decide, mul_comm] at a1
    have a2 : rem3 (β 1) = 1 := (h2 1).trans (by decide)
    ext x
    change β x = x
    rw [eq_mul, (key _).1 ⟨a1, a2⟩, one_mul]
  · have : (3 * b : ZMod 12) = 3 ↔ ((3 * b : ℕ) : ZMod 12) = ((3 : ℕ) : ZMod 12) := by push_cast; rfl
    rw [this, ZMod.natCast_eq_natCast_iff']
    omega

/-- Drill `dev.mod.sequences.short-five.not-yet-right/zero-at-both-ends`. The answer is yes, for every
submodule `A` of a module `B` over any ring. That `β` sends `B` into `A` says that it is zero on the classes
modulo `A`. The map `β` itself need not be zero: take doubling on `ℤ/4` and `A = {0, 2}`. -/
theorem zero_at_both_ends :
    (∀ (R B : Type*) [Ring R] [AddCommGroup B] [Module R B] (A : Submodule R B) (β : B →ₗ[R] B),
      (∀ a ∈ A, β a = 0) → (∀ b, β b ∈ A) → ∀ b, β (β b) = 0) ∧
    (∀ (R B : Type*) [Ring R] [AddCommGroup B] [Module R B] (A : Submodule R B) (β : B →ₗ[R] B),
      (∀ b, β b ∈ A) ↔ ∀ b, A.mkQ (β b) = 0) ∧
    ∃ A : Submodule ℤ (ZMod 4), (A : Set (ZMod 4)) = {0, 2} ∧
      (∀ a ∈ A, mul 4 2 a = 0) ∧ (∀ b, mul 4 2 b ∈ A) ∧ mul 4 2 ≠ 0 := by
  refine ⟨fun R B _ _ _ A β h0 hA b => h0 _ (hA b), fun R B _ _ _ A β => ?_,
    LinearMap.range (mul 4 2), range_eq_of _ _ (by decide), ?_, fun b => ⟨b, rfl⟩, fun h => ?_⟩
  · simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  · rintro _ ⟨x, rfl⟩
    revert x; decide
  · exact absurd (LinearMap.congr_fun h 1) (by decide)

end Arche.Drills.Items.NotYetRight
