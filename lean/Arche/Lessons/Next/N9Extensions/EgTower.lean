import Arche.Lessons.Next.N9Extensions.Towers

/-! `mod.glue.eg-tower`: three layers of two elements over `ℤ` and over `ℤ/4`. -/

noncomputable section

namespace Arche.Lessons.Next.N9Extensions.EgTower

open Function Towers
open Arche.Lessons.Homological SharedA BaerSum

universe u w

/-- The step of the argument over a ring in which `t² = 0`. Let `t` act without zeros on the elements
of `Y` over `c` and on the elements of `X` outside of `A`, and let `t C = 0`. If `e` lies over `c` in
a tower, then `t e ∈ X` goes to an element of `B` other than `0`, so `t (t e) ≠ 0`. -/
theorem square_ne_zero {R : Type u} [CommRing R] {A B C : Type w} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] {S : Extension R A B}
    {Y : Extension R B C} {T : Extension R S.E C} (hT : IsTower S Y T) (t : R) (c : C)
    (hC : t • c = 0) (hY : ∀ y : Y.E, Y.p y = c → t • y ≠ 0)
    (hX : ∀ x : S.E, S.p x ≠ 0 → t • x ≠ 0) {e : T.E} (he : T.p e = c) : t • t • e ≠ 0 := by
  obtain ⟨h, h₁, h₂⟩ := hT
  -- `t e` lies in `X`
  obtain ⟨x, hx⟩ := (T.exact (t • e)).mp (by rw [map_smul, he, hC])
  -- its class in `E/A ≅ Y` is not `0`
  have ne : S.p x ≠ 0 := fun h0 => by
    refine hY (h ((T.i ∘ₗ S.i).range.mkQ e)) ((h₂ e).trans he) ?_
    rw [← map_smul, ← map_smul, ← hx, h₁, h0, map_zero]
  rw [← hx, ← map_smul]
  exact fun h0 => hX x ne (T.inj (h0.trans (map_zero T.i).symm))

/-! ### The integers -/

/-- Reduction `ℤ/n → ℤ/2`. -/
def red (n : ℕ) (h : 2 ∣ n) : ZMod n →+ ZMod 2 := (ZMod.castHom h (ZMod 2)).toAddMonoidHom

/-- `ℤ/2 → ℤ/4`, `1 ↦ 2`. -/
def double : ZMod 2 →+ ZMod 4 where
  toFun c := 2 * (c.val : ZMod 4)
  map_zero' := by decide
  map_add' := by decide

/-- `ℤ/4 → ℤ/8`, `1 ↦ 2`. -/
def double' : ZMod 4 →+ ZMod 8 where
  toFun c := 2 * (c.val : ZMod 8)
  map_zero' := by decide
  map_add' := by decide

theorem double_injective : Injective double := by
  change ∀ a b : ZMod 2, 2 * (a.val : ZMod 4) = 2 * (b.val : ZMod 4) → a = b
  decide

theorem double_exact : Exact double (red 4 (by decide : 2 ∣ 4)) := by
  change ∀ b : ZMod 4, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) b = 0 ↔
    ∃ a : ZMod 2, 2 * (a.val : ZMod 4) = b
  decide

theorem red_surjective (n : ℕ) (h : 2 ∣ n) : Surjective (red n h) := ZMod.castHom_surjective h

/-- `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0` over `ℤ`. -/
@[reducible] def four : Extension ℤ (ZMod 2) (ZMod 2) where
  E := ZMod 4
  i := double.toIntLinearMap
  p := (red 4 (by decide : 2 ∣ 4)).toIntLinearMap
  inj := double_injective
  exact := double_exact
  surj := red_surjective 4 (by decide)

/-- `0 → ℤ/4 → ℤ/8 → ℤ/2 → 0` over `ℤ`. -/
@[reducible] def eight : Extension ℤ four.E (ZMod 2) where
  E := ZMod 8
  i := double'.toIntLinearMap
  p := (red 8 (by decide : 2 ∣ 8)).toIntLinearMap
  inj := by
    change ∀ a b : ZMod 4, 2 * (a.val : ZMod 8) = 2 * (b.val : ZMod 8) → a = b
    decide
  exact := by
    change ∀ b : ZMod 8, ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) b = 0 ↔
      ∃ a : ZMod 4, 2 * (a.val : ZMod 8) = b
    decide
  surj := red_surjective 8 (by decide)

/-- `ℤ/8` is a tower: the reduction `ℤ/8 → ℤ/4` commutes with the maps. -/
theorem eight_tower : IsTower four four eight :=
  isTower_of_map four four eight
    ((ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)).toAddMonoidHom.toIntLinearMap)
    (by
      change ∀ x : ZMod 4, ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) (2 * (x.val : ZMod 8)) =
        2 * ((ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x).val : ZMod 4)
      decide)
    (by
      change ∀ x : ZMod 8, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
        (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) x) = ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) x
      decide)

/-! ### The ring `ℤ/4` -/

/-- `ℤ/2` as a module over `ℤ/4`. -/
instance two : Module (ZMod 4) (ZMod 2) :=
  Module.compHom (ZMod 2) (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))

/-- An additive map is linear over `ℤ/4`. -/
def lin {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module (ZMod 4) M] [Module (ZMod 4) N]
    (f : M →+ N) : M →ₗ[ZMod 4] N := f.toZModLinearMap 4

/-- `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0` over `ℤ/4`. -/
@[reducible] def four' : Extension (ZMod 4) (ZMod 2) (ZMod 2) where
  E := ZMod 4
  i := lin double
  p := lin (red 4 (by decide : 2 ∣ 4))
  inj := double_injective
  exact := double_exact
  surj := red_surjective 4 (by decide)

/-- Over `ℤ/4` there is no tower: `4 e = 2 (2 e)` would not be `0`. -/
theorem no_tower : ¬ ∃ T, IsTower four' four' T := by
  rintro ⟨T, hT⟩
  obtain ⟨e, he⟩ := T.surj 1
  have above : ∀ x : ZMod 4, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x ≠ 0 →
      (2 : ZMod 4) * x ≠ 0 := by decide
  refine square_ne_zero hT 2 1 (by decide) (fun y hy => above y ?_) above he ?_
  · exact fun h0 => one_ne_zero (hy.symm.trans h0)
  · rw [smul_smul, show (2 : ZMod 4) * 2 = 0 by decide, zero_smul]

/-! ### Another module with three such layers -/

/-- `0 → ℤ/2 → ℤ/2 ⊕ ℤ/2 → ℤ/2 → 0`. -/
@[reducible] def flat : Extension (ZMod 4) (ZMod 2) (ZMod 2) where
  E := ZMod 2 × ZMod 2
  i := LinearMap.inl _ _ _
  p := LinearMap.snd _ _ _
  inj := LinearMap.inl_injective
  exact := Exact.inl_snd
  surj := Prod.snd_surjective

/-- `0 → ℤ/2 ⊕ ℤ/2 → (ℤ/2 ⊕ ℤ/2) ⊕ ℤ/2 → ℤ/2 → 0`. -/
@[reducible] def cube : Extension (ZMod 4) flat.E (ZMod 2) where
  E := flat.E × ZMod 2
  i := LinearMap.inl _ _ _
  p := LinearMap.snd _ _ _
  inj := LinearMap.inl_injective
  exact := Exact.inl_snd
  surj := Prod.snd_surjective

theorem cube_tower : IsTower flat flat cube :=
  isTower_of_map flat flat cube (flat.p.prodMap LinearMap.id) (fun _ => rfl) fun _ => rfl

/-- The neighbours are stuck together in another way: in `ℤ/4` the double of `1` is not `0`. -/
theorem flat_ne : ¬ flat ≈ four' := by
  rintro ⟨h, -, -⟩
  have h1 : (2 : ZMod 4) • h.symm (1 : ZMod 4) = 0 := by
    have : ∀ z : ZMod 2 × ZMod 2, (2 : ZMod 4) • z = 0 := by decide
    exact this _
  rw [← map_smul] at h1
  have h2 : ((2 : ZMod 4) • (1 : ZMod 4) : ZMod 4) = 0 :=
    h.symm.injective (h1.trans (map_zero h.symm).symm)
  exact absurd h2 (by decide)

/-- `mod.glue.eg-tower`. Let `X = Y = ℤ/4`, with `1 ↦ 2` and the reduction modulo `2`.
Over `ℤ` the group `ℤ/8` is a tower; the image of `X` is `{0,2,4,6}` and that of `A` is `{0,4}`.
Over `ℤ/4` there is no tower. The module `(ℤ/2)³` is a tower over `ℤ/4` for two other extensions
with the same layers, which are not equivalent to `ℤ/4`. The obstruction in `Ext²(ℤ/2, ℤ/2)` over
`ℤ/4`, the value of the connecting map at the class of `Y`, is not `0`. -/
theorem eg_tower :
    ((∀ x : ZMod 2, four.i x = (2 * (x.val : ZMod 4) : ZMod 4)) ∧
      (∀ x : ZMod 4, four.p x = (x.val : ZMod 2)) ∧
      IsTower four four eight ∧
      (∀ x : ZMod 8, x ∈ Set.range eight.i ↔ x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6) ∧
      ∀ x : ZMod 8, x ∈ Set.range (eight.i ∘ₗ four.i) ↔ x = 0 ∨ x = 4) ∧
    ((∀ x : ZMod 2, four'.i x = (2 * (x.val : ZMod 4) : ZMod 4)) ∧
      (∀ x : ZMod 4, four'.p x = (x.val : ZMod 2)) ∧
      ¬ ∃ T, IsTower four' four' T) ∧
    (IsTower flat flat cube ∧ (∀ z : cube.E, (4 : ZMod 4) • z = 0) ∧ ¬ flat ≈ four') ∧
    ∀ (Q : Resolution.{0, 0, 0} (ZMod 4) (ZMod 2))
      (δ : Ext (ZMod 2) Q 1 →ₗ[ZMod 4] Ext (ZMod 2) Q 2),
      IsConnecting Q four' δ → δ (extClass Q ⟦four'⟧) ≠ 0 := by
  have red4 : ∀ x : ZMod 4, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x = (x.val : ZMod 2) := by
    decide
  refine ⟨⟨fun _ => rfl, red4, eight_tower, ?_, ?_⟩, ⟨fun _ => rfl, red4, no_tower⟩,
    ⟨cube_tower, fun z => ?_, flat_ne⟩, fun Q δ hδ h => ?_⟩
  · change ∀ x : ZMod 8, (∃ a : ZMod 4, 2 * (a.val : ZMod 8) = x) ↔ _
    decide
  · change ∀ x : ZMod 8, (∃ a : ZMod 2, 2 * ((2 * (a.val : ZMod 4) : ZMod 4).val : ZMod 8) = x) ↔ _
    decide
  · rw [show (4 : ZMod 4) = 0 by decide, zero_smul]
  · exact no_tower ((tower_iff.{0, 0} Q four' four' δ hδ).mpr h)

end Arche.Lessons.Next.N9Extensions.EgTower
