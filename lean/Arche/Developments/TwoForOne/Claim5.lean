import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Arche.Developments.TwoForOne.Claim5

/-!
Certificate for the claim `m5` of `dev.lin.dimension.equal.two-for-one`,
stated in the problem "Temperatures".

A cell is a pair of integers. The plate is a finite set `P` of cells, and `I` is the set of the
inner cells. The cells of `P` outside `I` are the border cells.
-/

/-- The four neighbours of each cell of `I` lie in the plate `P`. -/
def NeighboursIn (P I : Finset (ℤ × ℤ)) : Prop :=
  ∀ c ∈ I, c + (1, 0) ∈ P ∧ c + (-1, 0) ∈ P ∧ c + (0, 1) ∈ P ∧ c + (0, -1) ∈ P

/-- In each cell `c` of `I` the value of `f` is the mean of its values in the four neighbours
`e`, `w`, `n`, `s` of `c`. -/
def MeanOn (P I : Finset (ℤ × ℤ)) (f : P → ℝ) : Prop :=
  ∀ c e w n s : P, c.1 ∈ I → e.1 = c.1 + (1, 0) → w.1 = c.1 + (-1, 0) →
    n.1 = c.1 + (0, 1) → s.1 = c.1 + (0, -1) → f c = (f e + f w + f n + f s) / 4

variable {P I : Finset (ℤ × ℤ)}

/-- On a plate with at least one cell the greatest value occurs outside `I`: among the cells with
the greatest value take one that lies farthest to the right. -/
theorem exists_max (hN : NeighboursIn P I) {f : P → ℝ} (hf : MeanOn P I f) (hP : Nonempty P) :
    ∃ b : P, b.1 ∉ I ∧ ∀ d, f d ≤ f b := by
  obtain ⟨m, hm⟩ := Finite.exists_max f
  obtain ⟨c, hc, hmax⟩ := (Finset.univ.filter fun d : P => f d = f m).exists_max_image
    (fun d => d.1.1) ⟨m, by simp⟩
  have hc' : f c = f m := by simpa using hc
  refine ⟨c, fun hI => ?_, fun d => hc' ▸ hm d⟩
  obtain ⟨he, hw, hn, hs⟩ := hN c.1 hI
  have h := hf c ⟨_, he⟩ ⟨_, hw⟩ ⟨_, hn⟩ ⟨_, hs⟩ hI rfl rfl rfl rfl
  have h1 := hm ⟨_, he⟩
  have h2 := hm ⟨_, hw⟩
  have h3 := hm ⟨_, hn⟩
  have h4 := hm ⟨_, hs⟩
  have h5 : f ⟨_, he⟩ = f m := by linarith
  have h6 := hmax ⟨_, he⟩ (by simpa using h5)
  simp at h6

theorem MeanOn.neg {f : P → ℝ} (hf : MeanOn P I f) : MeanOn P I (-f) := by
  intro c e w n s h1 h2 h3 h4 h5
  have := hf c e w n s h1 h2 h3 h4 h5
  simp only [Pi.neg_apply]
  linarith

theorem MeanOn.sub {f g : P → ℝ} (hf : MeanOn P I f) (hg : MeanOn P I g) :
    MeanOn P I (f - g) := by
  intro c e w n s h1 h2 h3 h4 h5
  have := hf c e w n s h1 h2 h3 h4 h5
  have := hg c e w n s h1 h2 h3 h4 h5
  simp only [Pi.sub_apply]
  linarith

/-- The least value occurs outside `I` as well. -/
theorem exists_min (hN : NeighboursIn P I) {f : P → ℝ} (hf : MeanOn P I f) (hP : Nonempty P) :
    ∃ b : P, b.1 ∉ I ∧ ∀ d, f b ≤ f d := by
  obtain ⟨b, hb, h⟩ := exists_max hN hf.neg hP
  exact ⟨b, hb, fun d => neg_le_neg_iff.1 (h d)⟩

/-- A filling that is 0 outside `I` is 0. -/
theorem eq_zero (hN : NeighboursIn P I) {f : P → ℝ} (hf : MeanOn P I f)
    (h0 : ∀ b : P, b.1 ∉ I → f b = 0) : f = 0 := by
  funext d
  obtain ⟨b, hb, h⟩ := exists_max hN hf ⟨d⟩
  obtain ⟨b', hb', h'⟩ := exists_min hN hf ⟨d⟩
  exact le_antisymm ((h d).trans_eq (h0 b hb)) ((h0 b' hb').symm.trans_le (h' d))

/-- The linear map of part (b), here on the functions on the whole plate: in a cell of `I` it takes
the value minus the mean of the four neighbours, and elsewhere the value itself. -/
noncomputable def L (hN : NeighboursIn P I) : (P → ℝ) →ₗ[ℝ] (P → ℝ) where
  toFun f c := if h : c.1 ∈ I then
      f c - (f ⟨_, (hN _ h).1⟩ + f ⟨_, (hN _ h).2.1⟩ + f ⟨_, (hN _ h).2.2.1⟩ +
        f ⟨_, (hN _ h).2.2.2⟩) / 4
    else f c
  map_add' f g := by
    funext c
    by_cases h : c.1 ∈ I
    · simp only [h, dite_eq_left, Pi.add_apply]; ring
    · simp only [h, dite_eq_right, not_false_eq_true, Pi.add_apply]
  map_smul' r f := by
    funext c
    by_cases h : c.1 ∈ I
    · simp only [h, dite_eq_left, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
    · simp only [h, dite_eq_right, not_false_eq_true, Pi.smul_apply, RingHom.id_apply]

theorem L_outside (hN : NeighboursIn P I) (f : P → ℝ) {c : P} (h : c.1 ∉ I) :
    L hN f c = f c := dite_eq_right h

theorem meanOn_of_L (hN : NeighboursIn P I) {f : P → ℝ} (hf : ∀ c : P, c.1 ∈ I → L hN f c = 0) :
    MeanOn P I f := by
  rintro c ⟨e, he⟩ ⟨w, hw⟩ ⟨n, hn⟩ ⟨s, hs⟩ hc h1 h2 h3 h4
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  have h := hf c hc
  have h' : L hN f c = f c - (f ⟨_, (hN _ hc).1⟩ + f ⟨_, (hN _ hc).2.1⟩ +
    f ⟨_, (hN _ hc).2.2.1⟩ + f ⟨_, (hN _ hc).2.2.2⟩) / 4 := dite_eq_left hc
  linarith

/-- `L` is injective, and so it is surjective. -/
theorem L_surjective (hN : NeighboursIn P I) : Function.Surjective (L hN) := by
  refine LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero _).2 fun f hf => ?_)
  refine eq_zero hN (meanOn_of_L hN fun c _ => congrFun hf c) fun b hb => ?_
  rw [← L_outside hN f hb, hf]
  rfl

/-- The claim `m5`. A function on the plate is a function on the finite type `P`, and border values
are a function `g` on the cells of `P` outside `I`. -/
theorem certificate (P I : Finset (ℤ × ℤ)) (hI : I ⊆ P) (hN : NeighboursIn P I) :
    -- for all border values there is exactly one filling
    (∀ g : {c : P // c.1 ∉ I} → ℝ, ∃! f : P → ℝ, (∀ b, f b.1 = g b) ∧ MeanOn P I f) ∧
    -- if there is an inner cell, the greatest and the least value are attained outside `I`
    (I.Nonempty → ∀ f : P → ℝ, MeanOn P I f →
      (∃ b : P, b.1 ∉ I ∧ ∀ d, f d ≤ f b) ∧ (∃ b : P, b.1 ∉ I ∧ ∀ d, f b ≤ f d)) ∧
    -- if the border values lie between 0 and 100, then so do all the others
    (∀ (g : {c : P // c.1 ∉ I} → ℝ) (f : P → ℝ), (∀ b, f b.1 = g b) → MeanOn P I f →
      (∀ b, 0 ≤ g b ∧ g b ≤ 100) → ∀ d, 0 ≤ f d ∧ f d ≤ 100) := by
  refine ⟨fun g => ?_, ?_, fun g f hg hf hb d => ?_⟩
  · obtain ⟨f, hf⟩ := L_surjective hN fun c => if h : c.1 ∈ I then 0 else g ⟨c, h⟩
    have hfg : ∀ b : {c : P // c.1 ∉ I}, f b.1 = g b := fun b => by
      rw [← L_outside hN f b.2, hf]
      exact dite_eq_right b.2
    have hfm : MeanOn P I f := meanOn_of_L hN fun c hc => by
      rw [hf]
      exact dite_eq_left hc
    refine ⟨f, ⟨hfg, hfm⟩, fun f' ⟨hg', hm'⟩ => sub_eq_zero.1 ?_⟩
    refine eq_zero hN (hm'.sub hfm) fun b hb => ?_
    rw [Pi.sub_apply, hg' ⟨b, hb⟩, hfg ⟨b, hb⟩, sub_self]
  · rintro ⟨c, hc⟩ f hf
    exact ⟨exists_max hN hf ⟨⟨c, hI hc⟩⟩, exists_min hN hf ⟨⟨c, hI hc⟩⟩⟩
  · obtain ⟨b, hb1, h1⟩ := exists_max hN hf ⟨d⟩
    obtain ⟨b', hb2, h2⟩ := exists_min hN hf ⟨d⟩
    have e1 := hb ⟨b, hb1⟩
    have e2 := hb ⟨b', hb2⟩
    rw [← hg] at e1 e2
    exact ⟨e2.1.trans (h2 d), (h1 d).trans e1.2⟩

end Arche.Developments.TwoForOne.Claim5
