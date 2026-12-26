import Arche.Lessons.Next.N3Radicals.LargeCircle
import Arche.Lessons.Next.N3Radicals.Layers

/-! # A loop that a root sign does not notice (`x.fld.parameter.one-layer`) -/

namespace Arche.Lessons.Next.N3Radicals.OneLayer

open Polynomial Set Topology unitInterval Arche.Lessons.Next.N3Radicals.Star
open Arche.Lessons.MissingAlgebra.Parameters
open Arche.Lessons.MissingAlgebra.Parameters.NoFormula (lift_comm root_path)

/-- The loop `γ`: first `α` round `2`, then `β` round `-2`, then `α` and `β` backwards. -/
noncomputable def gam (ε : ℝ) : Path (0 : ℂ) 0 := NoFormula.comm (loop 3 1 ε) (loop 3 (-1) ε)

/-! ### Step 1. The roots -/

theorem roots_move : ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    (∀ s, loop 3 1 ε s ∈ B 3) ∧ (∀ s, loop 3 (-1) ε s ∈ B 3) ∧
      Moves 3 (gam ε) 0 (-√3) ∧ Moves 3 (gam ε) (-√3) √3 ∧ Moves 3 (gam ε) √3 0 := by
  obtain ⟨ε₀, h0, h⟩ := exchange (n := 3) (by norm_num)
  refine ⟨ε₀, h0, fun ε hε hε' => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := h ε hε hε' 1 (by norm_num)
  obtain ⟨b1, b2, b3, b4⟩ := h ε hε hε' (-1) (by norm_num)
  have hs : (√3 : ℂ) ≠ 0 := by simp
  have hs' : (√3 : ℂ) ≠ -√3 := fun h => hs (self_eq_neg.1 h)
  simp only [LargeCircle.rad_three, one_mul, neg_mul] at a2 a3 a4 b2 b3 b4
  have hr := LargeCircle.large_circle.2.2.1
  -- `α` brings `-√3` back, and `β` brings `√3` back
  have a5 := a4 (-√3) ((hr _).2 (by simp)) (neg_ne_zero.2 hs) hs'.symm
  have b5 := b4 √3 ((hr _).2 (by simp)) hs hs'
  have four {x y z w v : ℂ} (h1 : Moves 3 (loop 3 1 ε) x y) (h2 : Moves 3 (loop 3 (-1) ε) y z)
      (h3 : Moves 3 (loop 3 1 ε) w z) (h4 : Moves 3 (loop 3 (-1) ε) v w) :
      Moves 3 (gam ε) x v :=
    moves_trans id (moves_trans id (moves_trans id h1 h2) (moves_symm id h3)) (moves_symm id h4)
  exact ⟨a1, b1, four a2 b5 a2 b3, four a5 b3 a3 b5, four a3 b2 a5 b2⟩

/-! ### Step 2. A root sign -/

/-- An `m`-th root of a function without zeros is followed along a path in only one way. -/
theorem root_unique {m : ℕ} (hm : 1 ≤ m) {c : I → ℂ} (hc : ∀ s, c s ≠ 0) {ρ τ : C(I, ℂ)}
    (hρ : ∀ s, ρ s ^ m = c s) (hτ : ∀ s, τ s ^ m = c s) (h0 : ρ 0 = τ 0) : ρ = τ := by
  have hτ0 (s) : τ s ≠ 0 := fun h => hc s (by rw [← hτ s, h, zero_pow (by omega)])
  -- the quotient has finitely many possible values
  have hfin : {ω : ℂ | ω ^ m = 1}.Finite := by
    refine (Polynomial.nthRootsFinset m (1 : ℂ)).finite_toSet.subset fun ω hω => ?_
    exact (Polynomial.mem_nthRootsFinset (by omega) _).2 hω
  have hq : Continuous fun s => ρ s / τ s := ρ.continuous.div τ.continuous hτ0
  have hmap (s : I) : ρ s / τ s ∈ {ω : ℂ | ω ^ m = 1} := by
    change _ ^ m = 1
    rw [div_pow, hρ, hτ, div_self (hc s)]
  ext s
  have h : ρ s / τ s = ρ 0 / τ 0 := isPreconnected_univ.constant_of_mapsTo hfin.isDiscrete
    hq.continuousOn (fun x _ => hmap x) (mem_univ s) (mem_univ 0)
  rw [h0, div_self (hτ0 0)] at h
  exact (div_eq_one_iff_eq (hτ0 s)).1 h

/-- Existence and uniqueness of the root function along a path. -/
theorem root_follow {m : ℕ} (hm : 1 ≤ m) (c : C(I, ℂ)) (hc : ∀ s, c s ≠ 0) {ρ₀ : ℂ}
    (h : ρ₀ ^ m = c 0) : ∃! ρ : C(I, ℂ), ρ 0 = ρ₀ ∧ ∀ s, ρ s ^ m = c s := by
  obtain ⟨ρ, h0, hρ⟩ := root_path hm c h
  exact ⟨ρ, ⟨h0, hρ⟩, fun τ hτ => root_unique hm hc hτ.2 hρ (hτ.1.trans h0.symm)⟩

/-- Part (b), for the commutator of any two loops in `B`. The four pieces multiply the value by
`ω_α`, `ω_β`, `ω_α⁻¹`, `ω_β⁻¹`; this is `lift_comm`. -/
theorem sign_returns {B : Set ℂ} {a : ℂ} {α β : Path a a} (hα : ∀ s, α s ∈ B)
    (hβ : ∀ s, β s ∈ B) {g : ℂ → ℂ} (hg : ContinuousOn g B) (h0 : ∀ t ∈ B, g t ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) {ρ : C(I, ℂ)} (hρ : ∀ s, ρ s ^ m = g (NoFormula.comm α β s)) : ρ 1 = ρ 0 := by
  have ha : a ∈ B := by simpa using hα 0
  let α' : Path (⟨a, ha⟩ : B) ⟨a, ha⟩ :=
    ⟨⟨fun s => ⟨α s, hα s⟩, by fun_prop⟩, Subtype.ext α.source, Subtype.ext α.target⟩
  let β' : Path (⟨a, ha⟩ : B) ⟨a, ha⟩ :=
    ⟨⟨fun s => ⟨β s, hβ s⟩, by fun_prop⟩, Subtype.ext β.source, Subtype.ext β.target⟩
  let G : C(B, ℂ) := ⟨fun t => g t, continuousOn_iff_continuous_domRestrict.1 hg⟩
  obtain ⟨Γ, hΓ⟩ := lift_comm (g := G) hm (y := ⟨a, ha⟩) (ρ₀ := ρ 0) (by
    have := hρ 0
    rwa [Path.source] at this) α' β'
  have e (s : I) : ((NoFormula.comm α' β' s : B) : ℂ) = NoFormula.comm α β s := by
    simp only [NoFormula.comm, Path.trans_apply, Path.symm_apply]
    split_ifs <;> rfl
  let τ : C(I, ℂ) := ⟨fun s => (Γ s).1.2, by fun_prop⟩
  have hτ (s) : τ s ^ m = g (NoFormula.comm α β s) := by
    rw [← e, ← hΓ]; exact (Γ s).2
  have := root_unique hm (c := fun s => g (NoFormula.comm α β s))
    (fun s => h0 _ (by rw [← e]; exact Subtype.property _)) hρ hτ (by simp [τ])
  rw [this]; simp [τ]

/-! ### Step 3. The cube root -/

theorem gam_mem {ε : ℝ} (ha : ∀ s, loop 3 1 ε s ∈ B 3) (hb : ∀ s, loop 3 (-1) ε s ∈ B 3) (s : I) :
    gam ε s ∈ B 3 :=
  trans_mem (β := (loop 3 (-1) ε).symm) (trans_mem (β := (loop 3 1 ε).symm) (trans_mem ha hb)
    fun _ => ha _) (fun _ => hb _) s

theorem disc_ne {t : ℂ} (ht : t ∈ B 3) : t ^ 2 - 4 ≠ 0 := by
  intro h
  refine ht ?_
  norm_num
  linear_combination h

/-- `x.fld.parameter.one-layer.solution`. Let `f_t = x³ - 3x + t`, let `B` be the plane without `2`
and `-2`, let `α` and `β` be the loops of `fld.parameter.star` (b) from `0` round `2` and round `-2`
(segment, small circle with the radius `ε`, segment), and let `γ` be `α`, `β`, `α` backwards, `β`
backwards. For all small `ε` the loop `γ` lies in `B`, and:
(a) along `γ` the root `0` goes to `-√3`, `-√3` to `√3` and `√3` to `0`, and nowhere else;
(b) if `g` is continuous without zeros on `B`, `m ≥ 1` and `ρ₀ ^ m = g(0)`, then `ρ₀` is followed
along `γ` as an `m`-th root of `g` in exactly one continuous way, and each such function `ρ` comes
back to `ρ₀`;
(c) for all first values `ρ₀`, `u₀` the square root `ρ` of `t² - 4`, and then the cube root `u` of
`(-t + ρ)/2`, are followed in exactly one way; `u + 1/u` is a root of `f_t` all along; `ρ` comes
back, and `u` does not. -/
theorem main :
    (∀ t, t ∉ B 3 ↔ t = 2 ∨ t = -2) ∧
    (∀ x, (fam 3 0).IsRoot x ↔ x = 0 ∨ x = √3 ∨ x = -√3) ∧
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (∀ s, gam ε s ∈ B 3) ∧
      -- (a)
      ((∀ y, Moves 3 (gam ε) 0 y ↔ y = -√3) ∧ (∀ y, Moves 3 (gam ε) (-√3) y ↔ y = √3) ∧
        ∀ y, Moves 3 (gam ε) √3 y ↔ y = 0) ∧
      -- (b)
      (∀ g : ℂ → ℂ, ContinuousOn g (B 3) → (∀ t ∈ B 3, g t ≠ 0) → ∀ m : ℕ, 1 ≤ m →
        ∀ ρ₀ : ℂ, ρ₀ ^ m = g 0 →
          (∃! ρ : C(I, ℂ), ρ 0 = ρ₀ ∧ ∀ s, ρ s ^ m = g (gam ε s)) ∧
          ∀ ρ : C(I, ℂ), ρ 0 = ρ₀ → (∀ s, ρ s ^ m = g (gam ε s)) → ρ 1 = ρ₀) ∧
      -- (c)
      ∀ ρ₀ u₀ : ℂ, ρ₀ ^ 2 = 0 ^ 2 - 4 → u₀ ^ 3 = (-0 + ρ₀) / 2 →
        (∃! ρ : C(I, ℂ), ρ 0 = ρ₀ ∧ ∀ s, ρ s ^ 2 = gam ε s ^ 2 - 4) ∧
        ∀ ρ : C(I, ℂ), ρ 0 = ρ₀ → (∀ s, ρ s ^ 2 = gam ε s ^ 2 - 4) →
          ρ 1 = ρ₀ ∧
          (∃! u : C(I, ℂ), u 0 = u₀ ∧ ∀ s, u s ^ 3 = (-gam ε s + ρ s) / 2) ∧
          ∀ u : C(I, ℂ), u 0 = u₀ → (∀ s, u s ^ 3 = (-gam ε s + ρ s) / 2) →
            (∀ s, u s ≠ 0 ∧ (fam 3 (gam ε s)).IsRoot (u s + 1 / u s)) ∧ u 1 ≠ u₀ := by
  obtain ⟨-, hB, hroots, -⟩ := LargeCircle.large_circle
  obtain ⟨ε₀, h0, h⟩ := roots_move
  refine ⟨hB, hroots, ε₀, h0, fun ε hε hε' => ?_⟩
  obtain ⟨ha, hb, m1, m2, m3⟩ := h ε hε hε'
  have hγ := gam_mem ha hb
  have dest {x z : ℂ} (hm : Moves 3 (gam ε) x z) (y : ℂ) : Moves 3 (gam ε) x y ↔ y = z :=
    ⟨fun h => moves_unique (by norm_num) hγ h hm, fun h => h ▸ hm⟩
  have partb (g : ℂ → ℂ) (hg : ContinuousOn g (B 3)) (hg0 : ∀ t ∈ B 3, g t ≠ 0) (m : ℕ)
      (hm : 1 ≤ m) (ρ₀ : ℂ) (hρ₀ : ρ₀ ^ m = g 0) :
      (∃! ρ : C(I, ℂ), ρ 0 = ρ₀ ∧ ∀ s, ρ s ^ m = g (gam ε s)) ∧
        ∀ ρ : C(I, ℂ), ρ 0 = ρ₀ → (∀ s, ρ s ^ m = g (gam ε s)) → ρ 1 = ρ₀ :=
    ⟨root_follow hm ⟨fun s => g (gam ε s), hg.comp_continuous (gam ε).continuous hγ⟩
      (fun s => hg0 _ (hγ s)) (by simpa using hρ₀),
      fun ρ h1 h2 => (sign_returns ha hb hg hg0 hm h2).trans h1⟩
  refine ⟨hγ, ⟨dest m1, dest m2, dest m3⟩, partb, fun ρ₀ u₀ hρ₀ hu₀ => ?_⟩
  obtain ⟨e, back⟩ := partb (fun t => t ^ 2 - 4) (by fun_prop) (fun _ => disc_ne) 2 (by norm_num)
    ρ₀ hρ₀
  refine ⟨e, fun ρ h1 h2 => ⟨back ρ h1 h2, ?_, fun u k1 k2 => ?_⟩⟩
  · -- `v` is not `0`
    refine root_follow (by norm_num) ⟨fun s => (-gam ε s + ρ s) / 2, by fun_prop⟩ (fun s hv => ?_)
      (by simpa [h1] using hu₀)
    change (-gam ε s + ρ s) / 2 = 0 at hv
    have : (-gam ε s + ρ s) / 2 * ((-gam ε s - ρ s) / 2) = 1 := by linear_combination -h2 s / 4
    rw [hv, zero_mul] at this
    exact zero_ne_one this
  · have hu (s) := Layers.cardano (h2 s) (k2 s)
    refine ⟨hu, fun hback => ?_⟩
    -- `x = u + 1/u` would come back, but each root goes to another one
    have hx : Moves 3 (gam ε) (u₀ + 1 / u₀) (u₀ + 1 / u₀) :=
      ⟨⟨fun s => u s + 1 / u s,
        u.continuous.add (continuous_const.div u.continuous fun s => (hu s).1)⟩,
        by simp [k1], by simp [hback], fun s => (hu s).2⟩
    have hr : (fam 3 0).IsRoot (u₀ + 1 / u₀) := by simpa [k1] using (hu 0).2
    have hs : (√3 : ℂ) ≠ 0 := by simp
    rcases (hroots _).1 hr with h | h | h <;> rw [h] at hx
    · exact hs (neg_eq_zero.1 ((dest m1 _).1 hx).symm)
    · exact hs ((dest m3 _).1 hx)
    · exact hs (self_eq_neg.1 ((dest m2 _).1 hx).symm)

end Arche.Lessons.Next.N3Radicals.OneLayer
