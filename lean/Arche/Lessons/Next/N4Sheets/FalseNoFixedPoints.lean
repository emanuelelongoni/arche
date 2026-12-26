import Mathlib
import Arche.Lessons.Approximation.Kronecker
import Arche.Lessons.Coverings.FreeQuotient
import Arche.Lessons.Loops.Lifting

/-!
`top.sheets.false-no-fixed-points.witness`: the integers act on the circle by the turns by `kα`,
with `α` irrational. No point is fixed, but the map to the space of orbits is not a covering. For a
finite group and a Hausdorff space it is one.
-/

open Set Topology
open Arche.Lessons.Loops Lifting
noncomputable section
namespace Arche.Lessons.Next.N4Sheets.FalseNoFixedPoints

/-- The group of the integers, written as a product. -/
abbrev Z := Multiplicative ℤ

/-- The number `k` acts on the circle by `z ↦ e(kα) z`, where `e(t) = exp(2πit)`. -/
@[implicit_reducible] def turning (α : ℝ) : MulAction Z Circle where
  smul k z := e (k.toAdd * α) * z
  one_smul z := by change e ((0 : ℤ) * α) * z = z; simp
  mul_smul k l z := by
    change e (((k.toAdd + l.toAdd : ℤ) : ℝ) * α) * z = e (k.toAdd * α) * (e (l.toAdd * α) * z)
    rw [Int.cast_add, add_mul, eadd, mul_assoc]

/-- The space of orbits and the map to it. -/
abbrev Orbits (α : ℝ) := letI := turning α; MulAction.orbitRel.Quotient Z Circle
abbrev toOrbit (α : ℝ) : Circle → Orbits α := letI := turning α; Quotient.mk (MulAction.orbitRel Z Circle)

variable {α : ℝ}

/-- `kα` is not an integer for `k ≠ 0`, so no point is fixed. -/
lemma no_fixed (ha : Irrational α) (k : Z) (z : Circle) (h : (turning α).smul k z = z) : k = 1 := by
  change e (k.toAdd * α) * z = z at h
  obtain ⟨n, hn⟩ := integral.mp (mul_eq_right.mp h)
  by_contra hk
  have h0 : k.toAdd ≠ 0 := fun h => hk (toAdd_eq_zero.mp h)
  exact (ha.intCast_mul h0).ne_int n hn

/-- A nonempty open set of the circle contains a point of every orbit. -/
lemma meets (ha : Irrational α) {W : Set Circle} (hW : IsOpen W) (hn : W.Nonempty) (w : Circle) :
    ∃ k : Z, (turning α).smul k w ∈ W := by
  obtain ⟨v, hv⟩ := hn
  have ho : IsOpen ((fun t => e t * w) ⁻¹' W) := hW.preimage (by fun_prop)
  have hx : ell (v / w) ∈ (fun t => e t * w) ⁻¹' W := by
    rw [mem_preimage, sectionE, div_mul_cancel]; exact hv
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho _ hx
  obtain ⟨n, m, -, l, r⟩ := Approximation.Kronecker.smallSteps ha
    (show ell (v / w) - ε < ell (v / w) + ε by linarith)
  refine ⟨Multiplicative.ofAdd n, ?_⟩
  have : e (n * α - m) * w ∈ W := hb (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  rwa [esub, integral.mpr ⟨m, rfl⟩, div_one] at this

/-- The space of orbits has only two open sets. -/
lemma two_open (ha : Irrational α) (W : Set (Orbits α)) (hW : IsOpen W) : W = ∅ ∨ W = univ := by
  rcases W.eq_empty_or_nonempty with h | ⟨⟨z⟩, hz⟩
  · exact .inl h
  refine .inr (eq_univ_of_forall ?_)
  rintro ⟨w⟩
  obtain ⟨k, hk⟩ := meets ha (hW.preimage continuous_quot_mk) ⟨z, hz⟩ w
  have : toOrbit α ((turning α).smul k w) = toOrbit α w := by
    let := turning α
    exact Quotient.sound ⟨k, rfl⟩
  change toOrbit α w ∈ W
  rw [← this]; exact hk

/-- Every orbit is countable and the circle is not, so there are infinitely many orbits. -/
lemma infinitely_many (α : ℝ) : Infinite (Orbits α) := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  have each (x : Orbits α) : (toOrbit α ⁻¹' {x}).Countable := by
    obtain ⟨z⟩ := x
    refine (countable_range fun k : Z => (turning α).smul k z).mono fun w hw => ?_
    let := turning α
    exact Quotient.exact (show toOrbit α w = toOrbit α z from hw)
  have all : (univ : Set Circle).Countable := by
    refine (countable_iUnion each).mono fun z _ => mem_iUnion.mpr ⟨toOrbit α z, rfl⟩
  -- the numbers from `0` to `1` give different points of the circle
  have inj : InjOn e (Ico 0 1) := by
    intro s hs t ht h
    have : e (s - t) = 1 := by rw [esub, h, div_self']
    obtain ⟨n, hn⟩ := integral.mp this
    have h1 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith [hs.2, ht.1])
    have h2 : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith [hs.1, ht.2])
    have : n = 0 := by omega
    rw [this] at hn
    simpa [sub_eq_zero] using hn
  have := (mapsTo_univ e _).countable_of_injOn inj all
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ico_real one_pos] at this
  exact absurd this (not_le.mpr Cardinal.aleph0_lt_continuum)

/-- The map to the space of orbits is not a covering. -/
lemma not_covering (ha : Irrational α) : ¬ IsCoveringMap (toOrbit α) := by
  intro c
  -- an evenly covered set that is not empty is the whole space
  obtain ⟨-, U, hU, oU, -, H, hH⟩ := c (toOrbit α 1)
  have whole : U = univ := (two_open ha U oU).resolve_left (Set.nonempty_of_mem hU).ne_empty
  -- one sheet over it, as a map from `U` to the circle
  let i := (H ⟨1, hU⟩).2
  let s : U → Circle := fun a => (H.symm (a, i)).1
  have cs : Continuous s := by fun_prop
  have above (a : U) : toOrbit α (s a) = a := by
    have := hH (H.symm (a, i))
    rw [H.apply_symm_apply] at this
    exact this.symm
  -- two points of it, and an open set that contains one of them and not the other
  have := infinitely_many α
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (Orbits α)
  let x' : U := ⟨x, whole ▸ mem_univ x⟩
  let y' : U := ⟨y, whole ▸ mem_univ y⟩
  have ne : s x' ≠ s y' := fun h => hxy (by simpa [above, x', y'] using congrArg (toOrbit α) h)
  have op : IsOpen (s ⁻¹' {s y'}ᶜ) := isOpen_compl_singleton.preimage cs
  rcases two_open ha _ (oU.isOpenMap_subtypeVal _ op) with h | h
  · have : x ∈ Subtype.val '' (s ⁻¹' {s y'}ᶜ) := ⟨x', ne, rfl⟩
    rw [h] at this; exact this
  · obtain ⟨z, hz, e⟩ : y ∈ Subtype.val '' (s ⁻¹' {s y'}ᶜ) := h ▸ mem_univ y
    exact hz (congrArg s (Subtype.ext e : z = y'))

/-- What is true: a finite group that acts on a Hausdorff space without fixed points. `V` is the
intersection of the sets `g⁻¹ U_g`. -/
theorem finite_free {G E X : Type*} [Group G] [Finite G] [TopologicalSpace E] [T2Space E]
    [TopologicalSpace X] [MulAction G E] [ContinuousConstSMul G E]
    (free : ∀ (g : G) (x : E), g • x = x → g = 1) {q : E → X} (hq : IsQuotientMap q)
    (orb : ∀ {x y}, q x = q y ↔ x ∈ MulAction.orbit G y) : IsQuotientCoveringMap q G := by
  refine { hq, ‹ContinuousConstSMul G E› with
    apply_eq_iff_mem_orbit := orb
    disjoint := fun x => ?_ }
  obtain ⟨U, hU, dis⟩ := (finite_range fun g : G => g • x).t2_separation
  let V := ⋂ g : G, (g • ·) ⁻¹' U (g • x)
  have hV : V ∈ 𝓝 x := by
    refine Filter.iInter_mem.mpr fun g => ?_
    exact ((hU (g • x)).2.preimage (continuous_const_smul g)).mem_nhds (hU (g • x)).1
  refine ⟨V, hV, fun g => ?_⟩
  rintro ⟨_, ⟨v, hv, rfl⟩, hw⟩
  by_contra hg
  have h1 : g • v ∈ U (g • x) := mem_iInter.mp hv g
  have h2 : g • v ∈ U x := by simpa using mem_iInter.mp hw 1
  exact disjoint_left.mp (dis ⟨g, rfl⟩ ⟨1, one_smul _ _⟩ fun h => hg (free g x h)) h1 h2

/-- The refuted claim, for all groups and spaces in the lowest universe. -/
def Claim : Prop := ∀ (G E : Type) [Group G] [TopologicalSpace E] [MulAction G E]
  [ContinuousConstSMul G E], (∀ (g : G) (x : E), g • x = x → g = 1) →
    IsCoveringMap (Quotient.mk (MulAction.orbitRel G E))

/-- `top.sheets.false-no-fixed-points.witness`. For irrational `α` the integers act on the circle by
homeomorphisms `z ↦ e(kα) z`, and only `k = 0` has a fixed point. The space of orbits has only two
open sets and infinitely many points, and the map to it is not a covering. So the claim is false. It
is true for a finite group that acts on a Hausdorff space. -/
theorem witness :
    (∀ α : ℝ, Irrational α →
      (∀ (k : ℤ) (z : Circle), ((turning α).smul (Multiplicative.ofAdd k) z : Circle) =
        Circle.exp (k * α * (2 * Real.pi)) * z) ∧
      (∀ k : Z, Continuous ((turning α).smul k)) ∧
      (∀ (k : Z) (z : Circle), (turning α).smul k z = z → k = 1) ∧
      (∀ W : Set (Orbits α), IsOpen W → W = ∅ ∨ W = univ) ∧ Infinite (Orbits α) ∧
      ¬ IsCoveringMap (toOrbit α)) ∧
    ¬ Claim ∧
    ∀ (G E : Type*) [Group G] [Finite G] [TopologicalSpace E] [T2Space E] [MulAction G E]
      [ContinuousConstSMul G E], (∀ (g : G) (x : E), g • x = x → g = 1) →
      IsCoveringMap (Quotient.mk (MulAction.orbitRel G E)) := by
  have cont (α : ℝ) (k : Z) : Continuous ((turning α).smul k) :=
    continuous_const.mul continuous_id
  refine ⟨fun α ha => ⟨fun _ _ => rfl, cont α, no_fixed ha, two_open ha, infinitely_many α,
    not_covering ha⟩, fun h => ?_, fun G E _ _ _ _ _ _ free => ?_⟩
  · let := turning √2
    have : ContinuousConstSMul Z Circle := ⟨cont √2⟩
    exact not_covering irrational_sqrt_two (h Z Circle (no_fixed irrational_sqrt_two))
  · exact Coverings.FreeQuotient.covering (G := G)
      (finite_free free isQuotientMap_quotient_mk' Quotient.eq'')

end Arche.Lessons.Next.N4Sheets.FalseNoFixedPoints
