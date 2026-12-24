import Mathlib

namespace Arche.Lessons.CompactSpaces.PeanoCurve
open Set Real Function Filter Topology
noncomputable section
abbrev Bits := ℕ → Bool
abbrev I := unitInterval

private def digit (b : Bool) : Fin 3 := if b then 2 else 0
private def code (a : Bits) : I :=
  ⟨ofDigits (digit ∘ a), ofDigits_nonneg _, ofDigits_le_one _⟩

private lemma embed : Topology.IsClosedEmbedding code := by
  have hc : Continuous code := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro a
    apply Metric.continuousAt_iff'.mpr
    intro ε p
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one p (show (3 : ℝ)⁻¹ < 1 by norm_num)
    have agree (k : ℕ) : ∀ᶠ b : Bits in 𝓝 a, ∀ i < k, b i = a i := by
      induction k with
      | zero => simp
      | succ k ih =>
        have same : ∀ᶠ b : Bits in 𝓝 a, b k = a k :=
          (continuous_apply k).continuousAt ((isOpen_discrete {a k}).mem_nhds rfl)
        filter_upwards [ih,same] with b hb he i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
        · exact hb i h
        exact he
    filter_upwards [agree n] with b hb
    rw [Real.dist_eq]
    have bound := abs_ofDigits_sub_ofDigits_le (x := digit ∘ b) (y := digit ∘ a)
      (n := n) (fun i hi => congrArg digit (hb i hi))
    exact bound.trans_lt (by simpa [inv_pow] using hn)
  have hi : Injective code := by
    intro a b h
    have skip (s : Bits) (i : ℕ) : (digit ∘ s) i ≠ 1 := by
      simp only [comp_apply, digit]
      split <;> decide
    -- The first unequal ternary digit dominates the remaining tail.
    have e := ofDigits_zero_two_sequence_unique (skip a) (skip b) (congrArg Subtype.val h)
    have inj : Injective digit := by decide
    exact funext fun i => inj (congrFun e i)
  exact hc.isClosedEmbedding hi

private def splitBits (a : Bits) : I × I :=
  (fromBinary (fun n => a (2*n)), fromBinary (fun n => a (2*n+1)))

private lemma shuffle : Continuous splitBits ∧ Surjective splitBits := by
  constructor
  · exact (fromBinary_continuous.comp (continuous_pi fun n => continuous_apply (2*n))).prodMk
      (fromBinary_continuous.comp (continuous_pi fun n => continuous_apply (2*n+1)))
  rintro ⟨x,y⟩
  obtain ⟨a, ha⟩ := fromBinary_surjective x
  obtain ⟨b, hb⟩ := fromBinary_surjective y
  let s : Bits := fun i => if i % 2 = 0 then a (i/2) else b (i/2)
  have e : (fun n => s (2*n)) = a := by
    funext n
    simp [s]
  have o : (fun n => s (2*n+1)) = b := by
    funext n
    simp only [s, show (2*n+1)%2 ≠ 0 by omega, ite_false, show (2*n+1)/2 = n by omega]
  exact ⟨s, by simp only [splitBits, e, o, ha, hb]⟩

private lemma extend {S : Set I} (hs : IsClosed S) (f : C(S,I)) :
    ∃ g : C(I,I), ∀ x : S, g x = f x := by
  obtain ⟨F,hF⟩ := ContinuousMap.exists_restrict_eq hs
    (⟨fun x => (f x : ℝ), f.continuous.subtypeVal⟩ : C(S,ℝ))
  have bound (x : I) : max 0 (min 1 (F x)) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
  refine ⟨⟨fun x => ⟨_, bound x⟩, Continuous.subtype_mk
    (continuous_const.max (continuous_const.min F.continuous)) _⟩, fun x => ?_⟩
  have h : F x = (f x : ℝ) := DFunLike.congr_fun hF x
  apply Subtype.ext
  change max 0 (min 1 (F x)) = _
  rw [h, min_eq_right (f x).property.2, max_eq_right (f x).property.1]

/-- top.compact.peano-curve.proof. Extend the two binary coordinates from the ternary image. -/
theorem curve : ∃ g : I → I × I, Continuous g ∧ Surjective g := by
  let e := embed.isEmbedding.toHomeomorph
  let h : C(range code, I × I) := ⟨splitBits ∘ e.symm, shuffle.1.comp e.symm.continuous⟩
  have onto : Surjective h := shuffle.2.comp e.symm.surjective
  obtain ⟨u,hu⟩ := extend embed.isClosed_range ⟨fun x => (h x).1, h.continuous.fst⟩
  obtain ⟨v,hv⟩ := extend embed.isClosed_range ⟨fun x => (h x).2, h.continuous.snd⟩
  refine ⟨fun x => (u x,v x), u.continuous.prodMk v.continuous, fun p => ?_⟩
  obtain ⟨x,rfl⟩ := onto p
  exact ⟨x, Prod.ext (hu x) (hv x)⟩
end
end Arche.Lessons.CompactSpaces.PeanoCurve
