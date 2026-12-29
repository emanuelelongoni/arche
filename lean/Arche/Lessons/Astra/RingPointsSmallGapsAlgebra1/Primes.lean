import Arche.Lessons.First.W6Points.Continuous

open Set
open Arche.Lessons.First.W6Points.Continuous

namespace Arche.Lessons.Astra.RingPointsSmallGapsAlgebra1.Primes

variable {a b : ℝ}

private noncomputable def tent (x : Icc a b) (δ : ℝ) : C(Icc a b, ℝ) :=
  ⟨fun t => max 0 (δ - |t.val - x.val|),
    continuous_const.max (continuous_const.sub (continuous_subtypeVal.sub continuous_const).abs)⟩

private lemma tent_at (x : Icc a b) {δ : ℝ} (hδ : 0 < δ) :
    tent x δ x = δ := by
  change max 0 (δ - |x.val - x.val|) = δ
  simp [max_eq_right hδ.le]

private lemma tent_zero (x t : Icc a b) {δ : ℝ} (ht : δ ≤ |t.val - x.val|) :
    tent x δ t = 0 := max_eq_left (sub_nonpos.mpr ht)

private lemma tent_separates (x y : Icc a b) (δ : ℝ)
    (hδ : δ + δ = |x.val - y.val|) : tent x δ * tent y δ = 0 := by
  ext t
  change tent x δ t * tent y δ t = 0
  have ht : |x.val - y.val| ≤ |t.val - x.val| + |t.val - y.val| := by
    calc
      |x.val - y.val| = |(x.val - t.val) + (t.val - y.val)| := by congr 1; ring
      _ ≤ |x.val - t.val| + |t.val - y.val| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm x.val t.val]
  by_cases hx : δ ≤ |t.val - x.val|
  · rw [tent_zero x t hx, zero_mul]
  · have hy : δ ≤ |t.val - y.val| := by linarith [lt_of_not_ge hx]
    rw [tent_zero y t hy, mul_zero]

private lemma above_point {P : Ideal C(Icc a b, ℝ)} (hp : P.IsPrime) :
    ∃ x : Icc a b, P ≤ M x := by
  obtain ⟨J, hJ, hPJ⟩ := Ideal.exists_le_maximal P hp.ne_top
  obtain ⟨x, rfl⟩ := step2 J hJ
  exact ⟨x, hPJ⟩

private lemma only_point {P : Ideal C(Icc a b, ℝ)} (hp : P.IsPrime)
    {x y : Icc a b} (hx : P ≤ M x) (hy : P ≤ M y) : x = y := by
  by_contra hne
  let δ := |x.val - y.val| / 2
  have hδ : 0 < δ := by
    exact half_pos (abs_pos.mpr (sub_ne_zero.mpr (fun h => hne (Subtype.ext h))))
  have hmul := tent_separates x y δ (by dsimp [δ]; ring)
  have hm : tent x δ * tent y δ ∈ P := hmul ▸ P.zero_mem
  rcases hp.mem_or_mem hm with hm | hm
  · have : tent x δ x = 0 := hx hm
    rw [tent_at x hδ] at this
    exact hδ.ne' this
  · have : tent y δ y = 0 := hy hm
    rw [tent_at y hδ] at this
    exact hδ.ne' this

private noncomputable def nearZero (x : Icc a b) : Ideal C(Icc a b, ℝ) where
  carrier := {f | ∃ ε > 0, ∀ t : Icc a b, |t.val - x.val| < ε → f t = 0}
  zero_mem' := ⟨1, zero_lt_one, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨ε, hε, hf⟩ ⟨η, hη, hg⟩
    refine ⟨min ε η, lt_min hε hη, fun t ht => ?_⟩
    change f t + g t = 0
    rw [hf t (ht.trans_le (min_le_left _ _)), hg t (ht.trans_le (min_le_right _ _)), add_zero]
  smul_mem' := by
    rintro g f ⟨ε, hε, hf⟩
    refine ⟨ε, hε, fun t ht => ?_⟩
    change g t * f t = 0
    rw [hf t ht, mul_zero]

private noncomputable def difference (x : Icc a b) : C(Icc a b, ℝ) :=
  ⟨fun t => t.val - x.val, continuous_subtypeVal.sub continuous_const⟩

private lemma nearby (hab : a < b) (x : Icc a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Icc a b, t.val ≠ x.val ∧ |t.val - x.val| < ε := by
  by_cases hx : x.val < b
  · let h := min (ε / 2) ((b - x.val) / 2)
    have hpos : 0 < h := lt_min (half_pos hε) (half_pos (sub_pos.mpr hx))
    have h1 : h ≤ ε / 2 := min_le_left _ _
    have h2 : h ≤ (b - x.val) / 2 := min_le_right _ _
    have h3 := x.property.1
    let t : Icc a b := ⟨x.val + h, by constructor <;> linarith⟩
    refine ⟨t, by change x.val + h ≠ x.val; linarith, ?_⟩
    change |x.val + h - x.val| < ε
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hx' : x.val = b := le_antisymm x.property.2 (le_of_not_gt hx)
    let h := min (ε / 2) ((x.val - a) / 2)
    have hpos : 0 < h := lt_min (half_pos hε) (half_pos (by linarith))
    have h1 : h ≤ ε / 2 := min_le_left _ _
    have h2 : h ≤ (x.val - a) / 2 := min_le_right _ _
    let t : Icc a b := ⟨x.val - h, by constructor <;> linarith⟩
    refine ⟨t, by change x.val - h ≠ x.val; linarith, ?_⟩
    change |x.val - h - x.val| < ε
    rw [abs_of_nonpos (by linarith)]
    linarith

private lemma powers_avoid (hab : a < b) (x : Icc a b) :
    Disjoint (nearZero x : Set C(Icc a b, ℝ)) (Submonoid.powers (difference x)) := by
  refine Set.disjoint_left.mpr ?_
  intro f hf hp
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hp
  obtain ⟨ε, hε, h⟩ := hf
  obtain ⟨t, ht, hd⟩ := nearby hab x hε
  have hz := h t hd
  change (t.val - x.val) ^ n = 0 at hz
  exact (pow_ne_zero n (sub_ne_zero.mpr ht)) hz

/-- Part (a), and the proper nonmaximal prime contained in each point ideal in part (b). -/
theorem continuousPrimes (a b : ℝ) (hab : a < b) :
    (∀ P : Ideal C(Icc a b, ℝ), P.IsPrime → ∃! x : Icc a b, P ≤ M x) ∧
    ∀ x : Icc a b, ∃ P : Ideal C(Icc a b, ℝ), P.IsPrime ∧ P < M x ∧ ¬ P.IsMaximal := by
  refine ⟨?_, ?_⟩
  · intro P hp
    obtain ⟨x, hx⟩ := above_point hp
    exact ⟨x, hx, fun y hy => only_point hp hy hx⟩
  · intro x
    obtain ⟨P, hp, hO, hd⟩ := (nearZero x).exists_le_prime_disjoint
      (Submonoid.powers (difference x)) (powers_avoid hab x)
    obtain ⟨y, hy⟩ := above_point hp
    have eq : y = x := by
      by_contra hne
      let δ := |x.val - y.val| / 2
      have hδ : 0 < δ := half_pos (abs_pos.mpr (sub_ne_zero.mpr
        (fun h => hne (Subtype.ext h.symm))))
      have hnear : tent y δ ∈ nearZero x := by
        refine ⟨δ, hδ, fun t ht => tent_zero y t ?_⟩
        have hdist : |x.val - y.val| ≤ |t.val - x.val| + |t.val - y.val| := by
          calc
            |x.val - y.val| = |(x.val - t.val) + (t.val - y.val)| := by congr 1; ring
            _ ≤ |x.val - t.val| + |t.val - y.val| := abs_add_le _ _
            _ = _ := by rw [abs_sub_comm x.val t.val]
        dsimp [δ] at *
        linarith
      have hz : tent y δ y = 0 := hy (hO hnear)
      rw [tent_at y hδ] at hz
      exact hδ.ne' hz
    subst y
    have hn : difference x ∉ P := fun hm =>
      Set.disjoint_left.mp hd hm (Submonoid.mem_powers _)
    have hx : difference x ∈ M x := by change x.val - x.val = 0; exact sub_self _
    have hlt : P < M x := lt_of_le_of_ne hy (fun h => hn (h.symm ▸ hx))
    exact ⟨P, hp, hlt, fun hmax =>
      hlt.ne (hmax.eq_of_le (point_maximal x).ne_top hy)⟩

end Arche.Lessons.Astra.RingPointsSmallGapsAlgebra1.Primes
