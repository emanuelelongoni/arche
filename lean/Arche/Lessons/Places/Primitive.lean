import Mathlib
import Arche.Lessons.Padic.InverseLimit
import Arche.Lessons.Padic.Hensel

/-! nt.places.primitive.proof: a homogeneous equation has a nonzero `p`-adic zero exactly if modulo every
power of `p` it has a solution with a coordinate that `p` does not divide. -/

namespace Arche.Lessons.Places.Primitive
open MvPolynomial PadicInt Filter Topology Arche.Lessons.Padic.InverseLimit

variable {p : ℕ} [hp : Fact p.Prime] {k : ℕ}

/-- The value of `f` at a point of `ℤ_pᵏ`. -/
noncomputable def value (f : MvPolynomial (Fin k) ℤ) (x : Fin k → ℤ_[p]) : ℤ_[p] := eval₂ (Int.castRingHom ℤ_[p]) x f

lemma valueInt (f : MvPolynomial (Fin k) ℤ) (y : Fin k → ℤ) :
    value f (fun i => (y i : ℤ_[p])) = (eval y f : ℤ_[p]) :=
  (eval₂_comp (Int.castRingHom ℤ_[p]) y f).symm

lemma valueCoe (f : MvPolynomial (Fin k) ℤ) (x : Fin k → ℤ_[p]) :
    eval₂ (Int.castRingHom ℚ_[p]) (fun i => (x i : ℚ_[p])) f = (value f x : ℚ_[p]) := by
  unfold value
  rw [show ((eval₂ (Int.castRingHom ℤ_[p]) x f : ℤ_[p]) : ℚ_[p]) = PadicInt.Coe.ringHom (eval₂ (Int.castRingHom ℤ_[p]) x f)
    from rfl,hom_eval₂]
  congr 1

/-- Step 1, the multiplication by a number: a nonzero zero may be taken in `ℤ_pᵏ` with a coordinate of size `1`. -/
lemma scale {f : MvPolynomial (Fin k) ℤ} {d : ℕ} (hf : f.IsHomogeneous d) {x : Fin k → ℚ_[p]} (ne : x ≠ 0)
    (e : eval₂ (Int.castRingHom ℚ_[p]) x f = 0) :
    ∃ w : Fin k → ℤ_[p], (∃ i, ‖w i‖ = 1) ∧ value f w = 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  have : Nonempty (Fin k) := ⟨j⟩
  obtain ⟨i,hi⟩ := Finite.exists_max (fun i => ‖x i‖)
  have pos : 0 < ‖x i‖ := (norm_pos_iff.mpr hj).trans_le (hi j)
  -- the power of `p` of the same size as `x i`
  let c := (p : ℚ_[p])^(-(x i).valuation)
  have hc : ‖c‖*‖x i‖ = 1 := by
    have pp : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    rw [show c = (p : ℚ_[p])^(-(x i).valuation) from rfl,norm_zpow,Padic.norm_p,
      Padic.norm_eq_zpow_neg_valuation (norm_pos_iff.mp pos),inv_zpow,inv_mul_cancel₀ (by positivity)]
  have int (l) : ‖c*x l‖ ≤ 1 := by
    rw [norm_mul,← hc]; exact mul_le_mul_of_nonneg_left (hi l) (norm_nonneg _)
  refine ⟨fun l => ⟨c*x l,int l⟩,⟨i,?_⟩,?_⟩
  · change ‖c*x i‖ = 1; rw [norm_mul,hc]
  · apply PadicInt.coe_eq_zero.mp
    refine (valueCoe f _).symm.trans ?_
    change eval₂ (Int.castRingHom ℚ_[p]) (fun l => c*x l) f = 0
    rw [eval₂_eq_eval_map] at e ⊢
    have hom := (hf.map (Int.castRingHom ℚ_[p])).eval_smul c x
    rw [show (fun l => c*x l) = c • x from rfl,hom,e,mul_zero]

lemma unitInt (z : ℤ) : ‖(z : ℤ_[p])‖ = 1 ↔ ¬ (p : ℤ) ∣ z := by
  rw [← norm_int_lt_one_iff_dvd (p := p),not_lt]
  exact ⟨fun h => h.ge,fun h => le_antisymm (norm_le_one _) h⟩

/-- Step 1. A nonzero zero gives a solution modulo `pⁿ` for every `n`. -/
theorem toRemainders {f : MvPolynomial (Fin k) ℤ} {d : ℕ} (hf : f.IsHomogeneous d) {x : Fin k → ℚ_[p]} (ne : x ≠ 0)
    (e : eval₂ (Int.castRingHom ℚ_[p]) x f = 0) (n : ℕ) (hn : 1 ≤ n) :
    ∃ y : Fin k → ℤ, (p : ℤ)^n ∣ eval y f ∧ ∃ i, ¬ (p : ℤ) ∣ y i := by
  obtain ⟨w,⟨i,hi⟩,hw⟩ := scale hf ne e
  choose a ha using fun i => (inverseLimit.1 (w i) n).exists
  have same (i) : red p n (a i) = red p n (w i) := ((close n _ _).mpr (ha i).2).symm
  refine ⟨fun i => a i,?_,i,?_⟩
  · -- `f(y) ≡ f(x) = 0`
    have z : red p n (value f fun i => ((a i : ℤ) : ℤ_[p])) = 0 := by
      rw [← map_zero (red p n),← hw]
      unfold value
      rw [hom_eval₂,hom_eval₂]
      congr 1
      funext i; simpa using same i
    rw [valueInt,map_intCast] at z
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z
  · rw [← unitInt]
    -- `|x_i| = 1` and `|x_i - y_i| < 1`
    have lt : dist (w i) (a i) < 1 := (ha i).2.trans_lt (pow_lt_one₀ (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)) (by omega))
    rw [dist_eq_norm] at lt
    have := Arche.Lessons.Padic.Hensel.stable (x := (a i : ℤ_[p])) (y := w i) (by rw [norm_sub_rev,hi]; exact lt)
    simpa [hi] using this

/-- Step 2. Solutions modulo every power give a nonzero zero, the limit of a subsequence. -/
theorem fromRemainders {f : MvPolynomial (Fin k) ℤ}
    (h : ∀ n : ℕ, 1 ≤ n → ∃ y : Fin k → ℤ, (p : ℤ)^n ∣ eval y f ∧ ∃ i, ¬ (p : ℤ) ∣ y i) :
    ∃ x : Fin k → ℚ_[p], x ≠ 0 ∧ eval₂ (Int.castRingHom ℚ_[p]) x f = 0 := by
  choose y hy j hj using fun n => h (n+1) (by omega)
  -- one index `i` occurs for infinitely many `n`
  obtain ⟨i,hi⟩ : ∃ i, ∃ᶠ n in atTop, j n = i := by
    apply frequently_exists.mp
    exact (Eventually.of_forall fun n => ⟨j n,rfl⟩).frequently
  obtain ⟨φ,hφ,hφi⟩ := extraction_of_frequently_atTop hi
  let u : ℕ → Fin k → ℤ_[p] := fun n l => (y (φ n) l : ℤ_[p])
  -- a subsequence that converges in every coordinate
  let : CompactSpace ℤ_[p] := isCompact_univ_iff.mp (inverseLimit (p := p)).2.2.isCompact
  obtain ⟨x,ψ,hψ,hx⟩ := CompactSpace.tendsto_subseq u
  have size : ‖x i‖ = 1 := by
    have t := ((tendsto_pi_nhds.mp hx) i).norm
    refine tendsto_nhds_unique t (tendsto_const_nhds.congr fun n => ?_)
    have := hj (φ (ψ n))
    rw [hφi] at this
    exact ((unitInt _).mpr this).symm
  have cont : Continuous (value (p := p) f) := by
    unfold value
    simp_rw [eval₂_eq_eval_map]
    exact continuous_eval _
  have small : Tendsto (fun n => value f (fun l => (y n l : ℤ_[p]))) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ ((shrink (p := p)).comp (tendsto_add_atTop_nat 1))
    intro n
    change ‖_-0‖ ≤ radius p (n+1)
    rw [sub_zero,valueInt,radius,inv_pow,← zpow_natCast,← zpow_neg]
    exact norm_int_le_pow_iff_dvd.mpr (hy n)
  have zero : value f x = 0 := tendsto_nhds_unique (cont.continuousAt.tendsto.comp hx)
    (small.comp (hφ.comp hψ).tendsto_atTop)
  refine ⟨fun l => x l,fun z => ?_,by rw [valueCoe,zero]; rfl⟩
  have : x i = 0 := PadicInt.coe_eq_zero.mp (congrFun z i)
  rw [this,norm_zero] at size
  exact zero_ne_one size

/-- nt.places.primitive.proof -/
theorem main {f : MvPolynomial (Fin k) ℤ} {d : ℕ} (hf : f.IsHomogeneous d) :
    (∃ x : Fin k → ℚ_[p], x ≠ 0 ∧ eval₂ (Int.castRingHom ℚ_[p]) x f = 0) ↔
    ∀ n : ℕ, 1 ≤ n → ∃ y : Fin k → ℤ, (p : ℤ)^n ∣ eval y f ∧ ∃ i, ¬ (p : ℤ) ∣ y i :=
  ⟨fun ⟨_,ne,e⟩ n hn => toRemainders hf ne e n hn,fromRemainders⟩

end Arche.Lessons.Places.Primitive
