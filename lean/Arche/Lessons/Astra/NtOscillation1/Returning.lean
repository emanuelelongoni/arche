import Arche.Lessons.Astra.NtOscillation1.Window
import Arche.Lessons.Astra.NtOscillation1.Box
namespace Arche.Lessons.Astra.NtOscillation1.Returning
noncomputable section
open Mean Window Box Filter Topology Set
open scoped ComplexOrder
theorem lattice {ι : Type} [Fintype ι] [DecidableEq ι]
    (m : (ι → ℤ) →+ ℝ) (hm : Function.Injective m)
    (s : Finset ℝ) (n : ℝ → ι → ℤ) (hn : ∀ x ∈ s, m (n x) = x)
    {g r} (h : Data g r) (T v : ℝ) (hs : ∀ x, |x| < T → r x ≠ 0 → x ∈ s) :
    0 ≤ ∑ x ∈ s, (len T x : ℂ) * wave x v * r x := by
  classical
  let A (x : ℝ) := (len T x : ℂ) * wave x v * r x
  have hp (M : ℕ) : 0 ≤ ∑ x ∈ s, (pairs M (n x) : ℂ) * A x := by
    let b := box ι M
    let f (p : (ι → ℤ) × (ι → ℤ)) := m p.1 - m p.2
    have h1 : 0 ≤ ∑ p ∈ b ×ˢ b, A (f p) :=
      mean h _ f (fun p => (len T (f p) : ℂ) * wave (f p) v) (window b m T v)
    refine h1.trans_eq ?_
    calc
      _ = ∑ p ∈ b ×ˢ b, ∑ x ∈ s, if p.1-p.2 = n x then A x else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        have e (x) (hx : x ∈ s) : p.1 - p.2 = n x ↔ f p = x := by
          rw [← hm.eq_iff, map_sub, hn x hx]
        by_cases hf : f p ∈ s
        · rw [Finset.sum_eq_single_of_mem _ hf, ite_eq_left ((e _ hf).mpr rfl)]
          exact fun x hx ne => ite_eq_right (mt (e x hx).mp (Ne.symm ne))
        · rw [Finset.sum_eq_zero (fun x hx => ite_eq_right (fun he => hf ((e x hx).mp he ▸ hx)))]
          by_cases hx : |f p| < T
          · have hz : r (f p) = 0 := by by_contra hz; exact hf (hs _ hx hz)
            simp [A,hz]
          · simp [A,len,max_eq_right (sub_nonpos.mpr (le_of_not_gt hx))]
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rfl
  have ht (x : ℝ) : Tendsto (fun M : ℕ => (↑((pairs M (n x) : ℝ) / (M : ℝ)^Fintype.card ι) : ℂ)
      * A x) atTop (𝓝 (A x)) := by
    simpa using ((Complex.continuous_ofReal.tendsto _).comp (ratio (n x))).mul_const (A x)
  refine ge_of_tendsto (tendsto_finsetSum s (fun x _ => ht x)) ?_
  filter_upwards with M
  have h0 : 0 ≤ (↑(((M : ℝ)^Fintype.card ι)⁻¹) : ℂ) :=
    Complex.nonneg_iff.mpr ⟨by change 0 ≤ ((M : ℝ)^Fintype.card ι)⁻¹; positivity,rfl⟩
  refine (mul_nonneg h0 (hp M)).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast
  ring

theorem certificate {g r} (h : Data g r) (T v : ℝ) (hT : 0 < T)
    (s : Finset ℝ) (hs : ∀ x, x ∈ s ↔ |x| < T ∧ r x ≠ 0) :
    0 ≤ ∑ x ∈ s, (↑(1 - |x| / T) : ℂ) * r x * wave x v := by
  classical
  let V := Submodule.span ℤ (s : Set ℝ)
  have : Module.Finite ℤ V := Module.Finite.of_fg (Submodule.fg_span s.finite_toSet)
  let e := (Module.Free.chooseBasis ℤ V).equivFun
  let m := V.subtype.toAddMonoidHom.comp e.symm.toAddMonoidHom
  let n (x : ℝ) := if hx : x ∈ s then e ⟨x, Submodule.subset_span hx⟩ else 0
  have hn (x) (hx : x ∈ s) : m (n x) = x := by
    simp [m,n,hx]
  have hi : Function.Injective m := Subtype.val_injective.comp e.symm.injective
  have hp := lattice m hi s n hn h T v (fun x hx hr => (hs x).mpr ⟨hx,hr⟩)
  have h0 : 0 ≤ (↑T⁻¹ : ℂ) := Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr hT.le,rfl⟩
  refine (mul_nonneg h0 hp).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [len, max_eq_left (sub_nonneg.mpr ((hs x).mp hx).1.le)]
  push_cast
  have ht : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp

open MeasureTheory
open scoped ComplexConjugate
lemma symmetry {g r} (h : Data g r) (x : ℝ) : r (-x) = conj (r x) := by
  refine tendsto_nhds_unique (h.lim (-x)) ((continuous_star.continuousAt.tendsto.comp
    (h.lim x)).congr ?_)
  intro d
  change conj ((d:ℂ) * ∫ u in Ici 0, Mean.ker g d x u) = _
  rw [map_mul, ← integral_conj]
  simp [Mean.ker, ← Complex.exp_conj]

theorem exampleSum (s : Finset ℝ) (c : ℝ → ℂ) (g : ℝ → ℝ)
    (hg : ∀ u ≥ 0, (g u : ℂ) = ∑ y ∈ s, c y * wave y u)
    {x : ℝ} (hx : x ∈ s) :
    Tendsto (fun d : ℝ => (d : ℂ) * ∫ u in Ici 0, ker g d x u) (𝓝[>] 0) (𝓝 (c x)) := by
  let a (y d : ℝ) := Complex.I * ((y:ℂ) - x) - d
  have ht (y : ℝ) : Tendsto (fun d : ℝ => (d:ℂ) * (c y * (-1 / a y d)))
      (𝓝[>] 0) (𝓝 (if y = x then c y else 0)) := by
    by_cases hy : y = x
    · rw [ite_eq_left hy]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
      have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      simp [a,hy]
      field_simp
    · rw [ite_eq_right hy]
      have h0 : a y 0 ≠ 0 := by simp [a,Complex.I_ne_zero,sub_eq_zero,hy]
      have hc : ContinuousAt (fun d : ℝ => (d:ℂ) * (c y * (-1 / a y d))) 0 := by
        have : Continuous (a y) := by unfold a; fun_prop
        fun_prop
      simpa using (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  have h := tendsto_finsetSum s (fun y _ => ht y)
  simp only [Finset.sum_ite_eq', hx, ↓reduceIte] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
  have ha (y) : (a y d).re < 0 := by simp [a,hd]
  rw [integral_Ici_eq_integral_Ioi]
  have he : ∫ u in Ioi 0, ker g d x u =
      ∫ u in Ioi (0:ℝ), ∑ y ∈ s, c y * Complex.exp (a y d * u) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [Mean.ker,hg u (le_of_lt hu),Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_assoc,wave,← Complex.exp_add]
    unfold a
    congr 2
    ring
  rw [he,integral_finsetSum _ (fun y _ => (integrableOn_exp_mul_complex_Ioi
    (ha y) 0).const_mul (c y)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul,integral_exp_mul_complex_Ioi (ha y)]
  simp
end
end Arche.Lessons.Astra.NtOscillation1.Returning
