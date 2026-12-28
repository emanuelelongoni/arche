import Arche.Lessons.Astra.NtProgressions1.Example

namespace Arche.Lessons.Astra.NtProgressions1.Product

noncomputable section
open Complex Filter Finset Topology
variable {q : ℕ} (χ : DirichletCharacter ℂ q)

def first (p : ℕ) : ℂ := if p.Prime then χ p / (p:ℂ) else 0
def z (s : ℝ) (p : ℕ) := ((p:ℝ)^(-s)) • first χ p
def rest (p : ℕ) (s : ℝ) := -log (1-z χ s p) - z χ s p
def part (n : ℕ) (s : ℝ) := ∑ p ∈ range n, z χ s p

lemma uniform {l : ℂ} (h : Tendsto (fun n => ∑ i ∈ range n, first χ i) atTop (𝓝 l)) :
    UniformCauchySeqOn (part χ) atTop (Set.Ici 0) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε he
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp h.cauchySeq (ε/2) (half_pos he)
  have bound (m n : ℕ) (hm : N+1 ≤ m) (hmn : m ≤ n) (s : ℝ) (hs : 0 ≤ s) :
      dist (part χ n s) (part χ m s) < ε := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [dist_eq_norm,part,part,sum_range_add,add_sub_cancel_left]
    let w := fun i : ℕ => ((m+i : ℕ) : ℝ)^(-s)
    have hw : Antitone w := by
      intro i j le
      have : 0 < m := by omega
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.add_le_add_left le m)
        (neg_nonpos.mpr hs)
    have b (k : ℕ) (_ : k ≤ r) : ‖∑ i ∈ range k, first χ (m+i)‖ ≤ ε/2 := by
      have g := hN (m+k) (by omega) m (by omega)
      rw [dist_eq_norm,sum_range_add,add_sub_cancel_left] at g
      exact g.le
    refine lt_of_le_of_lt (TauCeti.norm_sum_range_smul_le_of_antitoneOn
      (w := w) b (hw.antitoneOn _) (by unfold w; positivity)) ?_
    have e : w 0 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast (show 1 ≤ m+0 by omega)) (neg_nonpos.mpr hs)
    exact (mul_le_of_le_one_right (half_pos he).le e).trans_lt (half_lt_self he)
  refine ⟨N+1,fun m hm n hn s hs => ?_⟩
  rcases le_total n m with a|a
  · exact bound n m hn a s hs
  rw [dist_comm]
  exact bound m n hm a s hs


lemma zero {p : ℕ} (hp : ¬p.Prime) (s : ℝ) : z χ s p = 0 := by simp [z,first,hp]
lemma small (p : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ‖z χ s p‖ ≤ (p : ℝ)⁻¹ ∧ ‖z χ s p‖ ≤ 1/2 := by
  by_cases hp : p.Prime
  · have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have a : ‖z χ s p‖ ≤ (p:ℝ)⁻¹ := by
      rw [z, norm_smul,Real.norm_of_nonneg (by positivity)]
      apply le_trans (mul_le_of_le_one_left (norm_nonneg _)
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr hs)))
      simp only [first,hp,ite_true]
      rw [norm_div,norm_natCast,div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
    exact ⟨a,a.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) h2)⟩
  rw [zero χ hp, norm_zero]
  constructor <;> positivity

lemma major (p : ℕ) (s : ℝ) (hs : 0 ≤ s) : ‖rest χ p s‖ ≤ 1 / (p:ℝ)^2 := by
  obtain ⟨a,b⟩ := small χ p hs
  have c := norm_log_one_add_sub_self_le (z := -z χ s p) (by rw [norm_neg];linarith)
  have e : (1-‖z χ s p‖)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)];linarith
  rw [norm_neg, ← sub_eq_add_neg] at c
  rw [rest,← norm_neg,neg_sub,show z χ s p - -log (1-z χ s p) =
    log (1-z χ s p) - -z χ s p by ring]
  refine c.trans ?_
  rw [one_div,← inv_pow]
  have t := pow_le_pow_left₀ (norm_nonneg _) a 2
  nlinarith [mul_le_mul_of_nonneg_left e (sq_nonneg ‖z χ s p‖)]

lemma cz (p : ℕ) : Continuous (fun s => z χ s p) := by
  by_cases hp : p.Prime
  · have h : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    unfold z;fun_prop (disch := first | exact h | positivity)
  simp [zero χ hp,continuous_const]

lemma good (p : ℕ) {s : ℝ} (hs : 0 ≤ s) : 1-z χ s p ∈ slitPlane := by
  left
  rw [sub_re,one_re]
  linarith [(small χ p hs).2,re_le_norm (z χ s p)]
def factor (s : ℝ) (p : ℕ) := (1-z χ s p)⁻¹

lemma finiteExp (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    exp (part χ n s + ∑ p ∈ range n, rest χ p s) = ∏ p ∈ range n, factor χ s p := by
  rw [part,← sum_add_distrib,exp_sum]
  apply prod_congr rfl
  intro p _
  rw [rest,add_sub_cancel,exp_neg,exp_log (slitPlane_ne_zero (good χ p hs))]
  rfl

lemma right [NeZero q] (s : ℝ) (hs : 0 < s) :
    Tendsto (fun n => ∏ p ∈ range n, factor χ s p) atTop (𝓝 (χ.LFunction (1+(s:ℂ)))) := by
  have h : 1 < (1+(s:ℂ)).re := by simp [hs]
  rw [DirichletCharacter.LFunction_eq_LSeries _ h]
  have prod := (Arche.Lessons.AnalyticPrimes.Characters.product χ h).2.1
  let a := fun p : ℕ => (1 - χ p * (p : ℂ)^(-(1+(s:ℂ))))⁻¹
  have e : factor χ s = {p : ℕ | p.Prime}.mulIndicator a := by
    funext p
    by_cases hp : p.Prime
    · rw [Set.mulIndicator_of_mem (show p ∈ {p : ℕ | p.Prime} from hp)]
      have pn : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
      simp only [factor,z,first,hp,ite_true,Complex.real_smul,ofReal_cpow (Nat.cast_nonneg _),
        ofReal_neg,ofReal_natCast,a,neg_add,cpow_add _ _ pn,cpow_neg_one]
      ring_nf
    rw [Set.mulIndicator_of_notMem (show p ∉ {p : ℕ | p.Prime} from hp),factor,zero χ hp]
    simp
  rw [e]
  exact (hasProd_subtype_iff_mulIndicator.mp (show HasProd (a ∘ (Subtype.val : Nat.Primes → ℕ)) _ from prod)).tendsto_prod_nat


lemma extend [NeZero q] (hχ : χ ≠ 1) :
    ∃ L : ℝ → ℂ, ContinuousOn L (Set.Ici 0) ∧
      ∀ s ≥ 0, Tendsto (fun n => ∏ p ∈ range n, factor χ s p) atTop (𝓝 (L s)) := by
  obtain ⟨l,hl⟩ := Balance.primes hχ
  have uc := uniform χ (l := l) (by simpa [first,sum_filter] using hl)
  choose! F hF using fun s (hs : s ∈ Set.Ici (0:ℝ)) =>
    cauchySeq_tendsto_of_complete (uc.cauchySeq hs)
  have cont : ContinuousOn F (Set.Ici 0) := by
    apply (uc.tendstoUniformlyOn_of_tendsto hF).continuousOn
    exact Eventually.frequently (Eventually.of_forall fun n =>
      (continuous_finsetSum _ fun p _ => cz χ p).continuousOn)
  have summ : Summable (fun p : ℕ => 1/(p:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  have cr (p : ℕ) : ContinuousOn (rest χ p) (Set.Ici 0) :=
    (((continuousOn_const.sub (cz χ p).continuousOn).clog fun _ hs => good χ p hs).neg).sub
      (cz χ p).continuousOn
  have ct := continuousOn_tsum cr summ (fun p s hs => major χ p s hs)
  refine ⟨fun s => exp (F s + ∑' p, rest χ p s),continuous_exp.comp_continuousOn (cont.add ct),?_⟩
  intro s hs
  have su : Summable (fun p => rest χ p s) := Summable.of_norm_bounded summ fun p => major χ p s hs
  exact ((continuous_exp.tendsto _).comp ((hF s hs).add su.hasSum.tendsto_sum_nat)).congr
    (finiteExp χ s hs)
lemma ordered [NeZero q] (hχ : χ ≠ 1) :
    Tendsto (fun n : ℕ => ∏ p ∈ (range n).filter Nat.Prime, (1-χ p/(p:ℂ))⁻¹)
      atTop (𝓝 (χ.LFunction 1)) := by
  obtain ⟨L,hc,hl⟩ := extend χ hχ
  have eq (s : ℝ) (hs : 0 < s) : L s = χ.LFunction (1+(s:ℂ)) :=
    tendsto_nhds_unique (hl s hs.le) (right χ s hs)
  have at0 : L 0 = χ.LFunction 1 := by
    have a : Tendsto (fun s : ℝ => (1:ℂ)+s) (𝓝[>] 0) (𝓝 1) := by
      simpa using (continuous_ofReal.continuousAt (x := 0)).continuousWithinAt.tendsto
        (s := Set.Ioi 0) |>.const_add (1:ℂ)
    have b := ((χ.differentiableAt_LFunction 1 (.inr hχ)).continuousAt.tendsto.comp a)
    exact tendsto_nhds_unique ((hc 0 Set.self_mem_Ici).mono
      Set.Ioi_subset_Ici_self) (b.congr' (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (eq s hs).symm))
  rw [← at0]
  refine (hl 0 le_rfl).congr fun n => ?_
  rw [prod_filter]
  apply prod_congr rfl
  intro p _
  by_cases hp : p.Prime <;> simp [factor,z,first,hp]

def Ordered {m : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m) :=
  Tendsto (fun x : ℝ => ∏ p ∈ (range (⌊x⌋₊+1)).filter Nat.Prime, (1-ψ p/(p:ℂ))⁻¹)
    atTop (𝓝 (ψ.LFunction 1))

lemma atOne {m : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m) (h : ψ ≠ 1) : Ordered ψ :=
  (ordered ψ h).comp ((tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop (α := ℝ)))

theorem certificate [NeZero q] (hχ : χ ≠ 1) :
    (∃ z : ℂ, Tendsto (fun x : ℝ => ∑ p ∈ (range (⌊x⌋₊+1)).filter Nat.Prime, χ p/(p:ℂ))
      atTop (𝓝 z)) ∧
    Ordered χ ∧
    Tendsto (fun N : ℕ => ∑ k ∈ range N, χ k/(k:ℂ)) atTop (𝓝 (χ.LFunction 1)) ∧
    ∃ ψ : DirichletCharacter ℂ 4, ψ ≠ 1 ∧ Ordered ψ ∧
    (1 - ψ 2 / (2 : ℂ))⁻¹ = 1 ∧
    (∀ p : ℕ, p.Prime →
      (p % 4 = 1 → (1 - ψ p / (p : ℂ))⁻¹ = p / (p - 1 : ℂ)) ∧
      (p % 4 = 3 → (1 - ψ p / (p : ℂ))⁻¹ = p / (p + 1 : ℂ))) ∧
    Tendsto (fun N : ℕ => ∑ k ∈ range N, (-1 : ℂ)^k / (2*k+1 : ℂ))
      atTop (𝓝 (ψ.LFunction 1)) := by
  obtain ⟨l,h⟩ := Balance.primes hχ
  obtain ⟨ψ,ne,e⟩ := Example.four
  exact ⟨⟨l,h.comp ((tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop (α := ℝ)))⟩,
    atOne χ hχ,Balance.one hχ,ψ,ne,atOne ψ ne,e⟩

end
end Arche.Lessons.Astra.NtProgressions1.Product
