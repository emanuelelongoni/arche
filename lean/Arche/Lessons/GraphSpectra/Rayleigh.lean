import Mathlib

open Matrix SimpleGraph
namespace Arche.Lessons.GraphSpectra.Rayleigh

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V)

def current : V → ℝ := Pi.single a 1 - Pi.single b 1

lemma pairing (x : V → ℝ) : x ⬝ᵥ current a b = x a - x b := by
  simp [current, dotProduct_sub, dotProduct_single]

/-- comb.spectra.resistance.proof (a). Symmetry identifies the annihilator
of the range with the kernel, which consists of constant vectors. -/
theorem voltage (hc : G.Connected) :
    ∃ p : V → ℝ, G.lapMatrix ℝ *ᵥ p = current a b ∧
      ∀ q, G.lapMatrix ℝ *ᵥ q = current a b → ∃ c : ℝ, ∀ i, q i = p i + c := by
  let L := G.lapMatrix ℝ
  have hr : current a b ∈ LinearMap.range L.mulVecLin := by
    by_contra hn
    obtain ⟨f, hf, hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    let x : V → ℝ := fun i => f (Pi.single i 1)
    have rep (y : V → ℝ) : f y = x ⬝ᵥ y := by
      have hy : (∑ i, y i • (Pi.single i 1 : V → ℝ)) = y := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [← hy]
      simp [map_sum, dotProduct, x, mul_comm]
    have ker : L *ᵥ x = 0 := by
      ext i
      let e : V → ℝ := Pi.single i 1
      have h : f (L *ᵥ e) ∈ (LinearMap.range L.mulVecLin).map f :=
        ⟨_, ⟨e, rfl⟩, rfl⟩
      rw [hz, Submodule.mem_bot, rep, (G.isSymm_lapMatrix ℝ).dotProduct_mulVec_comm] at h
      simpa [e, single_dotProduct] using h
    apply hf
    rw [rep, pairing, sub_eq_zero]
    exact (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp ker) a b (hc a b)
  obtain ⟨p, hp⟩ := hr
  change L *ᵥ p = current a b at hp
  refine ⟨p, hp, fun q hq => ⟨q b - p b, fun i => ?_⟩⟩
  have hk : L *ᵥ (q - p) = 0 := by rw [mulVec_sub, hp, show L *ᵥ q = _ from hq, sub_self]
  have h := (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hk) i b (hc i b)
  simp only [Pi.sub_apply] at h
  linarith

noncomputable def R (hc : G.Connected) : ℝ :=
  (voltage G a b hc).choose a - (voltage G a b hc).choose b

noncomputable def energy (f : V → ℝ) :=
  (∑ i, ∑ j, if G.Adj i j then (f i - f j)^2 else 0) / 2

lemma form (f : V → ℝ) : energy G f = f ⬝ᵥ G.lapMatrix ℝ *ᵥ f := by
  rw [← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ]
  rfl

/-- comb.spectra.rayleigh.proof (a). Ground and normalise a unit-current solution. -/
theorem minimumEnergy (hc : G.Connected) (hab : a ≠ b) :
    0 < R G a b hc ∧ IsLeast {t | ∃ f : V → ℝ, f a = 1 ∧ f b = 0 ∧ energy G f = t}
      (1 / R G a b hc) := by
  let L := G.lapMatrix ℝ
  let u := (voltage G a b hc).choose
  let p := u - u b • (1 : V → ℝ)
  let r := R G a b hc
  have pa : p a = r := by simp [p, u, r, R]
  have pb : p b = 0 := by simp [p]
  have hp : L *ᵥ p = current a b := by
    unfold p L
    rw [mulVec_sub, mulVec_smul, G.lapMatrix_mulVec_one_eq_zero ℝ, smul_zero, sub_zero]
    exact (voltage G a b hc).choose_spec.1
  have eq : p ⬝ᵥ L *ᵥ p = r := by rw [hp, pairing, pa, pb, sub_zero]
  have pos : 0 < r := by
    rw [← eq, ← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ]
    apply div_pos _ (by norm_num)
    apply lt_of_le_of_ne (by positivity)
    intro h
    have hz : L *ᵥ p = 0 := by
      apply (G.posSemidef_lapMatrix ℝ).toLinearMap₂'_zero_iff.mp
      rw [star_trivial, G.lapMatrix_toLinearMap₂' ℝ, ← h, zero_div]
    rw [hp] at hz
    simpa [current, Pi.single_apply, hab] using congrFun hz a
  let ψ := r⁻¹ • p
  have ha : ψ a = 1 := by simp [ψ, pa, pos.ne']
  have hb : ψ b = 0 := by simp [ψ, pb]
  have mix (x : V → ℝ) : x ⬝ᵥ L *ᵥ ψ = r⁻¹ * (x a - x b) := by
    unfold ψ
    rw [mulVec_smul, hp, dotProduct_smul, pairing, smul_eq_mul]
  have val : ψ ⬝ᵥ L *ᵥ ψ = 1 / r := by rw [mix, ha, hb]; ring
  refine ⟨pos, ⟨ψ, ha, hb, (form G ψ).trans val⟩, ?_⟩
  rintro _ ⟨f, fa, fb, rfl⟩
  let g := f - ψ
  have cross : g ⬝ᵥ L *ᵥ ψ = 0 := by rw [mix]; simp [g, fa, fb, ha, hb]
  have cross' : ψ ⬝ᵥ L *ᵥ g = 0 :=
    (G.isSymm_lapMatrix ℝ).dotProduct_mulVec_comm.trans cross
  have nn : 0 ≤ g ⬝ᵥ L *ᵥ g := by
    rw [← form]; unfold energy; positivity
  rw [form, show f = ψ + g by unfold g; abel]
  change 1 / r ≤ (ψ + g) ⬝ᵥ L *ᵥ (ψ + g)
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, cross, cross', val]
  linarith

/-- comb.spectra.rayleigh.proof (b). Compare the two minima at the new minimiser. -/
theorem monotoneEdges (hc : G.Connected) (hab : a ≠ b)
    (H : SimpleGraph V) [DecidableRel H.Adj] (h : G ≤ H) :
    R H a b (hc.mono h) ≤ R G a b hc := by
  obtain ⟨p, m⟩ := minimumEnergy G a b hc hab
  obtain ⟨q, n⟩ := minimumEnergy H a b (hc.mono h) hab
  obtain ⟨f, ha, hb, hf⟩ := n.1
  have inc : energy G f ≤ energy H f := by
    unfold energy
    gcongr with i _ j
    split_ifs with u v
    · exact le_rfl
    · exact (v (h u)).elim
    · positivity
    · exact le_rfl
  have bound := (m.2 ⟨f, ha, hb, rfl⟩).trans (inc.trans hf.le)
  exact (one_div_le_one_div p q).mp bound


/-- comb.spectra.rayleigh.proof. Least energy and monotonicity for every supergraph. -/
theorem rayleigh (hc : G.Connected) (hab : a ≠ b) :
    IsLeast {t | ∃ f : V → ℝ, f a = 1 ∧ f b = 0 ∧ energy G f = t} (1 / R G a b hc) ∧
    ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (h : G ≤ H),
      R H a b (hc.mono h) ≤ R G a b hc :=
  ⟨(minimumEnergy G a b hc hab).2, fun H _ h => monotoneEdges G a b hc hab H h⟩

end Arche.Lessons.GraphSpectra.Rayleigh
