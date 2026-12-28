import Arche.Lessons.Astra.ClaimsHeatWave1.Speed

namespace Arche.Lessons.Astra.ClaimsHeatWave1.Finger
open Speed Set Finset
noncomputable section

variable {a : ℝ} {F : ℝ → ℝ}

def Q (x : ℝ) := (toIcoMod (by norm_num : (0:ℝ)<2) 0 x - 1)^2

lemma periodic : Function.Periodic Q 2 := by
  intro x
  simp [Q, toIcoMod_add_right]

lemma quad {x : ℝ} (hx : 0 ≤ x) (hx' : x < 2) : Q x = (x-1)^2 := by
  unfold Q
  rw [(toIcoMod_eq_self _).mpr (by simpa using (show x ∈ Set.Ico 0 2 from ⟨hx,hx'⟩))]

/-- Write the pluck as a difference of two shifted periodic parabolas. -/
lemma formula (h : Pluck a F) (x : ℝ) :
    4*a*(1-a)*F x = Q (x-a) - Q (x+a) := by
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico (by norm_num : (0:ℝ)<2) x (-a)
  let y := x - k • (2:ℝ)
  have hy : y ∈ Set.Ico (-a) (-a+2) := hk
  have ha := h.pos
  have hb := h.lt
  rw [← (h.per.zsmul k).sub_eq x, ← (periodic.zsmul k).sub_eq (x-a),
    ← (periodic.zsmul k).sub_eq (x+a), sub_right_comm, ← sub_add_eq_add_sub]
  change 4*a*(1-a)*F y = Q (y-a) - Q (y+a)
  rw [quad (by linarith [hy.1] : 0 ≤ y+a) (by linarith [hy.2])]
  rcases lt_or_ge y a with he|he
  · rw [rising h y ⟨hy.1,he.le⟩, ← periodic (y-a),
      quad (by linarith [hy.1] : 0 ≤ y-a+2) (by linarith)]
    field_simp
    ring
  · rw [falling h y ⟨he, by linarith [hy.2]⟩,
      quad (by linarith : 0 ≤ y-a) (by linarith [hy.2])]
    have := sub_pos.mpr hb
    field_simp
    ring

def total (m : ℕ) (G : ℝ → ℝ) (s : ℝ) := ∑ k ∈ range m, G (s + 2*k/m)

lemma step {m : ℕ} (hm : 2 ≤ m) : Function.Periodic (total m Q) (2/m) := by
  intro s
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  let g (k : ℕ) := Q (s + 2*k/m)
  have hs : (∑ k ∈ range m, g (k+1)) + g 0 = (∑ k ∈ range m, g k) + g m :=
    (sum_range_succ' g m).symm.trans (sum_range_succ g m)
  have he : g m = g 0 := by simp [g, mul_div_cancel_right₀ _ hm', periodic s]
  rw [he, add_left_inj] at hs
  refine Eq.trans (sum_congr rfl fun k _ => ?_) hs
  unfold g
  push_cast
  congr 1
  ring

lemma count (h : Pluck a F) (m : ℕ) (hs : ∀ s, total m F s = 0) :
    ∃ n : ℤ, m*a = (n:ℝ) := by
  classical
  let P (k : ℕ) := HasDerivWithinAt (fun t : ℝ => F (2*k/m+t)) (1/a) (Ici 0) 0
  let D (k : ℕ) : ℝ := if P k then 1/a else -1/(1-a)
  have hd : HasDerivWithinAt (fun t => ∑ k ∈ range m, F (2*k/m+t))
      (∑ k ∈ range m, D k) (Ici 0) 0 := by
    apply HasDerivWithinAt.fun_sum (A := fun (k : ℕ) t => F (2*k/m+t))
    intro k _
    unfold D
    split
    · assumption
    · exact (Speed.right h _).resolve_left (by assumption)
  have hz : (fun t : ℝ => ∑ k ∈ range m, F (2*k/m+t)) = fun _ => (0:ℝ) := by
    funext t
    simpa only [total, add_comm t] using hs t
  rw [hz] at hd
  have de := hd.derivWithin (uniqueDiffWithinAt_Ici 0)
  simp at de
  refine ⟨↑((range m).filter P).card, ?_⟩
  have ha := h.pos
  have hb := sub_pos.mpr h.lt
  have e (k : ℕ) : (if P k then (1:ℝ) else 0) = a + a*(1-a)*D k := by
    unfold D
    split <;> field_simp <;> ring
  have ee := sum_congr (s₁ := range m) rfl (fun k _ => e k)
  rw [← sum_filter, sum_add_distrib, ← mul_sum, ← de] at ee
  simpa using ee.symm

theorem certificate (h : Pluck a F) (m : ℕ) (hm : 2 ≤ m) :
    (∀ s : ℝ, (∑ k ∈ range m, F (s + 2*k/m)) = 0) ↔ ∃ n : ℤ, m*a = (n:ℝ) := by
  refine ⟨count h m, ?_⟩
  rintro ⟨n,hn⟩ s
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have eq := (step hm).zsmul n (s-a)
  rw [zsmul_eq_mul, ← hn, show s-a + m*a*(2/m) = s+a by field_simp; ring] at eq
  have ha := h.pos
  have hb := sub_pos.mpr h.lt
  apply mul_left_cancel₀ (show 4*a*(1-a) ≠ 0 by positivity)
  rw [mul_zero, mul_sum]
  simp_rw [formula h, ← sub_add_eq_add_sub s a, add_right_comm s _ a]
  rw [sum_sub_distrib, sub_eq_zero]
  exact eq.symm

end
end Arche.Lessons.Astra.ClaimsHeatWave1.Finger
