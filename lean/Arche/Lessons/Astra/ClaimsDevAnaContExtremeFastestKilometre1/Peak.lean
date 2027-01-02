import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Arche.Lessons.Astra.ClaimsDevAnaContExtremeFastestKilometre1.Peak
open Set Filter Topology

/-- The two open halves avoid every point at which the data may change. -/
noncomputable def halves : Set ℝ := Ioo 0 (1/2) ∪ Ioo (1/2) 1

lemma denseHalves : closure halves = Icc (0 : ℝ) 1 := by
  rw [halves,closure_union,closure_Ioo (by norm_num : (0:ℝ) ≠ 1/2),
    closure_Ioo (by norm_num : (1:ℝ)/2 ≠ 1)]
  ext z
  simp only [mem_union,mem_Icc]
  constructor
  · rintro (⟨h,k⟩|⟨h,k⟩) <;> constructor <;> linarith
  · rintro ⟨h,k⟩
    exact (le_total z (1/2)).imp (fun l => ⟨h,l⟩) (fun l => ⟨l,k⟩)

theorem certificate (f g : ℝ → ℝ) (M : ℝ) (D : Set ℝ)
    (hf : ContinuousOn f (Icc 0 1)) (pos : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t)
    (maximal : IsGreatest (f '' Icc 0 1) M)
    (inside : Ioo (0:ℝ) 1 ⊆ D) (outside : D ⊆ Icc 0 1)
    (change : EqOn g f D ∨ (g (1/2) = 0 ∧ EqOn g f (D \ {1/2}))) :
    IsLUB (g '' D) M ∧
    (M ∉ g '' D → ∀ x : ℕ → ℝ, (∀ n, x n ∈ D) → Tendsto (g ∘ x) atTop (𝓝 M) →
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z, Tendsto (x ∘ φ) atTop (𝓝 z) →
        f z = M ∧ ((z = 0 ∧ 0 ∉ D) ∨ (z = 1 ∧ 1 ∉ D) ∨
          (z = 1/2 ∧ g z = 0 ∧ g z ≠ f z))) := by
  have same {t : ℝ} (ht : t ∈ D) (ne : t ≠ 1/2) : g t = f t :=
    change.elim (fun h => h ht) (fun h => h.2 ⟨ht,ne⟩)
  have lower {t} (ht : t ∈ D) : g t ≤ f t := by
    by_cases ne : t = 1/2
    · rcases change with h|h
      · exact (h ht).le
      · subst t
        rw [h.1]
        exact pos _ (outside ht)
    exact (same ht ne).le
  have upper {t} (ht : t ∈ D) : f t ≤ M := maximal.2 (mem_image_of_mem f (outside ht))
  constructor
  · refine ⟨?_,?_⟩
    · rintro _ ⟨t,ht,rfl⟩
      exact (lower ht).trans (upper ht)
    · intro b hb
      obtain ⟨a,ha,ea⟩ := maximal.1
      have sub : halves ⊆ Icc (0:ℝ) 1 := by rw [← denseHalves]; exact subset_closure
      have inCl := ((hf a ha).mono sub).mem_closure_image (by rwa [denseHalves])
      rw [ea] at inCl
      refine (closure_minimal (s := f '' halves) (t := Iic b) ?_ isClosed_Iic) inCl
      rintro _ ⟨t,ht,rfl⟩
      have mem : t ∈ D := by
        apply inside
        rcases ht with ⟨u,v⟩|⟨u,v⟩ <;> constructor <;> linarith
      have ne : t ≠ 1/2 := ht.elim (fun h => h.2.ne) (fun h => h.1.ne')
      exact hb ⟨t,mem,same mem ne⟩
  intro miss x hx lim φ mono z hz
  have hz' := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz
    (Eventually.of_forall fun n => outside (hx (φ n)))
  have mem := isClosed_Icc.mem_of_tendsto hz (Eventually.of_forall fun n => outside (hx (φ n)))
  have limf : Tendsto (f ∘ (x ∘ φ)) atTop (𝓝 M) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (lim.comp mono.tendsto_atTop)
      tendsto_const_nhds (fun n => lower (hx (φ n))) (fun n => upper (hx (φ n)))
  have eq : f z = M := tendsto_nhds_unique ((hf z mem).tendsto.comp hz') limf
  refine ⟨eq,?_⟩
  by_cases hd : z ∈ D
  · have ne : g z ≠ f z := fun e => miss ⟨z,hd,e.trans eq⟩
    have half : z = 1/2 := Classical.byContradiction fun h => ne (same hd h)
    refine Or.inr (Or.inr ⟨half,?_,ne⟩)
    rcases change with h|h
    · exact (ne (h hd)).elim
    · rw [half,h.1]
  · rcases mem.1.eq_or_lt with h|h
    · exact Or.inl ⟨h.symm,by rwa [h]⟩
    rcases mem.2.eq_or_lt with k|k
    · exact Or.inr (Or.inl ⟨k,by rwa [← k]⟩)
    exact (hd (inside ⟨h,k⟩)).elim

end Arche.Lessons.Astra.ClaimsDevAnaContExtremeFastestKilometre1.Peak
