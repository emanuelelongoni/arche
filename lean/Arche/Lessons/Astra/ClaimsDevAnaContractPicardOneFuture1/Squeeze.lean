import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaContractPicardOneFuture1.Squeeze
open Set Filter Topology

theorem squeeze (x : ℕ → ℝ → ℝ) (T c : ℝ)
    (bounds : ∀ d : ℝ, 0 < d → ∃ a b : ℕ → ℝ, Tendsto a atTop (nhds 1) ∧
      Tendsto b atTop (nhds 1) ∧ ∀ n t, t ∈ Icc 0 T →
      a n * (max (t-c-d) 0)^2 ≤ x (n+1) t ∧ x (n+1) t ≤ b n * (max (t-c+d) 0)^2) :
    TendstoUniformlyOn x (fun t => (max (t-c) 0)^2) atTop (Icc 0 T) := by
  -- The two-sided bounds alone suffice, regardless of the location of c or signs of x.
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let W := {p : (ℝ × ℝ) × ℝ |
    |(max (p.2-c) 0)^2 - p.1.1 * (max (p.2-c+p.1.2) 0)^2| < ε}
  have op : IsOpen W := isOpen_lt (by fun_prop) continuous_const
  have sub : ({((1:ℝ),(0:ℝ))} : Set (ℝ × ℝ)) ×ˢ Icc 0 T ⊆ W := by
    rintro ⟨p,t⟩ ⟨hp, _⟩
    change p = (1,0) at hp
    subst p
    simp [W, hε]
  obtain ⟨U,V,oU,_,hU,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc op sub
  have plus : ∀ᶠ d : ℝ in 𝓝 0, ((1:ℝ),d) ∈ U :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
      (oU.mem_nhds (hU (mem_singleton _)))
  have minus : ∀ᶠ d : ℝ in 𝓝 0, ((1:ℝ),-d) ∈ U :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id.neg).eventually
      (oU.mem_nhds (by simpa using hU (mem_singleton _)))
  obtain ⟨d, ⟨hp,hm⟩, hd⟩ :=
    (((plus.and minus).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).and
      self_mem_nhdsWithin).exists
  obtain ⟨a,b,ha,hb,ab⟩ := bounds d hd
  have la := (ha.prodMk_nhds (tendsto_const_nhds (x := -d))).eventually (oU.mem_nhds hm)
  have ub := (hb.prodMk_nhds (tendsto_const_nhds (x := d))).eventually (oU.mem_nhds hp)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (la.and ub)
  filter_upwards [eventually_ge_atTop (N+1)] with n h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  intro t ht
  obtain ⟨hl,hu⟩ := hN n (by omega)
  have l := hUV (a := ((a n,-d),t)) ⟨hl,hV ht⟩
  have u := hUV (a := ((b n,d),t)) ⟨hu,hV ht⟩
  simp only [W, mem_ofPred_eq, ← sub_eq_add_neg, abs_lt] at l u
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [(ab n t ht).1, (ab n t ht).2]

end Arche.Lessons.Astra.ClaimsDevAnaContractPicardOneFuture1.Squeeze
