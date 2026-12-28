import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Branches

/-! Any sufficiently deep iterated commutator avoiding the countable
exceptional set brings a formula home. Only pure iterated commutators are
needed for the obstruction. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Returns

open Set Metric Filter Topology
open scoped unitInterval
open Shared Branches Arche.Lessons.MissingAlgebra.Parameters

variable {a : ℂ} {f g v : Fn} {D : Set ℂ} {Φ : Set Fn} {α β : Path a a}

def EventuallyHome (D : Set ℂ) (f : Fn) : Prop :=
  ∃ E : Set ℂ, E.Countable ∧ ∃ N : ℕ, ∀ a ∈ D, ∀ k ≥ N, ∀ α ∈ NoFormula.L a k,
    (∀ s, α s ∉ E) → Carry α f f

lemma EventuallyHome.fixed (an : ∀ z, AnalyticAt ℂ f z) : EventuallyHome D f :=
  ⟨∅, countable_empty, 0, fun _ _ _ _ _ _ _ => Carry.fixed (fun _ => an _)⟩

lemma EventuallyHome.unary (h : EventuallyHome D f)
    (step : ∀ a ∈ D, ∀ α : Path a a, Carry α f f → Carry α v v) : EventuallyHome D v := by
  obtain ⟨E, hE, N, ind⟩ := h
  exact ⟨E, hE, N, fun a ha k hk p hp safe => step a ha p (ind a ha k hk p hp safe)⟩

lemma EventuallyHome.pair (h : EventuallyHome D f) (j : EventuallyHome D g)
    (step : ∀ a ∈ D, ∀ α : Path a a, Carry α f f → Carry α g g →
      (∀ s, α s ∉ exceptions g) → Carry α v v) : EventuallyHome D v := by
  obtain ⟨E, hE, N, ind⟩ := h
  obtain ⟨B, hB, M, other⟩ := j
  refine ⟨E ∪ B ∪ exceptions g, (hE.union hB).union (countable g), max N M,
    fun a ha k hk p hp safe => step a ha p ?_ ?_ ?_⟩
  · exact ind a ha k (le_trans (le_max_left _ _) hk) p hp
      (fun s hs => safe s (.inl (.inl hs)))
  · exact other a ha k (le_trans (le_max_right _ _) hk) p hp
      (fun s hs => safe s (.inl (.inr hs)))
  · exact fun s hs => safe s (.inr hs)

lemma EventuallyHome.next (h : EventuallyHome D f)
    (step : ∀ a ∈ D, ∀ α β : Path a a, Carry α f f → Carry β f f →
      (∀ s, α s ∉ exceptions f) → (∀ s, β s ∉ exceptions f) →
      Carry (NoFormula.comm α β) v v) : EventuallyHome D v := by
  obtain ⟨E, hE, N, ind⟩ := h
  refine ⟨E ∪ exceptions f, hE.union (countable f), N + 1, fun a ha k hk p hp safe => ?_⟩
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨α, hα, β, hβ, rfl⟩ := hp
    have ran : range (NoFormula.comm α β) ⊆ (E ∪ exceptions f)ᶜ :=
      range_subset_iff.mpr safe
    simp only [NoFormula.comm, Path.trans_range, union_subset_iff] at ran
    have sα := range_subset_iff.mp ran.1.1.1
    have sβ := range_subset_iff.mp ran.1.1.2
    exact step a ha α β (ind a ha k (by omega) _ hα fun s hs => sα s (.inl hs))
      (ind a ha k (by omega) _ hβ fun s hs => sβ s (.inl hs))
      (fun s hs => sα s (.inr hs)) (fun s hs => sβ s (.inr hs))

lemma quotient (h : Carry α f f) (j : Carry α g g) (ng : g a ≠ 0)
    (safe : ∀ s, α s ∉ exceptions g) :
    Carry α (fun z => f z / g z) (fun z => f z / g z) := by
  obtain ⟨F, hF, s, t⟩ := h
  obtain ⟨G, hG, u, w, nz⟩ := regular j (fun e => ng e.eq_of_nhds) safe
  exact ⟨_, hF.div hG nz, s.div u, t.div w⟩

/-- A root of the zero germ is the zero germ. In every other case the
exceptional set ensures there is a genuine lift of a nonzero argument. -/
lemma radical {m : ℕ} (hm : m ≠ 0) (an : AnalyticAt ℂ g a)
    (pow : (fun z => g z ^ m) =ᶠ[𝓝 a] f) (h : Carry α f f) (j : Carry β f f)
    (sa : ∀ s, α s ∉ exceptions f) (sb : ∀ s, β s ∉ exceptions f) :
    Carry (NoFormula.comm α β) g g := by
  by_cases z : f =ᶠ[𝓝 a] 0
  · have eq : (0 : Fn) =ᶠ[𝓝 a] g := by
      filter_upwards [pow.trans z] with y hy
      exact ((pow_eq_zero_iff hm).mp hy).symm
    exact ⟨_, Along.fixed (f := 0) (fun _ => analyticAt_const), eq, eq⟩
  · exact ((regular h z sa).root hm an pow).commutes ((regular j z sb).root hm an pow)

theorem returns (o : IsOpen D) (formula : Formula D Φ f) : EventuallyHome D f := by
  induction formula with
  | const _ => exact .fixed fun _ => analyticAt_const
  | var => exact .fixed fun _ => analyticAt_id
  | add _ _ h j => exact h.pair j (fun _ _ _ l r _ => l.add r)
  | sub _ _ h j =>
    apply h.pair j
    rintro a _ p ⟨F, hF, s, t⟩ ⟨G, hG, u, w⟩ _
    exact ⟨_, hF.sub hG, s.sub u, t.sub w⟩
  | mul _ _ h j =>
    apply h.pair j
    rintro a _ p ⟨F, hF, s, t⟩ ⟨G, hG, u, w⟩ _
    exact ⟨_, hF.mul hG, s.mul u, t.mul w⟩
  | div _ _ ng h j => exact h.pair j (fun a ha _ l r => quotient l r (ng a ha))
  | apply _ _ entire h =>
    exact h.unary fun _ _ _ l => l.map fun z =>
      Complex.analyticAt_iff_eventually_differentiableAt.mpr (Eventually.of_forall entire)
  | root m hm _ an e h =>
    exact h.next fun a ha _ _ => radical hm (an.analyticOnNhd o _ ha)
      (eventuallyEq_of_mem (o.mem_nhds ha) fun z hz => e z hz)
  | @log f g _ an e h =>
    apply h.next
    intro a ha α β l r sa sb
    have nz : ¬ f =ᶠ[𝓝 a] 0 := fun z => Complex.exp_ne_zero (g a) ((e a ha).trans z.eq_of_nhds)
    have pg : Complex.exp ∘ g =ᶠ[𝓝 a] f := eventuallyEq_of_mem (o.mem_nhds ha) (fun z hz => e z hz)
    exact ((regular l nz sa).log (an.analyticOnNhd o _ ha) pg).commutes
      ((regular r nz sb).log (an.analyticOnNhd o _ ha) pg)
  | @integral f g _ der h =>
    apply h.next
    intro a ha α β l r _ _
    have pr : Primitive a f g := (o.eventually_mem ha).mono fun z hz => der z hz
    exact (integral_shift l pr).commutes (integral_shift r pr)
  | congr _ e h =>
    apply h.unary
    rintro a ha p ⟨F, hF, s, t⟩
    have eq := eventuallyEq_of_mem (o.mem_nhds ha) e
    exact ⟨F, hF, s.trans eq, t.trans eq⟩

end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Returns
