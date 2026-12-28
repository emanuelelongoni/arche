import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Branches

/-! Composition and reversal of analytic continuations, including agreement at
the join of a path. Consequences for one layer of the formula. -/

namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Paths

open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Shared
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Germs
open Arche.Lessons.MissingAlgebra.Parameters.NoFormula (L comm)
open Filter Set Topology

local notation "J" => unitInterval

variable {x y z : ℂ} {f g h f' g' : ℂ → ℂ} {α : Path x y} {β : Path y z}
  {D E : Set ℂ} {n : ℕ}

lemma piece {S : Set J} (hs : IsClosed S) (γ : J → ℂ) (V : J → ℂ → ℂ) (s : J)
    (h : s ∈ S → ∀ᶠ t in 𝓝 s, t ∈ S → V t =ᶠ[𝓝 (γ t)] V s) :
    ∀ᶠ t in 𝓝 s, t ∈ S → V t =ᶠ[𝓝 (γ t)] V s := by
  by_cases hm : s ∈ S
  · exact h hm
  · filter_upwards [hs.isOpen_compl.mem_nhds hm] with t ht ht'
    exact (ht ht').elim

lemma trans (h₁ : Follows α f g) (h₂ : Follows β g h) : Follows (α.trans β) f h := by
  obtain ⟨U, ha, h0, h1⟩ := h₁
  obtain ⟨V, hb, k0, k1⟩ := h₂
  let a := fun t : J => projIcc 0 1 zero_le_one (2*t.val)
  let b := fun t : J => projIcc 0 1 zero_le_one (2*t.val-1)
  have ca : Continuous a := continuous_projIcc.comp (by fun_prop : Continuous fun t : J => 2*t.val)
  have cb : Continuous b := continuous_projIcc.comp (by fun_prop : Continuous fun t : J => 2*t.val-1)
  let γ := α.trans β
  let W := fun t : J => if t.val ≤ 1/2 then U (a t) else V (b t)
  have left (t : J) (ht : t.val ≤ 1/2) : γ t = α (a t) := by
    rw [← γ.extend_extends', Path.extend_trans_of_le_half _ _ ht]; rfl
  have right (t : J) (ht : 1/2 ≤ t.val) : γ t = β (b t) := by
    rw [← γ.extend_extends', Path.extend_trans_of_half_le _ _ ht]; rfl
  have rwW (t : J) (ht : 1/2 ≤ t.val) : W t =ᶠ[𝓝 (γ t)] V (b t) := by
    unfold W
    split_ifs with hle
    · have hA : a t = 1 := projIcc_eq_one.mpr (by linarith)
      have hB : b t = 0 := projIcc_eq_zero.mpr (by linarith)
      rw [left t hle, hA, hB, α.target]
      exact h1.trans k0.symm
    · exact .rfl
  refine ⟨W, ⟨fun s => ?_, fun s => ?_⟩, ?_, ?_⟩
  · change AnalyticAt ℂ (W s) (γ s)
    unfold W
    split_ifs with hs
    · rw [left s hs]; exact ha.an _
    · rw [right s (le_of_not_ge hs)]; exact hb.an _
  · have l := piece (S := {t : J | t.val ≤ 1/2})
      (isClosed_le continuous_subtypeVal continuous_const) γ W s (fun hs => by
        filter_upwards [ca.continuousAt.eventually (ha.near (a s))] with t ht hle
        change t.val ≤ 1/2 at hle
        change s.val ≤ 1/2 at hs
        simp only [W, ite_eq_left hle, ite_eq_left hs, left t hle]
        exact ht)
    have r := piece (S := {t : J | 1/2 ≤ t.val})
      (isClosed_le continuous_const continuous_subtypeVal) γ W s (fun hs => by
        filter_upwards [cb.continuousAt.eventually (hb.near (b s)),
          γ.continuous.continuousAt.eventually (eventually_eventually_nhds.mpr (rwW s hs))]
          with t ht he hle
        refine (rwW t hle).trans (EventuallyEq.trans ?_ (EventuallyEq.symm he))
        rw [right t hle]
        exact ht)
    filter_upwards [l, r] with t ht kt
    exact (le_total t.val (1/2)).elim ht kt
  · simpa [W, a] using h0
  · norm_num [W, b]; exact k1

lemma backward (h : Follows α f g) : Follows α.symm g f := by
  obtain ⟨U, hU, h0, h1⟩ := h
  refine ⟨U ∘ unitInterval.symm, ⟨fun s => hU.an _, fun s => ?_⟩, ?_, ?_⟩
  · exact unitInterval.continuous_symm.continuousAt.eventually (hU.near (unitInterval.symm s))
  · simpa using h1
  · simpa using h0

lemma follow_congr (hf : Follows α f g) (e : f =ᶠ[𝓝 x] f') (d : g =ᶠ[𝓝 y] g') :
    Follows α f' g' := by
  obtain ⟨U, hU, h0, h1⟩ := hf
  exact ⟨U, hU, h0.trans e, h1.trans d⟩

lemma applyEntire {φ : ℂ → ℂ} (ha : ∀ z, AnalyticAt ℂ φ z) (hf : Follows α f g) :
    Follows α (φ ∘ f) (φ ∘ g) := by
  obtain ⟨U, hU, h0, h1⟩ := hf
  exact ⟨fun s => φ ∘ U s, ⟨fun s => (ha _).comp (hU.an s),
    fun s => (hU.near s).mono fun _ e => e.fun_comp φ⟩, h0.fun_comp φ, h1.fun_comp φ⟩

lemma clear_trans : Clear E (α.trans β) ↔ Clear E α ∧ Clear E β := by
  have e {w v : ℂ} (γ : Path w v) : Clear E γ ↔ range γ ⊆ Eᶜ := by
    rw [range_subset_iff]; rfl
  rw [e, Path.trans_range, union_subset_iff, e, e]

lemma clear_comm {α β : Path x x} : Clear E (comm α β) ↔ Clear E α ∧ Clear E β := by
  rw [Arche.Lessons.MissingAlgebra.Parameters.NoFormula.comm, clear_trans, clear_trans, clear_trans]
  exact ⟨fun h => h.1.1, fun h => ⟨⟨h, fun _ => h.1 _⟩, fun _ => h.2 _⟩⟩

lemma deeper (x : ℂ) (n : ℕ) : L x (n+1) ⊆ L x n := by
  induction n with
  | zero => exact subset_univ _
  | succ n ih =>
    rintro _ ⟨α, h, β, k, rfl⟩
    exact ⟨α, ih h, β, ih k, rfl⟩

lemma deepen (h : Good D n f) : Good D (n+1) f := by
  obtain ⟨ha, S, hs, w, r⟩ := h
  exact ⟨ha, S, hs, w, fun x hx γ hγ => r x hx γ (deeper x n hγ)⟩

/-- If the step transforms by commuting entire maps along the two loops, the
two orders of traversal agree, so the fourfold trip returns the germ. -/
lemma commuteBack {p q : Path x x} {A B : ℂ → ℂ}
    (a : ∀ z, AnalyticAt ℂ A z) (b : ∀ z, AnalyticAt ℂ B z)
    (h : Function.Commute A B)
    (hp : Follows p f (A ∘ f)) (hq : Follows q f (B ∘ f)) :
    Follows (comm p q) f f := by
  have e : B ∘ (A ∘ f) = A ∘ (B ∘ f) := funext fun z => (h (f z)).symm
  have k := applyEntire b hp
  rw [e] at k
  exact trans (trans (trans hp (applyEntire a hq)) (backward k)) (backward hq)

lemma addBack {p q : Path x x} {a b : ℂ}
    (hp : Follows p f (fun z => f z + a)) (hq : Follows q f (fun z => f z + b)) :
    Follows (comm p q) f f :=
  commuteBack (A := fun z => z+a) (B := fun z => z+b)
    (fun _ => analyticAt_id.add analyticAt_const) (fun _ => analyticAt_id.add analyticAt_const)
    (fun _ => add_right_comm _ _ _) hp hq

lemma mulBack {p q : Path x x} {a b : ℂ}
    (hp : Follows p f (fun z => f z * a)) (hq : Follows q f (fun z => f z * b)) :
    Follows (comm p q) f f :=
  commuteBack (A := fun z => z*a) (B := fun z => z*b)
    (fun _ => analyticAt_id.mul analyticAt_const) (fun _ => analyticAt_id.mul analyticAt_const)
    (fun _ => mul_right_comm _ _ _) hp hq

end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Paths
