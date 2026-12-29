import Arche.Lessons.Astra.FldFormulas2.Shared
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.MeanValue

/-! Continue a primitive by choosing constants on successive intervals. Closed
intervals may have repeated endpoints, so we check all overlaps. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas2.Primitives

open Set Metric Filter Topology
open scoped unitInterval
open Shared

variable {a : ℂ} {f g h : Fn} {γ : I → ℂ} {F : I → Fn}

def Primitive (f g : Fn) (a : ℂ) := ∀ᶠ z in 𝓝 a, HasDerivAt g (f z) z

lemma Primitive.analytic (p : Primitive f g a) : AnalyticAt ℂ g a := by
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp p
  have d : DifferentiableOn ℂ g (ball a r) := fun z hz =>
    (show HasDerivAt g (f z) z from sub hz).differentiableAt.differentiableWithinAt
  exact d.analyticOnNhd isOpen_ball _ (mem_ball_self hr)

lemma Primitive.shift (p : Primitive f g a) (c : ℂ) : Primitive f (fun z => g z + c) a :=
  p.mono fun _ h => h.add_const c

lemma Primitive.congr (p : Primitive f g a) (e : f =ᶠ[𝓝 a] h) : Primitive h g a := by
  filter_upwards [p, e] with z d hz
  rwa [← hz]

lemma Primitive.same (p : Primitive f g a) (q : Primitive f h a)
    (e : g a = h a) : g =ᶠ[𝓝 a] h := by
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp (inter_mem p q)
  have both (z) (hz : z ∈ ball a r) : HasDerivAt g (f z) z ∧ HasDerivAt h (f z) z := sub hz
  exact eventuallyEq_of_mem (ball_mem_nhds a hr)
    (isOpen_ball.eqOn_of_deriv_eq (convex_ball _ _).isPreconnected
      (fun z hz => (both z hz).1.differentiableAt.differentiableWithinAt)
      (fun z hz => (both z hz).2.differentiableAt.differentiableWithinAt)
      (fun z hz => (both z hz).1.deriv.trans (both z hz).2.deriv.symm) (mem_ball_self hr) e)

lemma pieces (u : Track γ F) (c : Continuous γ) :
    ∃ (t : ℕ → I) (K : ℕ → Fn) (n : ℕ),
      t 0 = 0 ∧ Monotone t ∧ t (n+1) = 1 ∧
      ∀ i, ∀ s ∈ Icc (t i) (t (i+1)), Primitive (F s) (K i) (γ s) := by
  have localPrim (s : I) : ∃ k : Fn, ∀ᶠ v in 𝓝 s, Primitive (F v) k (γ v) := by
    obtain ⟨r, hr, H⟩ := (u.analytic s).exists_ball_analyticOnNhd
    obtain ⟨k, hk⟩ := H.differentiableOn.isExactOn_ball
    refine ⟨k, ?_⟩
    filter_upwards [u.same s, c.continuousAt.eventually (ball_mem_nhds _ hr)] with v e hv
    have d : Primitive (F s) k (γ v) :=
      (isOpen_ball.eventually_mem hv).mono fun _ hz => hk _ hz
    exact d.congr e.symm
  choose k hk using localPrim
  let V (s : I) := interior {v | Primitive (F v) (k s) (γ v)}
  obtain ⟨t, start, mono, ⟨n, stop⟩, cover⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := V) (fun _ => isOpen_interior)
      (fun v _ => mem_iUnion.mpr ⟨v, mem_interior_iff_mem_nhds.mpr (hk v)⟩)
  choose τ hτ using cover
  exact ⟨t, k ∘ τ, n, start, mono, stop _ (by omega), fun i _ hs => interior_subset (s := {v | Primitive (F v) (k (τ i)) (γ v)}) (hτ i hs)⟩

lemma propagate (u : Track γ F) (c : Continuous γ) (start : Primitive (F 0) f (γ 0)) :
    ∃ G, Track γ G ∧ G 0 =ᶠ[𝓝 (γ 0)] f ∧ ∀ t, Primitive (F t) (G t) (γ t) := by
  obtain ⟨t, K, n, h0, mt, hn, d⟩ := pieces u c
  let W (i : ℕ) := Icc (t i) (t (i+1))
  let H : ℕ → Fn := Nat.rec (fun z => K 0 z + (f (γ 0) - K 0 (γ 0)))
    fun i h z => K (i+1) z + (h (γ (t (i+1))) - K (i+1) (γ (t (i+1))))
  have prim (i : ℕ) (s : I) (hs : s ∈ W i) : Primitive (F s) (H i) (γ s) := by
    cases i <;> exact (d _ s hs).shift _
  have joint (i : ℕ) : H (i+1) (γ (t (i+1))) = H i (γ (t (i+1))) := by
    change K (i+1) _ + (H i _ - K (i+1) _) = _
    abel
  have match_le (i j : ℕ) (s : I) (hi : s ∈ W i) (hj : s ∈ W j) (le : i ≤ j) :
      H i (γ s) = H j (γ s) := by
    induction j, le using Nat.le_induction with
    | base => rfl
    | succ j h ih =>
      have e : s = t (j+1) := (hi.2.trans (mt (Nat.succ_le_succ h))).antisymm hj.1
      refine (ih ⟨(mt (Nat.le_succ j)).trans e.ge, e.le⟩).trans ?_
      rw [e, joint]
  have cover (s : I) : ∃ i : Fin (n+1), s ∈ W i := by
    classical
    have ex : ∃ i : ℕ, s ≤ t (i+1) := ⟨n, by rw [hn]; exact unitInterval.le_one'⟩
    have le : Nat.find ex ≤ n := Nat.find_min' ex (by rw [hn]; exact unitInterval.le_one')
    refine ⟨⟨_, Nat.lt_succ_iff.mpr le⟩, ?_, Nat.find_spec ex⟩
    change t (Nat.find ex) ≤ s
    rcases h : Nat.find ex with _ | i
    · rw [h0]; exact unitInterval.nonneg'
    · exact (not_le.mp (Nat.find_min ex (show i < Nat.find ex by omega))).le
  have agree (i j : Fin (n+1)) (s : I) (hi : s ∈ W i) (hj : s ∈ W j) :
      H i =ᶠ[𝓝 (γ s)] H j := by
    apply (prim _ _ hi).same (prim _ _ hj)
    exact (le_total i.val j.val).elim (match_le _ _ _ hi hj) fun h =>
      (match_le _ _ _ hj hi h).symm
  obtain ⟨G, hG, eq⟩ := glue c (fun i : Fin (n+1) => W i) (fun _ => isClosed_Icc)
    cover (fun i _ => H i) (fun i s h => (prim i s h).analytic)
    (fun _ _ _ => .of_forall fun _ _ => .rfl) agree
  have m0 : (0 : I) ∈ W 0 := ⟨h0.le, unitInterval.nonneg'⟩
  refine ⟨G, hG, (eq 0 0 m0).trans ((prim 0 0 m0).same start ?_), fun s => ?_⟩
  · change K 0 _ + (f _ - K 0 _) = _
    abel
  · obtain ⟨i, hi⟩ := cover s
    filter_upwards [prim _ _ hi, (eq i s hi).eventuallyEq_nhds] with z dZ eZ
    exact dZ.congr_of_eventuallyEq eZ

lemma integral {α : Path a a} (u : Track α F) (start : Primitive (F 0) f a)
    (ret : F 1 =ᶠ[𝓝 a] F 0) : ∃ c : ℂ, Travel α f (fun z => f z + c) := by
  obtain ⟨G, t, l, d⟩ := propagate u α.continuous (f := f) (by rwa [α.source])
  have e := d 1
  rw [α.target] at e
  rw [α.source] at l
  exact ⟨G 1 a - f a, G, t, l, (e.congr ret).same (start.shift _) (by abel)⟩

end Arche.Lessons.Astra.FldFormulas2.Primitives
