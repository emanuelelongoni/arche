import Arche.Lessons.Astra.FldFormulas2.Avoid
import Arche.Lessons.Astra.FldFormulas2.Commuting
import Arche.Lessons.Astra.FldFormulas2.Motion

/-! The subgroups of permutations realized by loops returning successive prefixes.
The same enlarged countable set is used at every stage. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas2.Stages

open Set Metric Filter Topology
open scoped unitInterval commutatorElement
open Shared FldFormulas2.Language Motion Commuting Subgroup

variable {n ℓ : ℕ} {U D E A : Set ℂ} {fs : List Fn} {f : Fn} {a : U}
variable (B : Family U n)

def plane (α : Path a a) : Path (a : ℂ) a := α.map continuous_subtypeVal

lemma plane_join (α β : Path a a) : plane (α.trans β) = (plane α).trans (plane β) :=
  Path.map_trans _ _ _
lemma plane_rev (α : Path a a) : plane α.symm = (plane α).symm :=
  (Path.map_symm _ _).symm

/-- Step 2, the group P_i. -/
def returning (E : Set ℂ) (fs : List Fn) (a : U) (out : (a : ℂ) ∉ E)
    (an : ∀ f ∈ fs, AnalyticAt ℂ f (a : ℂ)) : Subgroup (groupAt B a) where
  carrier := {perm | ∃ α : Path a a, Good E fs (plane α) ∧ act B α = perm}
  one_mem' := ⟨.refl _, ⟨fun _ => out, fun f m => Travel.fixed (fun _ => an f m)⟩,
    act_refl B a⟩
  mul_mem' := by
    rintro _ _ ⟨α,p,rfl⟩ ⟨β,q,rfl⟩
    exact ⟨β.trans α, by rw [plane_join]; exact q.join p, act_join B β α⟩
  inv_mem' := by
    rintro _ ⟨α,p,rfl⟩
    exact ⟨α.symm, by rw [plane_rev]; exact p.reverse, act_rev B α⟩

lemma initial (o : IsOpen U) (hE : E.Countable) (out : (a : ℂ) ∉ E) :
    returning B E [] a out (by simp) = ⊤ := by
  apply eq_top_iff.mpr
  rintro ⟨_, α, rfl⟩ _
  obtain ⟨β, _, avoid, eq⟩ := Avoid.avoidCountable o hE α out out (η := 1) zero_lt_one
  exact ⟨β, ⟨fun t => (avoid t).1, by simp⟩, (act_same B eq).symm⟩

def Four (α β : Path a a) := (α.trans β).trans (β.trans α).symm

lemma four_reverse (α β : Path a a) :
    act B (Four β.symm α.symm) = ⁅act B α, act B β⁆ := by
  simp only [Four, act_join, act_rev, commutatorElement_def, mul_inv_rev, inv_inv, mul_assoc]

lemma plane_four (α β : Path a a) : plane (Four α β) = circuit (plane α) (plane β) := by
  simp only [Four, plane_join, plane_rev, circuit]

lemma increase {α : Path a a} (p : Good E fs (plane α)) (u : Travel (plane α) f f) :
    Good E (f :: fs) (plane α) := by
  refine ⟨p.avoids, fun g m => ?_⟩
  rcases List.mem_cons.mp m with rfl | m
  · exact u
  · exact p.returns _ m

lemma zero_or_one {c : ℕ} (h : Step D fs f c) : c = 0 ∨ c = 1 := by
  induction h <;> simp_all

/-- Steps 1–3. First collect the exceptional sets, then take any common
base point. Every enlargement by a countable set is allowed. -/
lemma prefixes (o : IsOpen U) (d : IsOpen D) (v : Convex ℝ D)
    (p : Program D fs ℓ) :
    ∃ A : Set ℂ, A.Countable ∧ ∀ E : Set ℂ, E.Countable → A ⊆ E →
      ∀ a : U, (a : ℂ) ∈ D → (a : ℂ) ∉ E →
      ∀ perm ∈ Subgroup.derivedSeries (groupAt B a) ℓ, ∃ α : Path a a, Good E fs (plane α) ∧ act B α = perm := by
  induction p with
  | start =>
    refine ⟨∅, countable_empty, fun E hE _ a _ out perm _ => ?_⟩
    have mem : perm ∈ returning B E [] a out (by simp) := by rw [initial B o hE out]; trivial
    exact mem
  | @more fs f k c p ins ih =>
    obtain ⟨A, hA, old⟩ := ih
    obtain ⟨C, hC, add⟩ := one_step d v p.hol ins
    refine ⟨A ∪ C, hA.union hC, fun E hE inc a ha out => ?_⟩
    have pre := old E hE (union_subset_iff.mp inc).1 a ha out
    have sub : C ⊆ E := (union_subset_iff.mp inc).2
    have new := add a ha
    rcases zero_or_one ins with rfl | rfl
    · intro perm h
      obtain ⟨α, g, rfl⟩ := pre perm h
      exact ⟨α, increase g ((new _ (g.weaken sub)).1 rfl), rfl⟩
    have an (g) (m : g ∈ f :: fs) :=
      ((p.more ins).hol g m).analyticOnNhd d a ha
    suffices Subgroup.derivedSeries (groupAt B a) (k+1) ≤ returning B E (f :: fs) a out an from
      fun _ h => this h
    rw [Subgroup.derivedSeries_succ]
    apply commutator_le.mpr
    intro perm hs τ ht
    obtain ⟨α, g, rfl⟩ := pre perm hs
    obtain ⟨β, h, rfl⟩ := pre τ ht
    refine ⟨Four β.symm α.symm, ?_, four_reverse B α β⟩
    have hβ : Good E fs (plane β.symm) := by rw [plane_rev]; exact h.reverse
    have hα : Good E fs (plane α.symm) := by rw [plane_rev]; exact g.reverse
    have good : Good E fs (plane (Four β.symm α.symm)) := by
      rw [plane_four]; exact hβ.circuit hα
    apply increase good
    rw [plane_four]
    exact (new _ (hβ.weaken sub)).2 _ (hα.weaken sub)

open Arche.Lessons.MissingAlgebra.Parameters

variable {v : ℂ → Vec n}

/-- Evaluating the polynomial along the same path again gives an analytic
continuation. All coefficients are single-valued on U. -/
lemma evaluate (_o : IsOpen U) (hv : ∀ i, AnalyticOnNhd ℂ (fun z => v z i) U)
    {α : Path a a} {F : I → Fn} (t : Track (plane α) F) :
    Track (plane α) (fun s z => (gen (v z)).eval (F s z)) := by
  constructor
  · intro s
    simp only [gen_eval]
    exact ((t.analytic s).pow n).add (Finset.analyticAt_fun_sum Finset.univ fun i _ =>
      (hv i _ (α s).property).mul ((t.analytic s).pow _))
  · intro s
    filter_upwards [t.same s] with w ew
    filter_upwards [ew] with z eq
    simp only [eq]

/-- Step 4. A returning output is the continuous lift of its initial root. -/
lemma fixed (o : IsOpen U) (hv : ∀ i, AnalyticOnNhd ℂ (fun z => v z i) U)
    (fits : ∀ b : U, (B b).1 = v b)
    (rootEq : ∀ᶠ z in 𝓝 (a : ℂ), (gen (v z)).IsRoot (f z))
    (x : Root (B a)) (hx : value x = f a) {α : Path a a}
    (h : Travel (plane α) f f) : (act B α).val x = x := by
  obtain ⟨F, t, l, r⟩ := h
  have st : (fun z => (gen (v z)).eval (F 0 z)) =ᶠ[𝓝 (plane α 0)] (fun _ => 0) := by
    rw [Path.source]
    filter_upwards [rootEq, l] with z eq e
    simpa only [e, Polynomial.IsRoot.def] using eq
  have all := Patches.propagate (evaluate o hv t) (plane α).continuous st
  have roots (s : I) : (gen (B (α s)).1).IsRoot (F s (plane α s)) := by
    rw [fits]
    exact (all s).self_of_nhds
  apply Motion.ext
  exact (follow_end B (p := α) (fun s => F s (plane α s)) (t.cont (plane α).continuous)
    (by rw [Path.source, l.self_of_nhds, hx]) roots).trans
      (by rw [Path.target, r.self_of_nhds, hx])

/-- Step 5. Conjugate the element of the derived subgroup, then apply the
fixed-root result to the conjugate. -/
lemma trivial_of_fixed (a : U) (trans : TransitiveAt B a) (x : Root (B a))
    (fix : ∀ p ∈ Subgroup.derivedSeries (groupAt B a) ℓ, p.val x = x) :
    Subgroup.derivedSeries (groupAt B a) ℓ = ⊥ := by
  apply eq_bot_iff.mpr
  intro p hp
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  apply Equiv.ext
  intro y
  obtain ⟨m, hm⟩ := trans x y
  have h := (Subgroup.derivedSeries_normal (groupAt B a) ℓ).conj_mem p hp m⁻¹
  rw [inv_inv] at h
  have e : m.val.symm (p.val (m.val x)) = x := fix _ h
  rw [← hm]
  exact (m.val.symm.injective (e.trans (m.val.symm_apply_apply x).symm))

/-- The common argument for regular monic families. We choose the base
of the formula after obtaining its exceptional set, then conjugate back. -/
theorem bound (o : IsOpen U) (co : Uᶜ.Countable)
    (hv : ∀ i, AnalyticOnNhd ℂ (fun z => v z i) U)
    (fits : ∀ b : U, (B b).1 = v b)
    (d : IsOpen D) (cv : Convex ℝ D) (ne : D.Nonempty)
    (form : Formula D f ℓ) (sol : ∀ z ∈ D, (gen (v z)).IsRoot (f z))
    (b : U) (trans : TransitiveAt B b) : Subgroup.derivedSeries (groupAt B b) ℓ = ⊥ := by
  obtain ⟨fs, p⟩ := form
  obtain ⟨A, hA, pre⟩ := prefixes B o d cv p
  obtain ⟨t, avoid, mem⟩ := ((hA.union co).dense_compl ℝ).exists_mem_open d ne
  let a : U := ⟨t, Classical.byContradiction fun h => avoid (.inr h)⟩
  have pc : IsPathConnected U := by
    simpa using co.isPathConnected_compl_of_one_lt_rank (by simp)
  have := isPathConnected_iff_pathConnectedSpace.mp pc
  let q := PathConnectedSpace.somePath b a
  apply transfer_bound B q
  have hz : (gen (B a).1).IsRoot (f t) := by rw [fits]; exact sol t mem
  apply trivial_of_fixed B a (transfer B q trans) (root _ _ hz)
  intro perm hp
  obtain ⟨α, good, rfl⟩ := pre A hA Subset.rfl a mem (fun h => avoid (.inl h)) perm hp
  exact fixed B o hv fits ((d.eventually_mem mem).mono sol) _ rfl (good.returns f (by simp))

end Arche.Lessons.Astra.FldFormulas2.Stages
