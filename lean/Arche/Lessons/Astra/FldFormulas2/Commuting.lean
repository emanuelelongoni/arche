import Arche.Lessons.Astra.FldFormulas2.Language
import Arche.Lessons.Astra.FldFormulas2.Patches
import Arche.Lessons.Astra.FldFormulas2.Lifts
import Arche.Lessons.Astra.FldFormulas2.Primitives

/-! Simultaneous returns for a prefix of instructions. Only the denominator or
radicand of a choice needs the avoidance lemma. The zero germ is separate. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas2.Commuting

open Set Metric Filter Topology
open scoped unitInterval
open Shared FldFormulas2.Language

variable {D A : Set ℂ} {fs : List Fn} {f g : Fn} {c : ℕ} {a : ℂ} {α β : Path a a}

def circuit (α β : Path a a) := (α.trans β).trans (β.trans α).symm

structure Good (A : Set ℂ) (fs : List Fn) (α : Path a a) : Prop where
  avoids : ∀ t, α t ∉ A
  returns : ∀ f ∈ fs, Travel α f f

lemma Good.join (p : Good A fs α) (q : Good A fs β) : Good A fs (α.trans β) := by
  refine ⟨fun t => ?_, fun f h => (p.returns f h).join (q.returns f h)⟩
  rw [Path.trans_apply]
  split
  · exact p.avoids _
  · exact q.avoids _

lemma Good.reverse (p : Good A fs α) : Good A fs α.symm :=
  ⟨fun _ => p.avoids _, fun f h => (p.returns f h).reverse⟩

lemma Good.circuit (p : Good A fs α) (q : Good A fs β) : Good A fs (circuit α β) :=
  (p.join q).join (q.join p).reverse

lemma Good.weaken {B : Set ℂ} (p : Good A fs α) (h : B ⊆ A) : Good B fs α :=
  ⟨fun t m => p.avoids t (h m), p.returns⟩

/-- Additive increments commute, so αβ and βα take the same germ to the
same germ. The reverse of the second trip takes it home. -/
lemma sum_comm {x y : ℂ} (p : Travel α f (fun z => f z + x))
    (q : Travel β f (fun z => f z + y)) : Travel (circuit α β) f f := by
  have pq := p.join (q.add_const x)
  have qp := q.join (p.add_const y)
  exact pq.join (qp.change .rfl (.of_forall fun z => add_right_comm _ _ _)).reverse

lemma prod_comm {x y : ℂ} (p : Travel α f (fun z => f z * x))
    (q : Travel β f (fun z => f z * y)) : Travel (circuit α β) f f := by
  have pq := p.join (q.mul_const x)
  have qp := q.join (p.mul_const y)
  exact pq.join (qp.change .rfl (.of_forall fun z => mul_right_comm _ _ _)).reverse

lemma binary (p : Travel α f f) (q : Travel α g g) (op : ℂ → ℂ → ℂ)
    (h : ∀ F G, Track α F → Track α G → G 0 =ᶠ[𝓝 a] g →
      ∀ t, AnalyticAt ℂ (fun z => op (F t z) (G t z)) (α t)) :
    Travel α (fun z => op (f z) (g z)) (fun z => op (f z) (g z)) := by
  obtain ⟨F, u, s, e⟩ := p
  obtain ⟨G, v, s', e'⟩ := q
  refine ⟨_, u.binary v (op := op) (h F G u v s'), ?_, ?_⟩
  · filter_upwards [s, s'] with z eq eq'
    simp only [eq, eq']
  · filter_upwards [e, e'] with z eq eq'
    simp only [eq, eq']

/-- The exceptional set is selected independently of the starting point. -/
def Returns (D : Set ℂ) (fs : List Fn) (f : Fn) (c : ℕ) : Prop :=
  ∃ A : Set ℂ, A.Countable ∧ ∀ a ∈ D, ∀ α : Path a a, Good A fs α →
    (c = 0 → Travel α f f) ∧ ∀ β : Path a a, Good A fs β → Travel (circuit α β) f f

lemma simple (A : Set ℂ) (hA : A.Countable)
    (h : ∀ a ∈ D, ∀ α : Path a a, Good A fs α → Travel α f f) : Returns D fs f 0 :=
  ⟨A, hA, fun a ha α p => ⟨fun _ => h a ha α p, fun _ q => h a ha _ (p.circuit q)⟩⟩

lemma plus (A : Set ℂ) (hA : A.Countable)
    (h : ∀ a ∈ D, ∀ α : Path a a, Good A fs α → ∃ x : ℂ, Travel α f (fun z => f z + x)) :
    Returns D fs f 1 := by
  refine ⟨A, hA, fun a ha α p => ⟨by simp, fun β q => ?_⟩⟩
  exact sum_comm (h a ha α p).choose_spec (h a ha β q).choose_spec

lemma times (A : Set ℂ) (hA : A.Countable)
    (h : ∀ a ∈ D, ∀ α : Path a a, Good A fs α → ∃ x : ℂ, Travel α f (fun z => f z * x)) :
    Returns D fs f 1 := by
  refine ⟨A, hA, fun a ha α p => ⟨by simp, fun β q => ?_⟩⟩
  exact prod_comm (h a ha α p).choose_spec (h a ha β q).choose_spec

lemma one_step (o : IsOpen D) (v : Convex ℝ D) (prev : ∀ f ∈ fs, DifferentiableOn ℂ f D)
    (ins : Step D fs f c) : Returns D fs f c := by
  induction ins with
  | const _ => exact simple ∅ countable_empty fun _ _ _ _ => Travel.fixed fun _ => analyticAt_const
  | var => exact simple ∅ countable_empty fun _ _ _ _ => Travel.fixed fun _ => analyticAt_id
  | add m n =>
    exact simple ∅ countable_empty fun _ _ _ h =>
      binary (h.returns _ m) (h.returns _ n) (· + ·)
        fun _ _ x y _ t => (x.analytic t).add (y.analytic t)
  | sub m n =>
    exact simple ∅ countable_empty fun _ _ _ h =>
      binary (h.returns _ m) (h.returns _ n) (· - ·)
        fun _ _ x y _ t => (x.analytic t).sub (y.analytic t)
  | mul m n =>
    exact simple ∅ countable_empty fun _ _ _ h =>
      binary (h.returns _ m) (h.returns _ n) (· * ·)
        fun _ _ x y _ t => (x.analytic t).mul (y.analytic t)
  | @div f g m n nz =>
    let P : Patches.Patch := ⟨D, g, o, v, prev _ n⟩
    refine simple _ (Patches.count_obstacles P) fun a ha α p =>
      binary (p.returns _ m) (p.returns _ n) (· / ·) ?_
    intro F G x y start t
    exact (x.analytic t).div (y.analytic t) (Patches.clear y α.continuous
      (by rw [α.source]; exact ha) (by rw [α.source]; exact start) ⟨a, ha, nz a ha⟩ p.avoids t)
  | entire m h => exact simple ∅ countable_empty fun _ _ _ p => (p.returns _ m).post h
  | @root f g m hm n df eq =>
    let P : Patches.Patch := ⟨D, f, o, v, prev _ n⟩
    refine times _ (Patches.count_obstacles P) fun a ha α p => ?_
    by_cases nz : ∃ z ∈ D, f z ≠ 0
    · obtain ⟨F, t, l, r⟩ := p.returns _ n
      have ne := Patches.clear t α.continuous (P := P)
        (by rwa [α.source]) (by rw [α.source]; exact l) nz p.avoids
      obtain ⟨c, _, h⟩ := Lifts.radical (f := g) hm t
        (EventuallyEq.trans ((o.eventually_mem ha).mono eq) l.symm) (r.trans l.symm)
        (df.analyticOnNhd o a ha) ne
      exact ⟨c, h⟩
    · push Not at nz
      have eg : (fun _ => (0 : ℂ)) =ᶠ[𝓝 a] g := by
        filter_upwards [o.eventually_mem ha] with z hz
        exact (eq_zero_of_pow_eq_zero ((eq z hz).trans (nz z hz))).symm
      exact ⟨1, (Travel.fixed (α := α) (f := fun _ => 0) fun _ => analyticAt_const).change
        eg (by simpa only [mul_one] using eg)⟩
  | @logarithm f g n df eq =>
    let P : Patches.Patch := ⟨D, f, o, v, prev _ n⟩
    refine plus _ (Patches.count_obstacles P) fun a ha α p => ?_
    obtain ⟨F, t, l, r⟩ := p.returns _ n
    have ne := Patches.clear t α.continuous (P := P)
      (by rwa [α.source]) (by rw [α.source]; exact l)
      ⟨a, ha, fun h => Complex.exp_ne_zero _ ((eq a ha).trans h)⟩ p.avoids
    exact Lifts.logStep t (EventuallyEq.trans ((o.eventually_mem ha).mono eq) l.symm) (r.trans l.symm)
      (df.analyticOnNhd o a ha) ne
  | @integral f g n eq =>
    refine plus ∅ countable_empty fun a ha α p => ?_
    obtain ⟨F, t, l, r⟩ := p.returns _ n
    have prim : Primitives.Primitive f g a := (o.eventually_mem ha).mono eq
    exact Primitives.integral t (prim.congr l.symm) (r.trans l.symm)
  | repr _ rep ih =>
    obtain ⟨A, cnt, h⟩ := ih
    refine ⟨A, cnt, fun a ha α p => ?_⟩
    have e := eventuallyEq_of_mem (o.mem_nhds ha) rep
    exact ⟨fun z => ((h a ha α p).1 z).change e e,
      fun β q => ((h a ha α p).2 β q).change e e⟩

end Arche.Lessons.Astra.FldFormulas2.Commuting
