import Mathlib.Dynamics.Flow
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic

/-! Three kinds of orbits of a flow: `top.orbits.three-orbits`. -/

namespace Arche.Lessons.Next.N14Orbits.ThreeOrbits

variable {X : Type*} [TopologicalSpace X]

/-- Case (a): the point is fixed. -/
def Fixed (φ : Flow ℝ X) (x : X) : Prop := ∀ t, φ t x = x

/-- Case (b): `φ_s(x) = φ_t(x)` exactly if `s - t` is an integer multiple of `p > 0`. -/
def Circles (φ : Flow ℝ X) (x : X) (p : ℝ) : Prop :=
  0 < p ∧ ∀ s t, φ s x = φ t x ↔ ∃ k : ℤ, s - t = k * p

/-- Case (c): the point is never twice at one place. -/
def Never (φ : Flow ℝ X) (x : X) : Prop := ∀ s t, s ≠ t → φ s x ≠ φ t x

/-- Step 1, the second claim, with the times of return written out. -/
lemma eq_iff (φ : Flow ℝ X) (x : X) (s t : ℝ) : φ s x = φ t x ↔ φ (s - t) x = x := by
  constructor
  · intro h
    have h' := congrArg (φ (-t)) h
    rw [← φ.map_add, ← φ.map_add, neg_add_cancel, φ.map_zero_apply] at h'
    rwa [sub_eq_neg_add]
  · intro h
    have h' := congrArg (φ t) h
    rwa [← φ.map_add, add_sub_cancel] at h'

/-- Step 1: the times of return form a subgroup of the line. -/
def times (φ : Flow ℝ X) (x : X) : AddSubgroup ℝ :=
  AddSubgroup.ofSub {t | φ t x = x} ⟨0, φ.map_zero_apply x⟩ (by
    intro s hs t ht
    have h : φ s x = φ t x := Eq.trans hs (Eq.symm ht)
    simpa [sub_eq_add_neg] using (eq_iff φ x s t).1 h)

lemma mem_times (φ : Flow ℝ X) (x : X) (t : ℝ) : t ∈ times φ x ↔ φ t x = x := Iff.rfl

/-- Step 1: this subgroup is closed, because a point outside has a neighbourhood outside. -/
lemma times_closed [T2Space X] (φ : Flow ℝ X) (x : X) : IsClosed (times φ x : Set ℝ) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro t ht
  obtain ⟨U, V, hU, hV, htU, hxV, hd⟩ := t2_separation (show φ t x ≠ x from ht)
  have hc : Continuous fun s : ℝ => φ s x := φ.continuous continuous_id continuous_const
  filter_upwards [(hU.preimage hc).mem_nhds htU] with s hs hsx
  have hsx' : φ s x = x := hsx
  have hsU : φ s x ∈ U := hs
  rw [hsx'] at hsU
  exact Set.disjoint_left.1 hd hsU hxV

/-- Step 2: a closed subgroup of the line is the line, or `pℤ` with `p > 0`, or `0`. -/
lemma three_groups (G : AddSubgroup ℝ) (hG : IsClosed (G : Set ℝ)) :
    (∀ t, t ∈ G) ∨ (∃ p > 0, ∀ t, t ∈ G ↔ ∃ k : ℤ, t = k * p) ∨ ∀ t, t ∈ G ↔ t = 0 := by
  rcases G.dense_or_isCyclic with hd | hc
  · left
    intro t
    have h := hd.closure_eq
    rw [hG.closure_eq] at h
    exact (Set.ext_iff.1 h t).2 trivial
  · right
    obtain ⟨⟨c, hcG⟩, hc⟩ := hc.exists_generator
    have key : ∀ t, t ∈ G ↔ ∃ k : ℤ, t = k * c := by
      intro t
      constructor
      · intro ht
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hc ⟨t, ht⟩)
        refine ⟨k, ?_⟩
        simpa using (congrArg Subtype.val hk).symm
      · rintro ⟨k, rfl⟩
        simpa using G.zsmul_mem hcG k
    rcases eq_or_ne c 0 with h0 | h0
    · right
      intro t
      rw [key, h0]
      simp
    · left
      refine ⟨|c|, abs_pos.2 h0, fun t => ?_⟩
      rw [key]
      rcases abs_choice c with h | h <;> rw [h]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨-k, by push_cast; ring⟩
      · rintro ⟨k, rfl⟩
        exact ⟨-k, by push_cast; ring⟩

/-- Step 3: in case (b) the orbit is homeomorphic to the circle `ℝ/pℤ`. -/
lemma circle [T2Space X] (φ : Flow ℝ X) (x : X) (p : ℝ) (h : Circles φ x p) :
    Nonempty (AddCircle p ≃ₜ φ.orbit x) := by
  have : Fact (0 < p) := ⟨h.1⟩
  let f : ℝ → φ.orbit x := fun t => ⟨φ t x, φ.mem_orbit x t⟩
  have hper : Function.Periodic f p := fun t =>
    Subtype.ext ((h.2 (t + p) t).2 ⟨1, by simp⟩)
  have hf : Continuous f :=
    (φ.continuous continuous_id continuous_const).subtype_mk _
  have hcont : Continuous (hper.lift : AddCircle p → φ.orbit x) :=
    continuous_coinduced_dom.2 hf
  have hbij : Function.Bijective (hper.lift : AddCircle p → φ.orbit x) := by
    constructor
    · intro a b
      induction a using QuotientAddGroup.induction_on with | H s => ?_
      induction b using QuotientAddGroup.induction_on with | H t => ?_
      intro hab
      have hst : φ s x = φ t x := congrArg Subtype.val hab
      obtain ⟨k, hk⟩ := (h.2 s t).1 hst
      have : ((s - t : ℝ) : AddCircle p) = 0 :=
        (AddCircle.coe_eq_zero_iff p).2 ⟨k, by simpa using hk.symm⟩
      rw [AddCircle.coe_sub] at this
      exact sub_eq_zero.1 this
    · rintro ⟨y, t, rfl⟩
      exact ⟨(t : AddCircle p), rfl⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij) hcont⟩

/-- Step 4: a time of return of `x` is one of every point of the orbit. -/
lemma back_of_back (φ : Flow ℝ X) (x : X) (s t : ℝ) (h : φ t x = x) :
    φ t (φ s x) = φ s x := by
  rw [← φ.map_add, add_comm, φ.map_add, h]

/-- Step 4: all points of the orbit have the same times of return. -/
lemma same_times (φ : Flow ℝ X) (x y : X) (hy : y ∈ φ.orbit x) (t : ℝ) :
    φ t y = y ↔ φ t x = x := by
  obtain ⟨s, rfl⟩ := φ.mem_orbit_iff.1 hy
  constructor
  · intro h
    have hx : φ (-s) (φ s x) = x := by
      rw [← φ.map_add, neg_add_cancel, φ.map_zero_apply]
    have h' := back_of_back φ (φ s x) (-s) t h
    rwa [hx] at h'
  · exact back_of_back φ x s t

/-- `top.orbits.three-orbits.proof`: for a point `x` of a flow on a Hausdorff space exactly one of
the cases (a), (b), (c) holds; in (b) the orbit is homeomorphic to a circle; and all points of the
orbit are in the same case, in (b) with the same `p`. -/
theorem three_orbits [T2Space X] (φ : Flow ℝ X) (x : X) :
    (Fixed φ x ∨ (∃ p, Circles φ x p) ∨ Never φ x) ∧
    ¬ (Fixed φ x ∧ ∃ p, Circles φ x p) ∧ ¬ (Fixed φ x ∧ Never φ x) ∧
    ¬ ((∃ p, Circles φ x p) ∧ Never φ x) ∧
    (∀ p, Circles φ x p → Nonempty (AddCircle p ≃ₜ φ.orbit x)) ∧
    ∀ y ∈ φ.orbit x, (Fixed φ y ↔ Fixed φ x) ∧ (∀ p, Circles φ y p ↔ Circles φ x p) ∧
      (Never φ y ↔ Never φ x) := by
  refine ⟨?_, ?_, ?_, ?_, circle φ x, ?_⟩
  · rcases three_groups (times φ x) (times_closed φ x) with h | ⟨p, hp, h⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨p, hp, fun s t => (eq_iff φ x s t).trans (h (s - t))⟩)
    · exact Or.inr (Or.inr fun s t hst he =>
        hst (sub_eq_zero.1 ((h (s - t)).1 ((eq_iff φ x s t).1 he))))
  · rintro ⟨ha, p, hp, hb⟩
    obtain ⟨k, hk⟩ := (hb (p / 2) 0).1 ((ha _).trans (ha _).symm)
    have h1 : (k : ℝ) * 2 = 1 := by
      have : p * ((k : ℝ) * 2 - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hp.ne'
      · linarith
    have h2 : k * 2 = 1 := by exact_mod_cast h1
    omega
  · rintro ⟨ha, hc⟩
    exact hc 1 0 one_ne_zero ((ha _).trans (ha _).symm)
  · rintro ⟨⟨p, hp, hb⟩, hc⟩
    exact hc p 0 hp.ne' ((hb p 0).2 ⟨1, by simp⟩)
  · intro y hy
    have hG := same_times φ x y hy
    have hE : ∀ s t, φ s y = φ t y ↔ φ s x = φ t x := fun s t => by
      rw [eq_iff φ y, eq_iff φ x, hG]
    refine ⟨forall_congr' hG, fun p => ?_, ?_⟩
    · simp only [Circles, hE]
    · simp only [Never, ne_eq, hE]

end Arche.Lessons.Next.N14Orbits.ThreeOrbits
