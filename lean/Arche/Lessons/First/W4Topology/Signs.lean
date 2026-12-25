import Arche.Lessons.First.W4Topology.Preorders
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.GroupTheory.GroupAction.Defs

/-! The line divided by the group of the positive real numbers. -/

namespace Arche.Lessons.First.W4Topology.Signs

open Set Topology Preorders

/-- The group of the positive real numbers under multiplication. -/
abbrev Pos : Type := {g : ℝ // 0 < g}

/-- The action `g · x = gx` on the line. -/
@[instance_reducible]
noncomputable def act : MulAction Pos ℝ where
  smul g x := g.1 * x
  one_smul x := one_mul x
  mul_smul g h x := mul_assoc g.1 h.1 x

/-- The equivalence relation whose classes are the orbits. -/
@[instance_reducible]
noncomputable def orbits : Setoid ℝ := @MulAction.orbitRel Pos ℝ _ act

/-- The space of orbits, with the quotient topology. -/
abbrev S : Type := Quotient orbits

/-- The map that sends each number to its orbit. -/
noncomputable def q : ℝ → S := Quotient.mk orbits

theorem q_eq_iff (x y : ℝ) : q x = q y ↔ ∃ g : ℝ, 0 < g ∧ g * y = x := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (Quotient.exact h : orbits x y)
    exact ⟨g.1, g.2, hg⟩
  · rintro ⟨g, hg, h⟩
    exact Quotient.sound (show orbits x y from ⟨⟨g, hg⟩, h⟩)

theorem q_mul {g : ℝ} (hg : 0 < g) (x : ℝ) : q (g * x) = q x := (q_eq_iff _ _).2 ⟨g, hg, rfl⟩

/-- The orbit of the negative numbers. -/
noncomputable def m : S := q (-1)
/-- The orbit of zero. -/
noncomputable def o : S := q 0
/-- The orbit of the positive numbers. -/
noncomputable def p : S := q 1

/-- Step 1: the orbits are the negative numbers, zero, and the positive numbers. -/
theorem q_eq_m (x : ℝ) : q x = m ↔ x < 0 := by
  rw [m, q_eq_iff]
  exact ⟨fun ⟨g, hg, h⟩ => by linarith, fun h => ⟨-x, by linarith, by ring⟩⟩

theorem q_eq_o (x : ℝ) : q x = o ↔ x = 0 := by
  rw [o, q_eq_iff]
  exact ⟨fun ⟨g, _, h⟩ => by rw [← h, mul_zero], fun h => ⟨1, one_pos, by rw [h, mul_zero]⟩⟩

theorem q_eq_p (x : ℝ) : q x = p ↔ 0 < x := by
  rw [p, q_eq_iff]
  exact ⟨fun ⟨g, hg, h⟩ => by linarith, fun h => ⟨x, h, mul_one x⟩⟩

theorem three (s : S) : s = m ∨ s = o ∨ s = p := by
  obtain ⟨x, rfl⟩ : ∃ x, q x = s := Quotient.exists_rep s
  rw [q_eq_m, q_eq_o, q_eq_p]
  exact lt_trichotomy x 0

theorem m_ne_o : m ≠ o := fun h => by have := (q_eq_o (-1)).1 h; norm_num at this
theorem p_ne_o : p ≠ o := fun h => by have := (q_eq_o 1).1 h; norm_num at this
theorem m_ne_p : m ≠ p := fun h => by have := (q_eq_p (-1)).1 h; norm_num at this

/-- Step 1: a set of orbits is open if and only if its union is open in the line. -/
theorem isOpen_iff (U : Set S) : IsOpen U ↔ IsOpen (q ⁻¹' U) := Iff.rfl

theorem isOpen_m : IsOpen ({m} : Set S) := by
  rw [isOpen_iff, show q ⁻¹' {m} = Iio 0 from ext q_eq_m]
  exact isOpen_Iio

theorem isOpen_p : IsOpen ({p} : Set S) := by
  rw [isOpen_iff, show q ⁻¹' {p} = Ioi 0 from ext q_eq_p]
  exact isOpen_Ioi

/-- Step 1: the only open set that contains `o` is `S`, since each interval around `0` contains
negative and positive numbers. -/
theorem eq_univ_of_mem {U : Set S} (hU : IsOpen U) (ho : o ∈ U) : U = univ := by
  obtain ⟨e, he, hs⟩ := Metric.isOpen_iff.1 ((isOpen_iff U).1 hU) 0 ho
  have hm : q (-(e / 2)) ∈ U := hs (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith)
  have hp : q (e / 2) ∈ U := hs (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  rw [(q_eq_m _).2 (by linarith)] at hm
  rw [(q_eq_p _).2 (by linarith)] at hp
  refine eq_univ_of_forall fun s => ?_
  rcases three s with rfl | rfl | rfl <;> assumption

/-- Step 1: the five open sets. -/
theorem isOpen_iff_five (U : Set S) :
    IsOpen U ↔ U = ∅ ∨ U = {m} ∨ U = {p} ∨ U = {m, p} ∨ U = univ := by
  constructor
  · intro hU
    by_cases ho : o ∈ U
    · exact .inr (.inr (.inr (.inr (eq_univ_of_mem hU ho))))
    have hext : ∀ V : Set S, (m ∈ U ↔ m ∈ V) → (p ∈ U ↔ p ∈ V) → o ∉ V → U = V := by
      intro V a b c
      ext s
      rcases three s with rfl | rfl | rfl
      · exact a
      · exact iff_of_false ho c
      · exact b
    have h1 := m_ne_o.symm
    have h2 := p_ne_o.symm
    have h3 := m_ne_p
    by_cases a : m ∈ U <;> by_cases b : p ∈ U
    · exact .inr (.inr (.inr (.inl (hext _ (by simp [a]) (by simp [b]) (by simp [h1, h2])))))
    · exact .inr (.inl (hext _ (by simp [a]) (by simp [b, h3.symm]) (by simp [h1])))
    · exact .inr (.inr (.inl (hext _ (by simp [a, h3]) (by simp [b]) (by simp [h2]))))
    · exact .inl (hext _ (by simp [a]) (by simp [b]) (by simp))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact isOpen_empty
    · exact isOpen_m
    · exact isOpen_p
    · exact isOpen_m.union isOpen_p
    · exact isOpen_univ

/-- Step 2: `S` is a `T₀` space. -/
theorem t0 : T0Space S := by
  rw [t0Space_iff_exists_isOpen_xor_mem]
  intro s t hst
  rcases three s with rfl | rfl | rfl
  · exact ⟨{m}, isOpen_m, .inl ⟨rfl, fun h => hst h.symm⟩⟩
  · rcases three t with rfl | rfl | rfl
    · exact ⟨{m}, isOpen_m, .inr ⟨rfl, hst⟩⟩
    · exact absurd rfl hst
    · exact ⟨{p}, isOpen_p, .inr ⟨rfl, hst⟩⟩
  · exact ⟨{p}, isOpen_p, .inl ⟨rfl, fun h => hst h.symm⟩⟩

/-- Step 2: no open set contains `o` and not `m`. -/
theorem not_t1 : ¬ T1Space S := by
  intro h
  obtain ⟨U, hU, ho, hm⟩ := t1Space_iff_exists_open.1 h m_ne_o.symm
  exact hm (eq_univ_of_mem hU ho ▸ trivial)

/-- Step 2: the relations of the specialisation preorder. -/
theorem spec_iff (s t : S) :
    Spec inferInstance s t ↔ s = t ∨ s = o ∧ (t = m ∨ t = p) := by
  constructor
  · intro h
    rcases three s with rfl | rfl | rfl
    · exact .inl (h {m} isOpen_m rfl).symm
    · rcases three t with rfl | rfl | rfl <;> simp
    · exact .inl (h {p} isOpen_p rfl).symm
  · rintro (rfl | ⟨rfl, _⟩) U hU hs
    · exact hs
    · exact eq_univ_of_mem hU hs ▸ trivial

/-- Step 3: a continuous function on `S` has the same value at `o` as at `m` and at `p`. -/
theorem value_eq {k : S → ℝ} (hk : Continuous k) (s : S) : k s = k o := by
  by_contra hne
  have hU : IsOpen {t | k t ≠ k s} := isOpen_compl_singleton.preimage hk
  have hs : s ∈ {t | k t ≠ k s} :=
    eq_univ_of_mem hU (show k o ≠ k s from fun h => hne h.symm) ▸ trivial
  exact hs rfl

/-- Step 4: an invariant continuous function on the line comes from `S`, so it is constant. -/
theorem invariant_const {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ g > 0, ∀ x, f (g * x) = f x) :
    ∃ c, ∀ x, f x = c := by
  have hconst : ∀ x y : ℝ, orbits x y → f x = f y := by
    rintro _ y ⟨g, rfl⟩
    exact h g.1 g.2 y
  let k : S → ℝ := Quotient.lift f hconst
  have hk : Continuous k := hf.quotient_lift hconst
  exact ⟨k o, fun x => value_eq hk (q x)⟩

/-- Certifies `x.top.built.signs.solution`: (a) `S` has exactly the three points `m`, `o`, `p`, the
orbits of the negative numbers, of zero and of the positive numbers, and the five open sets named;
(b) `S` is `T₀`, not `T₁` and not a Hausdorff space, with the relations named; (c) the continuous
functions on `S`, and the invariant continuous functions on the line, are the constant ones. -/
theorem signs :
    ((∀ x y : ℝ, q x = q y ↔ ∃ g : ℝ, 0 < g ∧ g * y = x) ∧
      (∀ s, s = m ∨ s = o ∨ s = p) ∧ m ≠ o ∧ p ≠ o ∧ m ≠ p ∧
      q ⁻¹' {m} = Iio 0 ∧ q ⁻¹' {o} = {0} ∧ q ⁻¹' {p} = Ioi 0 ∧
      ∀ U : Set S, IsOpen U ↔ U = ∅ ∨ U = {m} ∨ U = {p} ∨ U = {m, p} ∨ U = univ) ∧
    (T0Space S ∧ ¬ T1Space S ∧ ¬ T2Space S ∧
      ∀ s t : S, Spec inferInstance s t ↔ s = t ∨ s = o ∧ (t = m ∨ t = p)) ∧
    (∀ k : S → ℝ, Continuous k ↔ ∃ c, ∀ s, k s = c) ∧
    ∀ f : ℝ → ℝ, (Continuous f ∧ ∀ g > 0, ∀ x, f (g * x) = f x) ↔ ∃ c, ∀ x, f x = c := by
  refine ⟨⟨q_eq_iff, three, m_ne_o, p_ne_o, m_ne_p, ext q_eq_m, ext q_eq_o, ext q_eq_p,
    isOpen_iff_five⟩, ⟨t0, not_t1, fun _ => not_t1 inferInstance, spec_iff⟩, fun k => ?_,
    fun f => ⟨fun h => invariant_const h.1 h.2, ?_⟩⟩
  · constructor
    · exact fun hk => ⟨k o, value_eq hk⟩
    · rintro ⟨c, hc⟩
      rw [funext hc]
      exact continuous_const
  · rintro ⟨c, hc⟩
    exact ⟨by rw [funext hc]; exact continuous_const, fun g _ x => (hc _).trans (hc _).symm⟩

end Arche.Lessons.First.W4Topology.Signs
