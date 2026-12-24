import Arche.Lessons.SimplicialCohomology.DualCycles

/-! Orientations of the triangles of a closed surface that cancel on the common edges give a cycle in
which each triangle has the coefficient 1 or -1. -/
noncomputable section
namespace Arche.Lessons.SimplicialCohomology.Orientations
open Finset Arche.Lessons.Simplicial Arche.Lessons.Simplicial.Chains Shared
open DualEdges DualCycles ReducedChains
open Arche.Lessons.Morse.HeightsSurface (IsSurface)

/-- An orientation of the triangles: the vertices of each triangle `t` in a cyclic order
`x t → y t → z t → x t`. -/
structure Orientation {V : Type} [Finite V] [DecidableEq V] (K : Complex V) where
  x : Face K 3 → V
  y : Face K 3 → V
  z : Face K 3 → V
  vertices : ∀ t, t.val = {x t, y t, z t}

namespace Orientation
variable {V : Type} [Finite V] [DecidableEq V] {K : Complex V} (o : Orientation K)

/-- The orientation of `t` runs along the edge `{a,b}` from `a` to `b`. -/
def Runs (t : Face K 3) (a b : V) : Prop :=
  (a = o.x t ∧ b = o.y t) ∨ (a = o.y t ∧ b = o.z t) ∨ (a = o.z t ∧ b = o.x t)

/-- The orientations of two neighbouring triangles cancel on the common edge: they do not run along it
in the same direction. -/
def Cancels : Prop := ∀ t t', t ≠ t' → ∀ a b, o.Runs t a b → ¬ o.Runs t' a b

lemma different (t : Face K 3) : o.x t ≠ o.y t ∧ o.x t ≠ o.z t ∧ o.y t ≠ o.z t := by
  have h := t.property.2
  rw [o.vertices t] at h
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> rw [e] at h
  · have := card_le_two (a := o.y t) (b := o.z t)
    simp at h; omega
  · have := card_le_two (a := o.y t) (b := o.z t)
    rw [show ({o.z t, o.y t, o.z t} : Finset V) = {o.y t, o.z t} by ext; simp] at h
    omega
  · have := card_le_two (a := o.x t) (b := o.z t)
    simp at h; omega

/-- On each edge of `t` the orientation runs in one of the two directions. -/
lemma runs {t : Face K 3} {a b : V} (ne : a ≠ b) (ha : a ∈ t.val) (hb : b ∈ t.val) :
    o.Runs t a b ∨ o.Runs t b a := by
  rw [o.vertices t] at ha hb
  simp only [mem_insert, mem_singleton] at ha hb
  unfold Runs
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    first | exact (ne (ha.trans hb.symm)).elim | tauto
end Orientation

section cycle
variable {R : Type} [CommRing R] {V : Type} [Finite V] [LinearOrder V] {K : Complex V}

omit [Finite V] in
/-- The coefficient of an edge in another edge is 0. -/
lemma other {a b : V} {e : Finset V} (ne : a ≠ b) (h : e ≠ {a, b}) :
    (Chains.basis R).repr (word R [a, b]) e = 0 := by
  have := oriented R (show [a, b].Nodup by simpa using ne)
  have g : [a, b].toFinset ≠ e := fun g => h (by rw [← g]; simp)
  rcases this with w | w <;> rw [w]
  · rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne g.symm]
  · rw [map_neg, neg_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne g.symm, neg_zero]

variable (o : Orientation K)

omit [Finite V] [LinearOrder V] in
/-- The boundary of an oriented triangle runs through its three edges. -/
lemma d_oriented (a b c : V) :
    d R (word R [a, b, c]) = word R [a, b] + word R [b, c] + word R [c, a] := by
  rw [turn c a]
  simp only [word, d_join, d_vtx, mul_one, mul_sub]
  abel

/-- The coefficient at the edge `{a,b}` if the orientation runs from `a` to `b`. -/
lemma coefficient {t : Face K 3} {a b : V} (h : o.Runs t a b) :
    (Chains.basis R).repr (d R (word R [o.x t, o.y t, o.z t])) {a, b} =
      (Chains.basis R).repr (word R [a, b]) {a, b} := by
  obtain ⟨n₁, n₂, n₃⟩ := o.different t
  have ne : ∀ {p q r : V}, p ≠ q → p ≠ r → q ≠ r → ({p, q} : Finset V) ≠ {q, r} ∧
      ({p, q} : Finset V) ≠ {r, p} := fun {p q r} a b c => by
    constructor
    · intro e
      have : p ∈ ({q, r} : Finset V) := e ▸ mem_insert_self _ _
      simp only [mem_insert, mem_singleton] at this
      tauto
    · intro e
      have : q ∈ ({r, p} : Finset V) := e ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at this
      rcases this with g | g
      · exact c g
      · exact a g.symm
  rw [d_oriented, map_add, map_add, add_apply, add_apply]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [other n₃ (ne n₁ n₂ n₃).1, other n₂.symm (ne n₁ n₂ n₃).2, add_zero, add_zero]
  · rw [other n₁ (ne n₃ n₁.symm n₂.symm).2, other n₂.symm (ne n₃ n₁.symm n₂.symm).1, zero_add,
      add_zero]
  · rw [other n₁ (ne n₂.symm n₃.symm n₁).1, other n₃ (ne n₂.symm n₃.symm n₁).2, zero_add, zero_add]

variable (R) in
/-- The sign of the orientation of `t` compared with the order of the vertices. -/
def sign (t : Face K 3) : R := by
  classical
  exact if word R [o.x t, o.y t, o.z t] = Chains.basis R t.val then 1 else -1

lemma sign_or (t : Face K 3) : sign R o t = 1 ∨ sign R o t = -1 := by
  unfold sign; split
  · exact .inl rfl
  · exact .inr rfl

lemma sign_word (t : Face K 3) :
    word R [o.x t, o.y t, o.z t] = sign R o t • Chains.basis R t.val := by
  obtain ⟨n₁, n₂, n₃⟩ := o.different t
  have h := oriented R (show [o.x t, o.y t, o.z t].Nodup by simp [n₁, n₂, n₃])
  rw [show [o.x t, o.y t, o.z t].toFinset = t.val by rw [o.vertices t]; simp] at h
  unfold sign
  split
  · next g => rw [g, one_smul]
  · next g => rw [h.resolve_left g, neg_one_smul]

/-- The orientation gives a cycle `[K]`: the two triangles at an edge cancel there. -/
theorem fundamental (hK : IsSurface K) (h : o.Cancels) :
    (chains R K).bd 1 (whole (sign R o)) = 0 := by
  refine (whole_cycle _).mpr fun e => ?_
  obtain ⟨t, t', n, s, s', only⟩ := two hK e
  have key := sum_two n s s' only fun r : Face K 3 => sign R o r * inc R r.val e.val
  have drop : ∑ r : Face K 3, sign R o r * inc R r.val e.val =
      ∑ r : Face K 3, if e.val ⊆ r.val then sign R o r * inc R r.val e.val else 0 := by
    refine sum_congr rfl fun r _ => ?_
    split
    · rfl
    · next g => rw [inc_zero g, mul_zero]
  have val : ∀ r : Face K 3, sign R o r * inc R r.val e.val =
      (Chains.basis R).repr (d R (word R [o.x r, o.y r, o.z r])) e.val := fun r => by
    rw [sign_word, map_smul, map_smul]; rfl
  obtain ⟨a, b, ne, hab⟩ := card_eq_two.mp e.property.2
  have sum : ∀ {a b : V}, e.val = {a, b} → o.Runs t a b → o.Runs t' b a →
      sign R o t * inc R t.val e.val + sign R o t' * inc R t'.val e.val = 0 := by
    intro a b hab p q
    rw [val, val, hab, coefficient o p, pair_comm a b, coefficient o q, turn a b, map_neg,
      neg_apply, neg_add_cancel]
  have ma : a ∈ e.val := by rw [hab]; simp
  have mb : b ∈ e.val := by rw [hab]; simp
  rw [drop, key]
  rcases o.runs ne (s ma) (s mb) with p | p
  · exact sum hab p ((o.runs ne (s' ma) (s' mb)).resolve_left (h t t' n a b p))
  · exact sum (hab.trans (pair_comm a b)) p
      ((o.runs ne (s' ma) (s' mb)).resolve_right (h t t' n b a p))
end cycle
end Arche.Lessons.SimplicialCohomology.Orientations
