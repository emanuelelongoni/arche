import Arche.Lessons.GroupProofs.FreeWords1.Axis

/-! The conjugators between cyclically reduced words, read off from the axes in the tree. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeWords1.AxisConjugacy

open FreeGroup Shared Axis

variable {X : Type*}

section

variable [DecidableEq X]

/-- `dist(g r, d g r) = dist(r, c r)` if `g c g⁻¹ = d`. -/
theorem same_displacement {c d : List (X × Bool)} {g : FreeGroup X}
    (h : g * FreeGroup.mk c * g⁻¹ = FreeGroup.mk d) (r : FreeGroup X) :
    (tree X).dist (g * r) (FreeGroup.mk d * (g * r)) = (tree X).dist r (FreeGroup.mk c * r) := by
  rw [← h, ← dist_mul g r (FreeGroup.mk c * r)]
  congr 1
  group

/-- The displacement of a vertex by a cyclically reduced word. -/
theorem dist_displacement {c : List (X × Bool)} (hc : c ≠ []) (cyc : IsCyclicallyReduced c)
    (r : FreeGroup X) :
    (tree X).dist r (FreeGroup.mk c * r) = c.length + 2 * axisDist c r := by
  rw [dist_eq, ← mul_assoc, displacement hc cyc]

omit [DecidableEq X] in
theorem one_mem_axis (c : List (X × Bool)) : (1 : FreeGroup X) ∈ axis c := ⟨0, vertex_zero c⟩

/-- The least displacements of `c` and `d = g c g⁻¹` agree, so the lengths do. -/
theorem length_eq {c d : List (X × Bool)} (hc : c ≠ []) (hd : d ≠ [])
    (cc : IsCyclicallyReduced c) (cd : IsCyclicallyReduced d) {g : FreeGroup X}
    (h : g * FreeGroup.mk c * g⁻¹ = FreeGroup.mk d) : c.length = d.length := by
  have key := fun r => same_displacement h r
  simp only [dist_displacement hc cc, dist_displacement hd cd] at key
  have a := key 1
  have b := key g⁻¹
  rw [axisDist_eq_zero.mpr (one_mem_axis c)] at a
  rw [mul_inv_cancel, axisDist_eq_zero.mpr (one_mem_axis d)] at b
  omega

/-- `g` carries the axis of `c` onto the axis of `d`. -/
theorem image_axis {c d : List (X × Bool)} (hc : c ≠ []) (hd : d ≠ [])
    (cc : IsCyclicallyReduced c) (cd : IsCyclicallyReduced d) {g : FreeGroup X}
    (h : g * FreeGroup.mk c * g⁻¹ = FreeGroup.mk d) : (g * ·) '' axis c = axis d := by
  have key : ∀ r, g * r ∈ axis d ↔ r ∈ axis c := fun r => by
    have := same_displacement h r
    rw [dist_displacement hc cc, dist_displacement hd cd, length_eq hc hd cc cd h] at this
    rw [← axisDist_eq_zero, ← axisDist_eq_zero]
    omega
  ext s
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact (key r).mpr hr
  · intro hs
    exact ⟨g⁻¹ * s, (key _).mp (by rwa [mul_inv_cancel_left]), mul_inv_cancel_left g s⟩

/-- The vertex `g = g e` lies on the axis of `d`, and that gives `p`, `q` and `k`. -/
theorem turns {c d : List (X × Bool)} (hc : c ≠ []) (hd : d ≠ [])
    (cc : IsCyclicallyReduced c) (cd : IsCyclicallyReduced d) {g : FreeGroup X}
    (h : g * FreeGroup.mk c * g⁻¹ = FreeGroup.mk d) : Turns c d g := by
  have mem : g ∈ axis d := by
    rw [← image_axis hc hd cc cd h]
    exact ⟨1, one_mem_axis c, mul_one g⟩
  obtain ⟨i, hi⟩ := mem
  obtain ⟨k, j, hj, rfl⟩ := exists_split hd i
  rw [vertex_eq _ _ _ hj] at hi
  have split : d.take j ++ d.drop j = d := List.take_append_drop j d
  have rot : IsCyclicallyReduced (d.drop j ++ d.take j) := cyclic_rotate (split.symm ▸ cd)
  refine ⟨d.take j, d.drop j, k, split.symm, eq_of_mk cc.isReduced rot.isReduced ?_, hi.symm⟩
  have back : g * FreeGroup.mk (d.drop j ++ d.take j) * g⁻¹ = FreeGroup.mk d :=
    Turns.conj ⟨_, _, k, split.symm, rfl, hi.symm⟩
  exact mul_left_cancel (mul_right_cancel (h.trans back.symm))

end

/-- `grp.free.conjugacy-in-free-groups.proof-axis-in-the-tree`. Let `c, d` be non-empty cyclically
reduced words. Then `g c g⁻¹ = d` iff `d = pq` and `c = qp` as words and `g = d ^ k p` in `F` for some
words `p, q` and some integer `k`. So `c` and `d` are conjugate iff they are rotations of one
another, and conjugate such words have equal lengths. The identity is conjugate only to itself. -/
theorem conjugators_by_axis :
    (∀ c d : List (X × Bool), c ≠ [] → d ≠ [] → IsCyclicallyReduced c → IsCyclicallyReduced d →
      (∀ g : FreeGroup X, g * FreeGroup.mk c * g⁻¹ = FreeGroup.mk d ↔
        ∃ (p q : List (X × Bool)) (k : ℤ), d = p ++ q ∧ c = q ++ p ∧
          g = FreeGroup.mk d ^ k * FreeGroup.mk p) ∧
      (IsConj (FreeGroup.mk c) (FreeGroup.mk d) ↔ c.IsRotated d) ∧
      (IsConj (FreeGroup.mk c) (FreeGroup.mk d) → c.length = d.length)) ∧
    ∀ h : FreeGroup X, IsConj 1 h ↔ h = 1 := by
  classical
  refine ⟨fun c d hc hd cc cd => ?_, fun h => isConj_one_right⟩
  have main : ∀ g : FreeGroup X, g * FreeGroup.mk c * g⁻¹ = FreeGroup.mk d ↔ Turns c d g :=
    fun g => ⟨turns hc hd cc cd, Turns.conj⟩
  refine ⟨main, isConj_iff_isRotated main, fun h => ?_⟩
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  exact length_eq hc hd cc cd hg

end Arche.Lessons.GroupProofs.FreeWords1.AxisConjugacy
