import Arche.Lessons.GroupProofs.FreePresentations2.DihedralWords

/-!
# The two dihedral presentations: two homomorphisms that undo each other
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreePresentations2.DihedralInverse

open Shared DihedralWords

/-- grp.free.dihedral-presentation.proof-mutually-inverse-homomorphisms.
`⟨u, v | u², v², (uv)ⁿ⟩ ≅ ⟨r, s | rⁿ, s², srsr⟩` by `u ↦ s`, `v ↦ sr`, with inverse `r ↦ uv`,
`s ↦ u`. -/
theorem presentations_equivalent (n : ℕ) :
    ∃ α : Pres (mirrors n) ≃* Pres (turnMirror n),
      α (gen _ 0) = gen _ 1 ∧ α (gen _ 1) = gen _ 1 * gen _ 0 ∧
      α.symm (gen _ 0) = gen _ 0 * gen _ 1 ∧ α.symm (gen _ 1) = gen _ 0 := by
  obtain ⟨rn, ss, srsr⟩ := (relators_turnMirror (gen (turnMirror n))).1 fun _ h => bar_relator h
  obtain ⟨uu, vv, uvn⟩ := (relators_mirrors (gen (mirrors n))).1 fun _ h => bar_relator h
  set r := gen (turnMirror n) 0
  set s := gen (turnMirror n) 1
  set u := gen (mirrors n) 0
  set v := gen (mirrors n) 1
  -- from `K` to `G`
  let α : Pres (mirrors n) →* Pres (turnMirror n) := dyck ![s, s * r]
    ((relators_mirrors _).2 ⟨ss, by simpa [mul_assoc] using srsr, by
      change (s * (s * r)) ^ n = 1
      rw [← mul_assoc, ss, one_mul, rn]⟩)
  -- from `G` to `K`
  let β : Pres (turnMirror n) →* Pres (mirrors n) := dyck ![u * v, u]
    ((relators_turnMirror _).2 ⟨uvn, uu, by
      change u * (u * v) * u * (u * v) = 1
      calc u * (u * v) * u * (u * v) = (u * u) * v * (u * u) * v := by simp only [mul_assoc]
        _ = 1 := by rw [uu, one_mul, mul_one, vv]⟩)
  have αu : α u = s := dyck_gen _ _ 0
  have αv : α v = s * r := dyck_gen _ _ 1
  have βr : β r = u * v := dyck_gen _ _ 0
  have βs : β s = u := dyck_gen _ _ 1
  -- the composites
  have h1 : β.comp α = MonoidHom.id _ := hom_ext <| Fin.forall_fin_two.2
    ⟨by change β (α u) = u; rw [αu, βs],
     by change β (α v) = v; rw [αv, map_mul, βs, βr, ← mul_assoc, uu, one_mul]⟩
  have h2 : α.comp β = MonoidHom.id _ := hom_ext <| Fin.forall_fin_two.2
    ⟨by change α (β r) = r; rw [βr, map_mul, αu, αv, ← mul_assoc, ss, one_mul],
     by change α (β s) = s; rw [βs, αu]⟩
  exact ⟨MonoidHom.toMulEquiv α β h1 h2, αu, αv, βr, βs⟩

end Arche.Lessons.GroupProofs.FreePresentations2.DihedralInverse
