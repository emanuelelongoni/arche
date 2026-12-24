import Mathlib

namespace Arche.Lessons.Geometric.ResiduallyFinite

open Matrix

def RF (G : Type*) [Group G] := ∀ g : G, g ≠ 1 →
  ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (p : G →* Q), p g ≠ 1

lemma restrict {G : Type*} [Group G] (h : RF G) (H : Subgroup G) : RF H := by
  intro x hx
  obtain ⟨Q,gQ,hQ,p,hp⟩ := h x (fun e => hx (Subtype.ext e))
  exact ⟨Q,gQ,hQ,p.comp H.subtype,hp⟩

lemma product {I : Type*} (G : I → Type*) [∀ i, Group (G i)]
    (h : ∀ i, RF (G i)) : RF (∀ i, G i) := by
  intro x hx
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 1 := by
    by_contra! h'
    exact hx (funext h')
  obtain ⟨Q,gQ,hQ,p,hp⟩ := h i _ hi
  exact ⟨Q,gQ,hQ,p.comp (Pi.evalMonoidHom G i),hp⟩

lemma large (c : ℤ) (hc : c ≠ 0) (m : ℕ) (hm : c.natAbs < m) :
    (c : ZMod m) ≠ 0 := by
  intro h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd c m).mp h
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) (Int.natAbs_dvd_natAbs.mpr hd)
  simp at this
  omega

lemma matrices (n : ℕ) : RF (GL (Fin n) ℤ) := by
  intro x hx
  obtain ⟨i,j,hij⟩ : ∃ i j, x.val i j ≠ (1 : GL (Fin n) ℤ).val i j := by
    by_contra! h
    exact hx (Units.ext (Matrix.ext h))
  let c := x.val i j - (1 : GL (Fin n) ℤ).val i j
  let m := c.natAbs + 1
  have hc := large c (sub_ne_zero.mpr hij) m (Nat.lt_succ_self _)
  let p := GeneralLinearGroup.map (n := Fin n) (Int.castRingHom (ZMod m))
  refine ⟨GL (Fin n) (ZMod m), inferInstance, inferInstance, p, ?_⟩
  intro he
  have e := congrArg (fun y : GL (Fin n) (ZMod m) => y.val i j)
    (he.trans (map_one p).symm)
  simp only [p, GeneralLinearGroup.map_apply, Int.coe_castRingHom] at e
  exact hc (by unfold c; rw [Int.cast_sub, e, sub_self])

/-- grp.geometric.residually-finite.proof. Restriction, arbitrary products and reduction. -/
theorem closure :
    (∀ (G : Type*) [Group G], RF G → ∀ H : Subgroup G, RF H) ∧
    (∀ (I : Type*) (G : I → Type*) [∀ i, Group (G i)],
      (∀ i, RF (G i)) → RF (∀ i, G i)) ∧
    ∀ n : ℕ, n ≥ 1 → RF (GL (Fin n) ℤ) ∧ ∀ H : Subgroup (GL (Fin n) ℤ), RF H :=
  ⟨fun _ _ => restrict, fun _ G _ => product G, fun n _ =>
    ⟨matrices n, restrict (matrices n)⟩⟩
end Arche.Lessons.Geometric.ResiduallyFinite
