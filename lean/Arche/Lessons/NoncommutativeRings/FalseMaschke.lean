import Mathlib

namespace Arche.Lessons.NoncommutativeRings.FalseMaschke

open Module LinearMap Submodule
noncomputable section

open scoped MonoidAlgebra
abbrev F := ZMod 2
abbrev G := Multiplicative F
abbrev V := F × F

def shear : Representation F G V where
  toFun g :=
    { toFun := fun x => (x.1 + g.toAdd*x.2,x.2)
      map_add' := by intros; ext <;> simp; ring
      map_smul' := by intros; ext <;> simp; ring }
  map_one' := by ext <;> simp
  map_mul' := by intros; ext <;> simp; ring

/-- ring.noncomm.false-maschke.witness, the two-element action. -/
theorem witness : ¬ IsSemisimpleModule F[G] shear.asModule := by
  let g : G := Multiplicative.ofAdd 1
  let a := MonoidAlgebra.of F G g
  let E := shear.asModuleEquiv
  have act (x : shear.asModule) : E (a • x) = ((E x).1+(E x).2,(E x).2) := by
    have e := shear.asModuleEquiv_symm_map_rho g (E x)
    rw [LinearEquiv.symm_apply_apply] at e
    change E (MonoidAlgebra.of F G g • x) = _
    rw [← e,LinearEquiv.apply_symm_apply]
    change ((E x).1+1*(E x).2,(E x).2) = _
    rw [one_mul]
  have swap : ∀ x : V, (x.1+x.2+x.2,x.2) = x := by decide
  have square (x : shear.asModule) : a • a • x = x := by
    apply E.injective
    rw [act,act]
    exact swap _
  let N : Submodule F[G] shear.asModule :=
    { carrier := {x | a • x = x}
      zero_mem' := smul_zero _
      add_mem' := fun {x y} hx hy => (smul_add a x y).trans (congrArg₂ (· + ·) hx hy)
      smul_mem' := fun b x hx => (smul_comm a b x).trans (congrArg (b • ·) hx) }
  have line (x : shear.asModule) : x ∈ N ↔ (E x).2 = 0 := by
    change a • x = x ↔ _
    rw [← E.injective.eq_iff, act]
    simp [Prod.ext_iff]
  intro hs
  obtain ⟨C,h⟩ := exists_isCompl N
  obtain ⟨n,hn,c,hc,e⟩ := Submodule.mem_sup.mp
    (show E.symm (0,1) ∈ N ⊔ C by rw [h.sup_eq_top]; trivial)
  have ec := congrArg E e
  rw [map_add,LinearEquiv.apply_symm_apply] at ec
  have cy : (E c).2 = 1 := by simpa [(line n).mp hn] using congrArg Prod.snd ec
  have exchanged : E (a • c) = ((E c).1+1,1) := by rw [act,cy]
  have diff : a • c - c ∈ N := by rw [line,map_sub,exchanged]; simp [cy]
  have zero : a • c - c = 0 := (Submodule.disjoint_def.mp h.disjoint) _ diff
    (C.sub_mem (C.smul_mem a hc) hc)
  have bad := (line c).mp (sub_eq_zero.mp zero)
  exact one_ne_zero (cy.symm.trans bad)

/-- ring.noncomm.false-maschke.witness, the regular module in bad characteristic. -/
theorem regular (K H : Type*) [Field K] [Group H] [Fintype H]
    (bad : (Fintype.card H : K) = 0) : ¬ IsSemisimpleModule K[H] K[H] := by
  classical
  let u := MonoidAlgebra.of K H
  let s := ∑ g, u g
  have nz : s ≠ 0 := by
    intro e
    have t := congrArg (fun x : K[H] => x.coeff 1) e
    simp [s,u,MonoidAlgebra.of] at t
  have fix (g : H) : u g*s = s := by
    unfold s
    rw [Finset.mul_sum]
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft g) u
  have stable (r : K[H]) : ∃ c : K, r*s = c • s := by
    induction r using MonoidAlgebra.induction_on with
    | of g => exact ⟨1,(fix g).trans (one_smul K s).symm⟩
    | add x y hx hy =>
      obtain ⟨c,hc⟩ := hx
      obtain ⟨d,hd⟩ := hy
      exact ⟨c+d,by rw [add_mul,hc,hd,add_smul]⟩
    | smul c x hx =>
      obtain ⟨d,hd⟩ := hx
      exact ⟨c*d,by rw [smul_mul_assoc,hd,mul_smul]⟩
  have nil : s*s = 0 := by
    change (∑ g, u g)*s = 0
    rw [Finset.sum_mul]
    simp_rw [fix]
    rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul K,bad,zero_smul]
  intro hs
  let N := span K[H] {s}
  obtain ⟨C,h⟩ := exists_isCompl N
  obtain ⟨x,hx,c,hc,e⟩ := Submodule.mem_sup.mp (show 1 ∈ N ⊔ C by rw [h.sup_eq_top]; trivial)
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hx
  obtain ⟨d,hd⟩ := stable r
  change r*s+c = 1 at e
  have eq : s = s*c := by
    calc
      _ = s*(r*s+c) := by rw [e,mul_one]
      _ = _ := by rw [hd,mul_add,mul_smul_comm,nil,smul_zero,zero_add]
  exact nz (Submodule.disjoint_def.mp h.disjoint s (mem_span_singleton_self s)
    (by rw [eq]; exact C.smul_mem s hc))

end
end Arche.Lessons.NoncommutativeRings.FalseMaschke
