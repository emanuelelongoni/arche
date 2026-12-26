import Arche.Lessons.Astra.AbelianDivisible1.Shared
import Arche.Lessons.CertFour.AbDual.ExtendByOneElement

namespace Arche.Lessons.Astra.AbelianDivisible1.Extension
open Shared Arche.Lessons.CertFour.AbDual.ExtendByOneElement

variable {G D : Type*} [AddCommGroup G] [AddCommGroup D]

/-- Order partial integer-linear maps by extension. A chain's union map is
LinearPMap.sSup. Zorn then gives a maximal one above the given map. -/
theorem extend (hd : Divisible D) (H : AddSubgroup G) (f : H →+ D) :
    ∃ g : G →+ D, ∀ x : H, g x = f x := by
  let p : G →ₗ.[ℤ] D := ⟨H.toIntSubmodule,f.toIntLinearMap⟩
  obtain ⟨q,hpq,hq⟩ := zorn_le_nonempty_Ici₀ p
    (fun c _ hc _ _ => ⟨LinearPMap.sSup c hc.directedOn,fun _ h => LinearPMap.le_sSup _ h⟩)
    p le_rfl
  have all (x : G) : x ∈ q.domain := by
    let K := q.domain.toAddSubgroup
    let g : K →+ D := q.toFun.toAddMonoidHom
    obtain ⟨I,hI,⟨n,hn,_⟩,step⟩ := extendByOneElement K g x
    have hx : (n : ℤ) • x ∈ K :=
      (hI _).mp (hn.symm ▸ AddSubgroup.mem_zmultiples (n : ℤ))
    obtain ⟨criterion,zero⟩ := step n hn hx
    have sol : ∃ d : D, (n : ℤ) • d = g ⟨_,hx⟩ := by
      by_cases h : n = 0
      · exact ⟨0,zero h 0⟩
      · simp only [natCast_zsmul]
        exact hd n (Nat.pos_of_ne_zero h) _
    obtain ⟨d,hd'⟩ := sol
    obtain ⟨g',hg',_⟩ := (criterion d).1.mpr hd'
    let r : G →ₗ.[ℤ] D := ⟨(K ⊔ AddSubgroup.zmultiples x).toIntSubmodule,g'.toIntLinearMap⟩
    have qr : q ≤ r := by
      refine ⟨show K ≤ K ⊔ AddSubgroup.zmultiples x from le_sup_left,?_⟩
      rintro ⟨y,hy⟩ ⟨z,hz⟩ (e : y = z)
      subst z
      exact (hg' y hy hz).symm
    exact (hq qr).1 (show x ∈ K ⊔ AddSubgroup.zmultiples x from
      (le_sup_right : AddSubgroup.zmultiples x ≤ _ ) (AddSubgroup.mem_zmultiples x))
  let g : G →+ D := AddMonoidHom.mk' (fun y => q ⟨y,all y⟩) (fun y z =>
    q.map_add ⟨y,all y⟩ ⟨z,all z⟩)
  exact ⟨g,fun x => (hpq.2 (x := x) (y := ⟨x,all x⟩) rfl).symm⟩

theorem extension (D : Type*) [AddCommGroup D] :
    (Divisible D → ∀ (G : Type*) [AddCommGroup G] (H : AddSubgroup G) (f : H →+ D),
      ∃ g : G →+ D, ∀ x : H, g x = f x) ∧
    ((∀ n : ℕ, 0 < n → ∀ f : AddSubgroup.zmultiples (n : ℤ) →+ D,
        ∃ g : ℤ →+ D, ∀ x : AddSubgroup.zmultiples (n : ℤ), g x = f x) → Divisible D) := by
  refine ⟨fun h _ _ => extend h,?_⟩
  intro h n hn x
  have nz : (n : ℤ) ≠ 0 := by omega
  let e := AddSubgroup.zmultiplesEquivInt nz
  obtain ⟨g,hg⟩ := h n hn ((zmultiplesHom D x).comp e.toAddMonoidHom)
  refine ⟨g 1,?_⟩
  simpa [e,← map_nsmul] using hg (e.symm 1)

private theorem includeK (D : AddSubgroup G) (hd : Divisible D)
    (K : AddSubgroup G) (hk : Disjoint K D) : ∃ C, K ≤ C ∧ IsCompl D C := by
  -- Glue the identity and zero maps on D and K into the projection on D + K.
  let a : G →ₗ.[ℤ] D := ⟨D.toIntSubmodule,LinearMap.id⟩
  let b : G →ₗ.[ℤ] D := ⟨K.toIntSubmodule,0⟩
  have dis : Disjoint a.domain b.domain := by
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    exact AddSubgroup.disjoint_def.mp hk hy hx
  let agree := LinearPMap.sup_h_of_disjoint a b dis
  let p := a.sup b agree
  obtain ⟨r,hr⟩ := extend hd p.domain.toAddSubgroup p.toFun.toAddMonoidHom
  have fix (d : D) : r d = d := by
    have le : a ≤ p := a.left_le_sup b agree
    exact (hr ⟨d,le.1 d.property⟩).trans
      (le.2 (x := d) (y := ⟨d,le.1 d.property⟩) rfl).symm
  refine ⟨r.ker,?_,?_⟩
  · intro k h
    have le : b ≤ p := a.right_le_sup b agree
    exact (hr ⟨k,le.1 h⟩).trans
      (le.2 (x := ⟨k,h⟩) (y := ⟨k,le.1 h⟩) rfl).symm
  · refine ⟨AddSubgroup.disjoint_def.mpr ?_,codisjoint_iff.mpr ?_⟩
    · intro d h e
      exact congrArg Subtype.val ((fix ⟨d,h⟩).symm.trans (AddMonoidHom.mem_ker.mp e))
    · apply top_unique
      intro x _
      refine AddSubgroup.mem_sup.mpr ⟨r x,(r x).property,x - r x,?_,by abel⟩
      rw [AddMonoidHom.mem_ker,map_sub,fix,sub_self]

theorem identify (D C : AddSubgroup G) (h : IsCompl D C) :
    Nonempty (C ≃+ (G ⧸ D)) := by
  let q := QuotientAddGroup.mk' D
  let f := q.comp C.subtype
  refine ⟨AddEquiv.ofBijective f ⟨?_,?_⟩⟩
  · intro x y e
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply AddSubgroup.disjoint_def.mp h.disjoint _ (C.sub_mem x.property y.property)
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change q ((x : G) - y) = 0
    rw [map_sub,sub_eq_zero]
    exact e
  · intro z
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective D z
    obtain ⟨d,hd,c,hc,rfl⟩ := AddSubgroup.mem_sup.mp
      (show x ∈ D ⊔ C by rw [h.sup_eq_top]; trivial)
    refine ⟨⟨c,hc⟩,?_⟩
    change q c = q (d+c)
    rw [map_add,show q d = 0 from (QuotientAddGroup.eq_zero_iff _).mpr hd,zero_add]

theorem summand (D : AddSubgroup G) (hd : Divisible D) : Summand D := by
  obtain ⟨C,_,hC⟩ := includeK D hd ⊥ disjoint_bot_left
  exact ⟨⟨C,hC⟩,includeK D hd,identify D⟩

end Arche.Lessons.Astra.AbelianDivisible1.Extension
