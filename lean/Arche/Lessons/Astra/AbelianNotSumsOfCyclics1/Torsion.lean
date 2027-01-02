import Mathlib

namespace Arche.Lessons.Astra.AbelianNotSumsOfCyclics1.Torsion

abbrev P := (p : Nat.Primes) → ZMod p.val
abbrev T := AddCommGroup.torsion P

theorem finite_support (x : P) : x ∈ T ↔ {p | x p ≠ 0}.Finite := by
  classical
  rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
  constructor
  · rintro ⟨n,hn,h⟩
    refine ((Set.finite_Iic n).preimage
      (Function.Injective.injOn (Subtype.val_injective (p := Nat.Prime)))).subset ?_
    intro p hp
    have : Fact p.val.Prime := ⟨p.property⟩
    have hh : n • x p = 0 := congrFun h p
    rw [nsmul_eq_mul] at hh
    exact Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp hh).resolve_right hp))
  · intro h
    refine ⟨∏ p ∈ h.toFinset, p.val, Finset.prod_pos (fun p _ => p.property.pos), ?_⟩
    funext p
    rw [Pi.smul_apply, nsmul_eq_mul]
    by_cases hp : x p = 0
    · rw [hp, mul_zero]; rfl
    · have h0 := (ZMod.natCast_eq_zero_iff (∏ q ∈ h.toFinset, q.val) p.val).mpr
        (Finset.dvd_prod_of_mem (fun q : Nat.Primes => q.val) (h.mem_toFinset.mpr hp))
      rw [h0,zero_mul]; rfl

theorem no_retraction : ¬ ∃ r : P →+ T, ∀ t : T, r t.val = t := by
  classical
  rintro ⟨r, hr⟩
  let u : P := fun _ => 1
  obtain ⟨q,hq⟩ := ((finite_support _).mp (r u).property).exists_notMem
  have zero : (r u).val q = 0 := not_not.mp hq
  let e : P := fun p => if p = q then 1 else 0
  have he : e ∈ T := (finite_support _).mpr ((Set.finite_singleton q).subset (by
    intro p hp
    by_contra h
    exact hp (ite_eq_right h)))
  let y : P := fun p => (q.val : ZMod p.val)⁻¹
  have eq : e + q.val • y = u := by
    funext p
    have : Fact p.val.Prime := ⟨p.property⟩
    rw [Pi.add_apply,Pi.smul_apply,nsmul_eq_mul]
    by_cases hp : p = q
    · subst p; simp [e,u]
    · have hn : (q.val : ZMod p.val) ≠ 0 := fun h => hp (Subtype.ext
        ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp
          ((ZMod.natCast_eq_zero_iff _ _).mp h)))
      simp [e,hp,y,u,hn]
  have hc := congrArg r eq
  rw [map_add,map_nsmul,show r e = ⟨e,he⟩ from hr ⟨e,he⟩] at hc
  have h := congrArg (fun t : T => t.val q) hc
  change e q + q.val • (r y).val q = (r u).val q at h
  have : Fact q.val.Prime := ⟨q.property⟩
  simp [zero,e,nsmul_eq_mul] at h

theorem retraction_of_complement {G : Type*} [AddCommGroup G] (H K : AddSubgroup G)
    (h : IsCompl H K) : ∃ r : G →+ H, ∀ t : H, r t.val = t := by
  have hc : IsCompl H.toIntSubmodule K.toIntSubmodule := by
    apply IsCompl.of_eq
    · refine eq_bot_iff.mpr ?_
      intro x hx
      exact (show x ∈ (⊥ : AddSubgroup G) from h.inf_eq_bot ▸ (show x ∈ H ⊓ K from hx))
    · apply eq_top_iff.mpr
      intro x _
      have hx : x ∈ H ⊔ K := by rw [h.sup_eq_top]; trivial
      obtain ⟨y,hy,z,hz,eq⟩ := AddSubgroup.mem_sup.mp hx
      exact Submodule.mem_sup.mpr ⟨y,hy,z,hz,eq⟩
  exact ⟨(H.toIntSubmodule.projectionOnto _ hc).toAddMonoidHom,
    fun t => Submodule.projectionOnto_apply_left hc t⟩

theorem complement_iff {G : Type*} [AddCommGroup G] (H : AddSubgroup G) :
    (∃ K, IsCompl H K) ↔ ∃ r : G →+ H, ∀ t : H, r t.val = t := by
  refine ⟨fun ⟨K,h⟩ => retraction_of_complement H K h, ?_⟩
  rintro ⟨r, hr⟩
  refine ⟨r.ker, IsCompl.of_eq (eq_bot_iff.mpr ?_) (eq_top_iff.mpr ?_)⟩
  · intro x hx
    exact congrArg Subtype.val ((hr ⟨x,hx.1⟩).symm.trans (AddMonoidHom.mem_ker.mp hx.2))
  · intro x _
    exact AddSubgroup.mem_sup.mpr ⟨(r x).val,(r x).property, x - (r x).val,
      by rw [AddMonoidHom.mem_ker,map_sub,hr,sub_self], add_sub_cancel _ _⟩

theorem certificate :
    (∀ x : P, x ∈ T ↔ {p | x p ≠ 0}.Finite) ∧
    (¬ ∃ r : P →+ T, ∀ t : T, r t.val = t) ∧
    ¬ ∃ C : AddSubgroup P, IsCompl T C :=
  ⟨finite_support,no_retraction,fun ⟨C,h⟩ => no_retraction (retraction_of_complement T C h)⟩

end Arche.Lessons.Astra.AbelianNotSumsOfCyclics1.Torsion
