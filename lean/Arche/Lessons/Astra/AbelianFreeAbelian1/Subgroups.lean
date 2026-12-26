import Arche.Lessons.Astra.AbelianFreeAbelian1.Splitting

namespace Arche.Lessons.Astra.AbelianFreeAbelian1.Subgroups

open Module AddSubgroup

abbrev L (n : ℕ) := Fin n → ℤ

def last (n : ℕ) : L (n+1) ≃+ L n × ℤ where
  toEquiv := (Fin.snocEquiv (n := n) (fun _ => ℤ)).symm.trans (Equiv.prodComm _ _)
  map_add' := fun _ _ => rfl

-- Use an embedding so the same induction applies to the kernel after
-- dropping its identically zero last coordinate.
lemma coordinates (n : ℕ) (H : Type*) [AddCommGroup H] (f : H →+ L n)
    (inj : Function.Injective f) : ∃ k ≤ n, Nonempty (L k ≃+ H) := by
  induction n generalizing H with
  | zero =>
    have : Subsingleton H := Function.Injective.subsingleton inj
    exact ⟨0,le_rfl,⟨AddEquiv.ofBijective f ⟨inj,fun y => ⟨0,Subsingleton.elim _ _⟩⟩ |>.symm⟩⟩
  | succ n ih =>
    let t := (last n).toAddMonoidHom.comp f
    let p := (AddMonoidHom.snd (L n) ℤ).comp t
    let u := (AddMonoidHom.fst (L n) ℤ).comp t
    have ext (x y : H) (h : u x = u y) (k : p x = p y) : x = y :=
      inj ((last n).injective (Prod.ext h k))
    obtain ⟨d,hd⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq p.range).mp inferInstance
    by_cases hz : d = 0
    · have zero (x : H) : p x = 0 := by
        have h : p x ∈ p.range := ⟨x,rfl⟩
        simpa [← hd,hz] using h
      obtain ⟨k,hk,e⟩ := ih H u fun x y h => ext x y h (by rw [zero,zero])
      exact ⟨k,hk.trans (Nat.le_succ _),e⟩
    let e : p.range ≃+ ℤ := (AddEquiv.addSubgroupCongr hd.symm).trans (zmultiplesEquivInt hz)
    let q := e.toAddMonoidHom.comp p.rangeRestrict
    obtain ⟨w,hw⟩ := (e.symm 1).property
    have hw' : q w = 1 := by
      change e _ = _
      exact e.apply_symm_apply 1 ▸ congrArg e (show p.rangeRestrict w = e.symm 1 from Subtype.ext hw)
    let s : ℤ →+ H := zmultiplesHom H w
    have section_eq (y : ℤ) : q (s y) = y := by
      change q (y • w) = y
      rw [map_zsmul,hw',zsmul_eq_mul,Int.cast_id,mul_one]
    obtain ⟨_,_,_,_,a,_⟩ := Splitting.decompose q s section_eq
    have h0 (x : q.ker) : p x.val = 0 := by
      have hx : e (p.rangeRestrict x.val) = 0 := AddMonoidHom.mem_ker.mp x.property
      exact congrArg Subtype.val (e.injective (hx.trans (map_zero e).symm))
    have hu : Function.Injective (u.comp q.ker.subtype) := by
      intro x y h
      exact Subtype.ext (ext _ _ h (by rw [h0,h0]))
    obtain ⟨j,hj,⟨b⟩⟩ := ih q.ker _ hu
    exact ⟨j+1,Nat.succ_le_succ hj,
      ⟨(last j).trans ((b.prodCongr (AddEquiv.refl ℤ)).trans a)⟩⟩

theorem certificate {F : Type*} [AddCommGroup F] {n : ℕ}
    (b : Basis (Fin n) ℤ F) (H : AddSubgroup F) :
    ∃ k ≤ n, Nonempty (Basis (Fin k) ℤ H) ∧ Nonempty (L k ≃+ H) := by
  let f := b.equivFun.toAddEquiv.toAddMonoidHom.comp H.subtype
  obtain ⟨k,hk,⟨e⟩⟩ := coordinates n H f (b.equivFun.injective.comp H.subtype_injective)
  exact ⟨k,hk,⟨(Pi.basisFun ℤ (Fin k)).map e.toIntLinearEquiv⟩,⟨e⟩⟩

end Arche.Lessons.Astra.AbelianFreeAbelian1.Subgroups
