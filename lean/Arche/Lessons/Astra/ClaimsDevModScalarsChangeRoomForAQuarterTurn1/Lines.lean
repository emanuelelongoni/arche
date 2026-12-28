import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModScalarsChangeRoomForAQuarterTurn1.Lines
variable {n : ℕ}

abbrev Plane (n : ℕ) := ZMod n × ZMod n
def J (x : Plane n) : Plane n := (-x.2,x.1)
def line (c : ZMod n) (x : Plane n) := J x = c • x
def both (c d : ZMod n) := {x : Plane n // line c x ∧ line d x}
def sums (c d : ZMod n) := {x : Plane n // ∃ y z, line c y ∧ line d z ∧ x = y+z}

variable {c d : ZMod n}

lemma criterion (hc : c^2 = -1) (x : Plane n) : line c x ↔ x.1 = c*x.2 := by
  change (-x.2,x.1) = (c*x.1,c*x.2) ↔ _
  rw [Prod.mk.injEq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rw [h,← mul_assoc,← sq,hc,neg_one_mul]

lemma characterize (hc : c^2 = -1) (x : Plane n) :
    line c x ↔ ∃ k : ZMod n, x = k • (c, (1:ZMod n)) := by
  rw [criterion hc]
  constructor
  · intro h
    exact ⟨x.2,Prod.ext (h.trans (mul_comm _ _)) (mul_one _).symm⟩
  · rintro ⟨k,rfl⟩
    change k*c = c*(k*1)
    rw [mul_one,mul_comm]


lemma count (hc : c^2 = -1) : Nat.card {x // line c x} = n := by
  let e : {x // line c x} ≃ ZMod n := {
    toFun := fun x => x.val.2
    invFun := fun k => ⟨(c*k,k),(criterion hc _).mpr rfl⟩
    left_inv := fun x => Subtype.ext (Prod.ext ((criterion hc _).mp x.property).symm rfl)
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_zmod]

variable [NeZero n]

lemma common (hc : c^2 = -1) (hd : d^2 = -1) :
    Nat.card (both c d) = Nat.gcd (c-d).val n := by
  let e : both c d ≃ (nsmulAddMonoidHom (c-d).val : ZMod n →+ ZMod n).ker := {
    toFun := fun x => ⟨x.val.2,by
      change (c-d).val • x.val.2 = 0
      rw [nsmul_eq_mul,ZMod.natCast_zmod_val,sub_mul,← (criterion hc _).mp x.property.1,
        ← (criterion hd _).mp x.property.2,sub_self]⟩
    invFun := fun k => ⟨(c*k.val,k.val),(criterion hc _).mpr rfl,by
      have h : (c-d).val • k.val = 0 := k.property
      rw [nsmul_eq_mul,ZMod.natCast_zmod_val,sub_mul,sub_eq_zero] at h
      exact (criterion hd _).mpr h⟩
    left_inv := fun x => Subtype.ext (Prod.ext ((criterion hc _).mp x.property.1).symm rfl)
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e,IsAddCyclic.card_nsmulAddMonoidHom_ker,Nat.card_zmod,Nat.gcd_comm]

lemma sumCount (hc : c^2 = -1) (hd : d^2 = -1) :
    Nat.card (sums c d) = n^2 / Nat.gcd (c-d).val n := by
  let R := (nsmulAddMonoidHom (c-d).val : ZMod n →+ ZMod n).range
  let e : sums c d ≃ R × ZMod n := {
    toFun := fun x => (⟨x.val.1 - d*x.val.2,by
      obtain ⟨y,z,hy,hz,h⟩ := x.property
      refine ⟨y.2,?_⟩
      change (c-d).val • y.2 = _
      rw [h,nsmul_eq_mul,ZMod.natCast_zmod_val,Prod.fst_add,Prod.snd_add,
        (criterion hc _).mp hy,(criterion hd _).mp hz]
      ring⟩,x.val.2)
    invFun := fun p => ⟨(p.1.val+d*p.2,p.2),by
      obtain ⟨k,hk⟩ := p.1.property
      change (c-d).val • k = p.1.val at hk
      rw [nsmul_eq_mul,ZMod.natCast_zmod_val] at hk
      refine ⟨(c*k,k),(d*(p.2-k),p.2-k),(criterion hc _).mpr rfl,(criterion hd _).mpr rfl,?_⟩
      rw [← hk]
      ext <;> simp
      ring⟩
    left_inv := fun x => Subtype.ext (Prod.ext (sub_add_cancel _ _) rfl)
    right_inv := fun p => Prod.ext (Subtype.ext (add_sub_cancel_right _ _)) rfl }
  unfold R at e
  rw [Nat.card_congr e,Nat.card_prod,IsAddCyclic.card_nsmulAddMonoidHom_range,Nat.card_zmod,
    Nat.gcd_comm,sq,Nat.mul_div_assoc n (Nat.gcd_dvd_right _ _),mul_comm]

theorem certificate :
    Nat.card (Plane 5) = 25 ∧
    (∀ c : ZMod 5, c = 2 ∨ c = 3 →
      Nat.card {x // line c x} = 5 ∧ ∀ x, line c x ↔ ∃ k : ZMod 5, x = k • (c,(1:ZMod 5))) ∧
    (∀ x : Plane 5, ∃! p : Plane 5 × Plane 5, line 2 p.1 ∧ line 3 p.2 ∧ x = p.1+p.2) := by
  have h2 : (2 : ZMod 5)^2 = -1 := by decide
  have h3 : (3 : ZMod 5)^2 = -1 := by decide
  refine ⟨by rw [Plane,Nat.card_prod,Nat.card_zmod],?_,?_⟩
  · intro c h
    have hc : c^2 = -1 := h.elim (fun e => e.symm ▸ h2) (fun e => e.symm ▸ h3)
    exact ⟨count hc,characterize hc⟩
  · rintro ⟨a,b⟩
    let k := 3*b-a
    let l := a-2*b
    refine ⟨((2*k,k),(3*l,l)),⟨(criterion h2 _).mpr rfl,(criterion h3 _).mpr rfl,?_⟩,?_⟩
    · unfold k l
      ext <;> simp <;> ring
    · rintro ⟨⟨p,q⟩,⟨r,s⟩⟩ ⟨hp,hr,he⟩
      simp only [criterion h2,criterion h3,Prod.mk_add_mk,Prod.mk.injEq] at hp hr he
      obtain ⟨rfl,rfl⟩ := he
      subst p r
      unfold k l
      ext <;> simp <;> ring

theorem general (c d : ZMod n) (hc : c^2 = -1) (hd : d^2 = -1) :
    (∀ x, line c x ↔ ∃ k : ZMod n, x = k • (c,(1:ZMod n))) ∧
    Nat.card {x // line c x} = n ∧
    Nat.card (both c d) = Nat.gcd (c-d).val n ∧
    Nat.card (sums c d) = n^2 / Nat.gcd (c-d).val n ∧
    Nat.card (both (3:ZMod 10) 7) = 2 ∧ Nat.card (sums (3:ZMod 10) 7) = 50 := by
  have h3 : (3 : ZMod 10)^2 = -1 := by decide
  have h7 : (7 : ZMod 10)^2 = -1 := by decide
  exact ⟨characterize hc,count hc,common hc hd,sumCount hc hd,
    (common h3 h7).trans (by decide),(sumCount h3 h7).trans (by decide)⟩

end Arche.Lessons.Astra.ClaimsDevModScalarsChangeRoomForAQuarterTurn1.Lines
