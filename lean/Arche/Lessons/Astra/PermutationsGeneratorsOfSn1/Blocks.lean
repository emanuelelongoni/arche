import Arche.Lessons.Astra.PermutationsGeneratorsOfSn1.Two

namespace Arche.Lessons.Astra.PermutationsGeneratorsOfSn1.Blocks

open Equiv Equiv.Perm Subgroup
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]

lemma rotation (i : Fin n) (k : ℕ) : (finRotate n ^ k) i = i + (k : Fin n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih,finRotate_apply,Nat.cast_succ,add_assoc]

omit [NeZero n] in
lemma relabel (a b : Fin n) (σ f : Perm (Fin n)) :
    closure ({swap a b,σ} : Set (Perm (Fin n))) = ⊤ ↔
      closure ({swap (f a) (f b),f * σ * f⁻¹} : Set (Perm (Fin n))) = ⊤ := by
  have equ : f * swap a b * f⁻¹ = swap (f a) (f b) := by
    rw [mul_swap_eq_swap_mul,mul_inv_cancel_right]
  let k := MulAut.conj f
  have he : (closure ({swap a b,σ} : Set (Perm (Fin n)))).map k.toMonoidHom =
      closure ({swap (f a) (f b),f * σ * f⁻¹} : Set (Perm (Fin n))) := by
    rw [MonoidHom.map_closure,Set.image_insert_eq,Set.image_singleton]
    change closure ({f * swap a b * f⁻¹,f * σ * f⁻¹} : Set (Perm (Fin n))) = _
    rw [equ]
  rw [← he]
  constructor
  · intro h
    rw [h,map_top_of_surjective _ k.surjective]
  · intro h
    apply top_unique
    intro g _
    have hg : k g ∈ (closure ({swap a b,σ} : Set (Perm (Fin n)))).map k.toMonoidHom :=
      h.symm ▸ mem_top _
    obtain ⟨x,hx,e⟩ := hg
    exact k.injective e ▸ hx

lemma coprime (a b : Fin n) (hab : a < b)
    (h : Nat.gcd (b.val - a.val) n = 1)
    (full : closure ({swap (0 : Fin n) 1, finRotate n} : Set (Perm (Fin n))) = ⊤) :
    closure ({swap a b,finRotate n} : Set (Perm (Fin n))) = ⊤ := by
  let l := b.val - a.val
  have hl : l < n := by unfold l; omega
  have v : (l : Fin n).val = l := by rw [Fin.val_natCast,Nat.mod_eq_of_lt hl]
  let t (j : Fin n) := a + (l : Fin n)*j
  have inj : Function.Injective t := by
    intro i j e
    have eq := congrArg Fin.val (add_left_cancel (show a + (l : Fin n)*i = a + (l : Fin n)*j from e))
    rw [Fin.val_mul,Fin.val_mul,v] at eq
    have hc : Nat.gcd n l = 1 := (Nat.gcd_comm n l).trans h
    have m : i.val ≡ j.val [MOD n] := Nat.ModEq.cancel_left_of_coprime hc eq
    exact Fin.ext ((Nat.mod_eq_of_lt i.isLt).symm.trans (Eq.trans m (Nat.mod_eq_of_lt j.isLt)))
  let f : Perm (Fin n) := Equiv.ofBijective t (Finite.injective_iff_bijective.mp inj)
  have f0 : f 0 = a := by change t 0 = _; simp [t]
  have f1 : f 1 = b := by
    change t 1 = _
    simp only [t,mul_one]
    apply Fin.ext
    rw [Fin.val_add,v,show a.val + l = b.val by unfold l; omega,Nat.mod_eq_of_lt b.isLt]
  have conj : f * finRotate n * f⁻¹ = finRotate n ^ l := by
    apply Equiv.ext
    intro j
    obtain ⟨i,rfl⟩ := f.surjective j
    rw [Perm.mul_apply,Perm.mul_apply,show f⁻¹ (f i) = i from f.symm_apply_apply _,finRotate_apply,rotation]
    change a + (l : Fin n)*(i+1) = a + (l : Fin n)*i + (l : Fin n)
    rw [mul_add,mul_one,add_assoc]
  have e := (relabel 0 1 (finRotate n) f).mp full
  rw [f0,f1,conj] at e
  apply top_unique
  rw [← e]
  rw [closure_le]
  rintro _ (rfl|rfl)
  · exact subset_closure (by simp)
  · exact pow_mem (subset_closure (by simp)) _

/-- Relational description of the subgroup permuting residue classes. -/
def blocks (n d : ℕ) : Subgroup (Perm (Fin n)) where
  carrier := {σ | ∀ i j, (σ i).val ≡ (σ j).val [MOD d] ↔ i.val ≡ j.val [MOD d]}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun {σ τ} h k i j => (h (τ i) (τ j)).trans (k i j)
  inv_mem' := by
    intro σ h i j
    simpa using (h (σ⁻¹ i) (σ⁻¹ j)).symm

lemma obstruction (a b : Fin n) (hab : a < b)
    (h : Nat.gcd (b.val - a.val) n ≠ 1) :
    closure ({swap a b,finRotate n} : Set (Perm (Fin n))) ≠ ⊤ := by
  let d := Nat.gcd (b.val - a.val) n
  have hd : d ∣ n := Nat.gcd_dvd_right _ _
  have hd' : d ∣ b.val - a.val := Nat.gcd_dvd_left _ _
  have hn : 1 < n := by omega
  have dpos := Nat.pos_of_dvd_of_pos hd (by omega)
  have dlo : 1 < d := by change d ≠ 1 at h; omega
  have dhi : d < n := (Nat.le_of_dvd (by omega) hd').trans_lt (by omega)
  have equiv : a.val ≡ b.val [MOD d] := (Nat.modEq_iff_dvd' hab.le).mpr hd'
  have one : (1 : Fin n).val = 1 := by rw [Fin.val_one',Nat.mod_eq_of_lt hn]
  have changeClass (i : Fin n) : (finRotate n i).val ≡ i.val + 1 [MOD d] := by
    apply Nat.ModEq.of_dvd hd
    rw [finRotate_apply,Fin.val_add,one]
    exact Nat.mod_mod _ _
  have same (i : Fin n) : (swap a b i).val ≡ i.val [MOD d] := by
    by_cases ia : i = a
    · rw [ia,swap_apply_left]; exact equiv.symm
    by_cases ib : i = b
    · rw [ib,swap_apply_right]; exact equiv
    rw [swap_apply_of_ne_of_ne ia ib]
  have sub : closure ({swap a b,finRotate n} : Set (Perm (Fin n))) ≤ blocks n d := by
    rw [closure_le]
    rintro _ (rfl|rfl) i j
    · exact ⟨fun e => (same i).symm.trans (e.trans (same j)),
        fun e => (same i).trans (e.trans (same j).symm)⟩
    · exact ⟨fun e => Nat.ModEq.add_right_cancel' 1
        ((changeClass i).symm.trans (e.trans (changeClass j))),
        fun e => (changeClass i).trans ((e.add_right 1).trans (changeClass j).symm)⟩
  intro full
  rw [full] at sub
  let u : Fin n := ⟨d,dhi⟩
  have u0 : u ≠ 0 := by intro e; have h' := congrArg Fin.val e; change d = 0 at h'; omega
  have u1 : u ≠ 1 := by
    intro e
    have h' := congrArg Fin.val e
    rw [one] at h'
    change d = 1 at h'
    omega
  have mem := sub (mem_top (swap (0 : Fin n) 1))
  have bad := (mem 0 u).mpr (by change 0 % d = d % d; simp)
  rw [swap_apply_left,swap_apply_of_ne_of_ne u0 u1,one] at bad
  change 1 % d = d % d at bad
  rw [Nat.mod_eq_of_lt dlo,Nat.mod_self] at bad
  contradiction

theorem certificate (hn : 2 ≤ n) :
    (∀ a b : Fin n, a < b →
      (closure ({swap a b,finRotate n} : Set (Perm (Fin n))) = ⊤ ↔
        Nat.gcd (b.val - a.val) n = 1)) ∧
    (n.Prime → ∀ τ σ : Perm (Fin n), τ.IsSwap → σ.cycleType = {n} →
      closure ({τ,σ} : Set (Perm (Fin n))) = ⊤) := by
  have full := Two.full hn
  constructor
  · intro a b hab
    exact ⟨fun h => by_contra fun e => obstruction a b hab e h,fun h => coprime a b hab h full⟩
  · rintro hp τ σ ⟨x,y,hxy,rfl⟩ hσ
    obtain ⟨f,hf⟩ := isConj_iff.mp
      (isConj_of_cycleType_eq (hσ.trans (cycleType_finRotate_of_le hn).symm))
    rw [relabel x y σ f,hf]
    have gen (a b : Fin n) (hab : a < b) :
        closure ({swap a b,finRotate n} : Set (Perm (Fin n))) = ⊤ := by
      have nd : ¬ n ∣ b.val - a.val := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      exact coprime a b hab (hp.coprime_iff_not_dvd.mpr nd).symm full
    rcases lt_or_gt_of_ne (f.injective.ne hxy) with h|h
    · exact gen _ _ h
    · rw [swap_comm]; exact gen _ _ h

end Arche.Lessons.Astra.PermutationsGeneratorsOfSn1.Blocks
