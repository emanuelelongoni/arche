import Mathlib
namespace Arche.Lessons.Astra.ZooCyclicGroupsAndIntegers1.ResidueGroup

@[ext] structure Digit (n : ℕ) where
  val : ℤ
  lo : 0 ≤ val
  hi : val < n

def toFin (n : ℕ) : Digit n ≃ Fin n where
  toFun x := ⟨x.val.toNat, by have := x.hi;have := x.lo;omega⟩
  invFun i := ⟨i.val,by omega,by omega⟩
  left_inv x := Digit.ext (Int.toNat_of_nonneg x.lo)
  right_inv i := Fin.ext (Int.toNat_natCast _)

variable {n : ℕ} [NeZero n]

def r (n : ℕ) [NeZero n] (x : ℤ) : Digit n :=
  ⟨x % (n:ℤ),Int.emod_nonneg _ (by have := NeZero.pos n;omega),Int.emod_lt_of_pos _ (by have := NeZero.pos n;omega)⟩

lemma fixed (x : Digit n) : r n x.val = x := Digit.ext (Int.emod_eq_of_lt x.lo x.hi)

lemma shift (x k : ℤ) : r n (x+k*n) = r n x := Digit.ext (Int.add_mul_emod_self_right ..)

lemma addition (x y : ℤ) : r n (x+y) = r n ((r n x).val + (r n y).val) := by
  have he : x+y = (r n x).val + (r n y).val + (x/n+y/n)*n := by
    simp only [r]
    linear_combination -Int.emod_add_mul_ediv x n - Int.emod_add_mul_ediv y n
  exact (congrArg (r n) he).trans (shift _ _)

section
local instance dz : Zero (Digit n) := ⟨r n 0⟩
local instance da : Add (Digit n) := ⟨fun x y => r n (x.val+y.val)⟩
local instance dn : Neg (Digit n) := ⟨fun x => r n (-x.val)⟩
@[instance_reducible] def direct (n : ℕ) [NeZero n] : AddCommGroup (Digit n) where
  zero := r n 0
  add x y := r n (x.val + y.val)
  neg x := r n (-x.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by
    change r n ((r n (x.val + y.val)).val + z.val) = r n (x.val + (r n (y.val + z.val)).val)
    have h := addition (n := n) (x.val+y.val) z.val
    rw [fixed] at h
    rw [← h,add_assoc,addition x.val (y.val+z.val),fixed]
  add_comm x y := congrArg (r n) (add_comm x.val y.val)
  zero_add x := by
    change r n ((0:ℤ) % n + x.val) = x
    rw [Int.zero_emod,zero_add,fixed]
  add_zero x := by
    change r n (x.val + (0:ℤ) % n) = x
    rw [Int.zero_emod,add_zero,fixed]
  neg_add_cancel x := by
    have h := addition (n := n) (-x.val) x.val
    rw [fixed,neg_add_cancel] at h
    exact h.symm

end
abbrev multiples (n : ℕ) := AddSubgroup.zmultiples (n:ℤ)
abbrev Cosets (n : ℕ) := ℤ ⧸ multiples n

def Data (n : ℕ) [NeZero n] [AddCommGroup (Digit n)] : Prop :=
  (∀ x y : Digit n, x + y = r n (x.val+y.val)) ∧
  Nat.card (Digit n) = n ∧ (0 : Digit n).val = 0 ∧ -(0 : Digit n) = 0 ∧
  (∀ x : Digit n, 1 ≤ x.val → (-x).val = n - x.val) ∧
  (∃ π : ℤ →+ Digit n, (∀ x, π x = r n x) ∧ Function.Surjective π ∧ π.ker = multiples n) ∧
  (∀ (k : ℤ) (x : Digit n), k • x = r n (k*x.val)) ∧
  IsAddCyclic (Digit n) ∧ AddSubgroup.zmultiples (r n 1) = ⊤ ∧ addOrderOf (r n 1) = n ∧
  (2 ≤ n → (r n 1).val = 1) ∧
  (n = 1 → (∀ x : Digit n, x = 0) ∧ r n 1 = 0 ∧ addOrderOf (r n 1) = 1)

lemma finish [AddCommGroup (Digit n)] (π : ℤ →+ Digit n) (hπ : ∀ x, π x = r n x) :
    Data n := by
  have rep (x : Digit n) : π x.val = x := (hπ _).trans (fixed _)
  have hz : (0 : Digit n).val = 0 := by
    rw [← map_zero π,hπ]
    exact Int.zero_emod _
  have ker : π.ker = multiples n := by
    ext x
    rw [AddMonoidHom.mem_ker,hπ,Int.mem_zmultiples_iff,Int.dvd_iff_emod_eq_zero]
    exact ⟨fun h => (congrArg Digit.val h).trans hz,fun h => Digit.ext (h.trans hz.symm)⟩
  have gen (k : ℤ) : k • r n 1 = r n k := by
    rw [← hπ,← map_zsmul,zsmul_eq_mul,Int.cast_id,mul_one,hπ]
  have top : AddSubgroup.zmultiples (r n 1) = ⊤ := by
    refine top_unique fun x _ => AddSubgroup.mem_zmultiples_iff.mpr ⟨x.val,?_⟩
    rw [gen,fixed]
  have ord : addOrderOf (r n 1) = n := by
    refine (addOrderOf_eq_iff (NeZero.pos n)).mpr ⟨?_,fun j hj hj' => ?_⟩
    · rw [← natCast_zsmul,gen]
      exact Digit.ext (Int.emod_self.trans hz.symm)
    · rw [← natCast_zsmul,gen]
      intro h
      have he := (congrArg Digit.val h).trans hz
      change (j:ℤ) % n = 0 at he
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at he
      omega
  refine ⟨fun x y => ?_,(Nat.card_congr (toFin n)).trans (Nat.card_fin n),
    hz,neg_zero,fun x hx => ?_,⟨π,hπ,fun x => ⟨_,rep x⟩,ker⟩,fun k x => ?_,
    isAddCyclic_iff_exists_zmultiples_eq_top.mpr ⟨_,top⟩,top,ord,fun h => ?_,fun h => ?_⟩
  · rw [← hπ,map_add,rep,rep]
  · have hi := x.hi
    have he : -x = r n ((n:ℤ)-x.val) := by
      rw [show (n:ℤ)-x.val = -x.val + 1*n by ring, shift,← hπ,map_neg,rep]
    rw [he]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · rw [← hπ,← show k • x.val = k*x.val by simp,map_zsmul,rep]
  · exact Int.emod_eq_of_lt (by decide) (by omega)
  · have all (x : Digit n) : x = 0 := Digit.ext (by have := x.hi; have := x.lo; omega)
    exact ⟨all,all _,ord.trans h⟩

theorem reduce (n : ℕ) [NeZero n] : ∃ _ : AddCommGroup (Digit n), Data n := by
  let := direct n
  let π : ℤ →+ Digit n := { toFun := r n, map_zero' := rfl, map_add' := fun x y => addition x y }
  exact ⟨direct n, finish π (fun _ => rfl)⟩

def coset (x : Digit n) : Cosets n := QuotientAddGroup.mk' (multiples n) x.val

omit [NeZero n] in
lemma coset_eq (a b : ℤ) :
    (a : Cosets n) = b ↔ a % (n:ℤ) = b % (n:ℤ) := by
  rw [QuotientAddGroup.eq,Int.mem_zmultiples_iff,neg_add_eq_sub]
  exact Int.modEq_iff_dvd.symm

lemma repr (a : ℤ) : coset (r n a) = (a : Cosets n) :=
  (coset_eq _ _).mpr (Int.emod_emod _ _)

lemma bij : Function.Bijective (coset (n := n)) := by
  refine ⟨fun x y h => ?_,fun y => ?_⟩
  · have he := (coset_eq (n := n) x.val y.val).mp h
    rw [Int.emod_eq_of_lt x.lo x.hi,Int.emod_eq_of_lt y.lo y.hi] at he
    exact Digit.ext he
  · obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (multiples n) y
    exact ⟨r n a,repr _⟩

theorem transport (n : ℕ) [NeZero n] :
    ∃ _ : AddCommGroup (Digit n), Data n ∧
      ∃ ρ : Digit n ≃+ Cosets n, (∀ x, ρ x = (x.val : Cosets n)) ∧
        (∀ a : ℤ, ρ.symm (a : Cosets n) = r n a) ∧
        (∀ x y, ρ.symm (ρ x + ρ y) = r n (x.val+y.val)) := by
  let e : Digit n ≃ Cosets n := Equiv.ofBijective coset bij
  let := e.addCommGroup
  let ρ : Digit n ≃+ Cosets n := e.addEquiv
  have he (x : Digit n) : ρ x = (x.val : Cosets n) := rfl
  have hr (a : ℤ) : ρ.symm (a : Cosets n) = r n a := ρ.symm_apply_eq.mpr (repr a).symm
  let π : ℤ →+ Digit n := ρ.symm.toAddMonoidHom.comp (QuotientAddGroup.mk' (multiples n))
  refine ⟨e.addCommGroup,finish π hr,ρ,he,hr,?_⟩
  intro x y
  rw [he,he]
  exact hr (x.val+y.val)

end Arche.Lessons.Astra.ZooCyclicGroupsAndIntegers1.ResidueGroup
