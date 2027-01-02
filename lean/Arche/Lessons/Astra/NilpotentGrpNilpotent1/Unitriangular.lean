import Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Powers

namespace Arche.Lessons.Astra.NilpotentGrpNilpotent1.Unitriangular
open Matrix Subgroup Arche.Lessons.Astra.NilpotentPGroupsNilpotent1 Shared Powers
open scoped commutatorElement

variable {n : ℕ}

def adjacent (n : ℕ) : Set (U ℤ n) :=
  {g | ∃ (i j : Fin n) (h : i < j), j.val = i.val + 1 ∧ g = X h 1}

private theorem chain {i j : Fin n} (h : i < j) : X h 1 ∈ Subgroup.closure (adjacent n) := by
  by_cases e : j.val = i.val + 1
  · exact Subgroup.subset_closure ⟨i,j,h,e,rfl⟩
  let k : Fin n := ⟨j.val-1,by omega⟩
  have hk : k.val = j.val - 1 := rfl
  have ik : i < k := by omega
  have kj : k < j := by omega
  have a := (Subgroup.closure (adjacent n)).inv_mem (chain ik)
  have b := (Subgroup.closure (adjacent n)).inv_mem
    (show X kj 1 ∈ Subgroup.closure (adjacent n) from Subgroup.subset_closure ⟨k,j,kj,by omega,rfl⟩)
  rw [← mul_one (1 : ℤ), ← Xcomm ik kj, commutatorElement_def]
  exact mul_mem (mul_mem (mul_mem a b) (inv_mem a)) (inv_mem b)
termination_by j.val
decreasing_by omega

private theorem add {i j : Fin n} (h : i < j) (c d : ℤ) :
    X h c * X h d = X h (c + d) :=
  extV (transvection_mul_transvection_same i j h.ne c d)

theorem integerPower {i j : Fin n} (h : i < j) (c : ℤ) : X h (1 : ℤ) ^ c = X h c := by
  induction c using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    apply extV
    change (1 : M ℤ n) = transvection i j 0
    simp
  | succ m ih => rw [_root_.zpow_add,zpow_one,ih,add]
  | pred m ih =>
    apply mul_right_cancel (b := X h 1)
    rw [add,sub_add_cancel,← ih, _root_.zpow_sub,zpow_one,inv_mul_cancel_right]

private def support (g : U ℤ n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => V g p.1 p.2 ≠ (1 : M ℤ n) p.1 p.2

private theorem memSupport (g : U ℤ n) (i j : Fin n) :
    (i,j) ∈ support g ↔ V g i j ≠ (1 : M ℤ n) i j := by simp [support]

/-- Choose the lowest row still needing work. All subsequent rows already
coincide with the identity, so one left transvection clears a single entry. -/
private theorem clear (g : U ℤ n) (s : (support g).Nonempty) :
    ∃ x ∈ Subgroup.closure (adjacent n), support (x*g) ⊂ support g := by
  obtain ⟨⟨i,j⟩,hij,lo⟩ := Finset.exists_max_image (support g) Prod.fst s
  have lt : i < j := by
    by_contra! le
    exact (memSupport _ _ _).mp hij (sub_eq_zero.mp ((unit g) i j (by omega)))
  have row (l : Fin n) : V g j l = (1 : M ℤ n) j l := by
    by_contra ne
    exact lt.not_ge (lo (j,l) ((memSupport _ _ _).mpr ne))
  let x := X lt (-V g i j)
  have diag (l : Fin n) : V (x*g) i l = V g i l + (-V g i j) * (1 : M ℤ n) j l := by
    change (transvection i j (-V g i j) * V g) i l = _
    rw [transvection_mul_apply_same,row]
  refine ⟨x,by unfold x; rw [← integerPower]; exact zpow_mem (chain lt) _,?_,?_⟩
  · rintro ⟨k,l⟩ h
    rw [memSupport] at h ⊢
    by_cases eq : k = i
    · subst k
      rw [diag] at h
      by_cases e : j = l
      · subst l; simp [lt.ne] at h
      · simpa [Matrix.one_apply,e] using h
    · change (transvection i j (-V g i j) * V g) k l ≠ _ at h
      rwa [transvection_mul_apply_of_ne _ _ _ _ eq] at h
  · intro le
    have ne := (memSupport _ _ _).mp (le hij)
    rw [diag] at ne
    simp [lt.ne] at ne

theorem generation (n : ℕ) : Subgroup.closure (adjacent n) = ⊤ := by
  refine eq_top_iff.mpr (fun g _ => ?_)
  induction g using WellFounded.induction (measure (fun g : U ℤ n => (support g).card)).wf with
  | h g ih =>
    by_cases h : (support g).Nonempty
    · obtain ⟨x,hx,hsub⟩ := clear g h
      exact (mul_mem_cancel_left hx).mp (ih (x*g) (Finset.card_lt_card hsub) (mem_top _))
    · have ge : g = 1 := extV (Matrix.ext fun i j => by
        by_contra ne
        exact h ⟨(i,j),(memSupport _ _ _).mpr ne⟩)
      rw [ge]; exact one_mem _

/-- On the first possible superdiagonal all cross terms disappear. -/
private theorem leading (g : U ℤ n) {k : ℕ} (hg : g ∈ level ℤ n (k+1))
    (i j : Fin n) (e : j.val = i.val + (k+1)) (m : ℕ) :
    V (g^m) i j = (m : ℤ) * V g i j := by
  induction m with
  | zero => simp [show i ≠ j by omega]
  | succ m ih =>
    rw [pow_succ,entry (pow_mem hg m) hg i j e,ih,Nat.cast_succ,add_mul,one_mul]

theorem noTorsion (g : U ℤ n) {m : ℕ} (hm : m ≠ 0) (p : g^m = 1) : g = 1 := by
  have deep (k : ℕ) : g ∈ level ℤ n (k+1) := by
    induction k with
    | zero => exact unit g
    | succ k ih =>
      rw [level_mem]
      intro i j h
      by_cases e : j.val < i.val + (k+1)
      · exact level_mem.mp ih _ _ e
      have ne : i ≠ j := by omega
      have t := leading g ih i j (by omega) m
      rw [p,Vone,Matrix.one_apply_ne ne] at t
      have z := (mul_eq_zero.mp t.symm).resolve_left (by exact_mod_cast hm)
      simp [z,ne]
  have h := deep n
  rw [last ℤ (by omega),mem_bot] at h
  exact h

theorem certificate (n : ℕ) (hn : 1 ≤ n) :
    IsMulTorsionFree (U ℤ n) ∧ Group.IsNilpotent (U ℤ n) ∧ Group.nilpotencyClass (U ℤ n) = n-1 ∧
    Subgroup.closure (adjacent n) = ⊤ := by
  obtain ⟨nil,cl⟩ := (powers ℤ n hn).2.2.2.2.2
  refine ⟨⟨?_⟩,nil,cl,generation n⟩
  intro m hm a b hab eq
  apply mul_inv_eq_one.mp
  exact noTorsion _ hm (by rw [hab.inv_right.mul_pow,inv_pow,eq,mul_inv_cancel])

end Arche.Lessons.Astra.NilpotentGrpNilpotent1.Unitriangular
