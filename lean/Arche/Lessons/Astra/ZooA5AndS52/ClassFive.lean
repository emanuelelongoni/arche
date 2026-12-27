import Arche.Lessons.Astra.ZooA5AndS51.Symmetric

namespace Arche.Lessons.Astra.ZooA5AndS52.ClassFive

open Equiv.Perm Arche.Lessons.Astra.ZooA5AndS51.Symmetric

def rep : Fin 7 → S := ![1,t,d,r,z,q,x]
def kind : Fin 7 → Multiset ℕ := ![0,{2},{2,2},{3},{3,2},{4},{5}]
def central : Fin 7 → ℕ := ![120,12,8,6,6,4,5]
def sizes : Fin 7 → ℕ := ![1,10,15,20,20,30,24]

lemma cardS : Nat.card S = 120 := by rw [Nat.card_perm,Nat.card_fin]; decide

/-- Each imported size lemma checks an explicit list by the relabelling equation
g * a * g⁻¹ = a alone, without counting elements of any cycle type. -/
lemma stabilizers (i : Fin 7) : Nat.card (C (rep i)) = central i := by
  fin_cases i
  · change Nat.card (C 1) = 120
    rw [show C 1 = ⊤ by ext; simp [C,Subgroup.mem_centralizer_singleton_iff],
      Subgroup.card_top,cardS]
  · exact size_t
  · exact size_d
  · exact size_r
  · exact size_z
  · exact size_q
  · exact size_x

lemma orbit (g : S) : Nat.card (conjugatesOf g) * Nat.card (C g) = 120 := by
  rw [Nat.card_coe_set_eq,← Subgroup.index_centralizer_eq_ncard]
  exact (C g).index_mul_card.trans cardS

lemma classes (i : Fin 7) : Nat.card (conjugatesOf (rep i)) = sizes i := by
  have e := orbit (rep i)
  rw [stabilizers] at e
  have good : ∀ i, 0 < central i ∧ sizes i * central i = 120 := by decide
  exact Nat.eq_of_mul_eq_mul_right (good i).1 (e.trans (good i).2.symm)

lemma cycle (i : Fin 7) : (rep i).cycleType = kind i := by
  fin_cases i <;> decide +kernel

lemma preserve {a b : S} (h : IsConj a b) : a.cycleType = b.cycleType := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp h
  rw [cycleType_conj]

lemma distinct : Function.Injective kind := by
  exact show ∀ i j, kind i = kind j → i = j by decide +kernel

def forget (u : Σ i, ↥(conjugatesOf (rep i))) : S := u.2.val

lemma partition : Function.Bijective forget := by
  rw [Nat.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    change a.val = b.val at h
    have hi : kind i = a.val.cycleType := (cycle i).symm.trans (preserve a.property)
    have hj : kind j = b.val.cycleType := (cycle j).symm.trans (preserve b.property)
    obtain rfl := distinct (hi.trans ((congrArg Equiv.Perm.cycleType h).trans hj.symm))
    obtain rfl := Subtype.ext h
    rfl
  · rw [Nat.card_sigma,cardS]
    simp_rw [classes]
    decide +kernel

lemma covers (g : S) : ∃ i, IsConj (rep i) g := by
  obtain ⟨⟨i,a⟩,rfl⟩ := partition.surjective g
  exact ⟨i,a.property⟩

lemma row_iff (i : Fin 7) (g : S) : IsConj (rep i) g ↔ g.cycleType = kind i := by
  refine ⟨fun h => (preserve h).symm.trans (cycle i),fun h => ?_⟩
  obtain ⟨j,hj⟩ := covers g
  obtain rfl := distinct ((cycle j).symm.trans ((preserve hj).trans h))
  exact hj

theorem certificate :
    (∀ g : S, ∃! i, g.cycleType = kind i) ∧
    (∀ a b : S, IsConj a b ↔ a.cycleType = b.cycleType) ∧
    (∀ i, (rep i).cycleType = kind i ∧
      {g : S | g.cycleType = kind i} = conjugatesOf (rep i) ∧
      Nat.card {g : S // g.cycleType = kind i} = sizes i ∧
      ∀ g : S, g.cycleType = kind i →
        Nat.card (C g) = central i ∧ Nat.card (conjugatesOf g) = sizes i) := by
  refine ⟨fun g => ?_,fun a b => ⟨preserve,fun h => ?_⟩,fun i => ?_⟩
  · obtain ⟨i,hi⟩ := covers g
    have e := (row_iff i g).mp hi
    exact ⟨i,e,fun j hj => distinct (hj.symm.trans e)⟩
  · obtain ⟨i,hi⟩ := covers a
    exact hi.symm.trans ((row_iff i b).mpr (h.symm.trans ((row_iff i a).mp hi)))
  · have eq : {g : S | g.cycleType = kind i} = conjugatesOf (rep i) :=
      Set.ext fun g => (row_iff i g).symm
    refine ⟨cycle i,eq,?_,fun g hg => ?_⟩
    · change Nat.card ↥{g : S | g.cycleType = kind i} = _
      rw [eq,classes]
    · have e := ((row_iff i g).mpr hg).conjugatesOf_eq
      rw [← e,classes]
      refine ⟨?_,rfl⟩
      have h := orbit g
      rw [← e,classes] at h
      have good : ∀ i, 0 < sizes i ∧ sizes i * central i = 120 := by decide
      exact Nat.eq_of_mul_eq_mul_left (good i).1 (h.trans (good i).2.symm)

end Arche.Lessons.Astra.ZooA5AndS52.ClassFive
