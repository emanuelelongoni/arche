import Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Shared
import Arche.Lessons.Astra.ZooDihedralGroups1.Geometry

namespace Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Classes
open Shared DihedralGroup Subgroup
variable {n : ℕ} [NeZero n]

def orbit : DihedralGroup n → Set (DihedralGroup n)
  | r i => {r i,r (-i)}
  | sr i => {x | ∃ j : ZMod n, x = sr j ∧ (Even n → j.val % 2 = i.val % 2)}

def stabil : DihedralGroup n → Set (DihedralGroup n)
  | r i => if -i = i then Set.univ else Set.range r
  | sr i => if Even n then {r 0,r ↑(n/2 : ℕ),sr i,sr (i+(↑(n/2 : ℕ) : ZMod n))} else {r 0,sr i}

def size : DihedralGroup n → ℕ
  | r i => if -i = i then 1 else 2
  | sr _ => if Even n then n/2 else n

lemma covers (k j : ZMod n) :
    (∃ i : ZMod n, k - 2*i = j) ↔ (Even n → j.val % 2 = k.val % 2) := by
  constructor
  · rintro ⟨i,rfl⟩ he
    let f := ZMod.castHom (even_iff_two_dvd.mp he) (ZMod 2)
    have val (x : ZMod n) : f x = ↑x.val := by
      rw [← map_natCast f,ZMod.natCast_zmod_val]
    have h : f (k - 2*i) = f k := by
      rw [map_sub,map_mul,map_ofNat,show (2:ZMod 2) = 0 by decide,zero_mul,sub_zero]
    rw [val,val] at h
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h
  · intro h
    by_cases he : Even n
    · specialize h he
      refine ⟨(↑(k.val/2 : ℕ) - ↑(j.val/2 : ℕ)),?_⟩
      have e : k.val + 2*(j.val/2) = j.val + 2*(k.val/2) := by omega
      have t := congrArg (fun u : ℕ => (u : ZMod n)) e
      push_cast at t
      rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at t
      linear_combination t
    · have hodd := Nat.not_even_iff_odd.mp he
      have e : 2*(n/2)+1 = n := by obtain ⟨m,hm⟩ := hodd; omega
      have t := congrArg (fun u : ℕ => (u : ZMod n)) e
      push_cast at t
      rw [ZMod.natCast_self] at t
      refine ⟨↑(n/2 : ℕ) * (j-k),?_⟩
      linear_combination (k-j)*t

lemma orbit_card (x : DihedralGroup n) : (orbit x).ncard = size x := by
  cases x with
  | r i =>
    simp only [orbit,size]
    split
    · rename_i h; simp [h]
    · rename_i h
      exact Set.ncard_eq_two.mpr ⟨_,_,fun e => h (r.inj e.symm),rfl⟩
  | sr i =>
    simp only [orbit,size]
    by_cases he : Even n
    · simp only [he,true_implies,ite_true]
      exact Arche.Lessons.Astra.ZooDihedralGroups1.Geometry.half_count he _ (by omega)
    · have eq : orbit (sr i) = Set.range sr := by ext x; simp [orbit,he,eq_comm]
      rw [← orbit.eq_2,eq,← Nat.card_coe_set_eq,← Nat.card_congr (Equiv.ofInjective (sr (n := n)) (fun _ _ => sr.inj)),
        Nat.card_eq_fintype_card,ZMod.card,if_neg he]

lemma stabil_card (x : DihedralGroup n) :
    size x * (stabil x).ncard = 2*n := by
  cases x with
  | r i =>
    simp only [size,stabil]
    split
    · rw [one_mul,Set.ncard_univ,DihedralGroup.nat_card]
    · rw [← Nat.card_coe_set_eq,← Nat.card_congr (Equiv.ofInjective (r (n := n)) (fun _ _ => r.inj)),
        Nat.card_eq_fintype_card,ZMod.card]
  | sr i =>
    simp only [size,stabil]
    split
    · rename_i he
      have hn := NeZero.ne n
      obtain ⟨m,hm⟩ := he
      have h : (↑(n/2 : ℕ) : ZMod n) ≠ 0 := by
        intro e
        have := congrArg ZMod.val e
        rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at this
        omega
      have c : ({r 0,r ↑(n/2 : ℕ),sr i,sr (i+(↑(n/2 : ℕ) : ZMod n))} : Set (DihedralGroup n)).ncard = 4 :=
        Set.ncard_eq_four.mpr ⟨_,_,_,_,fun e => h (r.inj e.symm),by nofun,by nofun,by nofun,by nofun,
          by simp [h],rfl⟩
      rw [c]; omega
    · have c : ({r 0,sr i} : Set (DihedralGroup n)).ncard = 2 :=
        Set.ncard_eq_two.mpr ⟨_,_,by nofun,rfl⟩
      rw [c,mul_comm]

lemma lower_orbit (x : DihedralGroup n) : orbit x ⊆ conjugatesOf x := by
  cases x with
  | r k =>
    rintro y (h|h)
    · rw [h]; exact mem_conjugatesOf_self
    · change y = r (-k) at h
      rw [h]
      exact isConj_iff.mpr ⟨sr 0,by simp⟩
  | sr k =>
    rintro y ⟨j,rfl,h⟩
    obtain ⟨i,rfl⟩ := (covers k j).mpr h
    exact isConj_iff.mpr ⟨r i,by simp only [r_mul_sr,inv_r,sr_mul_r,sr.injEq];ring⟩

lemma direct_orbit (x : DihedralGroup n) : conjugatesOf x = orbit x := by
  refine Set.Subset.antisymm ?_ (lower_orbit x)
  intro y hy
  obtain ⟨g,rfl⟩ := isConj_iff.mp hy
  cases x with
  | r k =>
    cases g with
    | r i => exact Or.inl (by simp)
    | sr i => right; change _ = r (-k); simp
  | sr k =>
    cases g with
    | r i => exact ⟨k-2*i,by simp only [r_mul_sr,inv_r,sr_mul_r,sr.injEq];ring,
        (covers _ _).mp ⟨i,rfl⟩⟩
    | sr i => exact ⟨2*i-k,by simp only [sr_mul_sr,inv_sr,r_mul_sr,sr.injEq];ring,
        (covers _ _).mp ⟨k-i,by ring⟩⟩

lemma commute_forms (x y : DihedralGroup n) :
    y ∈ centralizer ({x} : Set (DihedralGroup n)) ↔ y ∈ stabil x := by
  rw [mem_centralizer_singleton_iff,commute_iff_eq]
  cases x with
  | r k =>
    cases y with
    | r i => simp [stabil,add_comm,Set.mem_range]
    | sr i => rw [eq_comm,rot_test]; simp [stabil]
  | sr k =>
    cases y with
    | r i => rw [rot_test,twice]; simp only [stabil];split <;> rename_i he <;> simp [he,-r_zero]
    | sr i =>
      rw [sr_mul_sr,sr_mul_sr,r.injEq,← neg_sub,twice]
      simp only [stabil,sub_eq_iff_eq_add]
      split <;> rename_i he <;> simp [he,add_comm,-r_zero]

lemma os (x : DihedralGroup n) :
    (conjugatesOf x).ncard * (↑(centralizer ({x} : Set (DihedralGroup n))) :
      Set (DihedralGroup n)).ncard = 2*n := by
  rw [← index_centralizer_eq_ncard,← Nat.card_coe_set_eq,← DihedralGroup.nat_card]
  exact index_mul_card _

end Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Classes
