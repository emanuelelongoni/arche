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
        Nat.card_eq_fintype_card,ZMod.card,ite_eq_right he]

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

omit [NeZero n] in
lemma os (x : DihedralGroup n) :
    (conjugatesOf x).ncard * (↑(centralizer ({x} : Set (DihedralGroup n))) :
      Set (DihedralGroup n)).ncard = 2*n := by
  rw [← index_centralizer_eq_ncard,← Nat.card_coe_set_eq,← DihedralGroup.nat_card]
  exact index_mul_card _

lemma count (hc : ∀ x : DihedralGroup n, conjugatesOf x = orbit x) :
    Nat.card (ConjClasses (DihedralGroup n)) = n/2 + 1 + (if Even n then 2 else 1) := by
  have hn := NeZero.ne n
  let d := if Even n then 2 else 1
  let f : Fin (n/2+1) ⊕ Fin d → ConjClasses (DihedralGroup n) :=
    Sum.elim (fun i => ConjClasses.mk (r ↑i.val)) (fun i => ConjClasses.mk (sr ↑i.val))
  have eq (x y : DihedralGroup n) : ConjClasses.mk x = ConjClasses.mk y ↔ y ∈ orbit x := by
    rw [ConjClasses.mk_eq_mk_iff_isConj,← hc]; rfl
  have ld : d ≤ n := by unfold d; split <;> simp_all only [even_iff_two_dvd] <;> omega
  have inj : Function.Injective f := by
    rintro (i|i) (j|j) e <;> simp only [f,Sum.elim_inl,Sum.elim_inr,eq,orbit,
      Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_ofPred_eq] at e
    · have vi : (i.val : ZMod n).val = i.val := ZMod.val_natCast_of_lt (by omega)
      have vj : (j.val : ZMod n).val = j.val := ZMod.val_natCast_of_lt (by omega)
      apply congrArg Sum.inl
      apply Fin.ext
      rcases e with h|h
      · have := congrArg ZMod.val (r.inj h);omega
      · have := congrArg ZMod.val (r.inj h)
        rw [ZMod.neg_val,vi,vj] at this
        split at this
        · rename_i h0
          rw [h0,ZMod.val_zero] at vi
          omega
        · omega
    · simp at e
    · simp at e
    · obtain ⟨k,h,t⟩ := e
      rw [← sr.inj h,ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at t
      apply congrArg Sum.inr
      apply Fin.ext
      unfold d at *
      split at * <;> grind
  have sur : Function.Surjective f := by
    intro c
    obtain ⟨x,rfl⟩ := ConjClasses.exists_rep c
    cases x with
    | r i =>
      have hi := ZMod.val_lt i
      by_cases h : i.val ≤ n/2
      · exact ⟨.inl ⟨i.val,by omega⟩,by simp [f]⟩
      · have nz : NeZero i := ⟨fun e => by simp [e] at h⟩
        have l := ZMod.val_neg_of_ne_zero i
        refine ⟨.inl ⟨(-i).val,by omega⟩,?_⟩
        simp only [f,Sum.elim_inl,eq,orbit,ZMod.natCast_zmod_val,neg_neg]
        exact Or.inr rfl
    | sr i =>
      by_cases he : Even n
      · refine ⟨.inr ⟨i.val%2,by simp [d,he]; omega⟩,?_⟩
        simp only [f,Sum.elim_inr,eq,orbit,Set.mem_ofPred_eq]
        exact ⟨i,rfl,by rw [ZMod.val_natCast_of_lt (by have := ZMod.val_lt i;omega)];simp⟩
      · refine ⟨.inr ⟨0,by simp [d,he]⟩,?_⟩
        exact (eq _ _).mpr ⟨i,rfl,fun e => (he e).elim⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩),Nat.card_sum,Nat.card_fin,Nat.card_fin]

omit [NeZero n] in
lemma exponent_test (k : ℤ) : -(k : ZMod n) = k ↔ (n : ℤ) ∣ 2*k := by
  rw [neg_eq_iff_add_eq_zero,← two_mul,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_mul,
    Int.cast_ofNat]

lemma rotations : Set.range (r (n := n)) = (zpowers (r (1 : ZMod n)) : Set (DihedralGroup n)) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,by dsimp only; rw [r_one_zpow,Int.cast_natCast,ZMod.natCast_zmod_val]⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k,(r_one_zpow k).symm⟩

def Result (m : ℕ) [NeZero m] : Prop :=
  (∀ k : ℤ, -(k : ZMod m) = k ↔ (m : ℤ) ∣ 2*k) ∧
  Set.range (r (n := m)) = (zpowers (r (1 : ZMod m)) : Set (DihedralGroup m)) ∧
  (∀ x : DihedralGroup m, conjugatesOf x = orbit x ∧ (conjugatesOf x).ncard = size x ∧
    (centralizer ({x} : Set (DihedralGroup m)) : Set (DihedralGroup m)) = stabil x) ∧
  (Odd m → Nat.card (ConjClasses (DihedralGroup m)) = (m+3)/2 ∧
    2*m = 1 + ((m-1)/2)*2 + m) ∧
  (Even m → Nat.card (ConjClasses (DihedralGroup m)) = (m+6)/2 ∧
    2*m = 1 + 1 + (m/2-1)*2 + m/2 + m/2) ∧
  (m ≤ 2 → (∀ x y : DihedralGroup m, x*y = y*x) ∧ ∀ x : DihedralGroup m, conjugatesOf x = {x})

lemma conclude (hc : ∀ x : DihedralGroup n, conjugatesOf x = orbit x)
    (hz : ∀ x : DihedralGroup n, (centralizer ({x} : Set (DihedralGroup n)) :
      Set (DihedralGroup n)) = stabil x) : Result n := by
  refine ⟨exponent_test,rotations,fun x => ⟨hc x,by rw [hc,orbit_card],hz x⟩,?_,?_,?_⟩
  · intro ho
    rw [count hc,ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
    obtain ⟨m,hm⟩ := ho
    omega
  · intro he
    rw [count hc,ite_eq_left he]
    obtain ⟨m,hm⟩ := he
    have := NeZero.ne n
    omega
  · intro h
    refine ⟨small h,fun x => Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr mem_conjugatesOf_self)⟩
    intro y hy
    obtain ⟨g,rfl⟩ := isConj_iff.mp hy
    rw [small h g x,mul_inv_cancel_right]
    exact rfl

theorem centralisers_first : Result n := by
  have hz (x : DihedralGroup n) : (centralizer ({x} : Set (DihedralGroup n)) :
      Set (DihedralGroup n)) = stabil x := Set.ext (commute_forms x)
  refine conclude (fun x => Eq.symm (Set.eq_of_subset_of_ncard_le (lower_orbit x) ?_)) hz
  have h := os x
  rw [hz] at h
  have pos : 0 < (stabil x).ncard := Nat.pos_of_ne_zero (fun e => by
    rw [e,mul_zero] at h; have := NeZero.ne n;omega)
  rw [orbit_card]
  exact (Nat.mul_right_cancel pos (h.trans (stabil_card x).symm)).le

theorem conjugates_first : Result n := by
  refine conclude direct_orbit (fun x => Eq.symm (Set.eq_of_subset_of_ncard_le
    (fun y h => (commute_forms x y).mpr h) ?_))
  have h := os x
  rw [direct_orbit,orbit_card] at h
  have pos : 0 < size x := Nat.pos_of_ne_zero (fun e => by
    rw [e,zero_mul] at h; have := NeZero.ne n;omega)
  exact (Nat.mul_left_cancel pos (h.trans (stabil_card x).symm)).le

end Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Classes
