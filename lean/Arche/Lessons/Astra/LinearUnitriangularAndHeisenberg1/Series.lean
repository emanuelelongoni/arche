import Arche.Lessons.Astra.LinearUnitriangularAndHeisenberg1.Shared

namespace Arche.Lessons.Astra.LinearUnitriangularAndHeisenberg1.Series
open Shared
open Matrix Subgroup
open scoped MatrixGroups commutatorElement
open Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Shared
open Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Powers
variable {F : Type*} [Field F] {n k m i j : ℕ}


lemma leading {x y : U F n} (hx : x ∈ level F n i) (hy : y ∈ level F n j) :
    Gap (i+j+1) (V ⁅x,y⁆ - 1 - ((V x-1)*(V y-1)-(V y-1)*(V x-1))) := by
  have h := (level_mem.mp hx).mul (level_mem.mp hy)
  have t := (level_mem.mp hy).mul (level_mem.mp hx)
  rw [Nat.add_comm j i] at t
  have e := (h.add t.neg).mul (unit (x⁻¹*y⁻¹))
  rw [← sub_eq_add_neg,show (V x-1)*(V y-1)-(V y-1)*(V x-1) = V x*V y - V y*V x by
    noncomm_ring,Matrix.mul_sub,Matrix.mul_one,Vmul,← Matrix.mul_assoc,Matrix.sub_mul,
    Matrix.sub_mul,Matrix.mul_assoc (V y),Vinv',Matrix.mul_one,Vinv'] at e
  rw [commutatorElement_def,Vmul,Vmul,Vmul,
    show (V x-1)*(V y-1)-(V y-1)*(V x-1) = V x*V y - V y*V x by noncomm_ring]
  exact e

lemma chain {a b c : Fin n} (h : a < b) (t : b < c) (x : F) :
    ⁅X h x,X t 1⁆ = X (h.trans t) x := by
  have eq : X h x * X t 1 = X (h.trans t) x * X t 1 * X h x := by
    apply extV
    simp only [Vmul]
    simp only [V,Xval,Matrix.add_mul,Matrix.mul_add,
      Matrix.one_mul,single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ (h.trans t).ne',
      single_mul_single_of_ne _ _ _ _ t.ne',mul_one,zero_mul]
    abel
  rw [commutatorElement_def,eq,mul_inv_cancel_right,mul_inv_cancel_right]

lemma comm_eq (F : Type*) [Field F] (n i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ⁅level F n i,level F n j⁆ = level F n (i+j) := by
  apply le_antisymm (comm F n i j)
  rw [generators F n (i+j) (by omega),closure_le]
  rintro _ ⟨a,b,h,l,c,rfl⟩
  let t : Fin n := ⟨a.val + i,by omega⟩
  have et : t.val = a.val + i := rfl
  have ha := Xlevel (show a < t by omega) (show a.val+i ≤ t.val by omega) c
  have hb := Xlevel (show t < b by omega) (show t.val+j ≤ b.val by omega) (1 : F)
  have e := commutator_mem_commutator ha hb
  rw [chain] at e
  exact e

lemma detect {x : U F n} (hm : 1 ≤ m) (le : m+2 ≤ n)
    (hx : x ∈ level F n m) (hn : x ∉ level F n (m+1)) :
    ∃ y : U F n, ⁅x,y⁆ ∉ level F n (m+2) := by
  rw [level_mem,Gap] at hn
  push Not at hn
  obtain ⟨a,b,hb,ne⟩ := hn
  have h : b.val = a.val + m := by
    by_contra e
    exact ne (level_mem.mp hx a b (by omega))
  have ab : a ≠ b := by omega
  have step {s t : Fin n} (l : s < t) (h1 : ⁅x,X l 1⁆ ∈ level F n (m+2))
      (u v : Fin n) (hv : v.val = u.val + m + 1) :
      ((V x - 1)*single s t 1 - single s t 1*(V x - 1) : M F n) u v = 0 := by
    have e := leading hx (show X l (1 : F) ∈ level F n 1 from unit _) u v (by omega)
    have z := level_mem.mp h1 u v (by omega)
    rw [Matrix.sub_apply,z,zero_sub,neg_eq_zero] at e
    have eq : V (X l (1 : F)) - 1 = single s t 1 := by rw [V,Xval,add_sub_cancel_left]
    rwa [eq] at e
  by_cases last : b.val+1 < n
  · let t : Fin n := ⟨b.val+1,last⟩
    have et : t.val = b.val+1 := rfl
    have l : b < t := by omega
    refine ⟨X l 1,fun he => ne ?_⟩
    have e := step l he a t (by omega)
    simpa [ab] using e
  · let s : Fin n := ⟨a.val-1,by omega⟩
    have es : s.val = a.val-1 := rfl
    have l : s < a := by omega
    refine ⟨X l 1,fun he => ne ?_⟩
    have e := step l he s b (by omega)
    rw [Matrix.sub_apply,sub_eq_zero]
    symm
    simpa [Ne.symm ab,sub_eq_zero] using e

lemma upper_eq (F : Type*) [Field F] (n k : ℕ) (hk : k < n) :
    upperCentralSeries (U F n) k = level F n (n-k) := by
  induction k with
  | zero => rw [upperCentralSeries_zero,Nat.sub_zero,last F le_rfl]
  | succ k ih =>
    specialize ih (by omega)
    ext x
    rw [mem_upperCentralSeries_succ_iff,ih]
    constructor
    · intro h
      have go (m : ℕ) (hm : m ≤ n-(k+1)) (pos : 1 ≤ m) : x ∈ level F n m := by
        induction m, pos using Nat.le_induction with
        | base => rw [first]; exact mem_top _
        | succ m pos prev =>
          by_contra ne
          obtain ⟨y,hy⟩ := detect pos (by omega) (prev (by omega)) ne
          exact hy (incl (by omega : m+2 ≤ n-k) (h y))
      exact go _ le_rfl (by omega)
    · intro h y
      have e := commutator_mem_commutator h (show y ∈ level F n 1 from unit _)
      rw [comm_eq F n _ _ (by omega) le_rfl,show n-(k+1)+1 = n-k by omega] at e
      exact e

lemma centre (F : Type*) [Field F] (n : ℕ) (h : 2 ≤ n) :
    center (U F n) = level F n (n-1) ∧
    ∀ x : U F n, x ∈ center (U F n) ↔
      ∃ c : F, V x = 1 + single (⟨0,by omega⟩ : Fin n) ⟨n-1,by omega⟩ c := by
  rw [← upperCentralSeries_one,upper_eq F n 1 (by omega)]
  refine ⟨rfl,fun x => ?_⟩
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨n-1,by omega⟩
  have ha : a.val = 0 := rfl
  have hb : b.val = n-1 := rfl
  constructor
  · intro hx
    refine ⟨(V x-1) a b,?_⟩
    rw [add_comm,← sub_eq_iff_eq_add]
    apply Matrix.ext
    intro i j
    by_cases e : i = a ∧ j = b
    · obtain ⟨rfl,rfl⟩ := e
      exact (single_apply_same _ _ _).symm
    rw [level_mem.mp hx i j (by omega)]
    exact (single_apply_of_ne _ _ _ _ _ (by omega)).symm
  · rintro ⟨c,e⟩
    rw [level_mem,e,add_sub_cancel_left]
    intro i j l
    exact single_apply_of_ne _ _ _ _ _ (by omega)

theorem certificate (F : Type*) [Field F] (n : ℕ) (hn : 1 ≤ n) :
    (∀ i ≥ 1, ∀ j ≥ 1, ⁅level F n i,level F n j⁆ = level F n (i+j)) ∧
    (∀ k ≥ 1, lowerCentralSeries (⊤ : Subgroup (U F n)) (k-1) = level F n k) ∧
    (∀ k < n, upperCentralSeries (U F n) k = level F n (n-k)) ∧
    (∀ k ≥ 1, k ≤ n → lowerCentralSeries (⊤ : Subgroup (U F n)) (k-1) =
      upperCentralSeries (U F n) (n-k)) ∧
    Group.IsNilpotent (U F n) ∧ Group.nilpotencyClass (U F n) = n-1 ∧
    _root_.commutator (U F n) = level F n 2 ∧
    (∀ h : 2 ≤ n, center (U F n) = level F n (n-1) ∧
      ∀ x : U F n, x ∈ center (U F n) ↔ ∃ c : F,
        V x = 1 + single (⟨0,by omega⟩ : Fin n) ⟨n-1,by omega⟩ c) := by
  have lo (k : ℕ) : lowerCentralSeries (⊤ : Subgroup (U F n)) k = level F n (k+1) := by
    induction k with
    | zero => rw [first]; rfl
    | succ k ih =>
      rw [lowerCentralSeries_succ,ih,← first F n,comm_eq F n _ _ (by omega) le_rfl]
  have ll (k : ℕ) (h : k ≥ 1) : lowerCentralSeries (⊤ : Subgroup (U F n)) (k-1) = level F n k := by
    rw [lo,Nat.sub_add_cancel h]
  have e : lowerCentralSeries (⊤ : Subgroup (U F n)) (n-1) = ⊥ := by
    rw [ll n hn,last F le_rfl]
  have nil : Group.IsNilpotent (U F n) := nilpotent_iff_lowerCentralSeries.mpr ⟨_,e⟩
  refine ⟨fun i hi j hj => comm_eq F n i j hi hj,ll,upper_eq F n,fun k hk le => ?_,nil,
    le_antisymm (lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp e) ?_,lo 1,centre F n⟩
  · rw [ll k hk,upper_eq F n _ (by omega),Nat.sub_sub_self le]
  · have b := (lowerCentralSeries_eq_bot_iff_nilpotencyClass_le (G := U F n)).mpr
      (le_refl (Group.nilpotencyClass (U F n)))
    rw [lo,top_test _ _ _ (by omega)] at b
    omega

end Arche.Lessons.Astra.LinearUnitriangularAndHeisenberg1.Series
