import Mathlib
import Arche.Lessons.Astra.ZooCyclicGroupsAndIntegers1.Integers

open AddSubgroup

namespace Arche.Lessons.Astra.ZooCyclicGroupsAndIntegers1.Lattice

variable {n d e : ℕ} [NeZero n]

def H (n d : ℕ) := zmultiples ((n/d : ℕ) : ZMod n)

lemma positive (h : d ∣ n) : 0 < d := Nat.pos_of_dvd_of_pos h (NeZero.pos n)

lemma small (h : d ∣ n) {i : ℕ} (hi : i < d) : i * (n/d) < n :=
  (Nat.mul_lt_mul_of_pos_right hi (positive (Nat.div_dvd_of_dvd h))).trans_eq
    (Nat.mul_div_cancel' h)

lemma order (h : d ∣ n) : addOrderOf ((n/d : ℕ) : ZMod n) = d := by
  rw [addOrderOf_eq_iff (positive h)]
  constructor
  · rw [nsmul_eq_mul,← Nat.cast_mul,Nat.mul_div_cancel' h,ZMod.natCast_self]
  · intro k hk hp
    rw [nsmul_eq_mul,← Nat.cast_mul,Ne,ZMod.natCast_eq_zero_iff]
    exact fun dv => (small h hk).not_ge (Nat.le_of_dvd
      (Nat.mul_pos hp (positive (Nat.div_dvd_of_dvd h))) dv)

lemma card (h : d ∣ n) : Nat.card (H n d) = d := by
  rw [H,Nat.card_zmultiples,order h]

lemma one (n : ℕ) : H n 1 = ⊥ := by
  apply le_bot_iff.mp
  rw [H,zmultiples_le,Nat.div_one,ZMod.natCast_self]
  exact zero_mem _

lemma multiple (n m j : ℕ) : ((m*j : ℕ) : ZMod n) ∈ zmultiples (m : ZMod n) := by
  rw [mul_comm,Nat.cast_mul,← nsmul_eq_mul]
  exact nsmul_mem (mem_zmultiples _) _

lemma killed (h : d ∣ n) (x : ZMod n) :
    (x ∈ H n d ↔ d • x = 0) ∧ (d • x = 0 ↔ n/d ∣ x.val) := by
  have eq : d • x = 0 ↔ n/d ∣ x.val := by
    have t : d • x = ((d * x.val : ℕ) : ZMod n) := by
      rw [Nat.cast_mul,ZMod.natCast_zmod_val,nsmul_eq_mul]
    rw [t,ZMod.natCast_eq_zero_iff]
    have e : d*(n/d) ∣ d*x.val ↔ n/d ∣ x.val := Nat.mul_dvd_mul_iff_left (positive h)
    rwa [Nat.mul_div_cancel' h] at e
  refine ⟨⟨?_,fun hx => ?_⟩,eq⟩
  · rintro ⟨k,rfl⟩
    have hz := (addOrderOf_eq_iff (positive h)).mp (order h)
    rw [smul_comm,hz.1,smul_zero]
  · obtain ⟨j,hj⟩ := eq.mp hx
    rw [← ZMod.natCast_zmod_val x,hj]
    exact multiple n _ _

def listed (n d : ℕ) (j : Fin d) : ZMod n := ↑(j.val * (n/d))

lemma list (h : d ∣ n) :
    Function.Injective (listed n d) ∧ Set.range (listed n d) = (H n d : Set (ZMod n)) ∧
    ∀ j : Fin d, (listed n d j).val = j.val * (n/d) := by
  have val (j : Fin d) : (listed n d j).val = j.val * (n/d) := by
    rw [listed,ZMod.val_natCast,Nat.mod_eq_of_lt (small h j.isLt)]
  refine ⟨fun i j eq => ?_,?_,val⟩
  · have e := congrArg ZMod.val eq
    rw [val,val] at e
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (positive (Nat.div_dvd_of_dvd h)) e)
  · ext x
    constructor
    · rintro ⟨j,rfl⟩
      rw [listed,mul_comm]
      exact multiple n _ _
    · intro hx
      obtain ⟨k,hk⟩ := (killed h x).2.mp ((killed h x).1.mp hx)
      have kd : k < d := by
        apply Nat.lt_of_mul_lt_mul_left (a := n/d)
        rw [← hk,Nat.div_mul_cancel h]
        exact x.val_lt
      exact ⟨⟨k,kd⟩,by rw [listed,show (⟨k,kd⟩ : Fin d).val = k by rfl,mul_comm,
        ← hk,ZMod.natCast_zmod_val]⟩

lemma le_iff (h : d ∣ n) (k : e ∣ n) : H n d ≤ H n e ↔ d ∣ e := by
  constructor
  · intro l
    simpa only [card h,card k] using card_dvd_of_le l
  · intro dv
    have q := (Nat.div_dvd_div_iff_left (NeZero.pos n) k h).mpr dv
    obtain ⟨j,hj⟩ := q
    rw [H,zmultiples_le,hj]
    exact multiple n _ _

lemma least (A : AddSubgroup (ZMod n)) : ∃ d, d ∣ n ∧ A = H n d := by
  classical
  by_cases ha : A = ⊥
  · exact ⟨1,one_dvd _,ha.trans (one n).symm⟩
  obtain ⟨x,hx,nx⟩ : ∃ x ∈ A, x ≠ 0 := by
    by_contra! h
    exact ha (le_bot_iff.mp fun y hy => h y hy)
  have ex : ∃ k : ℕ, 0 < k ∧ k < n ∧ (k : ZMod n) ∈ A :=
    ⟨x.val,Nat.pos_of_ne_zero (by simpa using nx),x.val_lt,by simpa using hx⟩
  let m := Nat.find ex
  obtain ⟨hp,lt,hm⟩ : 0 < m ∧ m < n ∧ (m : ZMod n) ∈ A := Nat.find_spec ex
  have div (k : ℕ) (hk : (k : ZMod n) ∈ A) : m ∣ k := by
    have hq := A.nsmul_mem hm (k / m)
    rw [nsmul_eq_mul,← Nat.cast_mul,mul_comm] at hq
    have hr := A.sub_mem hk hq
    have he : (k : ZMod n) - ↑(m*(k/m)) = ↑(k%m) := by
      rw [sub_eq_iff_eq_add',← Nat.cast_add,Nat.div_add_mod]
    rw [he] at hr
    apply Nat.dvd_of_mod_eq_zero
    by_contra nz
    have lo := Nat.mod_lt k hp
    exact Nat.find_min ex lo ⟨Nat.pos_of_ne_zero nz,lo.trans lt,hr⟩
  have dn := div n (by simp)
  refine ⟨n/m,Nat.div_dvd_of_dvd dn,?_⟩
  rw [H,Nat.div_div_self dn (NeZero.ne n)]
  refine le_antisymm ?_ (zmultiples_le.mpr hm)
  intro y hy
  obtain ⟨j,hj⟩ := div y.val (by simpa using hy)
  rw [← ZMod.natCast_zmod_val y,hj]
  exact multiple n _ _

def π (n : ℕ) := Int.castAddHom (ZMod n)

lemma onto (n : ℕ) : Function.Surjective (π n) := ZMod.intCast_surjective

lemma kernel (n : ℕ) : (π n).ker = zmultiples (n : ℤ) := by
  ext a
  rw [AddMonoidHom.mem_ker,Int.mem_zmultiples_iff]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd a n

lemma image (n m : ℕ) : (zmultiples (m : ℤ)).map (π n) = zmultiples (m : ZMod n) := by
  have h : π n m = (m : ZMod n) := by simp [π]
  rw [← h]
  ext x
  constructor
  · rintro ⟨_,⟨k,rfl⟩,rfl⟩
    exact ⟨k,(map_zsmul (π n) _ _).symm⟩
  · rintro ⟨k,rfl⟩
    exact ⟨_,⟨k,rfl⟩,map_zsmul (π n) _ _⟩

omit [NeZero n] in
lemma preimage (h : d ∣ n) :
    (H n d).comap (π n) = zmultiples ((n/d : ℕ) : ℤ) := by
  rw [H,← image,comap_map_eq_self]
  rw [kernel,Integers.inclusion]
  exact Nat.div_dvd_of_dvd h

lemma pull (A : AddSubgroup (ZMod n)) : ∃ d, d ∣ n ∧ A = H n d := by
  obtain ⟨m,hm,_⟩ := Integers.classify (A.comap (π n))
  have le : (π n).ker ≤ A.comap (π n) := by
    intro x hx
    rw [mem_comap,(AddMonoidHom.mem_ker.mp hx)]
    exact zero_mem A
  rw [hm,kernel,Integers.inclusion] at le
  refine ⟨n/m,Nat.div_dvd_of_dvd le,?_⟩
  rw [H,Nat.div_div_self le (NeZero.ne n),← image,← hm,map_comap_eq_self_of_surjective (onto n)]

lemma le_pull (h : d ∣ n) (k : e ∣ n) : H n d ≤ H n e ↔ d ∣ e := by
  have corr : H n d ≤ H n e ↔ (H n d).comap (π n) ≤ (H n e).comap (π n) := by
    constructor
    · exact fun l => comap_mono l
    · intro l
      have b := map_mono (f := π n) l
      rwa [map_comap_eq_self_of_surjective (onto n),map_comap_eq_self_of_surjective (onto n)] at b
  rw [corr,preimage h,preimage k,Integers.inclusion,Nat.div_dvd_div_iff_left (NeZero.pos n) k h]

def LatticeResult (n : ℕ) : Prop :=
  (∀ A : AddSubgroup (ZMod n), ∃! d : ℕ, d ∣ n ∧ A = H n d) ∧
  (∀ d : ℕ, d ∣ n ↔ ∃! A : AddSubgroup (ZMod n), Nat.card A = d) ∧
  (∀ A : AddSubgroup (ZMod n), Nat.card A ∣ n) ∧
  Nat.card (AddSubgroup (ZMod n)) = n.divisors.card ∧
  ∀ d e, d ∣ n → e ∣ n → (H n d ≤ H n e ↔ d ∣ e)

lemma package (ex : ∀ A : AddSubgroup (ZMod n), ∃ d, d ∣ n ∧ A = H n d)
    (incl : ∀ {d e}, d ∣ n → e ∣ n → (H n d ≤ H n e ↔ d ∣ e)) : LatticeResult n := by
  have inj {d e : ℕ} (hd : d ∣ n) (he : e ∣ n) (eq : H n d = H n e) : d = e :=
    Nat.dvd_antisymm ((incl hd he).mp eq.le) ((incl he hd).mp eq.ge)
  have dv (A : AddSubgroup (ZMod n)) : Nat.card A ∣ n ∧ A = H n (Nat.card A) := by
    obtain ⟨d,hd,rfl⟩ := ex A
    rw [card hd]
    exact ⟨hd,rfl⟩
  refine ⟨fun A => ?_, fun d => ?_,fun A => (dv A).1,?_,fun d e => incl⟩
  · obtain ⟨d,hd,rfl⟩ := ex A
    exact ⟨d,⟨hd,rfl⟩,fun e he => inj he.1 hd he.2.symm⟩
  · constructor
    · intro hd
      exact ⟨H n d,card hd,fun A ha => (dv A).2.trans (by rw [ha])⟩
    · rintro ⟨A,rfl,_⟩
      exact (dv A).1
  · let f : n.divisors → AddSubgroup (ZMod n) := fun d => H n d.val
    have bij : Function.Bijective f := by
      refine ⟨fun a b h => Subtype.ext (inj (Nat.mem_divisors.mp a.property).1
        (Nat.mem_divisors.mp b.property).1 h),fun A => ?_⟩
      obtain ⟨d,hd,rfl⟩ := ex A
      exact ⟨⟨d,Nat.mem_divisors.mpr ⟨hd,NeZero.ne n⟩⟩,rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_eq_fintype_card,Fintype.card_coe]

theorem least_positive (n : ℕ) [NeZero n] :
    H n 1 = ⊥ ∧ (∀ d, d ∣ n →
      addOrderOf ((n/d : ℕ) : ZMod n) = d ∧ Nat.card (H n d) = d ∧
      Function.Injective (listed n d) ∧ Set.range (listed n d) = (H n d : Set (ZMod n)) ∧
      ∀ j : Fin d, (listed n d j).val = j.val * (n/d)) ∧
    LatticeResult n ∧ ∀ d, d ∣ n → ∀ x : ZMod n, x ∈ H n d ↔ d • x = 0 :=
  ⟨one n,fun _ h => ⟨order h,card h,list h⟩,package least le_iff,fun _ h x => (killed h x).1⟩

theorem pull_back (n : ℕ) [NeZero n] :
    (∀ d, d ∣ n → Nat.card (H n d) = d) ∧ LatticeResult n :=
  ⟨fun _ h => card h,package pull le_pull⟩

end Arche.Lessons.Astra.ZooCyclicGroupsAndIntegers1.Lattice
