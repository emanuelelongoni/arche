import Mathlib

namespace Arche.Lessons.Astra.PgroupsCyclicMaximalSubgroup1.Square

/-- Cancel the single factor 2 from the factor which is 2 modulo 4. -/
lemma factor (k : ℕ) {x y : ℤ} (h : (2:ℤ)^(k+1) ∣ x*y) (hx : x % 4 = 2) :
    (2:ℤ)^k ∣ y := by
  obtain ⟨a,rfl⟩ : ∃ a : ℤ, x = 2*a := by exact ⟨x/2, by omega⟩
  rw [pow_succ', mul_assoc] at h
  obtain ⟨q,hq⟩ := h
  have d : (2:ℤ)^k ∣ a*y := ⟨q,mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0) (by rwa [← mul_assoc 2 ((2:ℤ)^k)])⟩
  exact Int.prime_two.pow_dvd_of_dvd_mul_left k (by omega) d

lemma alternatives (k : ℕ) (r : ℤ) (h : (2:ℤ)^(k+1) ∣ (r-1)*(r+1)) :
    (2:ℤ)^k ∣ r-1 ∨ (2:ℤ)^k ∣ r+1 := by
  have two := (dvd_pow_self (2:ℤ) (Nat.succ_ne_zero k)).trans h
  have pair : (r-1)%4 = 2 ∨ (r+1)%4 = 2 := by
    rcases Int.prime_two.dvd_or_dvd two with h1|h1 <;> omega
  rcases pair with a|b
  · exact Or.inr (factor k h a)
  · exact Or.inl (factor k (mul_comm (r-1) (r+1) ▸ h) b)

/-- A multiple of the half-modulus has just two possible residues. -/
lemma lift (k : ℕ) {x : ℤ} (h : (2:ℤ)^k ∣ x) :
    (x : ZMod (2^(k+1))) = 0 ∨ (x : ZMod (2^(k+1))) = 2^k := by
  obtain ⟨a,rfl⟩ := h
  have z : (2:ZMod (2^(k+1)))^k * 2 = 0 := by
    rw [← pow_succ]; exact_mod_cast ZMod.natCast_self (2^(k+1))
  rcases (show a = 2*(a/2) ∨ a = 2*(a/2)+1 by omega) with ha|ha
  · left; rw [ha]; push_cast; rw [← mul_assoc,z,zero_mul]
  · right; rw [ha]; push_cast; rw [mul_add,← mul_assoc,z,zero_mul,zero_add,mul_one]

lemma roots (k : ℕ) (hk : 2 ≤ k) (x : ZMod (2^(k+1))) :
    x^2 = 1 ↔ x = 1 ∨ x = -1 ∨ x = 1 + 2^k ∨ x = -1 + 2^k := by
  constructor
  · obtain ⟨r,rfl⟩ := ZMod.intCast_surjective x
    intro hr
    have d : (2:ℤ)^(k+1) ∣ (r-1)*(r+1) := by
      have z : (((r-1)*(r+1) : ℤ) : ZMod (2^(k+1))) = 0 := by
        push_cast
        linear_combination hr
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z
    rcases alternatives k r d with a|b
    · rcases lift k a with e|e
      · left; push_cast at e; exact sub_eq_zero.mp e
      · right; right; left; push_cast at e; linear_combination e
    · rcases lift k b with e|e
      · right; left; push_cast at e; linear_combination e
      · right; right; right; push_cast at e; linear_combination e
  · have z : (2:ZMod (2^(k+1)))^(k+1) = 0 := by exact_mod_cast ZMod.natCast_self (2^(k+1))
    have s : ((2:ZMod (2^(k+1)))^k)^2 = 0 := by
      rw [← pow_mul,show k*2 = k+1+(k-1) by omega,pow_add (2:ZMod (2^(k+1))) (k+1),z,zero_mul]
    rw [pow_succ' (2:ZMod (2^(k+1))) k] at z
    rintro (rfl|rfl|rfl|rfl)
    · simp
    · simp
    · linear_combination z + s
    · linear_combination s - z

lemma distinct (k : ℕ) (hk : 2 ≤ k) :
    [(1 : ZMod (2^(k+1))),-1,1+2^k,-1+2^k].Nodup := by
  have h : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have bound : 2^(k+1) = 2^k * 2 := pow_succ _ _
  have small : (2:ZMod (2^(k+1))) ≠ 0 := by
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 (2^(k+1))).mp
      (show ¬ 2^(k+1) ∣ 2 from fun e => by have := Nat.le_of_dvd (by decide : 0 < 2) e; omega)
  have size : ((2:ZMod (2^(k+1)))^k).val = 2^k := by
    simpa using ZMod.val_natCast_of_lt (by omega : 2^k < 2^(k+1))
  have ne : (2:ZMod (2^(k+1)))^k ≠ 0 := by
    intro e; rw [e,ZMod.val_zero] at size; omega
  have diff : (2:ZMod (2^(k+1)))^k ≠ 2 := by
    intro e
    have v : (2:ZMod (2^(k+1))).val = 2 := by
      simpa using ZMod.val_natCast_of_lt (by omega : 2 < 2^(k+1))
    rw [e,v] at size; omega
  have z : 2 * (2:ZMod (2^(k+1)))^k = 0 := by
    rw [← pow_succ']; exact_mod_cast ZMod.natCast_self (2^(k+1))
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,not_false_eq_true,and_true]
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> intro e
  · apply small; linear_combination e
  · apply ne; linear_combination -e
  · apply diff; linear_combination -e
  · apply diff; linear_combination z + e
  · apply ne; linear_combination -e
  · apply small; linear_combination e


theorem certificate (m : ℕ) (hm : 3 ≤ m) :
    (∀ x : ZMod (2^m), x^2 = 1 ↔
      x = 1 ∨ x = -1 ∨ x = 1+2^(m-1) ∨ x = -1+2^(m-1)) ∧
    (∀ u : (ZMod (2^m))ˣ, u^2 = 1 ↔
      u.val = 1 ∨ u.val = -1 ∨ u.val = 1+2^(m-1) ∨ u.val = -1+2^(m-1)) ∧
    [(1 : ZMod (2^m)),-1,1+2^(m-1),-1+2^(m-1)].Nodup ∧
    Nat.card {u : (ZMod (2^m))ˣ // orderOf u = 2} = 3 ∧ ¬ IsCyclic (ZMod (2^m))ˣ := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
  have hk : 2 ≤ k := by omega
  have rt := roots k hk
  have nd := distinct k hk
  refine ⟨rt,fun u => ?_,nd,?_⟩
  · rw [show k+1-1 = k by omega,← rt]
    exact ⟨fun h => by rw [← Units.val_pow_eq_pow_val,h]; rfl,
      fun h => Units.ext (by rw [Units.val_pow_eq_pow_val,h]; rfl)⟩
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,not_false_eq_true,and_true] at nd
  let S := {u : (ZMod (2^(k+1)))ˣ | orderOf u = 2}
  have count : S.ncard = 3 := by
    rw [← Set.ncard_image_of_injective S Units.val_injective]
    refine Set.ncard_eq_three.mpr ⟨-1,1+2^k,-1+2^k,nd.2.1.1,nd.2.1.2,nd.2.2,?_⟩
    ext x
    simp only [Set.mem_image,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨u,hu,rfl⟩
      change orderOf u = 2 at hu
      have h : u.val^2 = 1 := by
        rw [← Units.val_pow_eq_pow_val,orderOf_dvd_iff_pow_eq_one.mp hu.dvd]; rfl
      exact (rt _ |>.mp h).resolve_left fun e => by
        rw [show u = 1 from Units.ext e,orderOf_one] at hu
        contradiction
    · intro h
      have ne : x ≠ 1 := by
        rintro rfl
        exact h.elim nd.1.1 (fun t => t.elim nd.1.2.1 nd.1.2.2)
      have sqx := (rt x).mpr (Or.inr h)
      let u : (ZMod (2^(k+1)))ˣ := ⟨x,x,by rwa [← sq],by rwa [← sq]⟩
      refine ⟨u,orderOf_eq_prime ?_ ?_,rfl⟩
      · exact Units.ext (by rw [Units.val_pow_eq_pow_val]; exact sqx)
      · exact fun e => ne (congrArg Units.val e)
  refine ⟨count,fun cyc => ?_⟩
  have bounds := IsCyclic.card_pow_eq_one_le (α := (ZMod (2^(k+1)))ˣ) (by decide : 0 < 2)
  have size : Nat.card {u : (ZMod (2^(k+1)))ˣ // orderOf u = 2} = 3 := count
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at size
  have h : 3 ≤ 2 := by
    rw [← size]
    refine le_trans (Finset.card_le_card ?_) bounds
    intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      orderOf_dvd_iff_pow_eq_one.mp (Finset.mem_filter.mp hu).2.dvd⟩
  omega

end Arche.Lessons.Astra.PgroupsCyclicMaximalSubgroup1.Square
