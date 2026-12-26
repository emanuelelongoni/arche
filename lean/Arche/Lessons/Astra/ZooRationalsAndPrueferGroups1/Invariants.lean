import Mathlib
namespace Arche.Lessons.Astra.ZooRationalsAndPrueferGroups1.Invariants
open AddSubgroup
open scoped Classical
noncomputable section
abbrev Groups := {S : AddSubgroup ℚ // S ≠ ⊥}
variable (S : Groups)
def N (d : ℕ) : Set ℤ := {a | 0 < d ∧ a.natAbs.Coprime d ∧ (a : ℚ)/d ∈ S.val}
def D : Set ℕ := {d | (N S d).Nonempty}

lemma integer_exists : ∃ n : ℕ, 0 < n ∧ (n : ℚ) ∈ S.val := by
  obtain ⟨x,hx,ne⟩ : ∃ x ∈ S.val, x ≠ 0 := by
    by_contra! h
    exact S.property (bot_unique fun y hy => (mem_bot).mpr (h y hy))
  have hm : (x.num : ℚ) ∈ S.val := by
    rw [← Rat.den_mul_eq_num,← nsmul_eq_mul]
    exact S.val.nsmul_mem hx _
  refine ⟨x.num.natAbs,Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr ne),?_⟩
  rcases Int.natAbs_eq x.num with he|he
  · rwa [← Int.cast_natCast,← he]
  · rw [he, Int.cast_neg, Int.cast_natCast] at hm
    exact S.val.neg_mem_iff.mp hm

def z := Nat.find (integer_exists S)
lemma positive : 0 < z S := (Nat.find_spec (integer_exists S)).1
lemma member : (z S : ℚ) ∈ S.val := (Nat.find_spec (integer_exists S)).2
lemma least {n : ℕ} (hn : n > 0) (hm : (n : ℚ) ∈ S.val) : z S ≤ n :=
  Nat.find_min' (integer_exists S) ⟨hn,hm⟩

lemma integers (n : ℤ) : (n : ℚ) ∈ S.val ↔ (z S : ℤ) ∣ n := by
  constructor
  · intro hn
    have hz : 0 < (z S : ℤ) := by exact_mod_cast positive S
    let r := n % (z S : ℤ)
    have hr : 0 ≤ r := Int.emod_nonneg _ hz.ne'
    have hl : r < (z S : ℤ) := Int.emod_lt_of_pos _ hz
    have mem : (r : ℚ) ∈ S.val := by
      unfold r
      rw [Int.emod_def]
      push_cast
      rw [mul_comm,← zsmul_eq_mul]
      exact S.val.sub_mem hn (S.val.zsmul_mem (member S) _)
    apply Int.dvd_of_emod_eq_zero
    by_contra ne
    have e := least S (n := r.toNat) (by omega) (by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hr]
      exact mem)
    omega
  · rintro ⟨k,rfl⟩
    rw [Int.cast_mul,Int.cast_natCast,mul_comm,← zsmul_eq_mul]
    exact S.val.zsmul_mem (member S) _

lemma numerator {d : ℕ} {a : ℤ} (h : a ∈ N S d) :
    (a : ℚ) ∈ S.val ∧ (z S : ℤ) ∣ a ∧ Nat.Coprime (z S) d := by
  have pos := h.1
  have hm := S.val.nsmul_mem h.2.2 d
  rw [nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (d : ℚ) ≠ 0)] at hm
  have hd := (integers S a).mp hm
  exact ⟨hm,hd,Nat.Coprime.of_dvd_left (by simpa using Int.natAbs_dvd_natAbs.mpr hd) h.2.1⟩

lemma coprime {d : ℕ} (h : d ∈ D S) : Nat.Coprime (z S) d :=
  let ⟨_,e⟩ := h
  (numerator S e).2.2

lemma small {d : ℕ} (h : d ∈ D S) : (z S : ℚ) / d ∈ S.val := by
  obtain ⟨a,hd,ha,hm⟩ := h
  have bez := Int.gcd_eq_gcd_ab a (d : ℤ)
  rw [Int.gcd_eq_natAbs,Int.natAbs_natCast,ha.gcd_eq_one] at bez
  have e : (z S : ℚ)/d =
      (a.gcdA d * (z S : ℤ)) • ((a : ℚ)/d) + a.gcdB d • (z S : ℚ) := by
    have eq := congrArg (Int.cast : ℤ → ℚ) bez
    simp only [zsmul_eq_mul]
    push_cast at eq ⊢
    field_simp
    linear_combination (z S : ℚ) * eq
  rw [e]
  exact S.val.add_mem (S.val.zsmul_mem hm _) (S.val.zsmul_mem (member S) _)

lemma all_num {d : ℕ} (h : d ∈ D S) (q : ℤ) : (q : ℚ)*z S/d ∈ S.val := by
  rw [mul_div_assoc,← zsmul_eq_mul]
  exact S.val.zsmul_mem (small S h) _

lemma numerators {d : ℕ} (h : d ∈ D S) :
    N S d = {a | ∃ q : ℤ, q.natAbs.Coprime d ∧ a = q*z S} := by
  ext a
  constructor
  · intro ha
    obtain ⟨q,hq⟩ := (numerator S ha).2.1
    rw [mul_comm] at hq
    exact ⟨q,Nat.Coprime.of_dvd_left (by rw [hq,Int.natAbs_mul]; exact dvd_mul_right _ _) ha.2.1,hq⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨h.choose_spec.1,by simpa [Int.natAbs_mul] using hq.mul_left (coprime S h),
      by simpa using all_num S h q⟩

end

end Arche.Lessons.Astra.ZooRationalsAndPrueferGroups1.Invariants
