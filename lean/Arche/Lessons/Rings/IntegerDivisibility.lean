import Mathlib

namespace Arche.IntegerDivisibility

theorem quotient {a b : ℤ} (ha : a ≠ 0) (h : a ∣ b) :
    ∀ x : ℤ, b = x * a ↔ x = b / a := by
  intro x
  constructor
  · intro hx
    rw [hx, Int.mul_ediv_cancel _ ha]
  · rintro rfl
    exact (Int.ediv_mul_cancel h).symm

def common (a b : ℤ) := {d : ℤ | d ∣ a ∧ d ∣ b}
def bounded (a b : ℤ) := {m : ℤ | a ∣ m ∧ b ∣ m ∧ m ∣ a*b}

theorem duality {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Set.BijOn (fun d => a*b/d) (common a b) (bounded a b) ∧
    Set.InvOn (fun d => a*b/d) (fun d => a*b/d) (common a b) (bounded a b) := by
  have hn := mul_ne_zero ha hb
  have inv (d : ℤ) (hd : d ∣ a*b) : a*b/(a*b/d) = d := by
    have eq := Int.ediv_mul_cancel hd
    have h : a*b/d ≠ 0 := fun h => hn (by rw [← eq, h, zero_mul])
    exact ((quotient h ⟨d, eq.symm⟩ d).mp (by rw [mul_comm d]; exact eq.symm)).symm
  have fw : Set.MapsTo (fun d => a*b/d) (common a b) (bounded a b) := by
    rintro d ⟨h₁,h₂⟩
    have hd := ne_zero_of_dvd_ne_zero ha h₁
    refine ⟨⟨b/d, ?_⟩, ⟨a/d, ?_⟩, ⟨d, (Int.ediv_mul_cancel (dvd_mul_of_dvd_left h₁ b)).symm⟩⟩
    · symm
      apply (quotient hd (dvd_mul_of_dvd_left h₁ b) _).mp
      rw [mul_assoc, Int.ediv_mul_cancel h₂]
    · symm
      apply (quotient hd (dvd_mul_of_dvd_left h₁ b) _).mp
      rw [mul_assoc, Int.ediv_mul_cancel h₁, mul_comm]
  have back : Set.MapsTo (fun m => a*b/m) (bounded a b) (common a b) := by
    rintro m ⟨⟨x,hx⟩,⟨y,hy⟩,hm⟩
    have eq := Int.ediv_mul_cancel hm
    constructor
    · refine ⟨y, mul_left_cancel₀ hb ?_⟩
      linear_combination -eq + (a*b/m)*hy
    · refine ⟨x, mul_left_cancel₀ ha ?_⟩
      linear_combination -eq + (a*b/m)*hx
  have iv : Set.InvOn (fun d => a*b/d) (fun d => a*b/d) (common a b) (bounded a b) :=
    ⟨fun d hd => inv d (dvd_mul_of_dvd_left hd.1 b), fun m hm => inv m hm.2.2⟩
  exact ⟨⟨fw, iv.1.injOn, fun m hm => ⟨_, back hm, iv.2 hm⟩⟩,iv⟩

theorem zeroFailure : ¬Set.InjOn (fun d : ℤ => 0*6/d) (common 0 6) := by
  intro h
  have : (1 : ℤ) = 2 := h (by unfold common; simp) (by unfold common; norm_num) (by simp)
  omega

variable {m : ℕ}
def Comb (a : Fin m → ℤ) (z : ℤ) := ∃ x : Fin m → ℤ, ∑ i, x i * a i = z

theorem combinationGcd (a : Fin m → ℤ) :
    ∃ d : ℤ, 0 ≤ d ∧ (∀ i, d ∣ a i) ∧ (∀ c : ℤ, (∀ i, c ∣ a i) → c ∣ d) ∧
      Comb a d ∧ (∀ z, Comb a z ↔ d ∣ z) ∧ ((∀ i, a i = 0) → d = 0) ∧
      (∀ e : ℤ, 0 ≤ e → (∀ i, e ∣ a i) → (∀ c : ℤ, (∀ i, c ∣ a i) → c ∣ e) → d = e) := by
  classical
  have divides (c : ℤ) (hc : ∀ i, c ∣ a i) (z) (hz : Comb a z) : c ∣ z := by
    obtain ⟨x,rfl⟩ := hz
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hc i) _
  have finish (d : ℤ) (hd : 0 ≤ d) (hc : Comb a d) (h : ∀ i, d ∣ a i) :
      (∀ c : ℤ, (∀ i, c ∣ a i) → c ∣ d) ∧ Comb a d ∧
      (∀ z, Comb a z ↔ d ∣ z) ∧ ((∀ i, a i = 0) → d = 0) ∧
      (∀ e : ℤ, 0 ≤ e → (∀ i, e ∣ a i) → (∀ c : ℤ, (∀ i, c ∣ a i) → c ∣ e) → d = e) := by
    refine ⟨fun c h' => divides c h' d hc, hc, fun z => ⟨divides d h z, ?_⟩, ?_, ?_⟩
    · rintro ⟨k,rfl⟩
      obtain ⟨x,rfl⟩ := hc
      refine ⟨fun i => x i*k, ?_⟩
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · intro hz
      exact zero_dvd_iff.mp (divides 0 (by simp [hz]) d hc)
    · intro e he hec hemax
      have hde := hemax d h
      have hed := divides e hec d hc
      exact Int.dvd_antisymm hd he hde hed
  by_cases zero : ∀ i, a i = 0
  · exact ⟨0, le_rfl, by simp [zero], finish 0 le_rfl ⟨fun _ => 0, by simp⟩ (by simp [zero])⟩
  push Not at zero
  obtain ⟨j,hj⟩ := zero
  have pos : ∃ n : ℕ, 0 < n ∧ Comb a n := by
    refine ⟨(a j).natAbs, Int.natAbs_pos.mpr hj,
      fun i => if i = j then Int.sign (a j) else 0, ?_⟩
    simp [ite_mul, Int.sign_mul_self]
  let d : ℤ := Nat.find pos
  obtain ⟨hp,hc⟩ := Nat.find_spec pos
  have hd : 0 < d := by unfold d; exact_mod_cast hp
  have h : ∀ i, d ∣ a i := by
    intro i
    have hr := Int.emod_nonneg (a i) hd.ne'
    have lt := Int.emod_lt_of_pos (a i) hd
    apply Int.dvd_of_emod_eq_zero
    by_contra ne
    have r : Comb a (a i % d) := by
      obtain ⟨x,hx⟩ := hc
      refine ⟨fun k => (if k = i then 1 else 0) - x k * (a i / d), ?_⟩
      have hh : ∑ k, x k * (a i / d) * a k = d * (a i / d) := by
        conv_rhs => lhs; change (Nat.find pos : ℤ); rw [← hx]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [sub_mul, Finset.sum_sub_distrib, hh, ite_mul, one_mul, zero_mul]
      simp [Int.emod_def]
    have low := Nat.find_min' pos (m := (a i % d).toNat)
      ⟨by omega, by rw [Int.toNat_of_nonneg hr]; exact r⟩
    unfold d at lt low hr ne
    omega
  exact ⟨d,hd.le,h,finish d hd.le hc h⟩

theorem coprime (a : Fin m → ℤ) :
    (∀ d : ℤ, 0 < d → (∀ i, d ∣ a i) → d = 1) ↔ Comb a 1 := by
  constructor
  · intro hp
    obtain ⟨d,hd,dvd,_,comb,_,_⟩ := combinationGcd a
    have pos : 0 < d := by
      by_contra h
      have hz : d = 0 := by omega
      subst d
      have := hp 2 (by decide) (fun i => by rw [zero_dvd_iff.mp (dvd i)]; simp)
      omega
    rwa [hp d pos dvd] at comb
  · rintro ⟨x,hx⟩ d hd h
    have dv : d ∣ 1 := hx ▸ (show d ∣ ∑ i, x i * a i from
      Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (h i) _)
    have := Int.le_of_dvd (by decide : (0:ℤ) < 1) dv
    omega

theorem coefficients {a b d u v : ℤ} (hd : d ≠ 0) (ha : d ∣ a) (hb : d ∣ b)
    (hu : a*u+b*v=d) (x y : ℤ) :
    (a*x+b*y=d ↔ ∃ k : ℤ, x=u+k*(b/d) ∧ y=v-k*(a/d)) ∧
    ∀ r : ℤ, a*(u+r*b)+b*(v-r*a)=d := by
  have ea := Int.ediv_mul_cancel ha
  have eb := Int.ediv_mul_cancel hb
  refine ⟨⟨?_, ?_⟩, fun r => by linear_combination hu⟩
  · intro h
    let k := v*x-u*y
    refine ⟨k,mul_right_cancel₀ hd ?_,mul_right_cancel₀ hd ?_⟩
    · rw [add_mul, mul_assoc k, eb]
      unfold k
      linear_combination u*h-x*hu
    · rw [sub_mul, mul_assoc k, ea]
      unfold k
      linear_combination v*h-y*hu
  · rintro ⟨k,rfl,rfl⟩
    apply mul_right_cancel₀ hd
    linear_combination d*hu + a*k*eb - b*k*ea

theorem positiveFactors {p : ℤ} (hp : 1 < p) :
    (∀ x y : ℤ, 0 < x → 0 < y → p = x*y → x = 1 ∨ y = 1) ↔
    (∀ x y : ℤ, p ∣ x*y → p ∣ x ∨ p ∣ y) := by
  have hpos : 0 < p := by omega
  constructor
  · intro test x y hd
    by_cases h : p ∣ x
    · exact Or.inl h
    right
    have hc : Comb ![p,x] 1 := by
      apply (coprime _).mp
      intro c hcp hcommon
      obtain ⟨k,hk⟩ := (show c ∣ p from hcommon 0)
      have hkpos : 0 < k := pos_of_mul_pos_right (hk ▸ hpos : 0 < c * k) hcp.le
      rcases test c k hcp hkpos hk with hc | h1
      · exact hc
      · rw [h1, mul_one] at hk
        exact (h (hk.symm ▸ (show c ∣ x from hcommon 1))).elim
    obtain ⟨w, hw⟩ := hc
    simp [Fin.sum_univ_two] at hw
    have hy : y = p * (w 0 * y) + w 1 * (x * y) := by linear_combination -y * hw
    rw [hy]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hd _)
  · intro prime x y hx hy he
    rcases prime x y (he ▸ dvd_refl p) with h | h
    · have hxp := Int.dvd_antisymm hx.le hpos.le (dvd_of_mul_right_eq _ he.symm) h
      right
      apply mul_left_cancel₀ hx.ne'
      rw [← he, mul_one, hxp]
    · have hyp := Int.dvd_antisymm hy.le hpos.le (dvd_of_mul_left_eq _ he.symm) h
      left
      apply mul_right_cancel₀ hy.ne'
      rw [← he, one_mul, hyp]

theorem examplePair :
    (30 : ℤ) ∈ bounded 6 15 ∧ (6:ℤ)*15/30 = 3 ∧ (6:ℤ)*15/3 = 30 ∧
    (6:ℤ) ∣ 180 ∧ (15:ℤ) ∣ 180 ∧ ¬(180:ℤ) ∣ 6*15 := by
  unfold bounded
  norm_num

end Arche.IntegerDivisibility
