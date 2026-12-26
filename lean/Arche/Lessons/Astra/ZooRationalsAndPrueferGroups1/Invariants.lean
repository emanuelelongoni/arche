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

lemma sets (x : ℚ) :
    (x ∈ S.val ↔ ∃ d ∈ D S, ∃ q : ℤ, q.natAbs.Coprime d ∧ x = (q : ℚ)*z S/d) ∧
    (x ∈ S.val ↔ ∃ d ∈ D S, ∃ q : ℤ, x = (q : ℚ)*z S/d) := by
  have f (hx : x ∈ S.val) : ∃ d ∈ D S, ∃ q : ℤ, q.natAbs.Coprime d ∧ x = (q : ℚ)*z S/d := by
    have h : x.num ∈ N S x.den := ⟨x.den_pos,x.reduced,by rwa [x.num_div_den]⟩
    have hd : x.den ∈ D S := ⟨_,h⟩
    rw [numerators S hd] at h
    obtain ⟨q,hq,eq⟩ := h
    exact ⟨_,hd,q,hq,by rw [← Int.cast_natCast,← Int.cast_mul,← eq,x.num_div_den]⟩
  exact ⟨⟨f,by rintro ⟨_,hd,q,_,rfl⟩; exact all_num S hd q⟩,
    ⟨fun hx => by obtain ⟨_,hd,q,_,he⟩ := f hx; exact ⟨_,hd,q,he⟩,
      by rintro ⟨_,hd,q,rfl⟩; exact all_num S hd q⟩⟩

lemma den_pos {d : ℕ} (h : d ∈ D S) : 0 < d := h.choose_spec.1

lemma by_z {d : ℕ} (hd : d > 0) (hc : Nat.Coprime (z S) d) (hm : (z S : ℚ)/d ∈ S.val) :
    d ∈ D S := ⟨z S,hd,by simpa using hc,by simpa using hm⟩

lemma oneD : 1 ∈ D S := by
  apply by_z S (by decide) (by simp)
  simpa using member S

lemma divisor {b d : ℕ} (h : b ∈ D S) (hd : d ∣ b) : d ∈ D S := by
  have hb := den_pos S h
  have hp := Nat.pos_of_dvd_of_pos hd hb
  apply by_z S hp ((coprime S h).of_dvd_right hd)
  obtain ⟨k,rfl⟩ := hd
  have hk : 0 < k := Nat.pos_of_mul_pos_left hb
  have he := S.val.nsmul_mem (small S h) k
  rw [nsmul_eq_mul,Nat.cast_mul,mul_comm (d : ℚ),div_mul_eq_div_div_swap] at he
  field_simp at he
  exact he

lemma lcm {b c : ℕ} (hb : b ∈ D S) (hc : c ∈ D S) : b.lcm c ∈ D S := by
  have pb := den_pos S hb
  have pc := den_pos S hc
  have pl := Nat.lcm_pos pb pc
  apply by_z S pl (((coprime S hb).mul_right (coprime S hc)).of_dvd_right (Nat.lcm_dvd_mul b c))
  let u := Int.gcdA b c
  let v := Int.gcdB b c
  have bez := Int.gcd_eq_gcd_ab (b : ℤ) (c : ℤ)
  rw [Int.gcd_eq_natAbs,Int.natAbs_natCast,Int.natAbs_natCast] at bez
  have e : (b.gcd c : ℚ) = b * (u : ℚ) + c * (v : ℚ) := by exact_mod_cast bez
  have prod : (b.gcd c : ℚ) * b.lcm c = b * (c : ℚ) := by exact_mod_cast Nat.gcd_mul_lcm b c
  have eq : (z S : ℚ)/b.lcm c = u • ((z S : ℚ)/c) + v • ((z S : ℚ)/b) := by
    rw [e] at prod
    rw [zsmul_eq_mul,zsmul_eq_mul]
    field_simp
    linear_combination -(z S : ℚ) * prod
  rw [eq]
  exact S.val.add_mem (S.val.zsmul_mem (small S hc) _) (S.val.zsmul_mem (small S hb) _)

lemma product {b c : ℕ} (hb : b ∈ D S) (hc : c ∈ D S) (hp : Nat.Coprime b c) : b*c ∈ D S :=
  hp.lcm_eq_mul ▸ lcm S hb hc

lemma powers {b : ℕ} (hb : 0 < b) :
    b ∈ D S ↔ ∀ p : ℕ, Nat.Prime p → p ∣ b → p^(b.factorization p) ∈ D S := by
  constructor
  · exact fun p0 p hp _ => divisor S p0 ((hp.pow_dvd_iff_le_factorization hb.ne').mpr le_rfl)
  · intro all
    have aux (d : ℕ) : d ∣ b → d ∈ D S := by
      induction d using Nat.recOnPosPrimePosCoprime with
      | zero => simp [hb.ne']
      | one => exact fun _ => oneD S
      | prime_pow p k hp hk =>
        intro hd
        have hpb := (dvd_pow_self p hk.ne').trans hd
        exact divisor S (all p hp hpb) (pow_dvd_pow _ ((hp.pow_dvd_iff_le_factorization hb.ne').mp hd))
      | coprime x y _ _ hxy hx hy =>
        intro hd
        exact product S (hx (dvd_of_mul_right_dvd hd)) (hy (dvd_of_mul_left_dvd hd)) hxy
    exact aux b dvd_rfl
lemma example_bad : 3 ∈ D (⟨zmultiples (2/3),by
    intro h
    have e : (2/3 : ℚ) ∈ zmultiples (2/3) := mem_zmultiples _
    rw [h,mem_bot] at e
    norm_num at e⟩ : Groups) ∧ (1/3 : ℚ) ∉ zmultiples (2/3) := by
  refine ⟨⟨2,by decide,by decide,?_⟩,?_⟩
  · simp
  · rintro ⟨k,hk⟩
    dsimp only at hk
    rw [zsmul_eq_mul] at hk
    have : k*2 = 1 := by exact_mod_cast (show (k : ℚ)*2 = 1 by linarith)
    omega

theorem certificate :
    IsLeast {n : ℕ | 0 < n ∧ (n : ℚ) ∈ S.val} (z S) ∧
    (∀ n : ℤ, (n : ℚ) ∈ S.val ↔ (z S : ℤ) ∣ n) ∧
    (∀ d : ℕ, ∀ a ∈ N S d, (a : ℚ) ∈ S.val ∧ (z S : ℤ) ∣ a) ∧
    (∀ d ∈ D S, Nat.Coprime (z S) d ∧ (z S : ℚ)/d ∈ S.val ∧
      N S d = {a | ∃ q : ℤ, q.natAbs.Coprime d ∧ a = q*z S}) ∧
    (∀ x : ℚ, (x ∈ S.val ↔ ∃ d ∈ D S, ∃ q : ℤ, q.natAbs.Coprime d ∧ x = (q : ℚ)*z S/d) ∧
      (x ∈ S.val ↔ ∃ d ∈ D S, ∃ q : ℤ, x = (q : ℚ)*z S/d)) ∧
    1 ∈ D S ∧ (∀ b ∈ D S, ∀ d, d ∣ b → d ∈ D S) ∧
    (∀ b ∈ D S, ∀ c ∈ D S, b.lcm c ∈ D S ∧ (b.Coprime c → b*c ∈ D S)) ∧
    (∀ b : ℕ, b > 0 → (b ∈ D S ↔ ∀ p : ℕ, Nat.Prime p → p ∣ b → p^(b.factorization p) ∈ D S)) ∧
    (1/3 : ℚ) ∉ zmultiples (2/3) := by
  exact ⟨⟨⟨positive S,member S⟩,fun _ h => least S h.1 h.2⟩, integers S,
    fun _ _ h => ⟨(numerator S h).1,(numerator S h).2.1⟩,
    fun _ h => ⟨coprime S h,small S h,numerators S h⟩,sets S,oneD S,
    fun _ h _ => divisor S h,fun _ hb _ hc => ⟨lcm S hb hc,product S hb hc⟩,
    fun _ => powers S,example_bad.2⟩
end

end Arche.Lessons.Astra.ZooRationalsAndPrueferGroups1.Invariants
