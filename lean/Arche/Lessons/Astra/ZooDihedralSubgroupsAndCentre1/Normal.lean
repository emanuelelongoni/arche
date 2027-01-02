import Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Subgroups
import Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Shared

namespace Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Normal
open Subgroups DihedralGroup Subgroup
variable {n d : ℕ} [NeZero n]

def Listed (N : Subgroup (DihedralGroup n)) : Prop :=
  (∃ d, d ∣ n ∧ N = R n d) ∨ N = ⊤ ∨ 2 ∣ n ∧ (N = H n 2 0 ∨ N = H n 2 1)

lemma test (N : Subgroup (DihedralGroup n)) :
    N.Normal ↔ (∀ x ∈ N, r 1 * x * (r 1)⁻¹ ∈ N) ∧ (∀ x ∈ N, sr 0 * x * (sr 0)⁻¹ ∈ N) := by
  refine ⟨fun h => ⟨fun x hx => h.conj_mem x hx _,fun x hx => h.conj_mem x hx _⟩,?_⟩
  rintro ⟨h1,h2⟩
  rw [← normalizer_eq_top_iff,eq_top_iff,← H_top,H,closure_le]
  rintro _ (rfl|rfl)
  · rw [Nat.cast_one]
    exact mem_normalizer_fintype h1
  · exact mem_normalizer_fintype h2

omit [NeZero n] in
lemma conjR (i : ZMod n) : r 1 * r i * (r 1)⁻¹ = r i ∧
    sr 0 * r i * (sr 0)⁻¹ = r (-i) := by
  simp [add_comm]
omit [NeZero n] in
lemma conjS (i : ZMod n) : r 1 * sr i * (r 1)⁻¹ = sr (i-2) ∧
    sr 0 * sr i * (sr 0)⁻¹ = sr (-i) := by
  simp only [r_mul_sr,sr_mul_sr,inv_sr,inv_r,sr_mul_r]
  constructor <;> congr 1 <;> ring

lemma testR (d : ℕ) : (R n d).Normal := by
  rw [test,← forall_and]
  intro x
  cases x with
  | r i => rw [(conjR i).1,(conjR i).2,← inv_r]; exact ⟨id,fun h => (R n d).inv_mem h⟩
  | sr i => exact ⟨fun h => (no_sr _ _ _ h).elim, fun h => (no_sr _ _ _ h).elim⟩

lemma testH (hd : d ∣ n) (k : ℕ) : (H n d k).Normal ↔ d ∣ 2 ∧ d ∣ 2*k := by
  have ha (i : ZMod n) (hi : sr i ∈ H n d k) : sr (i-2) ∈ H n d k ↔ d ∣ 2 := by
    rw [sr_mem_H hd,map_sub,(sr_mem_H hd _ _).mp hi,sub_eq_self,map_ofNat,← Nat.cast_ofNat,ZMod.natCast_eq_zero_iff]
  have hb (i : ZMod n) (hi : sr i ∈ H n d k) : sr (-i) ∈ H n d k ↔ d ∣ 2*k := by
    rw [sr_mem_H hd,map_neg,(sr_mem_H hd _ _).mp hi,neg_eq_iff_add_eq_zero,← two_mul,
      map_natCast,← ZMod.natCast_eq_zero_iff]
    simp
  rw [test]
  constructor
  · rintro ⟨a,b⟩
    have h := sr_self n d k
    exact ⟨(ha _ h).mp (by rw [← (conjS _).1]; exact a _ h),
      (hb _ h).mp (by rw [← (conjS _).2]; exact b _ h)⟩
  · rintro ⟨a,b⟩
    constructor
    · rintro (i|i) hi
      · rwa [(conjR _).1]
      · rw [(conjS _).1]; exact (ha _ hi).mpr a
    · rintro (i|i) hi
      · rw [(conjR _).2,← inv_r]; exact inv_mem hi
      · rw [(conjS _).2]; exact (hb _ hi).mpr b


omit [NeZero n] in
lemma short {k : ℕ} (hd : d ∣ n) (hk : k < d) (h : d ∣ 2) : Listed (H n d k) := by
  rcases (Nat.dvd_prime Nat.prime_two).mp h with rfl|rfl
  · have : k = 0 := by omega
    exact Or.inr (Or.inl (by rw [this,Nat.cast_zero,H_top]))
  · right; right
    refine ⟨hd,?_⟩
    rcases show k = 0 ∨ k = 1 by omega with rfl|rfl <;> simp

lemma generators_iff (N : Subgroup (DihedralGroup n)) : N.Normal ↔ Listed N := by
  constructor
  · intro h
    obtain ⟨d,hd,rfl|⟨k,hk,rfl⟩⟩ := classify N
    · exact Or.inl ⟨d,hd,rfl⟩
    · exact short hd hk ((testH hd k).mp h).1
  · rintro (⟨d,_,rfl⟩|rfl|⟨he,rfl|rfl⟩)
    · exact testR _
    · infer_instance
    · simpa using (testH he 0).mpr ⟨dvd_refl _,dvd_mul_right _ _⟩
    · simpa using (testH he 1).mpr ⟨dvd_refl _,dvd_mul_right _ _⟩

lemma sizes (he : 2 ∣ n) (k : ZMod n) :
    Nat.card (H n 2 k) = n ∧ (H n 2 k).index = 2 := by
  have e := (card_H he k).trans (Nat.mul_div_cancel' he)
  have eq := (H n 2 k).index_mul_card
  rw [e,DihedralGroup.nat_card] at eq
  exact ⟨e,Nat.eq_of_mul_eq_mul_right (NeZero.pos n) eq⟩


lemma count (h : ∀ N : Subgroup (DihedralGroup n), N.Normal ↔ Listed N) :
    Nat.card {N : Subgroup (DihedralGroup n) // N.Normal} =
    n.divisors.card + (if 2 ∣ n then 3 else 1) := by
  let D := R n '' (n.divisors : Set ℕ)
  have div (d : ℕ) : d ∈ (n.divisors : Set ℕ) ↔ d ∣ n := by simp [Nat.mem_divisors,NeZero.ne n]
  have inj : Set.InjOn (R n) (n.divisors : Set ℕ) :=
    fun d hd e he => R_eq ((div d).mp hd) ((div e).mp he)
  have card : D.ncard = n.divisors.card := inj.ncard_image.trans (Set.ncard_coe_finset _)
  have mem (N : Subgroup (DihedralGroup n)) : N ∈ D ↔ ∃ d, d ∣ n ∧ N = R n d := by
    simp only [D,Set.mem_image,div]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  have miss (d : ℕ) (k : ZMod n) : H n d k ∉ D := by
    rintro ⟨e,_,he⟩
    exact no_sr n e k (by rw [he]; exact sr_self _ _ _)
  have top : (⊤ : Subgroup (DihedralGroup n)) ∉ D := H_top ▸ miss 1 0
  change Nat.card ↥{N : Subgroup (DihedralGroup n) | N.Normal} = _
  rw [Nat.card_coe_set_eq]
  by_cases he : 2 ∣ n
  · have nt (k : ℕ) (hk : k < 2) : H n 2 k ≠ ⊤ := fun e =>
      absurd (distinct he (one_dvd n) hk (Nat.zero_lt_one)
          (by rw [Nat.cast_zero,H_top,e])).1 (by decide)
    have h0 : H n 2 0 ≠ ⊤ := by simpa using nt 0 (by decide)
    have h1 : H n 2 1 ≠ ⊤ := by simpa using nt 1 (by decide)
    have ne : H n 2 0 ≠ H n 2 1 := fun e =>
      absurd (distinct he he (show 0 < 2 by decide) (show 1 < 2 by decide)
        (by simpa using e)).2 (by decide)
    have E : {N : Subgroup (DihedralGroup n) | N.Normal} =
      insert (H n 2 0) (insert (H n 2 1) (insert ⊤ D)) := by
      ext N
      simp only [Set.mem_ofPred_eq,h,Listed,he,Set.mem_insert_iff,mem]
      simp only [true_and,or_assoc,or_left_comm,or_comm]
    rw [ite_eq_left he,E,Set.ncard_insert_of_notMem (by simp [ne,h0,miss]),
      Set.ncard_insert_of_notMem (by simp [h1,miss]), Set.ncard_insert_of_notMem top,card]
  · have E : {N : Subgroup (DihedralGroup n) | N.Normal} = insert ⊤ D := by
      ext N
      simp only [Set.mem_ofPred_eq,h,Listed,he,Set.mem_insert_iff,mem]
      rw [false_and,or_false,or_comm]
    rw [ite_eq_right he,E,Set.ncard_insert_of_notMem top,card]


lemma oddfull (ho : ¬ 2 ∣ n) : R n 2 = R n 1 := by
  have hg : n.gcd 2 = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_right n 2) with h|h
    · exact h
    · exact (ho (h ▸ Nat.gcd_dvd_left n 2)).elim
  refine Subgroup.eq_of_le_of_card_ge (show R n 2 ≤ R n 1 from zpowers_le.mpr (rot _)) ?_
  rw [card_R (one_dvd n),R,Nat.card_zpowers,← r_one_pow,orderOf_pow,
    orderOf_r_one,hg]

omit [NeZero n] in
lemma classR (d : ℕ) : (R n d).Normal := by
  constructor
  rintro (i|i) hi (j|j)
  · simpa [add_comm] using hi
  · simpa using (R n d).inv_mem hi
  · exact (no_sr _ _ _ hi).elim
  · exact (no_sr _ _ _ hi).elim

lemma class_iff (N : Subgroup (DihedralGroup n)) : N.Normal ↔ Listed N := by
  constructor
  · intro h
    obtain ⟨d,hd,rfl|⟨k,hk,rfl⟩⟩ := classify N
    · exact Or.inl ⟨d,hd,rfl⟩
    apply short hd hk
    by_cases hs : n ≤ 2
    · have := Nat.le_of_dvd (NeZero.pos n) hd
      have := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
      rw [Nat.dvd_prime Nat.prime_two]
      omega
    have hp : R n 2 ≤ R n d := by
      rw [← meet hd k,R,zpowers_le]
      have hx := sr_self n d k
      have hy := h.conj_mem _ hx (r 1)
      rw [(conjS _).1] at hy
      have hz := (H n d k).inv_mem ((H n d k).mul_mem hx hy)
      rw [sr_mul_sr,inv_r,show -((k : ZMod n) - 2 - k) = 2 by ring] at hz
      exact ⟨by simpa using hz,rot _⟩
    by_cases he : 2 ∣ n
    · have dvd := card_dvd_of_le hp
      rw [card_R he,card_R hd] at dvd
      have p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd)
        (Nat.pos_of_dvd_of_pos hd (NeZero.pos n))
      have hle := Nat.le_of_dvd p dvd
      have hle' := Nat.div_le_div_left (a := n) hle (by omega)
      rw [Nat.div_div_self hd (NeZero.ne n),Nat.div_div_self he (NeZero.ne n)] at hle'
      have := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
      rw [Nat.dvd_prime Nat.prime_two]
      omega
    · rw [oddfull he] at hp
      have eq := R_eq hd (one_dvd n) (le_antisymm (zpowers_le.mpr (rot _)) hp)
      rw [eq]; exact one_dvd _
  · by_cases hs : n ≤ 2
    · intro _
      constructor
      intro x hx g
      rwa [Shared.small hs g x,mul_inv_cancel_right]
    rintro (⟨d,_,rfl⟩|rfl|⟨he,rfl|rfl⟩)
    · exact classR _
    · infer_instance
    · exact normal_of_index_eq_two (sizes he _).2
    · exact normal_of_index_eq_two (sizes he _).2


def Result (n : ℕ) : Prop :=
  (∀ N : Subgroup (DihedralGroup n), N.Normal ↔ Listed N) ∧
  Nat.card {N : Subgroup (DihedralGroup n) // N.Normal} =
    n.divisors.card + (if 2 ∣ n then 3 else 1) ∧
  (2 ∣ n → ∀ k : ZMod n, Nat.card (H n 2 k) = n ∧ (H n 2 k).index = 2) ∧
  (∀ N : Subgroup (DihedralGroup n),
    N.index = 2 ↔ N = R n 1 ∨ 2 ∣ n ∧ (N = H n 2 0 ∨ N = H n 2 1)) ∧
  (n ≤ 2 → ∀ N : Subgroup (DihedralGroup n), N.Normal) ∧
  (n = 1 → Nat.card {N : Subgroup (DihedralGroup n) // N.Normal} = 2 ∧
    ∀ N : Subgroup (DihedralGroup n), N = ⊥ ∨ N = ⊤) ∧
  (n = 2 → Nat.card {N : Subgroup (DihedralGroup n) // N.Normal} = 5 ∧
    ∀ k : ZMod n, H n 2 k = zpowers (sr k))

lemma finish (h : ∀ N : Subgroup (DihedralGroup n), N.Normal ↔ Listed N) : Result n := by
  refine ⟨h,count h,sizes,?_,?_,?_,?_⟩
  · intro N
    have hi : (R n 1).index = 2 := by
      have eq := (R n 1).index_mul_card
      rw [card_R (one_dvd n),Nat.div_one,DihedralGroup.nat_card] at eq
      exact Nat.eq_of_mul_eq_mul_right (NeZero.pos n) eq
    constructor
    · intro hn
      rcases (h _).mp (normal_of_index_eq_two hn) with ⟨d,hd,rfl⟩|rfl|e
      · have eq := (R n d).index_mul_card
        rw [hn,card_R hd,DihedralGroup.nat_card] at eq
        have eq' : n/d = n := by omega
        have e := Nat.div_div_self hd (NeZero.ne n)
        rw [eq',Nat.div_self (NeZero.pos n)] at e
        exact Or.inl (by rw [← e])
      · simp at hn
      · exact Or.inr e
    · rintro (rfl|⟨he,rfl|rfl⟩)
      · exact hi
      · exact (sizes he _).2
      · exact (sizes he _).2
  · intro hs N
    constructor
    intro x hx g
    rwa [Shared.small hs g x,mul_inv_cancel_right]

  · rintro rfl
    constructor
    · rw [count h]
      decide
    intro N
    have norm : N.Normal := by
      constructor
      intro x hx g
      rwa [Shared.small (by decide) g x,mul_inv_cancel_right]
    rcases (h N).mp norm with ⟨d,hd,rfl⟩|e|⟨hd,_⟩
    · rw [Nat.eq_one_of_dvd_one hd,R_bot]; exact Or.inl rfl
    · exact Or.inr e
    · exact absurd hd (by decide)
  · rintro rfl
    constructor
    · rw [count h]
      decide
    intro k
    rw [H,← r_one_pow, r_one_pow_n,closure_insert_one,zpowers_eq_closure]

theorem generators (n : ℕ) [NeZero n] : Result n := finish generators_iff
theorem unions (n : ℕ) [NeZero n] : Result n := finish class_iff

end Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Normal
