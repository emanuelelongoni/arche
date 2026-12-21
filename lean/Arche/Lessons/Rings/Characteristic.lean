import Mathlib

namespace Arche.RingCharacteristic

variable {R : Type*} [Ring R]

/-- Characteristic by the least positive multiple, with no divisibility assumption. -/
def HasChar (A : Type*) [Ring A] (c : ℕ) : Prop :=
  (c : A) = 0 ∧ ∀ k : ℕ, 0 < k → (k : A) = 0 → 0 < c ∧ c ≤ k

theorem multiples (n : ℤ) :
    (∀ x : R, n • x = (n • (1 : R)) * x) ∧
    ((∀ x : R, n • x = 0) ↔ n • (1 : R) = 0) := by
  have pos (k : ℕ) (x : R) : k • x = (k • (1 : R)) * x := by
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul, succ_nsmul, add_mul, one_mul, ← ih]
  have act (x : R) : n • x = (n • (1 : R)) * x := by
    cases n with
    | ofNat k =>
      change (↑k : ℤ) • x = ((↑k : ℤ) • (1 : R)) * x
      rw [natCast_zsmul, natCast_zsmul, pos k x]
    | negSucc k =>
      rw [negSucc_zsmul, negSucc_zsmul, neg_mul, ← pos]
  exact ⟨act, fun h => h 1, fun h x => by rw [act, h, zero_mul]⟩

open Polynomial in
theorem illustrations (m : ℕ) (r : ZMod m) :
    (3 : ℤ) • (X^2 - 2*X + 4 : Polynomial ℤ) = 3*X^2 - 6*X + 12 ∧
    (2 : ℤ) • (!![1, 0, -2; 3, 5, 1; 0, -1, 4] : Matrix (Fin 3) (Fin 3) ℤ) =
      !![2, 0, -4; 6, 10, 2; 0, -2, 8] ∧ m • r = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [zsmul_eq_mul]
    norm_num
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.smul_apply]
  · rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem wellDefined (A : Type*) [Ring A] : ∃! c, HasChar A c := by
  classical
  have ex : ∃ c, HasChar A c := by
    by_cases h : ∃ k : ℕ, 0 < k ∧ (k : A) = 0
    · exact ⟨Nat.find h, (Nat.find_spec h).2,
        fun k hk he => ⟨(Nat.find_spec h).1, Nat.find_min' h ⟨hk,he⟩⟩⟩
    · exact ⟨0, Nat.cast_zero, fun k hk he => False.elim (h ⟨k,hk,he⟩)⟩
  obtain ⟨c,hc⟩ := ex
  refine ⟨c,hc,fun b hb => ?_⟩
  by_cases h : 0 < c
  · obtain ⟨hp,hl⟩ := hb.2 c h hc.1
    exact le_antisymm hl (hc.2 b hp hb.1).2
  by_cases hp : 0 < b
  · exact False.elim (h (hc.2 b hp hb.1).1)
  omega

theorem exampleValues (n : ℕ) (hn : 0 < n) :
    HasChar (ZMod n) n ∧ HasChar ℤ 0 ∧ (∀ A : Type, ∀ [Ring A], (1 : A) = 0 → HasChar A 1) := by
  refine ⟨⟨(ZMod.natCast_eq_zero_iff n n).mpr dvd_rfl, ?_⟩, ⟨by simp, ?_⟩, ?_⟩
  · exact fun k hk he => ⟨hn, Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k n).mp he)⟩
  · intro k hk he
    omega
  · intro A _ h
    exact ⟨by simpa using h, fun _ hk _ => ⟨by decide,hk⟩⟩

theorem division {c : ℕ} (h : HasChar R c) (n : ℤ) :
    n • (1 : R) = 0 ↔ (c : ℤ) ∣ n := by
  rw [zsmul_eq_mul, mul_one]
  constructor
  · intro hn
    by_cases hc : c = 0
    · subst c
      rw [Nat.cast_zero, zero_dvd_iff]
      by_contra ne
      have hp := Int.natAbs_pos.mpr ne
      have hv : (n.natAbs : R) = 0 := by
        rw [← Int.cast_natCast, Int.natCast_natAbs]
        rcases abs_choice n with h' | h'
        · rw [h', hn]
        · rw [h', Int.cast_neg, hn, neg_zero]
      exact (lt_irrefl 0) (h.2 _ hp hv).1
    have cp : (0 : ℤ) < c := by omega
    let r := n % (c : ℤ)
    have lo : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt cp)
    have hi : r < c := Int.emod_lt_of_pos _ cp
    have hr : (r.toNat : R) = 0 := by
      have eq : r = n - (c : ℤ) * (n / c) := Int.emod_def _ _
      rw [← Int.cast_natCast, Int.toNat_of_nonneg lo, eq, Int.cast_sub, Int.cast_mul,
        Int.cast_natCast, h.1, hn, zero_mul, sub_zero]
    apply Int.dvd_of_emod_eq_zero
    change r = 0
    by_contra ne
    have := (h.2 _ (by omega : 0 < r.toNat) hr).2
    omega
  · rintro ⟨q, rfl⟩
    rw [Int.cast_mul, Int.cast_natCast, h.1, zero_mul]

theorem finitePositive [Finite R] {c : ℕ} (h : HasChar R c) : 0 < c := by
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (k : R))
  have pos (x y : ℕ) (hlt : x < y) (eq : (x : R) = (y : R)) : 0 < c := by
    apply (h.2 (y-x) (by omega) _).1
    rw [Nat.cast_sub hlt.le, eq, sub_self]
  rcases hne.lt_or_gt with lt|gt
  · exact pos i j lt he
  · exact pos j i gt he.symm

theorem domain [IsDomain R] {c : ℕ} (h : HasChar R c) : c = 0 ∨ c.Prime := by
  by_cases hc : c = 0
  · exact Or.inl hc
  right
  have ne : c ≠ 1 := by
    rintro rfl
    exact one_ne_zero ((Nat.cast_one (R := R)).symm.trans h.1)
  by_contra np
  obtain ⟨a,b,ha,hb,e⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ c)).mp np
  have hp : 0 < a*b := e.symm ▸ Nat.pos_of_ne_zero hc
  have hz : (a : R) * b = 0 := by rw [← Nat.cast_mul, e, h.1]
  rcases mul_eq_zero.mp hz with za|zb
  · exact ha.not_ge (h.2 a (Nat.pos_of_mul_pos_right hp) za).2
  · exact hb.not_ge (h.2 b (Nat.pos_of_mul_pos_left hp) zb).2

open Finset in
lemma marked (p k : ℕ) (hk : 0 < k) :
    p.choose k * k = p * (p-1).choose (k-1) := by
  let U : Finset (Fin p) := univ
  let S := powersetCard k U
  have cardU : U.card = p := by simp [U]
  have first : (∑ A ∈ S, ∑ x ∈ U, if x ∈ A then 1 else 0) = S.card * k := by
    refine sum_const_nat fun A hA => ?_
    have h := mem_powersetCard.mp hA
    rw [← card_filter]
    have eq : U.filter (fun x => x ∈ A) = A := by ext x; simp [U]
    exact (congrArg Finset.card eq).trans h.2
  have second : (∑ x ∈ U, ∑ A ∈ S, if x ∈ A then 1 else 0) = U.card * (p-1).choose (k-1) := by
    refine sum_const_nat fun x hx => ?_
    rw [← card_filter]
    have count : (powersetCard (k-1) (U.erase x)).card = (p-1).choose (k-1) := by
      rw [card_powersetCard, card_erase_of_mem hx, cardU]
    refine Eq.trans ?_ count
    refine card_bij' (fun A _ => A.erase x) (fun B _ => insert x B) ?_ ?_ ?_ ?_
    · intro A h
      obtain ⟨hs,hm⟩ := mem_filter.mp h
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp hs
      exact mem_powersetCard.mpr ⟨erase_subset_erase x sub, by rw [card_erase_of_mem hm, sz]⟩
    · intro B h
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
      have ne : x ∉ B := fun h' => notMem_erase x U (sub h')
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, mem_insert_self _ _⟩
      rw [card_insert_of_notMem ne, sz, Nat.sub_add_cancel hk]
    · exact fun A h => insert_erase (mem_filter.mp h).2
    · intro B h
      exact erase_insert (fun h' => notMem_erase x U ((mem_powersetCard.mp h).1 h'))
  rw [sum_comm, second, show S.card = p.choose k by unfold S; rw [card_powersetCard, cardU],
      cardU] at first
  exact first.symm

theorem middle {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hlt : k < p) :
    p ∣ p.choose k := by
  have div : p ∣ p.choose k * k := ⟨_, marked p k hk⟩
  exact (hp.dvd_mul.mp div).resolve_right (fun h => hlt.not_ge (Nat.le_of_dvd hk h))

theorem once {A : Type*} [CommRing A] {p : ℕ} (h : HasChar A p) (hp : p.Prime)
    (x y : A) : (x+y)^p = x^p + y^p := by
  rw [add_pow, Finset.sum_eq_add p 0 hp.ne_zero]
  · simp
  · intro k hk hkp
    have hlt : k < p := by have := Finset.mem_range.mp hk; omega
    obtain ⟨m,he⟩ := middle hp (Nat.pos_of_ne_zero hkp.2) hlt
    rw [he, Nat.cast_mul, h.1, zero_mul, mul_zero]
  · simp
  · simp

theorem additive {A : Type*} [CommRing A] {p : ℕ} (h : HasChar A p) (hp : p.Prime)
    (a b : A) (n : ℕ) : (a+b)^(p^n) = a^(p^n) + b^(p^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ p, pow_mul, ih, once h hp, pow_mul, pow_mul]

theorem expansion {A : Type*} [CommRing A] {p : ℕ} (h : HasChar A p) (hp : p.Prime)
    (a b : A) (n : ℕ) : (a+b)^(p^n) = a^(p^n) + b^(p^n) := by
  cases n with
  | zero => simp
  | succ n => exact additive h hp a b (n+1)

end Arche.RingCharacteristic
