import Mathlib.GroupTheory.Sylow
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevGrpClassificationSimpleUpToWhichResist1.Union
open Set Subgroup
variable {G : Type*} [Group G] [Finite G] {p a : ℕ}

def family (G : Type*) [Group G] (m : ℕ) : Set (Subgroup G) :=
  {H | Nat.card H = m}

def occupied (G : Type*) [Group G] (m : ℕ) : Set G :=
  ⋃ H ∈ family G m, ((H : Set G) \ {1})

lemma overlap (hp : p.Prime) {H K : Subgroup G}
    (h : Nat.card H = p^a) (k : Nat.card K = p^a) (ne : H ≠ K) :
    Nat.card ↥(H ⊓ K) ≤ p^(a-1) := by
  have lt : H ⊓ K < H := lt_of_le_of_ne inf_le_left fun eq =>
    ne (Subgroup.eq_of_le_of_card_ge (inf_eq_left.mp eq) (by rw [k,h]))
  have hd := Subgroup.card_dvd_of_le lt.le
  have hl := Subgroup.card_lt_of_lt lt
  rw [h] at hd hl
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow hp).mp hd
  have ine : i ≠ a := by rintro rfl; omega
  rw [he]
  exact Nat.pow_le_pow_right hp.pos (by omega)

lemma exact_count (hp : p.Prime) :
    (occupied G p).ncard = (family G p).ncard * (p-1) := by
  classical
  have hf := (family G p).toFinite
  unfold occupied
  rw [hf.ncard_biUnion (by intros; exact Set.toFinite _),
    finsum_mem_eq_finite_toFinset_sum (fun i : Subgroup G => ((i : Set G) \ {1}).ncard) hf]
  · rw [ncard_eq_toFinset_card _ hf, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun H hH => ?_
    have he : Nat.card H = p := hf.mem_toFinset.mp hH
    rw [Set.ncard_sdiff_singleton_of_mem (show (1 : G) ∈ (H : Set G) from H.one_mem),
      ← Nat.card_coe_set_eq]
    exact congrArg (fun n => n - 1) he
  · intro H h K k ne
    have h1 := overlap (a := 1) hp (H := H) (K := K)
      (by rw [pow_one]; exact h) (by rw [pow_one]; exact k) ne
    have h2 : ((↑(H ⊓ K) : Set G)).ncard ≤ 1 := by
      rw [← Nat.card_coe_set_eq]
      rw [Nat.sub_self, pow_zero] at h1
      exact h1
    apply Set.disjoint_left.mpr
    intro x hx hx'
    exact hx.2 (((Set.ncard_le_one (Set.toFinite _)).mp h2) x ⟨hx.1,hx'.1⟩ 1 (one_mem _))

theorem certificate (G : Type*) [Group G] [Finite G] (hp : p.Prime)
    (_ha : 1 ≤ a) {k : ℕ} (hk : (family G (p^a)).ncard = k) (hk1 : 1 < k) :
    2*p^a - p^(a-1) - 1 ≤ (occupied G (p^a)).ncard ∧
    (a = 1 → (occupied G (p^a)).ncard = k*(p-1)) ∧
    ∀ q b : ℕ, q.Prime → p ≠ q → Disjoint (occupied G (p^a)) (occupied G (q^b)) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨H,h,K,j,ne⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp (hk.symm ▸ hk1 : 1 < (family G (p^a)).ncard)
    have hH : Nat.card H = p^a := h
    have hK : Nat.card K = p^a := j
    have hs : ((H : Set G) ∪ K) \ {1} ⊆ occupied G (p^a) := by
      rintro x ⟨hx,hx'⟩
      rcases hx with u|u
      · exact mem_biUnion h ⟨u,hx'⟩
      · exact mem_biUnion j ⟨u,hx'⟩
    apply le_trans _ (Set.ncard_le_ncard hs)
    rw [Set.ncard_sdiff_singleton_of_mem (show (1 : G) ∈ ((H : Set G) ∪ K) from Or.inl H.one_mem)]
    have eq := Set.ncard_union_add_ncard_inter (H : Set G) (K : Set G)
    rw [← Subgroup.coe_inf, ← Nat.card_coe_set_eq (↑(H ⊓ K) : Set G),
      ← Nat.card_coe_set_eq (H : Set G), ← Nat.card_coe_set_eq (K : Set G)] at eq
    change _ + Nat.card ↥(H ⊓ K) = Nat.card H + Nat.card K at eq
    have bound := overlap hp hH hK ne
    omega
  · rintro rfl
    rw [pow_one] at hk ⊢
    rw [exact_count hp,hk]
  · intro q b hq ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨H,h,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨K,j,hy⟩ := mem_iUnion₂.mp hy
    have co : (Nat.card H).Coprime (Nat.card K) := by
      rw [show Nat.card H = p^a from h,show Nat.card K = q^b from j]
      exact ((Nat.coprime_primes hp hq).mpr ne).pow a b
    exact hx.2 (Subgroup.disjoint_def.mp (disjoint_of_coprime_natCard co) hx.1 hy.1)

end Arche.Lessons.Astra.ClaimsDevGrpClassificationSimpleUpToWhichResist1.Union
