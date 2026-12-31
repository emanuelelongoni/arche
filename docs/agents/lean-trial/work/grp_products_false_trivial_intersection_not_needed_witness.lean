import Mathlib

namespace Trial

open scoped Pointwise
open QuaternionGroup SemidirectProduct Subgroup

abbrev Q8 := QuaternionGroup 2

/-- The generator \(i = a^{1}\) of \(\langle i \rangle\) in \(Q_{8} = \) `QuaternionGroup 2`. -/
def iQ : Q8 := a 1

/-- The generator \(j = x\) of \(\langle j \rangle\). -/
def jQ : Q8 := xa 0

def N : Subgroup Q8 := zpowers iQ
def H : Subgroup Q8 := zpowers jQ

lemma card_Q8 : Nat.card Q8 = 8 := by
  rw [Nat.card_eq_fintype_card, QuaternionGroup.card]

lemma order_i : orderOf iQ = 4 := by
  simp [iQ]

lemma order_j : orderOf jQ = 4 := by
  simp [jQ]

lemma card_N : Nat.card N = 4 := by
  unfold N
  rw [Nat.card_zpowers, order_i]

lemma card_H : Nat.card H = 4 := by
  unfold H
  rw [Nat.card_zpowers, order_j]

lemma finite_N : Finite N :=
  Nat.finite_of_card_ne_zero (by rw [card_N]; norm_num)

lemma finite_H : Finite H :=
  Nat.finite_of_card_ne_zero (by rw [card_H]; norm_num)

lemma index_N : N.index = 2 := by
  have := finite_N
  rw [index_eq_card_div, card_Q8, card_N]

lemma index_H : H.index = 2 := by
  have := finite_H
  rw [index_eq_card_div, card_Q8, card_H]

instance N_normal : N.Normal :=
  normal_of_index_eq_two index_N

instance H_normal : H.Normal :=
  normal_of_index_eq_two index_H

/-- Conjugation action of \(H\) on the normal subgroup \(N\). -/
def φ : H →* MulAut N :=
  MulAut.conjNormal.comp H.subtype

/-- \(\mu(n,h) = nh\). -/
def μ : N ⋊[φ] H →* Q8 :=
  lift N.subtype H.subtype (by
    intro h
    ext n
    simp [φ, MulAut.conj_apply, MulAut.conjNormal_apply])

lemma μ_apply (p : N ⋊[φ] H) : μ p = (p.left : Q8) * (p.right : Q8) :=
  rfl

lemma i_sq : iQ ^ 2 = a 2 := by
  change a 1 * a 1 = a 2
  simp
  norm_num

lemma j_sq : jQ ^ 2 = a 2 := by
  simp [jQ, xa_sq]

lemma i_sq_eq_j_sq : iQ ^ 2 = jQ ^ 2 := by
  rw [i_sq, j_sq]

lemma i2_mem_N : iQ ^ 2 ∈ N :=
  npow_mem_zpowers iQ 2

lemma j2_mem_H : jQ ^ 2 ∈ H :=
  npow_mem_zpowers jQ 2

lemma i2_mem_H : iQ ^ 2 ∈ H := by
  rw [i_sq_eq_j_sq]; exact j2_mem_H

lemma a_zpow (k : ℤ) : (a 1 : Q8) ^ k = a k := by
  cases k with
  | ofNat n =>
    simp [a_one_pow]
  | negSucc n =>
    rw [zpow_negSucc, a_one_pow]
    apply inv_eq_of_mul_eq_one_left
    simp [a_mul_a, Int.cast_negSucc]

lemma a_ne_xa (i j : ZMod 4) : (a i : Q8) ≠ xa j := by
  rintro ⟨⟩

lemma mem_N {x : Q8} : x ∈ N ↔ ∃ k : ZMod 4, x = a k := by
  constructor
  · intro hx
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hx
    refine ⟨k, ?_⟩
    simp [iQ, a_zpow]
  · rintro ⟨k, rfl⟩
    have : a k = iQ ^ k.val := by
      simp [iQ, a_one_pow]
    rw [this]
    exact npow_mem_zpowers iQ k.val

lemma j_pow_3 : jQ ^ 3 = xa 2 := by
  calc
    jQ ^ 3 = jQ * jQ ^ 2 := pow_succ' _ _
    _ = xa 0 * a 2 := by simp [jQ]
    _ = xa 2 := by simp

lemma mem_H {x : Q8} : x ∈ H ↔ x = 1 ∨ x = xa 0 ∨ x = a 2 ∨ x = xa 2 := by
  constructor
  · intro hx
    have hxFin : IsOfFinOrder jQ := isOfFinOrder_of_finite jQ
    have hx' := (hxFin.mem_zpowers_iff_mem_range_orderOf (y := x)).mp hx
    rw [order_j] at hx'
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx'
    rw [Finset.mem_range] at hn
    interval_cases n
    · exact Or.inl (pow_zero _)
    · exact Or.inr (Or.inl (by simp [jQ]))
    · exact Or.inr (Or.inr (Or.inl j_sq))
    · exact Or.inr (Or.inr (Or.inr j_pow_3))
  · rintro (rfl | rfl | rfl | rfl)
    · exact one_mem _
    · simp [H, jQ]
    · simp [H, j_sq.symm]
    · simp [H, j_pow_3.symm]

lemma one_ne_i2 : (1 : Q8) ≠ iQ ^ 2 := by
  intro h
  have : orderOf iQ ∣ 2 := orderOf_dvd_of_pow_eq_one h.symm
  rw [order_i] at this
  omega

lemma inf_eq : (N ⊓ H : Set Q8) = {1, iQ ^ 2} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro ⟨hxN, hxH⟩
    obtain ⟨k, rfl⟩ := mem_N.mp hxN
    rcases mem_H.mp hxH with h | h | h | h
    · exact Or.inl h
    · exact (a_ne_xa k 0 h).elim
    · refine Or.inr ?_
      simpa [i_sq] using h
    · exact (a_ne_xa k 2 h).elim
  · rintro (rfl | rfl)
    · exact ⟨one_mem _, one_mem _⟩
    · exact ⟨i2_mem_N, i2_mem_H⟩

lemma card_inf : Nat.card ↥(N ⊓ H) = 2 := by
  change Nat.card ↥(N ⊓ H : Set Q8) = 2
  rw [Nat.card_coe_set_eq, inf_eq]
  have hne : (1 : Q8) ∉ ({iQ ^ 2} : Set Q8) := by
    simp [one_ne_i2]
  rw [Set.ncard_insert_of_notMem hne, Set.ncard_singleton]

lemma card_mul_formula {G : Type*} [Group G] (A B : Subgroup G) [B.Normal] [Finite A] [Finite B] :
    Nat.card (↑A * ↑B : Set G) = Nat.card A * Nat.card B / Nat.card ↥(A ⊓ B) := by
  have : Finite ↥(A ⊓ B) :=
    Finite.of_injective (inclusion (inf_le_left : A ⊓ B ≤ A)) (inclusion_injective _)
  have hdiv : Nat.card ↥(A ⊓ B) ∣ Nat.card A := card_dvd_of_le inf_le_left
  have hpos : Nat.card ↥(A ⊓ B) ≠ 0 := Nat.card_pos.ne'
  let f : A →* G ⧸ B := (QuotientGroup.mk' B).comp A.subtype
  have hker_f : f.ker = B.subgroupOf A := by
    ext a
    constructor
    · intro ha
      exact (QuotientGroup.eq_one_iff (a : G)).1 (MonoidHom.mem_ker.1 ha)
    · intro ha
      exact MonoidHom.mem_ker.2 ((QuotientGroup.eq_one_iff (a : G)).2 ha)
  have hcard_ker : Nat.card f.ker = Nat.card ↥(A ⊓ B) := by
    rw [hker_f]
    refine (Nat.card_congr
      (equivMapOfInjective (B.subgroupOf A) A.subtype A.subtype_injective).toEquiv).trans ?_
    rw [subgroupOf_map_subtype, inf_comm]
  have himage :
      ((A : Set G).image (↑) : Set (G ⧸ B)) = Set.range f := by
    ext x
    simp [f, Set.mem_image, Set.mem_range]
  have hcard_im : Nat.card ((A : Set G).image (↑) : Set (G ⧸ B)) = Nat.card f.range := by
    rw [himage]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
  have hrange : Nat.card f.range = Nat.card A / Nat.card ↥(A ⊓ B) := by
    have hf := Subgroup.card_ker_mul_card_range f
    rw [hcard_ker, mul_comm] at hf
    exact Nat.eq_div_of_mul_eq_left hpos hf
  rw [card_mul_eq_card_subgroup_mul_card_quotient B (A : Set G), hcard_im, hrange,
    mul_comm (Nat.card A), Nat.mul_div_assoc _ hdiv]

lemma card_NH :
    Nat.card (↑N * ↑H : Set Q8) = Nat.card N * Nat.card H / Nat.card ↥(N ⊓ H) := by
  have := finite_N
  have := finite_H
  exact card_mul_formula N H

lemma card_N_mul_H : Nat.card N * Nat.card H = 16 := by
  rw [card_N, card_H]

lemma card_NH_num : Nat.card N * Nat.card H / Nat.card ↥(N ⊓ H) = 8 := by
  rw [card_N, card_H, card_inf]

lemma NH_univ : (↑N * ↑H : Set Q8) = Set.univ := by
  refine Set.Finite.eq_of_subset_of_card_le (Set.toFinite (Set.univ : Set Q8))
    (Set.subset_univ _) ?_
  have : Nat.card (Set.univ : Set Q8) = Nat.card Q8 :=
    Nat.card_congr (Equiv.Set.univ Q8)
  rw [this, card_Q8, card_NH, card_NH_num]

lemma card_semidirect : Nat.card (N ⋊[φ] H) = 16 := by
  rw [SemidirectProduct.card, card_N, card_H]

lemma not_iso : ¬ Nonempty (Q8 ≃* N ⋊[φ] H) := by
  rintro ⟨e⟩
  have h : Nat.card Q8 = Nat.card (N ⋊[φ] H) := Nat.card_congr e.toEquiv
  rw [card_Q8, card_semidirect] at h
  cases h

def i2N : N := ⟨iQ ^ 2, i2_mem_N⟩
def j2H : H := ⟨jQ ^ 2, j2_mem_H⟩

lemma μ_i2_one : μ ⟨i2N, 1⟩ = iQ ^ 2 := by
  simp [μ_apply, i2N]

lemma μ_one_j2 : μ ⟨1, j2H⟩ = iQ ^ 2 := by
  simp [μ_apply, j2H, i_sq_eq_j_sq]

lemma μ_pairs_ne : (⟨i2N, 1⟩ : N ⋊[φ] H) ≠ ⟨1, j2H⟩ := by
  intro h
  have : (i2N : Q8) = 1 := by
    simpa using congrArg (fun p : N ⋊[φ] H => (p.left : Q8)) h
  exact one_ne_i2 this.symm

lemma μ_same_image : μ ⟨i2N, 1⟩ = μ ⟨1, j2H⟩ :=
  μ_i2_one.trans μ_one_j2.symm

lemma μ_not_injective : ¬ Function.Injective μ := by
  intro hinj
  exact μ_pairs_ne (hinj μ_same_image)

lemma μ_surjective : Function.Surjective μ := by
  intro g
  have hg : g ∈ (↑N * ↑H : Set Q8) := by
    rw [NH_univ]; trivial
  obtain ⟨n, hn, h, hh, rfl⟩ := Set.mem_mul.mp hg
  refine ⟨⟨⟨n, hn⟩, ⟨h, hh⟩⟩, ?_⟩
  simp [μ_apply]

lemma mem_ker_μ (p : N ⋊[φ] H) :
    p ∈ μ.ker ↔ ∃ x : ↥(N ⊓ H), (p.left : Q8) = (x : Q8)⁻¹ ∧ (p.right : Q8) = (x : Q8) := by
  constructor
  · intro hp
    rw [MonoidHom.mem_ker, μ_apply] at hp
    have hprod : (p.left : Q8) * (p.right : Q8) = 1 := hp
    have hlr : (p.left : Q8) = (p.right : Q8)⁻¹ := (mul_eq_one_iff_eq_inv).mp hprod
    have hrl : (p.right : Q8) = (p.left : Q8)⁻¹ := by rw [hlr, inv_inv]
    have hrN : (p.right : Q8) ∈ N := by
      rw [hrl]
      exact inv_mem (p.left).property
    have hx : (p.right : Q8) ∈ N ⊓ H := ⟨hrN, (p.right).property⟩
    exact ⟨⟨p.right, hx⟩, hlr, rfl⟩
  · rintro ⟨x, hl, hr⟩
    rw [MonoidHom.mem_ker, μ_apply, hl, hr]
    simp

/-- The copy of \(N \cap H\) inside \(\ker\mu\), sending \(x\) to the pair \((x^{-1}, x)\). -/
def pairOf : ↥(N ⊓ H) →* μ.ker where
  toFun x :=
    ⟨⟨⟨(x : Q8)⁻¹, inv_mem ((inf_le_left : N ⊓ H ≤ N) x.property)⟩,
      ⟨(x : Q8), (inf_le_right : N ⊓ H ≤ H) x.property⟩⟩, by
      rw [MonoidHom.mem_ker, μ_apply]
      simp⟩
  map_one' := by
    apply Subtype.ext
    ext <;> simp
  map_mul' x y := by
    apply Subtype.ext
    ext
    · change ((x * y : Q8)⁻¹) =
        (x : Q8)⁻¹ * (φ ⟨(x : Q8), (inf_le_right : N ⊓ H ≤ H) x.property⟩
          ⟨(y : Q8)⁻¹, inv_mem ((inf_le_left : N ⊓ H ≤ N) y.property)⟩ : Q8)
      simp [φ, MulAut.conjNormal_apply]
      group
    · simp

lemma pairOf_bijective : Function.Bijective pairOf := by
  constructor
  · intro x y h
    apply Subtype.ext
    have := congrArg (fun z : μ.ker => ((z : N ⋊[φ] H).right : Q8)) h
    simpa [pairOf] using this
  · intro p
    obtain ⟨x, hl, hr⟩ := (mem_ker_μ p).mp p.property
    refine ⟨x, ?_⟩
    apply Subtype.ext
    apply SemidirectProduct.ext
    · apply Subtype.ext
      simpa [pairOf] using hl.symm
    · apply Subtype.ext
      simpa [pairOf] using hr.symm

noncomputable def kerCopy : ↥(N ⊓ H) ≃* μ.ker :=
  MulEquiv.ofBijective pairOf pairOf_bijective

lemma card_ker : Nat.card μ.ker = 2 := by
  rw [← Nat.card_congr kerCopy.toEquiv, card_inf]

noncomputable def quotientIso : (N ⋊[φ] H) ⧸ μ.ker ≃* Q8 :=
  QuotientGroup.quotientKerEquivOfSurjective μ μ_surjective

lemma false_claim_fails :
    ¬ ∀ (G : Type) [Group G] (N' H' : Subgroup G) [N'.Normal],
        (N' : Set G) * (H' : Set G) = Set.univ →
        Nonempty (G ≃* N' ⋊[MulAut.conjNormal.comp H'.subtype] H') := by
  intro h
  exact not_iso (h Q8 N H NH_univ)

theorem main :
    orderOf iQ = 4 ∧
    orderOf jQ = 4 ∧
    Nat.card N = 4 ∧
    Nat.card H = 4 ∧
    N.index = 2 ∧
    N.Normal ∧
    iQ ^ 2 = a 2 ∧
    jQ ^ 2 = a 2 ∧
    iQ ^ 2 = jQ ^ 2 ∧
    (N ⊓ H : Set Q8) = {1, iQ ^ 2} ∧
    Nat.card ↥(N ⊓ H) = 2 ∧
    Nat.card (↑N * ↑H : Set Q8) = Nat.card N * Nat.card H / Nat.card ↥(N ⊓ H) ∧
    Nat.card N * Nat.card H = 16 ∧
    Nat.card N * Nat.card H / Nat.card ↥(N ⊓ H) = 8 ∧
    (↑N * ↑H : Set Q8) = Set.univ ∧
    Nat.card (N ⋊[φ] H) = 16 ∧
    ¬ Nonempty (Q8 ≃* N ⋊[φ] H) ∧
    (∀ p : N ⋊[φ] H, μ p = (p.left : Q8) * (p.right : Q8)) ∧
    μ ⟨i2N, 1⟩ = iQ ^ 2 ∧
    μ ⟨1, j2H⟩ = iQ ^ 2 ∧
    μ ⟨i2N, 1⟩ = μ ⟨1, j2H⟩ ∧
    (⟨i2N, 1⟩ : N ⋊[φ] H) ≠ ⟨1, j2H⟩ ∧
    ¬ Function.Injective μ ∧
    Function.Surjective μ ∧
    (∀ p : N ⋊[φ] H,
      p ∈ μ.ker ↔ ∃ x : ↥(N ⊓ H),
        (p.left : Q8) = (x : Q8)⁻¹ ∧ (p.right : Q8) = (x : Q8)) ∧
    Nonempty ((N ⋊[φ] H) ⧸ μ.ker ≃* Q8) ∧
    Nonempty (μ.ker ≃* ↥(N ⊓ H)) ∧
    Nat.card μ.ker = 2 ∧
    ¬ ∀ (G : Type) [Group G] (N' H' : Subgroup G) [N'.Normal],
        (N' : Set G) * (H' : Set G) = Set.univ →
        Nonempty (G ≃* N' ⋊[MulAut.conjNormal.comp H'.subtype] H') :=
  ⟨order_i, order_j, card_N, card_H, index_N, N_normal, i_sq, j_sq, i_sq_eq_j_sq, inf_eq, card_inf,
    card_NH, card_N_mul_H, card_NH_num, NH_univ,
    card_semidirect, not_iso, μ_apply, μ_i2_one, μ_one_j2, μ_same_image, μ_pairs_ne,
    μ_not_injective, μ_surjective, mem_ker_μ, ⟨quotientIso⟩, ⟨kerCopy.symm⟩, card_ker,
    false_claim_fails⟩

end Trial
