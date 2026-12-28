import Mathlib

/-! Certificates for worked solutions: `use-the-smallest-prime-divisor.03-10`. -/

namespace Arche.Lessons.Sol.L8.B83

open Subgroup

/-! ### Helpers -/

lemma card_aut_of_prime {H : Type*} [Group H] {p : ℕ} [Fact p.Prime] (h : Nat.card H = p) :
    Nat.card (MulAut H) = p - 1 := by
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [h]; exact (Fact.out : p.Prime).ne_zero)
  have : IsCyclic H := isCyclic_of_prime_card h
  rw [IsCyclic.card_mulAut, h, Nat.totient_prime Fact.out]

/-- A normal subgroup whose automorphism group has order prime to `|G|` is central. -/
lemma le_center_of_coprime {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (h : Nat.Coprime (Nat.card G) (Nat.card (MulAut N))) :
    N ≤ center G ∧ ∀ g n : G, n ∈ N → g * n * g⁻¹ = n := by
  have htriv : ∀ g : G, MulAut.conjNormal (H := N) g = 1 := by
    intro g
    have h1 : Nat.card (MulAut.conjNormal (H := N)).range ∣ Nat.card G :=
      card_range_dvd _
    have h2 : Nat.card (MulAut.conjNormal (H := N)).range ∣ Nat.card (MulAut N) :=
      card_subgroup_dvd_card _
    have h3 : Nat.card (MulAut.conjNormal (H := N)).range = 1 :=
      Nat.eq_one_of_dvd_coprimes h h1 h2
    have h4 := card_eq_one.1 h3
    have : MulAut.conjNormal (H := N) g ∈ (MulAut.conjNormal (H := N)).range := ⟨g, rfl⟩
    rwa [h4, mem_bot] at this
  have hfix : ∀ g n : G, n ∈ N → g * n * g⁻¹ = n := by
    intro g n hn
    have := congrArg (fun f : MulAut N => (f ⟨n, hn⟩ : G)) (htriv g)
    simpa [MulAut.conjNormal_apply] using this
  refine ⟨fun n hn => mem_center_iff.2 fun g => ?_, hfix⟩
  have := hfix g n hn
  calc g * n = g * n * g⁻¹ * g := by group
    _ = n * g := by rw [this]

/-- A subgroup whose order is prime to `|Aut K|` centralises the normal subgroup `K`. -/
lemma le_center_of_coprime_aux (G : Type*) [Group G] (K P : Subgroup G) (hK : K.Normal)
    (h : Nat.Coprime (Nat.card P) (Nat.card (MulAut K))) :
    ∀ x ∈ P, ∀ k ∈ K, x * k = k * x := by
  intro x hx k hk
  let φ : P →* MulAut K := (MulAut.conjNormal (H := K)).comp P.subtype
  have h1 : Nat.card φ.range = 1 :=
    Nat.eq_one_of_dvd_coprimes h (card_range_dvd _) (card_subgroup_dvd_card _)
  have h2 : φ ⟨x, hx⟩ = 1 := by
    have : φ ⟨x, hx⟩ ∈ φ.range := ⟨_, rfl⟩
    rwa [card_eq_one.1 h1, mem_bot] at this
  have h3 := congrArg (fun f : MulAut K => (f ⟨k, hk⟩ : G)) h2
  have h4 : x * k * x⁻¹ = k := by simpa [φ, MulAut.conjNormal_apply] using h3
  exact mul_inv_eq_iff_eq_mul.1 h4

/-- Sylow count: it divides the index and is `1` mod `p`. -/
lemma sylow_count {G : Type*} [Group G] [Finite G] (p k m : ℕ) [Fact p.Prime]
    (h : Nat.card G = p ^ k * m) (hm : ¬ p ∣ m) (P : Sylow p G) :
    Nat.card P = p ^ k ∧ Nat.card (Sylow p G) ∣ m ∧ Nat.card (Sylow p G) % p = 1 := by
  have hp : p.Prime := Fact.out
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  have hc : Nat.card P = p ^ k := by
    rw [P.card_eq_multiplicity, h, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm0]
    simp [hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hm]
  refine ⟨hc, ?_, ?_⟩
  · have hi : (P : Subgroup G).index = m := by
      have := (P : Subgroup G).card_mul_index
      rw [hc, h] at this
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) this
    exact hi ▸ P.card_dvd_index
  · have := card_sylow_modEq_one p G
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at this
    exact this

lemma normal_of_count_one {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (h : Nat.card (Sylow p G) = 1) (P : Sylow p G) : (P : Subgroup G).Normal := by
  have := (Nat.card_eq_one_iff_unique.1 h).1
  exact P.normal_of_subsingleton

lemma cyclic_of_comm_squarefree {G : Type*} [Group G] [Finite G]
    (hc : ∀ a b : G, a * b = b * a) (h : Squarefree (Nat.card G)) : IsCyclic G := by
  let : CommGroup G := { ‹Group G› with mul_comm := hc }
  have := IsZGroup.of_squarefree h
  infer_instance

lemma card_quot {G : Type*} [Group G] [Finite G] (N : Subgroup G) (a b : ℕ) (ha : 0 < a)
    (h : Nat.card G = a * b) (hN : Nat.card N = a) : Nat.card (G ⧸ N) = b := by
  have := card_eq_card_quotient_mul_card_subgroup N
  rw [h, hN, mul_comm] at this
  exact (Nat.eq_of_mul_eq_mul_right ha this).symm

/-- A group of order 15: both Sylow counts are `1`, and the group is cyclic. -/
lemma order15 {G : Type*} [Group G] (h : Nat.card G = 15) :
    Nat.card (Sylow 3 G) = 1 ∧ Nat.card (Sylow 5 G) = 1 ∧ IsCyclic G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨P⟩ : Nonempty (Sylow 3 G) := inferInstance
  obtain ⟨Q⟩ : Nonempty (Sylow 5 G) := inferInstance
  obtain ⟨-, d3, m3⟩ := sylow_count 3 1 5 (by rw [h]; norm_num) (by norm_num) P
  obtain ⟨hQ, d5, m5⟩ := sylow_count 5 1 3 (by rw [h]; norm_num) (by norm_num) Q
  have n3 : Nat.card (Sylow 3 G) = 1 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).1 d3 with e | e
    · exact e
    · rw [e] at m3; norm_num at m3
  have n5 : Nat.card (Sylow 5 G) = 1 := by
    rcases (Nat.dvd_prime Nat.prime_three).1 d5 with e | e
    · exact e
    · rw [e] at m5; norm_num at m5
  refine ⟨n3, n5, ?_⟩
  have := normal_of_count_one n5 Q
  have hQ5 : Nat.card (Q : Subgroup G) = 5 := by simpa using hQ
  have hQc : (Q : Subgroup G) ≤ center G :=
    (le_center_of_coprime (Q : Subgroup G) (by rw [card_aut_of_prime hQ5, h]; decide)).1
  have hq : Nat.card (G ⧸ (Q : Subgroup G)) = 3 := card_quot _ 5 3 (by norm_num) (by rw [h]) hQ5
  have : IsCyclic (G ⧸ (Q : Subgroup G)) := isCyclic_of_prime_card hq
  have comm := (commGroupOfCyclicCenterQuotient (QuotientGroup.mk' (Q : Subgroup G))
    (by rw [QuotientGroup.ker_mk']; exact hQc)).mul_comm
  exact cyclic_of_comm_squarefree comm (by
    rw [h, show (15 : ℕ) = 3 * 5 from rfl, Nat.squarefree_mul_iff]
    exact ⟨by norm_num, Nat.prime_three.squarefree, (by norm_num : Nat.Prime 5).squarefree⟩)

lemma inf_eq_bot_of_coprime' {G : Type*} [Group G] (P Q : Subgroup G) (a b : ℕ)
    (hP : Nat.card P = a) (hQ : Nat.card Q = b) (h : Nat.Coprime a b) : P ⊓ Q = ⊥ :=
  disjoint_iff.1 (disjoint_of_coprime_natCard (by rw [hP, hQ]; exact h))

/-- Two normal subgroups of coprime orders whose orders multiply to `|G|`: `G ≃ P × Q`. -/
lemma internal_prod {G : Type*} [Group G] [Finite G] (P Q : Subgroup G) [P.Normal] [Q.Normal]
    (a b : ℕ) (hP : Nat.card P = a) (hQ : Nat.card Q = b) (h : Nat.Coprime a b)
    (hG : Nat.card G = a * b) :
    (∀ x ∈ P, ∀ y ∈ Q, x * y = y * x) ∧
    (Set.image2 (· * ·) (P : Set G) (Q : Set G) = Set.univ) ∧ Nonempty (G ≃* P × Q) := by
  have hbot := inf_eq_bot_of_coprime' P Q a b hP hQ h
  have hcomm : ∀ x ∈ P, ∀ y ∈ Q, x * y = y * x := fun x hx y hy =>
    commute_of_normal_of_disjoint P Q inferInstance inferInstance (disjoint_iff.2 hbot) x y hx hy
  let f : P × Q →* G := MonoidHom.noncommCoprod P.subtype Q.subtype
    (fun x y => hcomm _ x.2 _ y.2)
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    rintro ⟨x, y⟩ e
    have e' : (x : G) * (y : G) = 1 := e
    have hx : (x : G) ∈ P ⊓ Q :=
      ⟨x.2, by rw [eq_inv_of_mul_eq_one_left e']; exact Q.inv_mem y.2⟩
    rw [hbot, mem_bot] at hx
    rw [hx, one_mul] at e'
    exact Prod.ext (Subtype.ext hx) (Subtype.ext e')
  have hb : Function.Bijective f :=
    (Nat.bijective_iff_injective_and_card f).2 ⟨hf, by rw [Nat.card_prod, hP, hQ, hG]⟩
  refine ⟨hcomm, ?_, ⟨(MulEquiv.ofBijective f hb).symm⟩⟩
  rw [Set.eq_univ_iff_forall]
  intro g
  obtain ⟨⟨x, y⟩, e⟩ := hb.2 g
  exact ⟨x, x.2, y, y.2, e⟩

/-! ### 03: normal subgroups of order 3 in groups of order 63 and 30 -/

/-- `x.tech.use-the-smallest-prime-divisor.03.solution`. -/
theorem sol03 :
    (∀ (G : Type*) [Group G], Nat.card G = 63 → ∀ N : Subgroup G, N.Normal → Nat.card N = 3 →
      Nat.card (MulAut N) = 2 ∧ Nat.gcd 63 2 = 1 ∧ (∀ g n : G, n ∈ N → g * n * g⁻¹ = n) ∧
      N ≤ center G) ∧
    (let N : Subgroup (DihedralGroup 15) := zpowers (DihedralGroup.r 5)
     let C : Subgroup (DihedralGroup 15) := zpowers (DihedralGroup.r 1)
     Nat.card (DihedralGroup 15) = 30 ∧ Nat.card N = 3 ∧ N ≤ C ∧ IsCyclic C ∧ C.Normal ∧
     (∀ M : Subgroup (DihedralGroup 15), M ≤ C → Nat.card M = 3 → M = N) ∧ N.Normal ∧
     DihedralGroup.sr 0 * DihedralGroup.r 5 * (DihedralGroup.sr 0)⁻¹ =
       (DihedralGroup.r (-5) : DihedralGroup 15) ∧
     (DihedralGroup.r (-5) : DihedralGroup 15) ≠ DihedralGroup.r 5 ∧
     ¬ N ≤ center (DihedralGroup 15) ∧ Nat.card (MulAut N) = 2 ∧ Nat.gcd 30 2 = 2 ∧
     ∀ n ∈ N, DihedralGroup.sr 0 * n * (DihedralGroup.sr 0)⁻¹ = n⁻¹) := by
  refine ⟨?_, ?_⟩
  · intro G _ h N hN h3
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have ha : Nat.card (MulAut N) = 2 := card_aut_of_prime h3
    obtain ⟨c, f⟩ := le_center_of_coprime N (by rw [ha, h]; decide)
    exact ⟨ha, by decide, f, c⟩
  · intro N C
    have h3 : Nat.card N = 3 := by
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (by decide) (by decide)
    have hC : C.index = 2 := by
      have h15 : Nat.card C = 15 := by rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]
      have := C.card_mul_index
      rw [h15, DihedralGroup.nat_card] at this
      omega
    have hCn : C.Normal := normal_of_index_eq_two hC
    have hNC : N ≤ C := by
      rw [zpowers_le]
      exact mem_zpowers_iff.2 ⟨5, by rw [DihedralGroup.r_one_zpow]; rfl⟩
    have huniq : ∀ M : Subgroup (DihedralGroup 15), M ≤ C → Nat.card M = 3 → M = N := by
      intro M hM hM3
      have key : ∀ x ∈ M, x ∈ N := by
        intro x hx
        obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 (hM hx)
        have h1 : (⟨_, hx⟩ : M) ^ 3 = 1 := hM3 ▸ pow_card_eq_one'
        have h2 : ((DihedralGroup.r 1 : DihedralGroup 15) ^ k) ^ 3 = 1 :=
          congrArg Subtype.val h1
        have h4 : ∀ i : ZMod 15, (DihedralGroup.r i : DihedralGroup 15) ^ 3 = 1 →
            i = 0 ∨ i = 5 ∨ i = 5 * 2 := by decide
        rw [DihedralGroup.r_one_zpow] at h2 ⊢
        rcases h4 _ h2 with e | e | e <;> rw [e]
        · exact N.one_mem
        · exact mem_zpowers _
        · have : (DihedralGroup.r (5 * 2) : DihedralGroup 15) = DihedralGroup.r 5 ^ 2 := by decide
          rw [this]; exact pow_mem (mem_zpowers _) 2
      have : Finite N := Nat.finite_of_card_ne_zero (by omega)
      exact eq_of_le_of_card_ge key (by rw [h3, hM3])
    have hNn : N.Normal := by
      refine ⟨fun n hn g => ?_⟩
      have hn3 : Nat.card (N.map (MulAut.conj g).toMonoidHom) = 3 := by
        rw [card_map_of_injective (MulAut.conj g).injective, h3]
      have hle : N.map (MulAut.conj g).toMonoidHom ≤ C := by
        rintro _ ⟨x, hx, rfl⟩
        exact hCn.conj_mem x (hNC hx) g
      have := huniq _ hle hn3
      rw [← this]
      exact ⟨n, hn, rfl⟩
    have e1 : DihedralGroup.sr 0 * DihedralGroup.r 5 * (DihedralGroup.sr 0)⁻¹ =
        (DihedralGroup.r (-5) : DihedralGroup 15) := by decide
    have e2 : (DihedralGroup.r (-5) : DihedralGroup 15) ≠ DihedralGroup.r 5 := by decide
    refine ⟨by rw [DihedralGroup.nat_card], h3, hNC, inferInstance, hCn, huniq, hNn, e1, e2,
      ?_, card_aut_of_prime h3, by decide, ?_⟩
    · intro h
      have := mem_center_iff.1 (h (mem_zpowers (DihedralGroup.r 5))) (DihedralGroup.sr 0)
      rw [← mul_inv_eq_iff_eq_mul, e1] at this
      exact e2 this
    · intro n hn
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hn
      rw [← conj_zpow, e1, ← inv_zpow]
      congr 1

/-! ### 05: a normal subgroup of order 5 in a group of odd order -/

/-- `x.tech.use-the-smallest-prime-divisor.05.solution`. -/
theorem sol05 :
    (∀ (G : Type*) [Group G], Odd (Nat.card G) → ∀ N : Subgroup G, N.Normal → Nat.card N = 5 →
      Nat.card (MulAut N) = 4 ∧ centralizer (N : Set G) = ⊤ ∧ N ≤ center G) ∧
    (let N : Subgroup (DihedralGroup 5) := zpowers (DihedralGroup.r 1)
     Nat.card (DihedralGroup 5) = 10 ∧ Nat.card N = 5 ∧ N.Normal ∧
     (∀ n ∈ N, DihedralGroup.sr 0 * n * (DihedralGroup.sr 0)⁻¹ = n⁻¹) ∧
     ¬ N ≤ center (DihedralGroup 5)) := by
  refine ⟨?_, ?_⟩
  · intro G _ hodd N hN h5
    have : Finite G := Nat.finite_of_card_ne_zero (fun e => by rw [e] at hodd; simp at hodd)
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have ha : Nat.card (MulAut N) = 4 := card_aut_of_prime h5
    obtain ⟨c, -⟩ := le_center_of_coprime N (by
      rw [ha, show (4 : ℕ) = 2 ^ 2 from rfl]
      exact (Nat.coprime_two_right.2 hodd).pow_right 2)
    refine ⟨ha, ?_, c⟩
    rw [eq_top_iff]
    intro g _
    exact mem_centralizer_iff.2 fun n hn => (mem_center_iff.1 (c hn) g).symm
  · intro N
    have h5 : Nat.card N = 5 := by rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]
    have hi : N.index = 2 := by
      have := N.card_mul_index
      rw [h5, DihedralGroup.nat_card] at this
      omega
    have e1 : DihedralGroup.sr 0 * DihedralGroup.r 1 * (DihedralGroup.sr 0)⁻¹ =
        (DihedralGroup.r 1 : DihedralGroup 5)⁻¹ := by decide
    refine ⟨by rw [DihedralGroup.nat_card], h5, normal_of_index_eq_two hi, ?_, ?_⟩
    · intro n hn
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hn
      rw [← conj_zpow, e1, inv_zpow]
    · intro h
      have := mem_center_iff.1 (h (mem_zpowers (DihedralGroup.r 1))) (DihedralGroup.sr 0)
      rw [← mul_inv_eq_iff_eq_mul, e1] at this
      revert this
      decide

/-! ### 09: an element conjugate to its inverse in a group of odd order -/

/-- `x.tech.use-the-smallest-prime-divisor.09.solution`. -/
theorem sol09 (G : Type*) [Group G] (hodd : Odd (Nat.card G)) (g x : G)
    (h : g * x * g⁻¹ = x⁻¹) :
    g ^ 2 * x * (g ^ 2)⁻¹ = x ∧ Commute (g ^ 2) x ∧
    (∃ k : ℕ, orderOf g = 2 * k + 1 ∧ g = (g ^ 2) ^ (k + 1)) ∧ Commute g x ∧ x ^ 2 = 1 ∧
    orderOf x ∣ 2 ∧ orderOf x ∣ Nat.card G ∧ x = 1 := by
  have h1 : g ^ 2 * x * (g ^ 2)⁻¹ = x := by
    have : g ^ 2 * x * (g ^ 2)⁻¹ = g * (g * x * g⁻¹) * g⁻¹ := by
      simp only [sq, mul_inv_rev, mul_assoc]
    rw [this, h, ← conj_inv, h, inv_inv]
  have h2 : Commute (g ^ 2) x := mul_inv_eq_iff_eq_mul.1 h1
  obtain ⟨k, hk⟩ : Odd (orderOf g) := Odd.of_dvd_nat hodd (orderOf_dvd_natCard g)
  have h3 : g = (g ^ 2) ^ (k + 1) := by
    have h0 := pow_orderOf_eq_one g
    rw [← pow_mul, show 2 * (k + 1) = orderOf g + 1 by omega, pow_succ, h0, one_mul]
  have h4 : Commute g x := by
    have := h2.pow_left (k + 1)
    rwa [← h3] at this
  have h5 : x = x⁻¹ := by
    rw [← h, h4.eq, mul_inv_cancel_right]
  have h6 : x ^ 2 = 1 := by
    rw [sq]
    calc x * x = x * x⁻¹ := by rw [← h5]
      _ = 1 := mul_inv_cancel x
  have h7 : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one h6
  have h8 : orderOf x ∣ Nat.card G := orderOf_dvd_natCard x
  refine ⟨h1, h2, ⟨k, hk, h3⟩, h4, h6, h7, h8, ?_⟩
  rw [← orderOf_eq_one_iff]
  exact Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_right.2 hodd) h8 h7

/-! ### 10: a subgroup of index 3 in a group of odd order -/

/-- `x.tech.use-the-smallest-prime-divisor.10.solution`. -/
theorem sol10 (G : Type*) [Group G] [Finite G] (hodd : Odd (Nat.card G)) (H K : Subgroup G)
    (hH : H.index = 3) (hK : ¬ K ≤ H) :
    H.Normal ∧ H < H ⊔ K ∧ H.relIndex (H ⊔ K) = 3 ∧
    Set.image2 (· * ·) (H : Set G) (K : Set G) = ((H ⊔ K : Subgroup G) : Set G) ∧
    Set.image2 (· * ·) (H : Set G) (K : Set G) = Set.univ ∧
    H.relIndex K = 3 ∧ (H.subgroupOf K).Normal ∧
    (∀ [H.Normal] [(H.subgroupOf K).Normal],
      (∃ φ : K →* G ⧸ H, (∀ k : K, φ k = ((k : G) : G ⧸ H)) ∧ Function.Surjective φ ∧
        φ.ker = H.subgroupOf K) ∧ Nonempty (K ⧸ H.subgroupOf K ≃* G ⧸ H)) ∧
    Nat.card (Set.image2 (· * ·) (H : Set G) (K : Set G)) * Nat.card (H ⊓ K : Subgroup G)
      = Nat.card H * Nat.card K ∧
    Nat.card (Set.image2 (· * ·) (H : Set G) (K : Set G)) = Nat.card G ∧
    Odd (Nat.card K) ∧ (Nat.card K).minFac = 3 := by
  have h3G : 3 ∣ Nat.card G := hH ▸ H.index_dvd_card
  have hmin : ∀ n : ℕ, Odd n → 3 ∣ n → n.minFac = 3 := by
    intro n hn h3
    have h1 : n ≠ 1 := by rintro rfl; norm_num at h3
    have h2 := (Nat.minFac_prime h1).two_le
    have h4 : n.minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) h3
    have h5 : n.minFac ≠ 2 := by
      intro e
      exact hn.not_two_dvd_nat (e ▸ Nat.minFac_dvd n)
    omega
  have hn : H.Normal := normal_of_index_eq_minFac_card (by rw [hH, hmin _ hodd h3G])
  have hlt : H < H ⊔ K := lt_of_le_of_ne le_sup_left fun e => hK (e ▸ le_sup_right)
  have hrel : H.relIndex (H ⊔ K) = 3 := by
    have hd : H.relIndex (H ⊔ K) ∣ 3 := hH ▸ relIndex_dvd_index_of_le le_sup_left
    rcases (Nat.dvd_prime Nat.prime_three).1 hd with e | e
    · exact absurd (relIndex_eq_one.1 e) (not_le_of_gt hlt)
    · exact e
  have htop : H ⊔ K = ⊤ := by
    have := relIndex_mul_index (le_sup_left : H ≤ H ⊔ K)
    rw [hrel, hH] at this
    exact index_eq_one.1 (by omega)
  have hset : Set.image2 (· * ·) (H : Set G) (K : Set G) = ((H ⊔ K : Subgroup G) : Set G) :=
    (normal_mul H K).symm
  have huniv : Set.image2 (· * ·) (H : Set G) (K : Set G) = Set.univ := by
    rw [hset, htop, coe_top]
  have hrelK : H.relIndex K = 3 := by
    rw [← relIndex_sup_right K H, sup_comm]; exact hrel
  have hKn : (H.subgroupOf K).Normal := inferInstance
  have hcard : Nat.card (Set.image2 (· * ·) (H : Set G) (K : Set G)) = Nat.card G := by
    rw [huniv, Nat.card_univ]
  have hKodd : Odd (Nat.card K) := Odd.of_dvd_nat hodd (card_subgroup_dvd_card K)
  have h3K : 3 ∣ Nat.card K := hrelK ▸ relIndex_dvd_card H K
  refine ⟨hn, hlt, hrel, hset, huniv, hrelK, hKn, ?_, ?_, hcard, hKodd, hmin _ hKodd h3K⟩
  · intro _ _
    let φ : K →* G ⧸ H := (QuotientGroup.mk' H).comp K.subtype
    have hsurj : Function.Surjective φ := by
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have hg : g ∈ ((K ⊔ H : Subgroup G) : Set G) := by rw [sup_comm, htop]; trivial
      rw [mul_normal] at hg
      obtain ⟨k, hk, h, hh, rfl⟩ := hg
      exact ⟨⟨k, hk⟩, (QuotientGroup.mk_mul_of_mem k hh).symm⟩
    have hker : φ.ker = H.subgroupOf K := by
      ext k
      exact (QuotientGroup.eq_one_iff (k : G))
    refine ⟨⟨φ, fun _ => rfl, hsurj, hker⟩, ?_⟩
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)⟩
  · have a1 : Nat.card G = Nat.card H * 3 := by rw [← hH, H.card_mul_index]
    have a2 : Nat.card (H ⊓ K : Subgroup G) * 3 = Nat.card K := by
      have h1 := (H.subgroupOf K).card_mul_index
      have h2 : (H.subgroupOf K).index = 3 := hrelK
      have h4 : Nat.card (H.subgroupOf K) = Nat.card (H ⊓ K : Subgroup G) := by
        rw [← inf_subgroupOf_right]
        exact Nat.card_congr (subgroupOfEquivOfLe (inf_le_right : H ⊓ K ≤ K)).toEquiv
      rw [h2, h4] at h1
      exact h1
    rw [hcard, a1, ← a2]; ring

/-! ### The group `F₂₁` of affine maps of `ℤ/7` -/

def mults : Finset (ZMod 7) := {1, 2, 4}

/-- The maps `x ↦ u x + v` of `ℤ/7` with `u ∈ {1, 2, 4}`. -/
def F21 : Subgroup (Equiv.Perm (ZMod 7)) where
  carrier := {σ | ∃ u ∈ mults, ∃ v : ZMod 7, ∀ x, σ x = u * x + v}
  one_mem' := ⟨1, by decide, 0, fun x => by simp⟩
  mul_mem' := by
    rintro σ τ ⟨u, hu, v, hs⟩ ⟨u', hu', v', ht⟩
    have key : ∀ a ∈ mults, ∀ b ∈ mults, a * b ∈ mults := by decide
    refine ⟨u * u', key u hu u' hu', u * v' + v, fun x => ?_⟩
    rw [Equiv.Perm.mul_apply, ht, hs]; ring
  inv_mem' := by
    rintro σ ⟨u, hu, v, hs⟩
    have key : ∀ a ∈ mults, a * a ∈ mults ∧ a * (a * a) = 1 := by decide
    refine ⟨u * u, (key u hu).1, -(u * u * v), fun x => ?_⟩
    apply σ.injective
    rw [show σ (σ⁻¹ x) = x from σ.apply_symm_apply x, hs]
    linear_combination (v - x) * (key u hu).2

def aff (u v : ZMod 7) (hu : u * (u * u) = 1) : Equiv.Perm (ZMod 7) where
  toFun x := u * x + v
  invFun x := u * u * (x - v)
  left_inv x := by linear_combination x * hu
  right_inv x := by linear_combination (x - v) * hu

lemma cube (u : ZMod 7) (hu : u ∈ mults) : u * (u * u) = 1 := by
  revert u; decide

lemma card_F21 : Nat.card F21 = 21 := by
  let f : mults → ZMod 7 → F21 := fun u v =>
    ⟨aff u v (cube u u.2), u, u.2, v, fun _ => rfl⟩
  have hf : Function.Bijective (fun p : mults × ZMod 7 => f p.1 p.2) := by
    constructor
    · rintro ⟨u, v⟩ ⟨u', v'⟩ e
      have e0 : (u : ZMod 7) * 0 + v = (u' : ZMod 7) * 0 + v' :=
        congrArg (fun σ : F21 => σ.1 0) e
      have e1 : (u : ZMod 7) * 1 + v = (u' : ZMod 7) * 1 + v' :=
        congrArg (fun σ : F21 => σ.1 1) e
      simp at e0 e1
      subst e0
      exact Prod.ext (Subtype.ext (add_right_cancel e1)) rfl
    · rintro ⟨σ, u, hu, v, hs⟩
      exact ⟨(⟨u, hu⟩, v), Subtype.ext (Equiv.ext fun x => (hs x).symm)⟩
  rw [← Nat.card_eq_of_bijective _ hf, Nat.card_prod, Nat.card_eq_finsetCard, Nat.card_zmod]
  rfl

/-- `x ↦ 2x` -/
def dbl : F21 := ⟨aff 2 0 (by decide), 2, by decide, 0, fun _ => rfl⟩
/-- `x ↦ x + 1` -/
def shift : F21 := ⟨aff 1 1 (by decide), 1, by decide, 1, fun _ => rfl⟩

lemma F21_facts :
    orderOf dbl = 3 ∧ dbl.1 0 = 0 ∧
    (∀ x : ZMod 7, (shift * dbl * shift⁻¹ : F21).1 x = 2 * x - 1) ∧
    (shift * dbl * shift⁻¹ : F21).1 1 = 1 ∧ shift * dbl * shift⁻¹ ∉ zpowers dbl ∧
    ¬ (zpowers dbl).Normal ∧ Nat.card (Sylow 3 F21) = 7 ∧
    Nat.card {H : Subgroup F21 // Nat.card H = 3} = 7 ∧ ¬ (∀ a b : F21, a * b = b * a) := by
  have h3 : orderOf dbl = 3 := by
    refine orderOf_eq_prime (Subtype.ext (Equiv.ext fun x => ?_)) fun e => ?_
    · show (2 : ZMod 7) * (2 * (2 * x + 0) + 0) + 0 = x
      revert x; decide
    · have : (2 : ZMod 7) * 1 + 0 = 1 := congrArg (fun σ : F21 => σ.1 1) e
      revert this; decide
  have h0 : dbl.1 0 = 0 := by show (2 : ZMod 7) * 0 + 0 = 0; decide
  have hc : ∀ x : ZMod 7, (shift * dbl * shift⁻¹ : F21).1 x = 2 * x - 1 := by
    intro x
    show (1 : ZMod 7) * (2 * (1 * 1 * (x - 1)) + 0) + 1 = 2 * x - 1
    ring
  have h1 : (shift * dbl * shift⁻¹ : F21).1 1 = 1 := by rw [hc]; decide
  have hnot : shift * dbl * shift⁻¹ ∉ zpowers dbl := by
    intro hm
    have hstab : zpowers dbl ≤ (MulAction.stabilizer (Equiv.Perm (ZMod 7)) (0 : ZMod 7)).comap
        F21.subtype := by
      rw [zpowers_le]; exact h0
    have : (shift * dbl * shift⁻¹ : F21).1 0 = 0 := hstab hm
    rw [hc] at this
    revert this; decide
  have hnn : ¬ (zpowers dbl).Normal := fun hn => hnot (hn.conj_mem dbl (mem_zpowers _) shift)
  have hcard3 : Nat.card (zpowers dbl) = 3 := by rw [Nat.card_zpowers, h3]
  have h21 : Nat.card F21 = 3 ^ 1 * 7 := by rw [card_F21]; norm_num
  obtain ⟨P⟩ : Nonempty (Sylow 3 F21) := inferInstance
  obtain ⟨-, d, m⟩ := sylow_count 3 1 7 h21 (by norm_num) P
  have n3 : Nat.card (Sylow 3 F21) = 7 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).1 d with e | e
    · exfalso
      have hp : IsPGroup 3 (zpowers dbl) := IsPGroup.of_card (n := 1) (by rw [hcard3, pow_one])
      obtain ⟨Q, hQ⟩ := hp.exists_le_sylow
      obtain ⟨cQ, -, -⟩ := sylow_count 3 1 7 h21 (by norm_num) Q
      have : zpowers dbl = (Q : Subgroup F21) :=
        eq_of_le_of_card_ge hQ (by rw [hcard3]; exact le_of_eq (by simpa using cQ))
      exact hnn (this ▸ normal_of_count_one e Q)
    · exact e
  refine ⟨h3, h0, hc, h1, hnot, hnn, n3, ?_, ?_⟩
  · refine Eq.trans ?_ n3
    have hS : ∀ Q : Sylow 3 F21, Nat.card (Q : Subgroup F21) = 3 := fun Q => by
      simpa using (sylow_count 3 1 7 h21 (by norm_num) Q).1
    refine (Nat.card_eq_of_bijective (fun Q : Sylow 3 F21 =>
      (⟨(Q : Subgroup F21), hS Q⟩ : {H : Subgroup F21 // Nat.card H = 3})) ⟨?_, ?_⟩).symm
    · intro a b e
      exact Sylow.ext (Subtype.ext_iff.1 e)
    · rintro ⟨H, hH⟩
      have hp : IsPGroup 3 H := IsPGroup.of_card (n := 1) (by rw [hH, pow_one])
      obtain ⟨Q, hQ⟩ := hp.exists_le_sylow
      exact ⟨Q, Subtype.ext (eq_of_le_of_card_ge hQ (by rw [hS, hH])).symm⟩
  · intro hcomm
    apply hnot
    rw [hcomm shift dbl, mul_inv_cancel_right]
    exact mem_zpowers _

/-! ### 06: the faulty proof that a group of order 21 is cyclic -/

/-- `x.tech.use-the-smallest-prime-divisor.06.solution`. -/
theorem sol06 :
    (∀ (G : Type) [Group G], Nat.card G = 21 →
      (∃ P : Subgroup G, Nat.card P = 3) ∧ (∃ Q : Subgroup G, Nat.card Q = 7) ∧
      (Nat.card G).minFac = 3 ∧
      (∀ Q : Subgroup G, Nat.card Q = 7 → Q.index = 3 ∧ Q.Normal) ∧
      (∀ P Q : Subgroup G, Nat.card P = 3 → Nat.card Q = 7 → P ⊓ Q = ⊥) ∧
      (∀ P Q : Subgroup G, P.Normal → Q.Normal → Nat.card P = 3 → Nat.card Q = 7 →
        (∀ x ∈ P, ∀ y ∈ Q, x * y = y * x) ∧
        Set.image2 (· * ·) (P : Set G) (Q : Set G) = Set.univ ∧ Nonempty (G ≃* P × Q) ∧
        Nonempty (P × Q ≃* Multiplicative (ZMod 3) × Multiplicative (ZMod 7)) ∧
        Nonempty (Multiplicative (ZMod 3) × Multiplicative (ZMod 7) ≃*
          Multiplicative (ZMod 21)) ∧ IsCyclic G)) ∧
    (Nat.card F21 = 21 ∧ Nat.Prime 7 ∧ orderOf dbl = 3 ∧ (zpowers dbl).index = 7 ∧
      (∀ x : ZMod 7, dbl.1 x = 2 * x) ∧ dbl.1 0 = 0 ∧
      (∀ x : ZMod 7, (shift * dbl * shift⁻¹ : F21).1 x = 2 * x - 1) ∧
      (∀ x : ZMod 7, shift.1 x = x + 1) ∧
      (shift * dbl * shift⁻¹ : F21).1 1 = 1 ∧ shift * dbl * shift⁻¹ ∉ zpowers dbl ∧
      ¬ (zpowers dbl).Normal ∧ Nat.card {H : Subgroup F21 // Nat.card H = 3} = 7 ∧
      ¬ (∀ a b : F21, a * b = b * a) ∧ ¬ IsCyclic F21) := by
  constructor
  · intro G _ h
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    have hmin : (Nat.card G).minFac = 3 := by rw [h]; norm_num
    have ex : ∀ p : ℕ, [Fact p.Prime] → p ∣ Nat.card G → ∃ P : Subgroup G, Nat.card P = p := by
      intro p _ hp
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hp
      exact ⟨zpowers x, by rw [Nat.card_zpowers, hx]⟩
    have step2 : ∀ Q : Subgroup G, Nat.card Q = 7 → Q.index = 3 ∧ Q.Normal := by
      intro Q hQ
      have := Q.card_mul_index
      rw [hQ, h] at this
      have hi : Q.index = 3 := by omega
      exact ⟨hi, normal_of_index_eq_minFac_card (by rw [hi, hmin])⟩
    refine ⟨ex 3 (by rw [h]; norm_num), ex 7 (by rw [h]; norm_num), hmin, step2, ?_, ?_⟩
    · intro P Q hP hQ
      exact inf_eq_bot_of_coprime' P Q 3 7 hP hQ (by norm_num)
    · intro P Q _ _ hP hQ
      obtain ⟨c, u, ⟨e⟩⟩ := internal_prod P Q 3 7 hP hQ (by norm_num) (by rw [h])
      have : IsCyclic P := isCyclic_of_prime_card hP
      have : IsCyclic Q := isCyclic_of_prime_card hQ
      have e3 : P ≃* Multiplicative (ZMod 3) :=
        mulEquivOfCyclicCardEq (by rw [hP]; simp)
      have e7 : Q ≃* Multiplicative (ZMod 7) :=
        mulEquivOfCyclicCardEq (by rw [hQ]; simp)
      have hcyc : IsCyclic (Multiplicative (ZMod 3) × Multiplicative (ZMod 7)) := by
        rw [Group.isCyclic_prod_iff]
        refine ⟨inferInstance, inferInstance, ?_⟩
        norm_num
      have e21 : Multiplicative (ZMod 3) × Multiplicative (ZMod 7) ≃* Multiplicative (ZMod 21) :=
        mulEquivOfCyclicCardEq (by simp)
      have eG := e.trans (e3.prodCongr e7)
      exact ⟨c, u, ⟨e⟩, ⟨e3.prodCongr e7⟩, ⟨e21⟩, eG.isCyclic.2 hcyc⟩
  · obtain ⟨h3, h0, hc, h1, hnot, hnn, -, hsub, hnc⟩ := F21_facts
    refine ⟨card_F21, by norm_num, h3, ?_, fun x => by show (2 : ZMod 7) * x + 0 = 2 * x; rw [add_zero], h0, hc, fun x => ?_, h1, hnot, hnn,
      hsub, hnc, ?_⟩
    · have := (zpowers dbl).card_mul_index
      rw [Nat.card_zpowers, h3, card_F21] at this
      omega
    · show (1 : ZMod 7) * x + 1 = x + 1
      ring
    · intro hcyc
      exact hnc (fun a b => (IsCyclic.commGroup (α := F21)).mul_comm a b)

/-! ### 07: the lines of the proof for order 105 -/

/-- `x.tech.use-the-smallest-prime-divisor.07.solution`. -/
theorem sol07 :
    (∀ (G : Type) [Group G], Nat.card G = 105 →
      -- E
      (Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 21) ∧
      (Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 15) ∧
      -- C
      (∀ p : ℕ, p.Prime → ∀ Q R : Subgroup G, Nat.card Q = p → Nat.card R = p → Q ≠ R →
        Q ⊓ R = ⊥) ∧
      Nat.card {x : G // orderOf x = 5} = Nat.card (Sylow 5 G) * 4 ∧
      Nat.card {x : G // orderOf x = 7} = Nat.card (Sylow 7 G) * 6 ∧
      (21 * 4 + 15 * 6 = 174 ∧ 105 < 174) ∧
      ¬ (Nat.card (Sylow 5 G) = 21 ∧ Nat.card (Sylow 7 G) = 15) ∧
      (∃ S : Subgroup G, S.Normal ∧ (Nat.card S = 5 ∨ Nat.card S = 7)) ∧
      -- F
      (∀ (S : Subgroup G) [S.Normal], Nat.card S = 5 ∨ Nat.card S = 7 →
        (Nat.card (G ⧸ S) = 21 ∨ Nat.card (G ⧸ S) = 15) ∧ (Nat.card (G ⧸ S)).minFac = 3 ∧
        (∃ H : Subgroup (G ⧸ S), H.index = 3 ∧ (Nat.card H = 7 ∨ Nat.card H = 5)) ∧
        (∀ H : Subgroup (G ⧸ S), H.index = 3 → H.Normal ∧
          (H.comap (QuotientGroup.mk' S)).Normal ∧
          Nat.card (H.comap (QuotientGroup.mk' S)) = 35)) ∧
      -- D
      (∀ M Q : Subgroup G, M.Normal → Nat.card M = 35 → Q ≤ M → Nat.card Q = 7 → Q.Normal) ∧
      (∃ M Q : Subgroup G, M.Normal ∧ Nat.card M = 35 ∧ Q.Normal ∧ Nat.card Q = 7 ∧ Q ≤ M)) ∧
    -- A
    (∀ (M : Type) [Group M], Nat.card M = 35 → (Nat.card M).minFac = 5 ∧
      (∃! Q : Subgroup M, Nat.card Q = 7) ∧
      (∀ Q : Subgroup M, Nat.card Q = 7 → Q.index = 5 ∧ Q.Normal) ∧
      Nat.card (Sylow 7 M) = 1) ∧
    -- finishing by counting instead
    (∀ (A : Type) [Group A], Nat.card A = 21 → Nat.card (Sylow 7 A) = 1) ∧
    (∀ (A : Type) [Group A], Nat.card A = 15 → Nat.card (Sylow 5 A) = 1) ∧
    -- B and G are false, in `C₅ × F₂₁`
    (let W := Multiplicative (ZMod 5) × F21
     Nat.card W = 105 ∧ Nat.card (Sylow 3 W) = 7 ∧ ¬ Nat.Prime 35 ∧
     (∀ P : Sylow 3 W, (P : Subgroup W).index = 35 ∧ ¬ (P : Subgroup W).Normal) ∧
     (∃ H : Subgroup W, Nat.card H = 15 ∧ H.index = 7 ∧ ¬ H.Normal)) := by
  have h5f : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h7f : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have seven : ∀ (A : Type) [Group A] [Finite A] (m : ℕ), Nat.card A = 7 ^ 1 * m → ¬ 7 ∣ m →
      (∀ d, d ∣ m → d % 7 = 1 → d = 1) → Nat.card (Sylow 7 A) = 1 := by
    intro A _ _ m h hm key
    obtain ⟨P⟩ : Nonempty (Sylow 7 A) := inferInstance
    obtain ⟨-, d, md⟩ := sylow_count 7 1 m h hm P
    exact key _ d md
  have small : ∀ m : ℕ, m = 3 ∨ m = 5 → ∀ d, d ∣ m → d % 7 = 1 → d = 1 := by
    intro m hm d hd h1
    have := Nat.le_of_dvd (by omega) hd
    omega
  have A35 : ∀ (M : Type) [Group M], Nat.card M = 35 → (Nat.card M).minFac = 5 ∧
      (∃! Q : Subgroup M, Nat.card Q = 7) ∧
      (∀ Q : Subgroup M, Nat.card Q = 7 → Q.index = 5 ∧ Q.Normal) ∧
      Nat.card (Sylow 7 M) = 1 := by
    intro M _ h
    have : Finite M := Nat.finite_of_card_ne_zero (by omega)
    have hmin : (Nat.card M).minFac = 5 := by rw [h]; norm_num
    have h7 : Nat.card M = 7 ^ 1 * 5 := by rw [h]; norm_num
    have n7 := seven M 5 h7 (by norm_num) (small 5 (Or.inr rfl))
    have each : ∀ Q : Subgroup M, Nat.card Q = 7 → Q.index = 5 ∧ Q.Normal := by
      intro Q hQ
      have := Q.card_mul_index
      rw [hQ, h] at this
      have hi : Q.index = 5 := by omega
      exact ⟨hi, normal_of_index_eq_minFac_card (by rw [hi, hmin])⟩
    refine ⟨hmin, ?_, each, n7⟩
    obtain ⟨P⟩ : Nonempty (Sylow 7 M) := inferInstance
    have hP : Nat.card (P : Subgroup M) = 7 := by
      simpa using (sylow_count 7 1 5 h7 (by norm_num) P).1
    refine ⟨P, hP, fun Q hQ => ?_⟩
    have hp : IsPGroup 7 Q := IsPGroup.of_card (n := 1) (by rw [hQ, pow_one])
    obtain ⟨R, hR⟩ := hp.exists_le_sylow
    have := (Nat.card_eq_one_iff_unique.1 n7).1
    rw [Subsingleton.elim R P] at hR
    exact eq_of_le_of_card_ge hR (by rw [hP, hQ])
  refine ⟨?_, A35, ?_, ?_, ?_⟩
  · intro G _ h
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have h5 : Nat.card G = 5 ^ 1 * 21 := by rw [h]; norm_num
    have h7 : Nat.card G = 7 ^ 1 * 15 := by rw [h]; norm_num
    obtain ⟨P⟩ : Nonempty (Sylow 5 G) := inferInstance
    obtain ⟨Q⟩ : Nonempty (Sylow 7 G) := inferInstance
    obtain ⟨-, d5, m5⟩ := sylow_count 5 1 21 h5 (by norm_num) P
    obtain ⟨-, d7, m7⟩ := sylow_count 7 1 15 h7 (by norm_num) Q
    have E5 : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 21 := by
      have := Nat.le_of_dvd (by norm_num) d5
      interval_cases hn : Nat.card (Sylow 5 G) <;> omega
    have E7 : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 15 := by
      have := Nat.le_of_dvd (by norm_num) d7
      interval_cases hn : Nat.card (Sylow 7 G) <;> omega
    classical
    let := Fintype.ofFinite G
    have count : ∀ (p m : ℕ) [Fact p.Prime], Nat.card G = p ^ 1 * m → ¬ p ∣ m →
        (Finset.univ.filter fun x : G => orderOf x = p).card =
          Nat.card (Sylow p G) * (p - 1) := by
      intro p m _ hp hm
      have hpp : p.Prime := Fact.out
      have hS : ∀ R : Sylow p G, Nat.card (R : Subgroup G) = p := fun R => by
        simpa using (sylow_count p 1 m hp hm R).1
      let := Fintype.ofFinite (Sylow p G)
      let T : Sylow p G → Finset G := fun R =>
        (Finset.univ.filter fun x => x ∈ (R : Subgroup G) ∧ x ≠ 1)
      have gen : ∀ (R : Sylow p G) (x : G), x ∈ (R : Subgroup G) → x ≠ 1 →
          orderOf x = p ∧ zpowers x = (R : Subgroup G) := by
        intro R x hx hx1
        have h1 : orderOf x ∣ p := hS R ▸ Subgroup.orderOf_dvd_natCard _ hx
        have h2 : orderOf x = p :=
          (hpp.eq_one_or_self_of_dvd _ h1).resolve_left (by rwa [orderOf_eq_one_iff])
        exact ⟨h2, eq_of_le_of_card_ge (zpowers_le.2 hx)
          (by rw [hS, Nat.card_zpowers, h2])⟩
      have hU : (Finset.univ.filter fun x : G => orderOf x = p) = Finset.univ.biUnion T := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, T]
        constructor
        · intro hx
          have hz : IsPGroup p (zpowers x) :=
            IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one])
          obtain ⟨R, hR⟩ := hz.exists_le_sylow
          refine ⟨R, hR (mem_zpowers x), fun e => ?_⟩
          rw [e, orderOf_one] at hx
          exact hpp.one_lt.ne hx
        · rintro ⟨R, hx, hx1⟩
          exact (gen R x hx hx1).1
      have hT : ∀ R, (T R).card = p - 1 := by
        intro R
        have : T R = (Finset.univ.filter fun x => x ∈ (R : Subgroup G)).erase 1 := by
          ext x; simp [T, and_comm]
        rw [this, Finset.card_erase_of_mem (by simp)]
        congr 1
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact hS R
      rw [hU, Finset.card_biUnion, Finset.sum_congr rfl (fun R _ => hT R), Finset.sum_const,
        Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
      intro R _ R' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, T] at hx hx'
      exact hne (Sylow.ext ((gen R x hx.1 hx.2).2.symm.trans (gen R' x hx'.1 hx'.2).2))
    have C : ¬ (Nat.card (Sylow 5 G) = 21 ∧ Nat.card (Sylow 7 G) = 15) := by
      rintro ⟨a, b⟩
      have c5 := count 5 21 h5 (by norm_num)
      have c7 := count 7 15 h7 (by norm_num)
      rw [a] at c5
      rw [b] at c7
      have hd : Disjoint (Finset.univ.filter fun x : G => orderOf x = 5)
          (Finset.univ.filter fun x : G => orderOf x = 7) := by
        rw [Finset.disjoint_filter]
        intro x _ h1 h2
        omega
      have := Finset.card_le_univ ((Finset.univ.filter fun x : G => orderOf x = 5) ∪
        (Finset.univ.filter fun x : G => orderOf x = 7))
      rw [Finset.card_union_of_disjoint hd, c5, c7, ← Nat.card_eq_fintype_card, h] at this
      omega
    have CS : ∃ S : Subgroup G, S.Normal ∧ (Nat.card S = 5 ∨ Nat.card S = 7) := by
      rcases E5 with a | a
      · exact ⟨P, normal_of_count_one a P, Or.inl (by simpa using
          (sylow_count 5 1 21 h5 (by norm_num) P).1)⟩
      · rcases E7 with b | b
        · exact ⟨Q, normal_of_count_one b Q, Or.inr (by simpa using
            (sylow_count 7 1 15 h7 (by norm_num) Q).1)⟩
        · exact absurd ⟨a, b⟩ C
    have F : ∀ (S : Subgroup G) [S.Normal], Nat.card S = 5 ∨ Nat.card S = 7 →
        (Nat.card (G ⧸ S) = 21 ∨ Nat.card (G ⧸ S) = 15) ∧ (Nat.card (G ⧸ S)).minFac = 3 ∧
        (∃ H : Subgroup (G ⧸ S), H.index = 3 ∧ (Nat.card H = 7 ∨ Nat.card H = 5)) ∧
        (∀ H : Subgroup (G ⧸ S), H.index = 3 → H.Normal ∧
          (H.comap (QuotientGroup.mk' S)).Normal ∧
          Nat.card (H.comap (QuotientGroup.mk' S)) = 35) := by
      intro S _ hS
      have hq : Nat.card (G ⧸ S) = 21 ∨ Nat.card (G ⧸ S) = 15 := by
        rcases hS with e | e
        · exact Or.inl (card_quot S 5 21 (by norm_num) (by rw [h]) e)
        · exact Or.inr (card_quot S 7 15 (by norm_num) (by rw [h]) e)
      have hmin : (Nat.card (G ⧸ S)).minFac = 3 := by
        rcases hq with e | e <;> rw [e] <;> norm_num
      refine ⟨hq, hmin, ?_, ?_⟩
      · have ex : ∀ p : ℕ, [Fact p.Prime] → p ∣ Nat.card (G ⧸ S) → Nat.card (G ⧸ S) = p * 3 →
            ∃ H : Subgroup (G ⧸ S), H.index = 3 ∧ Nat.card H = p := by
          intro p _ hp e
          obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hp
          have hc : Nat.card (zpowers x) = p := by rw [Nat.card_zpowers, hx]
          have := (zpowers x).card_mul_index
          rw [hc, e] at this
          exact ⟨zpowers x, Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos this, hc⟩
        rcases hq with e | e
        · obtain ⟨H, a, b⟩ := ex 7 (by rw [e]; norm_num) (by rw [e])
          exact ⟨H, a, Or.inl b⟩
        · obtain ⟨H, a, b⟩ := ex 5 (by rw [e]; norm_num) (by rw [e])
          exact ⟨H, a, Or.inr b⟩
      · intro H hH
        have hHn : H.Normal := normal_of_index_eq_minFac_card (by rw [hH, hmin])
        refine ⟨hHn, inferInstance, ?_⟩
        have := (H.comap (QuotientGroup.mk' S)).card_mul_index
        rw [index_comap_of_surjective H (QuotientGroup.mk'_surjective S), hH, h] at this
        omega
    have D : ∀ M Q : Subgroup G, M.Normal → Nat.card M = 35 → Q ≤ M → Nat.card Q = 7 →
        Q.Normal := by
      intro M Q hM hM35 hQM hQ7
      have uniq := (A35 M hM35).2.1
      have sub : ∀ R : Subgroup G, R ≤ M → Nat.card R = 7 → Nat.card (R.subgroupOf M) = 7 :=
        fun R hR e => (Nat.card_congr (subgroupOfEquivOfLe hR).toEquiv).trans e
      refine ⟨fun n hn g => ?_⟩
      let R := Q.map (MulAut.conj g).toMonoidHom
      have hR : R ≤ M := by
        rintro _ ⟨x, hx, rfl⟩
        exact hM.conj_mem x (hQM hx) g
      have hR7 : Nat.card R = 7 := by
        rw [card_map_of_injective (MulAut.conj g).injective, hQ7]
      have e := uniq.unique (sub R hR hR7) (sub Q hQM hQ7)
      have : (⟨g * n * g⁻¹, hR ⟨n, hn, rfl⟩⟩ : M) ∈ R.subgroupOf M := ⟨n, hn, rfl⟩
      rw [e] at this
      exact this
    have meet : ∀ p : ℕ, p.Prime → ∀ Q R : Subgroup G, Nat.card Q = p → Nat.card R = p →
        Q ≠ R → Q ⊓ R = ⊥ := by
      intro p hp Q R hQ hR hne
      have d : Nat.card (Q ⊓ R : Subgroup G) ∣ p := hQ ▸ card_dvd_of_le inf_le_left
      rcases (Nat.dvd_prime hp).1 d with e | e
      · exact card_eq_one.1 e
      · exfalso
        have a : Q ⊓ R = Q := eq_of_le_of_card_ge inf_le_left (by rw [hQ, e])
        have b : Q ⊓ R = R := eq_of_le_of_card_ge inf_le_right (by rw [hR, e])
        exact hne (a.symm.trans b)
    have elems : ∀ (p m : ℕ) [Fact p.Prime], Nat.card G = p ^ 1 * m → ¬ p ∣ m →
        Nat.card {x : G // orderOf x = p} = Nat.card (Sylow p G) * (p - 1) := by
      intro p m _ hp hm
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact count p m hp hm
    refine ⟨E5, E7, meet, elems 5 21 h5 (by norm_num), elems 7 15 h7 (by norm_num),
      by norm_num, C, CS, F, D, ?_⟩
    obtain ⟨S, hSn, hS⟩ := CS
    obtain ⟨-, -, ⟨H, hH, -⟩, all⟩ := F S hS
    obtain ⟨-, hMn, hM⟩ := all H hH
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H.comap (QuotientGroup.mk' S)) 7
      (by rw [hM]; norm_num)
    let Q := zpowers (x : G)
    have hQ7 : Nat.card Q = 7 := by rw [Nat.card_zpowers, orderOf_coe, hx]
    have hQM : Q ≤ H.comap (QuotientGroup.mk' S) := zpowers_le.2 x.2
    exact ⟨_, Q, hMn, hM, D _ Q hMn hM hQM hQ7, hQ7, hQM⟩
  · intro A _ h
    have : Finite A := Nat.finite_of_card_ne_zero (by omega)
    exact seven A 3 (by rw [h]; norm_num) (by norm_num) (small 3 (Or.inl rfl))
  · intro A _ h
    exact (order15 h).2.1
  · intro W
    have hW : Nat.card W = 105 := by
      show Nat.card (Multiplicative (ZMod 5) × F21) = 105
      rw [Nat.card_prod, card_F21]; simp
    have hW3 : Nat.card W = 3 ^ 1 * 35 := by rw [hW]; norm_num
    obtain ⟨-, -, -, -, -, hnn, -⟩ := F21_facts
    have h3 : orderOf dbl = 3 := F21_facts.1
    have hC : Nat.card (zpowers dbl) = 3 := by rw [Nat.card_zpowers, h3]
    have back : ∀ A : Subgroup (Multiplicative (ZMod 5)),
        (A.prod (zpowers dbl)).Normal → (zpowers dbl).Normal := by
      intro A hn
      refine ⟨fun n hm g => ?_⟩
      have := hn.conj_mem (1, n) ⟨A.one_mem, hm⟩ (1, g)
      exact this.2
    have hPcard : ∀ P : Sylow 3 W, Nat.card (P : Subgroup W) = 3 := fun P => by
      simpa using (sylow_count 3 1 35 hW3 (by norm_num) P).1
    have hR : Nat.card ((⊥ : Subgroup (Multiplicative (ZMod 5))).prod (zpowers dbl)) = 3 := by
      rw [Nat.card_congr (prodEquiv _ _).toEquiv, Nat.card_prod, card_bot, hC]
    have hRn : ¬ ((⊥ : Subgroup (Multiplicative (ZMod 5))).prod (zpowers dbl)).Normal :=
      fun hn => hnn (back ⊥ hn)
    have hRp : IsPGroup 3 ((⊥ : Subgroup (Multiplicative (ZMod 5))).prod (zpowers dbl)) :=
      IsPGroup.of_card (n := 1) (by rw [hR, pow_one])
    obtain ⟨P0, hP0⟩ := hRp.exists_le_sylow
    have hP0e : (⊥ : Subgroup (Multiplicative (ZMod 5))).prod (zpowers dbl) = (P0 : Subgroup W) :=
      eq_of_le_of_card_ge hP0 (by rw [hPcard, hR])
    have notn : ∀ P : Sylow 3 W, ¬ (P : Subgroup W).Normal := by
      intro P hn
      have : Subsingleton (Sylow 3 W) := by
        have := Sylow.unique_of_normal P hn
        infer_instance
      rw [Subsingleton.elim P P0, ← hP0e] at hn
      exact hRn hn
    have n3 : Nat.card (Sylow 3 W) = 7 := by
      obtain ⟨-, d, m⟩ := sylow_count 3 1 35 hW3 (by norm_num) P0
      have := Nat.le_of_dvd (by norm_num) d
      have h1 : Nat.card (Sylow 3 W) ≠ 1 := fun e => notn P0 (normal_of_count_one e P0)
      interval_cases hn : Nat.card (Sylow 3 W) <;> omega
    refine ⟨hW, n3, by norm_num, fun P => ⟨?_, notn P⟩, ?_⟩
    · have := (P : Subgroup W).card_mul_index
      rw [hPcard, hW] at this
      omega
    · have h15 : Nat.card ((⊤ : Subgroup (Multiplicative (ZMod 5))).prod (zpowers dbl)) = 15 := by
        rw [Nat.card_congr (prodEquiv _ _).toEquiv, Nat.card_prod, card_top, hC]; simp
      refine ⟨_, h15, ?_, fun hn => hnn (back ⊤ hn)⟩
      have := ((⊤ : Subgroup (Multiplicative (ZMod 5))).prod (zpowers dbl)).card_mul_index
      rw [h15, hW] at this
      omega

/-! ### 08: groups of order 255 -/

/-- `x.tech.use-the-smallest-prime-divisor.08.solution`. -/
theorem sol08 :
    Nat.card (Multiplicative (ZMod 255)) = 255 ∧ IsCyclic (Multiplicative (ZMod 255)) ∧
    (∀ (G : Type) [Group G], Nat.card G = 255 → Nonempty (G ≃* Multiplicative (ZMod 255))) ∧
    (∀ (A : Type) [Group A] [Finite A], (∀ a b : A, a * b = b * a) →
      Squarefree (Nat.card A) → IsCyclic A) ∧
    (∀ (A : Type) [Group A], Nat.card A = 15 →
      Nat.card (Sylow 3 A) = 1 ∧ Nat.card (Sylow 5 A) = 1 ∧ IsCyclic A) ∧
    -- Route A
    (∀ (G : Type) [Group G], Nat.card G = 255 →
      Nat.card (Sylow 17 G) = 1 ∧
      (∀ R : Sylow 17 G, (R : Subgroup G).Normal ∧ Nat.card (R : Subgroup G) = 17 ∧
        Nat.card (MulAut (R : Subgroup G)) = 16 ∧ (R : Subgroup G) ≤ center G ∧
        ∀ [(R : Subgroup G).Normal], Nat.card (G ⧸ (R : Subgroup G)) = 15 ∧
          IsCyclic (G ⧸ (R : Subgroup G))) ∧
      IsCyclic (G ⧸ center G) ∧ (∀ a b : G, a * b = b * a) ∧ IsCyclic G) ∧
    -- Route B
    (∀ (G : Type) [Group G], Nat.card G = 255 → (Nat.card G).minFac = 3 ∧
      ∀ P : Sylow 3 G, Nat.card (P : Subgroup G) = 3 ∧ IsCyclic (P : Subgroup G) ∧
      ∃ K : Subgroup G, K.Normal ∧ Nat.card K = 85 ∧ IsCyclic K ∧
        Nat.card (Sylow 17 K) = 1 ∧ Nat.card (Sylow 5 K) = 1 ∧
        Nonempty (K ≃* Multiplicative (ZMod 5) × Multiplicative (ZMod 17)) ∧
        Nat.card (MulAut K) = 64 ∧ Nat.totient 85 = 64 ∧
        (∀ x ∈ (P : Subgroup G), ∀ k ∈ K, x * k = k * x) ∧ (P : Subgroup G).Normal ∧
        Set.image2 (· * ·) (K : Set G) ((P : Subgroup G) : Set G) = Set.univ ∧
        K ⊓ (P : Subgroup G) = ⊥ ∧ Nonempty (G ≃* K × (P : Subgroup G)) ∧
        Nonempty (G ≃* (Multiplicative (ZMod 5) × Multiplicative (ZMod 17)) ×
          Multiplicative (ZMod 3))) := by
  have h5f : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h17f : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have routeA : ∀ (G : Type) [Group G], Nat.card G = 255 →
      Nat.card (Sylow 17 G) = 1 ∧
      (∀ R : Sylow 17 G, (R : Subgroup G).Normal ∧ Nat.card (R : Subgroup G) = 17 ∧
        Nat.card (MulAut (R : Subgroup G)) = 16 ∧ (R : Subgroup G) ≤ center G ∧
        ∀ [(R : Subgroup G).Normal], Nat.card (G ⧸ (R : Subgroup G)) = 15 ∧
          IsCyclic (G ⧸ (R : Subgroup G))) ∧
      IsCyclic (G ⧸ center G) ∧ (∀ a b : G, a * b = b * a) ∧ IsCyclic G := by
    intro G _ h
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have h17 : Nat.card G = 17 ^ 1 * 15 := by rw [h]; norm_num
    obtain ⟨R0⟩ : Nonempty (Sylow 17 G) := inferInstance
    obtain ⟨-, d, m⟩ := sylow_count 17 1 15 h17 (by norm_num) R0
    have n17 : Nat.card (Sylow 17 G) = 1 := by
      have := Nat.le_of_dvd (by norm_num) d
      omega
    have each : ∀ R : Sylow 17 G, (R : Subgroup G).Normal ∧ Nat.card (R : Subgroup G) = 17 ∧
        Nat.card (MulAut (R : Subgroup G)) = 16 ∧ (R : Subgroup G) ≤ center G ∧
        ∀ [(R : Subgroup G).Normal], Nat.card (G ⧸ (R : Subgroup G)) = 15 ∧
          IsCyclic (G ⧸ (R : Subgroup G)) := by
      intro R
      have := normal_of_count_one n17 R
      have hR : Nat.card (R : Subgroup G) = 17 := by
        simpa using (sylow_count 17 1 15 h17 (by norm_num) R).1
      have ha : Nat.card (MulAut (R : Subgroup G)) = 16 := card_aut_of_prime hR
      have hc := (le_center_of_coprime (R : Subgroup G) (by rw [ha, h]; decide)).1
      refine ⟨inferInstance, hR, ha, hc, fun {_} => ?_⟩
      have hq : Nat.card (G ⧸ (R : Subgroup G)) = 15 :=
        card_quot _ 17 15 (by norm_num) (by rw [h]) hR
      exact ⟨hq, (order15 hq).2.2⟩
    obtain ⟨hn, -, -, hc, hq⟩ := each R0
    have := hn
    have := (hq).2
    have comm := (commGroupOfCyclicCenterQuotient (QuotientGroup.mk' (R0 : Subgroup G))
      (by rw [QuotientGroup.ker_mk']; exact hc)).mul_comm
    have sq : Squarefree (Nat.card G) := by
      rw [h, show (255 : ℕ) = 3 * (5 * 17) from rfl, Nat.squarefree_mul_iff,
        Nat.squarefree_mul_iff]
      exact ⟨by norm_num, Nat.prime_three.squarefree, by norm_num,
        (by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 17).squarefree⟩
    have cyc := cyclic_of_comm_squarefree comm sq
    have := cyc
    exact ⟨n17, each, isCyclic_of_surjective (QuotientGroup.mk' (center G))
      (QuotientGroup.mk'_surjective _), comm, cyc⟩
  refine ⟨by simp, inferInstance, ?_, fun A _ _ c s => cyclic_of_comm_squarefree c s,
    fun A _ h => order15 h, routeA, ?_⟩
  · intro G _ h
    have := (routeA G h).2.2.2.2
    exact ⟨mulEquivOfCyclicCardEq (by simp [h])⟩
  · intro G _ h
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have hmin : (Nat.card G).minFac = 3 := by rw [h]; norm_num
    refine ⟨hmin, fun P => ?_⟩
    have h3 : Nat.card G = 3 ^ 1 * 85 := by rw [h]; norm_num
    have hP : Nat.card (P : Subgroup G) = 3 := by
      simpa using (sylow_count 3 1 85 h3 (by norm_num) P).1
    have hPc : IsCyclic (P : Subgroup G) := isCyclic_of_prime_card hP
    refine ⟨hP, hPc, ?_⟩
    have comp := IsCyclic.isComplement' hmin hPc
    let K := (MonoidHom.transferSylow P (hPc.normalizer_le_centralizer hmin)).ker
    have hKn : K.Normal := MonoidHom.normal_ker _
    have hK : Nat.card K = 85 := by
      have : Nat.card K * Nat.card (P : Subgroup G) = Nat.card G := comp.card_mul_card
      rw [hP, h] at this
      omega
    have h17 : Nat.card K = 17 ^ 1 * 5 := by rw [hK]; norm_num
    have h5 : Nat.card K = 5 ^ 1 * 17 := by rw [hK]; norm_num
    obtain ⟨A⟩ : Nonempty (Sylow 17 K) := inferInstance
    obtain ⟨B⟩ : Nonempty (Sylow 5 K) := inferInstance
    obtain ⟨cA, d17, m17⟩ := sylow_count 17 1 5 h17 (by norm_num) A
    obtain ⟨cB, d5, m5⟩ := sylow_count 5 1 17 h5 (by norm_num) B
    have n17 : Nat.card (Sylow 17 K) = 1 := by
      have := Nat.le_of_dvd (by norm_num) d17
      omega
    have n5 : Nat.card (Sylow 5 K) = 1 := by
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 17)).1 d5 with e | e
      · exact e
      · rw [e] at m5; norm_num at m5
    have := normal_of_count_one n17 A
    have := normal_of_count_one n5 B
    have hA : Nat.card (A : Subgroup K) = 17 := by simpa using cA
    have hB : Nat.card (B : Subgroup K) = 5 := by simpa using cB
    obtain ⟨-, -, ⟨e⟩⟩ := internal_prod (B : Subgroup K) (A : Subgroup K) 5 17 hB hA
      (by norm_num) (by rw [hK])
    have : IsCyclic (B : Subgroup K) := isCyclic_of_prime_card hB
    have : IsCyclic (A : Subgroup K) := isCyclic_of_prime_card hA
    have eK := e.trans ((mulEquivOfCyclicCardEq (G' := Multiplicative (ZMod 5))
      (by rw [hB]; simp)).prodCongr (mulEquivOfCyclicCardEq (G' := Multiplicative (ZMod 17))
      (by rw [hA]; simp)))
    have cycprod : IsCyclic (Multiplicative (ZMod 5) × Multiplicative (ZMod 17)) := by
      rw [Group.isCyclic_prod_iff]
      refine ⟨inferInstance, inferInstance, ?_⟩
      norm_num
    have hKc : IsCyclic K := eK.isCyclic.2 cycprod
    have tot : Nat.totient 85 = 64 := by
      rw [show (85 : ℕ) = 5 * 17 from rfl, Nat.totient_mul (by norm_num),
        Nat.totient_prime h5f.out, Nat.totient_prime h17f.out]
    have haut : Nat.card (MulAut K) = 64 := by
      rw [IsCyclic.card_mulAut, hK, tot]
    have hcent := (le_center_of_coprime_aux G K (P : Subgroup G) hKn
      (by rw [hP, haut]; decide))
    have hbot : K ⊓ (P : Subgroup G) = ⊥ :=
      inf_eq_bot_of_coprime' _ _ 85 3 hK hP (by norm_num)
    have huniv : Set.image2 (· * ·) (K : Set G) ((P : Subgroup G) : Set G) = Set.univ :=
      comp.mul_eq
    have hPn : (P : Subgroup G).Normal := by
      refine ⟨fun n hn g => ?_⟩
      have hg : g ∈ Set.image2 (· * ·) (K : Set G) ((P : Subgroup G) : Set G) := by
        rw [huniv]; trivial
      obtain ⟨k, hk, p, hp, rfl⟩ := hg
      have hm : p * n * p⁻¹ ∈ (P : Subgroup G) :=
        mul_mem (mul_mem hp hn) (inv_mem hp)
      have c := hcent _ hm k hk
      have : (k * p) * n * (k * p)⁻¹ = p * n * p⁻¹ := by
        rw [show (k * p) * n * (k * p)⁻¹ = k * (p * n * p⁻¹) * k⁻¹ by group, ← c,
          mul_inv_cancel_right]
      rw [this]; exact hm
    have := hPn
    have := hKn
    obtain ⟨-, -, ⟨eG⟩⟩ := internal_prod K (P : Subgroup G) 85 3 hK hP (by norm_num) (by rw [h])
    refine ⟨K, hKn, hK, hKc, n17, n5, ⟨eK⟩, haut, tot, hcent, hPn, huniv, hbot, ⟨eG⟩, ?_⟩
    exact ⟨eG.trans (eK.prodCongr (mulEquivOfCyclicCardEq (by rw [hP]; simp)))⟩

/-! ### 04: a group of order 12 with an element of order 4 -/

/-- `x.tech.use-the-smallest-prime-divisor.04.solution`. -/
theorem sol04 :
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], Nat.card G = 12 →
      ∀ g : G, orderOf g = 4 →
      -- the answer
      (∃ K : Subgroup G, K.Normal ∧ Nat.card K = 3) ∧
      -- first proof
      (∀ P : Sylow 2 G, Nat.card (P : Subgroup G) = 4 ∧ IsCyclic (P : Subgroup G) ∧
        Nat.card (MulAut (P : Subgroup G)) = 2 ∧
        (P : Subgroup G) ≤ centralizer ((P : Subgroup G) : Set G) ∧
        (P : Subgroup G).relIndex (normalizer (P : Set G)) ∣ 3 ∧
        normalizer (P : Set G) = centralizer ((P : Subgroup G) : Set G)) ∧
      -- second proof
      ((∀ x : G, MulAction.toPermHom G G g x = g * x) ∧ (∀ x : G, g * x ≠ x) ∧
        (MulAction.toPermHom G G g).cycleType = Multiset.replicate 3 4 ∧
        Equiv.Perm.sign (MulAction.toPermHom G G g) = -1) ∧
      (∃ E K : Subgroup G,
        E = (Equiv.Perm.sign.comp (MulAction.toPermHom G G)).ker ∧ E.Normal ∧ E.index = 2 ∧
        Nat.card E = 6 ∧ K ≤ E ∧ Nat.card K = 3 ∧ (K.subgroupOf E).index = 2 ∧
        (K.subgroupOf E).Normal ∧ (∀ L : Subgroup G, L ≤ E → Nat.card L = 3 → L = K) ∧
        K.Normal) ∧
      -- third proof
      (Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4) ∧
      (∀ Q R : Subgroup G, Nat.card Q = 3 → Nat.card R = 3 → Q ≠ R → Q ⊓ R = ⊥) ∧
      (∀ P : Sylow 2 G, ∀ x ∈ (P : Subgroup G), orderOf x ≠ 3) ∧
      Nat.card (Sylow 3 G) = 1 ∧ (∀ Q : Sylow 3 G, (Q : Subgroup G).Normal)) ∧
    -- the hypothesis cannot be dropped
    (let A := alternatingGroup (Fin 4)
     Nat.card A = 12 ∧ (∀ P : Sylow 2 A, Nat.card (P : Subgroup A) = 4 ∧
       (∀ x ∈ (P : Subgroup A), x ^ 2 = 1)) ∧
     ¬ ∃ K : Subgroup A, K.Normal ∧ Nat.card K = 3) ∧
    (let B := Multiplicative (ZMod 6) × Multiplicative (ZMod 2)
     Nat.card B = 12 ∧ (∀ P : Sylow 2 B, Nat.card (P : Subgroup B) = 4 ∧
       (∀ x ∈ (P : Subgroup B), x ^ 2 = 1)) ∧
     ∃ K : Subgroup B, K.Normal ∧ Nat.card K = 3) ∧
    (Nat.card (DihedralGroup 6) = 12 ∧
     (∀ P : Sylow 2 (DihedralGroup 6), Nat.card (P : Subgroup (DihedralGroup 6)) = 4 ∧
       (∀ x ∈ (P : Subgroup (DihedralGroup 6)), x ^ 2 = 1)) ∧
     ∃ K : Subgroup (DihedralGroup 6), K.Normal ∧ Nat.card K = 3) := by
  have klein : ∀ (B : Type) [Group B] [Finite B], Nat.card B = 12 →
      (∀ x : B, x ^ 4 = 1 → x ^ 2 = 1) →
      ∀ P : Sylow 2 B, Nat.card (P : Subgroup B) = 4 ∧ (∀ x ∈ (P : Subgroup B), x ^ 2 = 1) := by
    intro B _ _ h key P
    have h4 : Nat.card (P : Subgroup B) = 4 := by
      simpa using (sylow_count 2 2 3 (by rw [h]; norm_num) (by norm_num) P).1
    refine ⟨h4, fun x hx => key x ?_⟩
    have : (⟨x, hx⟩ : (P : Subgroup B)) ^ 4 = 1 := h4 ▸ pow_card_eq_one'
    exact congrArg Subtype.val this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ _ _ h g hg
    have hmin : (Nat.card G).minFac = 2 := by rw [h]; norm_num
    have h2 : Nat.card G = 2 ^ 2 * 3 := by rw [h]; norm_num
    have h3 : Nat.card G = 3 ^ 1 * 4 := by rw [h]; norm_num
    have hPc : ∀ P : Sylow 2 G, Nat.card (P : Subgroup G) = 4 := fun P => by
      simpa using (sylow_count 2 2 3 h2 (by norm_num) P).1
    have first : ∀ P : Sylow 2 G, Nat.card (P : Subgroup G) = 4 ∧ IsCyclic (P : Subgroup G) ∧
        Nat.card (MulAut (P : Subgroup G)) = 2 ∧
        (P : Subgroup G) ≤ centralizer ((P : Subgroup G) : Set G) ∧
        (P : Subgroup G).relIndex (normalizer (P : Set G)) ∣ 3 ∧
        normalizer (P : Set G) = centralizer ((P : Subgroup G) : Set G) := by
      intro P
      have hz : IsPGroup 2 (zpowers g) :=
        IsPGroup.of_card (n := 2) (by rw [Nat.card_zpowers, hg]; norm_num)
      obtain ⟨Q, hQ⟩ := hz.exists_le_sylow
      have hQe : zpowers g = (Q : Subgroup G) :=
        eq_of_le_of_card_ge hQ (by rw [hPc, Nat.card_zpowers, hg])
      have hQc : IsCyclic (Q : Subgroup G) := hQe ▸ inferInstance
      have hc : IsCyclic (P : Subgroup G) :=
        (Sylow.equiv P Q).isCyclic.2 hQc
      have haut : Nat.card (MulAut (P : Subgroup G)) = 2 := by
        rw [IsCyclic.card_mulAut, hPc]
        decide
      have hle := hc.normalizer_le_centralizer hmin
      refine ⟨hPc P, hc, haut, (le_normalizer).trans hle, ?_,
        le_antisymm hle (centralizer_le_normalizer _)⟩
      have hi : (P : Subgroup G).index = 3 := by
        have := (P : Subgroup G).card_mul_index
        rw [hPc, h] at this
        omega
      exact hi ▸ relIndex_dvd_index_of_le le_normalizer
    let l := MulAction.toPermHom G G g
    have hl : ∀ (n : ℕ) (x : G), (l ^ n) x = g ^ n * x := by
      intro n x
      simp only [l, ← map_pow]
      rfl
    have hfix : ∀ x : G, g * x ≠ x := by
      intro x e
      have : g = 1 := mul_eq_right.1 e
      rw [this, orderOf_one] at hg
      omega
    have hsupp : l.supportFinset = Finset.univ := by
      ext x
      simp only [Equiv.Perm.mem_supportFinset_iff, Finset.mem_univ, iff_true]
      exact hfix x
    have hlen : ∀ n ∈ l.cycleType, n = 4 := by
      intro n hn
      rw [Equiv.Perm.cycleType_def, Multiset.mem_map] at hn
      obtain ⟨c, hc, rfl⟩ := hn
      have hc' : c ∈ l.cycleFactorsFinset := hc
      rw [Equiv.Perm.mem_cycleFactorsFinset_iff] at hc'
      obtain ⟨hcyc, hagree⟩ := hc'
      have hinv : ∀ (n : ℕ) (x : G), x ∈ c.supportFinset → (c ^ n) x = (l ^ n) x := by
        intro n
        induction n with
        | zero => intro x _; rfl
        | succ n ih =>
          intro x hx
          rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hagree x hx]
          exact ih _ (Equiv.Perm.apply_mem_supportFinset.2 hx)
      obtain ⟨x, hx⟩ : c.supportFinset.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty, Ne, Equiv.Perm.supportFinset_eq_empty_iff]
        exact hcyc.ne_one
      have hiff : ∀ n : ℕ, c ^ n = 1 ↔ g ^ n = 1 := by
        intro n
        rw [hcyc.pow_eq_one_iff' (Equiv.Perm.mem_supportFinset_iff.1 hx), hinv n x hx, hl, mul_eq_right]
      have : orderOf c = orderOf g := by
        apply Nat.dvd_antisymm
        · exact orderOf_dvd_of_pow_eq_one ((hiff _).2 (pow_orderOf_eq_one g))
        · exact orderOf_dvd_of_pow_eq_one ((hiff _).1 (pow_orderOf_eq_one c))
      show c.supportFinset.card = 4
      rw [← hcyc.orderOf, this, hg]
    have htype : l.cycleType = Multiset.replicate 3 4 := by
      have e : l.cycleType = Multiset.replicate (Multiset.card l.cycleType) 4 :=
        Multiset.eq_replicate_card.2 hlen
      have s := l.sum_cycleType
      rw [hsupp, Finset.card_univ, ← Nat.card_eq_fintype_card, h, e, Multiset.sum_replicate,
        smul_eq_mul] at s
      rw [e, show Multiset.card l.cycleType = 3 by omega]
    have hsign : Equiv.Perm.sign l = -1 := by
      rw [Equiv.Perm.sign_of_cycleType, htype]
      decide
    let φ : G →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom G G)
    have hφ : Function.Surjective φ := by
      intro u
      rcases Int.units_eq_one_or u with e | e
      · exact ⟨1, by rw [e, map_one]⟩
      · exact ⟨g, by rw [e]; exact hsign⟩
    let E := φ.ker
    have hEn : E.Normal := MonoidHom.normal_ker _
    have hEi : E.index = 2 := by
      rw [index_ker, MonoidHom.range_eq_top.2 hφ, card_top]
      simp
    have hE6 : Nat.card E = 6 := by
      have := E.card_mul_index
      rw [hEi, h] at this
      omega
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := E) 3 (by rw [hE6]; norm_num)
    let K := zpowers (x : G)
    have hK3 : Nat.card K = 3 := by rw [Nat.card_zpowers, orderOf_coe, hx]
    have hKE : K ≤ E := zpowers_le.2 x.2
    have sub : ∀ L : Subgroup G, L ≤ E → Nat.card L = 3 → Nat.card (L.subgroupOf E) = 3 :=
      fun L hL e => (Nat.card_congr (subgroupOfEquivOfLe hL).toEquiv).trans e
    have hKi : (K.subgroupOf E).index = 2 := by
      have := (K.subgroupOf E).card_mul_index
      rw [sub K hKE hK3, hE6] at this
      omega
    have hKnE : (K.subgroupOf E).Normal := normal_of_index_eq_two hKi
    have huniq : ∀ L : Subgroup G, L ≤ E → Nat.card L = 3 → L = K := by
      intro L hL hL3
      have hp : IsPGroup 3 (L.subgroupOf E) :=
        IsPGroup.of_card (n := 1) (by rw [sub L hL hL3, pow_one])
      have hp' : IsPGroup 3 (K.subgroupOf E) :=
        IsPGroup.of_card (n := 1) (by rw [sub K hKE hK3, pow_one])
      have h6 : Nat.card E = 3 ^ 1 * 2 := by rw [hE6]; norm_num
      obtain ⟨S, hS⟩ := hp.exists_le_sylow
      obtain ⟨T, hT⟩ := hp'.exists_le_sylow
      have cS : Nat.card (S : Subgroup E) = 3 := by
        simpa using (sylow_count 3 1 2 h6 (by norm_num) S).1
      have cT : Nat.card (T : Subgroup E) = 3 := by
        simpa using (sylow_count 3 1 2 h6 (by norm_num) T).1
      have eS : L.subgroupOf E = (S : Subgroup E) :=
        eq_of_le_of_card_ge hS (by rw [cS, sub L hL hL3])
      have eT : K.subgroupOf E = (T : Subgroup E) :=
        eq_of_le_of_card_ge hT (by rw [cT, sub K hKE hK3])
      have : S = T := by
        have := Sylow.unique_of_normal T (eT ▸ hKnE)
        exact Subsingleton.elim _ _
      have e : L.subgroupOf E = K.subgroupOf E := by rw [eS, eT, this]
      have := congrArg (Subgroup.map E.subtype) e
      rwa [map_subgroupOf_eq_of_le hL, map_subgroupOf_eq_of_le hKE] at this
    have hKn : K.Normal := by
      refine ⟨fun n hn a => ?_⟩
      have hR : K.map (MulAut.conj a).toMonoidHom ≤ E := by
        rintro _ ⟨y, hy, rfl⟩
        exact hEn.conj_mem y (hKE hy) a
      have hR3 : Nat.card (K.map (MulAut.conj a).toMonoidHom) = 3 := by
        rw [card_map_of_injective (MulAut.conj a).injective, hK3]
      have := huniq _ hR hR3
      rw [← this]
      exact ⟨n, hn, rfl⟩
    obtain ⟨Q0⟩ : Nonempty (Sylow 3 G) := inferInstance
    obtain ⟨-, d, m⟩ := sylow_count 3 1 4 h3 (by norm_num) Q0
    have n14 : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 := by
      have := Nat.le_of_dvd (by norm_num) d
      interval_cases hn : Nat.card (Sylow 3 G) <;> omega
    have meet : ∀ Q R : Subgroup G, Nat.card Q = 3 → Nat.card R = 3 → Q ≠ R → Q ⊓ R = ⊥ := by
      intro Q R hQ hR hne
      have d : Nat.card (Q ⊓ R : Subgroup G) ∣ 3 := hQ ▸ card_dvd_of_le inf_le_left
      rcases (Nat.dvd_prime Nat.prime_three).1 d with e | e
      · exact card_eq_one.1 e
      · exfalso
        have a : Q ⊓ R = Q := eq_of_le_of_card_ge inf_le_left (by rw [hQ, e])
        have b : Q ⊓ R = R := eq_of_le_of_card_ge inf_le_right (by rw [hR, e])
        exact hne (a.symm.trans b)
    have n1 : Nat.card (Sylow 3 G) = 1 := by
      have hKp : IsPGroup 3 K := IsPGroup.of_card (n := 1) (by rw [hK3, pow_one])
      obtain ⟨S, hS⟩ := hKp.exists_le_sylow
      have cS : Nat.card (S : Subgroup G) = 3 := by
        simpa using (sylow_count 3 1 4 h3 (by norm_num) S).1
      have eS : K = (S : Subgroup G) := eq_of_le_of_card_ge hS (by rw [cS, hK3])
      have := Sylow.unique_of_normal S (eS ▸ hKn)
      exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨S⟩⟩
    have no3 : ∀ P : Sylow 2 G, ∀ x ∈ (P : Subgroup G), orderOf x ≠ 3 := by
      intro P x hx e
      have := Subgroup.orderOf_dvd_natCard _ hx
      rw [hPc, e] at this
      omega
    exact ⟨⟨K, hKn, hK3⟩, first, ⟨fun _ => rfl, hfix, htype, hsign⟩,
      ⟨E, K, rfl, hEn, hEi, hE6, hKE, hK3, hKi, hKnE, huniq, hKn⟩, n14, meet, no3, n1,
      fun Q => normal_of_count_one n1 Q⟩
  · intro A
    have hA : Nat.card A = 12 := by
      show Nat.card (alternatingGroup (Fin 4)) = 12
      rw [nat_card_alternatingGroup]
      simp [Nat.factorial]
    refine ⟨hA, klein A hA (by
      show ∀ x : alternatingGroup (Fin 4), x ^ 4 = 1 → x ^ 2 = 1
      decide), ?_⟩
    rintro ⟨K, hKn, hK⟩
    have : IsCyclic K := isCyclic_of_prime_card hK
    obtain ⟨y, hy⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := K)
    have h3 : orderOf (y : A) = 3 := by rw [orderOf_coe, hy, hK]
    have hz : zpowers (y : A) = K :=
      eq_of_le_of_card_ge (zpowers_le.2 y.2) (by rw [hK, Nat.card_zpowers, h3])
    have key : ∀ x : alternatingGroup (Fin 4), x ≠ 1 → x ^ 3 = 1 →
        ∃ a : alternatingGroup (Fin 4), a * x * a⁻¹ ≠ 1 ∧ a * x * a⁻¹ ≠ x ∧
          a * x * a⁻¹ ≠ x ^ 2 := by decide
    have y1 : (y : A) ≠ 1 := fun e => by rw [e, orderOf_one] at h3; omega
    have y3 : (y : A) ^ 3 = 1 := h3 ▸ pow_orderOf_eq_one _
    obtain ⟨a, a1, a2, a3⟩ := key y y1 y3
    have hm : a * (y : A) * a⁻¹ ∈ zpowers (y : A) := by
      rw [hz]; exact hKn.conj_mem _ y.2 a
    have : Finite A := Nat.finite_of_card_ne_zero (by omega)
    rw [← mem_powers_iff_mem_zpowers, mem_powers_iff_mem_range_orderOf, h3] at hm
    obtain ⟨n, hn, e⟩ := Finset.mem_image.1 hm
    rw [Finset.mem_range] at hn
    interval_cases n
    · exact a1 (by rw [← e, pow_zero])
    · exact a2 (by rw [← e, pow_one])
    · exact a3 e.symm
  · intro B
    have hB : Nat.card B = 12 := by
      show Nat.card (Multiplicative (ZMod 6) × Multiplicative (ZMod 2)) = 12
      simp
    refine ⟨hB, klein B hB (by
      show ∀ x : Multiplicative (ZMod 6) × Multiplicative (ZMod 2), x ^ 4 = 1 → x ^ 2 = 1
      decide), ?_⟩
    let c : Multiplicative (ZMod 6) × Multiplicative (ZMod 2) := (Multiplicative.ofAdd 2, 1)
    have hc : orderOf c = 3 := orderOf_eq_prime (by decide) (by decide)
    refine ⟨zpowers c, ?_, by rw [Nat.card_zpowers, hc]⟩
    exact ⟨fun n hn a => by
      rw [show a * n * a⁻¹ = n by rw [mul_comm a, mul_inv_cancel_right]]; exact hn⟩
  · have hD : Nat.card (DihedralGroup 6) = 12 := by rw [DihedralGroup.nat_card]
    have : Finite (DihedralGroup 6) := Nat.finite_of_card_ne_zero (by omega)
    refine ⟨hD, klein _ hD (by decide), ?_⟩
    let c : DihedralGroup 6 := DihedralGroup.r 2
    have hc : orderOf c = 3 := orderOf_eq_prime (by decide) (by decide)
    refine ⟨zpowers c, ?_, by rw [Nat.card_zpowers, hc]⟩
    have key : ∀ a : DihedralGroup 6, a * c * a⁻¹ = c ∨ a * c * a⁻¹ = c⁻¹ := by decide
    refine ⟨fun n hn a => ?_⟩
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hn
    rw [← conj_zpow]
    rcases key a with e | e <;> rw [e]
    · exact zpow_mem (mem_zpowers _) _
    · exact zpow_mem (inv_mem (mem_zpowers _)) _

end Arche.Lessons.Sol.L8.B83
