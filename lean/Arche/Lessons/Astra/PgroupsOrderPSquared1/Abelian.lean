import Mathlib

namespace Arche.Lessons.Astra.PgroupsOrderPSquared1.Abelian
open Subgroup
variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]

lemma sizes {d : ℕ} (h : d ∣ p^2) : d = 1 ∨ d = p ∨ d = p^2 := by
  obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow hp.out).mp h
  interval_cases k <;> simp

lemma center_nontrivial (h : Nat.card G = p^2) : 1 < Nat.card (center G) := by
  obtain ⟨k,hk,e⟩ := IsPGroup.card_center_eq_prime_pow h zero_lt_two
  rw [e]
  exact Nat.one_lt_pow hk.ne' hp.out.one_lt

theorem centraliser (h : Nat.card G = p^2) : IsMulCommutative G := by
  have : Finite G := Nat.finite_of_card_ne_zero (h.trans_ne (pow_ne_zero _ hp.out.ne_zero))
  apply center_eq_top_iff.mp
  apply top_unique
  intro x _
  by_contra hx
  let C := centralizer ({x} : Set G)
  have lower : center G < C := lt_of_le_of_ne (center_le_centralizer _) fun e =>
    hx (by rw [e]; exact mem_centralizer_singleton_iff.mpr (Commute.refl x))
  have upper : C ≠ ⊤ := fun e => hx (mem_center_iff.mpr fun y =>
    mem_centralizer_singleton_iff.mp (show y ∈ C by rw [e]; exact mem_top _))
  have dz := card_dvd_of_le lower.le
  have dc := C.card_subgroup_dvd_card
  rw [h] at dc
  have hs : Nat.card C = p := by
    rcases sizes dc with e|e|e
    · exact False.elim (lower.ne (eq_of_le_of_card_ge lower.le (by
        rw [e]; exact (center_nontrivial h).le)))
    · exact e
    · exact False.elim (upper (C.eq_top_of_card_eq (e.trans h.symm)))
  rw [hs] at dz
  rcases (Nat.dvd_prime hp.out).mp dz with e|e
  · exact (center_nontrivial h).ne' e
  · exact lower.ne (eq_of_le_of_card_ge lower.le (by rw [hs,e]))

lemma index_p (h : Nat.card G = p^2) {H : Subgroup G} (e : Nat.card H = p) :
    H.index = p := by
  have lag := H.index_mul_card
  rw [h,e,sq] at lag
  exact Nat.eq_of_mul_eq_mul_right hp.out.pos lag

theorem quotient (h : Nat.card G = p^2) : IsMulCommutative G := by
  have : Finite G := Nat.finite_of_card_ne_zero (h.trans_ne (pow_ne_zero _ hp.out.ne_zero))
  have dv := (center G).card_subgroup_dvd_card
  rw [h] at dv
  have sz : Nat.card (center G) = p^2 := by
    rcases sizes dv with e|e|e
    · exact False.elim ((center_nontrivial h).ne' e)
    · have hq : Nat.card (G ⧸ center G) = p := index_p h e
      have : IsCyclic (G ⧸ center G) := isCyclic_of_prime_card hq
      have ht := center_eq_top_iff.mpr (isMulCommutative_of_isCyclic_quotient_center_self G)
      rw [ht,card_top,h] at e
      have := Nat.pow_right_injective hp.out.two_le (e.trans (pow_one p).symm)
      omega
    · exact e
  exact center_eq_top_iff.mp ((center G).eq_top_of_card_eq (sz.trans h.symm))

lemma normal (h : Nat.card G = p^2) {H : Subgroup G} (e : Nat.card H = p) : H.Normal := by
  apply normal_of_index_eq_minFac_card
  rw [index_p h e,h,hp.out.pow_minFac two_ne_zero]

theorem two_normal (h : Nat.card G = p^2) : IsMulCommutative G ∧
    ((∀ g : G, orderOf g ≠ p^2) →
      Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))) := by
  have : Finite G := Nat.finite_of_card_ne_zero (h.trans_ne (pow_ne_zero _ hp.out.ne_zero))
  by_cases no : ∀ g : G, orderOf g ≠ p^2
  case neg =>
    push Not at no
    obtain ⟨g,hg⟩ := no
    have : IsCyclic G := isCyclic_of_orderOf_eq_card g (hg.trans h.symm)
    exact ⟨IsCyclic.isMulCommutative,fun hno => False.elim (hno g hg)⟩
  have size (x : G) (hx : x ≠ 1) : Nat.card (zpowers x) = p := by
    rw [Nat.card_zpowers]
    have d := orderOf_dvd_natCard x
    rw [h] at d
    exact ((sizes d).resolve_left (mt orderOf_eq_one_iff.mp hx)).resolve_right (no x)
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [h]; exact Nat.one_lt_pow two_ne_zero hp.out.one_lt)
  obtain ⟨x,hx⟩ := exists_ne (1:G)
  let H := zpowers x
  have hs : Nat.card H = p := size x hx
  have hn : H ≠ ⊤ := by
    intro ht
    rw [ht,card_top,h] at hs
    have := Nat.pow_right_injective hp.out.two_le (hs.trans (pow_one p).symm)
    omega
  obtain ⟨y,hy⟩ : ∃ y, y ∉ H := by
    by_contra! h'
    exact hn (top_unique fun g _ => h' g)
  let K := zpowers y
  have ks : Nat.card K = p := size y (by rintro rfl; exact hy H.one_mem)
  have dis : Disjoint H K := by
    have dv : Nat.card (H ⊓ K : Subgroup G) ∣ Nat.card K := card_dvd_of_le inf_le_right
    rw [ks] at dv
    rcases (Nat.dvd_prime hp.out).mp dv with e|e
    · exact disjoint_iff.mpr (card_eq_one.mp e)
    · have eq : H ⊓ K = K := eq_of_le_of_card_ge inf_le_right (by rw [ks,e])
      exact False.elim (hy ((inf_eq_right.mp eq) (mem_zpowers y)))
  have cross := commute_of_normal_of_disjoint H K (normal h hs) (normal h ks) dis
  have cover : H.IsComplement' K :=
    isComplement'_of_card_mul_and_disjoint (by rw [hs,ks,h,sq]) dis
  let φ : H × K →* G := MonoidHom.mk' (fun a => a.1.val * a.2.val) (by
    intro a b
    change (a.1.val * b.1.val) * (a.2.val * b.2.val) = _
    rw [mul_assoc,← mul_assoc b.1.val,(cross _ _ b.1.property a.2.property).eq]
    simp [mul_assoc])
  let e : H × K ≃* G := MulEquiv.ofBijective φ cover
  let i : H ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq hs (Nat.card_zmod p)
  let j : K ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq ks (Nat.card_zmod p)
  let f := e.symm.trans (i.prodCongr j)
  refine ⟨⟨⟨fun u v => f.injective ?_⟩⟩,fun _ => ⟨f⟩⟩
  rw [map_mul,map_mul,mul_comm]

end Arche.Lessons.Astra.PgroupsOrderPSquared1.Abelian
