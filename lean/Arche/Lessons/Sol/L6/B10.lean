import Mathlib
import Arche.Lessons.Nilpotent.FittingSolvable
import Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups1.Orders

/-!
Certificates for eight witnesses of false claims on nilpotent, Fitting and Frattini subgroups.
-/

namespace Arche.Lessons.Sol.L6.B10

open Subgroup Group
open Arche.Lessons.Nilpotent.Fitting
open scoped commutatorElement Pointwise

/-! ### Shared lemmas -/

section Shared

variable {G : Type*} [Group G]

theorem mem_frattini_iff {x : G} : x ∈ frattini G ↔ ∀ M : Subgroup G, IsCoatom M → x ∈ M := by
  simp [frattini, Order.radical, Subgroup.mem_iInf]

theorem coatom_of_index_prime {K : Subgroup G} (h : K.index.Prime) : IsCoatom K := by
  refine ⟨fun hK => ?_, fun L hL => ?_⟩
  · rw [hK, index_top] at h; exact Nat.not_prime_one h
  · rcases (Nat.dvd_prime h).1 (index_dvd_of_le hL.le) with h1 | h1
    · exact index_eq_one.1 h1
    · exfalso
      have := relIndex_mul_index hL.le
      rw [h1] at this
      have h2 : K.relIndex L = 1 := Nat.eq_of_mul_eq_mul_right h.pos (by rw [this, one_mul])
      exact hL.not_ge (relIndex_eq_one.1 h2)

/-- A surjection with kernel inside a maximal subgroup sends it to a maximal subgroup. -/
theorem coatom_map {Q : Type*} [Group Q] (f : G →* Q) (hf : Function.Surjective f)
    {M : Subgroup G} (hM : IsCoatom M) (hk : f.ker ≤ M) : IsCoatom (M.map f) := by
  have key : (M.map f).comap f = M := comap_map_eq_self hk
  refine ⟨fun h => hM.1 ?_, fun L hL => ?_⟩
  · rw [← key, h, comap_top]
  · have h1 : M < L.comap f := by
      refine lt_of_le_of_ne (map_le_iff_le_comap.1 hL.le) fun h => hL.ne ?_
      rw [h, map_comap_eq_self_of_surjective hf]
    have h2 := hM.2 _ h1
    rw [← map_comap_eq_self_of_surjective hf L, h2, map_top_of_surjective f hf]

/-- In a finite nilpotent group `Φ(H) ≤ Φ(G)` for every subgroup `H`. -/
theorem frattini_le_of_nilpotent [Finite G] [Group.IsNilpotent G] (H : Subgroup G) :
    (frattini H).map H.subtype ≤ frattini G := by
  rintro _ ⟨x, hx, rfl⟩
  refine mem_frattini_iff.2 fun M hM => ?_
  have hn : M.Normal := NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  have hQ : ∀ L : Subgroup (G ⧸ M), L = ⊥ ∨ L = ⊤ := by
    intro L
    have hle : M ≤ L.comap (QuotientGroup.mk' M) := by
      intro m hm
      have : (QuotientGroup.mk' M) m = 1 := (QuotientGroup.eq_one_iff m).2 hm
      rw [mem_comap, this]; exact one_mem L
    have hs := map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M) L
    rcases eq_or_lt_of_le hle with h | h
    · left; rw [← hs, ← h, QuotientGroup.map_mk'_self]
    · right; rw [← hs, hM.2 _ h, map_top_of_surjective _ (QuotientGroup.mk'_surjective M)]
  let f : H →* G ⧸ M := (QuotientGroup.mk' M).comp H.subtype
  have hk : ∀ y : H, y ∈ f.ker ↔ (y : G) ∈ M := fun y => QuotientGroup.eq_one_iff (y : G)
  show (x : G) ∈ M
  rw [← hk]
  rcases hQ f.range with h | h
  · rw [MonoidHom.range_eq_bot_iff] at h
    rw [h]; simp
  · have hsur : Function.Surjective f := MonoidHom.range_eq_top.1 h
    have : Nontrivial (G ⧸ M) := by
      by_contra hc
      rw [not_nontrivial_iff_subsingleton] at hc
      apply hM.1
      rw [eq_top_iff]
      intro g _
      exact (QuotientGroup.eq_one_iff g).1 (Subsingleton.elim _ _)
    have hco : IsCoatom f.ker := by
      refine ⟨fun h1 => ?_, fun K hK => ?_⟩
      · obtain ⟨q, hq⟩ := exists_ne (1 : G ⧸ M)
        obtain ⟨y, rfl⟩ := hsur q
        exact hq (by rw [← MonoidHom.mem_ker, h1]; trivial)
      · have hc : (K.map f).comap f = K := comap_map_eq_self hK.le
        rcases hQ (K.map f) with h2 | h2
        · exact absurd ((Subgroup.map_eq_bot_iff _).1 h2) hK.not_ge
        · rw [← hc, h2, comap_top]
    exact mem_frattini_iff.1 hx _ hco

/-- `Φ(N) ≤ Φ(G)` for a normal subgroup `N` of a finite group. -/
theorem frattini_le_of_normal [Finite G] (H : Subgroup G) [H.Normal] :
    (frattini H).map H.subtype ≤ frattini G := by
  intro y hy
  refine mem_frattini_iff.2 fun M hM => ?_
  by_contra hyM
  set K := (frattini H).map H.subtype with hK
  have hKM : ¬ K ≤ M := fun h => hyM (h hy)
  have htop : M ⊔ K = ⊤ := hM.2 _ (lt_of_le_of_ne le_sup_left fun h => hKM (h ▸ le_sup_right))
  have h1 : M.subgroupOf H ⊔ frattini H = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨h, hh⟩ -
    have : h ∈ K ⊔ M := by rw [sup_comm, htop]; trivial
    obtain ⟨k, hk, m, hm, hkm⟩ := mem_sup_of_normal_left.1 this
    obtain ⟨k', hk', rfl⟩ := hk
    have hmH : m ∈ H := by
      have : m = (k' : G)⁻¹ * h := by rw [← hkm]; simp
      rw [this]; exact mul_mem (inv_mem k'.2) hh
    have e : (⟨h, hh⟩ : H) = k' * ⟨m, hmH⟩ := Subtype.ext hkm.symm
    rw [e]
    exact mul_mem (Subgroup.mem_sup_right hk') (Subgroup.mem_sup_left (show (⟨m, hmH⟩ : H) ∈ M.subgroupOf H from hm))
  have h2 := frattini_nongenerating h1
  rw [subgroupOf_eq_top] at h2
  exact hKM ((map_subtype_le _).trans h2)

theorem frattini_eq_bot_of_card_prime (h : (Nat.card G).Prime) : frattini G = ⊥ := by
  have : IsCoatom (⊥ : Subgroup G) := coatom_of_index_prime (by rwa [index_bot])
  exact le_bot_iff.1 (frattini_le_coatom this)

theorem frattini_eq_bot_of_card_six [Finite G] (h : Nat.card G = 6) : frattini G = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [h]; norm_num)
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [h]; norm_num)
  have hA : (zpowers a).index = 3 := by
    have := card_mul_index (zpowers a)
    rw [Nat.card_zpowers, ha, h] at this; omega
  have hB : (zpowers b).index = 2 := by
    have := card_mul_index (zpowers b)
    rw [Nat.card_zpowers, hb, h] at this; omega
  have h1 : zpowers a ⊓ zpowers b = ⊥ := by
    refine (Subgroup.disjoint_of_coprime_natCard ?_).eq_bot
    rw [Nat.card_zpowers, Nat.card_zpowers, ha, hb]; decide
  rw [eq_bot_iff, ← h1]
  exact le_inf (frattini_le_coatom (coatom_of_index_prime (by rw [hA]; exact Nat.prime_three)))
    (frattini_le_coatom (coatom_of_index_prime (by rw [hB]; exact Nat.prime_two)))

theorem frattini_eq_bot_of_card_four [Finite G] (h : Nat.card G = 4) (hc : ¬ IsCyclic G) :
    frattini G = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [mem_bot]
  by_contra hx1
  have o2 : ∀ g : G, g ≠ 1 → orderOf g = 2 := by
    intro g hg
    have hd : orderOf g ∣ 4 := h ▸ orderOf_dvd_natCard g
    have h4 : orderOf g ≠ 4 := fun e => hc (isCyclic_of_orderOf_eq_card g (by rw [e, h]))
    have h1 : orderOf g ≠ 1 := fun e => hg (orderOf_eq_one_iff.1 e)
    have : orderOf g ≤ 4 := Nat.le_of_dvd (by norm_num) hd
    have h0 := orderOf_pos g
    interval_cases hh : orderOf g <;> simp_all
  have : ∃ y : G, y ∉ zpowers x := by
    by_contra hcon
    push Not at hcon
    have : zpowers x = ⊤ := eq_top_iff.2 fun y _ => hcon y
    have h5 := congrArg (fun K : Subgroup G => Nat.card K) this
    simp only [Nat.card_zpowers, o2 x hx1, card_top, h] at h5
    omega
  obtain ⟨y, hy⟩ := this
  have hy1 : y ≠ 1 := fun e => hy (e ▸ one_mem _)
  have hI : (zpowers y).index = 2 := by
    have := card_mul_index (zpowers y)
    rw [Nat.card_zpowers, o2 y hy1, h] at this; omega
  have hxy := frattini_le_coatom (coatom_of_index_prime (by rw [hI]; exact Nat.prime_two)) hx
  obtain ⟨n, hn⟩ := mem_zpowers_iff.1 hxy
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · apply hx1
    have h2 : y ^ (2 : ℤ) = 1 := by
      have := pow_orderOf_eq_one y
      rw [o2 y hy1] at this; exact_mod_cast this
    rw [← hn, hk, ← two_mul, zpow_mul, h2, one_zpow]
  · apply hy
    have h2 : y ^ (2 : ℤ) = 1 := by
      have := pow_orderOf_eq_one y
      rw [o2 y hy1] at this; exact_mod_cast this
    have : x = y := by rw [← hn, hk, zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
    rw [this]; exact mem_zpowers _

/-- In a cyclic group of order four generated by `h`, the Frattini subgroup is `⟨h²⟩`. -/
theorem frattini_cyclic_four [Finite G] (h : G) (ho : orderOf h = 4) (hc : Nat.card G = 4) :
    frattini G = zpowers (h ^ 2) := by
  have htop : zpowers h = ⊤ := by
    apply eq_top_of_card_eq
    rw [Nat.card_zpowers, ho, hc]
  have h2 : orderOf (h ^ 2) = 2 := by
    rw [orderOf_pow' h two_ne_zero, ho]; decide
  have hI : (zpowers (h ^ 2)).index = 2 := by
    have := card_mul_index (zpowers (h ^ 2))
    rw [Nat.card_zpowers, h2, hc] at this; omega
  have hco := coatom_of_index_prime (show (zpowers (h ^ 2)).index.Prime by rw [hI]; exact Nat.prime_two)
  refine le_antisymm (frattini_le_coatom hco) ?_
  rw [zpowers_le]
  refine mem_frattini_iff.2 fun M hM => ?_
  have hMle : M ≤ zpowers (h ^ 2) := by
    intro x hx
    have : x ∈ zpowers h := htop ▸ mem_top x
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 this
    rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, ← two_mul, zpow_mul, show h ^ (2 : ℤ) = h ^ 2 from zpow_natCast h 2]
      exact zpow_mem (mem_zpowers (h ^ 2)) k
    · exfalso
      apply hM.1
      rw [eq_top_iff, ← htop, zpowers_le]
      have h4 : h ^ (4 : ℤ) = 1 := by
        have := pow_orderOf_eq_one h
        rw [ho] at this; exact_mod_cast this
      have : (h ^ n) ^ n = h := by
        rw [← zpow_mul]
        have : n * n = 4 * (k * k + k) + 1 := by rw [hk]; ring
        rw [this, zpow_add, zpow_mul, h4, one_zpow, one_mul, zpow_one]
      have h5 := zpow_mem hx n
      rwa [this] at h5
  rcases eq_or_lt_of_le hMle with e | e
  · rw [e]; exact mem_zpowers _
  · exact absurd (hM.2 _ e) hco.1

/-- No group of order less than twenty has a subgroup `H` with `Φ(H)` outside `Φ(G)`. -/
theorem frattini_le_small [Finite G] (small : Nat.card G < 20) (H : Subgroup G) :
    (frattini H).map H.subtype ≤ frattini G := by
  by_cases hn : H.Normal
  · exact frattini_le_of_normal H
  have htop : H ≠ ⊤ := fun e => hn (e ▸ inferInstance)
  have hmul := card_mul_index H
  have hidx : 2 ≤ H.index := by
    have h1 : H.index ≠ 1 := fun e => htop (index_eq_one.1 e)
    have h0 : H.index ≠ 0 := index_ne_zero_of_finite
    omega
  have hH : Nat.card H ≤ 9 := by
    have := Nat.mul_le_mul_left (Nat.card H) hidx
    omega
  have hpos : 0 < Nat.card H := Nat.card_pos
  have nil : ∀ k : ℕ, Nat.card G = 2 ^ k → (frattini H).map H.subtype ≤ frattini G := by
    intro k hk
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Group.IsNilpotent G := (IsPGroup.of_card hk).isNilpotent
    exact frattini_le_of_nilpotent H
  have triv : frattini H = ⊥ → (frattini H).map H.subtype ≤ frattini G := by
    intro e; rw [e, Subgroup.map_bot]; exact bot_le
  have cases : Nat.card H = 1 ∨ (Nat.card H).Prime ∨ Nat.card H = 4 ∨ Nat.card H = 6 ∨
      Nat.card H = 8 ∨ Nat.card H = 9 := by
    interval_cases (Nat.card H) <;> norm_num
  rcases cases with h1 | h1 | h4 | h6 | h8 | h9
  · have : Subsingleton H := (Nat.card_eq_one_iff_unique.1 h1).1
    exact triv (Subsingleton.elim _ _)
  · exact triv (frattini_eq_bot_of_card_prime h1)
  swap
  · exact triv (frattini_eq_bot_of_card_six h6)
  · by_cases hc : IsCyclic H
    swap
    · exact triv (frattini_eq_bot_of_card_four h4 hc)
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
    rw [h4] at hg
    set h : G := (g : G) with hh
    have ho : orderOf h = 4 := by rw [hh, orderOf_coe, hg]
    rw [h4] at hmul
    have hG : Nat.card G = 8 ∨ Nat.card G = 12 ∨ Nat.card G = 16 := by omega
    rcases hG with hG | hG | hG
    · exact nil 3 (by rw [hG]; norm_num)
    swap
    · exact nil 4 (by rw [hG]; norm_num)
    rw [frattini_cyclic_four g hg h4, MonoidHom.map_zpowers, zpowers_le]
    show h ^ 2 ∈ frattini G
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hZ : Nat.card (zpowers h) = 4 := by rw [Nat.card_zpowers, ho]
    have h3 : (zpowers h).index = 3 := by
      have := card_mul_index (zpowers h)
      rw [hZ, hG] at this; omega
    have hp : IsPGroup 2 (zpowers h) := IsPGroup.of_card (n := 2) (by rw [hZ]; norm_num)
    let P : Sylow 2 G := hp.toSylow (by rw [h3]; decide)
    have hP : (P : Subgroup G) = zpowers h := rfl
    have hPc : IsCyclic P := by
      change IsCyclic (zpowers h); infer_instance
    have hmin : (Nat.card G).minFac = 2 := by rw [hG]; norm_num
    have hcomp := IsCyclic.isComplement' hmin hPc
    set N := (MonoidHom.transferSylow P (hPc.normalizer_le_centralizer hmin)).ker with hNdef
    have hNn : N.Normal := by rw [hNdef]; infer_instance
    have hNc : Nat.card N = 3 := by
      have := hcomp.card_mul_card
      rw [hP, hZ, hG] at this; omega
    have hcomm : ∀ x ∈ N, h ^ 2 * x = x * h ^ 2 := by
      intro x hx
      by_cases hx1 : x = 1
      · simp [hx1]
      have hxo : orderOf x = 3 := by
        have hd : orderOf (⟨x, hx⟩ : N) ∣ 3 := hNc ▸ orderOf_dvd_natCard _
        rw [orderOf_mk] at hd
        rcases (Nat.dvd_prime Nat.prime_three).1 hd with e | e
        · exact absurd (orderOf_eq_one_iff.1 e) hx1
        · exact e
      have hxN : zpowers x = N := by
        apply eq_of_le_of_card_ge (zpowers_le.2 hx)
        rw [Nat.card_zpowers, hxo, hNc]
      have hc : h * x * h⁻¹ ∈ zpowers x := hxN ▸ hNn.conj_mem x hx h
      have : h * x * h⁻¹ = x ∨ h * x * h⁻¹ = x⁻¹ := by
        obtain ⟨n, hn'⟩ := mem_zpowers_iff.1 hc
        have h3x : x ^ (3 : ℤ) = 1 := by
          have := pow_orderOf_eq_one x
          rw [hxo] at this; exact_mod_cast this
        have hred : x ^ n = x ^ (n % 3) := by
          conv_lhs => rw [← Int.emod_add_mul_ediv n 3, zpow_add, zpow_mul, h3x, one_zpow, mul_one]
        have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases this with e | e | e <;> rw [hred, e] at hn'
        · exfalso
          rw [zpow_zero] at hn'
          apply hx1
          have := congrArg (fun t => h⁻¹ * t * h) hn'
          simpa [mul_assoc] using this.symm
        · left; rw [← hn', zpow_one]
        · right
          rw [← hn']
          apply eq_inv_of_mul_eq_one_left
          rw [← zpow_add_one]; exact h3x
      have h2 : h ^ 2 * x * (h ^ 2)⁻¹ = x := by
        have e : h ^ 2 * x * (h ^ 2)⁻¹ = h * (h * x * h⁻¹) * h⁻¹ := by
          rw [pow_two]; group
        rcases this with e1 | e1
        · rw [e, e1, e1]
        · have e2 : h * x⁻¹ * h⁻¹ = (h * x * h⁻¹)⁻¹ := by group
          rw [e, e1, e2, e1, inv_inv]
      exact mul_inv_eq_iff_eq_mul.1 h2
    have hcentral : h ^ 2 ∈ center G := by
      rw [mem_center_iff]
      intro y
      have hy : y ∈ N ⊔ zpowers h := by
        rw [← hP, hcomp.sup_eq_top]; trivial
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_of_normal_left.1 hy
      have hb' : Commute (h ^ 2) b := by
        obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 hb
        exact (Commute.refl h).pow_left 2 |>.zpow_right n
      exact ((Commute.mul_right (show Commute (h ^ 2) a from hcomm a ha) hb')).symm
    refine mem_frattini_iff.2 fun M hM => ?_
    by_contra hz
    have hZn : (zpowers (h ^ 2)).Normal := by
      refine ⟨fun a ha y => ?_⟩
      obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 ha
      have : y * (h ^ 2) ^ n = (h ^ 2) ^ n * y :=
        mem_center_iff.1 (zpow_mem hcentral n) y
      rw [this, mul_inv_cancel_right]; exact zpow_mem (mem_zpowers _) n
    have ht : M ⊔ zpowers (h ^ 2) = ⊤ :=
      hM.2 _ (lt_of_le_of_ne le_sup_left fun e => hz (e ▸ Subgroup.mem_sup_right (mem_zpowers _)))
    have h2 : orderOf (h ^ 2) = 2 := by
      rw [orderOf_pow' h two_ne_zero, ho]; decide
    have hMi : M.index = 2 := by
      rw [index_eq_two_iff]
      refine ⟨h ^ 2, fun b => ?_⟩
      have hb : b ∈ M ⊔ zpowers (h ^ 2) := by rw [ht]; trivial
      obtain ⟨m, hm, c, hc, rfl⟩ := mem_sup_of_normal_right.1 hb
      have hz2 : h ^ 2 * h ^ 2 = 1 := by
        have := pow_orderOf_eq_one (h ^ 2)
        rwa [h2, pow_two (h ^ 2)] at this
      have : c = 1 ∨ c = h ^ 2 := by
        obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 hc
        have hz2' : (h ^ 2) ^ (2 : ℤ) = 1 := by
          rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, pow_two (h ^ 2), hz2]
        rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
        · left; rw [hk, ← two_mul, zpow_mul, hz2', one_zpow]
        · right; rw [hk, zpow_add, zpow_mul, hz2', one_zpow, one_mul, zpow_one]
      rcases this with rfl | rfl
      · refine Or.inr ⟨by rw [mul_one]; exact hm, fun hh' => hz ?_⟩
        rw [mul_one] at hh'
        have := mul_mem (inv_mem hm) hh'
        rwa [inv_mul_cancel_left] at this
      · refine Or.inl ⟨by rwa [mul_assoc, hz2, mul_one], fun hh' => hz ?_⟩
        have := mul_mem (inv_mem hm) hh'
        rwa [inv_mul_cancel_left] at this
    exact hz (sq_mem_of_index_two hMi h)
  · have hG : Nat.card G = 16 := by
      rw [h8] at hmul; omega
    exact nil 4 (by rw [hG]; norm_num)
  · have h2 : H.index = 2 := by
      rw [h9] at hmul; omega
    exact absurd (normal_of_index_eq_two h2) hn

/-- A subgroup supplementing `N`, minimal with that property, meets `N` inside every maximal
subgroup; so `Φ(G/N)` lies in the image of the Frattini subgroup of that supplement. -/
theorem frattini_quotient_le_of_sub [Finite G] (N : Subgroup G) [N.Normal]
    (sub : ∀ H : Subgroup G, (frattini H).map H.subtype ≤ frattini G) :
    frattini (G ⧸ N) ≤ (frattini G).map (QuotientGroup.mk' N) := by
  obtain ⟨H, -, hH⟩ : ∃ H ≤ (⊤ : Subgroup G), Minimal (fun H : Subgroup G => H ⊔ N = ⊤) H :=
    exists_minimal_le_of_wellFoundedLT (fun H : Subgroup G => H ⊔ N = ⊤) ⊤ (by simp)
  let f : H →* G ⧸ N := (QuotientGroup.mk' N).comp H.subtype
  have hsur : Function.Surjective f := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    have : g ∈ H ⊔ N := by rw [hH.1]; trivial
    obtain ⟨h, hh, n, hn, rfl⟩ := mem_sup_of_normal_right.1 this
    refine ⟨⟨h, hh⟩, ?_⟩
    have : (QuotientGroup.mk' N) n = 1 := (QuotientGroup.eq_one_iff n).2 hn
    show (QuotientGroup.mk' N) h = (QuotientGroup.mk' N) (h * n)
    rw [map_mul, this, mul_one]
  have hk : ∀ y : H, y ∈ f.ker ↔ (y : G) ∈ N := fun y => QuotientGroup.eq_one_iff (y : G)
  intro q hq
  obtain ⟨x, rfl⟩ := hsur q
  have hx : x ∈ frattini H := by
    refine mem_frattini_iff.2 fun M hM => ?_
    have hker : f.ker ≤ M := by
      by_contra hc
      have hkn : f.ker.Normal := inferInstance
      have ht : M ⊔ f.ker = ⊤ := hM.2 _ (lt_of_le_of_ne le_sup_left fun e => hc (e ▸ le_sup_right))
      have hM' : M.map H.subtype ⊔ N = ⊤ := by
        rw [eq_top_iff, ← hH.1]
        refine sup_le (fun h hh => ?_) le_sup_right
        have : (⟨h, hh⟩ : H) ∈ M ⊔ f.ker := by rw [ht]; trivial
        obtain ⟨m, hm, k, hk', e⟩ := mem_sup_of_normal_right.1 this
        have e' : (m : G) * (k : G) = h := congrArg Subtype.val e
        rw [← e']
        exact mul_mem (Subgroup.mem_sup_left ⟨m, hm, rfl⟩) (Subgroup.mem_sup_right ((hk k).1 hk'))
      have hle := hH.2 hM' (map_subtype_le M)
      apply hM.1
      rw [eq_top_iff]
      intro y _
      obtain ⟨m, hm, e⟩ := hle y.2
      have : m = y := Subtype.ext e
      exact this ▸ hm
    have := mem_frattini_iff.1 hq _ (coatom_map f hsur hM hker)
    have h2 : x ∈ (M.map f).comap f := this
    rwa [comap_map_eq_self hker] at h2
  exact ⟨(x : G), sub H ⟨x, hx, rfl⟩, rfl⟩

end Shared

/-! ### Subgroups need not meet the centre -/

open DihedralGroup in
/-- grp.nilpotent.false-every-subgroup-meets-centre.witness -/
theorem every_subgroup_meets_centre :
    Group.IsNilpotent (DihedralGroup 4) ∧
    (zpowers (sr 0 : DihedralGroup 4) : Set (DihedralGroup 4)) = {1, sr 0} ∧
    (center (DihedralGroup 4) : Set (DihedralGroup 4)) = {1, r 2} ∧
    zpowers (sr 0 : DihedralGroup 4) ≠ ⊥ ∧
    zpowers (sr 0 : DihedralGroup 4) ⊓ center (DihedralGroup 4) = ⊥ ∧
    (sr 0 : DihedralGroup 4)⁻¹ * (r 1)⁻¹ * sr 0 * r 1 = r 2 ∧
    (r 2 : DihedralGroup 4) ∉ zpowers (sr 0 : DihedralGroup 4) ∧
    ¬ (zpowers (sr 0 : DihedralGroup 4)).Normal ∧
    ¬ (∀ (G : Type) [Group G] [Group.IsNilpotent G] (H : Subgroup G),
      H ≠ ⊥ → H ⊓ center G ≠ ⊥) := by
  have nil : Group.IsNilpotent (DihedralGroup 4) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (IsPGroup.of_card (p := 2) (n := 3) (by rw [DihedralGroup.nat_card]; norm_num)).isNilpotent
  have hH : ∀ x : DihedralGroup 4, x ∈ zpowers (sr 0 : DihedralGroup 4) ↔ x = 1 ∨ x = sr 0 := by
    intro x
    rw [← (isOfFinOrder_of_finite _).mem_powers_iff_mem_zpowers,
      (isOfFinOrder_of_finite _).mem_powers_iff_mem_range_orderOf, orderOf_sr]
    simp [Finset.range_add_one, or_comm]
  have hZ : ∀ x : DihedralGroup 4, x ∈ center (DihedralGroup 4) ↔ x = 1 ∨ x = r 2 := by
    intro x
    rw [mem_center_iff]
    revert x; decide
  have hne : zpowers (sr 0 : DihedralGroup 4) ≠ ⊥ := by
    rw [Ne, zpowers_eq_bot]; decide
  have hinf : zpowers (sr 0 : DihedralGroup 4) ⊓ center (DihedralGroup 4) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨h1, h2⟩ := mem_inf.1 hx
    rw [hH] at h1; rw [hZ] at h2; rw [mem_bot]
    rcases h1 with h1 | h1
    · exact h1
    · subst h1
      rcases h2 with h2 | h2
      · exact h2
      · exact absurd h2 (by decide)
  have hr : (r 2 : DihedralGroup 4) ∉ zpowers (sr 0 : DihedralGroup 4) := by
    rw [hH]; decide
  refine ⟨nil, ?_, ?_, hne, hinf, by decide, hr, ?_, ?_⟩
  · ext x; simp [hH]
  · ext x; simp [hZ]
  · intro hn
    apply hr
    have h1 := hn.conj_mem (sr 0) (mem_zpowers _) (r 1)⁻¹
    have h2 := mul_mem (inv_mem (mem_zpowers (sr 0 : DihedralGroup 4))) h1
    have e : (sr 0 : DihedralGroup 4)⁻¹ * ((r 1)⁻¹ * sr 0 * (r 1)⁻¹⁻¹) = r 2 := by decide
    rwa [e] at h2
  · intro h
    exact h (DihedralGroup 4) _ hne hinf

/-! ### Nilpotency is not closed under extensions -/

theorem s3_commutator_A3 :
    ⁅alternatingGroup (Fin 3), (⊤ : Subgroup (Equiv.Perm (Fin 3)))⁆ = alternatingGroup (Fin 3) := by
  refine le_antisymm (commutator_le_left _ _) fun x hx => ?_
  have h : ∀ x ∈ alternatingGroup (Fin 3), ∃ a ∈ alternatingGroup (Fin 3),
      ∃ b : Equiv.Perm (Fin 3), ⁅a, b⁆ = x := by
    simp only [Equiv.Perm.mem_alternatingGroup, commutatorElement_def]; decide
  obtain ⟨a, ha, b, rfl⟩ := h x hx
  exact commutator_mem_commutator ha (mem_top b)

theorem s3_not_nilpotent : ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) := by
  intro h
  obtain ⟨n, hn⟩ := nilpotent_iff_lowerCentralSeries.1 h
  have key : ∀ n, alternatingGroup (Fin 3) ≤
      (⊤ : Subgroup (Equiv.Perm (Fin 3))).lowerCentralSeries n := by
    intro n
    induction n with
    | zero => exact le_top
    | succ n ih =>
      rw [Subgroup.lowerCentralSeries_succ]
      exact s3_commutator_A3.ge.trans (commutator_mono ih le_rfl)
  have h1 := key n
  rw [hn, le_bot_iff] at h1
  have h2 : (c[0, 1, 2] : Equiv.Perm (Fin 3)) ∈ alternatingGroup (Fin 3) := by
    rw [Equiv.Perm.mem_alternatingGroup]; decide
  rw [h1, mem_bot] at h2
  exact absurd h2 (by decide)

theorem s3_card_A3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]; decide

theorem s3_index_A3 : (alternatingGroup (Fin 3)).index = 2 :=
  alternatingGroup.index_eq_two

/-- grp.nilpotent.false-extension-closed.witness -/
theorem extension_closed :
    (alternatingGroup (Fin 3)).Normal ∧
    Nonempty (alternatingGroup (Fin 3) ≃* Multiplicative (ZMod 3)) ∧
    Nonempty (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3) ≃* Multiplicative (ZMod 2)) ∧
    (Group.IsNilpotent (alternatingGroup (Fin 3)) ∧
      Group.nilpotencyClass (alternatingGroup (Fin 3)) = 1) ∧
    (Group.IsNilpotent (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) ∧
      Group.nilpotencyClass (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) = 1) ∧
    ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) ∧
    ⁅alternatingGroup (Fin 3), (⊤ : Subgroup (Equiv.Perm (Fin 3)))⁆ = alternatingGroup (Fin 3) ∧
    ¬ (∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal],
      Group.IsNilpotent N → Group.IsNilpotent (G ⧸ N) → Group.IsNilpotent G) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have c3 := s3_card_A3
  have c2 : Nat.card (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) = 2 := by
    rw [← Subgroup.index_eq_card]; exact s3_index_A3
  have cyc3 : IsCyclic (alternatingGroup (Fin 3)) := isCyclic_of_prime_card c3
  have cyc2 : IsCyclic (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) := isCyclic_of_prime_card c2
  have class_one : ∀ (A : Type) [Group A] [IsCyclic A] [Nontrivial A],
      Group.IsNilpotent A ∧ Group.nilpotencyClass A = 1 := by
    intro A _ _ _
    let _ : CommGroup A := IsCyclic.commGroup
    have hn : Group.IsNilpotent A := inferInstance
    refine ⟨hn, le_antisymm CommGroup.nilpotencyClass_le_one ?_⟩
    by_contra h
    have h0 : (⊤ : Subgroup A).lowerCentralSeries 0 = ⊥ :=
      lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.2 (by omega)
    rw [Subgroup.lowerCentralSeries_zero] at h0
    exact top_ne_bot h0
  have nt3 : Nontrivial (alternatingGroup (Fin 3)) :=
    Finite.one_lt_card_iff_nontrivial.1 (by rw [c3]; norm_num)
  have nt2 : Nontrivial (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) :=
    Finite.one_lt_card_iff_nontrivial.1 (by rw [c2]; norm_num)
  have h3 := class_one (alternatingGroup (Fin 3))
  have h2 := class_one (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3))
  refine ⟨inferInstance, ⟨?_⟩, ⟨?_⟩, h3, h2, s3_not_nilpotent, s3_commutator_A3, ?_⟩
  · exact mulEquivOfPrimeCardEq (p := 3) c3 (by simp)
  · exact mulEquivOfPrimeCardEq (p := 2) c2 (by simp)
  · intro h
    exact s3_not_nilpotent (h _ (alternatingGroup (Fin 3)) h3.1 h2.1)

/-! ### A finite group with trivial Frattini subgroup need not be a product of simple groups -/

theorem s3_normal (N : Subgroup (Equiv.Perm (Fin 3))) (hN : N.Normal) :
    N = ⊥ ∨ N = alternatingGroup (Fin 3) ∨ N = ⊤ := by
  by_cases h : N ≤ alternatingGroup (Fin 3)
  · have hd : Nat.card N ∣ 3 := by
      have := card_dvd_of_le h
      rwa [s3_card_A3] at this
    rcases (Nat.dvd_prime Nat.prime_three).1 hd with e | e
    · exact Or.inl (eq_bot_of_card_eq _ e)
    · exact Or.inr (Or.inl (eq_of_le_of_card_ge h (by rw [e, s3_card_A3])))
  · right; right
    obtain ⟨x, hx, hxA⟩ := not_le_iff_exists_mem_notMem.1 h
    have conj : ∀ x y : Equiv.Perm (Fin 3), x ∉ alternatingGroup (Fin 3) →
        y ∉ alternatingGroup (Fin 3) → ∃ g, g * x * g⁻¹ = y := by
      simp only [Equiv.Perm.mem_alternatingGroup]; decide
    have gen : ∀ z : Equiv.Perm (Fin 3), z ∉ alternatingGroup (Fin 3) ∨ ∃ a b : Equiv.Perm (Fin 3),
        a ∉ alternatingGroup (Fin 3) ∧ b ∉ alternatingGroup (Fin 3) ∧ a * b = z := by
      simp only [Equiv.Perm.mem_alternatingGroup]; decide
    have odd : ∀ a, a ∉ alternatingGroup (Fin 3) → a ∈ N := by
      intro a ha
      obtain ⟨g, rfl⟩ := conj x a hxA ha
      exact hN.conj_mem x hx g
    rw [eq_top_iff]
    intro z _
    rcases gen z with hz | ⟨a, b, ha, hb, rfl⟩
    · exact odd z hz
    exact mul_mem (odd a ha) (odd b hb)

theorem s3_frattini : frattini (Equiv.Perm (Fin 3)) = ⊥ := by
  have hsw : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ∉ alternatingGroup (Fin 3) := by
    rw [Equiv.Perm.mem_alternatingGroup]; decide
  have o : orderOf (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) = 2 :=
    Equiv.Perm.IsSwap.orderOf ⟨0, 1, by decide, rfl⟩
  have hne : zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ≠ ⊤ := by
    intro h
    have := congrArg (fun K : Subgroup (Equiv.Perm (Fin 3)) => Nat.card K) h
    simp only [Nat.card_zpowers, o, card_top, Nat.card_perm, Nat.card_fin] at this
    exact absurd this (by decide)
  rcases s3_normal (frattini _) inferInstance with h | h | h
  · exact h
  · exfalso
    apply hne
    apply frattini_nongenerating
    rw [h]
    have h1 : alternatingGroup (Fin 3) <
        zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ⊔ alternatingGroup (Fin 3) :=
      lt_of_le_of_ne le_sup_right fun e => hsw (e.ge (Subgroup.mem_sup_left (mem_zpowers _)))
    exact (coatom_of_index_prime (by rw [s3_index_A3]; exact Nat.prime_two)).2 _ h1
  · exfalso
    apply hne
    apply frattini_nongenerating
    rw [h, sup_top_eq]

/-- grp.nilpotent.false-frattini-free-is-product-of-simples.witness -/
theorem frattini_free_product :
    frattini (Equiv.Perm (Fin 3)) = ⊥ ∧
    (∀ N : Subgroup (Equiv.Perm (Fin 3)), N.Normal ↔
      N = ⊥ ∨ N = alternatingGroup (Fin 3) ∨ N = ⊤) ∧
    ¬ IsSimpleGroup (Equiv.Perm (Fin 3)) ∧
    (∀ (A B : Type) [Group A] [Group B], Nonempty (Equiv.Perm (Fin 3) ≃* A × B) →
      Subsingleton A ∨ Subsingleton B) ∧
    (∀ (ι : Type) [Finite ι] (T : ι → Type) [∀ i, Group (T i)] [∀ i, IsSimpleGroup (T i)],
      IsEmpty (Equiv.Perm (Fin 3) ≃* ((i : ι) → T i))) ∧
    (∀ t : Equiv.Perm (Fin 3), t.IsSwap → IsCoatom (zpowers t) ∧ ¬ (zpowers t).Normal) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G], frattini G = ⊥ →
      ∃ (ι : Type) (_ : Finite ι) (T : ι → Type) (_ : ∀ i, Group (T i)),
        (∀ i, IsSimpleGroup (T i)) ∧ Nonempty (G ≃* ((i : ι) → T i))) := by
  have neA : alternatingGroup (Fin 3) ≠ ⊥ := by
    intro h
    have := s3_card_A3
    rw [h, card_bot] at this; omega
  have neT : alternatingGroup (Fin 3) ≠ ⊤ := by
    intro h
    have := s3_index_A3
    rw [h, index_top] at this; omega
  have normal_iff : ∀ N : Subgroup (Equiv.Perm (Fin 3)), N.Normal ↔
      N = ⊥ ∨ N = alternatingGroup (Fin 3) ∨ N = ⊤ := by
    intro N
    refine ⟨s3_normal N, ?_⟩
    rintro (rfl | rfl | rfl) <;> infer_instance
  have ns : ¬ IsSimpleGroup (Equiv.Perm (Fin 3)) := by
    intro h
    rcases h.eq_bot_or_eq_top_of_normal (alternatingGroup (Fin 3)) with h | h
    · exact neA h
    · exact neT h
  have two : ∀ M N : Subgroup (Equiv.Perm (Fin 3)), M.Normal → N.Normal → M ⊓ N = ⊥ →
      M ≠ ⊥ → N ≠ ⊥ → False := by
    intro M N hM hN h hM0 hN0
    rcases s3_normal M hM with rfl | rfl | rfl <;> rcases s3_normal N hN with rfl | rfl | rfl <;>
      first
      | exact hM0 rfl
      | exact hN0 rfl
      | (rw [inf_idem] at h; exact neA h)
      | (rw [inf_top_eq] at h; exact neA h)
      | (rw [top_inf_eq] at h; exact neA h)
      | (rw [top_inf_eq] at h; exact hM0 h)
  have prod : ∀ (A B : Type) [Group A] [Group B], Nonempty (Equiv.Perm (Fin 3) ≃* A × B) →
      Subsingleton A ∨ Subsingleton B := by
    rintro A B _ _ ⟨e⟩
    by_contra h
    rw [not_or, not_subsingleton_iff_nontrivial, not_subsingleton_iff_nontrivial] at h
    obtain ⟨hA, hB⟩ := h
    let p : Equiv.Perm (Fin 3) →* A := (MonoidHom.fst A B).comp e.toMonoidHom
    let q : Equiv.Perm (Fin 3) →* B := (MonoidHom.snd A B).comp e.toMonoidHom
    apply two p.ker q.ker inferInstance inferInstance
    · rw [eq_bot_iff]
      intro x hx
      obtain ⟨h1, h2⟩ := mem_inf.1 hx
      rw [mem_bot]
      apply e.injective
      rw [map_one]
      exact Prod.ext h1 h2
    · intro h
      obtain ⟨b, hb⟩ := exists_ne (1 : B)
      have : e.symm (1, b) ∈ p.ker := by
        show (e (e.symm (1, b))).1 = 1
        rw [e.apply_symm_apply]
      rw [h, mem_bot, MulEquiv.map_eq_one_iff] at this
      exact hb (Prod.ext_iff.1 this).2
    · intro h
      obtain ⟨a, ha⟩ := exists_ne (1 : A)
      have : e.symm (a, 1) ∈ q.ker := by
        show (e (e.symm (a, 1))).2 = 1
        rw [e.apply_symm_apply]
      rw [h, mem_bot, MulEquiv.map_eq_one_iff] at this
      exact ha (Prod.ext_iff.1 this).1
  have simples : ∀ (ι : Type) [Finite ι] (T : ι → Type) [∀ i, Group (T i)]
      [∀ i, IsSimpleGroup (T i)], IsEmpty (Equiv.Perm (Fin 3) ≃* ((i : ι) → T i)) := by
    intro ι _ T _ _
    classical
    refine ⟨fun e => ?_⟩
    let p : (i : ι) → Equiv.Perm (Fin 3) →* T i :=
      fun i => (Pi.evalMonoidHom T i).comp e.toMonoidHom
    have sub : Subsingleton ι := by
      refine ⟨fun i j => ?_⟩
      by_contra hij
      have mem : ∀ (k : ι) (t : T k), t ≠ 1 →
          e.symm (Pi.mulSingle k t) ≠ 1 ∧
          ∀ l, l ≠ k → e.symm (Pi.mulSingle k t) ∈ (p l).ker := by
        intro k t ht
        refine ⟨fun h => ht ?_, fun l hl => ?_⟩
        · rw [MulEquiv.map_eq_one_iff, Pi.mulSingle_eq_one_iff] at h; exact h
        · rw [MonoidHom.mem_ker]
          simp [p, Pi.mulSingle_eq_of_ne hl]
      obtain ⟨a, ha⟩ := exists_ne (1 : T i)
      obtain ⟨b, hb⟩ := exists_ne (1 : T j)
      let K : ι → Subgroup (Equiv.Perm (Fin 3)) := fun k => ⨅ (l) (_ : l ≠ k), (p l).ker
      have Kn : ∀ k, (K k).Normal := fun k =>
        normal_iInf_normal fun l => normal_iInf_normal fun _ => inferInstance
      have Kmem : ∀ (k : ι) (t : T k), t ≠ 1 → e.symm (Pi.mulSingle k t) ∈ K k := by
        intro k t ht
        simp only [K, mem_iInf]
        exact (mem k t ht).2
      have Kne : ∀ (k : ι) (t : T k), t ≠ 1 → K k ≠ ⊥ := by
        intro k t ht h
        have := Kmem k t ht
        rw [h, mem_bot] at this
        exact (mem k t ht).1 this
      apply two (K i) (K j) (Kn i) (Kn j) ?_ (Kne i a ha) (Kne j b hb)
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨h1, h2⟩ := mem_inf.1 hx
      simp only [K, mem_iInf, MonoidHom.mem_ker] at h1 h2
      rw [mem_bot]
      apply e.injective
      rw [map_one]
      funext l
      by_cases hl : l = i
      · exact h2 l (by rw [hl]; exact hij)
      · exact h1 l hl
    rcases isEmpty_or_nonempty ι with h | ⟨⟨i⟩⟩
    · have : Subsingleton (Equiv.Perm (Fin 3)) := e.injective.subsingleton
      exact absurd (Subsingleton.elim (Equiv.swap (0 : Fin 3) 1) 1) (by decide)
    · have inj : Function.Injective (p i) := by
        intro x y h
        apply e.injective
        funext l
        rw [Subsingleton.elim l i]; exact h
      have sur : Function.Surjective (p i) := by
        intro t
        exact ⟨e.symm (Pi.mulSingle i t), by simp [p]⟩
      let f := MulEquiv.ofBijective (p i) ⟨inj, sur⟩
      have : Nontrivial (Equiv.Perm (Fin 3)) := ⟨⟨Equiv.swap 0 1, 1, by decide⟩⟩
      exact ns (IsSimpleGroup.isSimpleGroup_of_surjective f.symm.toMonoidHom f.symm.surjective)
  refine ⟨s3_frattini, normal_iff, ns, prod, simples, ?_, ?_⟩
  · intro t ht
    have o := ht.orderOf
    have hI : (zpowers t).index = 3 := by
      have := card_mul_index (zpowers t)
      rw [Nat.card_zpowers, o, Nat.card_perm, Nat.card_fin, show Nat.factorial 3 = 6 by decide] at this
      omega
    refine ⟨coatom_of_index_prime (by rw [hI]; exact Nat.prime_three), fun hn => ?_⟩
    have c : Nat.card (zpowers t) = 2 := by rw [Nat.card_zpowers, o]
    rcases s3_normal _ hn with h | h | h
    · rw [h, card_bot] at c; omega
    · rw [h, s3_card_A3] at c; omega
    · rw [h, card_top, Nat.card_perm, Nat.card_fin] at c; exact absurd c (by decide)
  · intro h
    obtain ⟨ι, _, T, _, hs, ⟨e⟩⟩ := h (Equiv.Perm (Fin 3)) s3_frattini
    exact (simples ι T).false e

/-! ### The Fitting subgroup need not contain its centraliser -/

/-- grp.nilpotent.false-fitting-self-centralising-in-general.witness -/
theorem fitting_self_centralising_general :
    IsSimpleGroup (alternatingGroup (Fin 5)) ∧
    Nat.card (alternatingGroup (Fin 5)) = 60 ∧
    (c[0, 1, 2] : Equiv.Perm (Fin 5)) * (Equiv.swap 0 1 * Equiv.swap 2 3) = c[0, 2, 3] ∧
    (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 5)) * c[0, 1, 2] = c[1, 3, 2] ∧
    fittingSubgroup (alternatingGroup (Fin 5)) = ⊥ ∧
    centralizer (fittingSubgroup (alternatingGroup (Fin 5)) : Set (alternatingGroup (Fin 5))) = ⊤ ∧
    ¬ centralizer (fittingSubgroup (alternatingGroup (Fin 5)) : Set (alternatingGroup (Fin 5))) ≤
      fittingSubgroup (alternatingGroup (Fin 5)) ∧
    ⁅(⊤ : Subgroup (alternatingGroup (Fin 5))), (⊤ : Subgroup (alternatingGroup (Fin 5)))⁆ =
      (⊤ : Subgroup (alternatingGroup (Fin 5))) ∧
    (∀ n, Subgroup.derivedSeries (alternatingGroup (Fin 5)) n = ⊤) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 60 →
      centralizer (fittingSubgroup G : Set G) ≤ fittingSubgroup G) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G],
      centralizer (fittingSubgroup G : Set G) ≤ fittingSubgroup G) := by
  have simple : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])
  have card : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  have m1 : (c[0, 1, 2] : Equiv.Perm (Fin 5)) ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup]; decide
  have m2 : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 5)) ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup]; decide
  have nab : ¬ ∀ a b : alternatingGroup (Fin 5), a * b = b * a := by
    intro h
    have : (c[0, 1, 2] : Equiv.Perm (Fin 5)) * (Equiv.swap 0 1 * Equiv.swap 2 3) =
        (Equiv.swap 0 1 * Equiv.swap 2 3) * c[0, 1, 2] :=
      congrArg Subtype.val (h ⟨_, m1⟩ ⟨_, m2⟩)
    exact absurd this (by decide)
  have zbot : center (alternatingGroup (Fin 5)) = ⊥ := by
    rcases simple.eq_bot_or_eq_top_of_normal (center (alternatingGroup (Fin 5)))
      with h | h
    · exact h
    · exact absurd (fun a b => (mem_center_iff.1 (h ▸ mem_top a : a ∈ center _) b).symm) nab
  have nt : Nontrivial (alternatingGroup (Fin 5)) :=
    Finite.one_lt_card_iff_nontrivial.1 (by rw [card]; norm_num)
  have fbot : fittingSubgroup (alternatingGroup (Fin 5)) = ⊥ := by
    have := fittingSubgroup_characteristic (G := alternatingGroup (Fin 5))
    have : (fittingSubgroup (alternatingGroup (Fin 5))).Normal := inferInstance
    rcases simple.eq_bot_or_eq_top_of_normal (fittingSubgroup (alternatingGroup (Fin 5))) with h | h
    · exact h
    · exfalso
      have hn : Group.IsNilpotent (fittingSubgroup (alternatingGroup (Fin 5))) :=
        fittingSubgroup_isNilpotent
      rw [h] at hn
      have : Group.IsNilpotent (alternatingGroup (Fin 5)) :=
        Group.nilpotent_of_mulEquiv (Subgroup.topEquiv (G := alternatingGroup (Fin 5)))
      exact absurd zbot (Group.IsNilpotent.center_ne_bot (alternatingGroup (Fin 5)))
  have ctop : centralizer (fittingSubgroup (alternatingGroup (Fin 5)) :
      Set (alternatingGroup (Fin 5))) = ⊤ := by
    rw [fbot, eq_top_iff]
    intro g _
    rw [mem_centralizer_iff]
    intro h hh
    rw [SetLike.mem_coe, mem_bot] at hh
    rw [hh, one_mul, mul_one]
  have nle : ¬ centralizer (fittingSubgroup (alternatingGroup (Fin 5)) :
      Set (alternatingGroup (Fin 5))) ≤ fittingSubgroup (alternatingGroup (Fin 5)) := by
    rw [ctop, fbot, top_le_iff]
    exact bot_ne_top
  have perf : ⁅(⊤ : Subgroup (alternatingGroup (Fin 5))), (⊤ : Subgroup (alternatingGroup (Fin 5)))⁆ = (⊤ : Subgroup (alternatingGroup (Fin 5))) := by
    have hn : (⁅(⊤ : Subgroup (alternatingGroup (Fin 5))), (⊤ : Subgroup (alternatingGroup (Fin 5)))⁆).Normal := inferInstance
    rcases simple.eq_bot_or_eq_top_of_normal (⁅(⊤ : Subgroup (alternatingGroup (Fin 5))), (⊤ : Subgroup (alternatingGroup (Fin 5)))⁆) with h | h
    · exfalso
      apply nab
      intro a b
      have : ⁅a, b⁆ ∈ ⁅(⊤ : Subgroup (alternatingGroup (Fin 5))), (⊤ : Subgroup (alternatingGroup (Fin 5)))⁆ :=
        commutator_mem_commutator (mem_top a) (mem_top b)
      rw [h, mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
      exact this
    · exact h
  have der : ∀ n, Subgroup.derivedSeries (alternatingGroup (Fin 5)) n = ⊤ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Subgroup.derivedSeries_succ, ih, perf]
  have small : ∀ (G : Type) [Group G] [Finite G], Nat.card G < 60 →
      centralizer (fittingSubgroup G : Set G) ≤ fittingSubgroup G := by
    intro G _ _ h
    have := Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups1.Orders.minimal G h
    exact (Arche.Lessons.Nilpotent.FittingSolvable.fitting_self_centralising (G := G)).1
  exact ⟨simple, card, by decide, by decide, fbot, ctop, nle, perf, der, small,
    fun h => nle (h (alternatingGroup (Fin 5)))⟩

/-! ### The direct sum of the dihedral 2-groups -/

section Dihedral

open DihedralGroup

variable (n : ℕ)

theorem dih_series_le (j : ℕ) (hj : 1 ≤ j) :
    (⊤ : Subgroup (DihedralGroup (2 ^ n))).lowerCentralSeries j ≤
      zpowers (r (2 ^ j : ZMod (2 ^ n))) := by
  have mem : ∀ c : ZMod (2 ^ n), r (2 ^ j * c) ∈ zpowers (r (2 ^ j : ZMod (2 ^ n))) := by
    intro c
    refine mem_zpowers_iff.2 ⟨(c.val : ℤ), ?_⟩
    rw [r_zpow]; congr 1
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  induction j, hj using Nat.le_induction with
  | base =>
    rw [Subgroup.lowerCentralSeries_succ, commutator_le]
    intro x _ g _
    rw [commutatorElement_def]
    rcases x with a | a <;> rcases g with b | b <;>
      simp only [inv_r, inv_sr, r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr]
    · convert mem 0 using 2; ring
    · convert mem a using 2; ring
    · convert mem (-b) using 2; ring
    · convert mem (b - a) using 2; ring
  | succ j hj ih =>
    rw [Subgroup.lowerCentralSeries_succ, commutator_le]
    intro x hx g _
    obtain ⟨m, rfl⟩ := mem_zpowers_iff.1 (ih (fun c => by
      refine mem_zpowers_iff.2 ⟨(c.val : ℤ), ?_⟩
      rw [r_zpow]; congr 1
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]) hx)
    rw [commutatorElement_def, r_zpow]
    rcases g with b | b <;> simp only [inv_r, inv_sr, r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr]
    · convert mem 0 using 2; ring
    · convert mem (m : ZMod (2 ^ n)) using 2; ring

theorem dih_series_mem (j : ℕ) :
    r (2 ^ j : ZMod (2 ^ n)) ∈ (⊤ : Subgroup (DihedralGroup (2 ^ n))).lowerCentralSeries j := by
  induction j with
  | zero => simp [Subgroup.lowerCentralSeries_zero]
  | succ j ih =>
    rw [Subgroup.lowerCentralSeries_succ]
    have : ⁅r (2 ^ j : ZMod (2 ^ n)), sr (0 : ZMod (2 ^ n))⁆ = r (2 ^ (j + 1)) := by
      rw [commutatorElement_def]
      simp only [inv_r, inv_sr, r_mul_sr, sr_mul_r, sr_mul_sr]
      congr 1; ring
    rw [← this]
    exact commutator_mem_commutator ih (mem_top _)

theorem two_pow_eq_zero (j : ℕ) : (2 ^ j : ZMod (2 ^ n)) = 0 ↔ n ≤ j := by
  have : (2 ^ j : ZMod (2 ^ n)) = ((2 ^ j : ℕ) : ZMod (2 ^ n)) := by push_cast; ring
  rw [this, ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right one_lt_two]

theorem dih_nilpotent : Group.IsNilpotent (DihedralGroup (2 ^ n)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (IsPGroup.of_card (p := 2) (n := n + 1)
    (by rw [DihedralGroup.nat_card, pow_succ, mul_comm])).isNilpotent

theorem dih_class (hn : 1 ≤ n) :
    Group.nilpotencyClass (DihedralGroup (2 ^ n)) = n := by
  have := dih_nilpotent n
  apply le_antisymm
  · rw [← lowerCentralSeries_eq_bot_iff_nilpotencyClass_le, eq_bot_iff]
    refine (dih_series_le n n hn).trans ?_
    rw [(two_pow_eq_zero n n).2 le_rfl, r_zero, zpowers_one_eq_bot]
  · by_contra h
    have h1 : (⊤ : Subgroup (DihedralGroup (2 ^ n))).lowerCentralSeries (n - 1) = ⊥ :=
      lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.2 (by omega)
    have h2 := dih_series_mem n (n - 1)
    rw [h1, mem_bot, one_def] at h2
    have := (two_pow_eq_zero n (n - 1)).1 (DihedralGroup.r.inj h2)
    omega

end Dihedral

/-- The `k`th factor, `k = 0, 1, 2, …`, is the dihedral group of order `2^(k+2)`. -/
abbrev Dk (k : ℕ) : Type := DihedralGroup (2 ^ (k + 1))

/-- The direct sum of the factors. -/
def W : Subgroup ((k : ℕ) → Dk k) where
  carrier := {g | {k | g k ≠ 1}.Finite}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    refine (ha.union hb).subset fun k hk => ?_
    by_contra h
    rw [Set.mem_union, not_or] at h
    obtain ⟨h1, h2⟩ := h
    simp only [Set.mem_ofPred_eq, not_not] at h1 h2
    exact hk (by rw [Pi.mul_apply, h1, h2, one_mul])
  inv_mem' := by
    intro a ha
    refine ha.subset fun k hk h => hk ?_
    rw [Pi.inv_apply, h, inv_one]

theorem single_mem (k : ℕ) (x : Dk k) : Pi.mulSingle k x ∈ W := by
  refine (Set.finite_singleton k).subset fun j hj => ?_
  by_contra h
  exact hj (Pi.mulSingle_eq_of_ne h x)

def inc (k : ℕ) : Dk k →* W :=
  (MonoidHom.mulSingle Dk k).codRestrict W (single_mem k)

theorem inc_injective (k : ℕ) : Function.Injective (inc k) := by
  intro x y h
  exact Pi.mulSingle_injective k (congrArg Subtype.val h)

theorem inc_normal (k : ℕ) : (inc k).range.Normal := by
  refine ⟨fun a ha g => ?_⟩
  obtain ⟨x, rfl⟩ := ha
  refine ⟨g.1 k * x * (g.1 k)⁻¹, Subtype.ext ?_⟩
  funext j
  show Pi.mulSingle (M := Dk) k (g.1 k * x * (g.1 k)⁻¹) j = g.1 j * Pi.mulSingle (M := Dk) k x j * (g.1 j)⁻¹
  by_cases h : j = k
  · subst h; rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h, mul_one, mul_inv_cancel]

theorem inc_nilpotent (k : ℕ) : Group.IsNilpotent (inc k).range := by
  have := dih_nilpotent (k + 1)
  exact Group.nilpotent_of_mulEquiv (MonoidHom.ofInjective (inc_injective k))

/-- Elements supported in a finite set of places lie in the subgroup generated by those factors. -/
theorem mem_sup_inc (s : Finset ℕ) :
    ∀ g : W, (∀ k ∉ s, g.1 k = 1) → g ∈ ⨆ k ∈ s, (inc k).range := by
  induction s using Finset.induction_on with
  | empty =>
    intro g hg
    have : g = 1 := Subtype.ext (funext fun k => hg k (by simp))
    rw [this]; exact one_mem _
  | insert a s ha ih =>
    intro g hg
    have h1 : (inc a (g.1 a))⁻¹ * g ∈ ⨆ k ∈ s, (inc k).range := by
      apply ih
      intro k hk
      show (Pi.mulSingle (M := Dk) a (g.1 a) k)⁻¹ * g.1 k = 1
      by_cases h : k = a
      · subst h; rw [Pi.mulSingle_eq_same, inv_mul_cancel]
      · rw [Pi.mulSingle_eq_of_ne h, inv_one, one_mul]
        exact hg k (by simp [h, hk])
    have h2 : g = inc a (g.1 a) * ((inc a (g.1 a))⁻¹ * g) := by rw [mul_inv_cancel_left]
    rw [h2, Finset.iSup_insert]
    exact mul_mem (Subgroup.mem_sup_left ⟨_, rfl⟩) (Subgroup.mem_sup_right h1)

theorem mem_sup_support (g : W) : ∃ s : Finset ℕ, ∀ k ∉ s, g.1 k = 1 := by
  refine ⟨g.2.toFinset, fun k hk => ?_⟩
  by_contra h
  exact hk (g.2.mem_toFinset.2 h)

/-- The subgroup generated by the first `m` factors is the product of those factors. -/
theorem first_class (m : ℕ) :
    Group.IsNilpotent (⨆ k ∈ Finset.range m, (inc k).range : Subgroup W) ∧
      Group.nilpotencyClass (⨆ k ∈ Finset.range m, (inc k).range : Subgroup W) = m := by
  set V : Subgroup W := ⨆ k ∈ Finset.range m, (inc k).range with hV
  have out : ∀ g ∈ V, ∀ k, m ≤ k → g.1 k = 1 := by
    intro g hg k hk
    have : V ≤ ((Pi.evalMonoidHom Dk k).comp W.subtype).ker := by
      rw [hV]
      refine iSup₂_le fun j hj => ?_
      rintro _ ⟨x, rfl⟩
      rw [Finset.mem_range] at hj
      exact Pi.mulSingle_eq_of_ne (show k ≠ j by omega) x
    exact this hg
  let f : V →* ((i : Fin m) → Dk i) :=
    MonoidHom.pi fun i : Fin m => ((Pi.evalMonoidHom Dk i).comp W.subtype).comp V.subtype
  have inj : Function.Injective f := by
    intro a b h
    apply Subtype.ext; apply Subtype.ext; funext k
    by_cases hk : k < m
    · exact (congrFun h ⟨k, hk⟩ :)
    · rw [out _ a.2 k (by omega), out _ b.2 k (by omega)]
  have sur : Function.Surjective f := by
    intro y
    let z : (k : ℕ) → Dk k := fun k => if h : k < m then y ⟨k, h⟩ else 1
    have zW : z ∈ W := by
      refine (Set.finite_Iio m).subset fun k hk => ?_
      by_contra h
      exact hk (dite_eq_right h)
    have zV : (⟨z, zW⟩ : W) ∈ V := by
      apply mem_sup_inc
      intro k hk
      rw [Finset.mem_range] at hk
      exact dite_eq_right hk
    refine ⟨⟨_, zV⟩, funext fun i => ?_⟩
    show z i = y i
    simp only [z, dite_eq_left i.2, Fin.eta]
  let e := MulEquiv.ofBijective f ⟨inj, sur⟩
  have hi : ∀ i : Fin m, Group.IsNilpotent (Dk i) := fun i => dih_nilpotent _
  have hc : ∀ i : Fin m, Group.nilpotencyClass (Dk i) = i + 1 := fun i => dih_class _ (by omega)
  have hp : Group.IsNilpotent ((i : Fin m) → Dk i) := inferInstance
  have hVn : Group.IsNilpotent V := Group.nilpotent_of_mulEquiv e.symm
  refine ⟨hVn, ?_⟩
  have h1 : Group.nilpotencyClass V = Group.nilpotencyClass ((i : Fin m) → Dk i) :=
    le_antisymm
      (Group.nilpotencyClass_le_of_surjective e.symm.toMonoidHom e.symm.surjective)
      (Group.nilpotencyClass_le_of_surjective e.toMonoidHom e.surjective)
  rw [h1, Group.nilpotencyClass_pi]
  simp only [hc]
  apply le_antisymm
  · exact Finset.sup_le fun i _ => i.2
  · cases m with
    | zero => exact Nat.zero_le _
    | succ m => exact Finset.le_sup (f := fun i : Fin (m + 1) => (i : ℕ) + 1) (Finset.mem_univ (Fin.last m))

/-- grp.nilpotent.false-fitting-in-infinite-groups.witness -/
theorem fitting_infinite :
    (∀ k, Nonempty (Dk k ≃* (inc k).range) ∧ Group.IsNilpotent (inc k).range ∧
      (inc k).range.Normal) ∧
    (∀ k, Group.IsNilpotent (Dk k) ∧ Group.nilpotencyClass (Dk k) = k + 1) ∧
    (∀ (G : Type) [Group G] [Group.IsNilpotent G] (H : Subgroup G),
      Group.nilpotencyClass H ≠ Group.nilpotencyClass G + 1) ∧
    (⨆ k, (inc k).range) = ⊤ ∧
    fittingSubgroup W = ⊤ ∧
    ¬ Group.IsNilpotent W ∧
    sSup {N : Subgroup W | N.Normal ∧ Group.IsNilpotent N} = ⊤ ∧
    (∀ m, Group.IsNilpotent (⨆ k ∈ Finset.range m, (inc k).range : Subgroup W) ∧
      Group.nilpotencyClass (⨆ k ∈ Finset.range m, (inc k).range : Subgroup W) = m) ∧
    (fittingSubgroup W).Characteristic ∧
    (∀ N : Subgroup W, N.Normal → Group.IsNilpotent N → N ≤ fittingSubgroup W) ∧
    (∀ K : Subgroup W, Subgroup.FG K → Group.IsNilpotent K) ∧
    ¬ (∀ (G : Type) [Group G],
      Group.IsNilpotent (sSup {N : Subgroup G | N.Normal ∧ Group.IsNilpotent N} : Subgroup G)) := by
  have gen : (⨆ k, (inc k).range) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨s, hs⟩ := mem_sup_support g
    exact (iSup₂_le fun k _ => le_iSup (fun k => (inc k).range) k) (mem_sup_inc s g hs)
  have fit : fittingSubgroup W = ⊤ := by
    rw [eq_top_iff, ← gen]
    exact iSup_le fun k => le_fittingSubgroup _ (inc_normal k) (inc_nilpotent k)
  have notnil : ¬ Group.IsNilpotent W := by
    intro h
    have := dih_nilpotent (Group.nilpotencyClass W + 2)
    have h1 : Group.nilpotencyClass (Dk (Group.nilpotencyClass W + 1)) ≤ Group.nilpotencyClass W := by
      have e := MonoidHom.ofInjective (inc_injective (Group.nilpotencyClass W + 1))
      have : Group.IsNilpotent (Dk (Group.nilpotencyClass W + 1)) := dih_nilpotent _
      have := inc_nilpotent (Group.nilpotencyClass W + 1)
      exact (Group.nilpotencyClass_le_of_surjective e.symm.toMonoidHom e.symm.surjective).trans
        (Subgroup.nilpotencyClass_le _)
    rw [dih_class _ (by omega)] at h1
    omega
  have top : sSup {N : Subgroup W | N.Normal ∧ Group.IsNilpotent N} = ⊤ := fit
  refine ⟨fun k => ⟨⟨MonoidHom.ofInjective (inc_injective k)⟩, inc_nilpotent k, inc_normal k⟩,
    fun k => ⟨dih_nilpotent _, dih_class _ (by omega)⟩, ?_, gen, fit, notnil, top, first_class,
    ?_, fun N h1 h2 => le_fittingSubgroup N h1 h2, ?_, ?_⟩
  · intro G _ _ H h
    have := Subgroup.nilpotencyClass_le H
    omega
  · exact fittingSubgroup_characteristic
  · intro K hK
    obtain ⟨T, rfl, hT⟩ := (Subgroup.fg_iff K).1 hK
    obtain ⟨S, rfl⟩ := hT.exists_finset_coe
    classical
    have hs : ∀ g : W, ∃ s : Finset ℕ, ∀ k ∉ s, g.1 k = 1 := mem_sup_support
    choose s hs using hs
    obtain ⟨m, hm⟩ := Finset.exists_nat_subset_range (S.biUnion s)
    have hle : Subgroup.closure (S : Set W) ≤ ⨆ k ∈ Finset.range m, (inc k).range := by
      rw [Subgroup.closure_le]
      intro g hg
      apply mem_sup_inc
      intro k hk
      exact hs g k fun h => hk (hm (Finset.mem_biUnion.2 ⟨g, hg, h⟩))
    obtain ⟨hn, -⟩ := first_class m
    exact Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hle)
  · intro h
    have h1 := h W
    rw [top] at h1
    exact notnil (Group.nilpotent_of_mulEquiv (Subgroup.topEquiv (G := W)))

/-! ### The group of order twenty -/

/-- The affine maps `x ↦ a x + b` of the field with five elements, as permutations. -/
def F20 : Subgroup (Equiv.Perm (ZMod 5)) where
  carrier := {σ | ∃ a b : ZMod 5, a ≠ 0 ∧ ∀ x, σ x = a * x + b}
  one_mem' := ⟨1, 0, by decide, by simp⟩
  mul_mem' := by
    rintro σ τ ⟨a, b, ha, h⟩ ⟨c, d, hc, k⟩
    have : ∀ a c : ZMod 5, a ≠ 0 → c ≠ 0 → a * c ≠ 0 := by decide
    refine ⟨a * c, a * d + b, this a c ha hc, fun x => ?_⟩
    rw [Equiv.Perm.mul_apply, h, k]; ring
  inv_mem' := by
    rintro σ ⟨a, b, ha, h⟩
    have inv : ∀ a : ZMod 5, a ≠ 0 → a ^ 3 ≠ 0 ∧ a * a ^ 3 = 1 := by decide
    refine ⟨a ^ 3, -(a ^ 3 * b), (inv a ha).1, fun x => ?_⟩
    apply σ.injective
    rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, h]
    linear_combination (b - x) * (inv a ha).2

instance : DecidablePred (· ∈ F20) := fun σ =>
  inferInstanceAs (Decidable (∃ a b : ZMod 5, a ≠ 0 ∧ ∀ x, σ x = a * x + b))

theorem f20_card : Nat.card F20 = 20 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

/-- `x ↦ 2x`. -/
def m2 : F20 := ⟨⟨fun x => 2 * x, fun x => 3 * x, by decide, by decide⟩, 2, 0, by decide, fun x => (add_zero _).symm⟩

/-- `x ↦ x + 1`. -/
def t1 : F20 := ⟨Equiv.addRight 1, 1, 1, by decide, fun x => by rw [one_mul]; rfl⟩

def stab (c : ZMod 5) : Subgroup F20 where
  carrier := {g | g.1 c = c}
  one_mem' := rfl
  mul_mem' := by
    intro a b ha hb
    show a.1 (b.1 c) = c
    rw [show b.1 c = c from hb]; exact ha
  inv_mem' := by
    intro a ha
    show a.1.symm c = c
    rw [Equiv.symm_apply_eq]; exact ha.symm

instance (c : ZMod 5) : DecidablePred (· ∈ stab c) := fun g =>
  inferInstanceAs (Decidable (g.1 c = c))

theorem stab_card : ∀ c : ZMod 5, Nat.card (stab c) = 4 := by
  intro c
  rw [Nat.card_eq_fintype_card]; revert c; decide +kernel

theorem stab_index (c : ZMod 5) : (stab c).index = 5 := by
  have := card_mul_index (stab c)
  rw [stab_card, f20_card] at this; omega

theorem stab_coatom (c : ZMod 5) : IsCoatom (stab c) :=
  coatom_of_index_prime (by rw [stab_index c]; exact Nat.prime_five)

theorem f20_frattini : frattini F20 = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [mem_bot]
  apply Subtype.ext
  apply Equiv.ext
  intro c
  exact mem_frattini_iff.1 hg _ (stab_coatom c)

/-- `x ↦ 2x` as an element of the stabiliser of `0`. -/
def h2 : stab 0 := ⟨m2, show (2 : ZMod 5) * 0 = 0 by decide⟩

theorem h2_order : orderOf h2 = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have e := orderOf_eq_prime_pow (p := 2) (n := 1) (x := h2)
    (by decide +kernel) (by decide +kernel)
  simpa using e

theorem phi_stab : frattini (stab 0) = zpowers (h2 ^ 2) :=
  frattini_cyclic_four h2 h2_order (stab_card 0)

/-- grp.nilpotent.false-frattini-monotone.witness -/
theorem frattini_monotone :
    Nat.card F20 = 20 ∧
    (∀ c : ZMod 5, Nat.card (stab c) = 4 ∧ (stab c).index = 5 ∧ IsCoatom (stab c)) ∧
    frattini F20 = ⊥ ∧
    zpowers h2 = ⊤ ∧ orderOf h2 = 4 ∧ (∀ x : ZMod 5, (h2.1.1 : Equiv.Perm (ZMod 5)) x = 2 * x) ∧
    Nat.card (frattini (stab 0)) = 2 ∧
    (∀ g : stab 0, g ∈ frattini (stab 0) ↔
      (∀ x : ZMod 5, g.1.1 x = x) ∨ (∀ x : ZMod 5, g.1.1 x = 4 * x)) ∧
    ¬ (frattini (stab 0)).map (stab 0).subtype ≤ frattini F20 ∧
    ¬ ((frattini (stab 0)).map (stab 0).subtype).Normal ∧
    (frattini (stab 0)).map (stab 0).subtype ⊓ stab 1 = ⊥ ∧
    Nat.card (((frattini (stab 0)).map (stab 0).subtype : Set F20) * (stab 1 : Set F20) : Set F20) = 8 ∧
    (¬ ∃ L : Subgroup F20, (L : Set F20) =
      ((frattini (stab 0)).map (stab 0).subtype : Set F20) * (stab 1 : Set F20)) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 20 → ∀ H : Subgroup G,
      (frattini H).map H.subtype ≤ frattini G) ∧
    (∀ (G : Type) [Group G] [Finite G] [Group.IsNilpotent G] (H : Subgroup G),
      (frattini H).map H.subtype ≤ frattini G) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
      (frattini H).map H.subtype ≤ frattini G) := by
  have o2 : orderOf (h2 ^ 2) = 2 := by
    rw [orderOf_pow' h2 two_ne_zero, h2_order]; decide
  have c2 : Nat.card (frattini (stab 0)) = 2 := by
    rw [phi_stab, Nat.card_zpowers, o2]
  have top : zpowers h2 = ⊤ := by
    apply eq_top_of_card_eq
    rw [Nat.card_zpowers, h2_order, stab_card]
  have mem : ∀ g : stab 0, g ∈ frattini (stab 0) ↔ g = 1 ∨ g = h2 ^ 2 := by
    intro g
    rw [phi_stab, ← (isOfFinOrder_of_finite _).mem_powers_iff_mem_zpowers,
      (isOfFinOrder_of_finite _).mem_powers_iff_mem_range_orderOf, o2]
    simp [Finset.range_add_one, or_comm]
  have notle : ¬ (frattini (stab 0)).map (stab 0).subtype ≤ frattini F20 := by
    intro h
    have h1 := h ⟨h2 ^ 2, (mem _).2 (Or.inr rfl), rfl⟩
    rw [f20_frattini, mem_bot] at h1
    have := congrArg (fun g : F20 => g.1 1) h1
    exact absurd this (by decide +kernel)
  set K := (frattini (stab 0)).map (stab 0).subtype with hK
  have Kc : Nat.card K = 2 := by
    rw [hK, card_subtype, c2]
  have Kn : ¬ K.Normal := by
    intro hn
    have h1 : (h2 ^ 2 : stab 0).1 ∈ K := ⟨_, (mem _).2 (Or.inr rfl), rfl⟩
    have h3 := hn.conj_mem _ h1 t1
    obtain ⟨g, -, hg⟩ := h3
    have h4 : t1 * (h2 ^ 2 : stab 0).1 * t1⁻¹ ∈ stab 0 := by
      rw [← hg]; exact g.2
    change (t1 * (h2 ^ 2 : stab 0).1 * t1⁻¹ : F20).1 0 = 0 at h4
    exact absurd h4 (by decide +kernel)
  have inter : K ⊓ stab 1 = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨g, hg, rfl⟩, h1⟩
    rw [mem_bot]
    rcases (mem g).1 hg with rfl | rfl
    · rfl
    · exact absurd h1 (show ¬ (h2 ^ 2 : stab 0).1.1 1 = 1 by decide +kernel)
  have card8 : Nat.card ((K : Set F20) * (stab 1 : Set F20) : Set F20) = 8 := by
    have inj : Function.Injective fun p : K × stab 1 => (p.1 : F20) * (p.2 : F20) := by
      rintro ⟨a, b⟩ ⟨c, d⟩ h
      simp only at h
      have e : (c : F20)⁻¹ * (a : F20) = (d : F20) * (b : F20)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, mul_assoc, h, inv_mul_cancel_left]
      have ha : (a : F20) ∈ K := a.2
      have hc : (c : F20) ∈ K := c.2
      have h1 : (c : F20)⁻¹ * (a : F20) ∈ K ⊓ stab 1 :=
        ⟨K.mul_mem (K.inv_mem hc) ha, e ▸ (stab 1).mul_mem d.2 ((stab 1).inv_mem b.2)⟩
      rw [inter, mem_bot, inv_mul_eq_one] at h1
      have h3 : a = c := Subtype.ext h1.symm
      subst h3
      have : b = d := Subtype.ext (mul_left_cancel h)
      rw [this]
    have e : ((K : Set F20) * (stab 1 : Set F20) : Set F20) =
        Set.range fun p : K × stab 1 => (p.1 : F20) * (p.2 : F20) := by
      ext x
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
      · rintro ⟨⟨a, b⟩, rfl⟩; exact Set.mul_mem_mul a.2 b.2
    rw [e, Nat.card_range_of_injective inj, Nat.card_prod, Kc, stab_card]
  have notsub : ¬ ∃ L : Subgroup F20, (L : Set F20) = (K : Set F20) * (stab 1 : Set F20) := by
    rintro ⟨L, hL⟩
    have h1 : Nat.card L = 8 := by
      rw [← card8, ← hL]; rfl
    have := card_subgroup_dvd_card L
    rw [h1, f20_card] at this
    exact absurd this (by decide)
  have gm : ∀ g : stab 0, g ∈ frattini (stab 0) ↔
      (∀ x : ZMod 5, g.1.1 x = x) ∨ (∀ x : ZMod 5, g.1.1 x = 4 * x) := by
    intro g
    have e1 : g = 1 ↔ ∀ x : ZMod 5, g.1.1 x = x := by
      constructor
      · rintro rfl x; rfl
      · intro h; exact Subtype.ext (Subtype.ext (Equiv.ext h))
    have h4 : ∀ x : ZMod 5, (h2 ^ 2 : stab 0).1.1 x = 4 * x := by decide +kernel
    have e2 : g = h2 ^ 2 ↔ ∀ x : ZMod 5, g.1.1 x = 4 * x := by
      constructor
      · rintro rfl x; exact h4 x
      · intro h
        exact Subtype.ext (Subtype.ext (Equiv.ext fun x => (h x).trans (h4 x).symm))
    rw [mem, e1, e2]
  exact ⟨f20_card, fun c => ⟨stab_card c, stab_index c, stab_coatom c⟩, f20_frattini, top,
    h2_order, fun _ => rfl, c2, gm, notle, Kn, inter, card8, notsub,
    fun G _ _ h H => frattini_le_small h H,
    fun G _ _ _ H => frattini_le_of_nilpotent H,
    fun h => notle (h F20 (stab 0))⟩

/-- The linear coefficient of an affine map. -/
def lin : F20 →* (ZMod 5)ˣ where
  toFun g := Units.mkOfMulEqOne (g.1 1 - g.1 0) ((g.1 1 - g.1 0) ^ 3) (by
    obtain ⟨a, b, ha, h⟩ := g.2
    have : ∀ a : ZMod 5, a ≠ 0 → a * a ^ 3 = 1 := by decide
    have e : g.1 1 - g.1 0 = a := by rw [h, h]; ring
    rw [e]; exact this a ha)
  map_one' := Units.ext (show (1 : ZMod 5) - 0 = 1 by ring)
  map_mul' g k := by
    apply Units.ext
    obtain ⟨a, b, -, h⟩ := g.2
    obtain ⟨c, d, -, h'⟩ := k.2
    show g.1 (k.1 1) - g.1 (k.1 0) = (g.1 1 - g.1 0) * (k.1 1 - k.1 0)
    rw [h, h, h, h]; ring

theorem lin_val (g : F20) : (lin g : ZMod 5) = g.1 1 - g.1 0 := rfl

theorem lin_surjective : Function.Surjective lin := by
  intro u
  have : ∀ u : (ZMod 5)ˣ, ∃ g : F20, lin g = u := by
    unfold lin; decide +kernel
  exact this u

theorem units_five_card : Nat.card (ZMod 5)ˣ = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- grp.nilpotent.false-frattini-of-quotient-equality.witness -/
theorem frattini_quotient_equality :
    lin.ker.Normal ∧
    (∀ g : F20, g ∈ lin.ker ↔ ∃ b : ZMod 5, ∀ x, g.1 x = x + b) ∧
    Nat.card lin.ker = 5 ∧
    Function.Surjective lin ∧ IsCyclic (ZMod 5)ˣ ∧ Nat.card (ZMod 5)ˣ = 4 ∧
    Nonempty (F20 ⧸ lin.ker ≃* Multiplicative (ZMod 4)) ∧
    Nat.card (frattini (F20 ⧸ lin.ker)) = 2 ∧
    (frattini F20).map (QuotientGroup.mk' lin.ker) = ⊥ ∧
    (∃ M : Subgroup F20,
      (∀ g : F20, g ∈ M ↔ ∃ a b : ZMod 5, (a = 1 ∨ a = -1) ∧ ∀ x, g.1 x = a * x + b) ∧
      M.index = 2 ∧ lin.ker ≤ M ∧ (∀ L : Subgroup F20, IsCoatom L → lin.ker ≤ L → L = M) ∧
      frattini (F20 ⧸ lin.ker) = M.map (QuotientGroup.mk' lin.ker)) ∧
    (∀ c : ZMod 5, IsCoatom (stab c) ∧ ¬ lin.ker ≤ stab c) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 20 → ∀ (N : Subgroup G) [N.Normal],
      frattini (G ⧸ N) = (frattini G).map (QuotientGroup.mk' N)) ∧
    (∀ (G : Type) [Group G] [Finite G] [Group.IsNilpotent G] (N : Subgroup G) [N.Normal],
      frattini (G ⧸ N) = (frattini G).map (QuotientGroup.mk' N)) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal],
      frattini (G ⧸ N) = (frattini G).map (QuotientGroup.mk' N)) := by
  have cyc : IsCyclic (ZMod 5)ˣ := by
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    infer_instance
  have eq : F20 ⧸ lin.ker ≃* (ZMod 5)ˣ :=
    QuotientGroup.quotientKerEquivOfSurjective lin lin_surjective
  have qc : Nat.card (F20 ⧸ lin.ker) = 4 := by
    rw [Nat.card_congr eq.toEquiv, units_five_card]
  have qcyc : IsCyclic (F20 ⧸ lin.ker) := isCyclic_of_surjective eq.symm eq.symm.surjective
  have kc : Nat.card lin.ker = 5 := by
    have := card_mul_index lin.ker
    rw [index_eq_card, qc, f20_card] at this; omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := F20 ⧸ lin.ker)
  rw [qc] at hg
  have phiq := frattini_cyclic_four g hg qc
  have o2 : orderOf (g ^ 2) = 2 := by
    rw [orderOf_pow' g two_ne_zero, hg]; decide
  have c2 : Nat.card (frattini (F20 ⧸ lin.ker)) = 2 := by
    rw [phiq, Nat.card_zpowers, o2]
  have low : (frattini F20).map (QuotientGroup.mk' lin.ker) = ⊥ := by
    rw [f20_frattini, Subgroup.map_bot]
  have ker : ∀ g : F20, g ∈ lin.ker ↔ ∃ b : ZMod 5, ∀ x, g.1 x = x + b := by
    intro g
    obtain ⟨a, b, -, h⟩ := g.2
    have e : (lin g : ZMod 5) = a := by rw [lin_val, h, h]; ring
    rw [MonoidHom.mem_ker, ← Units.val_eq_one, e]
    constructor
    · intro ha; exact ⟨b, fun x => by rw [h, ha, one_mul]⟩
    · rintro ⟨c, hc⟩
      have h1 := hc 1
      have h0 := hc 0
      rw [h] at h1 h0
      linear_combination h1 - h0
  set M : Subgroup F20 := (zpowers (-1 : (ZMod 5)ˣ)).comap lin with hM
  have om : orderOf (-1 : (ZMod 5)ˣ) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have Mmem : ∀ g : F20, g ∈ M ↔ (lin g = 1 ∨ lin g = -1) := by
    intro g
    rw [hM, mem_comap, ← (isOfFinOrder_of_finite _).mem_powers_iff_mem_zpowers,
      (isOfFinOrder_of_finite _).mem_powers_iff_mem_range_orderOf, om]
    simp [Finset.range_add_one, or_comm]
  have Mi : M.index = 2 := by
    rw [hM, index_comap_of_surjective _ lin_surjective]
    have := card_mul_index (zpowers (-1 : (ZMod 5)ˣ))
    rw [Nat.card_zpowers, om, units_five_card] at this; omega
  have kM : lin.ker ≤ M := fun g hg => (Mmem g).2 (Or.inl hg)
  have Mco : IsCoatom M := coatom_of_index_prime (by rw [Mi]; exact Nat.prime_two)
  have only : ∀ L : Subgroup F20, IsCoatom L → lin.ker ≤ L → L = M := by
    intro L hL hk
    have h1 := coatom_map (QuotientGroup.mk' lin.ker) (QuotientGroup.mk'_surjective _) hL
      (by rwa [QuotientGroup.ker_mk'])
    have h3 := coatom_map (QuotientGroup.mk' lin.ker) (QuotientGroup.mk'_surjective _) Mco
      (by rwa [QuotientGroup.ker_mk'])
    have only2 : ∀ A : Subgroup (F20 ⧸ lin.ker), IsCoatom A → A = zpowers (g ^ 2) := by
      intro A hA
      have hle : zpowers (g ^ 2) ≤ A := phiq ▸ frattini_le_coatom hA
      have hI : (zpowers (g ^ 2)).index = 2 := by
        have := card_mul_index (zpowers (g ^ 2))
        rw [Nat.card_zpowers, o2, qc] at this; omega
      have hco := coatom_of_index_prime (show (zpowers (g ^ 2)).index.Prime by rw [hI]; exact Nat.prime_two)
      rcases eq_or_lt_of_le hle with e | e
      · exact e.symm
      · exact absurd (hco.2 _ e) hA.1
    have h4 : L.map (QuotientGroup.mk' lin.ker) = M.map (QuotientGroup.mk' lin.ker) :=
      (only2 _ h1).trans (only2 _ h3).symm
    have h5 := congrArg (comap (QuotientGroup.mk' lin.ker)) h4
    rwa [comap_map_eq_self (by rwa [QuotientGroup.ker_mk']),
      comap_map_eq_self (by rwa [QuotientGroup.ker_mk'])] at h5
  have phiM : frattini (F20 ⧸ lin.ker) = M.map (QuotientGroup.mk' lin.ker) := by
    have h3 := coatom_map (QuotientGroup.mk' lin.ker) (QuotientGroup.mk'_surjective _) Mco
      (by rwa [QuotientGroup.ker_mk'])
    apply eq_of_le_of_card_ge (frattini_le_coatom h3)
    have h6 := card_mul_index (M.map (QuotientGroup.mk' lin.ker))
    rw [index_map_eq _ (QuotientGroup.mk'_surjective _) (by rwa [QuotientGroup.ker_mk']), Mi, qc] at h6
    omega
  have Mdesc : ∀ g : F20, g ∈ M ↔
      ∃ a b : ZMod 5, (a = 1 ∨ a = -1) ∧ ∀ x, g.1 x = a * x + b := by
    intro g
    obtain ⟨a, b, -, h⟩ := g.2
    have e : (lin g : ZMod 5) = a := by rw [lin_val, h, h]; ring
    rw [Mmem, ← Units.val_eq_one, ← Units.val_inj (a := lin g) (b := -1), Units.val_neg,
      Units.val_one, e]
    constructor
    · intro ha; exact ⟨a, b, ha, h⟩
    · rintro ⟨c, d, hc, hh⟩
      have h1 := hh 1
      have h0 := hh 0
      rw [h] at h1 h0
      have : a = c := by linear_combination h1 - h0
      rw [this]; exact hc
  have stabs : ∀ c : ZMod 5, IsCoatom (stab c) ∧ ¬ lin.ker ≤ stab c := by
    intro c
    refine ⟨stab_coatom c, fun h => ?_⟩
    have h1 : t1 ∈ lin.ker := (ker t1).2 ⟨1, fun _ => rfl⟩
    have h3 : c + 1 = c := h h1
    have : ∀ c : ZMod 5, c + 1 ≠ c := by decide
    exact this c h3
  have eqsub : ∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal],
      (∀ H : Subgroup G, (frattini H).map H.subtype ≤ frattini G) →
      frattini (G ⧸ N) = (frattini G).map (QuotientGroup.mk' N) := by
    intro G _ _ N _ sub
    refine le_antisymm (frattini_quotient_le_of_sub N sub) ?_
    exact map_le_iff_le_comap.2
      (frattini_le_comap_frattini_of_surjective (QuotientGroup.mk'_surjective N))
  refine ⟨inferInstance, ker, kc, lin_surjective, cyc, units_five_card, ⟨?_⟩, c2, low,
    ⟨M, Mdesc, Mi, kM, only, phiM⟩, stabs,
    fun G _ _ h N _ => eqsub G N (frattini_le_small h),
    fun G _ _ _ N _ => eqsub G N frattini_le_of_nilpotent, ?_⟩
  · exact mulEquivOfCyclicCardEq (by rw [qc]; simp)
  · intro h
    have h1 := h F20 lin.ker
    rw [low] at h1
    rw [h1, card_bot] at c2
    omega

/-! ### The additive group of the rationals -/

theorem rat_no_coatom (M : Subgroup (Multiplicative ℚ)) : ¬ IsCoatom M := by
  intro hM
  have : M.Normal := inferInstance
  obtain ⟨y, -, hy⟩ := exists_mem_notMem_of_lt hM.1.lt_top
  have gen : ∀ q : Multiplicative ℚ ⧸ M, q ≠ 1 → zpowers q = ⊤ := by
    intro q hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M q
    have hgM : g ∉ M := fun h => hq ((QuotientGroup.eq_one_iff g).2 h)
    have h1 : M < (zpowers (QuotientGroup.mk' M g)).comap (QuotientGroup.mk' M) := by
      refine lt_of_le_of_ne (fun m hm => ?_) fun h => hgM (h ▸ mem_zpowers _)
      have : (QuotientGroup.mk' M) m = 1 := (QuotientGroup.eq_one_iff m).2 hm
      rw [mem_comap, this]; exact one_mem _
    have h2 := congrArg (map (QuotientGroup.mk' M)) (hM.2 _ h1)
    rwa [map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M),
      map_top_of_surjective _ (QuotientGroup.mk'_surjective M)] at h2
  have hy1 : (QuotientGroup.mk' M y) ≠ 1 := fun h => hy ((QuotientGroup.eq_one_iff y).1 h)
  set q := QuotientGroup.mk' M y with hq
  have fin : ∃ n : ℕ, 0 < n ∧ q ^ n = 1 := by
    by_cases h : q ^ 2 = 1
    · exact ⟨2, two_pos, h⟩
    have h1 : q ∈ zpowers (q ^ 2) := by rw [gen _ h]; trivial
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 h1
    have h2 : q ^ (2 * k - 1) = 1 := by
      rw [zpow_sub, zpow_mul, zpow_one, show q ^ (2 : ℤ) = q ^ 2 from zpow_natCast q 2, hk,
        mul_inv_cancel]
    refine ⟨(2 * k - 1).natAbs, by omega, ?_⟩
    rcases Int.natAbs_eq (2 * k - 1) with e | e
    · rw [e, zpow_natCast] at h2; exact h2
    · rw [e, zpow_neg, inv_eq_one, zpow_natCast] at h2; exact h2
  obtain ⟨n, hn, hqn⟩ := fin
  have all : ∀ z : Multiplicative ℚ ⧸ M, z ^ n = 1 := by
    intro z
    have : z ∈ zpowers q := by rw [gen _ hy1]; trivial
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 this
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hqn, one_zpow]
  apply hy1
  have e : y = Multiplicative.ofAdd (y.toAdd / n) ^ n := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_div_cancel₀]
    exact_mod_cast hn.ne'
  rw [hq, e, map_pow, all]

/-- grp.nilpotent.false-frattini-supplement-infinite.witness -/
theorem frattini_supplement_infinite :
    (∀ M : Subgroup (Multiplicative ℚ), ¬ IsCoatom M) ∧
    frattini (Multiplicative ℚ) = ⊤ ∧
    frattini (Multiplicative ℚ) ⊔ ⊥ = ⊤ ∧
    (⊥ : Subgroup (Multiplicative ℚ)) ≠ ⊤ ∧
    Subgroup.closure (QuotientGroup.mk' (frattini (Multiplicative ℚ)) '' (∅ : Set (Multiplicative ℚ))) = ⊤ ∧
    Subgroup.closure (∅ : Set (Multiplicative ℚ)) ≠ ⊤ ∧
    ¬ Subgroup.FG (frattini (Multiplicative ℚ)) ∧
    ¬ (∀ (G : Type) [Group G] (H : Subgroup G), frattini G ⊔ H = ⊤ → H = ⊤) := by
  have top : frattini (Multiplicative ℚ) = ⊤ :=
    eq_top_iff.2 fun x _ => mem_frattini_iff.2 fun M hM => absurd hM (rat_no_coatom M)
  have ne : (⊥ : Subgroup (Multiplicative ℚ)) ≠ ⊤ := by
    intro h
    have : Multiplicative.ofAdd (1 : ℚ) ∈ (⊥ : Subgroup (Multiplicative ℚ)) := h ▸ mem_top _
    rw [mem_bot, ofAdd_eq_one] at this
    exact one_ne_zero this
  have sup : frattini (Multiplicative ℚ) ⊔ ⊥ = ⊤ := by rw [top, top_sup_eq]
  refine ⟨rat_no_coatom, top, sup, ne, ?_, by rwa [Subgroup.closure_empty], ?_,
    fun h => ne (h _ ⊥ sup)⟩
  · rw [eq_top_iff]
    intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (frattini (Multiplicative ℚ)) q
    have : (QuotientGroup.mk' (frattini (Multiplicative ℚ))) g = 1 :=
      (QuotientGroup.eq_one_iff g).2 (top ▸ mem_top g)
    rw [this]; exact one_mem _
  · rw [top]
    intro hfg
    obtain ⟨T, hS, hT⟩ := (Subgroup.fg_iff _).1 hfg
    obtain ⟨S, rfl⟩ := hT.exists_finset_coe
    classical
    set D : ℕ := ∏ s ∈ S, s.toAdd.den with hD
    have hD0 : 0 < D := Finset.prod_pos fun s _ => s.toAdd.den_pos
    let L : Subgroup (Multiplicative ℚ) :=
      (zpowers (Multiplicative.ofAdd (1 / (D : ℚ))))
    have hle : Subgroup.closure (S : Set (Multiplicative ℚ)) ≤ L := by
      rw [Subgroup.closure_le]
      intro s hs
      have hd : s.toAdd.den ∣ D := Finset.dvd_prod_of_mem (fun s => s.toAdd.den) hs
      obtain ⟨c, hc⟩ := hd
      refine mem_zpowers_iff.2 ⟨s.toAdd.num * c, ?_⟩
      apply Multiplicative.toAdd.injective
      rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul]
      have hc0 : (c : ℚ) ≠ 0 := by
        have : c ≠ 0 := by rintro rfl; simp at hc; omega
        exact_mod_cast this
      conv_rhs => rw [← Rat.num_div_den s.toAdd]
      have hden : (s.toAdd.den : ℚ) ≠ 0 := by exact_mod_cast s.toAdd.den_nz
      rw [hc]; push_cast; field_simp
    rw [hS] at hle
    have h1 : Multiplicative.ofAdd (1 / (2 * D : ℚ)) ∈ L := hle (mem_top _)
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 h1
    have h2 := congrArg Multiplicative.toAdd hk
    rw [toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, zsmul_eq_mul] at h2
    have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD0.ne'
    field_simp at h2
    have h3 : (2 * k : ℤ) = 1 := by
      have : ((2 * k : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linear_combination h2
      exact_mod_cast this
    omega

end Arche.Lessons.Sol.L6.B10
