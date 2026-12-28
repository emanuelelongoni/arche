import Mathlib
import Arche.Lessons.Astra.ClassificationOrder1.Central
import Arche.Lessons.GroupProofs.Homomorphisms.AutomorphismsOfTheFourGroup

/-!
Witnesses and solutions of batch B42: technique atoms on products from inside, sections,
the smallest prime divisor and abelianisation.
-/

namespace Arche.Lessons.Sol.L8.B42

open Subgroup Equiv

abbrev C2 := Multiplicative (ZMod 2)
abbrev D4 := DihedralGroup 4
abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)
abbrev G16 := C2 × D4
abbrev z : C2 := Multiplicative.ofAdd 1
abbrev r : D4 := DihedralGroup.r 1
abbrev s : D4 := DihedralGroup.sr 0

/-- A subgroup given by a finite list closed under the operations. -/
def sub {G : Type*} [Group G] [DecidableEq G] (S : Finset G) (h1 : (1 : G) ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hi : ∀ a ∈ S, a⁻¹ ∈ S) : Subgroup G where
  carrier := S
  one_mem' := h1
  mul_mem' ha hb := hm _ ha _ hb
  inv_mem' ha := hi _ ha

lemma card_sub {G : Type*} [Group G] [DecidableEq G] (S : Finset G) (h1 hm hi) :
    Nat.card (sub S h1 hm hi) = S.card := by
  show Nat.card {x // x ∈ S} = S.card
  simp

lemma isV4 {G : Type*} [Group G] (h4 : Nat.card G = 4) (h2 : ∀ x : G, x ^ 2 = 1) :
    Nonempty (G ≃* V4) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : IsKleinFour G := by
    refine ⟨h4, ?_⟩
    have hd : Monoid.exponent G ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one h2
    rcases (Nat.dvd_prime Nat.prime_two).1 hd with h | h
    · rw [Monoid.exp_eq_one_iff] at h
      rw [Nat.card_of_subsingleton (1 : G)] at h4
      omega
    · exact h
  have : IsKleinFour V4 := ⟨by simp [V4], by
    simp [V4]⟩
  exact IsKleinFour.nonempty_mulEquiv

lemma subV4 {G : Type*} [Group G] [DecidableEq G] (S : Finset G) (h1 hm hi)
    (h4 : S.card = 4) (h2 : ∀ x ∈ S, x ^ 2 = 1) : Nonempty (sub S h1 hm hi ≃* V4) :=
  isV4 (by rw [card_sub, h4]) (fun x => Subtype.ext (by simpa using h2 x.1 x.2))

/-! ### A product with neither factor normal -/

def SH : Finset G16 := {(1, 1), (1, s), (z, r ^ 2), (z, r ^ 2 * s)}
def SK : Finset G16 := {(1, 1), (1, r * s), (z, 1), (z, r * s)}
def SN : Finset G16 := {(1, 1), (1, r ^ 2), (1, s), (1, r ^ 2 * s)}

def H16 : Subgroup G16 := sub SH (by decide) (by decide) (by decide)
def K16 : Subgroup G16 := sub SK (by decide) (by decide) (by decide)
def N16 : Subgroup G16 := sub SN (by decide) (by decide) (by decide)

instance : DecidablePred (· ∈ H16) := fun x => inferInstanceAs (Decidable (x ∈ SH))
instance : DecidablePred (· ∈ K16) := fun x => inferInstanceAs (Decidable (x ∈ SK))
instance : DecidablePred (· ∈ N16) := fun x => inferInstanceAs (Decidable (x ∈ SN))

lemma HK_all : ∀ g : G16, ∃ h ∈ SH, ∃ k ∈ SK, g = h * k := by decide
lemma NK_all : ∀ g : G16, ∃ h ∈ SN, ∃ k ∈ SK, g = h * k := by decide
lemma HK_triv : ∀ g ∈ SH, g ∈ SK → g = 1 := by decide
lemma NK_triv : ∀ g ∈ SN, g ∈ SK → g = 1 := by decide
lemma N16_normal' : ∀ n ∈ SN, ∀ g : G16, g * n * g⁻¹ ∈ SN := by decide

instance N16_normal : N16.Normal := ⟨fun n hn g => N16_normal' n hn g⟩

lemma card_G16 : Nat.card G16 = 16 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma complement_of {G : Type*} [Group G] (H K : Subgroup G) (hd : H ⊓ K = ⊥)
    (hp : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k) : IsComplement' H K := by
  refine isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.2 hd) ?_
  rw [Set.eq_univ_iff_forall]
  intro g
  obtain ⟨h, hh, k, hk, rfl⟩ := hp g
  exact ⟨h, hh, k, hk, rfl⟩

/-! ### No group of order below 16 -/

lemma normal_of_unique_sylow {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (H : Subgroup G) (hH : IsPGroup p H) (hi : ¬ p ∣ H.index) (h1 : Nat.card (Sylow p G) = 1) :
    H.Normal := by
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.1 h1).1
  have := Sylow.normal_of_subsingleton (hH.toSylow hi)
  simpa using this

lemma order12 {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 12) (H K : Subgroup G)
    (hH : Nat.card H = 3) (hK : Nat.card K = 4) : H.Normal ∨ K.Normal := by
  have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have iH : H.index = 4 := by
    have := H.card_mul_index; rw [hH, hG] at this; omega
  have iK : K.index = 3 := by
    have := K.card_mul_index; rw [hK, hG] at this; omega
  have pH : IsPGroup 3 H := IsPGroup.of_card (n := 1) (by simpa using hH)
  have pK : IsPGroup 2 K := IsPGroup.of_card (n := 2) (by simpa using hK)
  have nH : ¬ 3 ∣ H.index := by rw [iH]; decide
  have nK : ¬ 2 ∣ K.index := by rw [iK]; decide
  by_cases h1 : Nat.card (Sylow 3 G) = 1
  · exact .inl (normal_of_unique_sylow 3 H pH nH h1)
  right
  have h4 : Nat.card (Sylow 3 G) = 4 := by
    have hd : Nat.card (Sylow 3 G) ∣ 4 := iH ▸ (pH.toSylow nH).card_dvd_index
    have hm : Nat.card (Sylow 3 G) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 G
    have hle := Nat.le_of_dvd (by norm_num) hd
    unfold Nat.ModEq at hm
    interval_cases h : Nat.card (Sylow 3 G) <;> omega
  have card3 : ∀ P : Sylow 3 G, Nat.card P = 3 := by
    intro P
    rw [Nat.card_congr (P.equiv (pH.toSylow nH)).toEquiv]; exact hH
  have ord : ∀ (P : Sylow 3 G) (x : G), x ∈ P → x ≠ 1 → zpowers x = (P : Subgroup G) := by
    intro P x hx h1x
    refine Subgroup.eq_of_le_of_card_ge (zpowers_le.2 hx) ?_
    have hd : orderOf x ∣ 3 := by
      have := orderOf_dvd_natCard (⟨x, hx⟩ : P)
      rw [Subgroup.orderOf_mk] at this
      exact this.trans (card3 P).dvd
    rcases (Nat.dvd_prime Nat.prime_three).1 hd with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) h1x
    · rw [Nat.card_zpowers, h]; exact (card3 P).le
  have : Fintype G := Fintype.ofFinite G
  have : Fintype (Sylow 3 G) := Fintype.ofFinite _
  classical
  -- the elements of order three
  let f : Sylow 3 G → Finset G := fun P => (Finset.univ.filter (· ∈ P)).erase 1
  have fcard : ∀ P, (f P).card = 2 := by
    intro P
    rw [Finset.card_erase_of_mem (by simp)]
    have : (Finset.univ.filter (· ∈ P)).card = 3 := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact card3 P
    omega
  have fdisj : ((Finset.univ : Finset (Sylow 3 G)) : Set (Sylow 3 G)).PairwiseDisjoint f := by
    intro P _ Q _ hPQ
    rw [Function.onFun, Finset.disjoint_left]
    intro x hP hQ
    simp only [f, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hP hQ
    exact hPQ (Sylow.ext ((ord P x hP.2 hP.1).symm.trans (ord Q x hQ.2 hQ.1)))
  let E := Finset.univ.biUnion f
  have Ecard : E.card = 8 := by
    rw [Finset.card_biUnion fdisj, Finset.sum_congr rfl (fun P _ => fcard P)]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, h4]; rfl
  have key : ∀ Q : Sylow 2 G, (Q : Set G) = (Eᶜ : Finset G) := by
    intro Q
    have cQ : Nat.card Q = 4 := by
      rw [Nat.card_congr (Q.equiv (pK.toSylow nK)).toEquiv]; exact hK
    have sub' : Finset.univ.filter (· ∈ Q) ⊆ Eᶜ := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Finset.mem_compl]
      intro hE
      obtain ⟨P, -, hxP⟩ := Finset.mem_biUnion.1 hE
      simp only [f, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hxP
      have h3x : orderOf x = 3 := by
        rw [← Nat.card_zpowers, ord P x hxP.2 hxP.1]; exact card3 P
      have := orderOf_dvd_natCard (⟨x, hx⟩ : Q)
      rw [Subgroup.orderOf_mk, h3x] at this
      have : 3 ∣ 4 := this.trans cQ.dvd
      omega
    have : Finset.univ.filter (· ∈ Q) = Eᶜ := by
      refine Finset.eq_of_subset_of_card_le sub' ?_
      rw [Finset.card_compl, Ecard, ← Nat.card_eq_fintype_card, hG, ← Fintype.card_subtype,
        ← Nat.card_eq_fintype_card]
      exact cQ.ge
    rw [← this]; ext x; simp
  have one : Nat.card (Sylow 2 G) = 1 := by
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun P Q => Sylow.ext (SetLike.coe_injective ?_)⟩,
      inferInstance⟩
    exact (key P).trans (key Q).symm
  exact normal_of_unique_sylow 2 K pK nK one

lemma comm15 {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 15) : ∀ a b : G, a * b = b * a := by
  have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [hG]; norm_num)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 (by rw [hG]; norm_num)
  have cA : Nat.card (zpowers x) = 3 := by rw [Nat.card_zpowers, hx]
  have cB : Nat.card (zpowers y) = 5 := by rw [Nat.card_zpowers, hy]
  have iA : (zpowers x).index = 5 := by
    have := (zpowers x).card_mul_index; rw [cA, hG] at this; omega
  have iB : (zpowers y).index = 3 := by
    have := (zpowers y).card_mul_index; rw [cB, hG] at this; omega
  have nB : (zpowers y).Normal := by
    refine normal_of_index_eq_minFac_card ?_
    rw [iB, hG]; norm_num
  have nA : (zpowers x).Normal := by
    have pA : IsPGroup 3 (zpowers x) := IsPGroup.of_card (n := 1) (by simpa using cA)
    have n3 : ¬ 3 ∣ (zpowers x).index := by rw [iA]; decide
    refine normal_of_unique_sylow 3 _ pA n3 ?_
    have hd : Nat.card (Sylow 3 G) ∣ 5 := iA ▸ (pA.toSylow n3).card_dvd_index
    have hm : Nat.card (Sylow 3 G) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 G
    rcases (Nat.dvd_prime Nat.prime_five).1 hd with h | h
    · exact h
    · rw [h] at hm; exact absurd hm (by decide)
  have dis : Disjoint (zpowers x) (zpowers y) :=
    disjoint_of_coprime_natCard (by rw [cA, cB]; decide)
  have hc : IsComplement' (zpowers x) (zpowers y) :=
    isComplement'_of_card_mul_and_disjoint (by rw [cA, cB, hG]) dis
  have xy : Commute x y := commute_of_normal_of_disjoint _ _ nA nB dis x y
    (mem_zpowers x) (mem_zpowers y)
  have gen : ∀ g : G, ∃ i j : ℤ, g = x ^ i * y ^ j := by
    intro g
    obtain ⟨⟨a, b⟩, h, -⟩ := isComplement_iff_existsUnique.1 hc g
    obtain ⟨i, hi⟩ := mem_zpowers_iff.1 a.2
    obtain ⟨j, hj⟩ := mem_zpowers_iff.1 b.2
    exact ⟨i, j, by rw [hi, hj]; exact h.symm⟩
  intro a b
  obtain ⟨i, j, rfl⟩ := gen a
  obtain ⟨k, l, rfl⟩ := gen b
  have c : ∀ i j : ℤ, Commute (x ^ i) (y ^ j) := fun i j => xy.zpow_zpow i j
  exact (((Commute.zpow_zpow_self x i k).mul_right (c i l)).mul_left
    ((c k j).symm.mul_right (Commute.zpow_zpow_self y j l))).eq

lemma comm9 {G : Type*} [Group G] (hG : Nat.card G = 9) : ∀ a b : G, a * b = b * a := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (by simpa using hG)).is_comm.comm

theorem no_small {G : Type*} [Group G] [Finite G] (hG : Nat.card G < 16) (H K : Subgroup G)
    (hd : H ⊓ K = ⊥) (hp : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k) : H.Normal ∨ K.Normal := by
  have hc := complement_of H K hd hp
  have m := hc.card_mul
  have iH : H.index = Nat.card K := hc.symm.index_eq_card
  have iK : K.index = Nat.card H := hc.index_eq_card
  have pH : 0 < Nat.card H := Nat.card_pos
  have pK : 0 < Nat.card K := Nat.card_pos
  rcases (show Nat.card H = 1 ∨ Nat.card H = 2 ∨ 3 ≤ Nat.card H by omega) with h | h | h3
  · rw [Subgroup.card_eq_one.1 h]; exact .inl inferInstance
  · exact .inr (normal_of_index_eq_two (by rw [iK, h]))
  rcases (show Nat.card K = 1 ∨ Nat.card K = 2 ∨ 3 ≤ Nat.card K by omega) with k | k | k3
  · rw [Subgroup.card_eq_one.1 k]; exact .inr inferInstance
  · exact .inl (normal_of_index_eq_two (by rw [iH, k]))
  have bH : Nat.card H ≤ 5 := by
    have := Nat.mul_le_mul_left (Nat.card H) k3; omega
  have bK : Nat.card K ≤ 5 := by
    have := Nat.mul_le_mul_right (Nat.card K) h3; omega
  interval_cases a : Nat.card H <;> interval_cases b : Nat.card K <;> (try omega)
  · left; refine normal_of_index_eq_minFac_card ?_; rw [iH, ← m]; norm_num
  · exact order12 (by omega) H K a b
  · right; refine normal_of_index_eq_minFac_card ?_; rw [iK, ← m]; norm_num
  · exact (order12 (by omega) K H b a).symm
  · left; refine normal_of_index_eq_minFac_card ?_; rw [iH, ← m]; norm_num

/-! ### The witness in `S₄` -/

abbrev S4 := Perm (Fin 4)

open scoped commutatorElement

def rep : Fin 5 → S4 :=
  ![1, swap 0 1, swap 0 1 * swap 2 3, swap 0 1 * swap 1 2, finRotate 4]

def cls (g : S4) : Fin 5 :=
  if g = 1 then 0 else
  if g ^ 2 = 1 then (if Perm.sign g = 1 then 2 else 1) else
  if g ^ 3 = 1 then 3 else 4

lemma conj_rep : ∀ g : S4, ∃ a : S4, a * rep (cls g) * a⁻¹ = g := by decide
lemma cls_counts : ∀ k : Fin 5,
    (Finset.univ.filter (fun g : S4 => cls g = k)).card = ![1, 6, 3, 8, 6] k := by decide
lemma cls_rep : cls 1 = 0 := by decide
lemma sq_of_cls : ∀ g : S4, cls g = 0 ∨ cls g = 2 → g ^ 2 = 1 := by decide

lemma card_S4 : Nat.card S4 = 24 := by
  rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl

lemma normal_S4 (N : Subgroup S4) [N.Normal] :
    (Nat.card N = 1 ∨ Nat.card N = 4 ∨ Nat.card N = 12 ∨ Nat.card N = 24) ∧
    (Nat.card N = 4 → ∀ g ∈ N, g ^ 2 = 1) := by
  classical
  have mem : ∀ g, g ∈ N ↔ rep (cls g) ∈ N := by
    intro g
    obtain ⟨a, ha⟩ := conj_rep g
    constructor
    · intro h
      have := (inferInstance : N.Normal).conj_mem g h a⁻¹
      have e : a⁻¹ * g * a⁻¹⁻¹ = rep (cls g) := by
        conv_lhs => arg 1; arg 2; rw [← ha]
        group
      rwa [e] at this
    · intro h
      have := (inferInstance : N.Normal).conj_mem _ h a
      rwa [ha] at this
  have total : Nat.card N = ∑ k : Fin 5, if rep k ∈ N then ![1, 6, 3, 8, 6] k else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Finset.card_eq_sum_card_fiberwise (f := cls) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    split_ifs with h
    · rw [← cls_counts k, Finset.filter_filter]
      congr 1
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro e; rw [mem, e]; exact h
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g hg e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      rw [mem, e] at hg
      exact h hg
  have r0 : rep 0 ∈ N := by simp [rep]
  have dvd : Nat.card N ∣ 24 := card_S4 ▸ card_subgroup_dvd_card N
  rw [Fin.sum_univ_five, if_pos r0] at total
  have sq : rep 1 ∉ N → rep 3 ∉ N → rep 4 ∉ N → ∀ g ∈ N, g ^ 2 = 1 := by
    intro h1 h3 h4 g hg
    apply sq_of_cls
    rw [mem] at hg
    generalize cls g = k at hg
    fin_cases k
    · exact .inl rfl
    · exact absurd hg h1
    · exact .inr rfl
    · exact absurd hg h3
    · exact absurd hg h4
  generalize Nat.card N = n at total dvd ⊢
  by_cases h1 : rep 1 ∈ N <;> by_cases h2 : rep 2 ∈ N <;> by_cases h3 : rep 3 ∈ N <;>
    by_cases h4 : rep 4 ∈ N <;>
    simp only [h1, h2, h3, h4, if_true, if_false, Matrix.cons_val] at total <;>
    norm_num at total <;> rw [total] at dvd ⊢ <;>
    first
      | (exfalso; revert dvd; decide)
      | (refine ⟨by decide, fun h => ?_⟩; first
          | exact sq h1 h3 h4
          | exact absurd h (by decide))

def stab4 : Subgroup S4 := MulAction.stabilizer S4 (3 : Fin 4)
abbrev rot : S4 := finRotate 4

lemma orderOf_rot : orderOf rot = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)

def emb : Perm (Fin 3) →* S4 := Perm.extendDomainHom (finSuccAboveEquiv (3 : Fin 4))

lemma emb_range : ∀ g : S4, g 3 = 3 ↔ ∃ a : Perm (Fin 3), emb a = g := by decide

lemma stab_iso : Nonempty (Perm (Fin 3) ≃* stab4) := by
  have h : emb.range = stab4 := by
    ext g
    rw [MonoidHom.mem_range]
    exact (emb_range g).symm
  exact ⟨(MonoidHom.ofInjective (f := emb) (Perm.extendDomainHom_injective _)).trans
    (MulEquiv.subgroupCongr h)⟩

lemma HK4 : ∀ g : S4, ∃ h : S4, h 3 = 3 ∧ ∃ k : Fin 4, g = h * rot ^ (k : ℕ) := by decide
lemma HK4' : ∀ k : Fin 4, (rot ^ (k : ℕ)) 3 = 3 → rot ^ (k : ℕ) = 1 := by decide

lemma semidirect_has_normal {N Q G : Type*} [Group N] [Group Q] [Group G]
    (φ : Q →* MulAut N) (e : G ≃* N ⋊[φ] Q) :
    ∃ M : Subgroup G, M.Normal ∧ Nonempty (N ≃* M) := by
  let f : N →* G := e.symm.toMonoidHom.comp SemidirectProduct.inl
  have hf : Function.Injective f := e.symm.injective.comp SemidirectProduct.inl_injective
  refine ⟨f.range, ?_, ⟨MonoidHom.ofInjective hf⟩⟩
  have : f.range = (SemidirectProduct.rightHom (φ := φ)).ker.comap e.toMonoidHom := by
    rw [← SemidirectProduct.range_inl_eq_ker_rightHom]
    ext g
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n, by simp [f]⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, by simp [f, hn]⟩
  rw [this]; infer_instance

/-- Atom `tech.recognise-a-product-from-inside.false-one-factor-must-be-normal.witness`. -/
theorem one_factor_witness :
    -- the witness of order 16
    Nat.card G16 = 16 ∧ Nonempty (H16 ≃* V4) ∧ Nonempty (K16 ≃* V4) ∧ H16 ⊓ K16 = ⊥ ∧
    (∀ g : G16, ∃ h ∈ H16, ∃ k ∈ K16, g = h * k) ∧ ¬ H16.Normal ∧ ¬ K16.Normal ∧
    -- hence the claim is false
    (¬ ∀ (G : Type) [Group G] (H K : Subgroup G), H ⊓ K = ⊥ →
      (∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k) → H.Normal ∨ K.Normal) ∧
    -- it does not refute the reading up to isomorphism
    N16.Normal ∧ Nonempty (N16 ≃* V4) ∧ N16 ⊓ K16 = ⊥ ∧ Nat.card (N16) * Nat.card K16 = 16 ∧
    (∃ φ : K16 →* MulAut N16, Nonempty (G16 ≃* N16 ⋊[φ] K16)) ∧
    (∃ ψ : K16 →* MulAut H16, Nonempty (G16 ≃* H16 ⋊[ψ] K16)) ∧
    -- no smaller group is a witness
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 16 → ∀ H K : Subgroup G, H ⊓ K = ⊥ →
      (∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k) → H.Normal ∨ K.Normal) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G = 9 ∨ Nat.card G = 15 →
      ∀ a b : G, a * b = b * a) ∧
    -- the witness in S4 for the stronger reading
    Nonempty (Perm (Fin 3) ≃* stab4) ∧ Nonempty (Multiplicative (ZMod 4) ≃* zpowers rot) ∧
    stab4 ⊓ zpowers rot = ⊥ ∧ (∀ g : S4, ∃ h ∈ stab4, ∃ k ∈ zpowers rot, g = h * k) ∧
    Nat.card stab4 * Nat.card (zpowers rot) = 24 ∧
    (∀ N : Subgroup S4, N.Normal →
      (Nat.card N = 1 ∨ Nat.card N = 4 ∨ Nat.card N = 12 ∨ Nat.card N = 24) ∧
      (Nat.card N = 4 → ¬ IsCyclic N)) ∧
    (∀ φ : Multiplicative (ZMod 4) →* MulAut (Perm (Fin 3)),
      ¬ Nonempty (S4 ≃* Perm (Fin 3) ⋊[φ] Multiplicative (ZMod 4))) ∧
    (∀ φ : Perm (Fin 3) →* MulAut (Multiplicative (ZMod 4)),
      ¬ Nonempty (S4 ≃* Multiplicative (ZMod 4) ⋊[φ] Perm (Fin 3))) := by
  have meet : H16 ⊓ K16 = ⊥ := by
    rw [eq_bot_iff]; intro g hg
    exact HK_triv g hg.1 hg.2
  have meetN : N16 ⊓ K16 = ⊥ := by
    rw [eq_bot_iff]; intro g hg
    exact NK_triv g hg.1 hg.2
  have nH : ¬ H16.Normal := by
    intro h
    have := h.conj_mem (1, s) (show (1, s) ∈ SH by decide) (1, r)
    exact absurd (show _ ∈ SH from this) (by decide)
  have nK : ¬ K16.Normal := by
    intro h
    have := h.conj_mem (1, r * s) (show (1, r * s) ∈ SK by decide) (1, r)
    exact absurd (show _ ∈ SK from this) (by decide)
  have vH : Nonempty (H16 ≃* V4) := subV4 _ _ _ _ (by decide) (by decide)
  have vK : Nonempty (K16 ≃* V4) := subV4 _ _ _ _ (by decide) (by decide)
  have vN : Nonempty (N16 ≃* V4) := subV4 _ _ _ _ (by decide) (by decide)
  have cN : Nat.card N16 = 4 := (card_sub _ _ _ _).trans (by decide)
  have cK : Nat.card K16 = 4 := (card_sub _ _ _ _).trans (by decide)
  have comp : IsComplement' N16 K16 := complement_of _ _ meetN NK_all
  have sd := SemidirectProduct.mulEquivSubgroup comp
  have sd2 : ∃ ψ : K16 →* MulAut H16, Nonempty (G16 ≃* H16 ⋊[ψ] K16) := by
    obtain ⟨a⟩ := vN
    obtain ⟨b⟩ := vH
    exact ⟨_, ⟨sd.symm.trans (SemidirectProduct.congr' (a.trans b.symm) (MulEquiv.refl _))⟩⟩
  have crot : Nat.card (zpowers rot) = 4 := by rw [Nat.card_zpowers, orderOf_rot]
  have cstab : Nat.card stab4 = 6 := by
    obtain ⟨e⟩ := stab_iso
    rw [← Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
  have czm : Nat.card (Multiplicative (ZMod 4)) = 4 := by simp
  have nocyc : ∀ N : Subgroup S4, N.Normal → Nat.card N = 4 → ¬ IsCyclic N := by
    intro N hN h4 hc
    obtain ⟨g, hg⟩ := hc.exists_ofOrder_eq_natCard
    have hs := (normal_S4 N).2 h4 g g.2
    have : g ^ 2 = 1 := Subtype.ext (by simpa using hs)
    have := orderOf_dvd_of_pow_eq_one this
    rw [hg, h4] at this
    omega
  refine ⟨card_G16, vH, vK, meet, HK_all, nH, nK, ?_, N16_normal, vN, meetN, by rw [cN, cK],
    ⟨_, ⟨sd.symm⟩⟩, sd2, ?_, ?_, stab_iso, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rcases h G16 H16 K16 meet HK_all with h | h
    exacts [nH h, nK h]
  · intro G _ _ hG H K hd hp
    exact no_small hG H K hd hp
  · intro G _ _ h
    rcases h with h | h
    exacts [comm9 h, comm15 h]
  · have : IsCyclic (zpowers rot) := inferInstance
    exact ⟨mulEquivOfCyclicCardEq (czm.trans crot.symm)⟩
  · rw [eq_bot_iff]; intro g ⟨hg, hk⟩
    obtain ⟨n, hn⟩ := (isOfFinOrder_of_finite rot).mem_powers_iff_mem_zpowers.2 hk
    have e : rot ^ ((⟨n % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) : ℕ) = g := by
      show rot ^ (n % 4) = g
      have h := pow_mod_orderOf rot n
      rw [orderOf_rot] at h
      rw [h]; exact hn
    rw [mem_bot, ← e]
    exact HK4' _ (by rw [e]; exact hg)
  · intro g
    obtain ⟨h, hh, k, e⟩ := HK4 g
    exact ⟨h, hh, _, npow_mem_zpowers rot k, e⟩
  · rw [cstab, crot]
  · intro N hN
    exact ⟨(normal_S4 N).1, nocyc N hN⟩
  · rintro φ ⟨e⟩
    obtain ⟨M, hM, ⟨f⟩⟩ := semidirect_has_normal φ e
    have c : Nat.card M = 6 := by
      rw [← Nat.card_congr f.toEquiv, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
    have := (normal_S4 M).1
    omega
  · rintro φ ⟨e⟩
    obtain ⟨M, hM, ⟨f⟩⟩ := semidirect_has_normal φ e
    have c : Nat.card M = 4 := by rw [← Nat.card_congr f.toEquiv, czm]
    exact nocyc M hM c (isCyclic_of_surjective f f.surjective)

/-! ### Abstractly split does not mean split -/

def SZc : Finset G16 := {(1, 1), (1, r ^ 2), (z, 1), (z, r ^ 2)}
def Zc : Subgroup G16 := sub SZc (by decide) (by decide) (by decide)
def Mc : Subgroup G16 := N16
instance : DecidablePred (· ∈ Zc) := fun x => inferInstanceAs (Decidable (x ∈ SZc))

lemma Zc_center : ∀ g : G16, (∀ h : G16, h * g = g * h) ↔ g ∈ SZc := by decide

lemma Zc_eq : Zc = center G16 := by
  ext g
  rw [mem_center_iff]
  exact (Zc_center g).symm

instance Zc_normal : Zc.Normal := Zc_eq ▸ inferInstance

lemma invol_outside : ∀ g h : G16, g ^ 2 = 1 ∧ g ∉ SZc ∧ h ^ 2 = 1 ∧ h ∉ SZc ∧
    g * h = h * g → g * h ∈ SZc := by decide
lemma sq_Zc : ∀ g : G16, g ^ 2 ∈ SZc := by decide
lemma comm_Zc : ∀ g h : G16, g * h * g⁻¹ * h⁻¹ ∈ SZc := by decide
lemma sq_in_compl : ∀ g : G16, g ^ 2 ∈ SZc := sq_Zc

lemma card_Zc : Nat.card Zc = 4 := (card_sub _ _ _ _).trans (by decide)

lemma no_compl : ¬ ∃ C : Subgroup G16, IsComplement' Zc C := by
  rintro ⟨C, hC⟩
  have cC : Nat.card C = 4 := by
    have := hC.card_mul; rw [card_Zc, card_G16] at this; omega
  have dis : ∀ g ∈ C, g ∈ SZc → g = 1 := by
    intro g hg hz
    have : g ∈ Zc ⊓ C := ⟨hz, hg⟩
    rwa [hC.disjoint.eq_bot, mem_bot] at this
  have sq : ∀ g ∈ C, g ^ 2 = 1 := fun g hg => dis _ (pow_mem hg 2) (sq_Zc g)
  have com : ∀ g ∈ C, ∀ h ∈ C, g * h = h * g := by
    intro g hg h hh
    have := dis _ (mul_mem (mul_mem (mul_mem hg hh) (inv_mem hg)) (inv_mem hh)) (comm_Zc g h)
    calc g * h = g * h * g⁻¹ * h⁻¹ * (h * g) := by group
      _ = h * g := by rw [this, one_mul]
  have : Finite C := inferInstance
  have : ∃ g ∈ C, g ≠ 1 := by
    by_contra h
    push_neg at h
    have : C = ⊥ := (eq_bot_iff_forall C).2 h
    rw [this, card_bot] at cC; omega
  obtain ⟨g, hg, g1⟩ := this
  have : ∃ h ∈ C, h ≠ 1 ∧ h ≠ g := by
    by_contra h
    push_neg at h
    have sub' : (C : Set G16) ⊆ {1, g} := by
      intro x hx
      by_cases x1 : x = 1
      · exact .inl x1
      · exact .inr (h x hx x1)
    have := Set.ncard_le_ncard sub' (Set.toFinite _)
    have c2 := Set.ncard_insert_le (1 : G16) {g}
    rw [Set.ncard_singleton] at c2
    have : (C : Set G16).ncard = 4 := by rw [← Nat.card_coe_set_eq]; exact cC
    omega
  obtain ⟨h, hh, h1, hne⟩ := this
  have gz : g ∉ SZc := fun c => g1 (dis g hg c)
  have hz : h ∉ SZc := fun c => h1 (dis h hh c)
  have p := invol_outside g h ⟨sq g hg, gz, sq h hh, hz, com g hg h hh⟩
  have := dis _ (mul_mem hg hh) p
  have gg : g * g = 1 := by rw [← pow_two]; exact sq g hg
  exact hne (mul_left_cancel (this.trans gg.symm))

/-! ### Finite abelian groups, and all groups of order at most 15 -/

lemma abelian_split {A : Type*} [CommGroup A] [Finite A] (N : Subgroup A)
    (e : A ≃* N × A ⧸ N) : ∃ C : Subgroup A, IsComplement' N C := by
  let res : (A →* N) →* (N →* N) :=
    { toFun := fun f => f.comp N.subtype, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have fin : ∀ (X Y : Type _) [Group X] [CommGroup Y] [Finite X] [Finite Y], Finite (X →* Y) :=
    fun X Y _ _ _ _ => Finite.of_injective (fun f => (f : X → Y)) DFunLike.coe_injective
  have := fin A N
  have := fin N N
  have := fin (A ⧸ N) N
  have cA : Nat.card (A →* N) = Nat.card (N →* N) * Nat.card (A ⧸ N →* N) := by
    rw [← Nat.card_prod]
    refine Nat.card_congr (Equiv.trans (β := (N × A ⧸ N) →* N)
      { toFun := fun f => f.comp e.symm.toMonoidHom
        invFun := fun f => f.comp e.toMonoidHom
        left_inv := fun f => by ext; simp
        right_inv := fun f => MonoidHom.ext fun x => by simp }
      { toFun := fun f => (f.comp (MonoidHom.inl _ _), f.comp (MonoidHom.inr _ _))
        invFun := fun p => p.1.coprod p.2
        left_inv := fun f => MonoidHom.coprod_unique f
        right_inv := fun p => Prod.ext (MonoidHom.coprod_comp_inl _ _) (MonoidHom.coprod_comp_inr _ _) })
  have ck : Nat.card res.ker ≤ Nat.card (A ⧸ N →* N) := by
    have h : ∀ f : res.ker, N ≤ (f.1 : A →* N).ker := by
      intro f x hx
      exact DFunLike.congr_fun (MonoidHom.mem_ker.1 f.2) ⟨x, hx⟩
    refine Nat.card_le_card_of_injective (fun f => QuotientGroup.lift N f.1 (h f)) ?_
    intro f g hfg
    refine Subtype.ext (MonoidHom.ext fun x => ?_)
    exact DFunLike.congr_fun hfg (x : A ⧸ N)
  have surj : res.range = ⊤ := by
    refine eq_top_of_le_card _ ?_
    have h1 := res.ker.card_mul_index
    rw [index_ker, cA] at h1
    have pos : 0 < Nat.card (A ⧸ N →* N) := Nat.card_pos
    have h2 : Nat.card (A ⧸ N →* N) * Nat.card (N →* N) ≤
        Nat.card (A ⧸ N →* N) * Nat.card res.range := by
      rw [mul_comm, ← h1]
      exact Nat.mul_le_mul_right _ ck
    exact Nat.le_of_mul_le_mul_left h2 pos
  have : MonoidHom.id N ∈ res.range := surj ▸ mem_top _
  obtain ⟨p, hp⟩ := this
  refine ⟨p.ker, ?_⟩
  have pn : ∀ n : N, p n = n := fun n => DFunLike.congr_fun hp n
  refine complement_of N p.ker ?_ ?_
  · rw [eq_bot_iff]
    intro x ⟨hx, hk⟩
    have := pn ⟨x, hx⟩
    rw [show p x = 1 from hk] at this
    exact (Subtype.ext_iff.1 this).symm
  · intro g
    refine ⟨p g, (p g).2, (p g : A)⁻¹ * g, ?_, by group⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, pn, inv_mul_cancel]

lemma index_two_split {G : Type*} [Group G] [Finite G] (N N' Q : Subgroup G)
    (hN : N.index = 2) (e : N ≃* N') (hc : IsComplement' N' Q) :
    ∃ C : Subgroup G, IsComplement' N C := by
  have cN : Nat.card N' = Nat.card N := (Nat.card_congr e.toEquiv).symm
  have cQ : Nat.card Q = 2 := by
    have h1 := hc.card_mul
    have h2 := N.card_mul_index
    rw [hN] at h2; rw [cN, ← h2] at h1
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
  have : ∃ g : G, g ∉ N ∧ g ^ 2 = 1 := by
    by_contra h
    push_neg at h
    have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨q, hq⟩ := exists_ne (1 : Q)
    have q2 : (q : G) ^ 2 = 1 := by
      have := pow_card_eq_one' (G := Q) (x := q)
      rw [cQ] at this
      simpa using congrArg Subtype.val this
    have qN : (q : G) ∈ N := by
      by_contra c; exact h _ c q2
    have qN' : (q : G) ∉ N' := by
      intro c
      have : (q : G) ∈ N' ⊓ Q := ⟨c, q.2⟩
      rw [hc.disjoint.eq_bot, mem_bot] at this
      exact hq (Subtype.ext this)
    let S : Set N := {x | x ^ 2 = 1}
    let S' : Set N' := {x | x ^ 2 = 1}
    have inN : ∀ x : G, x ^ 2 = 1 → x ∈ N := fun x hx => by
      by_contra c; exact h x c hx
    have eS : S.ncard = S'.ncard := by
      have : e '' S = S' := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          show e x ^ 2 = 1
          rw [← map_pow, hx, map_one]
        · intro hy
          refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
          show e.symm y ^ 2 = 1
          rw [← map_pow, hy, map_one]
      rw [← this, Set.ncard_image_of_injective _ e.injective]
    let T : Set G := N.subtype '' S
    let T' : Set G := N'.subtype '' S'
    have sub' : insert (q : G) T' ⊆ T := by
      refine Set.insert_subset ⟨⟨q, qN⟩, Subtype.ext q2, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      have x2 : (x : G) ^ 2 = 1 := by simpa using congrArg Subtype.val hx
      exact ⟨⟨x, inN _ x2⟩, Subtype.ext x2, rfl⟩
    have qT : (q : G) ∉ T' := by
      rintro ⟨x, -, hx⟩
      exact qN' (hx ▸ x.2)
    have := Set.ncard_le_ncard sub' (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem qT (Set.toFinite _),
      Set.ncard_image_of_injective _ N'.subtype_injective,
      Set.ncard_image_of_injective _ N.subtype_injective, eS] at this
    omega
  obtain ⟨g, gN, g2⟩ := this
  have og : orderOf g = 2 := orderOf_eq_prime g2 (fun c => gN (c ▸ one_mem N))
  refine ⟨zpowers g, isComplement'_of_card_mul_and_disjoint ?_ ?_⟩
  · rw [Nat.card_zpowers, og, ← hN, N.card_mul_index]
  · rw [disjoint_def]
    intro x hx hz
    rw [← (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers] at hz
    obtain ⟨n, rfl⟩ := hz
    show g ^ n = 1
    change g ^ n ∈ N at hx
    rw [← pow_mod_orderOf, og] at hx ⊢
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] at hx ⊢
    · simp
    · exact absurd (by simpa using hx) gN

lemma comm_small {X : Type*} [Group X] [Finite X] (h : Nat.card X ≤ 5) : ∀ a b : X, a * b = b * a := by
  have pos : 0 < Nat.card X := Nat.card_pos
  interval_cases c : Nat.card X
  · have := (Nat.card_eq_one_iff_unique.1 c).1
    intro a b; exact Subsingleton.elim _ _
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := isCyclic_of_prime_card c
    intro a b; exact (IsCyclic.commGroup (α := X)).mul_comm a b
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have := isCyclic_of_prime_card c
    intro a b; exact (IsCyclic.commGroup (α := X)).mul_comm a b
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by simpa using c)).is_comm.comm
  · have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have := isCyclic_of_prime_card c
    intro a b; exact (IsCyclic.commGroup (α := X)).mul_comm a b

lemma six_center {X : Type*} [Group X] [Finite X] (h : Nat.card X = 6)
    (nc : ¬ ∀ a b : X, a * b = b * a) : center X = ⊥ := by
  have m := (center X).card_mul_index
  rw [h] at m
  have key : ∀ p : ℕ, p.Prime → (center X).index = p → False := by
    intro p hp hi
    have : Fact p.Prime := ⟨hp⟩
    have : IsCyclic (X ⧸ center X) := isCyclic_of_prime_card (p := p) hi
    exact nc (MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center
      (QuotientGroup.mk' (center X)) (by simp)).is_comm.comm
  have d : Nat.card (center X) ∣ 6 := h ▸ card_subgroup_dvd_card _
  have le := Nat.le_of_dvd (by norm_num) d
  rw [← Subgroup.card_eq_one]
  interval_cases c : Nat.card (center X)
  · omega
  · rfl
  · exact (key 3 Nat.prime_three (by omega)).elim
  · exact (key 2 Nat.prime_two (by omega)).elim
  · omega
  · omega
  · have : center X = ⊤ := eq_top_of_card_eq _ (by omega)
    exact (nc fun a b => (mem_center_iff.1 (this ▸ mem_top a : a ∈ center X) b).symm).elim

lemma small_split {G : Type*} [Group G] [Finite G] (hG : Nat.card G ≤ 15) (N : Subgroup G)
    [N.Normal] (φ : G ⧸ N →* MulAut N) (e : N ⋊[φ] (G ⧸ N) ≃* G) :
    ∃ C : Subgroup G, IsComplement' N C := by
  by_cases cop : Nat.Coprime (Nat.card N) N.index
  · exact exists_right_complement'_of_coprime cop
  have abel : (∀ a b : G, a * b = b * a) → (Nat.card N = 2 → φ = 1) → True := fun _ _ => trivial
  have ab : (∀ a b : G, a * b = b * a) → ∃ C : Subgroup G, IsComplement' N C := by
    intro hc
    let inst : CommGroup G := { ‹Group G› with mul_comm := hc }
    have triv : φ = 1 := by
      refine MonoidHom.ext fun q => MulEquiv.ext fun n => SemidirectProduct.inl_injective (φ := φ) ?_
      rw [SemidirectProduct.inl_aut]
      apply e.injective
      simp only [map_mul, MonoidHom.one_apply, MulAut.one_apply]
      rw [hc, ← mul_assoc, ← map_mul e, ← SemidirectProduct.inr.map_mul]
      simp
    subst triv
    exact abelian_split N (e.symm.trans SemidirectProduct.mulEquivProd)
  have m := N.card_mul_index
  have pn : 0 < Nat.card N := Nat.card_pos
  have pi : 0 < N.index := Nat.pos_of_ne_zero N.index_ne_zero_of_finite
  have cq : Nat.card (G ⧸ N) = N.index := rfl
  -- the copy of `N` given by the semidirect product
  let f : N →* G := e.toMonoidHom.comp SemidirectProduct.inl
  have hf : Function.Injective f := e.injective.comp SemidirectProduct.inl_injective
  let g : G ⧸ N →* G := e.toMonoidHom.comp SemidirectProduct.inr
  have hg : Function.Injective g := e.injective.comp SemidirectProduct.inr_injective
  have cf : Nat.card f.range = Nat.card N := (Nat.card_congr (MonoidHom.ofInjective hf).toEquiv).symm
  have cg : Nat.card g.range = N.index := (Nat.card_congr (MonoidHom.ofInjective hg).toEquiv).symm
  have comp : IsComplement' f.range g.range := by
    refine complement_of _ _ ?_ ?_
    · rw [eq_bot_iff]
      rintro x ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
      have := e.injective hb
      have := congrArg SemidirectProduct.left this
      simp at this
      rw [mem_bot, ← this, map_one]
    · intro x
      refine ⟨_, ⟨(e.symm x).left, rfl⟩, _, ⟨(e.symm x).right, rfl⟩, ?_⟩
      show x = e _ * e _
      rw [← map_mul, SemidirectProduct.inl_left_mul_inr_right, e.apply_symm_apply]
  have two : N.index = 2 → ∃ C : Subgroup G, IsComplement' N C := fun h =>
    index_two_split N f.range g.range h (MonoidHom.ofInjective hf) comp
  -- the cases with a common factor
  have nle : Nat.card N ≤ 15 := by
    have := Nat.le_mul_of_pos_right (Nat.card N) pi; omega
  have ile : N.index ≤ 15 := by
    have := Nat.le_mul_of_pos_left N.index pn; omega
  have cases : N.index = 2 ∨ (Nat.card N = 2 ∧ (N.index = 4 ∨ N.index = 6)) ∨
      (Nat.card N = 3 ∧ N.index = 3) := by
    have hle : Nat.card N * N.index ≤ 15 := by omega
    revert cop hle
    generalize Nat.card N = a at *
    generalize N.index = b at *
    intro cop hle
    interval_cases a <;> interval_cases b <;> first
      | omega
      | exact absurd (by decide : Nat.Coprime _ _) cop
  rcases cases with h | ⟨h2, h⟩ | ⟨h3, h⟩
  · exact two h
  · have triv : φ = 1 := by
      refine MonoidHom.ext fun q => MulEquiv.ext fun n => ?_
      have : ∀ (α : MulAut N) (n : N), α n = n := by
        intro α n
        obtain ⟨a, b, hab, hu⟩ := Nat.card_eq_two_iff.1 h2
        have mem : ∀ x : N, x = a ∨ x = b := by
          intro x
          have : x ∈ ({a, b} : Set N) := hu ▸ Set.mem_univ x
          simpa using this
        have h1 : α 1 = 1 := map_one α
        have inj : α n = 1 → n = 1 := fun c => α.injective (c.trans h1.symm)
        rcases mem 1 with o | o <;> rcases mem n with p | p <;> rcases mem (α n) with q' | q'
        all_goals first
          | (rw [p, ← o, h1]; done)
          | (rw [q', p]; done)
          | (exact absurd (inj (q'.trans o.symm)) (fun c => hab (by rw [← o, ← p]; exact c.symm)))
          | (exact absurd (inj (q'.trans o.symm)) (fun c => hab (by rw [← p, ← o]; exact c)))
      simpa using this (φ q) n
    by_cases qc : ∀ a b : G ⧸ N, a * b = b * a
    · refine ab fun a b => ?_
      have nc : ∀ x y : N, x * y = y * x := comm_small (by omega)
      subst triv
      have : ∀ x y : N × G ⧸ N, x * y = y * x := fun x y => Prod.ext (nc _ _) (qc _ _)
      let j := (SemidirectProduct.mulEquivProd (N := N) (G := G ⧸ N)).symm.trans e
      have := congrArg j (this (j.symm a) (j.symm b))
      simpa using this
    · have h6 : N.index = 6 := by
        rcases h with h | h
        · exact absurd (comm_small (X := G ⧸ N) (by omega)) qc
        · exact h
      have zc : center (G ⧸ N) = ⊥ := six_center (by omega) qc
      have nc : ∀ x y : N, x * y = y * x := comm_small (by omega)
      have N_central : N ≤ center G := by
        intro x hx
        rw [mem_center_iff]
        intro y
        by_cases x1 : x = 1
        · simp [x1]
        have : y * x * y⁻¹ ∈ N := (inferInstance : N.Normal).conj_mem x hx y
        have eq : (⟨y * x * y⁻¹, this⟩ : N) = ⟨x, hx⟩ := by
          have ne : (⟨y * x * y⁻¹, this⟩ : N) ≠ 1 := by
            intro c
            have c' : y * x * y⁻¹ = 1 := Subtype.ext_iff.1 c
            exact x1 (conj_eq_one_iff.1 c')
          have ne' : (⟨x, hx⟩ : N) ≠ 1 := fun c => x1 (Subtype.ext_iff.1 c)
          obtain ⟨u, -, hu⟩ := (Nat.card_eq_two_iff' (1 : N)).1 h2
          exact (hu _ ne).trans (hu _ ne').symm
        have := congrArg (fun t : N => (t : G) * y) eq
        simpa [mul_assoc] using this
      have Z_le : center G ≤ f.range := by
        intro x hx
        subst triv
        let j := (SemidirectProduct.mulEquivProd (N := N) (G := G ⧸ N)).symm.trans e
        have c2 : (j.symm x).2 ∈ center (G ⧸ N) := by
          rw [mem_center_iff]
          intro q
          have := congrArg j.symm (mem_center_iff.1 hx (j (1, q)))
          rw [map_mul, map_mul, j.symm_apply_apply] at this
          exact congrArg Prod.snd this
        rw [zc, mem_bot] at c2
        refine ⟨(j.symm x).1, ?_⟩
        have : SemidirectProduct.inl (j.symm x).1 =
            (SemidirectProduct.mulEquivProd (N := N) (G := G ⧸ N)).symm (j.symm x) := by
          apply (SemidirectProduct.mulEquivProd (N := N) (G := G ⧸ N)).injective
          rw [MulEquiv.apply_symm_apply]
          exact Prod.ext rfl c2.symm
        show e (SemidirectProduct.inl (j.symm x).1) = x
        rw [this]
        exact j.apply_symm_apply x
      have : N = f.range := eq_of_le_of_card_ge (N_central.trans Z_le) cf.le
      refine ⟨g.range, ?_⟩
      convert comp
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact ab (comm9 (by rw [← m, h3, h]))

/-- Atom `tech.split-with-a-section.false-abstractly-split-means-split.witness`. -/
theorem abstractly_split_witness :
    Zc = center G16 ∧ Nat.card G16 = 16 ∧ Nonempty (Zc ≃* V4) ∧ Nonempty (G16 ⧸ Zc ≃* V4) ∧
    -- the centre has no complement, so the quotient map has no section
    (¬ ∃ C : Subgroup G16, IsComplement' Zc C) ∧
    (¬ ∃ σ : G16 ⧸ Zc →* G16, (QuotientGroup.mk' Zc).comp σ = MonoidHom.id _) ∧
    -- the semidirect product all the same
    Mc.Normal ∧ Nonempty (Mc ≃* V4) ∧ Nonempty (K16 ≃* V4) ∧ Mc ⊓ K16 = ⊥ ∧
    IsComplement' Mc K16 ∧
    (1, r * s) * (1, s) * (1, r * s)⁻¹ = ((1, r ^ 2 * s) : G16) ∧
    (∃ φ : G16 ⧸ Zc →* MulAut Zc, φ ≠ 1 ∧ ∃ e : Zc ⋊[φ] (G16 ⧸ Zc) ≃* G16,
      (∀ x : G16, x ∈ Mc ↔ ∃ n : Zc, e (SemidirectProduct.inl n) = x) ∧ ¬ Mc ≤ center G16) ∧
    -- hence the claim is false
    (¬ ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal] (φ : G ⧸ N →* MulAut N),
      Nonempty (G ≃* N ⋊[φ] (G ⧸ N)) →
        ∃ σ : G ⧸ N →* G, (QuotientGroup.mk' N).comp σ = MonoidHom.id _) ∧
    -- not the direct product
    ¬ Nonempty (G16 ≃* Zc × (G16 ⧸ Zc)) ∧
    -- a finite witness is not abelian
    (∀ (A : Type*) [CommGroup A] [Finite A] (N : Subgroup A),
      Nonempty (A ≃* N × A ⧸ N) → ∃ C : Subgroup A, IsComplement' N C) ∧
    -- no witness of order at most 15
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ 15 → ∀ (N : Subgroup G) [N.Normal]
      (φ : G ⧸ N →* MulAut N), Nonempty (N ⋊[φ] (G ⧸ N) ≃* G) →
        ∃ C : Subgroup G, IsComplement' N C) := by
  have vZ : Nonempty (Zc ≃* V4) := subV4 _ _ _ _ (by decide) (by decide)
  have cQ : Nat.card (G16 ⧸ Zc) = 4 := by
    have := Zc.card_mul_index
    rw [card_Zc, card_G16] at this
    show Zc.index = 4
    omega
  have vQ : Nonempty (G16 ⧸ Zc ≃* V4) := by
    refine isV4 cQ (fun x => ?_)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact sq_Zc g
  have nosec : ¬ ∃ σ : G16 ⧸ Zc →* G16, (QuotientGroup.mk' Zc).comp σ = MonoidHom.id _ := by
    rintro ⟨σ, hσ⟩
    have h : ∀ q, (σ q : G16 ⧸ Zc) = q := fun q => DFunLike.congr_fun hσ q
    refine no_compl ⟨σ.range, complement_of _ _ ?_ ?_⟩
    · rw [eq_bot_iff]
      rintro x ⟨hx, q, rfl⟩
      have := h q
      rw [(QuotientGroup.eq_one_iff (σ q)).2 hx] at this
      rw [mem_bot, ← this, map_one]
    · intro g
      refine ⟨g * (σ g)⁻¹, ?_, σ g, ⟨_, rfl⟩, by group⟩
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, h, mul_inv_cancel]
  have meetN : N16 ⊓ K16 = ⊥ := by
    rw [eq_bot_iff]; intro g hg
    exact NK_triv g hg.1 hg.2
  have comp : IsComplement' N16 K16 := complement_of _ _ meetN NK_all
  have vM : Nonempty (N16 ≃* V4) := subV4 _ _ _ _ (by decide) (by decide)
  have vK : Nonempty (K16 ≃* V4) := subV4 _ _ _ _ (by decide) (by decide)
  have act : (1, r * s) * (1, s) * (1, r * s)⁻¹ = ((1, r ^ 2 * s) : G16) := by decide
  have Mnc : ¬ Mc ≤ center G16 := by
    intro h
    have h1 := mem_center_iff.1 (h (show (1, s) ∈ SN by decide)) (1, r * s)
    exact absurd h1 (by decide)
  have big : ∃ φ : G16 ⧸ Zc →* MulAut Zc, φ ≠ 1 ∧ ∃ e : Zc ⋊[φ] (G16 ⧸ Zc) ≃* G16,
      (∀ x : G16, x ∈ Mc ↔ ∃ n : Zc, e (SemidirectProduct.inl n) = x) ∧ ¬ Mc ≤ center G16 := by
    obtain ⟨a⟩ := vZ
    obtain ⟨b⟩ := vM
    obtain ⟨c⟩ := vK
    obtain ⟨d⟩ := vQ
    let α : N16 ≃* Zc := b.trans a.symm
    let β : K16 ≃* G16 ⧸ Zc := c.trans d.symm
    let sd := SemidirectProduct.mulEquivSubgroup comp
    let t := SemidirectProduct.congr' (φ₁ := (N16.normalizerMonoidHom).comp
      (inclusion (N16.normalizer_eq_top ▸ le_top : K16 ≤ _))) α β
    let e := t.symm.trans sd
    have img : ∀ x : G16, x ∈ Mc ↔ ∃ n : Zc, e (SemidirectProduct.inl n) = x := by
      intro x
      have key : ∀ m : N16, e (SemidirectProduct.inl (α m)) = (m : G16) := by
        intro m
        have : t (SemidirectProduct.inl m) = SemidirectProduct.inl (α m) := by
          apply SemidirectProduct.ext
          · rfl
          · show β 1 = 1
            exact map_one β
        show sd (t.symm (SemidirectProduct.inl (α m))) = m
        rw [← this, t.symm_apply_apply]
        show (m : G16) * ((1 : K16) : G16) = m
        simp
      constructor
      · intro hx
        exact ⟨α ⟨x, hx⟩, key _⟩
      · rintro ⟨n, rfl⟩
        have := key (α.symm n)
        rw [α.apply_symm_apply] at this
        rw [this]
        exact (α.symm n).2
    refine ⟨_, ?_, e, img, Mnc⟩
    intro triv
    apply Mnc
    intro x hx
    obtain ⟨n, rfl⟩ := (img x).1 hx
    -- with a trivial action the whole group would be abelian
    have comm : ∀ u v : Zc ⋊[(MulAut.congr α).toMonoidHom.comp
        (((N16.normalizerMonoidHom).comp (inclusion (N16.normalizer_eq_top ▸ le_top : K16 ≤ _))).comp
          β.symm.toMonoidHom)] (G16 ⧸ Zc), u * v = v * u := by
      intro u v
      have zc : ∀ p q : Zc, p * q = q * p := fun p q => Subtype.ext
        (mem_center_iff.1 (Zc_eq ▸ q.2 : (q : G16) ∈ center G16) p)
      have qc : ∀ p q : G16 ⧸ Zc, p * q = q * p := by
        intro p q
        apply d.injective
        rw [map_mul, map_mul, mul_comm]
      apply SemidirectProduct.ext
      · simp only [SemidirectProduct.mul_left]
        have t1 := DFunLike.congr_fun triv u.right
        have t2 := DFunLike.congr_fun triv v.right
        rw [MonoidHom.one_apply] at t1 t2
        refine (congrArg (u.left * ·) (DFunLike.congr_fun t1 v.left)).trans
          ((zc _ _).trans (congrArg (v.left * ·) (DFunLike.congr_fun t2 u.left)).symm)
      · simp only [SemidirectProduct.mul_right]
        exact qc _ _
    rw [mem_center_iff]
    intro y
    obtain ⟨u, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul]
    exact congrArg e (comm _ _)
  refine ⟨Zc_eq, card_G16, vZ, vQ, no_compl, nosec, N16_normal, vM, vK, meetN, comp, act, big,
    ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨φ, -, e, -⟩ := big
    exact nosec (h G16 Zc φ ⟨e.symm⟩)
  · rintro ⟨e⟩
    obtain ⟨a⟩ := vZ
    obtain ⟨d⟩ := vQ
    have h : ∀ u v : Zc × G16 ⧸ Zc, u * v = v * u := by
      intro u v
      refine Prod.ext (a.injective ?_) (d.injective ?_)
      · rw [Prod.fst_mul, Prod.fst_mul, map_mul, map_mul, mul_comm]
      · rw [Prod.snd_mul, Prod.snd_mul, map_mul, map_mul, mul_comm]
    have := congrArg e.symm (h (e (1, s)) (e (1, r * s)))
    rw [map_mul, map_mul, e.symm_apply_apply, e.symm_apply_apply] at this
    exact absurd this (by decide)
  · intro A _ _ N ⟨e⟩
    exact abelian_split N e
  · intro G _ _ hG N _ φ ⟨e⟩
    exact small_split hG N φ e

/-! ### Elementwise coprimality does not split -/

lemma torsion_free_no_section {G Q : Type*} [Group G] [Group Q] [Finite Q] [Nontrivial Q]
    (tf : ∀ g : G, IsOfFinOrder g → g = 1) (f : G →* Q) :
    ¬ ∃ σ : Q →* G, f.comp σ = MonoidHom.id Q := by
  rintro ⟨σ, hσ⟩
  obtain ⟨q, hq⟩ := exists_ne (1 : Q)
  have h1 : σ q = 1 := tf _ (σ.isOfFinOrder (isOfFinOrder_of_finite q))
  have := DFunLike.congr_fun hσ q
  rw [MonoidHom.comp_apply, h1, map_one] at this
  exact hq this.symm

lemma finite_coprime_split {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (m : ℕ) (hm : N.index = m) (h : ∀ n ∈ N, n ^ m = 1 → n = 1) :
    Nat.Coprime (Nat.card N) m ∧ ∃ C : Subgroup G, IsComplement' N C := by
  have cop : Nat.Coprime (Nat.card N) m := by
    refine Nat.coprime_of_dvd (fun p hp h1 h2 => ?_)
    have := Fact.mk hp
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) p h1
    have xm : (x : G) ^ m = 1 := by
      apply orderOf_dvd_iff_pow_eq_one.1
      rw [Subgroup.orderOf_coe, hx]; exact h2
    have : x = 1 := Subtype.ext (h x x.2 xm)
    rw [this, orderOf_one] at hx
    exact hp.one_lt.ne hx
  exact ⟨cop, exists_right_complement'_of_coprime (hm ▸ cop)⟩

abbrev Zm := Multiplicative ℤ
abbrev mZ (m : ℕ) : Subgroup Zm := zpowers (Multiplicative.ofAdd (m : ℤ))

lemma Zm_tf (g : Zm) (h : IsOfFinOrder g) : g = 1 := by
  obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have e' : n • Multiplicative.toAdd g = 0 := by
    have := congrArg Multiplicative.toAdd e
    simpa only [toAdd_pow, toAdd_one] using this
  rcases smul_eq_zero.1 e' with c | c
  · omega
  · exact Multiplicative.toAdd.injective c

lemma index_mZ (m : ℕ) : (mZ m).index = m := by
  have : (mZ m).index = (AddSubgroup.zmultiples (m : ℤ)).index := by
    rw [← AddSubgroup.index_toSubgroup]
    rfl
  rw [this, Int.index_zmultiples, Int.natAbs_natCast]

/-- Atom `tech.split-with-a-section.false-elementwise-coprime-kernel-splits.witness`. -/
theorem elementwise_coprime_witness :
    -- the witness `G = ℤ`, `N = mℤ`, for every `m ≥ 2`
    (∀ m : ℕ, 2 ≤ m → (mZ m).index = m ∧ IsCyclic (Zm ⧸ mZ m) ∧
      (∀ n ∈ mZ m, IsOfFinOrder n → n = 1) ∧ (∀ n ∈ mZ m, n ^ m = 1 → n = 1) ∧
      (¬ ∃ C : Subgroup Zm, IsComplement' (mZ m) C) ∧
      ¬ ∃ σ : Zm ⧸ mZ m →* Zm, (QuotientGroup.mk' (mZ m)).comp σ = MonoidHom.id _) ∧
    -- hence the claim is false
    (¬ ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal] (m : ℕ), N.index = m →
      IsCyclic (G ⧸ N) → (∀ n ∈ N, n ^ m = 1 → n = 1) → ∃ C : Subgroup G, IsComplement' N C) ∧
    -- torsion-free groups onto non-trivial finite groups never have a section
    (∀ (G Q : Type*) [Group G] [Group Q] [Finite Q] [Nontrivial Q],
      (∀ g : G, IsOfFinOrder g → g = 1) → ∀ f : G →* Q, Function.Surjective f →
        ¬ ∃ σ : Q →* G, f.comp σ = MonoidHom.id Q) ∧
    -- there is no finite witness
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal] (m : ℕ), N.index = m →
      (∀ n ∈ N, n ^ m = 1 → n = 1) →
        Nat.Coprime (Nat.card N) m ∧ ∃ C : Subgroup G, IsComplement' N C) ∧
    -- the step that breaks: every lift of the generator is odd and no multiple kills it
    (∀ k : ℤ, Odd k → ∀ n : ℕ, n ≠ 0 → Multiplicative.ofAdd k ^ n ≠ (1 : Zm)) ∧
    (∀ n : ℕ, n ≠ 0 → Multiplicative.ofAdd (2 : ℤ) ^ n ≠ (1 : Zm)) := by
  have main : ∀ m : ℕ, 2 ≤ m → (mZ m).index = m ∧ IsCyclic (Zm ⧸ mZ m) ∧
      (∀ n ∈ mZ m, IsOfFinOrder n → n = 1) ∧ (∀ n ∈ mZ m, n ^ m = 1 → n = 1) ∧
      (¬ ∃ C : Subgroup Zm, IsComplement' (mZ m) C) ∧
      ¬ ∃ σ : Zm ⧸ mZ m →* Zm, (QuotientGroup.mk' (mZ m)).comp σ = MonoidHom.id _ := by
    intro m hm
    have hi := index_mZ m
    have cq : Nat.card (Zm ⧸ mZ m) = m := hi
    have : Finite (Zm ⧸ mZ m) := Nat.finite_of_card_ne_zero (by omega)
    have : Nontrivial (Zm ⧸ mZ m) := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    have nos := torsion_free_no_section (Q := Zm ⧸ mZ m) Zm_tf (QuotientGroup.mk' (mZ m))
    refine ⟨hi, isCyclic_of_surjective (QuotientGroup.mk' (mZ m)) (QuotientGroup.mk'_surjective _),
      fun n _ h => Zm_tf n h, fun n _ h => Zm_tf n (isOfFinOrder_iff_pow_eq_one.2 ⟨m, by omega, h⟩),
      ?_, nos⟩
    rintro ⟨C, hC⟩
    have e : Zm ⧸ mZ m ≃* C := hC.symm.QuotientMulEquiv
    have : Finite C := Finite.of_equiv _ e.toEquiv
    obtain ⟨c, hc⟩ : ∃ c : C, c ≠ 1 := by
      have : Nontrivial C := e.symm.toEquiv.nontrivial
      exact exists_ne 1
    exact hc (Subtype.ext (Zm_tf _ (C.subtype.isOfFinOrder (isOfFinOrder_of_finite c))))
  refine ⟨main, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨hi, hc, -, ht, nc, -⟩ := main 2 le_rfl
    exact nc (h Zm (mZ 2) 2 hi hc ht)
  · intro G Q _ _ _ _ tf f _
    exact torsion_free_no_section tf f
  · intro G _ _ N _ m hm h
    exact finite_coprime_split N m hm h
  · intro k hk n hn c
    have := Zm_tf _ (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, c⟩)
    have k0 : k = 0 := Multiplicative.ofAdd.injective this
    rw [k0] at hk
    exact absurd hk (by decide)
  · intro n hn c
    have := Zm_tf _ (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, c⟩)
    exact absurd (Multiplicative.ofAdd.injective this) (by norm_num)

/-! ### Index `p²` -/

def SS : Finset D4 := {1, s}
def S2 : Subgroup D4 := sub SS (by decide) (by decide) (by decide)
abbrev A4 := alternatingGroup (Fin 4)

lemma card_S2 : Nat.card S2 = 2 := (card_sub _ _ _ _).trans (by decide)
lemma card_D4 : Nat.card D4 = 8 := by rw [Nat.card_eq_fintype_card]; decide
lemma card_A4 : Nat.card A4 = 12 := by rw [Nat.card_eq_fintype_card]; decide
lemma S2_not_normal : ¬ S2.Normal := by
  intro h
  have := h.conj_mem s (show s ∈ SS by decide) r
  exact absurd (show _ ∈ SS from this) (by decide)

lemma A4_three : ∀ c : A4, c ^ 3 = 1 → c ≠ 1 →
    ∃ g : A4, g * c * g⁻¹ ≠ 1 ∧ g * c * g⁻¹ ≠ c ∧ g * c * g⁻¹ ≠ c ^ 2 := by decide

lemma A4_four : ∀ c : A4, c ^ 3 = 1 → c ≠ 1 →
    (Finset.univ.image (fun g : A4 => ({1, g * c * g⁻¹, g * c ^ 2 * g⁻¹} : Finset A4))).card = 4 := by
  decide

lemma A4_exists : ∃ c : A4, orderOf c = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact exists_prime_orderOf_dvd_card' 3 (by rw [card_A4]; norm_num)

lemma A4_sub3 (H : Subgroup A4) (hH : Nat.card H = 3) :
    ∃ c : A4, c ^ 3 = 1 ∧ c ≠ 1 ∧ H = zpowers c ∧ (H : Set A4) = {1, c, c ^ 2} := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 (by rw [hH])
  have o : orderOf (x : A4) = 3 := by rw [Subgroup.orderOf_coe, hx]
  have c3 : (x : A4) ^ 3 = 1 := o ▸ pow_orderOf_eq_one _
  have c1 : (x : A4) ≠ 1 := fun c => by rw [c, orderOf_one] at o; omega
  have e : zpowers (x : A4) = H :=
    eq_of_le_of_card_ge (zpowers_le.2 x.2) (by rw [Nat.card_zpowers, o, hH])
  refine ⟨x, c3, c1, e.symm, ?_⟩
  suffices (zpowers (x : A4) : Set A4) = {1, (x : A4), (x : A4) ^ 2} from
    (congrArg (fun K : Subgroup A4 => (K : Set A4)) e).symm.trans this
  ext y
  rw [SetLike.mem_coe, ← (isOfFinOrder_of_finite (x : A4)).mem_powers_iff_mem_zpowers]
  constructor
  · rintro ⟨n, rfl⟩
    show (x : A4) ^ n ∈ _
    have h' := pow_mod_orderOf (x : A4) n
    rw [o] at h'
    rw [← h']
    have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases this with h | h | h <;> rw [h] <;> simp
  · rintro (rfl | rfl | rfl)
    exacts [one_mem _, Submonoid.mem_powers _, ⟨2, rfl⟩]

lemma A4_props (H : Subgroup A4) (hH : Nat.card H = 3) :
    H.index = 4 ∧ ¬ H.Normal ∧ H.normalCore = ⊥ := by
  obtain ⟨c, c3, c1, e, es⟩ := A4_sub3 H hH
  have hi : H.index = 4 := by
    have := H.card_mul_index; rw [hH, card_A4] at this; omega
  have nn : ¬ H.Normal := by
    intro h
    obtain ⟨g, g1, g2, g3⟩ := A4_three c c3 c1
    have : g * c * g⁻¹ ∈ (H : Set A4) := h.conj_mem c (e ▸ mem_zpowers c) g
    rw [es] at this
    rcases this with h | h | h
    exacts [g1 h, g2 h, g3 h]
  refine ⟨hi, nn, ?_⟩
  have le := H.normalCore_le
  have d := card_dvd_of_le le
  rw [hH] at d
  rcases (Nat.dvd_prime Nat.prime_three).1 d with h | h
  · exact Subgroup.card_eq_one.1 h
  · have : H.normalCore = H := eq_of_le_of_card_ge le (by rw [h, hH])
    exact absurd (this ▸ H.normalCore_normal) nn

lemma pow_three_dvd_factorial (p : ℕ) (hp : p.Prime) : p ^ 3 ∣ (p ^ 2).factorial := by
  have := Fact.mk hp
  have h1 : (p * p).factorial.factorization p = p.factorial.factorization p + p :=
    Nat.factorization_factorial_mul hp
  have h2 : 1 ≤ p.factorial.factorization p :=
    hp.factorization_pos_of_dvd (Nat.factorial_ne_zero _) (Nat.dvd_factorial hp.pos le_rfl)
  rw [pow_two]
  refine (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).2 ?_
  have := hp.two_le
  omega

lemma small_psq {G : Type*} [Group G] [Finite G] (hG : Nat.card G < 8) (p : ℕ)
    (hp : p = (Nat.card G).minFac) (h : p ^ 2 ∣ Nat.card G) :
    p = 1 ∨ Nat.card G = 4 := by
  have pos : 0 < Nat.card G := Nat.card_pos
  generalize Nat.card G = n at *
  subst hp
  interval_cases n <;> revert h <;> norm_num [Nat.minFac_eq]

lemma comm4 {G : Type*} [Group G] (h : Nat.card G = 4) : ∀ a b : G, a * b = b * a := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  exact comm_small (by omega)

lemma Q8_conj : ∀ g h : QuaternionGroup 2, g * h * g⁻¹ = h ∨ g * h * g⁻¹ = h⁻¹ := by decide

/-- Atom `tech.use-the-smallest-prime-divisor.false-index-p-squared.witness`. -/
theorem index_p_squared_witness :
    -- the witness in `D₄`
    Nat.card D4 = 8 ∧ (Nat.card D4).minFac = 2 ∧ (S2 : Set D4) = {1, s} ∧ S2.index = 2 ^ 2 ∧
    r * s * r⁻¹ = r ^ 2 * s ∧ r ^ 2 * s ≠ s ∧ ¬ S2.Normal ∧
    -- hence the claim is false
    (¬ ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
      H.index = (Nat.card G).minFac ^ 2 → H.Normal) ∧
    -- no group of order below 8 is a witness
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 8 → ∀ H : Subgroup G,
      H.index = (Nat.card G).minFac ^ 2 → H.Normal) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 4 → ∀ a b : G, a * b = b * a) ∧
    -- the two non-abelian groups of order 8
    (∀ (G : Type*) [Group G], Nat.card G = 8 → (¬ ∀ a b : G, a * b = b * a) →
      Nonempty (G ≃* D4) ∨ Nonempty (G ≃* QuaternionGroup 2)) ∧
    (¬ ∀ a b : D4, a * b = b * a) ∧
    (¬ ∀ a b : QuaternionGroup 2, a * b = b * a) ∧
    (∀ H : Subgroup (QuaternionGroup 2), H.Normal) ∧
    -- the second witness, in `A₄`
    Nat.card A4 = 12 ∧ (Nat.card A4).minFac = 2 ∧ (∃ H : Subgroup A4, Nat.card H = 3) ∧
    (∀ H : Subgroup A4, Nat.card H = 3 → H.index = 2 ^ 2 ∧ ¬ H.Normal ∧ H.normalCore = ⊥) ∧
    (∀ c : A4, c ^ 3 = 1 → c ≠ 1 →
      (Finset.univ.image (fun g : A4 => ({1, g * c * g⁻¹, g * c ^ 2 * g⁻¹} : Finset A4))).card = 4) ∧
    -- the step that breaks
    (∀ p : ℕ, p.Prime → p ^ 3 ∣ (p ^ 2).factorial) ∧
    (∀ p q : ℕ, q.Prime → p < q → q < p ^ 2 → q ∣ (p ^ 2).factorial) ∧
    Nat.gcd 8 (Nat.factorial 4) = 8 ∧ Nat.gcd 12 (Nat.factorial 4) = 12 ∧
    S2.normalCore = ⊥ ∧ Nat.card (D4 ⧸ S2.normalCore) = 8 ∧
    (∀ H : Subgroup A4, Nat.card H = 3 → Nat.card (A4 ⧸ H.normalCore) = 12) ∧
    (∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G),
      Nat.card (G ⧸ H.normalCore) ∣ Nat.gcd (Nat.card G) H.index.factorial) := by
  have m8 : (Nat.card D4).minFac = 2 := by rw [card_D4]; norm_num
  have i4 : S2.index = 2 ^ 2 := by
    have := S2.card_mul_index; rw [card_S2, card_D4] at this; omega
  have small : ∀ (G : Type _) [Group G] [Finite G], Nat.card G < 8 → ∀ H : Subgroup G,
      H.index = (Nat.card G).minFac ^ 2 → H.Normal := by
    intro G _ _ hG H hi
    have d : (Nat.card G).minFac ^ 2 ∣ Nat.card G := hi ▸ H.index_dvd_card
    rcases small_psq hG _ rfl d with h | h
    · have : H = ⊤ := index_eq_one.1 (by rw [hi, h, one_pow])
      rw [this]; infer_instance
    · have e : (Nat.card G).minFac = 2 := by rw [h]; norm_num
      have := H.card_mul_index
      rw [hi, e, h] at this
      have : H = ⊥ := Subgroup.card_eq_one.1 (by omega)
      rw [this]; infer_instance
  have core : S2.normalCore = ⊥ := by
    have le := S2.normalCore_le
    have d := card_dvd_of_le le
    rw [card_S2] at d
    rcases (Nat.dvd_prime Nat.prime_two).1 d with h | h
    · exact Subgroup.card_eq_one.1 h
    · have : S2.normalCore = S2 := eq_of_le_of_card_ge le (by rw [h, card_S2])
      exact absurd (this ▸ S2.normalCore_normal) S2_not_normal
  have qbot : ∀ (G : Type) [Group G] (K : Subgroup G) [K.Normal], K = ⊥ →
      Nat.card (G ⧸ K) = Nat.card G := by
    intro G _ K _ h
    have := K.card_mul_index
    rw [Subgroup.card_eq_one.2 h, one_mul] at this
    exact this
  refine ⟨card_D4, m8, ?_, i4, by decide, by decide, S2_not_normal, ?_, small,
    fun G _ h => comm4 h, ?_, by decide, by decide, ?_, card_A4, by rw [card_A4]; norm_num, ?_, ?_,
    A4_four, pow_three_dvd_factorial, ?_, by decide, by decide, core,
    (qbot D4 _ core).trans card_D4, ?_, fun G _ _ H => ?_⟩
  · show ((SS : Finset D4) : Set D4) = _
    simp [SS]
  · intro h
    exact S2_not_normal (h D4 S2 (by rw [m8]; exact i4))
  · intro G _ h nc
    obtain ⟨⟨a, ha⟩, hn⟩ := Astra.ClassificationOrder1.Central.certificate h nc
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨-, -, c4, -, -, h'⟩ := hn a ha
    rcases h' with h' | h'
    · exact .inl h'.1
    · exact .inr h'.1
  · intro H
    refine ⟨fun h hh g => ?_⟩
    rcases Q8_conj g h with c | c <;> rw [c]
    exacts [hh, inv_mem hh]
  · obtain ⟨c, hc⟩ := A4_exists
    exact ⟨zpowers c, by rw [Nat.card_zpowers, hc]⟩
  · intro H hH
    exact A4_props H hH
  · intro p q hq _ h
    exact Nat.dvd_factorial hq.pos h.le
  · intro H hH
    exact (qbot A4 _ (A4_props H hH).2.2).trans card_A4
  · refine Nat.dvd_gcd (Subgroup.index_dvd_card _) ?_
    show H.normalCore.index ∣ _
    rw [normalCore_eq_ker, index_ker]
    have := card_subgroup_dvd_card (MulAction.toPermHom G (G ⧸ H)).range
    rwa [Nat.card_perm] at this

/-! ### A normal subgroup of order `p²` -/

def rotsub : Subgroup D4 := zpowers r

abbrev C9 := Multiplicative (ZMod 9)
abbrev C3 := Multiplicative (ZMod 3)

def times4 : MulAut C9 where
  toFun x := Multiplicative.ofAdd (4 * x.toAdd)
  invFun x := Multiplicative.ofAdd (7 * x.toAdd)
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide
  map_mul' := by decide

lemma times4_cube : times4 ^ 3 = 1 := by
  refine MulEquiv.ext fun x => ?_
  revert x; decide

def φ27 : C3 →* MulAut C9 where
  toFun k := times4 ^ k.toAdd.val
  map_one' := rfl
  map_mul' a b := by
    have h : (a * b).toAdd.val = (a.toAdd.val + b.toAdd.val) % 3 := ZMod.val_add _ _
    rw [h, ← pow_add]
    exact (pow_eq_pow_mod _ times4_cube).symm

abbrev G27 := C9 ⋊[φ27] C3

def V : Subgroup A4 where
  carrier := {g | g ^ 2 = 1}
  one_mem' := one_pow 2
  mul_mem' {a b} ha hb := by
    have h : ∀ a b : A4, a ^ 2 = 1 → b ^ 2 = 1 → (a * b) ^ 2 = 1 := by decide
    exact h a b ha hb
  inv_mem' {a} ha := by
    show a⁻¹ ^ 2 = 1
    rw [inv_pow, show a ^ 2 = 1 from ha, inv_one]

instance : DecidablePred (· ∈ V) := fun g => inferInstanceAs (Decidable (g ^ 2 = 1))

instance V_normal : V.Normal := ⟨fun n hn g => by
  show (g * n * g⁻¹) ^ 2 = 1
  rw [conj_pow, show n ^ 2 = 1 from hn, mul_one, mul_inv_cancel]⟩

lemma card_V : Nat.card V = 4 := by rw [Nat.card_eq_fintype_card]; decide

lemma V_cent : ∀ g : A4, (∀ v : A4, v ^ 2 = 1 → g * v * g⁻¹ = v) ↔ g ^ 2 = 1 := by decide

lemma card_aut_cyclic (p : ℕ) (hp : p.Prime) (N : Type*) [Group N] [IsCyclic N]
    (h : Nat.card N = p ^ 2) : Nat.card (MulAut N) = p * (p - 1) := by
  have : NeZero (Nat.card N) := ⟨by rw [h]; exact pow_ne_zero _ hp.ne_zero⟩
  rw [Nat.card_congr (IsCyclic.mulAutMulEquiv N).toEquiv, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, h, Nat.totient_prime_pow hp two_pos]
  simp

/-- Atom `tech.use-the-smallest-prime-divisor.false-normal-of-order-p-squared-central.witness`. -/
theorem normal_p_squared_witness :
    -- the witness in `D₄`
    (Nat.card D4).minFac = 2 ∧ Nat.card rotsub = 2 ^ 2 ∧ rotsub.Normal ∧ s * r * s⁻¹ = r⁻¹ ∧
    r⁻¹ ≠ r ∧ ¬ rotsub ≤ center D4 ∧
    -- hence the claim is false
    (¬ ∀ (G : Type) [Group G] [Finite G] (N : Subgroup G), N.Normal →
      Nat.card N = (Nat.card G).minFac ^ 2 → N ≤ center G) ∧
    -- no group of order below 8 is a witness
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 8 → ∀ N : Subgroup G, N.Normal →
      Nat.card N = (Nat.card G).minFac ^ 2 → N ≤ center G) ∧
    -- `Q₈` with `⟨i⟩`
    (Nat.card (QuaternionGroup 2) = 8 ∧
      Nat.card (zpowers (QuaternionGroup.a 1 : QuaternionGroup 2)) = 4 ∧
      (zpowers (QuaternionGroup.a 1 : QuaternionGroup 2)).Normal ∧
      ¬ zpowers (QuaternionGroup.a 1 : QuaternionGroup 2) ≤ center (QuaternionGroup 2)) ∧
    -- `p` odd, order 27
    (Nat.card G27 = 27 ∧ (Nat.card G27).minFac = 3 ∧
      (SemidirectProduct.inl (φ := φ27)).range.Normal ∧
      Nat.card (SemidirectProduct.inl (φ := φ27)).range = 3 ^ 2 ∧
      (SemidirectProduct.inr (Multiplicative.ofAdd 1) *
          SemidirectProduct.inl (Multiplicative.ofAdd 1) *
          (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ : G27) =
        SemidirectProduct.inl (Multiplicative.ofAdd 4) ∧
      ¬ (SemidirectProduct.inl (φ := φ27)).range ≤ center G27) ∧
    -- a non-cyclic subgroup, `V₄` in `A₄`
    (Nat.card V = 2 ^ 2 ∧ V.Normal ∧ ¬ IsCyclic V ∧ ¬ V ≤ center A4) ∧
    -- the step that breaks
    (∀ p : ℕ, p.Prime → ∀ (N : Type) [Group N] [IsCyclic N], Nat.card N = p ^ 2 →
      Nat.card (MulAut N) = p * (p - 1)) ∧
    (∃ _ : rotsub.Normal, (MulAut.conjNormal (H := rotsub) (G := D4)).range = ⊤ ∧
      Nat.card (MulAut.conjNormal (H := rotsub) (G := D4)).range = 2) ∧
    Nat.card (MulAut V) = 6 ∧ Nat.card (MulAut.conjNormal (H := V) (G := A4)).range = 3 := by
  have or4 : orderOf r = 4 := DihedralGroup.orderOf_r_one
  have crot : Nat.card rotsub = 4 := by rw [rotsub, Nat.card_zpowers, or4]
  have nrot : rotsub.Normal := by
    refine normal_of_index_eq_two ?_
    have := rotsub.card_mul_index; rw [crot, card_D4] at this; omega
  have m8 : (Nat.card D4).minFac = 2 := by rw [card_D4]; norm_num
  have srs : s * r * s⁻¹ = r⁻¹ := by decide
  have rne : r⁻¹ ≠ r := by decide
  have nc : ¬ rotsub ≤ center D4 := by
    intro h
    have := mem_center_iff.1 (h (mem_zpowers r)) s
    exact absurd this (by decide)
  have small : ∀ (G : Type _) [Group G] [Finite G], Nat.card G < 8 → ∀ N : Subgroup G, N.Normal →
      Nat.card N = (Nat.card G).minFac ^ 2 → N ≤ center G := by
    intro G _ _ hG N _ hN
    have d : (Nat.card G).minFac ^ 2 ∣ Nat.card G := hN ▸ card_subgroup_dvd_card N
    rcases small_psq hG _ rfl d with h | h
    · have : N = ⊥ := Subgroup.card_eq_one.1 (by rw [hN, h, one_pow])
      rw [this]; exact bot_le
    · intro x _
      exact mem_center_iff.2 fun g => comm4 h g x
  have q8 : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have qi : Nat.card (zpowers (QuaternionGroup.a 1 : QuaternionGroup 2)) = 4 := by
    rw [Nat.card_zpowers, QuaternionGroup.orderOf_a_one]
  have qn : (zpowers (QuaternionGroup.a 1 : QuaternionGroup 2)).Normal := by
    refine normal_of_index_eq_two ?_
    have := (zpowers (QuaternionGroup.a 1 : QuaternionGroup 2)).card_mul_index
    rw [qi, q8] at this; omega
  have qc : ¬ zpowers (QuaternionGroup.a 1 : QuaternionGroup 2) ≤ center (QuaternionGroup 2) := by
    intro h
    have := mem_center_iff.1 (h (mem_zpowers _)) (QuaternionGroup.xa 0)
    exact absurd this (by decide)
  have c27 : Nat.card G27 = 27 := by
    rw [SemidirectProduct.card]; simp
  have cinl : Nat.card (SemidirectProduct.inl (φ := φ27)).range = 3 ^ 2 := by
    rw [← Nat.card_congr (MonoidHom.ofInjective (SemidirectProduct.inl_injective (φ := φ27))).toEquiv]
    simp
  have ninl : (SemidirectProduct.inl (φ := φ27)).range.Normal := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]; infer_instance
  have act : (SemidirectProduct.inr (Multiplicative.ofAdd 1) *
      SemidirectProduct.inl (Multiplicative.ofAdd 1) *
      (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ : G27) =
        SemidirectProduct.inl (Multiplicative.ofAdd 4) := by
    rw [← map_inv, ← SemidirectProduct.inl_aut]
    exact congrArg _ (by decide : φ27 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd 4)
  have cnc : ¬ (SemidirectProduct.inl (φ := φ27)).range ≤ center G27 := by
    intro h
    have h1 := mem_center_iff.1 (h ⟨Multiplicative.ofAdd 1, rfl⟩)
      (SemidirectProduct.inr (Multiplicative.ofAdd 1))
    rw [← mul_inv_eq_iff_eq_mul, act] at h1
    exact absurd (SemidirectProduct.inl_injective h1) (by decide)
  have vcyc : ¬ IsCyclic V := by
    intro h
    obtain ⟨g, hg⟩ := h.exists_ofOrder_eq_natCard
    have : g ^ 2 = 1 := Subtype.ext g.2
    have := orderOf_dvd_of_pow_eq_one this
    rw [hg, card_V] at this
    omega
  have vc : ¬ V ≤ center A4 := by
    intro h
    have key : ∃ v : A4, v ^ 2 = 1 ∧ ∃ g : A4, g * v ≠ v * g := by decide
    obtain ⟨v, hv, g, hg⟩ := key
    exact hg (mem_center_iff.1 (h hv) g)
  have img : (MulAut.conjNormal (H := rotsub) (G := D4)).range = ⊤ ∧
      Nat.card (MulAut.conjNormal (H := rotsub) (G := D4)).range = 2 := by
    have : IsCyclic rotsub := by unfold rotsub; infer_instance
    have ca : Nat.card (MulAut rotsub) = 2 := card_aut_cyclic 2 Nat.prime_two rotsub crot
    have ne : (MulAut.conjNormal (H := rotsub) (G := D4)).range ≠ ⊥ := by
      intro h
      have h1 : MulAut.conjNormal (H := rotsub) s = 1 := by
        rw [← mem_bot, ← h]; exact ⟨s, rfl⟩
      have h2 := congrArg Subtype.val (DFunLike.congr_fun h1 ⟨r, mem_zpowers r⟩)
      rw [MulAut.conjNormal_apply] at h2
      exact rne (srs.symm.trans h2)
    have : Finite (MulAut rotsub) := Nat.finite_of_card_ne_zero (by omega)
    have d := card_subgroup_dvd_card (MulAut.conjNormal (H := rotsub) (G := D4)).range
    rw [ca] at d
    rcases (Nat.dvd_prime Nat.prime_two).1 d with h | h
    · exact absurd (Subgroup.card_eq_one.1 h) ne
    · exact ⟨eq_top_of_card_eq _ (h.trans ca.symm), h⟩
  have av : Nat.card (MulAut V) = 6 := by
    have : IsKleinFour V := by
      refine ⟨card_V, ?_⟩
      have hd : Monoid.exponent V ∣ 2 :=
        Monoid.exponent_dvd_of_forall_pow_eq_one fun g => Subtype.ext g.2
      rcases (Nat.dvd_prime Nat.prime_two).1 hd with h | h
      · rw [Monoid.exp_eq_one_iff] at h
        have := card_V
        rw [Nat.card_of_subsingleton (1 : V)] at this
        omega
      · exact h
    obtain ⟨e⟩ := (GroupProofs.Homomorphisms.AutomorphismsOfTheFourGroup.aut_V₄_by_the_table
      (V := V)).2.2.2.1
    rw [Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
  have iv : Nat.card (MulAut.conjNormal (H := V) (G := A4)).range = 3 := by
    have k : (MulAut.conjNormal (H := V) (G := A4)).ker = V := by
      ext g
      rw [MonoidHom.mem_ker]
      refine Iff.trans ?_ (V_cent g)
      constructor
      · intro h v hv
        have := congrArg Subtype.val (DFunLike.congr_fun h ⟨v, hv⟩)
        simpa [MulAut.conjNormal_apply] using this
      · intro h
        refine MulEquiv.ext fun v => Subtype.ext ?_
        rw [MulAut.conjNormal_apply]
        exact h v v.2
    have := (MulAut.conjNormal (H := V) (G := A4)).ker.index_eq_card
    rw [index_ker] at this
    have m := V.card_mul_index
    rw [card_V, card_A4] at m
    have e : (MulAut.conjNormal (H := V) (G := A4)).ker.index = V.index := by rw [k]
    rw [index_ker] at e
    omega
  refine ⟨m8, crot, nrot, srs, rne, nc, ?_, small, ⟨q8, qi, qn, qc⟩,
    ⟨c27, by rw [c27]; norm_num [Nat.minFac_eq], ninl, cinl, act, cnc⟩,
    ⟨card_V, V_normal, vcyc, vc⟩, fun p hp N _ _ h => card_aut_cyclic p hp N h, ⟨nrot, img⟩, av, iv⟩
  intro h
  exact nc (h D4 rotsub nrot (by rw [crot, m8]; rfl))

/-! ### Abelianisation -/

lemma A4_comm : ∀ g : S4, Perm.sign g = 1 → ∃ a b : S4, a * b * a⁻¹ * b⁻¹ = g := by decide

lemma commutator_S4 : _root_.commutator S4 = alternatingGroup (Fin 4) := by
  refine le_antisymm ?_ ?_
  · have := Abelianization.commutator_subset_ker (Perm.sign : S4 →* ℤˣ)
    exact this
  · intro g hg
    obtain ⟨a, b, rfl⟩ := A4_comm g hg
    exact commutator_mem_commutator (mem_top a) (mem_top b)

/-- Homomorphisms from a cyclic group of order `n` are the elements killed by `n`. -/
def homZMod (n : ℕ) [NeZero n] (M : Type*) [CommMonoid M] :
    (Multiplicative (ZMod n) →* M) ≃ {x : M // x ^ n = 1} where
  toFun f := ⟨f (Multiplicative.ofAdd 1), by
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero, map_one]⟩
  invFun x :=
    { toFun := fun k => x.1 ^ k.toAdd.val
      map_one' := by simp
      map_mul' := fun a b => by
        rw [toAdd_mul, ZMod.val_add, ← pow_add]
        exact (pow_eq_pow_mod _ x.2).symm }
  left_inv f := by
    refine MonoidHom.ext fun k => ?_
    show f (Multiplicative.ofAdd 1) ^ k.toAdd.val = f k
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  right_inv x := by
    refine Subtype.ext ?_
    show x.1 ^ (1 : ZMod n).val = x.1
    rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ x.2, pow_one]

lemma card_homZMod (n m k : ℕ) [NeZero n] [NeZero m]
    (h : (Finset.univ.filter (fun x : Multiplicative (ZMod m) => x ^ n = 1)).card = k) :
    Nat.card (Multiplicative (ZMod n) →* Multiplicative (ZMod m)) = k := by
  rw [Nat.card_congr (homZMod n _), Nat.card_eq_fintype_card, Fintype.card_subtype, h]

/-- Atom `x.tech.abelianise.01.solution`. -/
theorem abelianise_01 :
    _root_.commutator (S4 × Multiplicative (ZMod 9)) = (alternatingGroup (Fin 4)).prod ⊥ ∧
    Nonempty (Group.Abelianization (S4 × Multiplicative (ZMod 9)) ≃*
      C2 × Multiplicative (ZMod 9)) ∧
    Nat.card (S4 × Multiplicative (ZMod 9) →* Multiplicative (ZMod 12)) = 6 := by
  have hc : _root_.commutator (S4 × Multiplicative (ZMod 9)) = (alternatingGroup (Fin 4)).prod ⊥ := by
    rw [← commutator_S4]
    have h9 : ⁅(⊤ : Subgroup (Multiplicative (ZMod 9))), (⊤ : Subgroup (Multiplicative (ZMod 9)))⁆ = ⊥ := by
      rw [commutator_eq_bot_iff_le_centralizer]
      intro x _
      exact mem_centralizer_iff.2 fun y _ => mul_comm y x
    rw [_root_.commutator_def, _root_.commutator_def, ← top_prod_top, commutator_prod_prod, h9]
  obtain ⟨u⟩ : Nonempty (ℤˣ ≃* C2) :=
    ⟨mulEquivOfPrimeCardEq (p := 2) (by rw [Nat.card_eq_fintype_card]; rfl) (by simp)⟩
  let f : S4 × Multiplicative (ZMod 9) →* C2 × Multiplicative (ZMod 9) :=
    (u.toMonoidHom.comp Perm.sign).prodMap (MonoidHom.id _)
  have fs : Function.Surjective f := by
    rintro ⟨a, b⟩
    obtain ⟨g, hg⟩ := Perm.sign_surjective (Fin 4) (u.symm a)
    exact ⟨(g, b), Prod.ext (by simp [f, hg]) rfl⟩
  have fk : f.ker = _root_.commutator (S4 × Multiplicative (ZMod 9)) := by
    rw [hc]
    ext ⟨g, b⟩
    rw [MonoidHom.mem_ker, mem_prod, mem_bot, Perm.mem_alternatingGroup]
    simp [f, Prod.ext_iff]
  have ab : Group.Abelianization (S4 × Multiplicative (ZMod 9)) ≃* C2 × Multiplicative (ZMod 9) :=
    (QuotientGroup.quotientMulEquivOfEq fk.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f fs)
  refine ⟨hc, ⟨ab⟩, ?_⟩
  have e1 : (S4 × Multiplicative (ZMod 9) →* Multiplicative (ZMod 12)) ≃
      (C2 × Multiplicative (ZMod 9) →* Multiplicative (ZMod 12)) :=
    Group.Abelianization.lift.trans
      { toFun := fun g => g.comp ab.symm.toMonoidHom
        invFun := fun g => g.comp ab.toMonoidHom
        left_inv := fun g => MonoidHom.ext fun x => by simp
        right_inv := fun g => MonoidHom.ext fun x => by simp }
  have e2 : (C2 × Multiplicative (ZMod 9) →* Multiplicative (ZMod 12)) ≃
      (C2 →* Multiplicative (ZMod 12)) × (Multiplicative (ZMod 9) →* Multiplicative (ZMod 12)) :=
    { toFun := fun f => (f.comp (MonoidHom.inl _ _), f.comp (MonoidHom.inr _ _))
      invFun := fun p => p.1.coprod p.2
      left_inv := fun f => MonoidHom.coprod_unique f
      right_inv := fun p => Prod.ext (MonoidHom.coprod_comp_inl _ _) (MonoidHom.coprod_comp_inr _ _) }
  rw [Nat.card_congr (e1.trans e2), Nat.card_prod,
    card_homZMod 2 12 2 (by decide), card_homZMod 9 12 3 (by decide)]

/-- Atom `x.tech.abelianise.02.solution`. -/
theorem abelianise_02 :
    (∀ n : ℕ, 2 ≤ n → ∀ H : Subgroup (Perm (Fin n)), Odd (Nat.card H) →
      ∀ g ∈ H, Perm.sign g = 1) ∧
    Nat.card (zpowers (swap 0 1 : Perm (Fin 2))) = 2 ∧
    Perm.sign (swap 0 1 : Perm (Fin 2)) = -1 := by
  refine ⟨fun n _ H hH g hg => ?_, ?_, by decide⟩
  · let f : H →* ℤˣ := Perm.sign.comp H.subtype
    have d1 : Nat.card f.range ∣ Nat.card H := by
      rw [← index_ker]; exact f.ker.index_dvd_card
    have d2 : Nat.card f.range ∣ 2 := by
      have := card_subgroup_dvd_card f.range
      rwa [show Nat.card ℤˣ = 2 by rw [Nat.card_eq_fintype_card]; rfl] at this
    have one : Nat.card f.range = 1 := by
      rcases (Nat.dvd_prime Nat.prime_two).1 d2 with h | h
      · exact h
      · rw [h] at d1
        exact absurd (even_iff_two_dvd.2 d1) (Nat.not_even_iff_odd.2 hH)
    have : f ⟨g, hg⟩ ∈ f.range := ⟨_, rfl⟩
    rw [Subgroup.card_eq_one.1 one, mem_bot] at this
    exact this
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)

def c4 : S4 := finRotate 4
def t13 : S4 := swap 0 2
def c4' : S4 := swap 0 1 * c4 * (swap 0 1)⁻¹
def t23 : S4 := swap 1 2

def sqHom : D4 →* S4 where
  toFun x := match x with
    | .r i => c4 ^ i.val
    | .sr i => t13 * c4 ^ i.val
  map_one' := by decide
  map_mul' := by decide

lemma sqHom_inj : Function.Injective sqHom := by unfold Function.Injective; decide

lemma sq_closure : closure ({c4, t13} : Set S4) = sqHom.range := by
  refine le_antisymm ?_ ?_
  · rw [closure_le]
    rintro x (rfl | rfl)
    · exact ⟨DihedralGroup.r 1, by decide⟩
    · exact ⟨DihedralGroup.sr 0, by decide⟩
  · rintro _ ⟨x, rfl⟩
    have h1 : c4 ∈ closure ({c4, t13} : Set S4) := subset_closure (Or.inl rfl)
    have h2 : t13 ∈ closure ({c4, t13} : Set S4) := subset_closure (Or.inr rfl)
    cases x with
    | r i => exact pow_mem h1 _
    | sr i => exact mul_mem h2 (pow_mem h1 _)

lemma t23_not : ∀ x : D4, sqHom x ≠ t23 := by decide

lemma card_alt4 : Nat.card (alternatingGroup (Fin 4)) = 12 := card_A4

/-- Atom `x.tech.abelianise.03.solution`. -/
theorem abelianise_03 :
    -- steps 1, 3 and 5 are true
    (∀ H : Subgroup S4, H.index = 3 → Nat.card H = 8) ∧
    (∀ H : Subgroup S4, H.index = 3 → Nat.card (S4 ⧸ H) = 3) ∧
    (∀ (Q : Type*) [Group Q], Nat.card Q = 3 → IsCyclic Q ∧ ∀ a b : Q, a * b = b * a) ∧
    _root_.commutator S4 = alternatingGroup (Fin 4) ∧
    Nat.card (alternatingGroup (Fin 4)) = 12 ∧ (8 : ℕ) < 12 ∧
    -- step 4 follows from step 2
    (∀ (H : Subgroup S4) [H.Normal], H.index = 3 → alternatingGroup (Fin 4) ≤ H) ∧
    -- step 2 is wrong: the rule needs `H` normal
    (∀ H : Subgroup S4,
      (∃ m : S4 ⧸ H → S4 ⧸ H → S4 ⧸ H, ∀ x y : S4,
        m (QuotientGroup.mk x) (QuotientGroup.mk y) = QuotientGroup.mk (x * y)) → H.Normal) ∧
    (∀ H : Subgroup S4, H.index = 3 → ¬ H.Normal) ∧
    -- a subgroup of order 8, the symmetries of a square
    (closure ({c4, t13} : Set S4) = sqHom.range ∧ Function.Injective sqHom ∧
      Nat.card (closure ({c4, t13} : Set S4)) = 8 ∧ (closure ({c4, t13} : Set S4)).index = 3 ∧
      ¬ (closure ({c4, t13} : Set S4)).Normal ∧
      (closure ({c4, t13} : Set S4)).map (MulAut.conj (swap 0 1)).toMonoidHom =
        closure ({c4', t23} : Set S4) ∧
      -- `c4'` is the cycle `(2 1 3 4)`, written on `0..3`
      (c4' 1 = 0 ∧ c4' 0 = 2 ∧ c4' 2 = 3 ∧ c4' 3 = 1) ∧
      t23 ∈ closure ({c4', t23} : Set S4) ∧ t23 ∉ closure ({c4, t13} : Set S4)) := by
  have c8 : ∀ H : Subgroup S4, H.index = 3 → Nat.card H = 8 := by
    intro H h
    have := H.card_mul_index; rw [h, card_S4] at this; omega
  have c3 : ∀ (Q : Type _) [Group Q], Nat.card Q = 3 → IsCyclic Q ∧ ∀ a b : Q, a * b = b * a := by
    intro Q _ h
    have : Finite Q := Nat.finite_of_card_ne_zero (by omega)
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact ⟨isCyclic_of_prime_card h, comm_small (by omega)⟩
  have step4 : ∀ (H : Subgroup S4) [H.Normal], H.index = 3 → alternatingGroup (Fin 4) ≤ H := by
    intro H _ h
    have q : Nat.card (S4 ⧸ H) = 3 := h
    have : Finite (S4 ⧸ H) := Nat.finite_of_card_ne_zero (by omega)
    have com : ∀ a b : S4 ⧸ H, a * b = b * a := comm_small (by omega)
    rw [← commutator_S4, _root_.commutator_def, commutator_le]
    intro a _ b _
    rw [← QuotientGroup.eq_one_iff]
    show (QuotientGroup.mk' H) (Bracket.bracket a b) = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact com _ _
  have notn : ∀ H : Subgroup S4, H.index = 3 → ¬ H.Normal := by
    intro H h hn
    have := card_le_of_le (step4 H h)
    rw [card_alt4, c8 H h] at this
    omega
  have inj := sqHom_inj
  have cl := sq_closure
  have card8 : Nat.card (closure ({c4, t13} : Set S4)) = 8 := by
    rw [cl, ← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv]
    exact card_D4
  have i3 : (closure ({c4, t13} : Set S4)).index = 3 := by
    have := (closure ({c4, t13} : Set S4)).card_mul_index
    rw [card8, card_S4] at this; omega
  have m : (closure ({c4, t13} : Set S4)).map (MulAut.conj (swap 0 1)).toMonoidHom =
      closure ({c4', t23} : Set S4) := by
    rw [MonoidHom.map_closure, Set.image_pair]
    have : (MulAut.conj (swap (0 : Fin 4) 1)).toMonoidHom t13 = t23 := by decide
    rw [this]; rfl
  have no : t23 ∉ closure ({c4, t13} : Set S4) := by
    rw [cl]; rintro ⟨x, hx⟩; exact t23_not x hx
  refine ⟨c8, fun H h => h, c3, commutator_S4, card_alt4, by norm_num, step4, ?_, notn,
    cl, inj, card8, i3, notn _ i3, m, by decide, subset_closure (Or.inr rfl), no⟩
  rintro H ⟨mu, hm⟩
  refine ⟨fun n hn g => ?_⟩
  have h1 : (QuotientGroup.mk n : S4 ⧸ H) = QuotientGroup.mk 1 := by
    rw [QuotientGroup.eq]; simpa using inv_mem hn
  have h2 : (QuotientGroup.mk (n * g⁻¹) : S4 ⧸ H) = QuotientGroup.mk (1 * g⁻¹) := by
    rw [← hm, ← hm, h1]
  rw [QuotientGroup.eq] at h2
  have := inv_mem h2
  have e : ((n * g⁻¹)⁻¹ * (1 * g⁻¹))⁻¹ = g * n * g⁻¹ := by group
  rwa [e] at this

end Arche.Lessons.Sol.L8.B42
