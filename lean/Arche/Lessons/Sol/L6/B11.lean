import Mathlib
import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Sheet
import Arche.Lessons.Catalogue.Sylow.SharedS03

/-!
Witnesses of false claims about nilpotent groups (lane 6, batch B11).
The commutator is `[x, y] = x⁻¹ y⁻¹ x y` and the conjugate is `x^y = y⁻¹ x y`, as in the atoms.
Permutations of `{1, ..., n}` are read on `Fin n`, the point `i` being `i - 1`.
-/

namespace Arche.Lessons.Sol.L6.B11

open Equiv Subgroup
open scoped commutatorElement

set_option maxRecDepth 4000

/-- The commutator `x⁻¹ y⁻¹ x y`. -/
def cm {G : Type*} [Group G] (x y : G) : G := x⁻¹ * y⁻¹ * x * y

/-- The conjugate `x^y = y⁻¹ x y`. -/
def cj {G : Type*} [Group G] (x y : G) : G := y⁻¹ * x * y

/-- The product `[x,y,z][y,z,x][z,x,y]`. -/
def jac {G : Type*} [Group G] (x y z : G) : G :=
  cm (cm x y) z * cm (cm y z) x * cm (cm z x) y

/-- The product with the conjugations kept and the inverses dropped. -/
def jacConj {G : Type*} [Group G] (x y z : G) : G :=
  cj (cm (cm x y) z) y * cj (cm (cm y z) x) z * cj (cm (cm z x) y) x

/-! ### Small groups -/

/-- `1`, a prime or the square of a prime: groups of these orders are abelian. -/
def Small (n : ℕ) : Prop := n = 1 ∨ ∃ p, p.Prime ∧ (n = p ∨ n = p ^ 2)

lemma comm_of_small {G : Type*} [Group G] (h : Small (Nat.card G)) (a b : G) :
    a * b = b * a := by
  rcases h with h | ⟨p, hp, h | h⟩
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 h).1
    exact Subsingleton.elim _ _
  · have := Fact.mk hp
    have := isCyclic_of_prime_card h
    let _ := IsCyclic.commGroup (α := G)
    exact mul_comm a b
  · have := Fact.mk hp
    exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq h).is_comm.comm a b

lemma small1 : Small 1 := Or.inl rfl
lemma smallP {p : ℕ} (hp : p.Prime) : Small p := Or.inr ⟨p, hp, Or.inl rfl⟩
lemma smallS {p n : ℕ} (hp : p.Prime) (h : n = p ^ 2) : Small n := Or.inr ⟨p, hp, Or.inr h⟩

/-- The derived subgroup is abelian. -/
def Meta (G : Type*) [Group G] : Prop :=
  ∀ a ∈ _root_.commutator G, ∀ b ∈ _root_.commutator G, a * b = b * a

lemma meta_of {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hN : Small (Nat.card N)) (hQ : Small N.index) : Meta G := by
  have hc : _root_.commutator G ≤ N := by
    rw [_root_.commutator_def, commutator_le]
    intro a _ b _
    rw [← QuotientGroup.eq_one_iff]
    have h := comm_of_small (G := G ⧸ N) hQ (a : G ⧸ N) b
    change ((⁅a, b⁆ : G) : G ⧸ N) = 1
    simp only [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [h]; group
  intro a ha b hb
  exact congrArg Subtype.val (comm_of_small (G := N) hN ⟨a, hc ha⟩ ⟨b, hc hb⟩)

lemma central_of_order {G : Type*} [Group G] [Finite G] {p k : ℕ} [Fact p.Prime]
    (hG : Nat.card G = p ^ (k + 1)) :
    ∃ z ∈ center G, orderOf z = p := by
  have hp : IsPGroup p G := IsPGroup.of_card hG
  have : Nontrivial G := by
    rw [← Finite.one_lt_card_iff_nontrivial, hG]
    exact Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  have := hp.center_nontrivial
  obtain ⟨n, hn, h⟩ := (hp.to_subgroup (center G)).nontrivial_iff_card.1 this
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := center G) p
    (h ▸ dvd_pow_self p (by omega))
  exact ⟨z, z.2, by rw [orderOf_coe, hz]⟩

lemma normal_zpowers_central {G : Type*} [Group G] {z : G} (hz : z ∈ center G) :
    (zpowers z).Normal := by
  constructor
  intro x hx g
  have hxc : x ∈ center G := (zpowers_le.2 hz) hx
  rw [mem_center_iff.1 hxc g, mul_inv_cancel_right]
  exact hx

lemma meta_prime_sq_sq {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 16) : Meta G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨z, hz, hzo⟩ := central_of_order (p := 2) (k := 3) (G := G) (by rw [hG]; norm_num)
  have := normal_zpowers_central hz
  have hZ : Nat.card (zpowers z) = 2 := by rw [Nat.card_zpowers, hzo]
  have hQ : Nat.card (G ⧸ zpowers z) = 2 ^ 3 := by
    have := card_eq_card_quotient_mul_card_subgroup (zpowers z)
    rw [hG, hZ] at this
    omega
  obtain ⟨w, hw, hwo⟩ := central_of_order (p := 2) (k := 2) (G := G ⧸ zpowers z) hQ
  have := normal_zpowers_central hw
  let N := (zpowers w).comap (QuotientGroup.mk' (zpowers z))
  have : N.Normal := Subgroup.Normal.comap inferInstance _
  have hi : N.index = 4 := by
    have h1 : N.index = (zpowers w).index :=
      index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)
    have h2 := (zpowers w).card_mul_index
    rw [Nat.card_zpowers, hwo, hQ] at h2
    omega
  have hN : Nat.card N = 4 := by
    have := N.card_mul_index
    rw [hi, hG] at this
    omega
  exact meta_of N (smallS Nat.prime_two (by rw [hN]; norm_num))
    (smallS Nat.prime_two (by rw [hi]; norm_num))

lemma meta_abelian {G : Type*} [Group G] [Finite G] (h : Small (Nat.card G)) : Meta G :=
  fun a _ b _ => comm_of_small h a b

lemma meta_eight {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 8) : Meta G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨z, hz, hzo⟩ := central_of_order (p := 2) (k := 2) (G := G) (by rw [hG]; norm_num)
  have := normal_zpowers_central hz
  have hZ : Nat.card (zpowers z) = 2 := by rw [Nat.card_zpowers, hzo]
  have hi : (zpowers z).index = 4 := by
    have := (zpowers z).card_mul_index
    rw [hZ, hG] at this
    omega
  exact meta_of (zpowers z) (hZ ▸ smallP Nat.prime_two)
    (smallS Nat.prime_two (by rw [hi]; norm_num))

/-- A Sylow subgroup whose index is the smallest prime divisor of the order. -/
lemma meta_minFac {G : Type*} [Group G] [Finite G] (p m i : ℕ) [Fact p.Prime]
    (P : Sylow p G) (hP : Nat.card (P : Subgroup G) = m) (hG : Nat.card G = m * i)
    (hm : 0 < m) (hi : i = (Nat.card G).minFac) (sm : Small m) (si : Small i) : Meta G := by
  have h2 := (P : Subgroup G).card_mul_index
  rw [hP, hG] at h2
  have hidx : (P : Subgroup G).index = i := Nat.eq_of_mul_eq_mul_left hm h2
  have : (P : Subgroup G).Normal :=
    normal_of_index_eq_minFac_card (by rw [hidx, hi])
  exact meta_of (P : Subgroup G) (hP ▸ sm) (hidx ▸ si)

lemma meta_pq {G : Type*} [Group G] [Finite G] (p k i : ℕ) (hp : p.Prime)
    (hG : Nat.card G = p ^ k * i) (hpi : ¬ p ∣ i) (hi0 : i ≠ 0)
    (hi : i = (p ^ k * i).minFac) (sm : Small (p ^ k)) (si : Small i) : Meta G := by
  have := Fact.mk hp
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hP : Nat.card (P : Subgroup G) = p ^ k := by
    rw [P.card_eq_multiplicity, hG, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hi0,
      Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow_self hp,
      Nat.factorization_eq_zero_of_not_dvd hpi, add_zero]
  exact meta_minFac p (p ^ k) i P hP hG (pow_pos hp.pos k) (by rw [hG]; exact hi) sm si

lemma meta_p2q {G : Type*} [Group G] [Finite G] (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hG : Nat.card G = p ^ 2 * q) : Meta G := by
  have := Fact.mk hp
  have := Fact.mk hq
  have hpq : ¬ p ∣ q := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).1 h)
  have hqp : ¬ q ∣ p ^ 2 := fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h)).symm
  rcases Arche.Lessons.Catalogue.Sylow.SharedS03.order_p2q hp hq hne hG with h | h
  · obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.1 h).1
    have := P.normal_of_subsingleton
    have hP : Nat.card (P : Subgroup G) = p ^ 2 := by
      rw [P.card_eq_multiplicity, hG, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero,
        Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow_self hp,
        Nat.factorization_eq_zero_of_not_dvd hpq, add_zero]
    have hi : (P : Subgroup G).index = q := by
      have := (P : Subgroup G).card_mul_index
      rw [hP, hG] at this
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) this
    exact meta_of (P : Subgroup G) (smallS hp hP) (hi ▸ smallP hq)
  · obtain ⟨Q⟩ : Nonempty (Sylow q G) := inferInstance
    have : Subsingleton (Sylow q G) := (Nat.card_eq_one_iff_unique.1 h).1
    have := Q.normal_of_subsingleton
    have hQ : Nat.card (Q : Subgroup G) = q := by
      rw [Q.card_eq_multiplicity, hG, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero,
        Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_self hq,
        Nat.factorization_eq_zero_of_not_dvd hqp, zero_add, pow_one]
    have hi : (Q : Subgroup G).index = p ^ 2 := by
      have := (Q : Subgroup G).card_mul_index
      rw [hQ, hG, mul_comm (p ^ 2)] at this
      exact Nat.eq_of_mul_eq_mul_left hq.pos this
    exact meta_of (Q : Subgroup G) (by rw [hQ]; exact smallP hq) (smallS hp hi)

/-- Every group of order less than `24` has an abelian derived subgroup. -/
lemma meta_of_card_lt {G : Type*} [Group G] [Finite G] (h : Nat.card G < 24) : Meta G := by
  have h0 : 0 < Nat.card G := Nat.card_pos
  have P2 := Nat.prime_two
  have P3 := Nat.prime_three
  have P5 := Nat.prime_five
  have P7 : Nat.Prime 7 := by norm_num
  have P11 : Nat.Prime 11 := by norm_num
  have P13 : Nat.Prime 13 := by norm_num
  have P17 : Nat.Prime 17 := by norm_num
  have P19 : Nat.Prime 19 := by norm_num
  have P23 : Nat.Prime 23 := by norm_num
  obtain ⟨n, hn⟩ : ∃ n, Nat.card G = n := ⟨_, rfl⟩
  rw [hn] at h h0
  interval_cases n
  · exact meta_abelian (hn ▸ small1)
  · exact meta_abelian (hn ▸ smallP P2)
  · exact meta_abelian (hn ▸ smallP P3)
  · exact meta_abelian (smallS P2 (by rw [hn]; norm_num))
  · exact meta_abelian (hn ▸ smallP P5)
  · exact meta_pq 3 1 2 P3 (by rw [hn]; norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa using smallP P3) (smallP P2)
  · exact meta_abelian (hn ▸ smallP P7)
  · exact meta_eight hn
  · exact meta_abelian (smallS P3 (by rw [hn]; norm_num))
  · exact meta_pq 5 1 2 P5 (by rw [hn]; norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa using smallP P5) (smallP P2)
  · exact meta_abelian (hn ▸ smallP P11)
  · exact meta_p2q 2 3 P2 P3 (by norm_num) (by rw [hn]; norm_num)
  · exact meta_abelian (hn ▸ smallP P13)
  · exact meta_pq 7 1 2 P7 (by rw [hn]; norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa using smallP P7) (smallP P2)
  · exact meta_pq 5 1 3 P5 (by rw [hn]; norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa using smallP P5) (smallP P3)
  · exact meta_prime_sq_sq hn
  · exact meta_abelian (hn ▸ smallP P17)
  · exact meta_pq 3 2 2 P3 (by rw [hn]; norm_num) (by norm_num) (by norm_num) (by norm_num)
      (smallS P3 rfl) (smallP P2)
  · exact meta_abelian (hn ▸ smallP P19)
  · exact meta_p2q 2 5 P2 P5 (by norm_num) (by rw [hn]; norm_num)
  · exact meta_pq 7 1 3 P7 (by rw [hn]; norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa using smallP P7) (smallP P3)
  · exact meta_pq 11 1 2 P11 (by rw [hn]; norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa using smallP P11) (smallP P2)
  · exact meta_abelian (hn ▸ smallP P23)

lemma cm_mem {G : Type*} [Group G] (x y : G) : cm x y ∈ _root_.commutator G := by
  have : cm x y = ⁅x⁻¹, y⁻¹⁆ := by simp [cm, commutatorElement_def]
  rw [this, _root_.commutator_def]
  exact commutator_mem_commutator (mem_top _) (mem_top _)

lemma jac_of_meta {G : Type*} [Group G] (h : Meta G) (x y z : G) : jac x y z = 1 := by
  let _ : CommGroup (_root_.commutator G) :=
    { (inferInstance : Group (_root_.commutator G)) with
      mul_comm := fun a b => Subtype.ext (h a a.2 b b.2) }
  let a : _root_.commutator G := ⟨cm x y, cm_mem _ _⟩
  let b : _root_.commutator G := ⟨cm y z, cm_mem _ _⟩
  let c : _root_.commutator G := ⟨cm z x, cm_mem _ _⟩
  let A : _root_.commutator G := ⟨cm x (y * z), cm_mem _ _⟩
  let B : _root_.commutator G := ⟨cm y (z * x), cm_mem _ _⟩
  let C : _root_.commutator G := ⟨cm z (x * y), cm_mem _ _⟩
  have hABC : A * B * C = 1 := by
    have h1 : B * A * C = 1 := by
      apply Subtype.ext
      simp only [A, B, C, Subgroup.coe_mul, Subgroup.coe_one, cm]
      group
    rw [mul_comm A B]
    exact h1
  have e1 : jac x y z = ((a⁻¹ * (c * A) * (b⁻¹ * (a * B)) * (c⁻¹ * (b * C)) :
      _root_.commutator G) : G) := by
    simp only [a, b, c, A, B, C, Subgroup.coe_mul, Subgroup.coe_inv, jac, cm]
    group
  have e2 : a⁻¹ * (c * A) * (b⁻¹ * (a * B)) * (c⁻¹ * (b * C)) = A * B * C := by
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  rw [e1, e2, hABC, Subgroup.coe_one]

/-! ### The lower central series of `S₃` -/

abbrev S3 := Perm (Fin 3)

lemma s3_commutator : ⁅(⊤ : Subgroup S3), ⊤⁆ = alternatingGroup (Fin 3) := by
  apply le_antisymm
  · rw [commutator_le]
    intro a _ b _
    rw [Perm.mem_alternatingGroup, commutatorElement_def]
    simp [mul_right_comm]
  · intro g hg
    have : ∀ g : S3, Perm.sign g = 1 → ∃ a b : S3, ⁅a, b⁆ = g := by decide
    obtain ⟨a, b, rfl⟩ := this g (Perm.mem_alternatingGroup.1 hg)
    exact commutator_mem_commutator (mem_top _) (mem_top _)

lemma s3_alt_top : ⁅alternatingGroup (Fin 3), (⊤ : Subgroup S3)⁆ = alternatingGroup (Fin 3) := by
  apply le_antisymm
  · rw [← s3_commutator]
    exact commutator_mono (s3_commutator ▸ le_top) le_rfl
  · intro g hg
    have : ∀ g : S3, Perm.sign g = 1 →
        ∃ a : S3, Perm.sign a = 1 ∧ ∃ b : S3, ⁅a, b⁆ = g := by decide
    obtain ⟨a, ha, b, rfl⟩ := this g (Perm.mem_alternatingGroup.1 hg)
    exact commutator_mem_commutator (Perm.mem_alternatingGroup.2 ha) (mem_top _)

lemma s3_lower (n : ℕ) : (⊤ : Subgroup S3).lowerCentralSeries (n + 1) = alternatingGroup (Fin 3) := by
  induction n with
  | zero =>
    change ⁅(⊤ : Subgroup S3), ⊤⁆ = _
    exact s3_commutator
  | succ n ih =>
    change ⁅(⊤ : Subgroup S3).lowerCentralSeries (n + 1), ⊤⁆ = _
    rw [ih]; exact s3_alt_top

lemma s3_alt_ne_bot : alternatingGroup (Fin 3) ≠ ⊥ := by
  intro h
  have : (c[0, 1, 2] : S3) ∈ alternatingGroup (Fin 3) := by
    rw [Perm.mem_alternatingGroup]; decide
  rw [h, mem_bot] at this
  exact absurd this (by decide)

lemma s3_alt_ne_top : alternatingGroup (Fin 3) ≠ ⊤ := by
  intro h
  have : (swap 0 1 : S3) ∈ alternatingGroup (Fin 3) := h ▸ mem_top _
  rw [Perm.mem_alternatingGroup] at this
  exact absurd this (by decide)

lemma s3_not_nilpotent : ¬ Group.IsNilpotent S3 := by
  intro h
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 h
  have : (⊤ : Subgroup S3).lowerCentralSeries (n + 1) = ⊥ :=
    le_bot_iff.1 (hn ▸ (⊤ : Subgroup S3).lowerCentralSeries_antitone (Nat.le_succ n))
  rw [s3_lower] at this
  exact s3_alt_ne_bot this

/-- grp.nilpotent.false-generated-by-nilpotent-subgroups.witness -/
theorem s3_generated_by_cyclic :
    let H : Subgroup S3 := zpowers (swap 0 1)
    let K : Subgroup S3 := zpowers c[0, 1, 2]
    closure ({swap 0 1, c[0, 1, 2]} : Set S3) = ⊤ ∧ H ⊔ K = ⊤ ∧ IsCyclic H ∧ IsCyclic K ∧
    Group.IsNilpotent H ∧ Group.IsNilpotent K ∧ ¬ H.Normal ∧ ¬ Group.IsNilpotent S3 ∧
    ¬ ∀ (G : Type) [Group G] (H K : Subgroup G), Group.IsNilpotent H → Group.IsNilpotent K →
        H ⊔ K = ⊤ → Group.IsNilpotent G := by
  intro H K
  have gen : closure ({swap 0 1, c[0, 1, 2]} : Set S3) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have all : ∀ g : S3, g = 1 ∨ g = swap 0 1 ∨ g = c[0, 1, 2] ∨ g = c[0, 1, 2] * c[0, 1, 2] ∨
        g = swap 0 1 * c[0, 1, 2] ∨ g = c[0, 1, 2] * swap 0 1 := by decide
    have s : (swap 0 1 : S3) ∈ closure ({swap 0 1, c[0, 1, 2]} : Set S3) :=
      subset_closure (by simp)
    have t : (c[0, 1, 2] : S3) ∈ closure ({swap 0 1, c[0, 1, 2]} : Set S3) :=
      subset_closure (by simp)
    rcases all g with h | h | h | h | h | h <;> rw [h]
    exacts [one_mem _, s, t, mul_mem t t, mul_mem s t, mul_mem t s]
  have sup : H ⊔ K = ⊤ := by
    rw [eq_top_iff, ← gen, closure_le]
    rintro x (rfl | rfl)
    · exact Subgroup.mem_sup_left (mem_zpowers _)
    · exact Subgroup.mem_sup_right (mem_zpowers _)
  have nil : ∀ L : Subgroup S3, IsCyclic L → Group.IsNilpotent L := by
    intro L h
    let _ := IsCyclic.commGroup (α := L)
    exact CommGroup.isNilpotent
  have hH : IsCyclic H := inferInstanceAs (IsCyclic (zpowers (swap 0 1 : S3)))
  have hK : IsCyclic K := inferInstanceAs (IsCyclic (zpowers (c[0, 1, 2] : S3)))
  refine ⟨gen, sup, hH, hK, nil H hH, nil K hK, ?_, s3_not_nilpotent, ?_⟩
  · intro h
    have := h.conj_mem _ (mem_zpowers (swap 0 1 : S3)) (c[0, 1, 2])
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 this
    have o : orderOf (swap 0 1 : S3) = 2 := orderOf_eq_prime (by decide) (by decide)
    rw [← zpow_mod_orderOf, o] at hk
    rcases Int.emod_two_eq_zero_or_one k with e | e <;>
      rw [show ((2 : ℕ) : ℤ) = 2 from rfl, e] at hk
    · rw [zpow_zero] at hk; exact absurd hk (by decide)
    · rw [zpow_one] at hk; exact absurd hk (by decide)
  · intro h
    exact s3_not_nilpotent (h S3 H K (nil H hH) (nil K hK) sup)

/-- grp.nilpotent.false-lower-series-reaches-g-or-1.witness -/
theorem s3_lower_series :
    (∀ n, (⊤ : Subgroup S3).lowerCentralSeries (n + 1) = alternatingGroup (Fin 3)) ∧
    alternatingGroup (Fin 3) ≠ ⊥ ∧ alternatingGroup (Fin 3) ≠ ⊤ ∧
    Subgroup.derivedSeries S3 1 = alternatingGroup (Fin 3) ∧ Subgroup.derivedSeries S3 2 = ⊥ ∧ Nat.card S3 = 6 ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 →
      (⊤ : Subgroup G).lowerCentralSeries 1 = ⊥) ∧
    ¬ ∀ (G : Type) [Group G] [Finite G], ∃ n,
      (∀ m ≥ n, (⊤ : Subgroup G).lowerCentralSeries m = (⊤ : Subgroup G).lowerCentralSeries n) ∧
      ((⊤ : Subgroup G).lowerCentralSeries n = ⊤ ∨ (⊤ : Subgroup G).lowerCentralSeries n = ⊥) := by
  have d1 : Subgroup.derivedSeries S3 1 = alternatingGroup (Fin 3) := by
    rw [Subgroup.derivedSeries_one, _root_.commutator_def, s3_commutator]
  refine ⟨s3_lower, s3_alt_ne_bot, s3_alt_ne_top, d1, ?_, ?_, ?_, ?_⟩
  · rw [Subgroup.derivedSeries_succ, d1, commutator_eq_bot_iff_le_centralizer]
    intro g hg
    rw [mem_centralizer_iff]
    intro h hh
    have : ∀ g h : S3, Perm.sign g = 1 → Perm.sign h = 1 → h * g = g * h := by decide
    exact this g h (Perm.mem_alternatingGroup.1 hg) (Perm.mem_alternatingGroup.1 hh)
  · rw [Nat.card_eq_fintype_card]; rfl
  · intro G _ _ h
    have h0 : 0 < Nat.card G := Nat.card_pos
    have sm : Small (Nat.card G) := by
      obtain ⟨n, hn⟩ : ∃ n, Nat.card G = n := ⟨_, rfl⟩
      rw [hn] at h h0 ⊢
      interval_cases n
      exacts [small1, smallP Nat.prime_two, smallP Nat.prime_three,
        smallS Nat.prime_two (by norm_num), smallP Nat.prime_five]
    change ⁅(⊤ : Subgroup G), ⊤⁆ = ⊥
    rw [commutator_eq_bot_iff_le_centralizer]
    intro g _
    rw [mem_centralizer_iff]
    intro x _
    exact comm_of_small sm x g
  · intro h
    obtain ⟨n, hs, he⟩ := h S3
    have e := hs (n + 1) (Nat.le_succ n)
    rw [s3_lower] at e
    rcases he with he | he <;> rw [he] at e
    · exact s3_alt_ne_top e
    · exact s3_alt_ne_bot e

/-- grp.nilpotent.false-jacobi-without-conjugates.witness -/
theorem jacobi_without_conjugates :
    (let x : Perm (Fin 4) := c[0, 1, 2, 3]
     let z : Perm (Fin 4) := swap 0 3
     cm (cm x x) z = 1 ∧ cm (cm x z) x = c[0, 3, 1] ∧ cm (cm z x) x = c[0, 2, 1] ∧
     (c[0, 3, 1] : Perm (Fin 4)) * c[0, 2, 1] = swap 0 2 * swap 1 3 ∧
     jac x x z = swap 0 2 * swap 1 3 ∧ jac x x z ≠ 1) ∧
    jac (swap 0 1 : Perm (Fin 4)) (swap 0 2) (swap 0 3) ≠ 1 ∧
    Nat.card (Perm (Fin 4)) = 24 ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 24 → ∀ x y z : G, jac x y z = 1) ∧
    (let x : Perm (Fin 3) := swap 0 2
     let z : Perm (Fin 3) := c[0, 2, 1]
     cm x x = 1 ∧ cm x z = c[0, 1, 2] ∧ cm (cm x z) x = c[0, 1, 2] ∧ cm z x = c[0, 2, 1] ∧
     cm (cm z x) x = c[0, 2, 1] ∧ jacConj x x z = c[0, 2, 1] ∧ jacConj x x z ≠ 1) ∧
    Nat.card (Perm (Fin 3)) = 6 ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 → ∀ x y z : G, jacConj x y z = 1) ∧
    ¬ ∀ (G : Type) [Group G] (x y z : G), jac x y z = 1 := by
  have w : jac (c[0, 1, 2, 3] : Perm (Fin 4)) c[0, 1, 2, 3] (swap 0 3) ≠ 1 := by decide
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, w⟩, by decide, ?_, ?_,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]; rfl
  · intro G _ _ h x y z
    exact jac_of_meta (meta_of_card_lt h) x y z
  · rw [Nat.card_eq_fintype_card]; rfl
  · intro G _ _ h x y z
    have h0 : 0 < Nat.card G := Nat.card_pos
    have sm : Small (Nat.card G) := by
      obtain ⟨n, hn⟩ : ∃ n, Nat.card G = n := ⟨_, rfl⟩
      rw [hn] at h h0 ⊢
      interval_cases n
      exacts [small1, smallP Nat.prime_two, smallP Nat.prime_three,
        smallS Nat.prime_two (by norm_num), smallP Nat.prime_five]
    have c1 : ∀ a b : G, cm a b = 1 := by
      intro a b
      unfold cm
      rw [mul_assoc, comm_of_small sm a b]
      group
    simp [jacConj, cj, c1]
  · intro h
    exact w (h _ _ _ _)

/-! ### `D₄`: Grün's lemma without perfectness -/

open DihedralGroup in
/-- grp.nilpotent.false-grun-without-perfect.witness -/
theorem grun_d4 :
    let G := DihedralGroup 4
    let R : Subgroup G := zpowers (r 2)
    _root_.commutator G = R ∧ _root_.commutator G ≠ ⊤ ∧
    upperCentralSeries G 1 = R ∧ upperCentralSeries G 2 = ⊤ ∧
    upperCentralSeries G 2 ≠ upperCentralSeries G 1 ∧
    (∃ f : G →* G, (∀ g, f g = cm (r 1) g) ∧ (∀ g, f g ∈ R) ∧
      f.ker = zpowers (r 1) ∧ _root_.commutator G ≤ f.ker) ∧
    ¬ ∀ (H : Type) [Group H], upperCentralSeries H 2 = upperCentralSeries H 1 := by
  intro G R
  have hR : ∀ g : G, g ∈ R ↔ g = 1 ∨ g = r 2 := by
    intro g
    constructor
    · intro h
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 h
      have o : orderOf (r 2 : G) = 2 := orderOf_eq_prime (by decide) (by decide)
      rw [← zpow_mod_orderOf, o]
      rcases Int.emod_two_eq_zero_or_one k with e | e <;>
        rw [show ((2 : ℕ) : ℤ) = 2 from rfl, e]
      · exact Or.inl (zpow_zero _)
      · exact Or.inr (zpow_one _)
    · rintro (rfl | rfl)
      exacts [one_mem _, mem_zpowers _]
  have hc : _root_.commutator G = R := by
    apply le_antisymm
    · rw [_root_.commutator_def, commutator_le]
      intro a _ b _
      rw [hR]
      exact (by decide : ∀ a b : DihedralGroup 4, ⁅a, b⁆ = 1 ∨ ⁅a, b⁆ = r 2) a b
    · change zpowers (r 2 : G) ≤ _
      rw [zpowers_le]
      have : (r 2 : G) = ⁅(r 1 : G), sr 0⁆ := by decide
      rw [this, _root_.commutator_def]
      exact commutator_mem_commutator (mem_top _) (mem_top _)
  have hne : R ≠ ⊤ := by
    intro h
    have : (r 1 : G) ∈ R := h ▸ mem_top _
    rw [hR] at this
    revert this; decide
  have z1 : upperCentralSeries G 1 = R := by
    rw [upperCentralSeries_one]
    ext g
    rw [mem_center_iff, hR]
    revert g; decide
  have z2 : upperCentralSeries G 2 = ⊤ := by
    rw [eq_top_iff]
    intro g _
    rw [mem_upperCentralSeries_succ_iff]
    intro y
    rw [z1, hR]
    exact (by decide : ∀ g y : DihedralGroup 4, g * y * g⁻¹ * y⁻¹ = 1 ∨ g * y * g⁻¹ * y⁻¹ = r 2) g y
  let f : G →* G := MonoidHom.mk' (fun g => cm (r 1) g) (by
    unfold cm; decide)
  have fker : f.ker = zpowers (r 1) := by
    ext g
    have k : ∀ g : G, cm (r 1) g = 1 ↔ ∃ k : Fin 4, g = (r 1) ^ (k : ℕ) := by
      unfold cm; decide
    change cm (r 1) g = 1 ↔ _
    rw [k]
    constructor
    · rintro ⟨k, rfl⟩
      exact pow_mem (mem_zpowers _) _
    · intro h
      obtain ⟨m, rfl⟩ := mem_zpowers_iff.1 h
      have o : orderOf (r 1 : G) = 4 := orderOf_r_one
      refine ⟨⟨(m % 4).toNat, by omega⟩, ?_⟩
      rw [← zpow_mod_orderOf, o, ← zpow_natCast]
      congr 1
      simp only [Nat.cast_ofNat]
      omega
  refine ⟨hc, hc ▸ hne, z1, z2, ?_, ⟨f, fun _ => rfl, ?_, fker, ?_⟩, ?_⟩
  · rw [z2, z1]; exact hne.symm
  · intro g
    rw [hR]
    change cm (r 1) g = 1 ∨ cm (r 1) g = r 2
    revert g; unfold cm; decide
  · rw [hc]
    change zpowers (r 2 : G) ≤ _
    rw [zpowers_le, MonoidHom.mem_ker]
    change cm (r 1) (r 2) = 1
    unfold cm; decide
  · intro h
    have := h G
    rw [z2, z1] at this
    exact hne this.symm

/-! ### Maximal abelian normal subgroups -/

/-- `A` is maximal among the abelian normal subgroups. -/
def MaxAbNormal {G : Type*} [Group G] (A : Subgroup G) : Prop :=
  A.Normal ∧ IsMulCommutative A ∧
    ∀ B : Subgroup G, B.Normal → IsMulCommutative B → A ≤ B → B = A

open Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1 in
/-- grp.nilpotent.false-maximal-abelian-normal-self-centralising-in-any-group.witness -/
theorem max_abelian_normal :
    (let A5 := alternatingGroup (Fin 5)
     IsSimpleGroup A5 ∧ (∀ A : Subgroup A5, A.Normal → IsMulCommutative A → A = ⊥) ∧
     MaxAbNormal (⊥ : Subgroup A5) ∧ centralizer ((⊥ : Subgroup A5) : Set A5) = ⊤ ∧
     (⊤ : Subgroup A5) ≠ ⊥ ∧ center A5 = ⊥) ∧
    (let G := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
     Nat.card G = 24 ∧ Group.IsSolvable G ∧ (∀ x : G, x ∈ center G ↔ x = 1 ∨ x = -1) ∧
     (∃ Q : Subgroup G, Nat.card Q = 8 ∧ Nonempty (Q ≃* QuaternionGroup 2) ∧
       ∀ H : Subgroup G, H.Normal ↔ H = ⊥ ∨ H = center G ∨ H = Q ∨ H = ⊤) ∧
     MaxAbNormal (center G) ∧ centralizer (center G : Set G) = ⊤ ∧ center G ≠ ⊤ ∧
     Nonempty ((G ⧸ center G) ≃* alternatingGroup (Fin 4)) ∧
     center (alternatingGroup (Fin 4)) = ⊥) ∧
    ¬ ∀ (G : Type) [Group G] (A : Subgroup G), MaxAbNormal A → centralizer (A : Set G) = A := by
  have part1 : let A5 := alternatingGroup (Fin 5)
     IsSimpleGroup A5 ∧ (∀ A : Subgroup A5, A.Normal → IsMulCommutative A → A = ⊥) ∧
     MaxAbNormal (⊥ : Subgroup A5) ∧ centralizer ((⊥ : Subgroup A5) : Set A5) = ⊤ ∧
     (⊤ : Subgroup A5) ≠ ⊥ ∧ center A5 = ⊥ := by
    intro A5
    have simple : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
    have noncomm : ∃ a b : A5, a * b ≠ b * a := by decide
    have ab : ∀ A : Subgroup A5, A.Normal → IsMulCommutative A → A = ⊥ := by
      intro A hA hc
      rcases hA.eq_bot_or_eq_top with h | h
      · exact h
      · obtain ⟨a, b, hab⟩ := noncomm
        have := hc.is_comm.comm ⟨a, h ▸ mem_top _⟩ ⟨b, h ▸ mem_top _⟩
        exact absurd (congrArg Subtype.val this) hab
    have cz : center A5 = ⊥ := ab _ inferInstance inferInstance
    refine ⟨simple, ab, ⟨inferInstance, inferInstance, fun B h1 h2 _ => ab B h1 h2⟩, ?_, ?_, cz⟩
    · rw [eq_top_iff]
      intro g _
      rw [mem_centralizer_iff]
      intro h hh
      rw [SetLike.mem_coe, mem_bot] at hh
      simp [hh]
    · intro h
      obtain ⟨a, b, hab⟩ := noncomm
      have h1 : a = 1 := mem_bot.1 (h ▸ mem_top a)
      exact hab (by simp [h1])
  have s := Sheet.sheet
  obtain ⟨card, -, -, -, -, -, -, cen, iso, -, -, -, -, -, Q, hQ, -, hQc, ⟨e⟩, -, norm, hQi,
    hcyc, hder⟩ := s
  let G := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
  have solv : Group.IsSolvable G := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2 : IsPGroup 2 Q := IsPGroup.of_card (n := 3) (by rw [hQc]; norm_num)
    have := h2.isNilpotent
    have := hcyc
    let _ := IsCyclic.commGroup (α := G ⧸ Q)
    exact Group.isSolvable_of_ker_le_range Q.subtype (QuotientGroup.mk' Q) (by simp)
  have cQ : ¬ IsMulCommutative Q := by
    intro h
    have nc : ∃ a b : QuaternionGroup 2, a * b ≠ b * a := by decide
    obtain ⟨a, b, hab⟩ := nc
    apply hab
    have := congrArg e (h.is_comm.comm (e.symm a) (e.symm b))
    simpa using this
  have cZ : center G ≠ ⊤ := by
    intro h
    apply cQ
    refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
    have : (b : G) ∈ center G := h ▸ mem_top _
    exact mem_center_iff.1 this a
  have maxZ : MaxAbNormal (center G) := by
    refine ⟨inferInstance, inferInstance, fun B h1 h2 le => ?_⟩
    rcases (norm B).1 h1 with h | h | h | h
    · rw [h] at le ⊢; exact (le_bot_iff.1 le).symm
    · exact h
    · exact absurd (h ▸ h2) cQ
    · refine absurd ?_ cZ
      rw [eq_top_iff]
      intro g _
      rw [mem_center_iff]
      intro x
      have := h2.is_comm.comm ⟨x, h ▸ mem_top _⟩ ⟨g, h ▸ mem_top _⟩
      exact congrArg Subtype.val this
  have cent : centralizer (center G : Set G) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    rw [mem_centralizer_iff]
    intro h hh
    exact (mem_center_iff.1 hh g).symm
  have a4 : center (alternatingGroup (Fin 4)) = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [mem_bot]
    have : ∀ g : alternatingGroup (Fin 4), (∀ h, h * g = g * h) → g = 1 := by decide
    exact this g (mem_center_iff.1 hg)
  refine ⟨part1, ⟨card, solv, cen, ⟨Q, hQc, ⟨e⟩, norm⟩, maxZ, cent, cZ, iso, a4⟩, ?_⟩
  intro h
  obtain ⟨-, -, m, c, ne, -⟩ := part1
  have := h _ ⊥ m
  rw [c] at this
  exact ne this

/-! ### Maximal abelian subgroups of `D₈` and of groups of order `8` -/

/-- `A` is maximal among the abelian subgroups. -/
def MaxAb {G : Type*} [Group G] (A : Subgroup G) : Prop :=
  IsMulCommutative A ∧ ∀ B : Subgroup G, IsMulCommutative B → A ≤ B → B = A

lemma comm_closure_insert {G : Type*} [Group G] (B : Subgroup G) (hB : IsMulCommutative B) (x : G)
    (hx : ∀ b ∈ B, b * x = x * b) : IsMulCommutative (closure (insert x (B : Set G))) := by
  apply isMulCommutative_closure
  rintro a (rfl | ha) b (rfl | hb) _
  · rfl
  · exact (hx b hb).symm
  · exact hx a ha
  · exact congrArg Subtype.val (hB.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)

lemma mem_of_maxAb {G : Type*} [Group G] {B : Subgroup G} (hB : MaxAb B) (x : G)
    (hx : ∀ b ∈ B, b * x = x * b) : x ∈ B := by
  have h := hB.2 _ (comm_closure_insert B hB.1 x hx)
    (fun b hb => subset_closure (Set.mem_insert_of_mem _ hb))
  rw [← h]
  exact subset_closure (Set.mem_insert _ _)

lemma normal_of_maxAb_order_eight {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 8)
    (B : Subgroup G) (hB : MaxAb B) : B.Normal := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hab : ∀ a b : G, a * b = b * a
  · exact ⟨fun n hn g => by rw [hab g n, mul_inv_cancel_right]; exact hn⟩
  have hZ : center G ≤ B := fun z hz => mem_of_maxAb hB z fun b _ => mem_center_iff.1 hz b
  obtain ⟨z, hz, hzo⟩ := central_of_order (p := 2) (k := 2) (G := G) (by rw [hG]; norm_num)
  have h2 : 2 ∣ Nat.card B := by
    have := orderOf_dvd_natCard (⟨z, hZ hz⟩ : B)
    rwa [orderOf_mk, hzo] at this
  have h8 : Nat.card B ∣ 2 ^ 3 := by
    have := B.card_subgroup_dvd_card
    rwa [hG] at this
  obtain ⟨k, hk, hkc⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h8
  interval_cases k
  · rw [hkc] at h2; omega
  · exfalso
    have hBZ : B ≤ center G := by
      have hzne : z ≠ 1 := by
        rintro rfl; simp at hzo
      have : zpowers z = B := by
        apply eq_of_le_of_card_ge (zpowers_le.2 (hZ hz))
        rw [hkc, Nat.card_zpowers, hzo]; norm_num
      rw [← this]; exact zpowers_le.2 hz
    apply hab
    intro a b
    have ha : a ∈ B := mem_of_maxAb hB a fun c hc => (mem_center_iff.1 (hBZ hc) a).symm
    exact (mem_center_iff.1 (hBZ ha) b).symm
  · have : B.index = 2 := by
      have := B.card_mul_index
      rw [hkc, hG] at this
      omega
    exact normal_of_index_eq_two this
  · have : B = ⊤ := eq_top_of_card_eq B (by rw [hkc, hG]; norm_num)
    rw [this]; infer_instance

open DihedralGroup in
/-- grp.nilpotent.false-maximal-abelian-subgroup-normal.witness -/
theorem max_abelian_d8 :
    (let G := DihedralGroup 8
     let s : G := sr 0
     let A : Subgroup G := closure {s, r 1 ^ 4}
     Nat.card G = 2 ^ 4 ∧ (A : Set G) = {1, r 1 ^ 4, s, r 1 ^ 4 * s} ∧ (r 1 ^ 4 : G) ∈ center G ∧
     IsMulCommutative A ∧ centralizer ({s} : Set G) = A ∧ centralizer (A : Set G) = A ∧
     MaxAb A ∧ cj s (r 1) = r 1 ^ 6 * s ∧ cj s (r 1) ∉ A ∧ ¬ A.Normal) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G = 8 →
      ∀ B : Subgroup G, MaxAb B → B.Normal) ∧
    ¬ ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G], IsPGroup p G →
      ∀ A : Subgroup G, MaxAb A → A.Normal := by
  have part : let G := DihedralGroup 8
     let s : G := sr 0
     let A : Subgroup G := closure {s, r 1 ^ 4}
     Nat.card G = 2 ^ 4 ∧ (A : Set G) = {1, r 1 ^ 4, s, r 1 ^ 4 * s} ∧ (r 1 ^ 4 : G) ∈ center G ∧
     IsMulCommutative A ∧ centralizer ({s} : Set G) = A ∧ centralizer (A : Set G) = A ∧
     MaxAb A ∧ cj s (r 1) = r 1 ^ 6 * s ∧ cj s (r 1) ∉ A ∧ ¬ A.Normal := by
    intro G s A
    have card : Nat.card G = 2 ^ 4 := by
      rw [DihedralGroup.nat_card]; norm_num
    have sm : s ∈ A := subset_closure (Set.mem_insert _ _)
    have rm : (r 1 ^ 4 : G) ∈ A := subset_closure (Set.mem_insert_of_mem _ rfl)
    have cs : ∀ g : G, s * g = g * s → g = 1 ∨ g = r 1 ^ 4 ∨ g = s ∨ g = r 1 ^ 4 * s := by
      unfold s G; decide
    have mems : ∀ g : G, g = 1 ∨ g = r 1 ^ 4 ∨ g = s ∨ g = r 1 ^ 4 * s → g ∈ A := by
      rintro g (rfl | rfl | rfl | rfl)
      exacts [one_mem _, rm, sm, mul_mem rm sm]
    have rc : (r 1 ^ 4 : G) ∈ center G := by
      rw [mem_center_iff]; unfold G; decide
    have comm : IsMulCommutative A := by
      apply isMulCommutative_closure
      rintro a (rfl | rfl) b (rfl | rfl) _
      · rfl
      · exact mem_center_iff.1 rc s
      · exact (mem_center_iff.1 rc s).symm
      · rfl
    have cA : centralizer (A : Set G) ≤ A := by
      intro g hg
      exact mems g (cs g (mem_centralizer_iff.1 hg s sm))
    have Ac : A ≤ centralizer (A : Set G) := by
      intro g hg
      rw [mem_centralizer_iff]
      intro h hh
      exact congrArg Subtype.val (comm.is_comm.comm ⟨h, hh⟩ ⟨g, hg⟩)
    have C : centralizer (A : Set G) = A := le_antisymm cA Ac
    have Cs : centralizer ({s} : Set G) = A := by
      apply le_antisymm
      · intro g hg
        exact mems g (cs g (mem_centralizer_iff.1 hg s rfl))
      · intro g hg
        rw [mem_centralizer_iff]
        rintro h rfl
        exact mem_centralizer_iff.1 (Ac hg) s sm
    have coe : (A : Set G) = {1, r 1 ^ 4, s, r 1 ^ 4 * s} := by
      ext g
      constructor
      · intro hg
        rw [← Cs] at hg
        exact cs g (mem_centralizer_iff.1 hg s rfl)
      · exact mems g
    have mx : MaxAb A := by
      refine ⟨comm, fun B hB le => le_antisymm ?_ le⟩
      intro b hb
      apply cA
      rw [mem_centralizer_iff]
      intro h hh
      exact congrArg Subtype.val (hB.is_comm.comm ⟨h, le hh⟩ ⟨b, hb⟩)
    have conj : cj s (r 1) = r 1 ^ 6 * s := by unfold cj s G; decide
    have nm : cj s (r 1) ∉ A := by
      intro h
      rw [← Cs] at h
      have := mem_centralizer_iff.1 h s rfl
      revert this; unfold cj s G; decide
    refine ⟨card, coe, rc, comm, Cs, C, mx, conj, nm, fun h => nm ?_⟩
    have := h.conj_mem s sm (r 1)⁻¹
    rwa [inv_inv] at this
  refine ⟨part, fun G _ _ h B hB => normal_of_maxAb_order_eight h B hB, ?_⟩
  intro h
  obtain ⟨card, -, -, -, -, -, mx, -, -, nn⟩ := part
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact nn (h 2 _ (IsPGroup.of_card card) _ mx)

/-! ### `C₂ × D₄` -/

open DihedralGroup in
/-- grp.nilpotent.false-non-abelian-p-group-has-maximal-class.witness -/
theorem c2_d4_class_two :
    let G := Multiplicative (ZMod 2) × DihedralGroup 4
    Nat.card G = 2 ^ 4 ∧ (∃ a b : G, a * b ≠ b * a) ∧ Nat.card (center G) = 2 ^ 2 ∧
    upperCentralSeries G 1 = center G ∧ upperCentralSeries G 2 = ⊤ ∧
    (∃ _ : Group.IsNilpotent G, Group.nilpotencyClass G = 2 ∧ Group.nilpotencyClass G ≠ 4 - 1) ∧
    ¬ ∀ (p n : ℕ) (H : Type) [Group H] [Finite H] [Group.IsNilpotent H], p.Prime →
      Nat.card H = p ^ n → (∃ a b : H, a * b ≠ b * a) → Group.nilpotencyClass H = n - 1 := by
  intro G
  have card : Nat.card G = 2 ^ 4 := by
    rw [Nat.card_prod, DihedralGroup.nat_card, Nat.card_eq_fintype_card]
    simp
  have nc : ∃ a b : G, a * b ≠ b * a := ⟨(1, r 1), (1, sr 0), by unfold G; decide⟩
  have zc : ∀ g : G, (∀ h : G, h * g = g * h) ↔ g.2 = 1 ∨ g.2 = r 2 := by unfold G; decide
  have cc : Nat.card (center G) = 2 ^ 2 := by
    have : Nat.card (center G) = Nat.card {g : G // g.2 = 1 ∨ g.2 = r 2} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun g => mem_center_iff.trans (zc g))
    rw [this, Nat.card_eq_fintype_card]
    unfold G; decide
  have z2 : upperCentralSeries G 2 = ⊤ := by
    rw [eq_top_iff]
    intro g _
    rw [mem_upperCentralSeries_succ_iff]
    intro y
    rw [upperCentralSeries_one, mem_center_iff, zc]
    have k : ∀ g y : G, (g * y * g⁻¹ * y⁻¹).2 = 1 ∨ (g * y * g⁻¹ * y⁻¹).2 = r 2 := by
      unfold G; decide
    exact k g y
  have nil : Group.IsNilpotent G := ⟨⟨2, z2⟩⟩
  have le : Group.nilpotencyClass G ≤ 2 := upperCentralSeries_eq_top_iff_nilpotencyClass_le.1 z2
  have gt : ¬ Group.nilpotencyClass G ≤ 1 := by
    intro h
    have := upperCentralSeries_eq_top_iff_nilpotencyClass_le.2 h
    rw [upperCentralSeries_one] at this
    obtain ⟨a, b, hab⟩ := nc
    have hb : b ∈ center G := this ▸ mem_top _
    exact hab (mem_center_iff.1 hb a)
  have cl : Group.nilpotencyClass G = 2 := by omega
  refine ⟨card, nc, cc, upperCentralSeries_one G, z2, ⟨nil, cl, by omega⟩, ?_⟩
  intro h
  have := h 2 4 G Nat.prime_two card nc
  omega

/-! ### Minimal generating sets -/

/-- A minimal generating set. -/
def MinGen {G : Type*} [Group G] (S : Set G) : Prop :=
  closure S = ⊤ ∧ ∀ T, T ⊂ S → closure T ≠ ⊤

/-- A minimal generating set of an additive group. -/
def AddMinGen {G : Type*} [AddGroup G] (S : Set G) : Prop :=
  AddSubgroup.closure S = ⊤ ∧ ∀ T, T ⊂ S → AddSubgroup.closure T ≠ ⊤

lemma frattini_gen {G : Type*} [Group G] [Finite G] (T : Set G) :
    closure T = ⊤ ↔ closure (QuotientGroup.mk' (frattini G) '' T) = ⊤ := by
  rw [← MonoidHom.map_closure]
  constructor
  · intro h
    rw [h, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
    exact QuotientGroup.mk'_surjective _
  · intro h
    apply frattini_nongenerating
    have := congrArg (comap (QuotientGroup.mk' (frattini G))) h
    rwa [comap_map_eq, QuotientGroup.ker_mk', comap_top] at this

lemma minGen_iff_frattini {G : Type*} [Group G] [Finite G] (S : Set G) :
    MinGen S ↔ Set.InjOn (QuotientGroup.mk' (frattini G)) S ∧
      MinGen (QuotientGroup.mk' (frattini G) '' S) := by
  set π := QuotientGroup.mk' (frattini G) with hπ
  have key : ∀ T : Set G, closure T = ⊤ ↔ closure (π '' T) = ⊤ := fun T => frattini_gen T
  constructor
  · rintro ⟨g, m⟩
    have inj : Set.InjOn π S := by
      intro a ha b hb e
      by_contra ne
      apply m (S \ {a}) (Set.diff_singleton_ssubset.2 ha)
      rw [key]
      have : π '' (S \ {a}) = π '' S := by
        apply Set.Subset.antisymm (Set.image_mono Set.diff_subset)
        rintro _ ⟨x, hx, rfl⟩
        by_cases h : x = a
        · exact ⟨b, ⟨hb, fun h' => ne h'.symm⟩, by rw [h, e]⟩
        · exact ⟨x, ⟨hx, h⟩, rfl⟩
      rw [this, ← key]; exact g
    refine ⟨inj, (key S).1 g, fun T hT h => ?_⟩
    have hT' : π '' (S ∩ π ⁻¹' T) = T := by
      rw [Set.image_inter_preimage, Set.inter_eq_right.2 hT.1]
    apply m (S ∩ π ⁻¹' T)
    · refine ⟨Set.inter_subset_left, fun sub => hT.2 ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact (sub hx).2
    · rw [key, hT']; exact h
  · rintro ⟨inj, g, m⟩
    refine ⟨(key S).2 g, fun T hT h => ?_⟩
    apply m (π '' T)
    · refine ⟨Set.image_mono hT.1, fun sub => hT.2 ?_⟩
      intro x hx
      obtain ⟨y, hy, e⟩ := sub ⟨x, hx, rfl⟩
      rw [← inj (hT.1 hy) hx e]; exact hy
    · exact (key T).1 h

lemma sizes_frattini {G : Type*} [Group G] [Finite G] (k : ℕ) :
    (∃ S : Set G, MinGen S ∧ S.ncard = k) ↔
      ∃ S : Set (G ⧸ frattini G), MinGen S ∧ S.ncard = k := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨inj, m⟩ := (minGen_iff_frattini S).1 hS
    exact ⟨_, m, inj.ncard_image⟩
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨σ, hσ⟩ := (QuotientGroup.mk'_surjective (frattini G)).hasRightInverse
    have im : QuotientGroup.mk' (frattini G) '' (σ '' T) = T := by
      rw [Set.image_image]
      simp only [hσ _, Set.image_id']
    have inj : Set.InjOn (QuotientGroup.mk' (frattini G)) (σ '' T) := by
      rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ e
      rw [hσ a, hσ b] at e
      rw [e]
    refine ⟨σ '' T, (minGen_iff_frattini _).2 ⟨inj, im.symm ▸ hT⟩, ?_⟩
    rw [← inj.ncard_image, im]

lemma zmod_cast_dvd {n p : ℕ} [NeZero n] (h : p ∣ n) (x : ZMod n) :
    ZMod.castHom h (ZMod p) x = 0 ↔ p ∣ x.val := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

lemma zmod_gen {n : ℕ} [NeZero n] (S : Set (ZMod n)) :
    AddSubgroup.closure S = ⊤ ↔ ∀ p, p.Prime → p ∣ n → ∃ s ∈ S, ¬ p ∣ s.val := by
  constructor
  · intro h p hp hpn
    by_contra c
    push Not at c
    have : Fact p.Prime := ⟨hp⟩
    have le : AddSubgroup.closure S ≤ (ZMod.castHom hpn (ZMod p)).toAddMonoidHom.ker := by
      rw [AddSubgroup.closure_le]
      intro s hs
      exact (zmod_cast_dvd hpn s).2 (c s hs)
    have h1 : (1 : ZMod n) ∈ AddSubgroup.closure S := h ▸ AddSubgroup.mem_top _
    have := le h1
    change ZMod.castHom hpn (ZMod p) 1 = 0 at this
    rw [map_one] at this
    exact one_ne_zero this
  · intro h
    obtain ⟨d, hd⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top
      (AddSubgroup.closure S)).1 inferInstance
    by_cases hg : Nat.gcd d.val n = 1
    · have u : IsUnit d := by
        have := (ZMod.unitOfCoprime d.val hg).isUnit
        rwa [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val] at this
      obtain ⟨v, hv⟩ := u.exists_left_inv
      rw [eq_top_iff]
      intro x _
      rw [← hd]
      refine AddSubgroup.mem_zmultiples_iff.2 ⟨((x * v).val : ℤ), ?_⟩
      rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_assoc, hv, mul_one]
    · exfalso
      have hp := Nat.minFac_prime hg
      have hpn : (Nat.gcd d.val n).minFac ∣ n :=
        (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
      have hpd : (Nat.gcd d.val n).minFac ∣ d.val :=
        (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
      obtain ⟨s, hs, ns⟩ := h _ hp hpn
      apply ns
      have : s ∈ AddSubgroup.closure S := AddSubgroup.subset_closure hs
      rw [← hd] at this
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 this
      rw [← zmod_cast_dvd hpn, ← hk, map_zsmul, (zmod_cast_dvd hpn d).2 hpd, smul_zero]

lemma zmod_minGen {n : ℕ} [NeZero n] (S : Set (ZMod n))
    (g : ∀ p ∈ n.primeFactors, ∃ s ∈ S, ¬ p ∣ s.val)
    (m : ∀ a ∈ S, ∃ p ∈ n.primeFactors, ∀ s ∈ S, s ≠ a → p ∣ s.val) : AddMinGen S := by
  refine ⟨(zmod_gen S).2 fun p hp h => g p (Nat.mem_primeFactors.2 ⟨hp, h, NeZero.ne n⟩),
    fun T hT c => ?_⟩
  obtain ⟨a, ha, haT⟩ := Set.exists_of_ssubset hT
  obtain ⟨p, hp, h⟩ := m a ha
  obtain ⟨pp, pn, -⟩ := Nat.mem_primeFactors.1 hp
  obtain ⟨s, hs, ns⟩ := (zmod_gen T).1 c p pp pn
  exact ns (h s (hT.1 hs) (fun e => haT (e ▸ hs)))

lemma zmod_card_le {n : ℕ} [NeZero n] (S : Set (ZMod n)) (hS : AddMinGen S) :
    S.ncard ≤ n.primeFactors.card := by
  have h := (zmod_gen S).1 hS.1
  have ch : ∀ p : n.primeFactors, ∃ s ∈ S, ¬ (p : ℕ) ∣ s.val := fun p =>
    h p (Nat.prime_of_mem_primeFactors p.2) (Nat.dvd_of_mem_primeFactors p.2)
  choose f hf hn using ch
  have gen : AddSubgroup.closure (Set.range f) = ⊤ := by
    rw [zmod_gen]
    intro p hp hpn
    have m : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpn, NeZero.ne n⟩
    exact ⟨f ⟨p, m⟩, ⟨_, rfl⟩, hn ⟨p, m⟩⟩
  have sub : Set.range f ⊆ S := by
    rintro _ ⟨p, rfl⟩; exact hf p
  have : S = Set.range f := by
    by_contra c
    exact hS.2 _ ⟨sub, fun h' => c (Set.Subset.antisymm h' sub)⟩ gen
  have r : Set.range f = f '' Set.univ := Set.image_univ.symm
  rw [this, r]
  refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]

lemma pf6 : (6 : ℕ).primeFactors = {2, 3} := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]; rfl

lemma pf30 : (30 : ℕ).primeFactors = {2, 3, 5} := by
  rw [show (30 : ℕ) = 2 * 3 * 5 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.prime_two.primeFactors, Nat.prime_three.primeFactors, Nat.prime_five.primeFactors]; rfl

lemma pf12 : (12 : ℕ).primeFactors = {2, 3} := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two, Nat.prime_three.primeFactors]; rfl

lemma addMinGen_mul {G : Type*} [AddGroup G] (S : Set G) (h : AddMinGen S) :
    MinGen (G := Multiplicative G) (Multiplicative.ofAdd '' S) := by
  have key : ∀ T : Set G, closure (Multiplicative.ofAdd '' T) = ⊤ ↔ AddSubgroup.closure T = ⊤ := by
    intro T
    have : Multiplicative.ofAdd '' T = Multiplicative.toAdd ⁻¹' T :=
      Equiv.image_eq_preimage_symm Multiplicative.ofAdd T
    rw [this, ← AddSubgroup.toSubgroup_closure]
    exact map_eq_top_iff AddSubgroup.toSubgroup
  refine ⟨(key S).2 h.1, fun T hT c => ?_⟩
  have e : Multiplicative.ofAdd '' (Multiplicative.ofAdd ⁻¹' T) = T :=
    Set.image_preimage_eq T Multiplicative.ofAdd.surjective
  refine h.2 (Multiplicative.ofAdd ⁻¹' T) ?_ ((key _).1 (e.symm ▸ c))
  rw [← e] at hT
  exact ⟨(Set.image_subset_image_iff Multiplicative.ofAdd.injective).1 hT.1,
    fun h => hT.2 (Set.image_mono h)⟩

set_option synthInstance.maxSize 2000 in
/-- grp.nilpotent.false-minimal-generating-sets-same-size.witness -/
theorem minimal_generating_sets :
    (AddMinGen ({1} : Set (ZMod 6)) ∧ AddMinGen ({2, 3} : Set (ZMod 6))) ∧
    (AddMinGen ({1} : Set (ZMod 30)) ∧ AddMinGen ({2, 15} : Set (ZMod 30)) ∧
      AddMinGen ({6, 10, 15} : Set (ZMod 30)) ∧
      ∀ S : Set (ZMod 30), AddMinGen S → S.ncard ≤ 3) ∧
    (AddMinGen ({1} : Set (ZMod 12)) ∧ AddMinGen ({3, 4} : Set (ZMod 12)) ∧
      ∀ S : Set (ZMod 12), AddMinGen S → S.ncard ≤ 2) ∧
    (∀ (G : Type*) [Group G] [Finite G] (S : Set G),
      MinGen S ↔ Set.InjOn (QuotientGroup.mk' (frattini G)) S ∧
        MinGen (QuotientGroup.mk' (frattini G) '' S)) ∧
    (∀ (G : Type*) [Group G] [Finite G] (k : ℕ),
      (∃ S : Set G, MinGen S ∧ S.ncard = k) ↔
        ∃ S : Set (G ⧸ frattini G), MinGen S ∧ S.ncard = k) ∧
    ¬ ∀ (G : Type) [Group G] [Finite G] (S T : Set G), MinGen S → MinGen T → S.ncard = T.ncard := by
  have a1 : AddMinGen ({1} : Set (ZMod 6)) := by
    apply zmod_minGen <;> rw [pf6] <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left, forall_eq_or_imp, forall_eq] <;>
      decide
  have a2 : AddMinGen ({2, 3} : Set (ZMod 6)) := by
    apply zmod_minGen <;> rw [pf6] <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left, forall_eq_or_imp, forall_eq] <;>
      decide
  refine ⟨⟨a1, a2⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun G _ _ S => minGen_iff_frattini S,
    fun G _ _ k => sizes_frattini k, ?_⟩
  iterate 3
    apply zmod_minGen <;> rw [pf30] <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left, forall_eq_or_imp, forall_eq] <;>
      decide
  · intro S h
    have := zmod_card_le S h
    rw [pf30] at this
    exact this
  iterate 2
    apply zmod_minGen <;> rw [pf12] <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left, forall_eq_or_imp, forall_eq] <;>
      decide
  · intro S h
    have := zmod_card_le S h
    rw [pf12] at this
    exact this
  · intro h
    have := h (Multiplicative (ZMod 6)) _ _ (addMinGen_mul _ a1) (addMinGen_mul _ a2)
    rw [Set.ncard_image_of_injective _ Multiplicative.ofAdd.injective,
      Set.ncard_image_of_injective _ Multiplicative.ofAdd.injective,
      Set.ncard_singleton, Set.ncard_pair (by decide)] at this
    omega

end Arche.Lessons.Sol.L6.B11
