import Mathlib
import Arche.Lessons.Sylow.SameCountAsCyclic

/-!
Certificates for worked solutions: exercises on the existence of Sylow subgroups and on
forced orders.
-/

namespace Arche.Lessons.Sol.L5.C4

open MulAction Subgroup Set
open scoped commutatorElement
open Arche.Lessons.Sylow.WielandtCounting (right binomial divides)
open Arche.Lessons.Sylow.SameCountAsCyclic (sameCountAsCyclic stabiliserOrder inCyclic)
open scoped Pointwise

universe u

/-! ### Helpers -/

lemma fac {p n m N : ℕ} (hp : p.Prime) (h : N = p ^ n * m) (hm : ¬ p ∣ m) :
    N.factorization p = n := by
  have m0 : m ≠ 0 := fun e => hm (e ▸ dvd_zero p)
  rw [h, Nat.factorization_mul (pow_pos hp.pos _).ne' m0, add_apply,
    hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hm, add_zero]

/-- A group with four elements is `{1, a, b, a * b}`. -/
lemma four (K : Type*) [Group K] (h : Nat.card K = 4) :
    ∃ a b : K, ∀ x : K, x = 1 ∨ x = a ∨ x = b ∨ x = a * b := by
  classical
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite K
  have hc : Fintype.card K = 4 := by rw [← Nat.card_eq_fintype_card, h]
  have full : ∀ a b : K, ({1, a, b, a * b} : Finset K).card = 4 →
      ∀ x : K, x = 1 ∨ x = a ∨ x = b ∨ x = a * b := by
    intro a b hab x
    have e : ({1, a, b, a * b} : Finset K) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hab, hc])
    have : x ∈ ({1, a, b, a * b} : Finset K) := e ▸ Finset.mem_univ x
    simpa using this
  by_cases cyc : ∃ g : K, orderOf g = 4
  · obtain ⟨g, hg⟩ := cyc
    refine ⟨g, g ^ 2, full _ _ ?_⟩
    have e : ({1, g, g ^ 2, g * g ^ 2} : Finset K) = (Finset.range 4).image (g ^ ·) := by
      rw [← pow_succ']
      simp [Finset.range_add_one, Finset.image_insert]
      ext x; simp; tauto
    rw [e, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    exact pow_injOn_Iio_orderOf (by simpa [hg] using hi) (by simpa [hg] using hj) hij
  · have sq : ∀ x : K, x * x = 1 := by
      intro x
      have d : orderOf x ∣ 2 ^ 2 := by
        have := orderOf_dvd_natCard x; rwa [h] at this
      obtain ⟨j, hj, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
      have : orderOf x ∣ 2 := by
        interval_cases j
        · rw [e]; norm_num
        · rw [e]; norm_num
        · exact absurd ⟨x, by rw [e]; norm_num⟩ cyc
      rw [← pow_two]; exact orderOf_dvd_iff_pow_eq_one.mp this
    obtain ⟨a, ha⟩ : ∃ a : K, a ≠ 1 := by
      have : Nontrivial K := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      exact exists_ne 1
    obtain ⟨b, hb⟩ : ∃ b : K, b ∉ ({1, a} : Finset K) := by
      by_contra c
      push Not at c
      have : (Finset.univ : Finset K) ⊆ {1, a} := fun x _ => c x
      have := (Finset.card_le_card this).trans Finset.card_le_two
      rw [Finset.card_univ, hc] at this; omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    have inv : ∀ x : K, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_right (sq x)
    have h1 : a * b ≠ 1 := fun e => hb.2 (by
      have := eq_inv_of_mul_eq_one_right e; rwa [inv] at this)
    have h2 : a * b ≠ a := fun e => hb.1 (mul_eq_left.mp e)
    have h3 : a * b ≠ b := fun e => ha (mul_eq_right.mp e)
    refine ⟨a, b, full _ _ ?_⟩
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using h3.symm
    · simp [Ne.symm hb.2, h2.symm]
    · simp [Ne.symm ha, Ne.symm hb.1, h1.symm]

/-- The subgroups of order four of a finite group, read off the pairs of elements. -/
def fours (G : Type*) [Group G] [Fintype G] [DecidableEq G] : Finset (Finset G) :=
  (Finset.univ.image fun q : G × G => ({1, q.1, q.2, q.1 * q.2} : Finset G)).filter
    fun s => s.card = 4 ∧ ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s

lemma mem_fours {G : Type*} [Group G] [Fintype G] [DecidableEq G] (K : Subgroup G)
    (hK : Nat.card K = 4) : ∃ s ∈ fours G, (s : Set G) = K := by
  classical
  obtain ⟨a, b, h⟩ := four K hK
  refine ⟨(K : Set G).toFinset, ?_, Set.coe_toFinset _⟩
  have c : (K : Set G).toFinset.card = 4 := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]; exact hK
  have sub : (K : Set G).toFinset ⊆ {1, (a : G), (b : G), (a : G) * b} := by
    intro x hx
    rw [Set.mem_toFinset] at hx
    rcases h ⟨x, hx⟩ with e | e | e | e <;>
    · have := congrArg Subtype.val e
      simp only [Subgroup.coe_one, Subgroup.coe_mul] at this
      simp [this]
  have e := Finset.eq_of_subset_of_card_le sub (by rw [c]; exact Finset.card_le_four)
  rw [fours, Finset.mem_filter, Finset.mem_image]
  refine ⟨⟨(a, b), Finset.mem_univ _, e.symm⟩, c, fun x hx y hy => ?_⟩
  rw [Set.mem_toFinset] at hx hy ⊢
  exact K.mul_mem hx hy

lemma of_fours {G : Type*} [Group G] [Fintype G] [DecidableEq G] (s : Finset G)
    (hs : s ∈ fours G) : ∃ K : Subgroup G, (K : Set G) = s ∧ Nat.card K = 4 := by
  rw [fours, Finset.mem_filter, Finset.mem_image] at hs
  obtain ⟨⟨q, -, e⟩, c, cl⟩ := hs
  have one : (1 : G) ∈ s := by rw [← e]; simp
  have pw : ∀ x ∈ s, ∀ k : ℕ, x ^ k ∈ s := by
    intro x hx k
    induction k with
    | zero => simpa using one
    | succ k ih => rw [pow_succ]; exact cl _ ih _ hx
  let K : Subgroup G :=
    { carrier := s
      one_mem' := one
      mul_mem' := fun ha hb => cl _ ha _ hb
      inv_mem' := fun {x} hx => by
        have : x⁻¹ = x ^ (orderOf x - 1) := by
          apply inv_eq_of_mul_eq_one_right
          rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
        rw [this]; exact pw x hx _ }
  refine ⟨K, rfl, ?_⟩
  change Nat.card (s : Set G) = 4
  rw [Nat.card_coe_set_eq, ncard_coe_finset, c]

lemma card_fours (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Nat.card {K : Subgroup G // Nat.card K = 4} = (fours G).card := by
  classical
  rw [← Nat.card_eq_finsetCard]
  have h : ∀ K : {K : Subgroup G // Nat.card K = 4}, (K.1 : Set G).toFinset ∈ fours G := by
    intro K
    obtain ⟨s, hs, e⟩ := mem_fours K.1 K.2
    have : (K.1 : Set G).toFinset = s := by ext x; simp [← e]
    rw [this]; exact hs
  refine Nat.card_congr (Equiv.ofBijective (fun K => ⟨_, h K⟩) ⟨fun A B e => ?_, fun s => ?_⟩)
  · have := Set.toFinset_inj.mp (congrArg Subtype.val e)
    exact Subtype.ext (SetLike.coe_injective this)
  · obtain ⟨K, e, c⟩ := of_fours s.1 s.2
    refine ⟨⟨K, c⟩, Subtype.ext ?_⟩
    ext x
    change x ∈ (K : Set G).toFinset ↔ x ∈ s.1
    rw [Set.mem_toFinset, e, Finset.mem_coe]

/-- The count of subgroups of order four from a list of generating pairs, checked in two halves. -/
lemma card_fours_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G] (P : Finset (G × G)) (n : ℕ)
    (all : ∀ a b : G, ({1, a, b, a * b} : Finset G).card = 4 →
      (∀ x ∈ ({1, a, b, a * b} : Finset G), ∀ y ∈ ({1, a, b, a * b} : Finset G),
        x * y ∈ ({1, a, b, a * b} : Finset G)) →
      ∃ q ∈ P, ({1, a, b, a * b} : Finset G) = {1, q.1, q.2, q.1 * q.2})
    (each : ∀ q ∈ P, ({1, q.1, q.2, q.1 * q.2} : Finset G).card = 4 ∧
      ∀ x ∈ ({1, q.1, q.2, q.1 * q.2} : Finset G), ∀ y ∈ ({1, q.1, q.2, q.1 * q.2} : Finset G),
        x * y ∈ ({1, q.1, q.2, q.1 * q.2} : Finset G))
    (hn : (P.image fun q => ({1, q.1, q.2, q.1 * q.2} : Finset G)).card = n) :
    Nat.card {K : Subgroup G // Nat.card K = 4} = n := by
  have e : fours G = P.image fun q => ({1, q.1, q.2, q.1 * q.2} : Finset G) := by
    ext s
    rw [fours, Finset.mem_filter, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨a, b⟩, -, rfl⟩, c, cl⟩
      obtain ⟨q, hq, e⟩ := all a b c cl
      exact ⟨q, hq, e.symm⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, Finset.mem_univ _, rfl⟩, each q hq⟩
  rw [card_fours, e, hn]

/-- Elements of prime order `q`, counted through the subgroups of order `q`. -/
lemma primeCount (G : Type*) [Group G] [Finite G] (q : ℕ) [hq : Fact q.Prime] :
    Nat.card {g : G // orderOf g = q} =
      Nat.card {K : Subgroup G // Nat.card K = q} * (q - 1) := by
  classical
  have := Fintype.ofFinite {K : Subgroup G // Nat.card K = q}
  let f : {g : G // orderOf g = q} →
      Σ K : {K : Subgroup G // Nat.card K = q}, {x : K.1 // x ≠ 1} :=
    fun g => ⟨⟨zpowers g.1, by rw [Nat.card_zpowers, g.2]⟩, ⟨g.1, mem_zpowers _⟩, fun e => by
      have : g.1 = 1 := congrArg Subtype.val e
      have h := g.2
      rw [this, orderOf_one] at h
      exact hq.out.one_lt.ne h⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b h
      exact Subtype.ext (congrArg
        (fun z : Σ K : {K : Subgroup G // Nat.card K = q}, {x : K.1 // x ≠ 1} => (z.2.1 : G)) h)
    · rintro ⟨⟨K, hK⟩, ⟨x, hx⟩⟩
      have o : orderOf (x : G) = q := by
        rw [Subgroup.orderOf_coe]
        have d : orderOf x ∣ q := hK ▸ orderOf_dvd_natCard x
        rcases (Nat.dvd_prime hq.out).mp d with h | h
        · exact absurd (orderOf_eq_one_iff.mp h) hx
        · exact h
      have e : zpowers (x : G) = K := by
        refine eq_of_le_of_card_ge (zpowers_le.mpr x.2) ?_
        rw [Nat.card_zpowers, o]; exact hK.le
      have aux : ∀ (K' : {K : Subgroup G // Nat.card K = q}) (y : {x : K'.1 // x ≠ 1}),
          K'.1 = K → ((y.1 : K'.1) : G) = x →
          (⟨K', y⟩ : Σ K : {K : Subgroup G // Nat.card K = q}, {x : K.1 // x ≠ 1}) =
            ⟨⟨K, hK⟩, ⟨x, hx⟩⟩ := by
        rintro ⟨K', h'⟩ ⟨y, hy⟩ rfl e2
        obtain rfl : y = x := Subtype.ext e2
        rfl
      exact ⟨⟨x, o⟩, aux _ _ e rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f bij), Nat.card_sigma]
  have each : ∀ K : {K : Subgroup G // Nat.card K = q}, Nat.card {x : K.1 // x ≠ 1} = q - 1 := by
    intro K
    have := Fintype.ofFinite K.1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, K.2]
  simp only [each, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]

lemma primeCount' (G : Type*) [Group G] [Fintype G] [DecidableEq G] (q s c : ℕ) [hq : Fact q.Prime]
    (hc : (Finset.univ.filter fun g : G => g ^ q = 1 ∧ g ≠ 1).card = c) (hs : s * (q - 1) = c) :
    Nat.card {K : Subgroup G // Nat.card K = q} = s := by
  have h := primeCount G q
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun g : G => orderOf_eq_prime_iff)),
    Nat.card_eq_fintype_card, Fintype.card_subtype, hc, ← hs] at h
  have := hq.out.two_le
  exact (Nat.eq_of_mul_eq_mul_right (by omega) h).symm

/-! ### Exercise 10 -/

def mat (x y z : ZMod 2) : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, x, y; 0, 1, z; 0, 0, 1]

lemma mat_mul (a b c d e f : ZMod 2) :
    mat a b c * mat d e f = mat (a + d) (e + a * f + b) (c + f) := by
  revert a b c d e f; decide

lemma mat_inv (a b c : ZMod 2) : mat a b c * mat a (a * c + b) c = 1 := by
  revert a b c; decide

/-- The upper unitriangular matrices. -/
def uni : Subgroup (GL (Fin 3) (ZMod 2)) where
  carrier := {A | ∃ x y z, (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) = mat x y z}
  one_mem' := ⟨0, 0, 0, by rw [Units.val_one]; decide⟩
  mul_mem' := by
    rintro A B ⟨a, b, c, ha⟩ ⟨d, e, f, hb⟩
    exact ⟨_, _, _, by rw [Units.val_mul, ha, hb, mat_mul]⟩
  inv_mem' := by
    rintro A ⟨a, b, c, ha⟩
    exact ⟨a, a * c + b, c, Units.inv_eq_of_mul_eq_one_right (by rw [ha, mat_inv])⟩

def permMat : Equiv.Perm (Fin 3) →* Matrix (Fin 3) (Fin 3) (ZMod 2) where
  toFun σ := Matrix.of fun j i => if j = σ i then 1 else 0
  map_one' := by decide
  map_mul' := by decide

def permGL : Equiv.Perm (Fin 3) →* GL (Fin 3) (ZMod 2) := permMat.toHomUnits

def gGL : GL (Fin 3) (ZMod 2) :=
  ⟨!![1, 0, 1; 1, 0, 0; 0, 1, 0], !![0, 1, 0; 0, 0, 1; 1, 1, 0], by decide, by decide⟩

/-- `x.grp.sylow.existence.10.solution`. -/
theorem ex10 :
    (∀ σ i, (permGL σ : Matrix (Fin 3) (Fin 3) (ZMod 2)).mulVec (Pi.single i 1) =
      Pi.single (σ i) 1) ∧
    Function.Injective permGL ∧
    Nat.card (GL (Fin 3) (ZMod 2)) = 168 ∧ Nat.card uni = 8 ∧
    (∀ σ, permGL σ ∈ uni ↔ σ = 1) ∧
    (gGL : Matrix (Fin 3) (Fin 3) (ZMod 2)) = !![1, 0, 1; 1, 0, 0; 0, 1, 0] ∧
    ((gGL⁻¹ * permGL (Equiv.swap 0 1) * gGL : GL (Fin 3) (ZMod 2)) :
      Matrix (Fin 3) (Fin 3) (ZMod 2)) = !![1, 0, 1; 0, 1, 0; 0, 0, 1] ∧
    (∀ σ, permGL σ ∈ uni.map (MulAut.conj gGL).toMonoidHom ↔ σ = 1 ∨ σ = Equiv.swap 0 1) ∧
    Nat.card ((uni.map (MulAut.conj gGL).toMonoidHom).comap permGL) = 2 := by
  have vec : ∀ σ i, (permMat σ).mulVec (Pi.single i 1) = Pi.single (σ i) 1 := by decide
  have inj : Function.Injective permMat := by decide
  have b : ∀ σ, (∃ x y z, permMat σ = mat x y z) ↔ σ = 1 := by decide
  have c : ∀ σ, (∃ x y z, (!![0, 1, 0; 0, 0, 1; 1, 1, 0] : Matrix (Fin 3) (Fin 3) (ZMod 2)) *
      permMat σ * !![1, 0, 1; 1, 0, 0; 0, 1, 0] = mat x y z) ↔ σ = 1 ∨ σ = Equiv.swap 0 1 := by
    decide
  have mem : ∀ σ, permGL σ ∈ uni.map (MulAut.conj gGL).toMonoidHom ↔
      σ = 1 ∨ σ = Equiv.swap 0 1 := by
    intro σ
    have : (uni.map (MulAut.conj gGL).toMonoidHom) =
        uni.map (MulAut.conj gGL : GL (Fin 3) (ZMod 2) ≃* GL (Fin 3) (ZMod 2)).toMonoidHom := rfl
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    exact c σ
  refine ⟨vec, fun x y h => inj (congrArg Units.val h), ?_, ?_, b, rfl, by decide, mem, ?_⟩
  · rw [Matrix.card_GL_field]; simp [Fin.prod_univ_three, ZMod.card]
  · have m : ∀ q : ZMod 2 × ZMod 2 × ZMod 2, mat q.1 q.2.1 q.2.2 *
        mat q.1 (q.1 * q.2.2 + q.2.1) q.2.2 = 1 := fun q => mat_inv _ _ _
    have m' : ∀ q : ZMod 2 × ZMod 2 × ZMod 2,
        mat q.1 (q.1 * q.2.2 + q.2.1) q.2.2 * mat q.1 q.2.1 q.2.2 = 1 := by decide
    let f : ZMod 2 × ZMod 2 × ZMod 2 → uni := fun q =>
      ⟨⟨mat q.1 q.2.1 q.2.2, _, m q, m' q⟩, q.1, q.2.1, q.2.2, rfl⟩
    have bij : Function.Bijective f := by
      constructor
      · intro a b h
        have e : mat a.1 a.2.1 a.2.2 = mat b.1 b.2.1 b.2.2 :=
          congrArg (fun A : uni => (A.1 : Matrix (Fin 3) (Fin 3) (ZMod 2))) h
        have : ∀ a b : ZMod 2 × ZMod 2 × ZMod 2,
            mat a.1 a.2.1 a.2.2 = mat b.1 b.2.1 b.2.2 → a = b := by decide
        exact this a b e
      · rintro ⟨A, x, y, z, h⟩
        exact ⟨(x, y, z), Subtype.ext (Units.ext h.symm)⟩
    rw [← Nat.card_congr (Equiv.ofBijective f bij)]
    simp [ZMod.card]
  · have : (uni.map (MulAut.conj gGL).toMonoidHom).comap permGL = zpowers (Equiv.swap 0 1) := by
      ext σ
      rw [Subgroup.mem_comap, mem]
      have z : ∀ τ : Equiv.Perm (Fin 3), (∃ k : Fin 2, (Equiv.swap 0 1) ^ (k : ℕ) = τ) ↔
          τ = 1 ∨ τ = Equiv.swap 0 1 := by decide
      constructor
      · intro h
        obtain ⟨k, hk⟩ := (z σ).mpr h
        exact hk ▸ pow_mem (mem_zpowers _) _
      · rintro ⟨k, rfl⟩
        have two : (Equiv.swap (0 : Fin 3) 1) ^ (2 : ℤ) = 1 := by decide
        rcases Int.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
        · left
          change (Equiv.swap (0 : Fin 3) 1) ^ k = 1
          rw [hj, ← two_mul, zpow_mul, two, one_zpow]
        · right
          change (Equiv.swap (0 : Fin 3) 1) ^ k = _
          rw [hj, zpow_add, zpow_mul, two, one_zpow, one_mul, zpow_one]
    rw [this, Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)

/-! ### Exercise 11 -/

set_option maxRecDepth 20000 in
/-- `x.grp.sylow.existence.11.solution`. -/
theorem ex11 :
    (∀ (G : Type u) [Group G], Nat.card G = 200 → ∃ H : Subgroup G, Nat.card H = 8) ∧
    (Nat.card (Multiplicative (ZMod 8 × ZMod 5 × ZMod 5)) = 200 ∧
      (∀ g : Multiplicative (ZMod 8 × ZMod 5 × ZMod 5), g ^ 40 = 1) ∧
      ∀ g : Multiplicative (ZMod 8 × ZMod 5 × ZMod 5), orderOf g ≠ 25) ∧
    (∀ (G : Type u) [Group G], Nat.card G = 200 →
      (∃! H : Subgroup G, Nat.card H = 25) ∧ ∀ H : Subgroup G, Nat.card H = 25 → H.Normal) ∧
    (Nat.card (DihedralGroup 100) = 200 ∧
      (∃ P : Subgroup (DihedralGroup 100), Nat.card P = 8 ∧
        (∀ x, x ∈ P ↔ ∃ i : Fin 4, x = .r (25 * (i : ℕ)) ∨ x = .sr (25 * (i : ℕ))) ∧
        P.map (MulAut.conj (DihedralGroup.r 1 : DihedralGroup 100)).toMonoidHom ≠ P) ∧
      ∀ H : Subgroup (DihedralGroup 100), Nat.card H = 8 → ¬ H.Normal) := by
  have f2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have f5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ h
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    exact Sylow.exists_subgroup_card_pow_prime 2 (n := 3) (by rw [h]; norm_num)
  · have c : Nat.card (Multiplicative (ZMod 8 × ZMod 5 × ZMod 5)) = 200 := by
      rw [Nat.card_congr Multiplicative.toAdd]; simp
    have p : ∀ g : Multiplicative (ZMod 8 × ZMod 5 × ZMod 5), g ^ 40 = 1 := by
      intro g
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one]
      have h8 : (40 : ZMod 8) = 0 := rfl
      have h5 : (40 : ZMod 5) = 0 := rfl
      ext <;> simp [h8, h5]
    refine ⟨c, p, fun g e => ?_⟩
    have := orderOf_dvd_of_pow_eq_one (p g)
    rw [e] at this
    norm_num at this
  · intro G _ h
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have f : (Nat.card G).factorization 5 = 2 :=
      fac Nat.prime_five (m := 8) (by rw [h]; norm_num) (by norm_num)
    have card (P : Sylow 5 G) : Nat.card (P : Subgroup G) = 25 := by
      rw [P.card_eq_multiplicity, f]; norm_num
    have one : Nat.card (Sylow 5 G) = 1 := by
      obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 5 G))
      have d := P.card_dvd_index
      have i := (P : Subgroup G).card_mul_index
      rw [card P, h] at i
      have i8 : (P : Subgroup G).index = 8 := by omega
      rw [i8] at d
      have md : Nat.card (Sylow 5 G) % 5 = 1 := card_sylow_modEq_one 5 G
      have le := Nat.le_of_dvd (by norm_num) d
      generalize Nat.card (Sylow 5 G) = s at *
      interval_cases s <;> omega
    have : Subsingleton (Sylow 5 G) := (Nat.card_eq_one_iff_unique.mp one).1
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 5 G))
    have uniq (H : Subgroup G) (hH : Nat.card H = 25) : H = P := by
      have e := Subsingleton.elim (Sylow.ofCard H (by rw [hH, f]; norm_num)) P
      exact congrArg Sylow.toSubgroup e
    have nP : (P : Subgroup G).Normal := by
      have : Finite (Sylow 5 G) := inferInstance
      exact Sylow.normal_of_subsingleton P
    exact ⟨⟨P, card P, fun H hH => uniq H hH⟩, fun H hH => (uniq H hH) ▸ nP⟩
  · have c : Nat.card (DihedralGroup 100) = 200 := by rw [DihedralGroup.nat_card]
    have f : (Nat.card (DihedralGroup 100)).factorization 2 = 3 :=
      fac Nat.prime_two (m := 25) (by rw [c]; norm_num) (by norm_num)
    have not : ∀ H : Subgroup (DihedralGroup 100), Nat.card H = 8 → ¬ H.Normal := by
      intro H hH nH
      let P : Sylow 2 (DihedralGroup 100) := Sylow.ofCard H (by rw [hH, f]; norm_num)
      have uq := Sylow.unique_of_normal P nH
      have all : ∀ i : ZMod 100, DihedralGroup.sr i ∈ H := by
        intro i
        have pg : IsPGroup 2 (zpowers (DihedralGroup.sr i)) := by
          refine IsPGroup.of_card (n := 1) ?_
          rw [Nat.card_zpowers, DihedralGroup.orderOf_sr, pow_one]
        obtain ⟨Q, hQ⟩ := pg.exists_le_sylow
        have : Q = P := Subsingleton.elim _ _
        rw [this] at hQ
        exact hQ (mem_zpowers _)
      have inj : Function.Injective (fun i => (⟨DihedralGroup.sr i, all i⟩ : H)) :=
        fun a b h => DihedralGroup.sr.inj (congrArg Subtype.val h)
      have := Nat.card_le_card_of_injective _ inj
      rw [hH, Nat.card_zmod] at this
      omega
    let P : Subgroup (DihedralGroup 100) :=
      { carrier := {x | ∃ i : Fin 4, x = .r (25 * (i : ℕ)) ∨ x = .sr (25 * (i : ℕ))}
        one_mem' := ⟨0, Or.inl (by decide)⟩
        mul_mem' := by
          have k : ∀ i j : Fin 4, ∀ a ∈ [DihedralGroup.r (25 * (i : ℕ) : ZMod 100), .sr (25 * (i : ℕ))],
              ∀ b ∈ [DihedralGroup.r (25 * (j : ℕ) : ZMod 100), .sr (25 * (j : ℕ))],
              ∃ l : Fin 4, a * b = .r (25 * (l : ℕ)) ∨ a * b = .sr (25 * (l : ℕ)) := by decide
          rintro a b ⟨i, hi⟩ ⟨j, hj⟩
          exact k i j a (by simpa using hi) b (by simpa using hj)
        inv_mem' := by
          have k : ∀ i : Fin 4, ∀ a ∈ [DihedralGroup.r (25 * (i : ℕ) : ZMod 100), .sr (25 * (i : ℕ))],
              ∃ l : Fin 4, a⁻¹ = .r (25 * (l : ℕ)) ∨ a⁻¹ = .sr (25 * (l : ℕ)) := by decide
          rintro a ⟨i, hi⟩
          exact k i a (by simpa using hi) }
    have cP : Nat.card P = 8 := by
      let g : Fin 4 ⊕ Fin 4 → P :=
        Sum.elim (fun i => ⟨.r (25 * (i : ℕ)), i, Or.inl rfl⟩)
          (fun i => ⟨.sr (25 * (i : ℕ)), i, Or.inr rfl⟩)
      have bij : Function.Bijective g := by
        constructor
        · have : Function.Injective (fun s => (g s).1) := by
            unfold Function.Injective; decide
          exact fun a b h => this (congrArg Subtype.val h)
        · rintro ⟨x, i, rfl | rfl⟩
          · exact ⟨.inl i, rfl⟩
          · exact ⟨.inr i, rfl⟩
      rw [← Nat.card_congr (Equiv.ofBijective g bij)]
      simp
    refine ⟨c, ⟨P, cP, fun x => Iff.rfl, fun e => ?_⟩, not⟩
    have s0 : DihedralGroup.sr 0 ∈ P := ⟨0, Or.inr (by decide)⟩
    have : (MulAut.conj (DihedralGroup.r 1 : DihedralGroup 100)) (.sr 0) ∈ P := by
      rw [← e]; exact ⟨_, s0, rfl⟩
    have out : ∀ i : Fin 4,
        ¬ ((MulAut.conj (DihedralGroup.r 1 : DihedralGroup 100)) (.sr 0) = .r (25 * (i : ℕ)) ∨
          (MulAut.conj (DihedralGroup.r 1 : DihedralGroup 100)) (.sr 0) = .sr (25 * (i : ℕ))) := by
      simp only [MulAut.conj_apply]; decide
    obtain ⟨i, hi⟩ := this
    exact out i hi

/-! ### Exercise 12 -/

set_option maxRecDepth 20000 in
/-- `x.grp.sylow.existence.12.solution`. -/
theorem ex12 :
    (Nat.card (DihedralGroup 6) = 12 ∧
      Nat.card {K : Subgroup (DihedralGroup 6) // Nat.card K = 4} = 3 ∧
      (∀ K : Subgroup (DihedralGroup 6), Nat.card K = 4 → ¬ IsCyclic K ∧ ¬ K.Normal ∧
        ∃ i : Fin 3, (K : Set (DihedralGroup 6)) =
          {1, .r 3, .sr (i : ℕ), .sr ((i : ℕ) + 3)}) ∧
      (∀ i : Fin 3, ∃ K : Subgroup (DihedralGroup 6), Nat.card K = 4 ∧
        (K : Set (DihedralGroup 6)) = {1, .r 3, .sr (i : ℕ), .sr ((i : ℕ) + 3)})) ∧
    (∀ (G : Type u) [Group G], Nat.card G = 12 →
      Nat.card {K : Subgroup G // Nat.card K = 4} ≠ 2 ∧
      (Nat.card {K : Subgroup G // Nat.card K = 4} = 1 ∨
        Nat.card {K : Subgroup G // Nat.card K = 4} = 3)) := by
  constructor
  · have shape : ∀ s ∈ fours (DihedralGroup 6), ∃ i : Fin 3,
        s = {1, .r 3, .sr (i : ℕ), .sr ((i : ℕ) + 3)} := by decide
    have each : ∀ i : Fin 3,
        ({1, .r 3, .sr (i : ℕ), .sr ((i : ℕ) + 3)} : Finset (DihedralGroup 6)) ∈
          fours (DihedralGroup 6) := by decide
    refine ⟨by rw [DihedralGroup.nat_card], ?_, fun K hK => ?_, fun i => ?_⟩
    · rw [card_fours]; decide
    · obtain ⟨s, hs, e⟩ := mem_fours K hK
      obtain ⟨i, rfl⟩ := shape s hs
      simp only [Finset.coe_insert, Finset.coe_singleton] at e
      refine ⟨?_, ?_, i, e.symm⟩
      · intro cy
        obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := K)
        rw [hK, ← Subgroup.orderOf_coe] at hg
        have o4 : ∀ x : DihedralGroup 6, x ^ 4 = 1 → x ^ 2 = 1 := by decide
        have h4 : (g : DihedralGroup 6) ^ 4 = 1 := hg ▸ pow_orderOf_eq_one _
        have := orderOf_dvd_of_pow_eq_one (o4 _ h4)
        rw [hg] at this
        exact absurd (Nat.le_of_dvd (by norm_num) this) (by norm_num)
      · intro nK
        have m : DihedralGroup.sr (i : ℕ) ∈ K := by
          rw [← SetLike.mem_coe, ← e]; simp
        have := nK.conj_mem _ m (.r 1)
        rw [← SetLike.mem_coe, ← e] at this
        have out : ∀ i : Fin 3,
            (DihedralGroup.r 1 : DihedralGroup 6) * .sr (i : ℕ) * (DihedralGroup.r 1)⁻¹ ∉
              ({1, .r 3, .sr (i : ℕ), .sr ((i : ℕ) + 3)} : Finset (DihedralGroup 6)) := by decide
        exact out i (by simpa using this)
    · obtain ⟨K, e, c⟩ := of_fours _ (each i)
      exact ⟨K, c, by rw [e]; simp⟩
  · intro G _ h
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have f2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have f : (Nat.card G).factorization 2 = 2 :=
      fac Nat.prime_two (m := 3) (by rw [h]; norm_num) (by norm_num)
    have e : Sylow 2 G ≃ {K : Subgroup G // Nat.card K = 4} :=
      { toFun := fun P => ⟨P, by rw [P.card_eq_multiplicity, f]; norm_num⟩
        invFun := fun K => Sylow.ofCard K.1 (by rw [K.2, f]; norm_num)
        left_inv := fun P => by ext; rfl
        right_inv := fun K => rfl }
    rw [← Nat.card_congr e]
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 G))
    have d := P.card_dvd_index
    have i := (P : Subgroup G).card_mul_index
    rw [show Nat.card (P : Subgroup G) = 4 by rw [P.card_eq_multiplicity, f]; norm_num, h] at i
    have i3 : (P : Subgroup G).index = 3 := by omega
    rw [i3] at d
    have md : Nat.card (Sylow 2 G) % 2 = 1 := card_sylow_modEq_one 2 G
    have le := Nat.le_of_dvd (by norm_num) d
    generalize Nat.card (Sylow 2 G) = s at *
    interval_cases s <;> omega

/-! ### Exercise 14 -/

/-- Part (a) of `x.grp.sylow.existence.14.solution`. -/
theorem ex14a (G : Type u) [Group G] [Finite G] (p : ℕ) (hp : p.Prime) (hd : p ∣ Nat.card G)
    (P : Subgroup G) (hP : Nat.card P = p ^ (Nat.card G).factorization p) :
    ∃ y : G, orderOf y = p := by
  have f : Fact p.Prime := ⟨hp⟩
  have n1 : (Nat.card G).factorization p ≠ 0 :=
    (hp.factorization_pos_of_dvd Nat.card_pos.ne' hd).ne'
  have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (hP ▸ Nat.one_lt_pow n1 hp.one_lt)
  obtain ⟨x, hx⟩ := exists_ne (1 : P)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp (hP ▸ orderOf_dvd_natCard x)
  have j1 : j ≠ 0 := by
    rintro rfl
    exact hx (orderOf_eq_one_iff.mp (by simpa using hj))
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero j1
  refine ⟨(x : G) ^ p ^ i, orderOf_eq_prime ?_ ?_⟩
  · rw [← pow_mul, ← pow_succ, ← Nat.succ_eq_add_one, ← hj, ← Subgroup.orderOf_coe,
      pow_orderOf_eq_one]
  · intro e
    have e' : x ^ p ^ i = 1 := Subtype.ext (by simpa using e)
    have := orderOf_dvd_of_pow_eq_one e'
    rw [hj, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at this
    omega

/-! ### Exercise 15 and 16 -/

/-- `x.grp.sylow.existence.15.solution`. -/
theorem ex15 (G : Type u) [Group G] [Finite G] (p n m : ℕ) (hp : p.Prime)
    (hG : Nat.card G = p ^ n * m) (hm : ¬ p ∣ m) (P : Subgroup G) (hP : Nat.card P = p ^ n) :
    (∀ T : Subgroup G, IsPGroup p T → ∃ g : G, T ≤ P.map (MulAut.conj g).toMonoidHom) ∧
    (∀ Q R : Subgroup G, Nat.card Q = p ^ n → Nat.card R = p ^ n →
      ∃ g : G, R = Q.map (MulAut.conj g).toMonoidHom) := by
  have f : Fact p.Prime := ⟨hp⟩
  have main : ∀ P : Subgroup G, Nat.card P = p ^ n → ∀ T : Subgroup G, IsPGroup p T →
      ∃ g : G, T ≤ P.map (MulAut.conj g).toMonoidHom := by
    intro P hP T hT
    have idx : P.index = m := by
      have := P.card_mul_index
      rw [hP, hG] at this
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) this
    have nd : ¬ p ∣ Nat.card (G ⧸ P) := by rw [← Subgroup.index, idx]; exact hm
    obtain ⟨x, hx⟩ := hT.nonempty_fixed_point_of_prime_not_dvd_card (G ⧸ P) nd
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    refine ⟨g, fun t ht => ?_⟩
    have h : ((t * g : G) : G ⧸ P) = (g : G ⧸ P) := hx ⟨t, ht⟩
    rw [eq_comm, QuotientGroup.eq] at h
    refine ⟨g⁻¹ * (t * g), h, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]
  refine ⟨main P hP, fun Q R hQ hR => ?_⟩
  obtain ⟨g, hg⟩ := main Q hQ R (IsPGroup.of_card hR)
  refine ⟨g, eq_of_le_of_card_ge hg ?_⟩
  rw [card_map_of_injective (MulAut.conj g).injective, hQ, hR]

/-- `x.grp.sylow.existence.16.solution`. -/
theorem ex16 (G : Type u) [Group G] [Finite G] (p n m : ℕ) (hp : p.Prime)
    (hG : Nat.card G = p ^ n * m) (hm : ¬ p ∣ m) (P : Subgroup G) (hP : Nat.card P = p ^ n)
    (H : Subgroup G) :
    (∃ g : G, P.map (MulAut.conj g).toMonoidHom ≤ H) ↔ ¬ p ∣ H.index := by
  have f : Fact p.Prime := ⟨hp⟩
  have card (g : G) : Nat.card (P.map (MulAut.conj g).toMonoidHom) = p ^ n := by
    rw [card_map_of_injective (MulAut.conj g).injective, hP]
  constructor
  · rintro ⟨g, hg⟩ d
    have h := index_dvd_of_le hg
    have i := (P.map (MulAut.conj g).toMonoidHom).card_mul_index
    rw [card, hG] at i
    rw [Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) i] at h
    exact hm (d.trans h)
  · intro nd
    have i := H.card_mul_index
    rw [hG] at i
    have dH : p ^ n ∣ Nat.card H := by
      have : p ^ n ∣ Nat.card H * H.index := i ▸ dvd_mul_right _ _
      exact (Nat.Coprime.pow_left n (hp.coprime_iff_not_dvd.mpr nd)).dvd_of_dvd_mul_right this
    obtain ⟨Q, hQ⟩ := Sylow.exists_subgroup_card_pow_prime (G := H) p dH
    have cQ : Nat.card (Q.map H.subtype) = p ^ n := by
      rw [card_map_of_injective H.subtype_injective, hQ]
    obtain ⟨g, hg⟩ := (ex15 G p n m hp hG hm P hP).2 P (Q.map H.subtype) hP cQ
    exact ⟨g, hg ▸ map_subtype_le Q⟩

/-! ### Exercise 17 -/

/-- `x.grp.sylow.existence.17.solution`. -/
theorem ex17 (p n m k : ℕ) (hp : p.Prime) (hm : ¬ p ∣ m) (hk : k ≤ n) :
    ((p ^ n * m).choose (p ^ k) : ℚ) =
      (p : ℚ) ^ (n - k) * m *
        ∏ i ∈ Finset.Ico 1 (p ^ k), (((p ^ n * m : ℕ) : ℚ) - i) / i ∧
    (∀ i, 1 ≤ i → i < p ^ k →
      multiplicity p (p ^ n * m - i) = multiplicity p i ∧
      p ∣ (p ^ n * m - i) / p ^ multiplicity p i + i / p ^ multiplicity p i) ∧
    multiplicity p ((p ^ n * m).choose (p ^ k)) = n - k ∧
    (p ^ n * m).choose (p ^ n) ≡ m [MOD p] ∧
    ¬ p ∣ (p ^ n * m - 1).choose (p ^ k - 1) ∧
    (p ^ n * m - 1).choose (p ^ n - 1) ≡ 1 [MOD p] := by
  have f : Fact p.Prime := ⟨hp⟩
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => hm (e ▸ dvd_zero p)
  have N0 : 0 < p ^ n * m := Nat.mul_pos (pow_pos hp.pos _) m0
  have le (j : ℕ) (hj : j ≤ n) : p ^ j ≤ p ^ n * m :=
    (Nat.pow_le_pow_right hp.pos hj).trans (Nat.le_mul_of_pos_right _ m0)
  -- the absorption identity
  have absorb (j : ℕ) (hj : j ≤ n) : (p ^ n * m).choose (p ^ j) =
      p ^ (n - j) * m * (p ^ n * m - 1).choose (p ^ j - 1) := by
    have h := Nat.add_one_mul_choose_eq (p ^ n * m - 1) (p ^ j - 1)
    rw [Nat.sub_add_cancel N0, Nat.sub_add_cancel (pow_pos hp.pos j)] at h
    have s : p ^ n = p ^ j * p ^ (n - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos j)
    rw [← h]
    conv_lhs => arg 1; rw [s]
    ring
  have b := binomial (p := p) (n := n) (m := m) (k := k) hp m0 hk
  have bn := binomial (p := p) (n := n) (m := m) (k := n) hp m0 le_rfl
  have val : multiplicity p ((p ^ n * m).choose (p ^ k)) = n - k := by
    have h := b.2.2 hm
    have c0 : (p ^ n * m).choose (p ^ k) ≠ 0 := (Nat.choose_pos (le k hk)).ne'
    have a := (multiplicity_dvd_iff_le c0).mp h.1
    have c := mt (multiplicity_dvd_iff_le (p := p) (n := n - k + 1) c0).mpr h.2.1
    omega
  have Q (j : ℕ) (hj : j ≤ n) : ¬ p ∣ (p ^ n * m - 1).choose (p ^ j - 1) := by
    intro d
    have h := (binomial (p := p) (n := n) (m := m) (k := j) hp m0 hj).2.2 hm
    apply h.2.1
    rw [absorb j hj, pow_succ, mul_assoc]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right d _)
  have prod : ∀ r, r < p ^ n * m → ((p ^ n * m - 1).choose r : ℚ) =
      ∏ i ∈ Finset.Ico 1 (r + 1), (((p ^ n * m : ℕ) : ℚ) - i) / i := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      intro hr
      rw [Finset.prod_Ico_succ_top (by omega), ← ih (by omega)]
      have h := Nat.choose_succ_right_eq (p ^ n * m - 1) r
      have h' := congrArg (fun x : ℕ => (x : ℚ)) h
      simp only [Nat.cast_mul] at h'
      rw [Nat.cast_sub (by omega : r ≤ p ^ n * m - 1), Nat.cast_sub N0] at h'
      have r0 : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [mul_div_assoc', eq_div_iff r0, h']
      push_cast; ring
  refine ⟨?_, ?_, val, bn.2.1, Q k hk, ?_⟩
  · have h := prod (p ^ k - 1) (by have := le k hk; have := pow_pos hp.pos k; omega)
    rw [Nat.sub_add_cancel (pow_pos hp.pos k)] at h
    rw [← h, absorb k hk]
    push_cast; ring
  · intro i i1 ik
    have i0 : i ≠ 0 := by omega
    have vk : multiplicity p i < k := by
      have h := Nat.le_of_dvd (by omega) (pow_multiplicity_dvd p i)
      exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (h.trans_lt ik)
    set v := multiplicity p i with hv
    have dN : p ^ (v + 1) ∣ p ^ n * m := dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
    have iN : i < p ^ n * m := ik.trans_le (le k hk)
    have d1 : p ^ v ∣ p ^ n * m - i :=
      Nat.dvd_sub ((pow_dvd_pow p (Nat.le_succ v)).trans dN) (pow_multiplicity_dvd p i)
    have d2 : ¬ p ^ (v + 1) ∣ p ^ n * m - i := by
      intro d
      have : p ^ (v + 1) ∣ i := by
        have := Nat.dvd_sub dN d
        rwa [Nat.sub_sub_self iN.le] at this
      exact pow_succ_multiplicity_not_dvd i0 this
    have s0 : p ^ n * m - i ≠ 0 := by omega
    have a := (multiplicity_dvd_iff_le s0).mp d1
    have c := mt (multiplicity_dvd_iff_le (p := p) (n := v + 1) s0).mpr d2
    refine ⟨by omega, ?_⟩
    rw [← Nat.add_div_of_dvd_right d1, Nat.sub_add_cancel iN.le]
    apply Nat.dvd_div_of_mul_dvd
    rw [← pow_succ]; exact dN
  · have h := bn.2.1
    rw [absorb n le_rfl, Nat.sub_self, pow_zero, one_mul] at h
    have h' : m * (p ^ n * m - 1).choose (p ^ n - 1) ≡ m * 1 [MOD p] := by simpa using h
    exact Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hm) h'

/-! ### Exercise 18 -/

open scoped Classical in
/-- The number of orbits, of prime-to-`p` size, on the subsets with `d` elements. -/
noncomputable def good (G : Type*) [Group G] (p d : ℕ) : ℕ :=
  Nat.card {ω : orbitRel.Quotient G (powersetCard G d) // ¬ p ∣ Nat.card ω.orbit}

open scoped Classical in
theorem wielandtOrbits (G : Type*) [Group G] [Finite G] (p n m : ℕ) (hp : p.Prime)
    (hG : Nat.card G = p ^ n * m) (hm : ¬ p ∣ m) :
    (∀ S : powersetCard G (p ^ n),
      (¬ p ∣ Nat.card (orbit G S) ↔ Nat.card (stabilizer G S) = p ^ n) ∧
      (¬ p ∣ Nat.card (orbit G S) ↔ Nat.card (orbit G S) = m) ∧
      (Nat.card (stabilizer G S) = p ^ n ↔
        ∃ (L : Subgroup G) (s : G), Nat.card L = p ^ n ∧ (S : Set G) = right L s)) ∧
    (∀ ω : orbitRel.Quotient G (powersetCard G (p ^ n)), ¬ p ∣ Nat.card ω.orbit →
      Nat.card ω.orbit = m ∧
      ∃! K : Subgroup G, ∃ T ∈ ω.orbit, (T : Set G) = K) ∧
    (∀ K : Subgroup G, Nat.card K = p ^ n → ∀ T : powersetCard G (p ^ n), (T : Set G) = K →
      ¬ p ∣ Nat.card (orbit G T) ∧
      ∀ U : powersetCard G (p ^ n), U ∈ orbit G T ↔ ∃ g : G, (U : Set G) = g • (K : Set G)) ∧
    good G p (p ^ n) = Nat.card {K : Subgroup G // Nat.card K = p ^ n} ∧
    (∃ t, (p ^ n * m).choose (p ^ n) =
      Nat.card {K : Subgroup G // Nat.card K = p ^ n} * m + p * t) ∧
    Nat.card {K : Subgroup G // Nat.card K = p ^ n} ≡ 1 [MOD p] ∧
    (∀ [Fact p.Prime], Nat.card (Sylow p G) = Nat.card {K : Subgroup G // Nat.card K = p ^ n}) := by
  have q0 : 0 < p ^ n := pow_pos hp.pos n
  have m0 : m ≠ 0 := fun e => hm (e ▸ dvd_zero p)
  have key : ∀ S : powersetCard G (p ^ n),
      (¬ p ∣ Nat.card (orbit G S) ↔ Nat.card (stabilizer G S) = p ^ n) ∧
      (¬ p ∣ Nat.card (orbit G S) ↔ Nat.card (orbit G S) = m) := by
    intro S
    obtain ⟨j, hj, e⟩ := (Nat.dvd_prime_pow hp).mp (stabiliserOrder q0 S).1
    have o : Nat.card (orbit G S) = p ^ (n - j) * m := by
      have h := (stabilizer G S).card_mul_index
      rw [index_stabilizer, ← Nat.card_coe_set_eq, e, hG] at h
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j)
      rw [h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]
    have eq : ¬ p ∣ Nat.card (orbit G S) ↔ j = n := by
      rw [o]
      constructor
      · intro h
        by_contra c
        exact h (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _)
      · rintro rfl
        simpa using hm
    refine ⟨eq.trans ⟨fun h => h ▸ e, fun h => ?_⟩, eq.trans ?_⟩
    · exact Nat.pow_right_injective hp.two_le (e.symm.trans h)
    · rw [o]
      constructor
      · rintro rfl; simp
      · intro h
        have : p ^ (n - j) = 1 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero m0) (by rw [h, one_mul])
        rcases Nat.pow_eq_one.mp this with h1 | h1
        · exact absurd h1 hp.one_lt.ne'
        · omega
  have ofK (K : Subgroup G) (hK : Nat.card K = p ^ n) :
      ∃ T : powersetCard G (p ^ n), (T : Set G) = K := by
    have fin : (K : Set G).Finite := toFinite _
    refine ⟨⟨fin.toFinset, ?_⟩, fin.coe_toFinset⟩
    change fin.toFinset.card = p ^ n
    rw [← ncard_eq_toFinset_card _ fin, ← Nat.card_coe_set_eq]; exact hK
  have coe (g : G) (T : powersetCard G (p ^ n)) :
      ((g • T : powersetCard G (p ^ n)) : Set G) = g • (T : Set G) := Finset.coe_smul_finset _ _
  have ext' (A B : powersetCard G (p ^ n)) (h : (A : Set G) = B) : A = B :=
    Subtype.ext (Finset.coe_injective h)
  have stabK (K : Subgroup G) (hK : Nat.card K = p ^ n) (T : powersetCard G (p ^ n))
      (hT : (T : Set G) = K) : stabilizer G T = K :=
    ((stabiliserOrder q0 T).2.2 K 1 (by rw [hT]; simp [right])).symm
  have goodK (K : Subgroup G) (hK : Nat.card K = p ^ n) (T : powersetCard G (p ^ n))
      (hT : (T : Set G) = K) : ¬ p ∣ Nat.card (orbit G T) :=
    (key T).1.mpr (by rw [stabK K hK T hT, hK])
  have same (K L : Subgroup G) (hK : Nat.card K = p ^ n)
      (T U : powersetCard G (p ^ n)) (hT : (T : Set G) = K) (hU : (U : Set G) = L)
      (h : T ∈ orbit G U) : K = L := by
    obtain ⟨g, rfl⟩ := h
    simp only [coe] at hT
    rw [hU] at hT
    have : (1 : G) ∈ g • (L : Set G) := hT ▸ K.one_mem
    have gL : g ∈ L := by
      have := Set.mem_smul_set_iff_inv_smul_mem.mp this
      simpa using this
    apply SetLike.coe_injective
    rw [← hT]; exact smul_coe_set gL
  have ex (S : powersetCard G (p ^ n)) (h : ¬ p ∣ Nat.card (orbit G S)) :
      ∃ K : Subgroup G, Nat.card K = p ^ n ∧ ∃ T ∈ orbit G S, (T : Set G) = K := by
    obtain ⟨L, s, hL, e⟩ := (stabiliserOrder q0 S).2.1.mp ((key S).1.mp h)
    let K := L.map (MulAut.conj s⁻¹).toMonoidHom
    have hK : Nat.card K = p ^ n := by
      rw [card_map_of_injective (MulAut.conj s⁻¹).injective, hL]
    refine ⟨K, hK, s⁻¹ • S, ⟨s⁻¹, rfl⟩, ?_⟩
    rw [coe, e]
    ext x
    constructor
    · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
      exact ⟨l, hl, by simp [mul_assoc]⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨l * s, ⟨l, hl, rfl⟩, by simp [mul_assoc]⟩
  have orb (ω : orbitRel.Quotient G (powersetCard G (p ^ n))) :
      ∃ S : powersetCard G (p ^ n), ω = Quotient.mk'' S ∧ ω.orbit = orbit G S :=
    ⟨ω.out, (Quotient.out_eq' ω).symm,
      orbitRel.Quotient.orbit_eq_orbit_out ω Quotient.out_eq'⟩
  have part2 : ∀ ω : orbitRel.Quotient G (powersetCard G (p ^ n)), ¬ p ∣ Nat.card ω.orbit →
      Nat.card ω.orbit = m ∧ ∃! K : Subgroup G, ∃ T ∈ ω.orbit, (T : Set G) = K := by
    intro ω h
    obtain ⟨S, -, o⟩ := orb ω
    rw [o] at h ⊢
    refine ⟨(key S).2.mp h, ?_⟩
    obtain ⟨K, hK, T, hT, e⟩ := ex S h
    refine ⟨K, ⟨T, hT, e⟩, ?_⟩
    rintro L ⟨U, hU, eU⟩
    have UT : U ∈ orbit G T := by rw [orbit_eq_iff.mpr hT]; exact hU
    have TU : T ∈ orbit G U := mem_orbit_symm.mp UT
    exact (same K L hK T U e eU TU).symm
  have count : good G p (p ^ n) = Nat.card {K : Subgroup G // Nat.card K = p ^ n} := by
    symm
    choose T hT using fun K : {K : Subgroup G // Nat.card K = p ^ n} => ofK K.1 K.2
    have oq (S : powersetCard G (p ^ n)) :
        orbitRel.Quotient.orbit
          (Quotient.mk'' S : orbitRel.Quotient G (powersetCard G (p ^ n))) = orbit G S :=
      orbitRel.Quotient.orbit_mk S
    refine Nat.card_congr (Equiv.ofBijective
      (fun K => ⟨Quotient.mk'' (T K), by rw [oq]; exact goodK K.1 K.2 _ (hT K)⟩) ⟨?_, ?_⟩)
    · intro K L h
      have h' : T K ∈ orbit G (T L) := Quotient.eq''.mp (congrArg Subtype.val h)
      exact Subtype.ext (same K.1 L.1 K.2 _ _ (hT K) (hT L) h')
    · rintro ⟨ω, h⟩
      obtain ⟨S, eω, o⟩ := orb ω
      obtain ⟨K, hK, U, hU, e⟩ := ex S (o ▸ h)
      have : T ⟨K, hK⟩ = U := ext' _ _ ((hT ⟨K, hK⟩).trans e.symm)
      refine ⟨⟨K, hK⟩, Subtype.ext ?_⟩
      change Quotient.mk'' (T ⟨K, hK⟩) = ω
      rw [this, eω]
      exact Quotient.sound' hU
  have mod : Nat.card {K : Subgroup G // Nat.card K = p ^ n} ≡ 1 [MOD p] :=
    (sameCountAsCyclic G hp (hG ▸ dvd_mul_right _ _)).1
  refine ⟨fun S => ⟨(key S).1, (key S).2, (stabiliserOrder q0 S).2.1⟩, part2, ?_, count, ?_, mod, ?_⟩
  · intro K hK T hT
    refine ⟨goodK K hK T hT, fun U => ⟨?_, ?_⟩⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g, by simp only [coe, hT]⟩
    · rintro ⟨g, e⟩
      exact ⟨g, ext' _ _ (by simp only [coe, hT, e])⟩
  · have := Fintype.ofFinite (orbitRel.Quotient G (powersetCard G (p ^ n)))
    have total : (p ^ n * m).choose (p ^ n) =
        ∑ ω : orbitRel.Quotient G (powersetCard G (p ^ n)), Nat.card ω.orbit := by
      rw [← hG, ← powersetCard.card G (p ^ n), Nat.card_congr (selfEquivSigmaOrbits' G _),
        Nat.card_sigma]
    rw [total, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ω : orbitRel.Quotient G (powersetCard G (p ^ n)) => ¬ p ∣ Nat.card ω.orbit)]
    have a : ∑ ω ∈ Finset.univ.filter
        (fun ω : orbitRel.Quotient G (powersetCard G (p ^ n)) => ¬ p ∣ Nat.card ω.orbit),
        Nat.card ω.orbit = Nat.card {K : Subgroup G // Nat.card K = p ^ n} * m := by
      rw [Finset.sum_congr rfl (fun ω h => (part2 ω (Finset.mem_filter.mp h).2).1),
        Finset.sum_const, smul_eq_mul, ← count, good, Nat.card_eq_fintype_card,
        Fintype.card_subtype]
    have b : p ∣ ∑ ω ∈ Finset.univ.filter
        (fun ω : orbitRel.Quotient G (powersetCard G (p ^ n)) => ¬ ¬ p ∣ Nat.card ω.orbit),
        Nat.card ω.orbit :=
      Finset.dvd_sum (fun ω h => not_not.mp (Finset.mem_filter.mp h).2)
    obtain ⟨t, ht⟩ := b
    exact ⟨t, by rw [a, ht]⟩
  · intro _
    have f := fac hp hG hm
    exact Nat.card_congr
      { toFun := fun P => ⟨P, by rw [P.card_eq_multiplicity, f]⟩
        invFun := fun K => Sylow.ofCard K.1 (by rw [K.2, f])
        left_inv := fun P => by ext; rfl
        right_inv := fun K => rfl }

open scoped Classical in
lemma smaller (G : Type*) [Group G] [Finite G] (p n m k : ℕ) (hp : p.Prime)
    (hG : Nat.card G = p ^ n * m) (hk : k < n) :
    (∀ S : powersetCard G (p ^ k), p ^ (n - k) ∣ Nat.card (orbit G S)) ∧
    good G p (p ^ k) = 0 ∧ Nat.card {K : Subgroup G // Nat.card K = p ^ k} ≡ 1 [MOD p] := by
  have all : ∀ S : powersetCard G (p ^ k), p ^ (n - k) ∣ Nat.card (orbit G S) := by
    intro S
    obtain ⟨j, hj, e⟩ := (Nat.dvd_prime_pow hp).mp (stabiliserOrder (pow_pos hp.pos k) S).1
    have h := (stabilizer G S).card_mul_index
    rw [index_stabilizer, ← Nat.card_coe_set_eq, e, hG] at h
    have o : Nat.card (orbit G S) = p ^ (n - j) * m := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j)
      rw [h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (hj.trans hk.le)]
    rw [o]
    exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
  refine ⟨all, ?_, (sameCountAsCyclic G hp (hG ▸ dvd_mul_of_dvd_left (pow_dvd_pow p hk.le) _)).1⟩
  have : IsEmpty {ω : orbitRel.Quotient G (powersetCard G (p ^ k)) // ¬ p ∣ Nat.card ω.orbit} := by
    refine ⟨fun ⟨ω, h⟩ => h ?_⟩
    rw [orbitRel.Quotient.orbit_eq_orbit_out ω Quotient.out_eq']
    exact (dvd_pow_self p (by omega)).trans (all _)
  exact Nat.card_of_isEmpty

lemma orbitSize {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}
    (T : Finset G) (h : T.card = d) :
    Nat.card (orbit G (⟨T, h⟩ : powersetCard G d)) =
      (Finset.univ.image fun g : G => g • T).card := by
  rw [Nat.card_coe_set_eq,
    ← ncard_image_of_injective _ (Subtype.val_injective), ← ncard_coe_finset]
  congr 1
  rw [Finset.coe_image, Finset.coe_univ, image_univ, orbit, ← range_comp]
  rfl

lemma good_eq (G : Type*) [Group G] [DecidableEq G] (p d : ℕ) :
    good G p d =
      Nat.card {ω : orbitRel.Quotient G (powersetCard G d) // ¬ p ∣ Nat.card ω.orbit} := by
  unfold good
  congr!

/-- The orbits on the subsets of size three of a group of order 12 with four good ones. -/
lemma orbitsA4 (G : Type) [Group G] [Finite G] [DecidableEq G] (hc : Nat.card G = 12)
    (hg : good G 3 3 = 4) :
    (∀ ω : orbitRel.Quotient G (powersetCard G 3), Nat.card ω.orbit = 4 ∨ Nat.card ω.orbit = 12) ∧
    Nat.card {ω : orbitRel.Quotient G (powersetCard G 3) // Nat.card ω.orbit = 4} = 4 ∧
    Nat.card {ω : orbitRel.Quotient G (powersetCard G 3) // Nat.card ω.orbit = 12} = 17 := by
  have size : ∀ ω : orbitRel.Quotient G (powersetCard G 3),
      Nat.card ω.orbit = 4 ∨ Nat.card ω.orbit = 12 := by
    intro ω
    rw [orbitRel.Quotient.orbit_eq_orbit_out ω Quotient.out_eq']
    generalize ω.out = S
    have d : Nat.card (stabilizer G S) ∣ 3 := by
      convert (stabiliserOrder (by norm_num : 0 < 3) S).1
    have h := (stabilizer G S).card_mul_index
    rw [index_stabilizer, ← Nat.card_coe_set_eq, hc] at h
    rcases (Nat.dvd_prime Nat.prime_three).mp d with e | e <;> rw [e] at h <;> omega
  have four4 : Nat.card {ω : orbitRel.Quotient G (powersetCard G 3) // Nat.card ω.orbit = 4}
      = 4 := by
    rw [good_eq] at hg
    refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun ω => ?_)) hg
    rcases size ω with e | e <;> rw [e] <;> norm_num
  refine ⟨size, four4, ?_⟩
  have := Fintype.ofFinite (orbitRel.Quotient G (powersetCard G 3))
  have total : Nat.card (powersetCard G 3) =
      ∑ ω : orbitRel.Quotient G (powersetCard G 3), Nat.card ω.orbit := by
    rw [Nat.card_congr (selfEquivSigmaOrbits' G _), Nat.card_sigma]
  rw [powersetCard.card, hc, show Nat.choose 12 3 = 220 from by decide,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω => Nat.card ω.orbit = 4),
    Finset.sum_congr rfl (fun ω h => (Finset.mem_filter.mp h).2),
    Finset.sum_congr (s₁ := Finset.univ.filter (fun ω => ¬ Nat.card ω.orbit = 4))
      (g := fun _ => 12) rfl
      (fun ω h => (size ω).resolve_left (Finset.mem_filter.mp h).2),
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at total
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at four4 ⊢
  rw [four4] at total
  have e : Finset.univ.filter (fun ω : orbitRel.Quotient G (powersetCard G 3) =>
      Nat.card ω.orbit = 12) = Finset.univ.filter (fun ω => ¬ Nat.card ω.orbit = 4) := by
    refine Finset.filter_congr fun ω _ => ?_
    rcases size ω with e | e <;> rw [e] <;> norm_num
  rw [e]
  omega

open scoped Classical in
/-- `x.grp.sylow.existence.18.solution`. -/
theorem ex18 :
    -- (a) and (b): the table
    (good (Equiv.Perm (Fin 3)) 2 2 = 3 ∧
      Nat.card {K : Subgroup (Equiv.Perm (Fin 3)) // Nat.card K = 2} = 3 ∧
      good (Equiv.Perm (Fin 3)) 3 3 = 1 ∧
      Nat.card {K : Subgroup (Equiv.Perm (Fin 3)) // Nat.card K = 3} = 1 ∧
      good (Multiplicative (ZMod 6)) 2 2 = 1 ∧
      Nat.card {K : Subgroup (Multiplicative (ZMod 6)) // Nat.card K = 2} = 1 ∧
      good (Multiplicative (ZMod 6)) 3 3 = 1 ∧
      Nat.card {K : Subgroup (Multiplicative (ZMod 6)) // Nat.card K = 3} = 1 ∧
      good (alternatingGroup (Fin 4)) 2 4 = 1 ∧
      Nat.card {K : Subgroup (alternatingGroup (Fin 4)) // Nat.card K = 4} = 1 ∧
      good (alternatingGroup (Fin 4)) 3 3 = 4 ∧
      Nat.card {K : Subgroup (alternatingGroup (Fin 4)) // Nat.card K = 3} = 4 ∧
      good (Equiv.Perm (Fin 4)) 3 3 = 4 ∧
      Nat.card {K : Subgroup (Equiv.Perm (Fin 4)) // Nat.card K = 3} = 4) ∧
    -- (a): the subsets of C6 of size three with a non-trivial stabiliser
    (∀ T : Finset (Multiplicative (ZMod 6)), T.card = 3 →
      ((∃ g : Multiplicative (ZMod 6), g ≠ 1 ∧ g • T = T) ↔
        T = {.ofAdd 0, .ofAdd 2, .ofAdd 4} ∨ T = {.ofAdd 1, .ofAdd 3, .ofAdd 5})) ∧
    (∀ (T : Finset (Multiplicative (ZMod 6))) (h : T.card = 3),
      T = {.ofAdd 0, .ofAdd 2, .ofAdd 4} →
        Nat.card (orbit (Multiplicative (ZMod 6)) (⟨T, h⟩ : powersetCard _ 3)) = 2) ∧
    -- (a): the orbits of A4 on subsets of size three
    ((∀ ω : orbitRel.Quotient (alternatingGroup (Fin 4)) (powersetCard (alternatingGroup (Fin 4)) 3),
        Nat.card ω.orbit = 4 ∨ Nat.card ω.orbit = 12) ∧
      Nat.card {ω : orbitRel.Quotient (alternatingGroup (Fin 4))
        (powersetCard (alternatingGroup (Fin 4)) 3) // Nat.card ω.orbit = 4} = 4 ∧
      Nat.card {ω : orbitRel.Quotient (alternatingGroup (Fin 4))
        (powersetCard (alternatingGroup (Fin 4)) 3) // Nat.card ω.orbit = 12} = 17) ∧
    -- (c) and (d): every finite group
    (∀ (G : Type u) [Group G] [Finite G] (p n m : ℕ), p.Prime → Nat.card G = p ^ n * m → ¬ p ∣ m →
      (∀ S : powersetCard G (p ^ n),
        (¬ p ∣ Nat.card (orbit G S) ↔ Nat.card (stabilizer G S) = p ^ n) ∧
        (¬ p ∣ Nat.card (orbit G S) ↔ Nat.card (orbit G S) = m) ∧
        (Nat.card (stabilizer G S) = p ^ n ↔
          ∃ (L : Subgroup G) (s : G), Nat.card L = p ^ n ∧ (S : Set G) = right L s)) ∧
      (∀ ω : orbitRel.Quotient G (powersetCard G (p ^ n)), ¬ p ∣ Nat.card ω.orbit →
        Nat.card ω.orbit = m ∧ ∃! K : Subgroup G, ∃ T ∈ ω.orbit, (T : Set G) = K) ∧
      (∀ K : Subgroup G, Nat.card K = p ^ n → ∀ T : powersetCard G (p ^ n), (T : Set G) = K →
        ¬ p ∣ Nat.card (orbit G T) ∧
        ∀ U : powersetCard G (p ^ n), U ∈ orbit G T ↔ ∃ g : G, (U : Set G) = g • (K : Set G)) ∧
      good G p (p ^ n) = Nat.card {K : Subgroup G // Nat.card K = p ^ n} ∧
      (∃ t, (p ^ n * m).choose (p ^ n) =
        Nat.card {K : Subgroup G // Nat.card K = p ^ n} * m + p * t) ∧
      Nat.card {K : Subgroup G // Nat.card K = p ^ n} ≡ 1 [MOD p] ∧
      (∀ [Fact p.Prime], Nat.card (Sylow p G) = Nat.card {K : Subgroup G // Nat.card K = p ^ n})) ∧
    -- what else: smaller powers of p
    (∀ (G : Type u) [Group G] [Finite G] (p n m k : ℕ), p.Prime → Nat.card G = p ^ n * m → k < n →
      (∀ S : powersetCard G (p ^ k), p ^ (n - k) ∣ Nat.card (orbit G S)) ∧
      good G p (p ^ k) = 0 ∧ Nat.card {K : Subgroup G // Nat.card K = p ^ k} ≡ 1 [MOD p]) ∧
    -- the other orbits need not have equal sizes
    (∃ S T : powersetCard (Multiplicative (ZMod 12)) 4,
      Nat.card (orbit (Multiplicative (ZMod 12)) S) = 6 ∧
      Nat.card (orbit (Multiplicative (ZMod 12)) T) = 12) := by
  have f2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have f3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have gen (G : Type) [Group G] [Finite G] (p n m d s : ℕ) (hp : p.Prime)
      (hG : Nat.card G = p ^ n * m) (hm : ¬ p ∣ m) (hd : p ^ n = d)
      (hs : Nat.card {K : Subgroup G // Nat.card K = d} = s) : good G p d = s := by
    subst hd
    rw [(wielandtOrbits G p n m hp hG hm).2.2.2.1, hs]
  have cS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  have cS4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  have cC6 : Nat.card (Multiplicative (ZMod 6)) = 6 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have cA4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
  have s32 : Nat.card {K : Subgroup (Equiv.Perm (Fin 3)) // Nat.card K = 2} = 3 :=
    primeCount' _ 2 3 3 (by decide) rfl
  have s33 : Nat.card {K : Subgroup (Equiv.Perm (Fin 3)) // Nat.card K = 3} = 1 :=
    primeCount' _ 3 1 2 (by decide) rfl
  have c62 : Nat.card {K : Subgroup (Multiplicative (ZMod 6)) // Nat.card K = 2} = 1 :=
    inCyclic _ (by rw [cC6]; norm_num)
  have c63 : Nat.card {K : Subgroup (Multiplicative (ZMod 6)) // Nat.card K = 3} = 1 :=
    inCyclic _ (by rw [cC6]; norm_num)
  have a4 : Nat.card {K : Subgroup (alternatingGroup (Fin 4)) // Nat.card K = 4} = 1 := by
    have sq : ∀ g : alternatingGroup (Fin 4), g ^ 4 = 1 → g ^ 2 = 1 := by decide +kernel
    have c4 : (Finset.univ.filter fun g : alternatingGroup (Fin 4) => g ^ 2 = 1).card = 4 := by
      decide +kernel
    have uq (K : Subgroup (alternatingGroup (Fin 4))) (hK : Nat.card K = 4) :
        (K : Set (alternatingGroup (Fin 4))) = {g | g ^ 2 = 1} := by
      refine eq_of_subset_of_ncard_le (fun g hg => sq g ?_) ?_ (toFinite _)
      · have h1 : (⟨g, hg⟩ : K) ^ Nat.card K = 1 := pow_card_eq_one'
        rw [hK] at h1
        exact congrArg Subtype.val h1
      · rw [← Nat.card_coe_set_eq (K : Set (alternatingGroup (Fin 4)))]
        change _ ≤ Nat.card K
        have e : {g : alternatingGroup (Fin 4) | g ^ 2 = 1} =
            ((Finset.univ.filter fun g : alternatingGroup (Fin 4) => g ^ 2 = 1) :
              Set (alternatingGroup (Fin 4))) := by ext; simp
        rw [hK, e, ncard_coe_finset, c4]
    obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := alternatingGroup (Fin 4)) 2
      (n := 2) (by rw [cA4]; norm_num)
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun A B => Subtype.ext ?_⟩, ⟨⟨K, hK⟩⟩⟩
    exact SetLike.coe_injective ((uq A.1 A.2).trans (uq B.1 B.2).symm)
  have a3 : Nat.card {K : Subgroup (alternatingGroup (Fin 4)) // Nat.card K = 3} = 4 :=
    primeCount' _ 3 4 8 (by decide +kernel) rfl
  have s43 : Nat.card {K : Subgroup (Equiv.Perm (Fin 4)) // Nat.card K = 3} = 4 :=
    primeCount' _ 3 4 8 (by decide +kernel) rfl
  have ga3 : good (alternatingGroup (Fin 4)) 3 3 = 4 :=
    gen _ 3 1 4 3 4 Nat.prime_three (by rw [cA4]; norm_num) (by norm_num) (by norm_num) a3
  refine ⟨⟨?_, s32, ?_, s33, ?_, c62, ?_, c63, ?_, a4, ga3, a3, ?_, s43⟩, ?_, ?_, ?_,
    fun G _ _ p n m hp hG hm => wielandtOrbits G p n m hp hG hm,
    fun G _ _ p n m k hp hG hk => smaller G p n m k hp hG hk, ?_⟩
  · exact gen _ 2 1 3 2 3 Nat.prime_two (by rw [cS3]; norm_num) (by norm_num) (by norm_num) s32
  · exact gen _ 3 1 2 3 1 Nat.prime_three (by rw [cS3]; norm_num) (by norm_num) (by norm_num) s33
  · exact gen _ 2 1 3 2 1 Nat.prime_two (by rw [cC6]; norm_num) (by norm_num) (by norm_num) c62
  · exact gen _ 3 1 2 3 1 Nat.prime_three (by rw [cC6]; norm_num) (by norm_num) (by norm_num) c63
  · exact gen _ 2 2 3 4 1 Nat.prime_two (by rw [cA4]; norm_num) (by norm_num) (by norm_num) a4
  · exact gen _ 3 1 8 3 4 Nat.prime_three (by rw [cS4]; norm_num) (by norm_num) (by norm_num) s43
  · decide +kernel
  · intro T h e
    rw [orbitSize]
    subst e
    decide +kernel
  · exact orbitsA4 _ cA4 ga3
  · refine ⟨⟨{.ofAdd 0, .ofAdd 6, .ofAdd 1, .ofAdd 7}, show _ = 4 by decide⟩,
      ⟨{.ofAdd 0, .ofAdd 1, .ofAdd 2, .ofAdd 4}, show _ = 4 by decide⟩, ?_, ?_⟩
    · rw [orbitSize]; decide +kernel
    · rw [orbitSize]; decide +kernel

/-! ### Exercise 20 -/

/-- Finitely many subgroups of order `q` lie together in one finite subgroup. -/
lemma finiteHull (G : Type*) [Group G] (q : ℕ) (hq : q ≠ 0)
    [Finite {K : Subgroup G // Nat.card K = q}] :
    ∃ N : Subgroup G, Finite N ∧ ∀ K : Subgroup G, Nat.card K = q → K ≤ N := by
  classical
  let U : Set G := ⋃ K : {K : Subgroup G // Nat.card K = q}, (K.1 : Set G)
  have fK (K : {K : Subgroup G // Nat.card K = q}) : Finite K.1 :=
    Nat.finite_of_card_ne_zero (by rw [K.2]; exact hq)
  have Uf : U.Finite := finite_iUnion fun K => by
    have := fK K
    exact toFinite (K.1 : Set G)
  have conj (g x : G) (hx : x ∈ U) : g * x * g⁻¹ ∈ U := by
    obtain ⟨K, hK⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨⟨K.1.map (MulAut.conj g).toMonoidHom, ?_⟩, x, hK, rfl⟩
    rw [card_map_of_injective (MulAut.conj g).injective, K.2]
  have tors (x : G) (hx : x ∈ U) : IsOfFinOrder x := by
    obtain ⟨K, hK⟩ := mem_iUnion.mp hx
    have := fK K
    have h : IsOfFinOrder (⟨x, hK⟩ : K.1) := isOfFinOrder_of_finite _
    exact Submonoid.isOfFinOrder_coe.mpr h
  let N := closure U
  refine ⟨N, ?_, fun K hK x hx => subset_closure (mem_iUnion.mpr ⟨⟨K, hK⟩, hx⟩)⟩
  have : Finite U := Uf.to_subtype
  let act : N →* Equiv.Perm U :=
    { toFun := fun g =>
        { toFun := fun x => ⟨g.1 * x.1 * g.1⁻¹, conj _ _ x.2⟩
          invFun := fun x => ⟨g.1⁻¹ * x.1 * g.1⁻¹⁻¹, conj _ _ x.2⟩
          left_inv := fun x => Subtype.ext (by simp [mul_assoc])
          right_inv := fun x => Subtype.ext (by simp [mul_assoc]) }
      map_one' := Equiv.ext fun x => Subtype.ext (by simp)
      map_mul' := fun a b => Equiv.ext fun x => Subtype.ext (by simp [mul_assoc]) }
  have ker : act.ker ≤ Subgroup.center N := by
    intro g hg
    rw [Subgroup.mem_center_iff]
    intro h
    have c : N ≤ Subgroup.centralizer {(g : G)} := by
      refine (closure_le _).mpr fun x hx => ?_
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
      have := congrArg (fun e : Equiv.Perm U => (e ⟨x, hx⟩ : G)) hg
      change g.1 * x * g.1⁻¹ = x at this
      exact (mul_inv_eq_iff_eq_mul.mp this).symm
    exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp (c h.2))
  have : act.ker.FiniteIndex := inferInstance
  have : (Subgroup.center N).FiniteIndex := finiteIndex_of_le ker
  have cs : Finite (commutatorSet N) := by
    refine Set.Finite.to_subtype ((finite_range
      (fun q : (N ⧸ Subgroup.center N) × (N ⧸ Subgroup.center N) =>
        ⁅q.1.out, q.2.out⁆)).subset ?_)
    rintro _ ⟨a, b, rfl⟩
    refine ⟨(QuotientGroup.mk a, QuotientGroup.mk b), ?_⟩
    have key : ∀ x y z w : N, z ∈ Subgroup.center N → w ∈ Subgroup.center N →
        ⁅x * z, y * w⁆ = ⁅x, y⁆ := by
      intro x y z w hz hw
      have cz := fun g => Subgroup.mem_center_iff.mp hz g
      have cw := fun g => Subgroup.mem_center_iff.mp hw g
      have e1 : (x * z) * (y * w) * (x * z)⁻¹ = x * (y * w) * x⁻¹ := by
        rw [mul_inv_rev, mul_assoc x z, ← cz (y * w)]; group
      have e2 : x * (y * w) * x⁻¹ * (y * w)⁻¹ = x * y * x⁻¹ * y⁻¹ := by
        rw [mul_inv_rev, show x * (y * w) = x * y * w by rw [mul_assoc],
          mul_assoc (x * y) w, ← cw x⁻¹]; group
      rw [commutatorElement_def, commutatorElement_def, e1, e2]
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center N) a
    obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center N) b
    change ⁅(QuotientGroup.mk a : N ⧸ Subgroup.center N).out,
      (QuotientGroup.mk b : N ⧸ Subgroup.center N).out⁆ = ⁅a, b⁆
    rw [hz, hw]
    exact key _ _ _ _ z.2 w.2
  have fc : Finite (_root_.commutator N) := inferInstance
  have gen : IsMulFG N := by
    have := Uf.to_subtype
    exact inferInstanceAs (IsMulFG (Subgroup.closure U))
  have tor : IsMulTorsion (Group.Abelianization N) := by
    have S : closure (((↑) : N → G) ⁻¹' U) = ⊤ := closure_closure_coe_preimage
    intro a
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    have hx : x ∈ closure (((↑) : N → G) ⁻¹' U) := S ▸ mem_top x
    change IsOfFinOrder (Group.Abelianization.of x)
    induction hx using closure_induction with
    | mem y hy =>
      exact MonoidHom.isOfFinOrder _ (Submonoid.isOfFinOrder_coe.mp (tors _ hy))
    | one => rw [map_one]; exact IsOfFinOrder.one
    | mul y z _ _ iy iz => rw [map_mul]; exact (Commute.all _ _).isOfFinOrder_mul iy iz
    | inv y _ iy => rw [map_inv]; exact iy.inv
  have : Group.FG N := gen
  have : Group.FG (Group.Abelianization N) :=
    Group.fg_of_surjective (f := Group.Abelianization.of) (QuotientGroup.mk_surjective)
  have fa : Finite (Group.Abelianization N) := CommGroup.finite_of_fg_isMulTorsion _ tor
  have : Finite (N ⧸ _root_.commutator N) := fa
  exact Finite.of_equiv _ (groupEquivQuotientProdSubgroup (s := _root_.commutator N)).symm

lemma noCount (G : Type*) [Group G] (p k r : ℕ) (hp : p.Prime) (hr : r ≠ 0) (hr1 : r % p ≠ 1) :
    Nat.card {K : Subgroup G // Nat.card K = p ^ k} ≠ r := by
  intro h
  have : Finite {K : Subgroup G // Nat.card K = p ^ k} :=
    Nat.finite_of_card_ne_zero (h.symm ▸ hr)
  have ne : Nonempty {K : Subgroup G // Nat.card K = p ^ k} := (Nat.card_pos_iff.mp
    (by rw [h]; omega)).1
  obtain ⟨N, fN, le⟩ := finiteHull G (p ^ k) (pow_pos hp.pos k).ne'
  have e : {K : Subgroup N // Nat.card K = p ^ k} ≃ {K : Subgroup G // Nat.card K = p ^ k} :=
    Equiv.ofBijective (fun K => ⟨K.1.map N.subtype, by
        rw [card_map_of_injective N.subtype_injective, K.2]⟩)
      ⟨fun A B h => Subtype.ext (map_injective N.subtype_injective (congrArg Subtype.val h)),
        fun K => by
          have m := map_subgroupOf_eq_of_le (le K.1 K.2)
          refine ⟨⟨K.1.subgroupOf N, ?_⟩, Subtype.ext m⟩
          rw [Nat.card_congr (subgroupOfEquivOfLe (le K.1 K.2)).toEquiv, K.2]⟩
  obtain ⟨K⟩ := ne
  have d : p ^ k ∣ Nat.card N := by
    have := card_dvd_of_le (le K.1 K.2)
    rwa [K.2] at this
  have md := (sameCountAsCyclic N hp d).1
  rw [Nat.card_congr e, h] at md
  have : r % p = 1 % p := md
  rw [Nat.mod_eq_of_lt hp.one_lt] at this
  exact hr1 this

/-- `x.grp.sylow.existence.20.solution`. -/
theorem ex20 :
    (Nat.card {K : Subgroup (Multiplicative (Fin 3 → ZMod 2)) // Nat.card K = 4} = 7 ∧
      Nat.card {K : Subgroup (Equiv.Perm (Fin 4)) // Nat.card K = 4} = 7) ∧
    (∀ (G : Type u) [Group G], Nat.card {K : Subgroup G // Nat.card K = 4} ≠ 6) ∧
    ((∀ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H = 3 →
        Nat.card {g : H // orderOf (g : alternatingGroup (Fin 4)) = 3} = 2) ∧
      Nat.card {g : alternatingGroup (Fin 4) // orderOf g = 3} = 8 ∧
      Nat.card {K : Subgroup (alternatingGroup (Fin 4)) // Nat.card K = 3} = 4 ∧
      Nat.card {K : Subgroup (Equiv.Perm (Fin 4)) // Nat.card K = 3} = 4) ∧
    (∀ (G : Type u) [Group G], Nat.card {K : Subgroup G // Nat.card K = 9} ≠ 2) := by
  have f3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have a3 : Nat.card {K : Subgroup (alternatingGroup (Fin 4)) // Nat.card K = 3} = 4 :=
    primeCount' _ 3 4 8 (by decide +kernel) rfl
  refine ⟨⟨?_, ?_⟩, fun G _ => ?_, ⟨?_, ?_, a3, ?_⟩, fun G _ => ?_⟩
  · rw [card_fours]; decide +kernel
  · let c (x y z w : Fin 4) : Equiv.Perm (Fin 4) :=
      Equiv.swap x y * Equiv.swap y z * Equiv.swap z w
    let P : Finset (Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4)) :=
      { (c 0 1 2 3, c 0 1 2 3 * c 0 1 2 3), (c 0 1 3 2, c 0 1 3 2 * c 0 1 3 2),
        (c 0 2 1 3, c 0 2 1 3 * c 0 2 1 3),
        (Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3),
        (Equiv.swap 0 1, Equiv.swap 2 3), (Equiv.swap 0 2, Equiv.swap 1 3),
        (Equiv.swap 0 3, Equiv.swap 1 2) }
    exact card_fours_eq P 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have := noCount G 2 2 6 Nat.prime_two (by norm_num) (by norm_num)
    simpa using this
  · intro H hH
    have o : ∀ g : H, orderOf (g : alternatingGroup (Fin 4)) = 3 ↔ g ≠ 1 := by
      intro g
      rw [Subgroup.orderOf_coe]
      constructor
      · rintro h rfl; simp at h
      · intro h
        have d : orderOf g ∣ 3 := hH ▸ orderOf_dvd_natCard g
        rcases (Nat.dvd_prime Nat.prime_three).mp d with e | e
        · exact absurd (orderOf_eq_one_iff.mp e) h
        · exact e
    have := Fintype.ofFinite H
    classical
    rw [Nat.card_congr (Equiv.subtypeEquivRight o), Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, hH]
  · rw [primeCount, a3]
  · exact primeCount' _ 3 4 8 (by decide +kernel) rfl
  · have := noCount G 3 2 2 Nat.prime_three (by norm_num) (by norm_num)
    simpa using this

/-! ### Forced orders -/

/-- `n` is forced at `p`: in `n = p ^ a * m` with `p ∤ m` the only divisor of `m` that is `1`
modulo `p` is `1`. -/
def Forced (n p : ℕ) : Prop :=
  ∀ a m : ℕ, n = p ^ a * m → ¬ p ∣ m → ∀ d, d ∣ m → d % p = 1 → d = 1

lemma forced_iff {n p a m : ℕ} (hp : p.Prime) (h : n = p ^ a * m) (hm : ¬ p ∣ m) :
    Forced n p ↔ ∀ d ∈ m.divisors, d % p = 1 → d = 1 := by
  have m0 : m ≠ 0 := fun e => hm (e ▸ dvd_zero p)
  constructor
  · exact fun f d hd => f a m h hm d (Nat.dvd_of_mem_divisors hd)
  · intro f a' m' h' hm' d hd
    have ea : a' = a := (fac hp h' hm').symm.trans (fac hp h hm)
    have em : m' = m := by
      rw [ea] at h'
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a) (h'.symm.trans h)
    exact f d (Nat.mem_divisors.mpr ⟨em ▸ hd, m0⟩)

lemma primes_of {p q r a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h : p ∣ q ^ a * r ^ b) : p = q ∨ p = r := by
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow h))

/-- `x.grp.sylow.forcing-a-normal-sylow.01.solution`. -/
theorem forced01 :
    (∀ p, p.Prime → p ∣ 45 → (Forced 45 p ↔ p = 3 ∨ p = 5)) ∧
    (∀ p, p.Prime → p ∣ 63 → (Forced 63 p ↔ p = 7)) ∧
    (∀ p, p.Prime → p ∣ 100 → (Forced 100 p ↔ p = 5)) ∧
    (∀ p, p.Prime → p ∣ 108 → ¬ Forced 108 p) := by
  have h2 := Nat.prime_two
  have h3 := Nat.prime_three
  have h5 := Nat.prime_five
  have h7 : Nat.Prime 7 := by norm_num
  refine ⟨fun p hp d => ?_, fun p hp d => ?_, fun p hp d => ?_, fun p hp d => ?_⟩
  · rcases primes_of hp h3 h5 (a := 2) (b := 1) d with rfl | rfl
    · rw [forced_iff (n := 45) h3 (a := 2) (m := 5) rfl (by norm_num)]
      exact iff_of_true (by decide) (Or.inl rfl)
    · rw [forced_iff (n := 45) h5 (a := 1) (m := 9) rfl (by norm_num)]
      exact iff_of_true (by decide) (Or.inr rfl)
  · rcases primes_of hp h3 h7 (a := 2) (b := 1) d with rfl | rfl
    · rw [forced_iff (n := 63) h3 (a := 2) (m := 7) rfl (by norm_num)]
      exact iff_of_false (by decide) (by norm_num)
    · rw [forced_iff (n := 63) h7 (a := 1) (m := 9) rfl (by norm_num)]
      exact iff_of_true (by decide) rfl
  · rcases primes_of hp h2 h5 (a := 2) (b := 2) d with rfl | rfl
    · rw [forced_iff (n := 100) h2 (a := 2) (m := 25) rfl (by norm_num)]
      exact iff_of_false (by decide) (by norm_num)
    · rw [forced_iff (n := 100) h5 (a := 2) (m := 4) rfl (by norm_num)]
      exact iff_of_true (by decide) rfl
  · rcases primes_of hp h2 h3 (a := 2) (b := 3) d with rfl | rfl
    · rw [forced_iff (n := 108) h2 (a := 2) (m := 27) rfl (by norm_num)]
      decide
    · rw [forced_iff (n := 108) h3 (a := 3) (m := 4) rfl (by norm_num)]
      decide

end Arche.Lessons.Sol.L5.C4
