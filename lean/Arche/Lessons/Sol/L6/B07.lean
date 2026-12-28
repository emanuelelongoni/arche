import Mathlib
import Arche.Lessons.Astra.PgroupsUniqueSubgroupOfOrderP1.Classification
import Arche.Lessons.Astra.PgroupsUniqueSubgroupOfOrderP1.Rank
import Arche.Lessons.Astra.PgroupsSubgroupsOfEveryOrder1.Around
import Arche.Lessons.Linear.SylowOfSL2
import Arche.Lessons.Astra.PgroupsOrderPCubed1.Omega

/-!
Certificates for the worked solutions of the exercises on groups with exactly one subgroup of order `p`
(`x.grp.pgroups.unique-subgroup-of-order-p.08` to `.15`).
-/

namespace Arche.Lessons.Sol.L6.B07

open Subgroup Arche.Lessons.PGroups
open scoped Pointwise
open CyclicIndexNormalForm CyclicIndexModels
open Arche.Lessons.Astra.PgroupsUniqueSubgroupOfOrderP1

/-! ### Shared lemmas -/

/-- A nontrivial subgroup of a finite `p`-group contains a subgroup of order `p`. -/
lemma exists_card_p {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (pg : IsPGroup p G) (H : Subgroup G) (ne : H ≠ ⊥) :
    ∃ Q : Subgroup G, Q ≤ H ∧ Nat.card Q = p := by
  have nt : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (H.one_lt_card_iff_ne_bot.mpr ne)
  obtain ⟨k, hk, card⟩ := (pg.to_subgroup H).nontrivial_iff_card.mp nt
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) p (by rw [card]; exact dvd_pow_self p hk.ne')
  refine ⟨zpowers x.val, zpowers_le.mpr x.property, ?_⟩
  rw [Nat.card_zpowers, Subgroup.orderOf_coe, hx]

/-! ### Exercise 10 -/

/-- `x.grp.pgroups.unique-subgroup-of-order-p.10.solution`. -/
theorem sol10 (G : Type*) [Group G] [Finite G] (p : ℕ) [hp : Fact p.Prime]
    (pg : IsPGroup p G) (nt : Nontrivial G) :
    ((∃! P : Subgroup G, Nat.card P = p) ↔
        ∀ H K : Subgroup G, H ≠ ⊥ → K ≠ ⊥ → H ⊓ K ≠ ⊥) ∧
    ((∃! P : Subgroup G, Nat.card P = p) →
        ∀ H K : Subgroup G, H ⊓ K = ⊥ → (H : Set G) * (K : Set G) = Set.univ →
          (H = ⊥ ∧ K = ⊤) ∨ (K = ⊥ ∧ H = ⊤)) ∧
    ((∃! P : Subgroup G, Nat.card P = p) →
        ∀ N : Subgroup G, N ≠ ⊥ → N ≠ ⊤ → ¬ ∃ K : Subgroup G, N.IsComplement' K) ∧
    ((IsCyclic G ∨ p = 2 ∧ ∃ n, 3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2)))) →
        (∃! P : Subgroup G, Nat.card P = p) ∧
        ∀ N : Subgroup G, N ≠ ⊥ → N ≠ ⊤ → ¬ ∃ K : Subgroup G, N.IsComplement' K) := by
  have hpne : ∀ Q : Subgroup G, Nat.card Q = p → Q ≠ ⊥ := by
    intro Q hQ e
    rw [e, Subgroup.card_bot] at hQ
    exact hp.out.ne_one hQ.symm
  have meet : (∃! P : Subgroup G, Nat.card P = p) →
      ∀ H K : Subgroup G, H ≠ ⊥ → K ≠ ⊥ → H ⊓ K ≠ ⊥ := by
    rintro ⟨P, hP, uni⟩ H K hH hK e
    obtain ⟨Q, qH, hQ⟩ := exists_card_p pg H hH
    obtain ⟨R, rK, hR⟩ := exists_card_p pg K hK
    have le : P ≤ H ⊓ K := le_inf (uni Q hQ ▸ qH) (uni R hR ▸ rK)
    exact hpne P hP (le_bot_iff.mp (e ▸ le))
  have nocompl : (∃! P : Subgroup G, Nat.card P = p) →
      ∀ N : Subgroup G, N ≠ ⊥ → N ≠ ⊤ → ¬ ∃ K : Subgroup G, N.IsComplement' K := by
    rintro uni N n0 n1 ⟨K, c⟩
    have d : N ⊓ K = ⊥ := disjoint_iff.mp c.disjoint
    by_cases kb : K = ⊥
    · subst kb
      exact n1 (isComplement'_bot_right.mp c)
    · exact meet uni N K n0 kb d
  have special : (IsCyclic G ∨ p = 2 ∧ ∃ n, 3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2)))) →
      (∃! P : Subgroup G, Nat.card P = p) := by
    intro h
    obtain ⟨m, hm, card⟩ := pg.nontrivial_iff_card.mp nt
    refine ((Classification.certificate hm card).1).mpr ?_
    rcases h with c | ⟨p2, n, hn, ⟨e⟩⟩
    · exact .inl c
    subst p2
    have e' := Nat.card_congr e.toEquiv
    rw [card, card_quaternion (by omega : 2 ≤ n)] at e'
    have := Nat.pow_right_injective (le_refl 2) e'
    subst this
    exact .inr ⟨rfl, hn, ⟨e⟩⟩
  refine ⟨⟨meet, fun h => ?_⟩, fun uni H K e prod => ?_, nocompl, fun h => ⟨special h, nocompl (special h)⟩⟩
  · have top : (⊤ : Subgroup G) ≠ ⊥ := top_ne_bot
    obtain ⟨P, _, hP⟩ := exists_card_p pg ⊤ top
    refine ⟨P, hP, fun Q hQ => ?_⟩
    have ne := h Q P (hpne Q hQ) (hpne P hP)
    have dvd : Nat.card (Q ⊓ P : Subgroup G) ∣ p := hQ ▸ Subgroup.card_dvd_of_le inf_le_left
    rcases (Nat.dvd_prime hp.out).mp dvd with c | c
    · exact (ne (Subgroup.card_eq_one.mp c)).elim
    · have e1 : Q ⊓ P = Q := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [c, hQ])
      have e2 : Q ⊓ P = P := Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [c, hP])
      exact e1.symm.trans e2
  · have h : H = ⊥ ∨ K = ⊥ := by
      by_contra c
      push Not at c
      exact meet uni H K c.1 c.2 e
    rcases h with rfl | rfl
    · refine .inl ⟨rfl, (eq_top_iff' K).mpr fun g => ?_⟩
      have : g ∈ ((⊥ : Subgroup G) : Set G) * (K : Set G) := prod ▸ Set.mem_univ g
      obtain ⟨a, ha, b, hb, rfl⟩ := this
      change a * b ∈ K
      rw [show a = 1 from ha, one_mul]; exact hb
    · refine .inr ⟨rfl, (eq_top_iff' H).mpr fun g => ?_⟩
      have : g ∈ (H : Set G) * ((⊥ : Subgroup G) : Set G) := prod ▸ Set.mem_univ g
      obtain ⟨a, ha, b, hb, rfl⟩ := this
      change a * b ∈ H
      rw [show b = 1 from hb, mul_one]; exact ha

/-! ### Exercise 11 -/

/-- The action of `D₄` on the four vertices of a square. -/
def sq : DihedralGroup 4 →* Equiv.Perm (ZMod 4) where
  toFun g := match g with
    | .r i => Equiv.subRight i
    | .sr i => Equiv.subLeft i
  map_one' := by
    refine Equiv.ext fun v => ?_
    change v - 0 = v
    simp
  map_mul' := by
    decide

lemma orbit_full (G : Type*) [Group G] (p : ℕ) [hp : Fact p.Prime] (pg : IsPGroup p G)
    (uni : ∃! P : Subgroup G, Nat.card P = p) (Ω : Type*) [Finite Ω] [MulAction G Ω]
    (faith : ∀ g : G, (∀ ω : Ω, g • ω = ω) → g = 1) :
    ∃ ω : Ω, Nat.card (MulAction.orbit G ω) = Nat.card G := by
  have fin : Finite G := by
    refine Finite.of_injective (MulAction.toPermHom G Ω) ?_
    refine (injective_iff_map_eq_one _).mpr fun g hg => faith g fun ω => ?_
    exact DFunLike.congr_fun hg ω
  obtain ⟨P, hP, hu⟩ := uni
  have : ∃ ω : Ω, MulAction.stabilizer G ω = ⊥ := by
    by_contra! all
    have fix : ∀ g ∈ P, g = 1 := by
      intro g hg
      refine faith g fun ω => ?_
      obtain ⟨Q, qle, hQ⟩ := exists_card_p pg _ (all ω)
      exact qle ((hu Q hQ).symm ▸ hg)
    have : P = ⊥ := (eq_bot_iff_forall P).mpr fix
    rw [this, Subgroup.card_bot] at hP
    exact hp.out.ne_one hP.symm
  obtain ⟨ω, hω⟩ := this
  refine ⟨ω, ?_⟩
  rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer, hω, Subgroup.index_bot]

lemma q16_unique : ∃! P : Subgroup (QuaternionGroup 4), Nat.card P = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have card : Nat.card (QuaternionGroup 4) = 2 ^ 4 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; rfl
  exact ((Classification.certificate (p := 2) (by norm_num : 1 ≤ 4) card).1).mpr
    (.inr ⟨rfl, by norm_num, ⟨MulEquiv.refl _⟩⟩)

/-- `x.grp.pgroups.unique-subgroup-of-order-p.11.solution`. -/
theorem sol11 :
    (∀ (G : Type*) [Group G] (p : ℕ) [Fact p.Prime], IsPGroup p G →
      (∃! P : Subgroup G, Nat.card P = p) → ∀ (Ω : Type*) [Finite Ω] [MulAction G Ω],
      (∀ g : G, (∀ ω : Ω, g • ω = ω) → g = 1) →
      ∃ ω : Ω, Nat.card (MulAction.orbit G ω) = Nat.card G) ∧
    ((∃ f : QuaternionGroup 4 →* Equiv.Perm (Fin 16), Function.Injective f) ∧
      ∀ m, (∃ f : QuaternionGroup 4 →* Equiv.Perm (Fin m), Function.Injective f) → 16 ≤ m) ∧
    ((∃ f : DihedralGroup 4 →* Equiv.Perm (Fin 4), Function.Injective f) ∧
      ∀ m, (∃ f : DihedralGroup 4 →* Equiv.Perm (Fin m), Function.Injective f) → 4 ≤ m) ∧
    (∀ g : DihedralGroup 4, (∀ v, sq g v = v) → g = 1) ∧
    (∀ g : DihedralGroup 4, (sq g 0 = 0 ↔ g = 1 ∨ g = .sr 0) ∧ (sq g 2 = 2 ↔ g = 1 ∨ g = .sr 0) ∧
      (sq g 1 = 1 ↔ g = 1 ∨ g = .sr 2) ∧ (sq g 3 = 3 ↔ g = 1 ∨ g = .sr 2)) := by
  have c16 : Fintype.card (QuaternionGroup 4) = 16 := by rw [QuaternionGroup.card]
  refine ⟨fun G _ p _ pg uni Ω _ _ faith => orbit_full G p pg uni Ω faith,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, by decide, by decide⟩
  · let e : QuaternionGroup 4 ≃ Fin 16 := Fintype.equivFinOfCardEq c16
    refine ⟨(e.permCongrHom).toMonoidHom.comp
      (MulAction.toPermHom (QuaternionGroup 4) (QuaternionGroup 4)), ?_⟩
    refine e.permCongrHom.injective.comp fun a b h => ?_
    have := DFunLike.congr_fun h 1
    simpa using this
  · rintro m ⟨f, inj⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let act : MulAction (QuaternionGroup 4) (Fin m) := MulAction.compHom (Fin m) f
    have pg : IsPGroup 2 (QuaternionGroup 4) := IsPGroup.of_card (n := 4)
      (by rw [Nat.card_eq_fintype_card, c16]; rfl)
    obtain ⟨ω, hω⟩ := orbit_full (QuaternionGroup 4) 2 pg q16_unique (Fin m) (fun g hg => by
      refine inj (Equiv.ext fun v => ?_)
      rw [map_one]; exact hg v)
    have le : Nat.card (MulAction.orbit (QuaternionGroup 4) ω) ≤ Nat.card (Fin m) :=
      Finite.card_subtype_le _
    rw [hω, Nat.card_eq_fintype_card, c16, Nat.card_fin] at le
    exact le
  · refine ⟨sq, (injective_iff_map_eq_one sq).mpr ?_⟩
    have : ∀ g : DihedralGroup 4, (∀ v, sq g v = v) → g = 1 := by decide
    exact fun g hg => this g fun v => DFunLike.congr_fun hg v
  · rintro m ⟨f, inj⟩
    by_contra! small
    have le := Nat.card_le_card_of_injective f inj
    rw [Nat.card_perm, Nat.card_fin, DihedralGroup.nat_card] at le
    interval_cases m <;> simp [Nat.factorial] at le

/-! ### Exercise 14 -/

lemma cyclic_unique_of_dvd (C : Type*) [Group C] [Finite C] (cyc : IsCyclic C) (d : ℕ)
    (hd : d ∣ Nat.card C) : ∃! P : Subgroup C, Nat.card P = d := by
  let _ := IsCyclic.commGroup (α := C)
  have key : ∀ Q : Subgroup C, Nat.card Q = d → Q = (powMonoidHom d : C →* C).ker := by
    intro Q hQ
    refine Subgroup.eq_of_le_of_card_ge (fun x hx => ?_) ?_
    · have : (⟨x, hx⟩ : Q) ^ d = 1 := hQ ▸ pow_card_eq_one'
      exact congrArg Subtype.val this
    · rw [IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right hd, hQ]
  have ex : Nat.card (powMonoidHom d : C →* C).ker = d := by
    rw [IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right hd]
  exact ⟨_, ex, key⟩

/-- `x.grp.pgroups.unique-subgroup-of-order-p.14.solution`. -/
theorem sol14 :
    (∀ (G : Type*) [Group G] (p n k : ℕ) [Fact p.Prime], Nat.card G = p ^ n → 1 < k → k < n →
      (∃! H : Subgroup G, Nat.card H = p ^ k) → IsCyclic G) ∧
    (∀ (C : Type*) [Group C] (p n k : ℕ) [Fact p.Prime], Nat.card C = p ^ n → IsCyclic C → k ≤ n →
      ∃! H : Subgroup C, Nat.card H = p ^ k) ∧
    (∀ (G : Type*) [Group G] (p n : ℕ) [Fact p.Prime], Nat.card G = p ^ n → 1 ≤ n →
      ((∃! H : Subgroup G, Nat.card H = p ^ 1) ↔
        IsCyclic G ∨ p = 2 ∧ 3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2))))) := by
  refine ⟨fun G _ p n k hp card k1 kn ⟨H, hH, hu⟩ => ?_, fun C _ p n k hp card cyc kn => ?_,
    fun G _ p n _ card hn => by rw [pow_one]; exact (Classification.certificate hn card).1⟩
  swap
  · have : Finite C := Nat.finite_of_card_ne_zero (card ▸ pow_ne_zero _ hp.out.ne_zero)
    exact cyclic_unique_of_dvd C cyc _ (card ▸ pow_dvd_pow p kn)
  have : Finite G := Nat.finite_of_card_ne_zero (card ▸ pow_ne_zero _ hp.out.ne_zero)
  have pg := IsPGroup.of_card card
  have small : ∀ L : Subgroup G, ∀ j ≤ k, Nat.card L = p ^ j → L ≤ H := by
    intro L j jk hL
    obtain ⟨K, hK, le, _⟩ := Sylow.exists_subgroup_card_pow_prime_le_le (G := G) hp.out
      (n := k) (H := L) (L := ⊤) (hL ▸ pow_dvd_pow p jk)
      (by rw [Subgroup.card_top, card]; exact pow_dvd_pow p kn.le) le_top
    exact hu K hK ▸ le
  have Hcyc : IsCyclic H ∧ ∀ g ∉ H, p ^ (k + 1) ≤ orderOf g := by
    have big : ∀ g ∉ H, ∃ j, k < j ∧ orderOf g = p ^ j := by
      intro g hg
      obtain ⟨j, hj⟩ := IsPGroup.iff_orderOf.mp pg g
      refine ⟨j, ?_, hj⟩
      by_contra! c
      exact hg (small (zpowers g) j c ((Nat.card_zpowers g).trans hj) (mem_zpowers g))
    have ne : ∃ g : G, g ∉ H := by
      by_contra! all
      have top : H = ⊤ := (eq_top_iff' H).mpr all
      rw [top, Subgroup.card_top, card] at hH
      exact (Nat.pow_right_injective hp.out.two_le hH).not_gt kn
    obtain ⟨g, hg⟩ := ne
    obtain ⟨j, kj, hj⟩ := big g hg
    obtain ⟨K, hK, le⟩ := Sylow.exists_subgroup_card_pow_prime_le (G := G) hp.out
      (n := k) (zpowers g) (by rw [Nat.card_zpowers, hj]; exact pow_dvd_pow p kj.le)
    refine ⟨?_, fun g' hg' => ?_⟩
    · have : H ≤ zpowers g := hu K hK ▸ le
      exact Subgroup.isCyclic_of_le this
    · obtain ⟨j, kj, hj⟩ := big g' hg'
      rw [hj]; exact Nat.pow_le_pow_right hp.out.pos kj
  have uni : ∃! P : Subgroup G, Nat.card P = p := by
    obtain ⟨P, hP⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) p (n := 1)
      (by rw [card]; exact pow_dvd_pow p (by omega))
    rw [pow_one] at hP
    have inH : ∀ Q : Subgroup G, Nat.card Q = p → Q ≤ H := fun Q hQ =>
      small Q 1 k1.le (by rw [hQ, pow_one])
    refine ⟨P, hP, fun Q hQ => ?_⟩
    have hu' := cyclic_unique_of_dvd H Hcyc.1 p (hH ▸ dvd_pow_self p (by omega))
    have sub : ∀ R : Subgroup G, Nat.card R = p → Nat.card (R.subgroupOf H) = p := fun R hR =>
      (Nat.card_congr (subgroupOfEquivOfLe (inH R hR)).toEquiv).trans hR
    have e := hu'.unique (sub Q hQ) (sub P hP)
    have e' := congrArg (Subgroup.map H.subtype) e
    rwa [map_subgroupOf_eq_of_le (inH Q hQ), map_subgroupOf_eq_of_le (inH P hP)] at e'
  rcases ((Classification.certificate (p := p) (by omega : 1 ≤ n) card).1).mp uni with
    c | ⟨rfl, n3, ⟨e⟩⟩
  · exact c
  exfalso
  have outer : ∀ i : ZMod (2 * 2 ^ (n - 2)), e.symm (.xa i) ∈ H := by
    intro i
    by_contra h
    have le := Hcyc.2 _ h
    rw [MulEquiv.orderOf_eq, QuaternionGroup.orderOf_xa] at le
    have : 2 ^ 3 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have all : ∀ q : QuaternionGroup (2 ^ (n - 2)), e.symm q ∈ H := by
    rintro (i | i)
    · have : (QuaternionGroup.a i : QuaternionGroup (2 ^ (n - 2))) =
          .xa 0 * (.xa 0)⁻¹ * .a i := by rw [mul_inv_cancel, one_mul]
      have h2 : (QuaternionGroup.a i : QuaternionGroup (2 ^ (n - 2))) =
          (.xa 0)⁻¹ * .xa i := by
        rw [eq_inv_mul_iff_mul_eq, QuaternionGroup.xa_mul_a, zero_add]
      rw [h2, map_mul, map_inv]
      exact mul_mem (inv_mem (outer 0)) (outer i)
    · exact outer i
  have top : H = ⊤ := (eq_top_iff' H).mpr fun g => by
    have := all (e g)
    rwa [e.symm_apply_apply] at this
  rw [top, Subgroup.card_top, card] at hH
  exact (Nat.pow_right_injective (le_refl 2) hH).not_gt kn

/-! ### Exercise 13 -/

section Matrices
open Matrix
open Arche.Lessons.Linear.SylowOfSL2

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

/-- A Sylow 2-subgroup of `SL₂` over a finite field of odd characteristic is generalised quaternion,
of order the largest power of `2` dividing `q² - 1`. -/
lemma sylow_quaternion (F : Type*) [Field F] [Finite F] (h2 : (2 : F) ≠ 0) (S : Sylow 2 (SL₂ F)) :
    3 ≤ (Nat.card F ^ 2 - 1).factorization 2 ∧
      Nonempty (S ≃* QuaternionGroup (2 ^ ((Nat.card F ^ 2 - 1).factorization 2 - 2))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have card := sylowTwoCard h2 S
  have nc := sylowTwoNotCyclic h2 S
  obtain ⟨a, _, ha⟩ := sylowTwoUniqueInvolution h2 S
  have pos : 1 ≤ (Nat.card F ^ 2 - 1).factorization 2 := by
    by_contra! h
    have h0 : (Nat.card F ^ 2 - 1).factorization 2 = 0 := by omega
    rw [h0, pow_zero] at card
    have : Subsingleton S := (Nat.card_eq_one_iff_unique.mp card).1
    exact nc inferInstance
  have uni : ∃! P : Subgroup S, Nat.card P = 2 := by
    have oa : orderOf a = 2 := (ha a).mpr rfl
    refine ⟨zpowers a, (Nat.card_zpowers a).trans oa, fun Q hQ => ?_⟩
    have : Finite Q := Nat.finite_of_card_ne_zero (by rw [hQ]; decide)
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Q) 2 (by rw [hQ])
    have xa : x.val = a := (ha _).mp (by rw [Subgroup.orderOf_coe, hx])
    refine (Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr (xa ▸ x.property)) ?_).symm
    rw [Nat.card_zpowers, oa, hQ]
  rcases ((Classification.certificate (p := 2) pos card).1).mp uni with c | ⟨_, h3, e⟩
  · exact (nc c).elim
  · exact ⟨h3, e⟩

/-- The Sylow 2-subgroups, for exercise 13. -/
lemma sol13_sylow :
    (∀ (F : Type*) [Field F] [Finite F], (2 : F) ≠ 0 →
      (∀ g : SL₂ F, orderOf g = 2 ↔ g = -1) ∧
      Nat.card (SL₂ F) = Nat.card F * (Nat.card F - 1) * (Nat.card F + 1) ∧
      8 ∣ Nat.card F ^ 2 - 1 ∧
      ∀ S : Sylow 2 (SL₂ F), ¬ IsCyclic S ∧
        Nat.card S = 2 ^ (Nat.card F ^ 2 - 1).factorization 2 ∧
        3 ≤ (Nat.card F ^ 2 - 1).factorization 2 ∧
        Nonempty (S ≃* QuaternionGroup (2 ^ ((Nat.card F ^ 2 - 1).factorization 2 - 2)))) ∧
    (∀ S : Sylow 2 (SL₂ (ZMod 3)), Nonempty (S ≃* QuaternionGroup 2) ∧ S.Normal) ∧
    (∀ S : Sylow 2 (SL₂ (ZMod 5)), Nonempty (S ≃* QuaternionGroup 2)) ∧
    (∀ S : Sylow 2 (SL₂ (ZMod 7)), Nonempty (S ≃* QuaternionGroup 4)) := by
  have f3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have f5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have f7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have val : ∀ n m : ℕ, n = 2 ^ 3 * m ∨ n = 2 ^ 4 * m → m % 2 = 1 →
      n.factorization 2 = if n = 2 ^ 3 * m then 3 else 4 := by
    intro n m h hm
    have m0 : m ≠ 0 := by omega
    have z : m.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
    have key : ∀ k, (2 ^ k * m).factorization 2 = k := by
      intro k
      rw [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) m0, add_apply, z,
        Nat.Prime.factorization_pow Nat.prime_two]
      simp
    split_ifs with c
    · rw [c, key]
    · rw [h.resolve_left c, key]
  refine ⟨fun F _ _ h2 => ⟨fun g => orderTwoOdd h2 g, cardSL2, ?_, fun S => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨S⟩ : Nonempty (Sylow 2 (SL₂ F)) := inferInstance
    exact (pow_dvd_pow 2 (sylow_quaternion F h2 S).1).trans (Nat.ordProj_dvd _ 2)
  · exact ⟨sylowTwoNotCyclic h2 S, sylowTwoCard h2 S, sylow_quaternion F h2 S⟩
  · intro S
    suffices q : Nonempty (S ≃* QuaternionGroup 2) by
      refine ⟨q, ⟨fun g hg x => ?_⟩⟩
      have eight : Nat.card {g : SL₂ (ZMod 3) | g ^ 8 = 1} = 8 := by
        rw [Nat.card_eq_fintype_card]
        decide +kernel
      have sub : (S : Set (SL₂ (ZMod 3))) ⊆ {g | g ^ 8 = 1} := by
        intro y hy
        have h := pow_card_eq_one' (G := S) (x := ⟨y, hy⟩)
        obtain ⟨e⟩ := q
        rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card] at h
        exact congrArg Subtype.val h
      have eq : (S : Set (SL₂ (ZMod 3))) = {g | g ^ 8 = 1} := by
        refine Set.eq_of_subset_of_ncard_le sub ?_ (Set.toFinite _)
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, eight]
        obtain ⟨e⟩ := q
        change 8 ≤ Nat.card S
        rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]
      change x * g * x⁻¹ ∈ (S : Set (SL₂ (ZMod 3)))
      have hg' : g ∈ (S : Set (SL₂ (ZMod 3))) := hg
      rw [eq] at hg' ⊢
      change (x * g * x⁻¹) ^ 8 = 1
      rw [conj_pow, show g ^ 8 = 1 from hg', mul_one, mul_inv_cancel]
    have h := (sylow_quaternion (ZMod 3) (fun h => by
      have := (ZMod.natCast_eq_zero_iff 2 3).mp (by exact_mod_cast h)
      omega) S).2
    rw [Nat.card_zmod, show (3 ^ 2 - 1 : ℕ) = 2 ^ 3 * 1 from rfl, val _ 1 (.inl rfl) rfl,
      ite_eq_left rfl] at h
    exact h
  · intro S
    have h := (sylow_quaternion (ZMod 5) (fun h => by
      have := (ZMod.natCast_eq_zero_iff 2 5).mp (by exact_mod_cast h)
      omega) S).2
    rw [Nat.card_zmod, show (5 ^ 2 - 1 : ℕ) = 2 ^ 3 * 3 from rfl, val _ 3 (.inl rfl) rfl,
      ite_eq_left rfl] at h
    exact h
  · intro S
    have h := (sylow_quaternion (ZMod 7) (fun h => by
      have := (ZMod.natCast_eq_zero_iff 2 7).mp (by exact_mod_cast h)
      omega) S).2
    rw [Nat.card_zmod, show (7 ^ 2 - 1 : ℕ) = 2 ^ 4 * 3 from rfl, val _ 3 (.inr rfl) rfl,
      ite_eq_right (by decide)] at h
    exact h

/-- Part (d): the displayed matrices `a`, `b`, and the three choices of `α, β`. -/
lemma sol13_matrices :
    (∀ (F : Type*) [Field F] [Finite F], (2 : F) ≠ 0 →
      (∃ α β : F, α ^ 2 + β ^ 2 = -1) ∧
      ∀ α β : F, α ^ 2 + β ^ 2 = -1 → ∃ a b : SL₂ F,
        (a : Matrix (Fin 2) (Fin 2) F) = !![α, β; β, -α] ∧
        (b : Matrix (Fin 2) (Fin 2) F) = !![0, -1; 1, 0] ∧
        a * a = -1 ∧ b * b = -1 ∧
        ((a * b : SL₂ F) : Matrix (Fin 2) (Fin 2) F) = !![β, -α; -α, -β] ∧ a * b = -(b * a) ∧
        orderOf a = 4 ∧ orderOf b = 4 ∧ b * a * b⁻¹ = a⁻¹ ∧ a⁻¹ ≠ a ∧
        ∃ H : Subgroup (SL₂ F),
          (H : Set (SL₂ F)) = {1, -1, a, -a, b, -b, a * b, -(a * b)} ∧
          Nonempty (QuaternionGroup 2 ≃* H)) ∧
    ((1 : ZMod 3) ^ 2 + 1 ^ 2 = -1 ∧ (2 : ZMod 5) ^ 2 + 0 ^ 2 = -1 ∧
      (2 : ZMod 7) ^ 2 + 3 ^ 2 = -1) := by
  refine ⟨fun F _ _ h2 => ⟨existsQuaternionScalars, fun α β h => ?_⟩, by decide, by decide, by decide⟩
  obtain ⟨w, b', hw, hb', H, hH, he⟩ := displayedQuaternionSubgroup α β h
  obtain ⟨e, _, _⟩ := he h2
  obtain ⟨_, _, ww, bb, bw⟩ := quaternionRelations α β h
  have w2 : w * w = -1 := Subtype.ext (by
    rw [Matrix.SpecialLinearGroup.coe_mul, hw, ww]; rfl)
  have a2 : b' * b' = -1 := Subtype.ext (by
    rw [Matrix.SpecialLinearGroup.coe_mul, hb', bb]; rfl)
  have aw : b' * w = -(w * b') := Subtype.ext (by
    rw [Matrix.SpecialLinearGroup.coe_mul, hw, hb', bw, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_mul, hw, hb'])
  have b2 : (-w) * (-w) = -1 := by rw [neg_mul_neg, w2]
  have ne : (-1 : SL₂ F) ≠ 1 := by
    intro e
    have e' := congrArg (fun B : SL₂ F => (B : Matrix (Fin 2) (Fin 2) F) 0 0) e
    have e'' : -(1 : F) = 1 := by simpa using e'
    exact h2 (by linear_combination -e'')
  have neg_ne : ∀ g : SL₂ F, -g ≠ g := by
    intro g c
    apply ne
    have : (-1 : SL₂ F) * g = 1 * g := by rw [neg_one_mul, one_mul, c]
    exact mul_right_cancel this
  have four : ∀ g : SL₂ F, g * g = -1 → orderOf g = 4 := by
    intro g hg
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by rw [pow_one, pow_two, hg]; exact ne)
      (by rw [show 2 ^ (1 + 1) = 2 + 2 from rfl, pow_add, pow_two, hg, neg_mul_neg, one_mul])
  have anti : b' * (-w) = -((-w) * b') := by
    rw [mul_neg, neg_mul, neg_neg, aw, neg_neg]
  have ainv : b'⁻¹ = -b' := inv_eq_of_mul_eq_one_right (by rw [mul_neg, a2, neg_neg])
  refine ⟨b', -w, hb', ?_, a2, b2, ?_, anti, four _ a2, four _ b2, ?_, ?_, H, ?_, ⟨e⟩⟩
  · rw [Matrix.SpecialLinearGroup.coe_neg, hw]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg, hw, hb']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · have h1 : (-w) * b' = -(b' * (-w)) := by rw [anti, neg_neg]
    rw [mul_inv_eq_iff_eq_mul, h1, ainv, neg_mul]
  · rw [ainv]; exact neg_ne b'
  · have e1 : b' * -w = w * b' := by rw [mul_neg, aw, neg_neg]
    rw [hH, e1]
    ext g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, neg_neg]
    tauto

/-- `x.grp.pgroups.unique-subgroup-of-order-p.13.solution`. -/
theorem sol13 :
    ((∀ (F : Type*) [Field F] [Finite F], (2 : F) ≠ 0 →
      (∀ g : SL₂ F, orderOf g = 2 ↔ g = -1) ∧
      Nat.card (SL₂ F) = Nat.card F * (Nat.card F - 1) * (Nat.card F + 1) ∧
      8 ∣ Nat.card F ^ 2 - 1 ∧
      ∀ S : Sylow 2 (SL₂ F), ¬ IsCyclic S ∧
        Nat.card S = 2 ^ (Nat.card F ^ 2 - 1).factorization 2 ∧
        3 ≤ (Nat.card F ^ 2 - 1).factorization 2 ∧
        Nonempty (S ≃* QuaternionGroup (2 ^ ((Nat.card F ^ 2 - 1).factorization 2 - 2)))) ∧
    (∀ S : Sylow 2 (SL₂ (ZMod 3)), Nonempty (S ≃* QuaternionGroup 2) ∧ S.Normal) ∧
    (∀ S : Sylow 2 (SL₂ (ZMod 5)), Nonempty (S ≃* QuaternionGroup 2)) ∧
    (∀ S : Sylow 2 (SL₂ (ZMod 7)), Nonempty (S ≃* QuaternionGroup 4))) ∧
    ((∀ (F : Type*) [Field F] [Finite F], (2 : F) ≠ 0 →
      (∃ α β : F, α ^ 2 + β ^ 2 = -1) ∧
      ∀ α β : F, α ^ 2 + β ^ 2 = -1 → ∃ a b : SL₂ F,
        (a : Matrix (Fin 2) (Fin 2) F) = !![α, β; β, -α] ∧
        (b : Matrix (Fin 2) (Fin 2) F) = !![0, -1; 1, 0] ∧
        a * a = -1 ∧ b * b = -1 ∧
        ((a * b : SL₂ F) : Matrix (Fin 2) (Fin 2) F) = !![β, -α; -α, -β] ∧ a * b = -(b * a) ∧
        orderOf a = 4 ∧ orderOf b = 4 ∧ b * a * b⁻¹ = a⁻¹ ∧ a⁻¹ ≠ a ∧
        ∃ H : Subgroup (SL₂ F),
          (H : Set (SL₂ F)) = {1, -1, a, -a, b, -b, a * b, -(a * b)} ∧
          Nonempty (QuaternionGroup 2 ≃* H)) ∧
    ((1 : ZMod 3) ^ 2 + 1 ^ 2 = -1 ∧ (2 : ZMod 5) ^ 2 + 0 ^ 2 = -1 ∧
      (2 : ZMod 7) ^ 2 + 3 ^ 2 = -1)) :=
  ⟨sol13_sylow, sol13_matrices⟩

end Matrices

/-! ### Exercise 12 -/

/-- A nontrivial `p`-group all of whose subgroups of order `p²` are cyclic has one subgroup of
order `p`. -/
lemma unique_of_cyclic_sq (S : Type*) [Group S] [Finite S] [Nontrivial S] (p : ℕ) [hp : Fact p.Prime]
    (pg : IsPGroup p S) (h : ∀ H : Subgroup S, Nat.card H = p ^ 2 → IsCyclic H) :
    ∃! P : Subgroup S, Nat.card P = p := by
  have := pg.center_nontrivial
  obtain ⟨Z, Zle, hZ⟩ := exists_card_p pg (center S) (fun e => by
    have h1 := Finite.one_lt_card (α := center S)
    rw [e, Subgroup.card_bot] at h1
    omega)
  have : Fact (Nat.card Z).Prime := hZ.symm ▸ hp
  have : IsCyclic Z := isCyclic_of_prime_card hZ
  obtain ⟨z, hz⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq Z).mp this
  refine ⟨Z, hZ, fun Q hQ => ?_⟩
  by_contra ne
  have : IsCyclic Q := isCyclic_of_prime_card hQ
  obtain ⟨q, hq⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq Q).mp this
  have zc : z ∈ center S := Zle (hz ▸ mem_zpowers z)
  have oz : orderOf z = p := by rw [← Nat.card_zpowers, hz, hZ]
  have oq : orderOf q = p := by rw [← Nat.card_zpowers, hq, hQ]
  have comm : Commute z q := (mem_center_iff.mp zc q).symm
  have inf : Q ⊓ Z = ⊥ := by
    have dvd : Nat.card (Q ⊓ Z : Subgroup S) ∣ p := hQ ▸ Subgroup.card_dvd_of_le inf_le_left
    rcases (Nat.dvd_prime hp.out).mp dvd with c | c
    · exact Subgroup.card_eq_one.mp c
    · have e1 : Q ⊓ Z = Q := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [c, hQ])
      have e2 : Q ⊓ Z = Z := Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [c, hZ])
      exact (ne (e1.symm.trans e2)).elim
  have nz : Z.Normal := by
    refine ⟨fun a ha g => ?_⟩
    rw [mem_center_iff.mp (Zle ha) g, mul_inv_cancel_right]; exact ha
  have card : Nat.card (Q ⊔ Z : Subgroup S) = p ^ 2 := by
    have e := Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalQuotient Q Z).toEquiv
    have s1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Z.subgroupOf Q)
    have s2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Z.subgroupOf (Q ⊔ Z))
    have c1 : Nat.card (Z.subgroupOf Q) = 1 := by
      have : Z.subgroupOf Q = ⊥ := by
        rw [subgroupOf_eq_bot, disjoint_iff, inf_comm]; exact inf
      rw [this, Subgroup.card_bot]
    have c2 : Nat.card (Z.subgroupOf (Q ⊔ Z)) = p :=
      (Nat.card_congr (subgroupOfEquivOfLe le_sup_right).toEquiv).trans hZ
    rw [c1, mul_one, hQ] at s1
    rw [c2, ← e, ← s1] at s2
    rw [s2, pow_two]
  have cyc := h _ card
  have u := cyclic_unique_of_dvd _ cyc p (by rw [card]; exact dvd_pow_self p two_ne_zero)
  have c (R : Subgroup S) (hR : R ≤ Q ⊔ Z) (cR : Nat.card R = p) :
      Nat.card (R.subgroupOf (Q ⊔ Z)) = p :=
    (Nat.card_congr (subgroupOfEquivOfLe hR).toEquiv).trans cR
  have e := congrArg (Subgroup.map (Q ⊔ Z).subtype)
    (u.unique (c Q le_sup_left hQ) (c Z le_sup_right hZ))
  rw [map_subgroupOf_eq_of_le le_sup_left, map_subgroupOf_eq_of_le le_sup_right] at e
  exact ne e

/-- `x.grp.pgroups.unique-subgroup-of-order-p.12.solution`. -/
theorem sol12 :
    (∀ (F V : Type*) [Field F] [AddCommGroup V] [Module F V] [Nontrivial V] (p : ℕ) [Fact p.Prime],
      ringChar F ≠ p → ∀ (G : Subgroup (V ≃ₗ[F] V)) [Finite G],
      (∀ g ∈ G, ∀ v : V, g v = v → v ≠ 0 → g = 1) →
      (∀ H : Subgroup G, Nat.card H = p ^ 2 → IsCyclic H) ∧
      (∀ S : Sylow p G, IsCyclic S ∨
        p = 2 ∧ ∃ n, 3 ≤ n ∧ Nonempty (S ≃* QuaternionGroup (2 ^ (n - 2))))) ∧
    (∀ S : Sylow 2 (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)),
      Nonempty (S ≃* QuaternionGroup 2) ∧
      ∀ g : S, ∀ v : Fin 2 → ZMod 3, Matrix.mulVec (g.val.val) v = v → v ≠ 0 → g = 1) := by
  refine ⟨?_, ?_⟩
  · intro F V _ _ _ _ p hp hc G _ free
    have pF : (p : F) ≠ 0 := by
      intro e
      have d := (ringChar.spec F p).mp e
      rcases (Nat.dvd_prime hp.out).mp d with c | c
      · exact CharP.ringChar_ne_one c
      · exact hc c
    have sqc : ∀ H : Subgroup G, Nat.card H = p ^ 2 → IsCyclic H := by
      intro H hH
      by_contra nc
      classical
      have : Finite H := Subtype.finite
      have := Fintype.ofFinite H
      have comm := (IsPGroup.isMulCommutative_of_card_eq_prime_sq hH).is_comm.comm
      have ord : ∀ g : H, g ≠ 1 → orderOf g = p := by
        intro g g1
        have d : orderOf g ∣ p ^ 2 := hH ▸ orderOf_dvd_natCard g
        obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow hp.out).mp d
        interval_cases k
        · exact (g1 (orderOf_eq_one_iff.mp (by simpa using e))).elim
        · simpa using e
        · exact (nc (isCyclic_of_orderOf_eq_card g (e.trans hH.symm))).elim
      have zer : ∀ v : V, v = 0 := by
        intro v
        let act : H → V := fun g => (g.val.val) v
        have mulact : ∀ a b : H, (a.val.val) (act b) = act (a * b) := fun a b => rfl
        let s : Subgroup H → V := fun K => ∑ g ∈ Finset.univ.filter (· ∈ K), act g
        have s0 : ∀ K : Subgroup H, K ≠ ⊥ → s K = 0 := by
          intro K ne
          obtain ⟨h, hK, h1⟩ := (Subgroup.ne_bot_iff_exists_ne_one.mp ne).elim
            fun h hh => (⟨h.val, h.property, fun e => hh (Subtype.ext e)⟩ : ∃ h ∈ K, h ≠ (1 : H))
          have fix : (h.val.val) (s K) = s K := by
            simp only [s, map_sum, mulact]
            refine Finset.sum_bij (fun g _ => h * g) (fun g hg => ?_)
              (fun a _ b _ e => mul_left_cancel e) (fun g hg => ?_) (fun _ _ => rfl)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
              exact mul_mem hK hg
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
              exact ⟨h⁻¹ * g, mul_mem (inv_mem hK) hg, mul_inv_cancel_left _ _⟩
          by_contra c
          have := free h.val.val h.val.property (s K) fix c
          exact h1 (Subtype.ext (Subtype.ext this))
        let T : Finset (Subgroup H) := (Finset.univ.filter (fun g : H => g ≠ 1)).image zpowers
        have Tcard : ∀ P ∈ T, P ≠ ⊥ ∧ (Finset.univ.filter (· ∈ P)).card = p := by
          intro P hP
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hP
          have g1 := (Finset.mem_filter.mp hg).2
          refine ⟨by rwa [Ne, zpowers_eq_bot], ?_⟩
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_zpowers, ord g g1]
        have uniqP : ∀ h : H, h ≠ 1 → T.filter (fun P => h ∈ P) = {zpowers h} := by
          intro h h1
          ext P
          rw [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hP, mem⟩
            obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hP
            have g1 := (Finset.mem_filter.mp hg).2
            refine (Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr mem) ?_).symm
            rw [Nat.card_zpowers, Nat.card_zpowers, ord g g1, ord h h1]
          · rintro rfl
            exact ⟨Finset.mem_image.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩,
              mem_zpowers h⟩
        have one_all : T.filter (fun P => (1 : H) ∈ P) = T :=
          Finset.filter_true_of_mem fun P _ => P.one_mem
        have count : T.card * (p - 1) = p ^ 2 - 1 := by
          have e : ∑ P ∈ T, (Finset.univ.filter (fun g => g ∈ P ∧ g ≠ (1 : H))).card =
              (Finset.univ.filter (fun g : H => g ≠ 1)).card := by
            rw [← Finset.card_biUnion]
            · congr 1
              ext g
              simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨_, _, _, g1⟩; exact g1
              · intro g1
                have := (uniqP g g1).ge (Finset.mem_singleton_self _)
                rw [Finset.mem_filter] at this
                exact ⟨_, this.1, this.2, g1⟩
            · intro P hP Q hQ ne
              rw [Function.onFun, Finset.disjoint_left]
              intro g gP gQ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at gP gQ
              have a := (uniqP g gP.2).le (Finset.mem_filter.mpr ⟨hP, gP.1⟩)
              have b := (uniqP g gP.2).le (Finset.mem_filter.mpr ⟨hQ, gQ.1⟩)
              rw [Finset.mem_singleton] at a b
              exact ne (a.trans b.symm)
          have l : ∀ P ∈ T, (Finset.univ.filter (fun g => g ∈ P ∧ g ≠ (1 : H))).card = p - 1 := by
            intro P hP
            rw [← Finset.filter_filter, Finset.filter_ne', Finset.card_erase_of_mem
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.one_mem⟩), (Tcard P hP).2]
          rw [Finset.sum_congr rfl l, Finset.sum_const, smul_eq_mul] at e
          rw [e, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            ← Nat.card_eq_fintype_card, hH]
        have Tc : T.card = p + 1 := by
          have p1 : 0 < p - 1 := by have := hp.out.two_le; omega
          refine Nat.eq_of_mul_eq_mul_right p1 (count.trans ?_)
          simpa using Nat.sq_sub_sq p 1
        have total : ∑ P ∈ T, s P = ∑ h : H, (T.filter (fun P => h ∈ P)).card • act h := by
          simp only [s, Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const]
        have sH : ∑ h : H, act h = 0 := by
          have := s0 ⊤ (fun e => by
            have h1 : Nat.card (⊤ : Subgroup H) = 1 := by rw [e, Subgroup.card_bot]
            rw [Subgroup.card_top, hH] at h1
            have := Nat.one_lt_pow two_ne_zero hp.out.one_lt
            omega)
          simpa [s] using this
        have act1 : act 1 = v := rfl
        rw [Finset.sum_eq_zero (fun P hP => s0 P (Tcard P hP).1),
          ← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : H)), one_all, Tc, act1] at total
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : H)), act1] at sH
        have rest : ∑ h ∈ Finset.univ.erase (1 : H), (T.filter (fun P => h ∈ P)).card • act h =
            ∑ h ∈ Finset.univ.erase (1 : H), act h := by
          refine Finset.sum_congr rfl fun h hh => ?_
          rw [uniqP h (Finset.mem_erase.mp hh).1, Finset.card_singleton, one_smul]
        rw [rest, eq_neg_of_add_eq_zero_left sH, succ_nsmul, neg_add_eq_sub, add_sub_cancel_right] at total
        have : (p : F) • v = 0 := by rw [Nat.cast_smul_eq_nsmul]; exact total.symm
        exact (smul_eq_zero.mp this).resolve_left pF
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact hv (zer v)
    refine ⟨sqc, fun S => ?_⟩
    rcases subsingleton_or_nontrivial S with h | h
    · exact .inl inferInstance
    have uni := unique_of_cyclic_sq S p S.isPGroup (fun H hH => by
      have c : Nat.card (H.map (S : Subgroup G).subtype) = p ^ 2 :=
        (card_map_of_injective (S : Subgroup G).subtype_injective).trans hH
      have := sqc _ c
      exact (H.equivMapOfInjective _ (S : Subgroup G).subtype_injective).isCyclic.mpr this)
    obtain ⟨n, hn, card⟩ := S.isPGroup.nontrivial_iff_card.mp h
    rcases ((Classification.certificate (p := p) hn card).1).mp uni with c | ⟨p2, h3, e⟩
    · exact .inl c
    · exact .inr ⟨p2, n, h3, e⟩
  · intro S
    have key : ∀ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3), g ^ 8 = 1 →
        ∀ v : Fin 2 → ZMod 3, Matrix.mulVec g.val v = v → v ≠ 0 → g = 1 := by
      decide +kernel
    have q := (sol13_sylow.{0}.2.1 S).1
    refine ⟨q, fun g v hv v0 => Subtype.ext (key g.val ?_ v hv v0)⟩
    obtain ⟨e⟩ := q
    have : g ^ 8 = 1 := by
      have h := pow_card_eq_one' (G := S) (x := g)
      rwa [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card] at h
    exact congrArg Subtype.val this

/-! ### Shared lemmas for exercises 9 and 15 -/

section Frame
open Arche.Lessons.Nilpotent.MaximalAbelianNormal

lemma coset_inv {G : Type*} [Group G] [Finite G] {m : ℕ} (hm : 3 ≤ m) (A : Subgroup G)
    (x : G) (gen : zpowers x = A) (hx : orderOf x = 2 ^ m) (ρ : G →* (ZMod (2 ^ m))ˣ)
    (ker : ρ.ker = A) (act : ∀ g : G, ∀ k : ℤ, (k : ZMod (2 ^ m)) = (ρ g).val → g * x * g⁻¹ = x ^ k)
    (g : G) (hg : (ρ g).val = 1 + 2 ^ (m - 1)) :
    g ∉ A ∧ g ^ 2 ∈ A ∧ ((zpowers (ρ g)).comap ρ).Normal ∧
      Nat.card ((zpowers (ρ g)).comap ρ) = 2 ^ (m + 1) ∧ x ∈ (zpowers (ρ g)).comap ρ ∧
      ∃ c : ℤ, orderOf (x ^ c * g) = 2 ∧ x ^ c * g ∉ A := by
  have root := Arche.Lessons.Astra.PgroupsCyclicMaximalSubgroup1.Square.certificate m hm
  have ne1 : ρ g ≠ 1 := by
    intro e
    rw [e, Units.val_one] at hg
    have d := root.2.2.1
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or] at d
    exact d.1.2.1 hg
  have sq : (ρ g) ^ 2 = 1 := (root.2.1 _).mpr (.inr (.inr (.inl hg)))
  have out : g ∉ A := by rw [← ker, MonoidHom.mem_ker]; exact ne1
  have g2 : g ^ 2 ∈ A := by rw [← ker, MonoidHom.mem_ker, map_pow]; exact sq
  have o2 : orderOf (ρ g) = 2 := orderOf_eq_prime sq ne1
  set B := (zpowers (ρ g)).comap ρ with hB
  have Bn : B.Normal := by
    have : (zpowers (ρ g)).Normal := inferInstance
    exact this.comap ρ
  have xA : x ∈ A := gen ▸ mem_zpowers x
  have le : A ≤ B := by
    intro a ha
    change ρ a ∈ zpowers (ρ g)
    rw [show ρ a = 1 by rw [← MonoidHom.mem_ker, ker]; exact ha]
    exact one_mem _
  have gB : g ∈ B := mem_zpowers (ρ g)
  have sizeA : Nat.card A = 2 ^ m := by rw [← gen, Nat.card_zpowers, hx]
  have idx : A.relIndex B = 2 := by
    rw [← ker, relIndex_ker, hB, map_comap_eq_self (zpowers_le.mpr ⟨g, rfl⟩), Nat.card_zpowers, o2]
  have sizeB : Nat.card B = 2 ^ (m + 1) := by
    have h := A.relIndex_mul_card B
    rw [inf_of_le_left le, idx, sizeA, ← pow_succ'] at h
    exact h.symm
  refine ⟨out, g2, Bn, sizeB, le xA, ?_⟩
  let x' : B := ⟨x, le xA⟩
  let g' : B := ⟨g, gB⟩
  have out' : g' ∉ zpowers x' := by
    intro h
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp h
    have : x ^ k = g := congrArg Subtype.val hk
    exact out (this ▸ zpow_mem xA k)
  have act' : g' * x' * g'⁻¹ = x' ^ (1 + (2 : ℤ) ^ (m - 1)) :=
    Subtype.ext (act g _ (by push_cast; exact hg.symm))
  have s' : g' ^ 2 ∈ zpowers x' := by
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (show g ^ 2 ∈ zpowers x from gen ▸ g2)
    exact mem_zpowers_iff.mpr ⟨k, Subtype.ext hk⟩
  have hx' : orderOf x' = 2 ^ m := (Subgroup.orderOf_mk _ _).trans hx
  obtain ⟨y, hy, oy⟩ := Classification.outsider hm hx' out' act' s'
  have yA : y.val ∉ A := by
    intro h
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (show y.val ∈ zpowers x from gen ▸ h)
    exact hy (mem_zpowers_iff.mpr ⟨k, Subtype.ext hk⟩)
  have ry : ρ y.val = ρ g := by
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (show ρ y.val ∈ zpowers (ρ g) from y.property)
    rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
    · have : ρ y.val = 1 := by
        rw [← hk, zpow_mul, show (ρ g) ^ (2 : ℤ) = 1 by exact_mod_cast sq, one_zpow]
      exact (yA (by rw [← ker]; exact this)).elim
    · rw [← hk, zpow_add, zpow_mul, show (ρ g) ^ (2 : ℤ) = 1 by exact_mod_cast sq, one_zpow,
        one_mul, zpow_one]
  have mem : y.val * g⁻¹ ∈ zpowers x := by
    rw [gen, ← ker, MonoidHom.mem_ker, map_mul, map_inv, ry, mul_inv_cancel]
  obtain ⟨c, hc⟩ := mem_zpowers_iff.mp mem
  have e : x ^ c * g = y.val := by rw [hc, inv_mul_cancel_right]
  refine ⟨c, ?_, e ▸ yA⟩
  rw [e, Subgroup.orderOf_coe, oy]

lemma frame (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (pg : IsPGroup p G) :
    (∃ A : Subgroup G, IsMaximalAbelianNormal A) ∧
      ∀ A : Subgroup G, IsMaximalAbelianNormal A → centralizer (A : Set G) = A := by
  obtain ⟨e, s⟩ := MaximalNormalAbelianInPGroups.enlarge_by_a_central_element.{_, 0}.1 p G pg
  exact ⟨e, fun A hA => (s A hA).1⟩

/-- `x.grp.pgroups.unique-subgroup-of-order-p.09.solution`. -/
theorem sol09 :
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime], IsPGroup p G →
      (∃! P : Subgroup G, Nat.card P = p) →
      (∃ A : Subgroup G, IsMaximalAbelianNormal A) ∧
      ∀ A : Subgroup G, IsMaximalAbelianNormal A →
        -- line D
        (centralizer (A : Set G) = A ∧ (∃! P : Subgroup A, Nat.card P = p) ∧ IsCyclic A ∧
          (A = ⊤ → IsCyclic G)) ∧
        ∃ (x : G) (ρ : G →* (ZMod (Nat.card A))ˣ),
          -- line I
          (zpowers x = A ∧ ρ.ker = A ∧
            ∀ g : G, ∀ k : ℤ, (k : ZMod (Nat.card A)) = (ρ g).val → g * x * g⁻¹ = x ^ k) ∧
          -- line A
          (A ≠ ⊤ → IsPGroup p ρ.range ∧ Nontrivial ρ.range ∧
            ∃ B : Subgroup G, (∃ Q : Subgroup (ZMod (Nat.card A))ˣ,
              Q ≤ ρ.range ∧ Nat.card Q = p ∧ B = Q.comap ρ) ∧
              A ≤ B ∧ A.relIndex B = p ∧ ¬ ∀ a b : B, a * b = b * a) ∧
          -- line F
          (∀ B : Subgroup G, A ≤ B → A.relIndex B = p →
            IsCyclic (A.subgroupOf B) ∧ (A.subgroupOf B).index = p ∧
            (∃! P : Subgroup B, Nat.card P = p) ∧ ¬ IsCyclic B ∧ p = 2 ∧
              ∃ n, 3 ≤ n ∧ Nonempty (B ≃* QuaternionGroup (2 ^ (n - 2)))) ∧
          -- lines H, E and B
          (A ≠ ⊤ → ∃ m, Nat.card A = 2 ^ m ∧
            (4 ≤ A.index → 3 ≤ m ∧ ∃ g : G, (ρ g).val = 1 + 2 ^ (m - 1)) ∧
            (3 ≤ m → ∀ g : G, g * x * g⁻¹ = x ^ (1 + 2 ^ (m - 1)) →
              (∃ t : ℤ, g ^ 2 = x ^ (2 * t)) ∧ (∃ c : ℤ, orderOf (x ^ c * g) = 2 ∧ x ^ c * g ∉ A) ∧
              False) ∧
            A.index = 2 ∧ (∀ B : Subgroup G, A ≤ B → A.relIndex B = p → B = ⊤) ∧
            ∃ n, 3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2))))) ∧
    -- line C is false
    (Nat.card (center (QuaternionGroup 2)) = 2 ∧
      (∃! P : Subgroup (QuaternionGroup 2), Nat.card P = 2) ∧
      (∃ A : Subgroup (QuaternionGroup 2), IsMaximalAbelianNormal A) ∧
      ∀ A : Subgroup (QuaternionGroup 2), IsMaximalAbelianNormal A →
        Nat.card A = 4 ∧ center (QuaternionGroup 2) ≠ A) ∧
    -- line G is false
    (∀ m, 3 ≤ m → ¬ IsCyclic (ZMod (2 ^ m))ˣ) := by
  have two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_, ?_, fun m hm =>
    (Arche.Lessons.Astra.PgroupsCyclicMaximalSubgroup1.Square.certificate m hm).2.2.2.2⟩
  swap
  · have c8 : Nat.card (QuaternionGroup 2) = 2 ^ 3 := by
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; rfl
    have cz : Nat.card (center (QuaternionGroup 2)) = 2 := by
      have e : (center (QuaternionGroup 2) : Set (QuaternionGroup 2)) = {1, .a 2} := by
        ext g
        rw [SetLike.mem_coe, mem_center_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        revert g
        decide
      change Nat.card (center (QuaternionGroup 2) : Set (QuaternionGroup 2)) = 2
      rw [e, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
    have pg : IsPGroup 2 (QuaternionGroup 2) := IsPGroup.of_card c8
    obtain ⟨ex, cen⟩ := frame _ 2 pg
    refine ⟨cz, ((Classification.certificate (p := 2) (by norm_num : 1 ≤ 3) c8).1).mpr
      (.inr ⟨rfl, le_refl 3, ⟨MulEquiv.refl _⟩⟩), ex, fun A hA => ?_⟩
    have c := cen A hA
    have nab : ¬ A ≤ center (QuaternionGroup 2) := by
      intro le
      have top : centralizer (A : Set (QuaternionGroup 2)) = ⊤ := centralizer_eq_top_iff_subset.mpr le
      rw [c] at top
      have : A = center (QuaternionGroup 2) := le_antisymm le (top ▸ le_top)
      rw [top] at this
      rw [← this, Subgroup.card_top, c8] at cz
      norm_num at cz
    have A4 : Nat.card A = 4 := by
      obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (c8 ▸ Subgroup.card_subgroup_dvd_card A)
      interval_cases k
      · exact (nab (by rw [Subgroup.card_eq_one.mp (e.trans (pow_zero 2))]; exact bot_le)).elim
      · have nA : A.Normal := hA.prop.1
        have e2 : Nat.card A = 2 := e.trans (pow_one 2)
        refine (nab fun a ha => ?_).elim
        rw [mem_center_iff]
        intro g
        by_cases a1 : a = 1
        · simp [a1]
        have conj : g * a * g⁻¹ = a := by
          by_contra ne
          have c1 : g * a * g⁻¹ ≠ 1 := by rwa [Ne, conj_eq_one_iff]
          have : 2 < Nat.card A := by
            have inj : Function.Injective (![1, ⟨a, ha⟩, ⟨g * a * g⁻¹, nA.conj_mem a ha g⟩] :
                Fin 3 → A) := by
              intro i j h
              fin_cases i <;> fin_cases j <;> simp [Subtype.ext_iff] at h ⊢
              all_goals first
                | exact a1 h | exact a1 h.symm | exact ne h | exact ne h.symm
                | exact c1 h.symm
            have := Nat.card_le_card_of_injective _ inj
            rw [Nat.card_fin] at this
            omega
          omega
        exact mul_inv_eq_iff_eq_mul.mp conj
      · exact e
      · have top : A = ⊤ := Subgroup.eq_top_of_card_eq A (e.trans c8.symm)
        have := hA.prop.2 (.a 1) (top ▸ mem_top _) (.xa 0) (top ▸ mem_top _)
        exact absurd this (by decide)
    refine ⟨A4, fun h => ?_⟩
    rw [← h, cz] at A4
    norm_num at A4
  intro G _ _ p hp pg uni
  obtain ⟨ex, cen⟩ := frame G p pg
  refine ⟨ex, fun A ma => ?_⟩
  have c := cen A ma
  have an : A.Normal := ma.prop.1
  let _ : CommGroup A := { (inferInstance : Group A) with
    mul_comm := fun a b => Subtype.ext (ma.prop.2 a a.property b b.property) }
  have abG : A = ⊤ → ∀ a b : G, a * b = b * a := fun e a b =>
    ma.prop.2 a (e ▸ mem_top a) b (e ▸ mem_top b)
  have Gnt : Nontrivial G := by
    obtain ⟨P, hP, _⟩ := uni
    rcases subsingleton_or_nontrivial G with h | h
    · rw [Nat.card_of_subsingleton (1 : P)] at hP
      exact (hp.out.ne_one hP.symm).elim
    · exact h
  have Ane : A ≠ ⊥ := by
    intro e
    have top : A = ⊤ := by
      refine (eq_top_iff' A).mpr fun g => ?_
      rw [← c, mem_centralizer_iff, e]
      simp
    exact bot_ne_top (e ▸ top)
  have uniA := Classification.inheritUnique pg uni A Ane
  obtain ⟨m, hm, size⟩ := (pg.to_subgroup A).nontrivial_iff_card.mp
    (Finite.one_lt_card_iff_nontrivial.mp (A.one_lt_card_iff_ne_bot.mpr Ane))
  have ca : IsCyclic A :=
    (AbelianUniqueSubgroupOfOrderP.count_the_solutions hp.out hm size).mp uniA
  have cycG : A = ⊤ → IsCyclic G := fun e =>
    (MulEquiv.isCyclic ((MulEquiv.subgroupCongr e).trans Subgroup.topEquiv)).mp ca
  refine ⟨⟨c, uniA, ca, cycG⟩, ?_⟩
  have : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨x, gen, hx, ρ, ker, act⟩ := Classification.action A c _ rfl
  have pgR : IsPGroup p ρ.range := pg.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  have lineF : ∀ B : Subgroup G, A ≤ B → A.relIndex B = p →
      IsCyclic (A.subgroupOf B) ∧ (A.subgroupOf B).index = p ∧
      (∃! P : Subgroup B, Nat.card P = p) ∧ ¬ IsCyclic B ∧ p = 2 ∧
        ∃ n, 3 ≤ n ∧ Nonempty (B ≃* QuaternionGroup (2 ^ (n - 2))) := by
    intro B le idx
    have lt : A < B := le.lt_of_ne (by
      intro e; rw [e, relIndex_self] at idx; exact hp.out.ne_one idx.symm)
    have cyc : IsCyclic (A.subgroupOf B) := (subgroupOfEquivOfLe le).isCyclic.mpr ca
    have uB := Classification.inheritUnique pg uni B
      (bot_lt_iff_ne_bot.mp (lt_of_le_of_lt bot_le lt))
    have sizeB := A.relIndex_mul_card B
    rw [inf_of_le_left le, idx, size, ← pow_succ'] at sizeB
    have nc : ¬ IsCyclic B := by
      intro cy
      let _ := IsCyclic.commGroup (α := B)
      exact lt.not_ge (show B ≤ A from fun b hb => by
        rw [← c]
        exact mem_centralizer_iff.mpr fun a ha =>
          congrArg Subtype.val (mul_comm (⟨a, le ha⟩ : B) ⟨b, hb⟩))
    rcases Listing.classify sizeB.symm cyc idx uB with cy | ⟨p2, h3, e⟩
    · exact (nc cy).elim
    exact ⟨cyc, idx, uB, nc, p2, m + 1, h3, e⟩
  have lineA : A ≠ ⊤ → IsPGroup p ρ.range ∧ Nontrivial ρ.range ∧
      ∃ B : Subgroup G, (∃ Q : Subgroup (ZMod (Nat.card A))ˣ,
        Q ≤ ρ.range ∧ Nat.card Q = p ∧ B = Q.comap ρ) ∧
        A ≤ B ∧ A.relIndex B = p ∧ ¬ ∀ a b : B, a * b = b * a := by
    intro proper
    have nt : Nontrivial ρ.range := by
      rw [← Finite.one_lt_card_iff_nontrivial, ← index_ker, ker]
      exact one_lt_index_of_ne_top proper
    obtain ⟨k, hk, card⟩ := pgR.nontrivial_iff_card.mp nt
    obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := ρ.range) p
      (by rw [card]; exact dvd_pow_self p hk.ne')
    have ov : orderOf v.val = p := by rw [Subgroup.orderOf_coe, hv]
    set B := (zpowers v.val).comap ρ with hB
    have le : A ≤ B := by
      intro a ha
      change ρ a ∈ zpowers v.val
      rw [show ρ a = 1 by rw [← MonoidHom.mem_ker, ker]; exact ha]
      exact one_mem _
    have idx : A.relIndex B = p := by
      rw [← ker, relIndex_ker, hB, map_comap_eq_self (zpowers_le.mpr v.property), Nat.card_zpowers, ov]
    refine ⟨pgR, nt, B, ⟨_, zpowers_le.mpr v.property, (Nat.card_zpowers _).trans ov, rfl⟩, le, idx, fun ab => ?_⟩
    have lt : A < B := le.lt_of_ne (by
      intro e; rw [← e, relIndex_self] at idx; exact hp.out.ne_one idx.symm)
    exact lt.not_ge (show B ≤ A from fun b hb => by
      rw [← c]
      exact mem_centralizer_iff.mpr fun a ha => congrArg Subtype.val (ab ⟨a, le ha⟩ ⟨b, hb⟩))
  refine ⟨x, ρ, ⟨gen, ker, act⟩, lineA, lineF, fun proper => ?_⟩
  obtain ⟨_, _, B, _, le, idx, _⟩ := lineA proper
  have p2 := (lineF B le idx).2.2.2.2.1
  subst p2
  have E : 3 ≤ m → ∀ g : G, g * x * g⁻¹ = x ^ (1 + 2 ^ (m - 1)) →
      (∃ t : ℤ, g ^ 2 = x ^ (2 * t)) ∧ (∃ d : ℤ, orderOf (x ^ d * g) = 2 ∧ x ^ d * g ∉ A) ∧
        False := by
    intro m3 g hg
    have hxm : orderOf x = 2 ^ m := hx.trans size
    have goal : ∀ (M : ℕ) (ρ : G →* (ZMod M)ˣ), M = 2 ^ m → ρ.ker = A →
        (∀ g : G, ∀ k : ℤ, (k : ZMod M) = (ρ g).val → g * x * g⁻¹ = x ^ k) →
        (ρ g).val = 1 + 2 ^ (m - 1) →
        g ∉ A ∧ g ^ 2 ∈ A ∧ ∃ d : ℤ, orderOf (x ^ d * g) = 2 ∧ x ^ d * g ∉ A := by
      intro M ρ e ker act hv
      subst e
      obtain ⟨o, g2, _, _, _, d⟩ := coset_inv m3 A x gen hxm ρ ker act g hv
      exact ⟨o, g2, d⟩
    have val : (ρ g).val = 1 + 2 ^ (m - 1) := by
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective (ρ g).val
      have h1 := (act g k hk).symm.trans hg
      have h2 : x ^ k = x ^ ((1 : ℤ) + 2 ^ (m - 1)) := by exact_mod_cast h1
      rw [zpow_eq_zpow_iff_modEq, hx, ← ZMod.intCast_eq_intCast_iff] at h2
      rw [← hk, h2]
      push_cast
      ring
    obtain ⟨o, g2, d⟩ := goal _ ρ size ker act val
    have gx : g ^ 2 ∈ zpowers x := gen.symm ▸ g2
    obtain ⟨s, hs⟩ := mem_zpowers_iff.mp gx
    have pair : IsPair 2 (m + 1) x g (1 + (2 : ℤ) ^ (m - 1)) s :=
      ⟨hxm, gen.symm ▸ o, by
        have : (1 : ℤ) + 2 ^ (m - 1) = ((1 + 2 ^ (m - 1) : ℕ) : ℤ) := by push_cast; ring
        rw [this, zpow_natCast]; exact hg, hs.symm⟩
    have even : (2 : ℤ) ∣ s := by
      have a := Int.modEq_zero_iff_dvd.1 (CyclicIndexNormalForm.admissible pair).2
      have e1 : m + 1 - 1 = m := by omega
      have e2 : (2 : ℤ) ^ m = 2 ^ (m - 1) * 2 := by rw [← pow_succ]; congr 1; omega
      rw [e1] at a
      rw [show ((2 : ℕ) : ℤ) = 2 from rfl, add_sub_cancel_left, e2, mul_comm s] at a
      exact Int.dvd_of_mul_dvd_mul_left (by positivity) a
    obtain ⟨t, rfl⟩ := even
    refine ⟨⟨t, hs.symm⟩, d, ?_⟩
    obtain ⟨c0, od, nd⟩ := d
    have nx : x ^ c0 * g ∉ zpowers x := gen.symm ▸ nd
    have eq : zpowers (x ^ c0 * g) = zpowers (x ^ (orderOf x / 2)) :=
      uni.unique ((Nat.card_zpowers _).trans od) ((Nat.card_zpowers _).trans
        (orderOf_pow_orderOf_div (orderOf_pos x).ne' (hxm.symm ▸ dvd_pow_self 2 (by omega))))
    exact nx ((show zpowers (x ^ c0 * g) ≤ zpowers x by
      rw [eq]; exact zpowers_le.mpr (pow_mem (mem_zpowers x) _)) (mem_zpowers _))
  have two_idx : A.index = 2 := by
    have key : ∀ (M : ℕ) (ρ : G →* (ZMod M)ˣ), M = 2 ^ m → ρ.ker = A →
        (∀ g : G, ∀ k : ℤ, (k : ZMod M) = (ρ g).val → g * x * g⁻¹ = x ^ k) → A.index = 2 := by
      intro M ρ e ker act
      subst e
      exact Classification.twoIndex pg uni A proper hm x gen (hx.trans size) ρ ker act
    exact key _ ρ size ker act
  have lineH : 4 ≤ A.index → 3 ≤ m ∧ ∃ g : G, (ρ g).val = 1 + 2 ^ (m - 1) := by
    intro big
    have key : ∀ (M : ℕ) (ρ : G →* (ZMod M)ˣ), M = 2 ^ m → ρ.ker = A →
        3 ≤ m ∧ ∃ g : G, (ρ g).val = 1 + 2 ^ (m - 1) := by
      intro M ρ e ker
      subst e
      have big' : 4 ≤ Nat.card ρ.range := by rw [← index_ker, ker]; exact big
      have h3 : 3 ≤ m := by
        have le := big'.trans ρ.range.card_le_card_group
        rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at le
        by_contra! sm
        interval_cases m <;> contradiction
      obtain ⟨v, ⟨g, rfl⟩, hv⟩ := Classification.large h3 ρ.range
        (pg.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective) big'
      exact ⟨h3, g, hv⟩
    exact key _ ρ size ker
  refine ⟨m, size, lineH, E, two_idx, fun B le' idx' => ?_, ?_⟩
  · have h1 := A.relIndex_mul_card B
    rw [inf_of_le_left le', idx'] at h1
    have h2 := A.card_mul_index
    rw [two_idx, mul_comm] at h2
    exact Subgroup.eq_top_of_card_eq B (h1.symm.trans h2)
  have nc : ¬ IsCyclic G := by
    intro cy
    let _ := IsCyclic.commGroup (α := G)
    exact proper ((eq_top_iff' A).mpr fun g => by
      rw [← c]; exact mem_centralizer_iff.mpr fun a _ => mul_comm _ _)
  have Gnz : Nat.card G ≠ 0 := Nat.card_pos.ne'
  obtain ⟨n, hn, card⟩ := pg.nontrivial_iff_card.mp Gnt
  rcases ((Classification.certificate (p := 2) hn card).1).mp uni with cy | ⟨_, h3, e⟩
  · exact (nc cy).elim
  · exact ⟨n, h3, e⟩

end Frame

/-! ### Exercise 15 -/

section Fifteen
open Arche.Lessons.Nilpotent.MaximalAbelianNormal

/-- `G` has a normal Klein four-subgroup. -/
def HasNormalKlein (G : Type*) [Group G] : Prop :=
  ∃ V : Subgroup G, V.Normal ∧ Nat.card V = 4 ∧ ∀ v ∈ V, v ^ 2 = 1

lemma hasNormalKlein_iff (G : Type*) [Group G] :
    HasNormalKlein G ↔
      ∃ V : Subgroup G, V.Normal ∧ Nonempty (V ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  have sq : ∀ a : Multiplicative (ZMod 2 × ZMod 2), a ^ 2 = 1 := by decide
  have c : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
    rw [Nat.card_eq_fintype_card]; rfl
  constructor
  · rintro ⟨V, n, c4, h⟩
    refine ⟨V, n, ?_⟩
    have nc : ¬ IsCyclic V := by
      intro cy
      obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := V)
      have : g ^ 2 = 1 := Subtype.ext (h g g.property)
      have d := orderOf_dvd_of_pow_eq_one this
      rw [hg, c4] at d
      omega
    have k1 : IsKleinFour V := by
      have : Finite V := Nat.finite_of_card_ne_zero (by omega)
      have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      refine ⟨c4, ?_⟩
      have d : Monoid.exponent V ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one
        fun g => Subtype.ext (h g g.property)
      rcases (Nat.dvd_prime Nat.prime_two).mp d with e | e
      · exact (not_subsingleton V (Monoid.exp_eq_one_iff.mp e)).elim
      · exact e
    have k2 : IsKleinFour (Multiplicative (ZMod 2 × ZMod 2)) := by
      refine ⟨c, ?_⟩
      have d : Monoid.exponent (Multiplicative (ZMod 2 × ZMod 2)) ∣ 2 :=
        Monoid.exponent_dvd_of_forall_pow_eq_one sq
      rcases (Nat.dvd_prime Nat.prime_two).mp d with e | e
      · have := Monoid.exp_eq_one_iff.mp e
        exact absurd (Subsingleton.elim (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)) 1)
          (by decide)
      · exact e
    exact IsKleinFour.nonempty_mulEquiv
  · rintro ⟨V, n, ⟨e⟩⟩
    refine ⟨V, n, (Nat.card_congr e.toEquiv).trans c, fun v hv => ?_⟩
    have : (⟨v, hv⟩ : V) ^ 2 = 1 := e.injective (by rw [map_pow, map_one, sq])
    exact congrArg Subtype.val this

lemma HasNormalKlein.congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    HasNormalKlein G → HasNormalKlein H := by
  rintro ⟨V, n, c, h⟩
  refine ⟨V.map e.toMonoidHom, n.map _ e.surjective, ?_, ?_⟩
  · exact (card_map_of_injective e.injective).trans c
  · rintro _ ⟨v, hv, rfl⟩
    rw [← map_pow, h v hv, map_one]

lemma noKlein_of_unique {G : Type*} [Group G] (uni : ∃! P : Subgroup G, Nat.card P = 2) :
    ¬ HasNormalKlein G := by
  rintro ⟨V, _, c, h⟩
  obtain ⟨P, hP, hu⟩ := uni
  have : Finite P := Nat.finite_of_card_ne_zero (by omega)
  have le : V ≤ P := by
    intro v hv
    by_cases v1 : v = 1
    · rw [v1]; exact one_mem _
    have : orderOf v = 2 := orderOf_eq_prime (h v hv) v1
    rw [← hu (zpowers v) ((Nat.card_zpowers v).trans this)]
    exact mem_zpowers v
  have := Subgroup.card_dvd_of_le le
  rw [c, hP] at this
  omega

lemma noKlein_of_cyclic {G : Type*} [Group G] (cyc : IsCyclic G) : ¬ HasNormalKlein G := by
  rintro ⟨V, _, c, h⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := V)
  have : g ^ 2 = 1 := Subtype.ext (h g g.property)
  have d := orderOf_dvd_of_pow_eq_one this
  rw [hg, c] at d
  omega

/-- Step 5 for the dihedral and semidihedral data. -/
lemma noKlein_of_pair {G : Type*} [Group G] {n : ℕ} (hn : 4 ≤ n) (card : Nat.card G = 2 ^ n)
    {x y : G} {r : ℤ} (h : IsPair 2 n x y r 0) (hr : r = -1 ∨ r = -1 + 2 ^ (n - 2)) :
    ¬ HasNormalKlein G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rintro ⟨V, vn, c, sq⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [card]; positivity)
  have idx := index_eq (by omega : 1 ≤ n) card h.order
  have big : 8 ≤ 2 ^ (n - 1) := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 3 ≤ n - 1 by omega)
    simpa using this
  obtain ⟨g, gV, gx⟩ : ∃ g ∈ V, g ∉ zpowers x := by
    by_contra! le
    have : IsCyclic V := Subgroup.isCyclic_of_le (show V ≤ zpowers x from le)
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := V)
    have : g ^ 2 = 1 := Subtype.ext (sq g g.property)
    have d := orderOf_dvd_of_pow_eq_one this
    rw [hg, c] at d
    omega
  have gy : g * y⁻¹ ∈ zpowers x := by
    rw [Subgroup.mul_mem_iff_of_index_two idx, inv_mem_iff]
    exact ⟨fun a => (gx a).elim, fun a => (h.out a).elim⟩
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp gy
  have ge : g = x ^ k * y := by rw [hk, inv_mul_cancel_right]
  have com : x * g * x⁻¹ * g⁻¹ = x ^ (1 - r) := by
    have e : y * x⁻¹ * y⁻¹ = x ^ (-r) := by
      rw [show y * x⁻¹ * y⁻¹ = (y * x * y⁻¹)⁻¹ by group, h.act, zpow_neg]
    calc x * g * x⁻¹ * g⁻¹ = x * x ^ k * (y * x⁻¹ * y⁻¹) * (x ^ k)⁻¹ := by rw [ge]; group
      _ = x ^ (1 - r) := by rw [e]; group
  have mem : x ^ (1 - r) ∈ V := com ▸ mul_mem (vn.conj_mem g gV x) (inv_mem gV)
  have e := sq _ mem
  rw [← zpow_natCast, ← zpow_mul, ← zpow_zero x, zpow_eq_iff h.order, Int.modEq_zero_iff_dvd] at e
  have big' : (8 : ℤ) ≤ 2 ^ (n - 1) := by exact_mod_cast big
  have q : (2 : ℤ) ^ (n - 1) = 2 * 2 ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
  have d4 : (2 : ℤ) ^ (n - 1) ∣ 4 := by
    rcases hr with rfl | rfl
    · simpa using e
    · have : ((1 - (-1 + (2 : ℤ) ^ (n - 2))) * ((2 : ℕ) : ℤ)) = 4 - 2 ^ (n - 1) := by
        rw [q]; push_cast; ring
      rw [this] at e
      simpa using dvd_add e (dvd_refl ((2 : ℤ) ^ (n - 1)))
  have := Int.le_of_dvd (by norm_num) d4
  omega

/-- The modular group has a normal Klein subgroup. -/
lemma klein_of_modular_pair {G : Type*} [Group G] {n : ℕ} (hn : 4 ≤ n) (card : Nat.card G = 2 ^ n)
    {x y : G} (h : IsPair 2 n x y (1 + (2 : ℤ) ^ (n - 2)) 0) : HasNormalKlein G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨Ω, hΩ, _, c, _⟩ := ModularGroupProperties.part_three (p := 2) (by omega) (fun _ => hn)
    card (by exact_mod_cast h)
  refine ⟨Ω, ⟨fun v hv g => (hΩ _).mpr ?_⟩, by rw [c]; rfl, fun v hv => (hΩ v).mp hv⟩
  rw [conj_pow, (hΩ v).mp hv, mul_one, mul_inv_cancel]

def d4V : Subgroup (DihedralGroup 4) where
  carrier := ({.r 0, .r 2, .sr 0, .sr 2} : Finset (DihedralGroup 4))
  one_mem' := by decide
  mul_mem' := by
    intro a b ha hb
    revert ha hb
    revert a b
    simp only [Finset.mem_coe]
    decide
  inv_mem' := by
    intro a ha
    revert ha
    revert a
    simp only [Finset.mem_coe]
    decide

lemma klein_d4 : HasNormalKlein (DihedralGroup 4) := by
  have m : ∀ v, v ∈ d4V ↔ v ∈ ({.r 0, .r 2, .sr 0, .sr 2} : Finset (DihedralGroup 4)) :=
    fun v => Iff.rfl
  refine ⟨d4V, ⟨fun v hv g => ?_⟩, ?_, fun v hv => ?_⟩
  · rw [m] at hv ⊢
    revert hv
    revert v g
    decide
  · change Nat.card (({.r 0, .r 2, .sr 0, .sr 2} : Finset (DihedralGroup 4)) :
      Set (DihedralGroup 4)) = 4
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rfl
  · rw [m] at hv
    revert hv
    revert v
    decide

lemma main15 (G : Type*) [Group G] [Finite G] (n : ℕ) (card : Nat.card G = 2 ^ n)
    (no : ¬ HasNormalKlein G) :
    IsCyclic G ∨ (∃ n, 3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2)))) ∨
      (∃ n, 4 ≤ n ∧ Nonempty (G ≃* DihedralGroup (2 ^ (n - 1)))) ∨
      (∃ (n : ℕ) (hn : 4 ≤ n), Nonempty (G ≃* Semidihedral n (by omega))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases cyc : IsCyclic G
  · exact .inl cyc
  have pg : IsPGroup 2 G := IsPGroup.of_card card
  -- Step 0
  have step0 : ∀ N : Subgroup G, N.Normal → (∀ a ∈ N, ∀ b ∈ N, a * b = b * a) → IsCyclic N := by
    intro N nn ab
    by_contra nc
    let K : Subgroup G :=
      { carrier := {g | g ∈ N ∧ g ^ 2 = 1}
        one_mem' := ⟨one_mem _, one_pow _⟩
        mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
          rw [(Commute.mul_pow (ab a ha.1 b hb.1)), ha.2, hb.2, one_mul]⟩
        inv_mem' := fun ha => ⟨inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
    have Kn : K.Normal := ⟨fun a ha g => ⟨nn.conj_mem a ha.1 g, by
      rw [conj_pow, ha.2, mul_one, mul_inv_cancel]⟩⟩
    have pgN := pg.to_subgroup N
    have Nne : Nontrivial N := by
      rcases subsingleton_or_nontrivial N with h | h
      · exact (nc inferInstance).elim
      · exact h
    obtain ⟨m, hm, size⟩ := pgN.nontrivial_iff_card.mp Nne
    let _ : CommGroup N := { (inferInstance : Group N) with
      mul_comm := fun a b => Subtype.ext (ab a a.property b b.property) }
    have nu : ¬ ∃! P : Subgroup N, Nat.card P = 2 := fun u =>
      nc ((AbelianUniqueSubgroupOfOrderP.count_the_solutions Nat.prime_two hm size).mp u)
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := N) 2
      (by rw [size]; exact dvd_pow_self 2 hm.ne')
    obtain ⟨b, hb, nb⟩ : ∃ b : N, orderOf b = 2 ∧ b ∉ zpowers a := by
      by_contra! all
      refine nu ⟨zpowers a, (Nat.card_zpowers a).trans ha, fun Q hQ => ?_⟩
      have : Finite Q := Nat.finite_of_card_ne_zero (by rw [hQ]; decide)
      obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' (G := Q) 2 (by rw [hQ])
      have oq : orderOf q.val = 2 := by rw [Subgroup.orderOf_coe, hq]
      have eq : zpowers q.val = Q :=
        Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr q.property) (by rw [hQ, Nat.card_zpowers, oq])
      rw [← eq]
      refine Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr (all _ oq)) ?_
      rw [Nat.card_zpowers, Nat.card_zpowers, ha, oq]
    have big : 4 ≤ Nat.card K := by
      have sqa : a.val ∈ K := ⟨a.property, by
        rw [← SubmonoidClass.coe_pow, ← ha, pow_orderOf_eq_one]; rfl⟩
      have sqb : b.val ∈ K := ⟨b.property, by
        rw [← SubmonoidClass.coe_pow, ← hb, pow_orderOf_eq_one]; rfl⟩
      obtain ⟨j, _, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (card ▸ Subgroup.card_subgroup_dvd_card K)
      rcases j with _ | _ | j
      · have : K = ⊥ := Subgroup.card_eq_one.mp (e.trans (pow_zero 2))
        rw [this] at sqa
        have : a = 1 := Subtype.ext (mem_bot.mp sqa)
        rw [this, orderOf_one] at ha
        omega
      · have e2 : Nat.card K = 2 := e.trans (pow_one 2)
        have a1 : a.val ≠ 1 := by
          intro h
          have : a = 1 := Subtype.ext h
          rw [this, orderOf_one] at ha
          omega
        have : zpowers a.val = K := Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr sqa)
          (by rw [e2, Nat.card_zpowers, Subgroup.orderOf_coe, ha])
        rw [← this] at sqb
        obtain ⟨k, hk⟩ := mem_zpowers_iff.mp sqb
        exact (nb (mem_zpowers_iff.mpr ⟨k, Subtype.ext hk⟩)).elim
      · rw [e]
        exact Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 2 ≤ j + 1 + 1 by omega)
    obtain ⟨j, _, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (card ▸ Subgroup.card_subgroup_dvd_card K)
    have j2 : 2 ≤ j := by
      by_contra! h
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show j ≤ 1 by omega)
      omega
    obtain ⟨M, Mn, le, cM⟩ :=
      (Arche.Lessons.Astra.PgroupsSubgroupsOfEveryOrder1.Around.certificate (p := 2) card K e).1 2 j2
    exact no ⟨M, Mn, cM, fun v hv => (le hv).2⟩
  -- Step 1
  obtain ⟨ex, cen⟩ := frame G 2 pg
  obtain ⟨A, ma⟩ := ex
  have c := cen A ma
  have an : A.Normal := ma.prop.1
  have ca : IsCyclic A := step0 A an ma.prop.2
  have proper : A ≠ ⊤ := fun e =>
    cyc ((MulEquiv.isCyclic ((MulEquiv.subgroupCongr e).trans Subgroup.topEquiv)).mp ca)
  have nab : ¬ ∀ a b : G, a * b = b * a := fun ab =>
    proper ((eq_top_iff' A).mpr fun g => by
      rw [← c]; exact mem_centralizer_iff.mpr fun a _ => ab _ _)
  have Ane : A ≠ ⊥ := by
    intro e
    refine proper ((eq_top_iff' A).mpr fun g => ?_)
    rw [← c, mem_centralizer_iff, e]
    simp
  obtain ⟨m, hm, size⟩ := (pg.to_subgroup A).nontrivial_iff_card.mp
    (Finite.one_lt_card_iff_nontrivial.mp (A.one_lt_card_iff_ne_bot.mpr Ane))
  obtain ⟨x, gen, hx, ρ, ker, act⟩ := Classification.action A c _ size
  have nt : Nontrivial ρ.range := by
    rw [← Finite.one_lt_card_iff_nontrivial, ← index_ker, ker]
    exact one_lt_index_of_ne_top proper
  have pgR : IsPGroup 2 ρ.range := pg.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  have m2 : 2 ≤ m := by
    by_contra! h
    have : m = 1 := by omega
    subst this
    have : Subsingleton (ZMod (2 ^ 1))ˣ := by
      change Subsingleton (ZMod 2)ˣ
      infer_instance
    exact not_subsingleton ρ.range inferInstance
  -- Step 2
  have step2 : 3 ≤ m → ∀ g : G, (ρ g).val ≠ 1 + 2 ^ (m - 1) := by
    intro m3 g hg
    obtain ⟨_, _, Bn, sizeB, xB, d, od, nd⟩ := coset_inv m3 A x gen hx ρ ker act g hg
    set B := (zpowers (ρ g)).comap ρ with hB
    have gB : g ∈ B := mem_zpowers (ρ g)
    let x' : B := ⟨x, xB⟩
    let y' : B := ⟨x ^ d * g, mul_mem (zpow_mem xB d) gB⟩
    have out : y' ∉ zpowers x' := by
      intro h
      obtain ⟨k, hk⟩ := mem_zpowers_iff.mp h
      have : x ^ k = x ^ d * g := congrArg Subtype.val hk
      exact nd (this ▸ zpow_mem (gen ▸ mem_zpowers x) k)
    have act' : y' * x' * y'⁻¹ = x' ^ (1 + (2 : ℤ) ^ (m + 1 - 2)) := by
      refine Subtype.ext ?_
      change (x ^ d * g) * x * (x ^ d * g)⁻¹ = x ^ (1 + (2 : ℤ) ^ (m + 1 - 2))
      have h1 : g * x * g⁻¹ = x ^ (1 + (2 : ℤ) ^ (m - 1)) := act g _ (by push_cast; exact hg.symm)
      rw [show m + 1 - 2 = m - 1 by omega,
        show (x ^ d * g) * x * (x ^ d * g)⁻¹ = x ^ d * (g * x * g⁻¹) * (x ^ d)⁻¹ by group, h1]
      group
    have pow' : y' ^ 2 = x' ^ (0 : ℤ) := by
      rw [zpow_zero]
      refine Subtype.ext ?_
      change (x ^ d * g) ^ 2 = 1
      rw [← od, pow_orderOf_eq_one]
    have pair : IsPair 2 (m + 1) x' y' (1 + (2 : ℤ) ^ (m + 1 - 2)) 0 :=
      ⟨(Subgroup.orderOf_mk _ _).trans hx, out, act', pow'⟩
    obtain ⟨Ω, hΩ, _, cΩ, _⟩ := ModularGroupProperties.part_three (p := 2) (n := m + 1)
      (by omega) (fun _ => by omega) sizeB (by exact_mod_cast pair)
    refine no ⟨Ω.map B.subtype, ⟨?_⟩, ?_, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩ h
      have mem : h * v.val * h⁻¹ ∈ B := Bn.conj_mem _ v.property h
      refine ⟨⟨_, mem⟩, (hΩ _).mpr (Subtype.ext ?_), rfl⟩
      have : v.val ^ 2 = 1 := congrArg Subtype.val ((hΩ v).mp hv)
      change (h * v.val * h⁻¹) ^ 2 = 1
      rw [conj_pow, this, mul_one, mul_inv_cancel]
    · exact (card_map_of_injective B.subtype_injective).trans (cΩ.trans (by norm_num))
    · rintro _ ⟨v, hv, rfl⟩
      exact congrArg Subtype.val ((hΩ v).mp hv)
  -- Step 3
  have two : A.index = 2 := by
    have key : ∀ (M : ℕ), M = 2 ^ m → ∀ (ρ : G →* (ZMod M)ˣ), ρ.ker = A → 4 ≤ A.index →
        3 ≤ m ∧ ∃ g : G, (ρ g).val = 1 + 2 ^ (m - 1) := by
      intro M e ρ ker big
      subst e
      have big' : 4 ≤ Nat.card ρ.range := by rw [← index_ker, ker]; exact big
      have h3 : 3 ≤ m := by
        have le := big'.trans ρ.range.card_le_card_group
        rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at le
        by_contra! sm
        interval_cases m; contradiction
      obtain ⟨v, ⟨g, rfl⟩, hv⟩ := Classification.large h3 ρ.range
        (pg.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective) big'
      exact ⟨h3, g, hv⟩
    have low := one_lt_index_of_ne_top proper
    obtain ⟨j, hj⟩ := pg.index A
    have small : ¬ 4 ≤ A.index := fun big => by
      obtain ⟨h3, g, hg⟩ := key _ rfl ρ ker big
      exact step2 h3 g hg
    rcases j with _ | _ | j
    · rw [hj] at low; simp at low
    · simpa using hj
    · exact (small (hj ▸ Nat.pow_le_pow_right (by norm_num : 0 < 2)
        (show 2 ≤ j + 1 + 1 by omega))).elim
  -- Step 4
  have cardG : Nat.card G = 2 ^ (m + 1) := by
    have h := A.card_mul_index
    rw [size, two, ← pow_succ] at h
    exact h.symm
  have ord : orderOf x = 2 ^ (m + 1 - 1) := by simpa using hx
  obtain ⟨y, yout⟩ : ∃ y, y ∉ zpowers x := by
    by_contra! all
    exact proper (gen ▸ (eq_top_iff' _).mpr all)
  obtain ⟨r, s, pair⟩ := exists_data (p := 2) (n := m + 1) (by omega) cardG ord yout
  by_cases big : 4 ≤ m + 1
  swap
  · have m1 : m = 2 := by omega
    subst m
    rcases CyclicMaximalSubgroup.order_eight cardG nab pair with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact (no (klein_d4.congr e.symm)).elim
    · exact .inr (.inl ⟨3, le_refl 3, ⟨e⟩⟩)
  obtain ⟨F, ⟨e⟩⟩ := CyclicMaximalSubgroup.two_case big cardG nab pair
  cases F
  · exact .inr (.inr (.inl ⟨m + 1, big, ⟨e⟩⟩))
  · exact .inr (.inl ⟨m + 1, by omega, ⟨e⟩⟩)
  · exact .inr (.inr (.inr ⟨m + 1, big, ⟨e⟩⟩))
  · have e' : G ≃* Modular 2 (m + 1) (by omega) := e
    have k : HasNormalKlein (Modular 2 (m + 1) (by omega)) :=
      klein_of_modular_pair big (card_model (by omega) _) (isPair_model _)
    exact (no (k.congr e'.symm)).elim

/-- `x.grp.pgroups.unique-subgroup-of-order-p.15.solution`. -/
theorem sol15 :
    (∀ (G : Type*) [Group G] [Finite G], IsPGroup 2 G →
      ((¬ ∃ V : Subgroup G, V.Normal ∧ Nonempty (V ≃* Multiplicative (ZMod 2 × ZMod 2))) ↔
        IsCyclic G ∨ (∃ n, 3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2)))) ∨
          (∃ n, 4 ≤ n ∧ Nonempty (G ≃* DihedralGroup (2 ^ (n - 1)))) ∨
          (∃ (n : ℕ) (hn : 4 ≤ n), Nonempty (G ≃* Semidihedral n (by omega))))) ∧
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime], Odd p → IsPGroup p G →
      ((¬ ∃ V : Subgroup G, V.Normal ∧ Nonempty (V ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)))
        ↔ IsCyclic G)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨fun G _ _ pg => ?_, fun G _ _ p hp odd pg => ?_⟩
  · rw [← hasNormalKlein_iff]
    obtain ⟨n, card⟩ := IsPGroup.iff_card.mp pg
    refine ⟨main15 G n card, ?_⟩
    rintro (cyc | ⟨k, hk, ⟨e⟩⟩ | ⟨k, hk, ⟨e⟩⟩ | ⟨k, hk, ⟨e⟩⟩) h
    · exact noKlein_of_cyclic cyc h
    · have c : Nat.card (QuaternionGroup (2 ^ (k - 2))) = 2 ^ k := card_quaternion (by omega)
      have u := ((Classification.certificate (p := 2) (by omega : 1 ≤ k) c).1).mpr
        (.inr ⟨rfl, hk, ⟨MulEquiv.refl _⟩⟩)
      exact noKlein_of_unique u (h.congr e)
    · exact noKlein_of_pair hk (card_dihedral (by omega)) (isPair_dihedral k) (.inl rfl) (h.congr e)
    · exact noKlein_of_pair hk (card_model (by omega) _) (isPair_model _) (.inr rfl) (h.congr e)
  · constructor
    · intro no
      by_contra nc
      have : Nontrivial G := by
        rcases subsingleton_or_nontrivial G with h | h
        · exact (nc inferInstance).elim
        · exact h
      obtain ⟨N, nn, _, e⟩ := Rank.rank odd pg nc
      exact no ⟨N, nn, e⟩
    · rintro cyc ⟨V, _, ⟨e⟩⟩
      have : IsCyclic (Multiplicative (ZMod p) × Multiplicative (ZMod p)) :=
        (e.isCyclic).mp inferInstance
      have co := (Group.isCyclic_prod_iff.mp this).2.2
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.coprime_self] at co
      exact hp.out.ne_one co

end Fifteen

/-! ### Exercise 8 -/

section Eight

/-- `D₈ → D₄`, the quotient by the central involution `x⁴`. -/
def piD : DihedralGroup 8 →* DihedralGroup 4 where
  toFun g := match g with
    | .r i => .r (ZMod.castHom (show 4 ∣ 8 by decide) (ZMod 4) i)
    | .sr i => .sr (ZMod.castHom (show 4 ∣ 8 by decide) (ZMod 4) i)
  map_one' := by decide
  map_mul' := by decide

/-- `D₄ → D₈`, onto `⟨x², y⟩`. -/
def iD : DihedralGroup 4 →* DihedralGroup 8 where
  toFun g := match g with
    | .r i => .r (2 * (i.val : ZMod 8))
    | .sr i => .sr (2 * (i.val : ZMod 8))
  map_one' := by decide
  map_mul' := by decide

/-- `Q₈ → V₄`. -/
def piQ : QuaternionGroup 2 →* Multiplicative (ZMod 2 × ZMod 2) where
  toFun g := match g with
    | .a i => Multiplicative.ofAdd (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) i, 0)
    | .xa i => Multiplicative.ofAdd (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) i, 1)
  map_one' := by decide
  map_mul' := by decide

/-- `x.grp.pgroups.unique-subgroup-of-order-p.08.solution`. -/
theorem sol08 :
    -- step 4 is true for abelian `E` with `E/Z₀` not cyclic
    (∀ (E : Type*) [CommGroup E] (Z : Subgroup E), Nat.card E = 8 → ¬ IsCyclic (E ⧸ Z) →
      ∃ K : Subgroup E, (∀ g, g ∈ K ↔ g ^ 2 = 1) ∧ 4 ≤ Nat.card K) ∧
    -- the non-abelian groups of order 8 are `D₄` and `Q₈`, and step 4 is false for both
    (∀ (E : Type*) [Group E], Nat.card E = 8 → (¬ ∀ a b : E, a * b = b * a) →
      Nonempty (E ≃* DihedralGroup 4) ∨ Nonempty (E ≃* QuaternionGroup 2)) ∧
    ({g : DihedralGroup 4 | g ^ 2 = 1} = {1, .r 2, .sr 0, .sr 1, .sr 2, .sr 3} ∧
      Nat.card {g : DihedralGroup 4 | g ^ 2 = 1} = 6 ∧
      ¬ ∃ K : Subgroup (DihedralGroup 4), (K : Set (DihedralGroup 4)) = {g | g ^ 2 = 1}) ∧
    ({g : QuaternionGroup 2 | g ^ 2 = 1} = {1, .a 2} ∧
      ∃ K : Subgroup (QuaternionGroup 2), (K : Set (QuaternionGroup 2)) = {g | g ^ 2 = 1} ∧
        Nat.card K = 2) ∧
    -- the case `G = D₈`, `w = x⁴`
    ((∀ g : DihedralGroup 8, g * .r 4 = .r 4 * g) ∧ orderOf (DihedralGroup.r 4 : DihedralGroup 8) = 2 ∧
      Function.Surjective piD ∧ piD.ker = zpowers (.r 4) ∧
      (Subgroup.closure {.r 2, .sr 0} : Subgroup (DihedralGroup 8)).Normal ∧
      Nonempty ((Subgroup.closure {.r 2, .sr 0} : Subgroup (DihedralGroup 8)) ≃* DihedralGroup 4) ∧
      ((Subgroup.closure {.r 2, .sr 0}).map piD).Normal ∧
      Nat.card ((Subgroup.closure {.r 2, .sr 0}).map piD) = 4 ∧
      ∀ g ∈ (Subgroup.closure {.r 2, .sr 0}).map piD, g ^ 2 = 1) ∧
    -- the case `G = Q₈`
    ((∀ g : QuaternionGroup 2, g * .a 2 = .a 2 * g) ∧ orderOf (QuaternionGroup.a 2 : QuaternionGroup 2) = 2 ∧
      Function.Surjective piQ ∧ piQ.ker = zpowers (.a 2)) ∧
    -- steps 1, 2, 3, 5, 6
    (∀ (G : Type*) [Group G] [Finite G], IsPGroup 2 G → Nontrivial G →
      ∃ w ∈ center G, orderOf w = 2) ∧
    (∀ (G : Type*) [Group G] [Finite G], IsPGroup 2 G → ¬ IsCyclic G →
      ∀ w ∈ center G, orderOf w = 2 → ∀ [(zpowers w).Normal], IsCyclic (G ⧸ zpowers w) →
        (∀ a b : G, a * b = b * a) ∧
        ∃ a b : G, a ≠ b ∧ orderOf a = 2 ∧ orderOf b = 2 ∧
          (Subgroup.closure {a, b}).Normal ∧ Nat.card (Subgroup.closure {a, b}) = 4 ∧ ∀ g ∈ Subgroup.closure {a, b}, g ^ 2 = 1) ∧
    (∀ (G : Type*) [Group G] [Finite G] (Z : Subgroup G) [Z.Normal], Nat.card Z = 2 →
      ∀ Eb : Subgroup (G ⧸ Z), Eb.Normal → Nat.card Eb = 4 →
        (Eb.comap (QuotientGroup.mk' Z)).Normal ∧ Z ≤ Eb.comap (QuotientGroup.mk' Z) ∧
        Nat.card (Eb.comap (QuotientGroup.mk' Z)) = 8) ∧
    (∀ (G : Type*) [Group G] [Finite G], IsPGroup 2 G → ∀ E : Subgroup G, E.Normal →
      ∀ K : Subgroup G, (∀ g, g ∈ K ↔ g ∈ E ∧ g ^ 2 = 1) → 4 ≤ Nat.card K →
        (∀ φ : MulAut E, ∀ k : E, k.val ∈ K → (φ k).val ∈ K) ∧ K.Normal ∧
        ∃ N : Subgroup G, N.Normal ∧ N ≤ K ∧ Nat.card N = 4 ∧ (∀ g ∈ N, g ^ 2 = 1) ∧
          Nonempty (N ≃* Multiplicative (ZMod 2 × ZMod 2))) ∧
    -- the corresponding step 4 for odd `p`
    (∀ (E : Type*) [Group E] (p : ℕ) [Fact p.Prime], p ≠ 2 → Nat.card E = p ^ 3 → ¬ IsCyclic E →
      ∃ K : Subgroup E, (∀ g, g ∈ K ↔ g ^ p = 1) ∧ p ^ 2 ≤ Nat.card K) := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro E _ Z c nc
    have : Finite E := Nat.finite_of_card_ne_zero (by omega)
    have nE : ¬ IsCyclic E := fun cy =>
      nc (isCyclic_of_surjective (QuotientGroup.mk' Z) (QuotientGroup.mk'_surjective Z))
    refine ⟨(powMonoidHom 2 : E →* E).ker, fun g => Iff.rfl, ?_⟩
    have c' : Nat.card E = 2 ^ 3 := c
    have nu : Nat.card (powMonoidHom 2 : E →* E).ker ≠ 2 := by
      intro h
      refine nE ((AbelianUniqueSubgroupOfOrderP.count_the_solutions Nat.prime_two
        (by norm_num : 1 ≤ 3) c').mp ⟨_, h, fun Q hQ => ?_⟩)
      refine Subgroup.eq_of_le_of_card_ge (fun x hx => ?_) (by rw [h, hQ])
      have : (⟨x, hx⟩ : Q) ^ 2 = 1 := hQ ▸ pow_card_eq_one'
      exact congrArg Subtype.val this
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := E) 2 (by rw [c']; norm_num)
    have xm : x ∈ (powMonoidHom 2 : E →* E).ker := by
      change x ^ 2 = 1
      rw [← hx, pow_orderOf_eq_one]
    have d : 2 ∣ Nat.card (powMonoidHom 2 : E →* E).ker := by
      have := orderOf_dvd_natCard (⟨x, xm⟩ : (powMonoidHom 2 : E →* E).ker)
      rwa [Subgroup.orderOf_mk, hx] at this
    have pos : 0 < Nat.card (powMonoidHom 2 : E →* E).ker := Nat.card_pos
    omega
  · intro E _ c nab
    have c' : Nat.card E = 2 ^ 3 := c
    have : Finite E := Nat.finite_of_card_ne_zero (by omega)
    have : ∃ x : E, orderOf x = 4 := by
      by_contra! h
      have sq : ∀ x : E, x ^ 2 = 1 := by
        intro x
        obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (c' ▸ orderOf_dvd_natCard x)
        interval_cases k
        · rw [orderOf_eq_one_iff.mp e, one_pow]
        · rw [show 2 = orderOf x from e.symm, pow_orderOf_eq_one]
        · exact (h x e).elim
        · have cy : IsCyclic E := isCyclic_of_orderOf_eq_card x (e.trans c'.symm)
          exact (nab (IsCyclic.commGroup (α := E)).mul_comm).elim
      refine nab fun a b => ?_
      have inv : ∀ x : E, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_right (by rw [← pow_two, sq])
      rw [← inv (a * b), mul_inv_rev, inv, inv]
    obtain ⟨x, hx⟩ := this
    have cA : Nat.card (zpowers x) = 4 := (Nat.card_zpowers x).trans hx
    have idx : (zpowers x).index = 2 := by
      have h := (zpowers x).card_mul_index
      rw [cA, c] at h
      omega
    obtain ⟨y, w, r, s, pair⟩ := CyclicMaximalSubgroup.exists_pair (p := 2) (n := 3) (by norm_num) c'
      (A := zpowers x) inferInstance idx
    exact CyclicMaximalSubgroup.order_eight c' nab pair
  · ext g
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert g
    decide
  · rw [Nat.card_eq_fintype_card]
    decide
  · rintro ⟨K, hK⟩
    have m : ∀ g : DihedralGroup 4, g ^ 2 = 1 → g ∈ K := fun g hg => by
      rw [← SetLike.mem_coe, hK]; exact hg
    have : DihedralGroup.sr 0 * DihedralGroup.sr 1 ∈ K :=
      mul_mem (m (.sr 0) (by decide)) (m (.sr 1) (by decide))
    rw [← SetLike.mem_coe, hK] at this
    exact absurd this (show ¬ (DihedralGroup.sr 0 * DihedralGroup.sr 1 : DihedralGroup 4) ^ 2 = 1 by
      decide)
  · ext g
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert g
    decide
  · have o : orderOf (QuaternionGroup.a 2 : QuaternionGroup 2) = 2 :=
      orderOf_eq_prime (by decide) (by decide)
    refine ⟨zpowers (.a 2), ?_, (Nat.card_zpowers _).trans o⟩
    ext g
    rw [SetLike.mem_coe, Set.mem_ofPred_eq]
    constructor
    · intro h
      have := pow_card_eq_one' (G := zpowers (QuaternionGroup.a 2 : QuaternionGroup 2)) (x := ⟨g, h⟩)
      rw [(Nat.card_zpowers _).trans o] at this
      exact congrArg Subtype.val this
    · intro h
      have : ∀ g : QuaternionGroup 2, g ^ 2 = 1 → g = 1 ∨ g = .a 2 := by decide
      rcases this g h with rfl | rfl
      · exact one_mem _
      · exact mem_zpowers _
  · have o : orderOf (DihedralGroup.r 4 : DihedralGroup 8) = 2 :=
      orderOf_eq_prime (by decide) (by decide)
    have inj : Function.Injective iD := by
      refine (injective_iff_map_eq_one iD).mpr ?_
      decide
    have rng : iD.range = Subgroup.closure {.r 2, .sr 0} := by
      refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
      · rintro _ ⟨g, rfl⟩
        have a : (DihedralGroup.r 2 : DihedralGroup 8) ∈ Subgroup.closure {.r 2, .sr 0} :=
          Subgroup.subset_closure (Set.mem_insert _ _)
        have b : (DihedralGroup.sr 0 : DihedralGroup 8) ∈ Subgroup.closure {.r 2, .sr 0} :=
          Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
        have gen : ∀ g : DihedralGroup 4, ∃ k : Fin 4,
            iD g = DihedralGroup.r 2 ^ k.val ∨ iD g = .sr 0 * DihedralGroup.r 2 ^ k.val := by
          decide
        obtain ⟨k, h | h⟩ := gen g
        · rw [h]; exact pow_mem a _
        · rw [h]; exact mul_mem b (pow_mem a _)
      · rintro g (rfl | rfl)
        · exact ⟨.r 1, by decide⟩
        · exact ⟨.sr 0, by decide⟩
    have nrm : iD.range.Normal := by
      refine ⟨fun g hg h => ?_⟩
      obtain ⟨a, rfl⟩ := hg
      have : ∀ (h : DihedralGroup 8) (a : DihedralGroup 4), ∃ b, iD b = h * iD a * h⁻¹ := by
        decide
      exact this h a
    have surj : Function.Surjective piD := by
      unfold Function.Surjective
      decide
    have cE : Nat.card ((Subgroup.closure {.r 2, .sr 0}).map piD) = 4 ∧
        ∀ g ∈ (Subgroup.closure {.r 2, .sr 0}).map piD, g ^ 2 = 1 := by
      have e : (Subgroup.closure {.r 2, .sr 0}).map piD = (piD.comp iD).range := by
        rw [← rng, MonoidHom.range_comp]
      rw [e]
      have k : ∀ g, piD.comp iD g = 1 ↔ g = 1 ∨ g = .r 2 := by decide
      have kc : Nat.card (piD.comp iD).ker = 2 := by
        have ke : ((piD.comp iD).ker : Set (DihedralGroup 4)) = {1, .r 2} := by
          ext g
          exact k g
        change Nat.card ((piD.comp iD).ker : Set (DihedralGroup 4)) = 2
        rw [ke, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
      refine ⟨?_, ?_⟩
      · have h := (piD.comp iD).ker.card_mul_index
        rw [index_ker, kc, DihedralGroup.nat_card] at h
        omega
      · rintro _ ⟨g, rfl⟩
        revert g
        decide
    refine ⟨by decide, o, surj, ?_, rng ▸ nrm, ?_, (rng ▸ nrm).map piD surj, cE⟩
    · ext g
      rw [MonoidHom.mem_ker]
      have k : ∀ g : DihedralGroup 8, piD g = 1 ↔ g = 1 ∨ g = .r 4 := by decide
      rw [k]
      constructor
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact mem_zpowers _
      · rintro ⟨n, rfl⟩
        rw [← k]
        change piD ((.r 4 : DihedralGroup 8) ^ n) = 1
        rw [map_zpow, show piD (.r 4) = 1 by decide, one_zpow]
    · rw [← rng]
      exact ⟨(MonoidHom.ofInjective inj).symm⟩
  · have o : orderOf (QuaternionGroup.a 2 : QuaternionGroup 2) = 2 :=
      orderOf_eq_prime (by decide) (by decide)
    have surj : Function.Surjective piQ := by
      unfold Function.Surjective
      decide
    refine ⟨by decide, o, surj, ?_⟩
    ext g
    rw [MonoidHom.mem_ker]
    have k : ∀ g : QuaternionGroup 2, piQ g = 1 ↔ g = 1 ∨ g = .a 2 := by decide
    rw [k]
    constructor
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact mem_zpowers _
    · rintro ⟨n, rfl⟩
      rw [← k]
      change piQ ((.a 2 : QuaternionGroup 2) ^ n) = 1
      rw [map_zpow, show piQ (.a 2) = 1 by decide, one_zpow]
  · intro G _ _ pg nt
    have := pg.center_nontrivial
    obtain ⟨Z, Zle, hZ⟩ := exists_card_p (p := 2) pg (center G) (fun e => by
      have h1 := Finite.one_lt_card (α := center G)
      rw [e, Subgroup.card_bot] at h1
      omega)
    have : Finite Z := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' (G := Z) 2 (by rw [hZ])
    exact ⟨w.val, Zle w.property, by rw [Subgroup.orderOf_coe, hw]⟩
  · intro G _ _ pg nc w wc ow _ cyc
    have ab : ∀ a b : G, a * b = b * a := by
      refine (commGroupOfCyclicCenterQuotient (QuotientGroup.mk' (zpowers w)) ?_).mul_comm
      rw [QuotientGroup.ker_mk']
      exact zpowers_le.mpr wc
    refine ⟨ab, ?_⟩
    let _ : CommGroup G := { ‹Group G› with mul_comm := ab }
    have nt : Nontrivial G := by
      rcases subsingleton_or_nontrivial G with h | h
      · exact (nc inferInstance).elim
      · exact h
    obtain ⟨n, hn, card⟩ := pg.nontrivial_iff_card.mp nt
    have nu : ¬ ∃! P : Subgroup G, Nat.card P = 2 := fun u =>
      nc ((AbelianUniqueSubgroupOfOrderP.count_the_solutions Nat.prime_two hn card).mp u)
    have zw : Nat.card (zpowers w) = 2 := (Nat.card_zpowers w).trans ow
    obtain ⟨b, ob, nb⟩ : ∃ b : G, orderOf b = 2 ∧ b ∉ zpowers w := by
      by_contra! all
      refine nu ⟨_, zw, fun Q hQ => ?_⟩
      have : Finite Q := Nat.finite_of_card_ne_zero (by omega)
      obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' (G := Q) 2 (by rw [hQ])
      have oq : orderOf q.val = 2 := by rw [Subgroup.orderOf_coe, hq]
      have eq : zpowers q.val = Q :=
        Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr q.property) (by rw [hQ, Nat.card_zpowers, oq])
      rw [← eq]
      exact Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr (all _ oq))
        (by rw [Nat.card_zpowers, Nat.card_zpowers, ow, oq])
    have ne : w ≠ b := fun h => nb (h ▸ mem_zpowers w)
    have sqg : ∀ g ∈ Subgroup.closure {w, b}, g ^ 2 = 1 := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        · rw [← ow, pow_orderOf_eq_one]
        · rw [← ob, pow_orderOf_eq_one]
      | one => exact one_pow _
      | mul x y _ _ hx hy => rw [mul_pow, hx, hy, one_mul]
      | inv x _ hx => rw [inv_pow, hx, inv_one]
    have card4 : Nat.card (Subgroup.closure {w, b}) = 4 := by
      have le : zpowers w ≤ Subgroup.closure {w, b} := zpowers_le.mpr (Subgroup.subset_closure (Set.mem_insert _ _))
      have bm : b ∈ Subgroup.closure {w, b} := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
      have e : Subgroup.closure {w, b} = zpowers w ⊔ zpowers b := by
        rw [Set.insert_eq, Subgroup.closure_union, Subgroup.zpowers_eq_closure, Subgroup.zpowers_eq_closure]
      have inf : zpowers w ⊓ zpowers b = ⊥ := by
        have dvd : Nat.card (zpowers w ⊓ zpowers b : Subgroup G) ∣ 2 :=
          zw ▸ Subgroup.card_dvd_of_le inf_le_left
        rcases (Nat.dvd_prime Nat.prime_two).mp dvd with c | c
        · exact Subgroup.card_eq_one.mp c
        · have e1 : zpowers w ⊓ zpowers b = zpowers w :=
            Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [c, zw])
          have e2 : zpowers w ⊓ zpowers b = zpowers b :=
            Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [c, Nat.card_zpowers, ob])
          exact (nb (e1.symm.trans e2 ▸ mem_zpowers b)).elim
      have h1 := Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalQuotient
        (zpowers w) (zpowers b)).toEquiv
      have s1 := Subgroup.card_eq_card_quotient_mul_card_subgroup ((zpowers b).subgroupOf (zpowers w))
      have s2 := Subgroup.card_eq_card_quotient_mul_card_subgroup
        ((zpowers b).subgroupOf (zpowers w ⊔ zpowers b))
      have c1 : Nat.card ((zpowers b).subgroupOf (zpowers w)) = 1 := by
        have : (zpowers b).subgroupOf (zpowers w) = ⊥ := by
          rw [subgroupOf_eq_bot, disjoint_iff, inf_comm]; exact inf
        rw [this, Subgroup.card_bot]
      have c2 : Nat.card ((zpowers b).subgroupOf (zpowers w ⊔ zpowers b)) = 2 :=
        (Nat.card_congr (subgroupOfEquivOfLe le_sup_right).toEquiv).trans
          ((Nat.card_zpowers b).trans ob)
      rw [c1, mul_one, zw] at s1
      rw [c2, ← h1, ← s1] at s2
      rw [e, s2]
    exact ⟨w, b, ne, ow, ob, inferInstance, card4, sqg⟩
  · intro G _ _ Z _ cZ Eb nE cE
    refine ⟨nE.comap _, ?_, ?_⟩
    · intro z hz
      change (QuotientGroup.mk' Z z) ∈ Eb
      rw [show QuotientGroup.mk' Z z = 1 from (QuotientGroup.eq_one_iff z).mpr hz]
      exact one_mem _
    · have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (Z.subgroupOf
        (Eb.comap (QuotientGroup.mk' Z)))
      have le : Z ≤ Eb.comap (QuotientGroup.mk' Z) := by
        intro z hz
        change (QuotientGroup.mk' Z z) ∈ Eb
        rw [show QuotientGroup.mk' Z z = 1 from (QuotientGroup.eq_one_iff z).mpr hz]
        exact one_mem _
      have c1 : Nat.card (Z.subgroupOf (Eb.comap (QuotientGroup.mk' Z))) = 2 :=
        (Nat.card_congr (subgroupOfEquivOfLe le).toEquiv).trans cZ
      have ri := relIndex_ker (Eb.comap (QuotientGroup.mk' Z)) (QuotientGroup.mk' Z)
      rw [QuotientGroup.ker_mk',
        map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective Z), cE] at ri
      change _ = Z.relIndex (Eb.comap (QuotientGroup.mk' Z)) * _ at h
      rw [ri, c1] at h
      exact h
  · intro G _ _ pg E nE K hK big
    have Kn : K.Normal := ⟨fun a ha g => by
      rw [hK] at ha ⊢
      exact ⟨nE.conj_mem a ha.1 g, by rw [conj_pow, ha.2, mul_one, mul_inv_cancel]⟩⟩
    refine ⟨fun φ k hk => ?_, Kn, ?_⟩
    · rw [hK] at hk ⊢
      refine ⟨(φ k).property, ?_⟩
      have : k ^ 2 = 1 := Subtype.ext hk.2
      have := congrArg φ this
      rw [map_pow, map_one] at this
      exact congrArg Subtype.val this
    obtain ⟨n, card⟩ := IsPGroup.iff_card.mp pg
    obtain ⟨j, _, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (card ▸ Subgroup.card_subgroup_dvd_card K)
    have j2 : 2 ≤ j := by
      by_contra! h
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show j ≤ 1 by omega)
      omega
    obtain ⟨N, Nn, le, cN⟩ :=
      (Arche.Lessons.Astra.PgroupsSubgroupsOfEveryOrder1.Around.certificate (p := 2) card K e).1 2 j2
    have sq : ∀ g ∈ N, g ^ 2 = 1 := fun g hg => ((hK g).mp (le hg)).2
    obtain ⟨V, _, iso⟩ : ∃ V : Subgroup N, V.Normal ∧
        Nonempty (V ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
      refine (hasNormalKlein_iff N).mp ⟨⊤, inferInstance, ?_, fun v _ => ?_⟩
      · rw [Subgroup.card_top, cN]; norm_num
      · exact Subtype.ext (sq v v.property)
    obtain ⟨f⟩ := iso
    have Vtop : V = ⊤ := by
      refine Subgroup.eq_top_of_card_eq V ?_
      have c4 : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
        rw [Nat.card_eq_fintype_card]; rfl
      rw [Nat.card_congr f.toEquiv, c4, cN]; norm_num
    exact ⟨N, Nn, le, by rw [cN]; norm_num, sq,
      ⟨((MulEquiv.subgroupCongr Vtop).trans Subgroup.topEquiv).symm.trans f⟩⟩
  · intro E _ p hp odd c nc
    have : Finite E := Nat.finite_of_card_ne_zero (c ▸ pow_ne_zero _ hp.out.ne_zero)
    by_cases ab : ∀ a b : E, a * b = b * a
    · let _ : CommGroup E := { ‹Group E› with mul_comm := ab }
      refine ⟨(powMonoidHom p : E →* E).ker, fun g => Iff.rfl, ?_⟩
      have nu : Nat.card (powMonoidHom p : E →* E).ker ≠ p := by
        intro h
        refine nc ((AbelianUniqueSubgroupOfOrderP.count_the_solutions hp.out
          (by norm_num : 1 ≤ 3) c).mp ⟨_, h, fun Q hQ => ?_⟩)
        refine Subgroup.eq_of_le_of_card_ge (fun x hx => ?_) (by rw [h, hQ])
        have : (⟨x, hx⟩ : Q) ^ p = 1 := hQ ▸ pow_card_eq_one'
        exact congrArg Subtype.val this
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := E) p
        (by rw [c]; exact dvd_pow_self p (by norm_num))
      have xm : x ∈ (powMonoidHom p : E →* E).ker := by
        change x ^ p = 1
        rw [← hx, pow_orderOf_eq_one]
      have d : p ∣ Nat.card (powMonoidHom p : E →* E).ker := by
        have := orderOf_dvd_natCard (⟨x, xm⟩ : (powMonoidHom p : E →* E).ker)
        rwa [Subgroup.orderOf_mk, hx] at this
      obtain ⟨j, _, e⟩ := (Nat.dvd_prime_pow hp.out).mp (c ▸ Subgroup.card_subgroup_dvd_card
        (powMonoidHom p : E →* E).ker)
      rcases j with _ | _ | j
      · rw [e, pow_zero] at d
        exact (hp.out.not_dvd_one d).elim
      · exact (nu (e.trans (pow_one p))).elim
      · rw [e]; exact Nat.pow_le_pow_right hp.out.pos (by omega)
    · have h := Arche.Lessons.Astra.PgroupsOrderPCubed1.Omega.certificate odd c ab
      dsimp only at h
      obtain ⟨_, mem, _, _, o⟩ := h
      refine ⟨_, mem, ?_⟩
      rcases o with ⟨c3, _⟩ | ⟨c2, _⟩
      · rw [c3]; exact Nat.pow_le_pow_right hp.out.pos (by norm_num)
      · rw [c2]

end Eight

end Arche.Lessons.Sol.L6.B07
