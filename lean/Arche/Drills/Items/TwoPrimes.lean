import Arche.Lessons.Characters.Average
import Arche.Lessons.Characters.Paqb
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.extensions.prime-power-class.two-primes`. The theorem on orders
`pᵃqᵇ` and the fact on averages of roots of unity are taken from `Arche.Lessons.Characters`. `⊤` is the whole group
and `⊥` the subgroup with one element; `centralizer {c}` consists of the elements that commute with `c`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.TwoPrimes

open Subgroup

/-! ### A small class -/

/-- The conjugacy class of `c`. -/
def cls {G : Type*} [Group G] (c : G) : Set G := {x | ∃ g : G, g * c * g⁻¹ = x}

/-- The size of the class is the index of the centraliser. -/
theorem cls_size {G : Type*} [Group G] (c : G) : (cls c).ncard = (centralizer {c}).index := by
  have key : ∀ g h : G, g * c * g⁻¹ = h * c * h⁻¹ ↔ (g : G ⧸ centralizer {c}) = h := fun g h => by
    rw [QuotientGroup.eq, mem_centralizer_singleton_iff]
    constructor
    · intro e
      calc g⁻¹ * h * c = g⁻¹ * (h * c * h⁻¹) * h := by group
        _ = c * (g⁻¹ * h) := by rw [← e]; group
    · intro e
      calc g * c * g⁻¹ = g * (c * (g⁻¹ * h)) * h⁻¹ := by group
        _ = h * c * h⁻¹ := by rw [← e]; group
  let f : G ⧸ centralizer {c} → cls c :=
    Quotient.lift (fun g => ⟨g * c * g⁻¹, g, rfl⟩) fun g h e => Subtype.ext ((key g h).2 (Quotient.sound e))
  have b : Function.Bijective f := by
    constructor
    · rintro ⟨g⟩ ⟨h⟩ e
      exact (key g h).1 (congrArg Subtype.val e)
    · rintro ⟨_, g, rfl⟩
      exact ⟨g, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f b)).symm

/-- The permutations of three things. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

/-- A group with `72` elements in which all three sizes occur. -/
abbrev Seventy : Type := S3 × S3 × Multiplicative (ZMod 2)

/-- The exchange `(1 2)`. -/
abbrev s : S3 := Equiv.swap 0 1

/-- A subgroup of order `8` of `Seventy`. -/
def eight : Subgroup Seventy := (zpowers s).prod ((zpowers s).prod ⊤)

/-- Drill `dev.grp.extensions.prime-power-class.two-primes/sizes-of-its-class`. In a group with `72` elements let `c`
commute with all elements of a subgroup `S` of order `8`. The size of the class of `c` is the index of the
centraliser, which contains `S`; so it divides `9`, and it is `1`, `3` or `9`, and not `6` or `8`. Each of the
three sizes occurs. -/
theorem sizes_of_its_class :
    (∀ (G : Type*) [Group G] (S : Subgroup G) (c : G), Nat.card G = 72 → Nat.card S = 8 →
      (∀ x ∈ S, x * c = c * x) →
      S ≤ centralizer {c} ∧ (cls c).ncard = (centralizer {c}).index ∧ (cls c).ncard ∣ 9 ∧
      ((cls c).ncard = 1 ∨ (cls c).ncard = 3 ∨ (cls c).ncard = 9) ∧
      (cls c).ncard ≠ 6 ∧ (cls c).ncard ≠ 8) ∧
    ∀ n ∈ ({1, 3, 9} : Finset ℕ), ∃ (G : Type) (_ : Group G) (S : Subgroup G) (c : G), Nat.card G = 72 ∧
      Nat.card S = 8 ∧ (∀ x ∈ S, x * c = c * x) ∧ (cls c).ncard = n := by
  constructor
  · intro G _ S c hG hS h
    have le : S ≤ centralizer {c} := fun x hx => mem_centralizer_singleton_iff.2 (h x hx)
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
    have i : S.index = 9 := by rw [index_eq_card_div, hG, hS]
    have d : (cls c).ncard ∣ 9 := by rw [cls_size, ← i]; exact index_dvd_of_le le
    have m : (cls c).ncard ∈ Nat.divisors 9 := Nat.mem_divisors.2 ⟨d, by norm_num⟩
    rw [show Nat.divisors 9 = {1, 3, 9} by decide +kernel] at m
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    exact ⟨le, cls_size c, d, m, by omega, by omega⟩
  · have c72 : Nat.card Seventy = 72 := by rw [Nat.card_eq_fintype_card]; rfl
    have c2 : Nat.card (zpowers s) = 2 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [Nat.card_zpowers, orderOf_eq_prime (p := 2) (by decide) (by decide)]
    have c8 : Nat.card eight = 8 := by
      rw [eight, Nat.card_congr (prodEquiv _ _).toEquiv, Nat.card_prod, Nat.card_congr (prodEquiv _ _).toEquiv,
        Nat.card_prod, c2, card_top, Nat.card_eq_fintype_card]
      rfl
    have cs : ∀ a ∈ zpowers s, a * s = s * a := by
      rintro _ ⟨k, rfl⟩
      exact ((Commute.refl s).zpow_left k).eq
    have cl : ∀ c : Seventy, (cls c).ncard = (Finset.univ.image fun g : Seventy => g * c * g⁻¹).card := fun c => by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext x
      simp [cls]
    have com : ∀ c ∈ ({1, (s, 1, 1), (s, s, 1)} : Finset Seventy), ∀ x ∈ eight, x * c = c * x := by
      rintro c hc ⟨a, b, z⟩ ⟨ha, hb, -⟩
      have ha := cs a ha
      have hb := cs b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> simp [ha, hb]
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl
    · exact ⟨Seventy, inferInstance, eight, 1, c72, c8, com _ (by simp), by rw [cl]; decide +kernel⟩
    · exact ⟨Seventy, inferInstance, eight, (s, 1, 1), c72, c8, com _ (by simp), by rw [cl]; decide +kernel⟩
    · exact ⟨Seventy, inferInstance, eight, (s, s, 1), c72, c8, com _ (by simp), by rw [cl]; decide +kernel⟩

/-! ### Which orders? -/

/-- The definition in the drill: a chain of subgroups from `{e}` to the whole group, each normal in the next, with
abelian quotients. -/
def HasChain (G : Type*) [Group G] : Prop :=
  ∃ (r : ℕ) (H : ℕ → Subgroup G), H 0 = ⊥ ∧ H r = ⊤ ∧ ∀ i < r, H i ≤ H (i + 1) ∧
    ∃ _ : ((H i).subgroupOf (H (i + 1))).Normal,
      ∀ a b : H (i + 1) ⧸ (H i).subgroupOf (H (i + 1)), a * b = b * a

/-- This is what Mathlib calls solvable. -/
theorem hasChain_iff (G : Type*) [Group G] : HasChain G ↔ Group.IsSolvable G := by
  constructor
  · rintro ⟨r, H, h0, hr, h⟩
    have key : ∀ i ≤ r, Subgroup.derivedSeries G i ≤ H (r - i) := by
      intro i
      induction i with
      | zero => intro _; rw [Nat.sub_zero, hr]; exact le_top
      | succ i ih =>
        intro hi
        obtain ⟨-, nor, ab⟩ := h (r - (i + 1)) (by omega)
        have e : r - (i + 1) + 1 = r - i := by omega
        rw [Subgroup.derivedSeries_succ, commutator_le]
        intro a ha b hb
        have ha' : a ∈ H (r - (i + 1) + 1) := e ▸ ih (by omega) ha
        have hb' : b ∈ H (r - (i + 1) + 1) := e ▸ ih (by omega) hb
        have := ab (⟨a⁻¹, inv_mem ha'⟩ : H (r - (i + 1) + 1)) (⟨b⁻¹, inv_mem hb'⟩ : H (r - (i + 1) + 1))
        have := mem_subgroupOf.1 (QuotientGroup.eq.1 this.symm)
        simpa [commutatorElement_def, mul_assoc] using this
    exact ⟨⟨r, by have := key r le_rfl; rwa [Nat.sub_self, h0, le_bot_iff] at this⟩⟩
  · rintro ⟨r, hr⟩
    refine ⟨r, fun i => Subgroup.derivedSeries G (r - i), by simpa using hr, by simp, fun i hi => ?_⟩
    have e : r - i = r - (i + 1) + 1 := by omega
    have nor : ((Subgroup.derivedSeries G (r - i)).subgroupOf (Subgroup.derivedSeries G (r - (i + 1)))).Normal := inferInstance
    refine ⟨Subgroup.derivedSeries_antitone G (by omega), nor, ?_⟩
    rintro ⟨a⟩ ⟨b⟩
    refine QuotientGroup.eq.2 (mem_subgroupOf.2 ?_)
    have : (b : G)⁻¹ * (a : G)⁻¹ * b * a ∈ Subgroup.derivedSeries G (r - i) := by
      rw [e, Subgroup.derivedSeries_succ]
      simpa [commutatorElement_def] using commutator_mem_commutator (inv_mem b.2) (inv_mem a.2)
    simpa [mul_assoc] using this

/-- The theorem on orders `pᵃqᵇ`, for primes `p` and `q` and `a, b ≥ 0`. -/
theorem two_primes (G : Type*) [Group G] {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : Nat.card G = p ^ a * q ^ b) : HasChain G :=
  (hasChain_iff G).2 (Arche.Lessons.Characters.Paqb.paqb hp hq G h)

/-- The order `n` has the form `pᵃqᵇ` of the theorem. -/
def Covered (n : ℕ) : Prop := ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ n = p ^ a * q ^ b

/-- An order that three different primes divide does not have this form. -/
theorem not_covered {n x y z : ℕ} (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (xy : x ≠ y) (xz : x ≠ z)
    (yz : y ≠ z) (dx : x ∣ n) (dy : y ∣ n) (dz : z ∣ n) : ¬ Covered n := by
  rintro ⟨p, q, a, b, hp, hq, rfl⟩
  have key : ∀ {t : ℕ}, t.Prime → t ∣ p ^ a * q ^ b → t = p ∨ t = q := fun {t} ht d => by
    rcases (Nat.Prime.dvd_mul ht).1 d with d | d
    · exact .inl ((Nat.prime_dvd_prime_iff_eq ht hp).1 (ht.dvd_of_dvd_pow d))
    · exact .inr ((Nat.prime_dvd_prime_iff_eq ht hq).1 (ht.dvd_of_dvd_pow d))
  rcases key hx dx with a | a <;> rcases key hy dy with b | b <;> rcases key hz dz with c | c <;> omega

/-- A group with `84` elements has a normal subgroup of order `7`, and the quotient has `12 = 2² · 3`. -/
theorem order_84 (G : Type*) [Group G] (h : Nat.card G = 84) : HasChain G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [h]; norm_num)
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨P⟩ : Nonempty (Sylow 7 G) := inferInstance
  have f : (84 : ℕ).factorization 7 = 1 := by
    rw [show 84 = 7 ^ 1 * 12 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.Prime.factorization_pow (by norm_num)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ 7 ∣ 12 by norm_num)]
  have cP : Nat.card P = 7 := by rw [P.card_eq_multiplicity, h, f, pow_one]
  have i : P.index = 12 := by rw [index_eq_card_div, h, cP]
  have one : Nat.card (Sylow 7 G) = 1 := by
    have d : Nat.card (Sylow 7 G) ∈ Nat.divisors 12 := Nat.mem_divisors.2 ⟨i ▸ P.card_dvd_index, by norm_num⟩
    have m : Nat.card (Sylow 7 G) % 7 = 1 := card_sylow_modEq_one 7 G
    revert d m
    generalize Nat.card (Sylow 7 G) = n
    intro d m
    have : n ∈ (Nat.divisors 12).filter fun n => n % 7 = 1 := Finset.mem_filter.2 ⟨d, m⟩
    rw [show (Nat.divisors 12).filter (fun n => n % 7 = 1) = {1} by decide +kernel] at this
    exact Finset.mem_singleton.1 this
  have : Subsingleton (Sylow 7 G) := (Nat.card_eq_one_iff_unique.1 one).1
  have : P.toSubgroup.Normal := P.normal_of_subsingleton
  have a := (hasChain_iff _).1 (two_primes P (p := 7) (q := 7) (a := 1) (b := 0) (by norm_num) (by norm_num)
    (by rw [cP]; norm_num))
  have b := (hasChain_iff _).1 (two_primes (G ⧸ P.toSubgroup) (p := 2) (q := 3) (a := 2) (b := 1) (by norm_num)
    (by norm_num) (by rw [show 2 ^ 2 * 3 ^ 1 = 12 by norm_num, ← i]; rfl))
  exact (hasChain_iff G).2 (Group.isSolvable_of_subgroup_quotient P.toSubgroup)

/-- Drill `dev.grp.extensions.prime-power-class.two-primes/orders-with-two-primes`. The orders `36`, `200` and `1296`
have the form `pᵃqᵇ`, and `60` and `84` have not. All groups of an order of this form are solvable. For `60` there is
a group that is not solvable, the even permutations of five things, and all groups with `84` elements are solvable. -/
theorem orders_with_two_primes :
    (Covered 36 ∧ ¬ Covered 60 ∧ Covered 200 ∧ Covered 1296 ∧ ¬ Covered 84) ∧
    (∀ (G : Type*) [Group G], Covered (Nat.card G) → HasChain G) ∧
    (36 = 2 ^ 2 * 3 ^ 2 ∧ 200 = 2 ^ 3 * 5 ^ 2 ∧ 1296 = 2 ^ 4 * 3 ^ 4 ∧ 60 = 2 ^ 2 * 3 * 5 ∧ 84 = 2 ^ 2 * 3 * 7) ∧
    (Nat.card (alternatingGroup (Fin 5)) = 60 ∧ ¬ HasChain (alternatingGroup (Fin 5))) ∧
    ∀ (G : Type*) [Group G], Nat.card G = 84 → HasChain G := by
  refine ⟨⟨⟨2, 3, 2, 2, by norm_num⟩, ?_, ⟨2, 5, 3, 2, by norm_num⟩, ⟨2, 3, 4, 4, by norm_num⟩, ?_⟩,
    fun G _ ⟨p, q, a, b, hp, hq, h⟩ => two_primes G hp hq h, by norm_num, ⟨?_, fun h => ?_⟩, order_84⟩
  · exact not_covered (x := 2) (y := 3) (z := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_covered (x := 2) (y := 3) (z := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card]; rfl
  · have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
    have c := IsSimpleGroup.comm_iff_isSolvable.2 ((hasChain_iff _).1 h)
    have := c ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
      ⟨Equiv.swap 0 1 * Equiv.swap 1 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
    revert this; decide

/-- Drill `dev.grp.extensions.prime-power-class.two-primes/normal-and-quotient`. A finite group with a normal subgroup
`N` whose order is a power of `2` and a quotient with `45` elements is solvable. The order is `2ᵃ · 3² · 5`, and
`N` and the quotient are solvable by the theorem on orders `pᵃqᵇ`. The last part is the step of the explanation: if
`N` and `G/N` are solvable, so is `G`. -/
theorem normal_and_quotient.{u} :
    (∀ (G : Type u) [Group G] [Finite G] (N : Subgroup G) [N.Normal] (a : ℕ), Nat.card N = 2 ^ a →
      Nat.card (G ⧸ N) = 45 →
      HasChain G ∧ Nat.card G = 2 ^ a * 3 ^ 2 * 5 ∧ HasChain N ∧ HasChain (G ⧸ N) ∧ 45 = 3 ^ 2 * 5) ∧
    ∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal], HasChain N → HasChain (G ⧸ N) → HasChain G := by
  have step : ∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal], HasChain N → HasChain (G ⧸ N) →
      HasChain G := fun G _ N _ a b => by
    have := (hasChain_iff _).1 a
    have := (hasChain_iff _).1 b
    exact (hasChain_iff G).2 (Group.isSolvable_of_subgroup_quotient N)
  refine ⟨fun G _ _ N _ a hN hQ => ?_, step⟩
  have A : HasChain N := two_primes N (p := 2) (q := 2) (a := a) (b := 0) Nat.prime_two Nat.prime_two
    (by rw [hN, pow_zero, mul_one])
  have B : HasChain (G ⧸ N) := two_primes _ (p := 3) (q := 5) (a := 2) (b := 1) (by norm_num) (by norm_num)
    (by rw [hQ]; norm_num)
  have c := card_eq_card_quotient_mul_card_subgroup N
  have d : Nat.card G = 2 ^ a * 3 ^ 2 * 5 := by rw [c, hN, hQ]; ring
  have A' := (hasChain_iff _).1 A
  have B' := (hasChain_iff _).1 B
  exact ⟨(hasChain_iff G).2 (Group.isSolvable_of_subgroup_quotient N), d, A, B, by norm_num⟩

/-! ### Read the trace -/

section Trace

open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A map of a space of dimension `4` with `f² = 1` is given by a diagonal matrix in some basis. -/
theorem diagonal_basis (h4 : finrank ℂ V = 4) (f : End ℂ V) (h : f * f = 1) :
    ∃ (b : Basis (Fin 4) ℂ V) (d : Fin 4 → ℂ), LinearMap.toMatrix b b f = Matrix.diagonal d := by
  classical
  have fin : FiniteDimensional ℂ V := FiniteDimensional.of_finrank_pos (by omega)
  have ff : ∀ v, f (f v) = v := fun v => LinearMap.congr_fun h v
  let P := LinearMap.ker (f - 1)
  let Q := LinearMap.ker (f + 1)
  have mP : ∀ v, v ∈ P ↔ f v = v := fun v => by
    change (f - 1) v = 0 ↔ _
    exact sub_eq_zero
  have mQ : ∀ v, v ∈ Q ↔ f v = -v := fun v => by
    change (f + 1) v = 0 ↔ _
    exact add_eq_zero_iff_eq_neg
  have c : IsCompl P Q := by
    refine IsCompl.of_eq (Submodule.eq_bot_iff _ |>.2 fun v hv => ?_) (Submodule.eq_top_iff'.2 fun v => ?_)
    · have a := (mP v).1 hv.1
      have b := (mQ v).1 hv.2
      have e : (2 : ℂ) • v = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 (a.symm.trans b)
      exact (smul_eq_zero.1 e).resolve_left two_ne_zero
    · refine Submodule.mem_sup.2 ⟨(1 / 2 : ℂ) • (v + f v), (mP _).2 ?_, (1 / 2 : ℂ) • (v - f v), (mQ _).2 ?_, ?_⟩
      · rw [map_smul, map_add, ff, add_comm]
      · rw [map_smul, map_sub, ff, ← smul_neg, neg_sub]
      · module
  let b₀ := ((finBasis ℂ P).prod (finBasis ℂ Q)).map (Submodule.prodEquivOfIsCompl P Q c)
  let e : Fin (finrank ℂ P) ⊕ Fin (finrank ℂ Q) ≃ Fin 4 :=
    Fintype.equivFinOfCardEq (by rw [← finrank_eq_card_basis b₀, h4])
  let b := b₀.reindex e
  have eig : ∀ i, ∃ t : ℂ, f (b i) = t • b i := fun i => by
    rw [Basis.reindex_apply]
    rcases e.symm i with j | j
    · refine ⟨1, ?_⟩
      rw [one_smul]
      refine (mP _).1 ?_
      simp [b₀]
    · refine ⟨-1, ?_⟩
      rw [neg_one_smul]
      refine (mQ _).1 ?_
      simp [b₀]
  choose d hd using eig
  refine ⟨b, d, ?_⟩
  ext i j
  rw [LinearMap.toMatrix_apply, hd, map_smul, _root_.smul_apply, Basis.repr_self, Matrix.diagonal_apply]
  by_cases ij : i = j
  · subst ij; simp
  · simp [ij]

/-- Drill `dev.grp.extensions.prime-power-class.two-primes/minus-ones`. Let `f` be a linear map of a complex vector
space of dimension `4` with `f² = 1` (in the drill `f = ρ(c)`). It has a diagonal matrix in a suitable basis. In each
such basis the entries are `1` or `-1`, and if `k` of them are `-1`, the trace is `4 - 2k`. So `k` is `0`, `1`, `2`,
`4` for the traces `4`, `2`, `0`, `-4`; for the trace `4` the map is the identity, and for `-4` it is `-1`. -/
theorem minus_ones (h4 : finrank ℂ V = 4) (f : End ℂ V) (h : f * f = 1) :
    (∃ (b : Basis (Fin 4) ℂ V) (d : Fin 4 → ℂ), LinearMap.toMatrix b b f = Matrix.diagonal d) ∧
    (∀ (b : Basis (Fin 4) ℂ V) (d : Fin 4 → ℂ), LinearMap.toMatrix b b f = Matrix.diagonal d →
      (∀ i, d i = 1 ∨ d i = -1) ∧
      LinearMap.trace ℂ V f = 4 - 2 * ({i | d i = -1}.ncard : ℂ) ∧
      (LinearMap.trace ℂ V f = 4 → {i | d i = -1}.ncard = 0) ∧
      (LinearMap.trace ℂ V f = 2 → {i | d i = -1}.ncard = 1) ∧
      (LinearMap.trace ℂ V f = 0 → {i | d i = -1}.ncard = 2) ∧
      (LinearMap.trace ℂ V f = -4 → {i | d i = -1}.ncard = 4)) ∧
    (LinearMap.trace ℂ V f = 4 → f = 1) ∧ (LinearMap.trace ℂ V f = -4 → f = -1) := by
  classical
  have key : ∀ (b : Basis (Fin 4) ℂ V) (d : Fin 4 → ℂ), LinearMap.toMatrix b b f = Matrix.diagonal d →
      (∀ i, d i = 1 ∨ d i = -1) ∧ LinearMap.trace ℂ V f = 4 - 2 * ({i | d i = -1}.ncard : ℂ) := by
    intro b d hd
    have sq : ∀ i, d i = 1 ∨ d i = -1 := fun i => by
      have := congrArg (LinearMap.toMatrix b b) h
      rw [LinearMap.toMatrix_mul, hd, Matrix.diagonal_mul_diagonal, LinearMap.toMatrix_one] at this
      have := congrFun (congrFun this i) i
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at this
      exact mul_self_eq_one_iff.1 this
    refine ⟨sq, ?_⟩
    rw [LinearMap.trace_eq_matrix_trace ℂ b, hd, Matrix.trace_diagonal,
      show {i | d i = -1} = ↑(Finset.univ.filter fun i => d i = -1) by ext; simp, Set.ncard_coe_finset]
    have e : ∀ i, d i = 1 - 2 * if d i = -1 then 1 else 0 := fun i => by
      rcases sq i with a | a <;> rw [a] <;> norm_num
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp
  have count : ∀ (n : ℕ) (t : ℂ), t = 4 - 2 * (n : ℂ) → ∀ k : ℕ, t = 4 - 2 * (k : ℂ) → n = k := by
    intro n t a k b
    have : (n : ℂ) = k := by linear_combination (a - b) / 2
    exact_mod_cast this
  obtain ⟨b, d, hd⟩ := diagonal_basis h4 f h
  obtain ⟨sq, tr⟩ := key b d hd
  refine ⟨⟨b, d, hd⟩, fun b d hd => ?_, fun t => ?_, fun t => ?_⟩
  · obtain ⟨sq, tr⟩ := key b d hd
    refine ⟨sq, tr, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩ <;>
    · refine count _ _ tr _ ?_
      rw [t]; norm_num
  · have z := count _ _ tr 0 (by rw [t]; norm_num)
    rw [Set.ncard_eq_zero] at z
    have : d = 1 := funext fun i => (sq i).resolve_right fun a => (z ▸ a : i ∈ (∅ : Set (Fin 4)))
    refine (LinearMap.toMatrix b b).injective ?_
    rw [hd, this, LinearMap.toMatrix_one]; exact Matrix.diagonal_one
  · have z := count _ _ tr 4 (by rw [t]; norm_num)
    have u : {i | d i = -1} = Set.univ := (Set.eq_univ_iff_ncard _).2 (by rw [z]; simp)
    have : d = -1 := funext fun i => (u ▸ Set.mem_univ i : i ∈ {i | d i = -1})
    refine (LinearMap.toMatrix b b).injective ?_
    rw [hd, this, map_neg, LinearMap.toMatrix_one, ← Matrix.diagonal_one, Matrix.diagonal_neg]
    rfl

end Trace

/-! ### Is it an algebraic integer? -/

open Polynomial in
/-- A root of a polynomial with integer coefficients and leading coefficient `1`. -/
def AlgInt (x : ℂ) : Prop := ∃ p : ℤ[X], p.Monic ∧ aeval x p = 0

/-- This is what Mathlib calls integral over the integers. -/
theorem algInt_iff (x : ℂ) : AlgInt x ↔ IsIntegral ℤ x := Iff.rfl

/-- A rational number is an algebraic integer only if it is an integer. -/
theorem rational (q : ℚ) : AlgInt q ↔ ∃ n : ℤ, q = n := by
  rw [algInt_iff]
  constructor
  · intro h
    have : IsIntegral ℤ q := (isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)).1 (by simpa using h)
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
    exact ⟨n, by rw [← hn]; rfl⟩
  · rintro ⟨n, rfl⟩
    simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := n)

open Polynomial in
/-- Drill `dev.grp.extensions.prime-power-class.two-primes/algebraic-integers`. The numbers `√2`, `(1 + √5)/2` and `i`
are algebraic integers, as roots of `x² - 2`, `x² - x - 1` and `x² + 1`, and `3/5` and `(1 + √3)/2` are not. A rational
number is an algebraic integer exactly if it is an integer. The numbers `(1 + √3)/2` and `(1 - √3)/2` are roots of
the same polynomials with integer coefficients, products of algebraic integers are algebraic integers, and the
product of the two is `-1/2`. -/
theorem algebraic_integers :
    (¬ AlgInt (3 / 5) ∧ AlgInt (√2 : ℝ) ∧ AlgInt ((1 + (√5 : ℝ)) / 2) ∧ ¬ AlgInt ((1 + (√3 : ℝ)) / 2) ∧
      AlgInt Complex.I) ∧
    (((√2 : ℝ) : ℂ) ^ 2 - 2 = 0 ∧ ((1 + (√5 : ℝ)) / 2 : ℂ) ^ 2 - (1 + (√5 : ℝ)) / 2 - 1 = 0 ∧
      Complex.I ^ 2 + 1 = 0) ∧
    (∀ q : ℚ, AlgInt q ↔ ∃ n : ℤ, q = n) ∧
    (∀ p : ℤ[X], aeval ((1 + (√3 : ℝ)) / 2 : ℂ) p = 0 ↔ aeval ((1 - (√3 : ℝ)) / 2 : ℂ) p = 0) ∧
    (∀ x y, AlgInt x → AlgInt y → AlgInt (x * y)) ∧
    ((1 + (√3 : ℝ)) / 2 * ((1 - (√3 : ℝ)) / 2) : ℂ) = -1 / 2 := by
  have sq : ∀ n : ℕ, ((√(n : ℝ) : ℝ) : ℂ) ^ 2 = n := fun n => by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; simp
  have s2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by simpa using sq 2
  have s3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by simpa using sq 3
  have s5 : ((√5 : ℝ) : ℂ) ^ 2 = 5 := by simpa using sq 5
  have e2 : ((√2 : ℝ) : ℂ) ^ 2 - 2 = 0 := by rw [s2]; ring
  have e5 : ((1 + (√5 : ℝ)) / 2 : ℂ) ^ 2 - (1 + (√5 : ℝ)) / 2 - 1 = 0 := by linear_combination s5 / 4
  have ei : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; ring
  have pr : ((1 + (√3 : ℝ)) / 2 * ((1 - (√3 : ℝ)) / 2) : ℂ) = -1 / 2 := by linear_combination -s3 / 4
  have mul : ∀ x y, AlgInt x → AlgInt y → AlgInt (x * y) := fun x y a b => IsIntegral.mul a b
  have form : ∀ p : ℤ[X], ∃ u v : ℚ, aeval ((1 + (√3 : ℝ)) / 2 : ℂ) p = u + v * (√3 : ℝ) ∧
      aeval ((1 - (√3 : ℝ)) / 2 : ℂ) p = u - v * (√3 : ℝ) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨u, v, a, b⟩ := hp
      obtain ⟨u', v', a', b'⟩ := hq
      exact ⟨u + u', v + v', by rw [map_add, a, a']; push_cast; ring, by rw [map_add, b, b']; push_cast; ring⟩
    | monomial n c =>
      induction n with
      | zero => exact ⟨c, 0, by simp, by simp⟩
      | succ n ih =>
        obtain ⟨u, v, a, b⟩ := ih
        rw [aeval_monomial] at a b
        refine ⟨(u + 3 * v) / 2, (u + v) / 2, ?_, ?_⟩
        · rw [aeval_monomial, pow_succ, ← mul_assoc, a]; push_cast; linear_combination (v : ℂ) / 2 * s3
        · rw [aeval_monomial, pow_succ, ← mul_assoc, b]; push_cast; linear_combination (v : ℂ) / 2 * s3
  have irr : Irrational √3 := by simpa using Nat.Prime.irrational_sqrt Nat.prime_three
  have zero : ∀ u v : ℚ, (u : ℂ) + v * (√3 : ℝ) = 0 → u = 0 ∧ v = 0 := by
    intro u v h
    have h : (u : ℝ) + v * √3 = 0 := by exact_mod_cast h
    have v0 : v = 0 := by
      by_contra n
      refine irr ⟨-u / v, ?_⟩
      have : (v : ℝ) ≠ 0 := by exact_mod_cast n
      push_cast
      rw [div_eq_iff this]
      linear_combination -h
    subst v0
    exact ⟨by simpa using h, rfl⟩
  have same : ∀ p : ℤ[X], aeval ((1 + (√3 : ℝ)) / 2 : ℂ) p = 0 ↔ aeval ((1 - (√3 : ℝ)) / 2 : ℂ) p = 0 := by
    intro p
    obtain ⟨u, v, a, b⟩ := form p
    rw [a, b]
    constructor
    · intro h
      obtain ⟨rfl, rfl⟩ := zero u v h
      simp
    · intro h
      obtain ⟨rfl, hv⟩ := zero u (-v) (by push_cast; linear_combination h)
      obtain rfl : v = 0 := by simpa using hv
      simp
  refine ⟨⟨fun h => ?_, ⟨X ^ 2 - C 2, ?_, ?_⟩, ⟨X ^ 2 - X - 1, ?_, ?_⟩, ?_, ⟨X ^ 2 + 1, ?_, ?_⟩⟩, ⟨e2, e5, ei⟩,
    rational, same, mul, pr⟩
  · obtain ⟨n, hn⟩ := (rational (3 / 5)).1 (by push_cast; exact h)
    have : (3 : ℚ) = ((5 * n : ℤ) : ℚ) := by push_cast; linarith
    have : (3 : ℤ) = 5 * n := by exact_mod_cast this
    omega
  · monicity!
  · rw [map_sub, map_pow, aeval_X, aeval_C]
    simpa using e2
  · monicity!
  · simpa using e5
  · rintro ⟨p, m, hp⟩
    have := mul _ _ ⟨p, m, hp⟩ ⟨p, m, (same p).1 hp⟩
    rw [pr] at this
    obtain ⟨n, hn⟩ := (rational (-1 / 2)).1 (by push_cast; exact this)
    have : (-1 : ℚ) = ((2 * n : ℤ) : ℚ) := by push_cast; linarith
    have : (-1 : ℤ) = 2 * n := by exact_mod_cast this
    omega
  · monicity!
  · simp

/-- Drill `dev.grp.extensions.prime-power-class.two-primes/average-of-roots`. If the average of finitely many roots of
unity is an algebraic integer and not `0`, all these roots of unity are equal, and the average is their common value.
(The proof is in `Arche.Lessons.Characters.Average`.) -/
theorem average_of_roots (n : ℕ) (n0 : 0 < n) (z : Fin n → ℂ) (hz : ∀ i, ∃ k : ℕ, 0 < k ∧ z i ^ k = 1)
    (h : AlgInt ((∑ i, z i) / n)) (ne : (∑ i, z i) / (n : ℂ) ≠ 0) :
    (∀ i j, z i = z j) ∧ ∀ i, z i = (∑ i, z i) / n := by
  have : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
  have c : (n : ℂ) ≠ 0 := by exact_mod_cast n0.ne'
  have key := (Arche.Lessons.Characters.Average.average z hz ((∑ i, z i) / n)
    (by rw [Fintype.card_fin, mul_div_cancel₀ _ c]) h).resolve_left ne
  exact ⟨fun i j => (key i).trans (key j).symm, key⟩

end Arche.Drills.Items.TwoPrimes
