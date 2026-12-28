import Arche.Lessons.GroupProofs.Order.SubsetLattices
import Arche.Lessons.GroupProofs.Order.OreDistributive
import Mathlib

/-!
# Certificates for worked solutions: mixed sheet 19 to 21, modular lattices
-/

namespace Arche.Lessons.Sol.L2.B22

open Subgroup Equiv
open scoped Pointwise
open Arche.Lessons.GroupProofs.Order.SubsetLattices
open Arche.Lessons.GroupProofs.Order.OreDistributive (distributive_of_cyclic)

/-! ## Mixed sheet 19: indices and cores in S4 and A4 -/

section Cores

variable {G : Type*} [Group G]

lemma mem_closure_iff_finset (s : Set G) (L : Finset G) (h1 : (1 : G) ∈ L)
    (hmul : ∀ a ∈ L, ∀ b ∈ L, a * b ∈ L) (hinv : ∀ a ∈ L, a⁻¹ ∈ L)
    (hs : ∀ x ∈ s, x ∈ L) (hw : ∀ x ∈ L, x ∈ closure s) (g : G) : g ∈ closure s ↔ g ∈ L := by
  refine ⟨fun h => ?_, hw g⟩
  induction h using closure_induction with
  | mem x hx => exact hs x hx
  | one => exact h1
  | mul x y _ _ hx hy => exact hmul x hx y hy
  | inv x _ hx => exact hinv x hx

lemma index_mul_card [Fintype G] (H : Subgroup G) (L : Finset G) (h : ∀ g, g ∈ H ↔ g ∈ L) :
    H.index * L.card = Fintype.card G := by
  have h1 : Nat.card H = L.card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight h)
  have h2 := H.card_mul_index
  rw [h1, Nat.card_eq_fintype_card (α := G), mul_comm] at h2
  exact h2

lemma mem_core (H : Subgroup G) (L M : Finset G) (h : ∀ g, g ∈ H ↔ g ∈ L)
    (hM : ∀ g, (∀ b : G, b * g * b⁻¹ ∈ L) ↔ g ∈ M) (g : G) : g ∈ H.normalCore ↔ g ∈ M := by
  rw [← hM]
  exact forall_congr' fun b => h _

end Cores

abbrev S4 := Perm (Fin 4)

def t12 : S4 := swap 0 1
def c1234 : S4 := swap 0 1 * swap 1 2 * swap 2 3
def t13 : S4 := swap 0 2
def c123 : S4 := swap 0 1 * swap 1 2
def V4S : Finset S4 :=
  {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2}

lemma fact4 : Fintype.card S4 = 24 := by rw [Fintype.card_perm, Fintype.card_fin]; rfl

/-- The row of a table: index `n`, core equal to `M`, index `c` of the core, `n ∣ c ∣ n!`. -/
def Row {G : Type*} [Group G] (H : Subgroup G) (n : ℕ) (M : Set G) (c : ℕ) : Prop :=
  H.index = n ∧ (H.normalCore : Set G) = M ∧ H.normalCore.index = c ∧ n ∣ c ∧ c ∣ n.factorial

lemma row_of {G : Type*} [Group G] [Fintype G] [DecidableEq G] (H : Subgroup G) (L M : Finset G)
    (n c N : ℕ) (hN : Fintype.card G = N) (h : ∀ g, g ∈ H ↔ g ∈ L)
    (hM : ∀ g, (∀ b : G, b * g * b⁻¹ ∈ L) ↔ g ∈ M)
    (hn : n * L.card = N) (hc : c * M.card = N) (hL : 0 < L.card) (hM0 : 0 < M.card)
    (h1 : n ∣ c) (h2 : c ∣ n.factorial) : Row H n (M : Set G) c := by
  have hcore := mem_core H L M h hM
  refine ⟨?_, ?_, ?_, h1, h2⟩
  · exact Nat.eq_of_mul_eq_mul_right hL (by rw [index_mul_card H L h, hN, hn])
  · ext g
    exact hcore g
  · exact Nat.eq_of_mul_eq_mul_right hM0 (by rw [index_mul_card _ M hcore, hN, hc])

lemma mem_cyc {G : Type*} [Group G] [DecidableEq G] (a : G) (n : ℕ)
    (h1 : (1 : G) ∈ (Finset.range n).image (a ^ ·))
    (hmul : ∀ x ∈ (Finset.range n).image (a ^ ·), ∀ y ∈ (Finset.range n).image (a ^ ·),
      x * y ∈ (Finset.range n).image (a ^ ·))
    (hinv : ∀ x ∈ (Finset.range n).image (a ^ ·), x⁻¹ ∈ (Finset.range n).image (a ^ ·))
    (ha : a ∈ (Finset.range n).image (a ^ ·)) (g : G) :
    g ∈ zpowers a ↔ g ∈ (Finset.range n).image (a ^ ·) := by
  rw [zpowers_eq_closure]
  refine mem_closure_iff_finset _ _ h1 hmul hinv (by simpa using ha) (fun x hx => ?_) g
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
  exact pow_mem (subset_closure rfl) i

def D8 : Finset S4 :=
  (Finset.range 4 ×ˢ Finset.range 2).image fun p => c1234 ^ p.1 * t13 ^ p.2

lemma memD8 (g : S4) : g ∈ closure ({c1234, t13} : Set S4) ↔ g ∈ D8 := by
  refine mem_closure_iff_finset _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ?_ (fun x hx => ?_) g
  · rintro x (rfl | rfl) <;> decide +kernel
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
    exact mul_mem (pow_mem (subset_closure (by simp)) _) (pow_mem (subset_closure (by simp)) _)

def St : Finset S4 := Finset.univ.filter fun g => g 3 = 3
def A4f : Finset S4 := Finset.univ.filter fun g => Perm.sign g = 1

abbrev A4 := alternatingGroup (Fin 4)

def d3 : A4 := ⟨c123, by rw [Perm.mem_alternatingGroup]; decide⟩

lemma fact12 : Fintype.card A4 = 12 := by decide +kernel

/-- Atom `x.grp.order.mixed-sheet.19.solution`. -/
theorem sheet19 :
    Row (zpowers t12) 12 {1} 24 ∧
    Row (zpowers c1234) 6 {1} 24 ∧
    Row (closure ({c1234, t13} : Set S4)) 3 (V4S : Set S4) 6 ∧
    Row (MulAction.stabilizer S4 (3 : Fin 4)) 4 {1} 24 ∧
    Row (alternatingGroup (Fin 4)) 2 (alternatingGroup (Fin 4) : Set S4) 2 ∧
    Row (zpowers d3) 4 {1} 12 ∧
    (3 : ℕ).factorial = 6 ∧ (4 : ℕ).factorial = 24 ∧ (2 : ℕ).factorial = 2 ∧
    (24 ≠ (12 : ℕ).factorial ∧ 24 ≠ (6 : ℕ).factorial ∧ 12 ≠ (4 : ℕ).factorial) ∧
    (∀ (G : Type) [Group G] (H : Subgroup G),
      H.normalCore = (MulAction.toPermHom G (G ⧸ H)).ker) := by
  have e1 : ((({1} : Finset S4)) : Set S4) = {1} := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide,
    ⟨by decide, by decide, by decide⟩, fun G _ H => H.normalCore_eq_ker⟩
  · rw [← e1]
    refine row_of _ _ _ 12 24 24 fact4
      (mem_cyc t12 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide)
      (by decide) (by decide)
  · rw [← e1]
    refine row_of _ _ _ 6 24 24 fact4
      (mem_cyc c1234 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide)
      (by decide) (by decide)
  · exact row_of _ D8 V4S 3 6 24 fact4 memD8 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · rw [← e1]
    refine row_of _ St _ 4 24 24 fact4 (fun g => ?_) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    simp only [MulAction.mem_stabilizer_iff, St, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  · have e2 : (A4f : Set S4) = (alternatingGroup (Fin 4) : Set S4) := by
      ext g; simp [A4f, Perm.mem_alternatingGroup]
    rw [← e2]
    refine row_of _ A4f A4f 2 2 24 fact4 (fun g => ?_) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    simp [A4f, Perm.mem_alternatingGroup]
  · have e3 : (({1} : Finset A4) : Set A4) = {1} := by simp
    rw [← e3]
    refine row_of _ _ _ 4 12 12 fact12
      (mem_cyc d3 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide)
      (by decide) (by decide)

/-! ## Mixed sheet 21: the groups `G_S` -/

section GS

variable (S : Set Nat.Primes)

abbrev GS := Π₀ p : S, ZMod (p.1 : ℕ)

instance primeFact (p : S) : Fact (Nat.Prime (p.1 : ℕ)) := ⟨p.1.2⟩

def GT (T : Set S) : AddSubgroup (GS S) where
  carrier := {f | ∀ p, p ∉ T → f p = 0}
  zero_mem' := fun p _ => rfl
  add_mem' := fun {f g} hf hg p hp => by simp [hf p hp, hg p hp]
  neg_mem' := fun {f} hf p hp => by simp [hf p hp]

lemma GT_le [DecidableEq S] (T T' : Set S) : GT S T ≤ GT S T' ↔ T ≤ T' := by
  constructor
  · intro h p hp
    by_contra hp'
    have hmem : DFinsupp.single p (1 : ZMod (p.1 : ℕ)) ∈ GT S T := by
      intro q hq
      have : p ≠ q := fun e => hq (e ▸ hp)
      exact DFinsupp.single_eq_of_ne this.symm
    have := h hmem p hp'
    rw [DFinsupp.single_eq_same] at this
    exact one_ne_zero this
  · intro h f hf p hp
    exact hf p fun c => hp (h c)

lemma GT_surj [DecidableEq S] (H : AddSubgroup (GS S)) : ∃ T, GT S T = H := by
  classical
  refine ⟨{p | ∃ h ∈ H, h p ≠ 0}, le_antisymm (fun f hf => ?_) fun f hf p hp => ?_⟩
  swap
  · by_contra h
    exact hp ⟨f, hf, h⟩
  have key : ∀ p : S, (∃ h ∈ H, h p ≠ 0) → DFinsupp.single p (1 : ZMod (p.1 : ℕ)) ∈ H := by
    rintro p ⟨h, hH, hp⟩
    set m : ℕ := ∏ q ∈ h.support.erase p, (q.1 : ℕ) with hm
    have hmp : (m : ZMod (p.1 : ℕ)) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff, hm, Prime.dvd_finsetProd_iff p.1.2.prime]
      rintro ⟨q, hq, hd⟩
      have := (Nat.prime_dvd_prime_iff_eq p.1.2 q.1.2).mp hd
      exact (Finset.mem_erase.mp hq).1 (Subtype.ext (Subtype.ext this)).symm
    have hsm : m • h = DFinsupp.single p ((m : ZMod (p.1 : ℕ)) * h p) := by
      ext q
      by_cases hq : q = p
      · subst hq
        rw [DFinsupp.single_eq_same, DFinsupp.smul_apply, nsmul_eq_mul]
      · rw [DFinsupp.single_eq_of_ne hq, DFinsupp.smul_apply, nsmul_eq_mul]
        by_cases hs : q ∈ h.support
        · have : (m : ZMod (q.1 : ℕ)) = 0 := by
            rw [ZMod.natCast_eq_zero_iff, hm]
            exact Finset.dvd_prod_of_mem (fun r : S => (r.1 : ℕ))
              (Finset.mem_erase.mpr ⟨hq, hs⟩)
          rw [this, zero_mul]
        · rw [DFinsupp.notMem_support_iff.mp hs, mul_zero]
    have hu : (m : ZMod (p.1 : ℕ)) * h p ≠ 0 := mul_ne_zero hmp hp
    set k : ℕ := (((m : ZMod (p.1 : ℕ)) * h p)⁻¹).val with hk
    have : k • (m • h) = DFinsupp.single p 1 := by
      rw [hsm, ← DFinsupp.single_smul, nsmul_eq_mul, hk, ZMod.natCast_zmod_val,
        inv_mul_cancel₀ hu]
    rw [← this]
    exact H.nsmul_mem (H.nsmul_mem hH _) _
  rw [← DFinsupp.sum_single (f := f)]
  refine AddSubgroup.sum_mem H fun p hp => ?_
  have hT : ∃ h ∈ H, h p ≠ 0 := by
    by_contra c
    exact DFinsupp.mem_support_iff.mp hp (hf p c)
  have : (DFinsupp.single p (f p) : GS S) =
      (f p).val • (DFinsupp.single p (1 : ZMod (p.1 : ℕ)) : GS S) := by
    rw [← DFinsupp.single_smul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  simp only
  rw [this]
  exact H.nsmul_mem (key p hT) _

/-- Part (a): `T ↦ G_T` as an order isomorphism. -/
noncomputable def GTiso [DecidableEq S] : Set S ≃o AddSubgroup (GS S) :=
  { Equiv.ofBijective (GT S)
      ⟨fun a b h => le_antisymm ((GT_le S a b).mp h.le) ((GT_le S b a).mp h.ge), GT_surj S⟩ with
    map_rel_iff' := fun {a b} => GT_le S a b }

noncomputable def mulIso [DecidableEq S] : Set S ≃o Subgroup (Multiplicative (GS S)) :=
  (GTiso S).trans AddSubgroup.toSubgroup

end GS

/-- Part (b). -/
lemma structure_of_boolean (G : Type*) [Group G] (X : Type*) (φ : Set X ≃o Subgroup G) :
    ∃ S : Set Nat.Primes, Nonempty (X ≃ S) ∧ Nonempty (G ≃* Multiplicative (GS S)) := by
  classical
  have hatom : ∀ x, IsAtom (φ {x}) := fun x => (φ.isAtom_iff {x}).mpr (Set.isAtom_singleton x)
  have hA : ∀ x, ∃ a : G, zpowers a = φ {x} ∧ (orderOf a).Prime := by
    intro x
    obtain ⟨a, haA, ha⟩ := (φ {x}).bot_or_exists_ne_one.resolve_left (hatom x).1
    have hgen : ∀ b ∈ φ {x}, b ≠ 1 → zpowers b = φ {x} := fun b hb hb1 =>
      ((hatom x).le_iff.mp (zpowers_le.mpr hb)).resolve_left fun h => hb1 (zpowers_eq_bot.mp h)
    refine ⟨a, hgen a haA ha, ?_⟩
    have hfin : IsOfFinOrder a := by
      by_contra hinf
      have hinj := injective_zpow_iff_not_isOfFinOrder.mpr hinf
      have h2 : a ^ (2 : ℤ) ≠ 1 := fun h => by
        have := hinj (a₁ := 2) (a₂ := 0) (by simpa using h)
        omega
      have h3 := hgen _ (zpow_mem haA 2) h2
      rw [← h3] at haA
      obtain ⟨t, ht⟩ := mem_zpowers_iff.mp haA
      rw [← zpow_mul] at ht
      have := hinj (a₁ := 2 * t) (a₂ := 1) (by simpa using ht)
      omega
    have h0 := hfin.orderOf_pos
    have h1 : orderOf a ≠ 1 := fun h => ha (orderOf_eq_one_iff.mp h)
    set p := (orderOf a).minFac with hp
    have hpp : p.Prime := Nat.minFac_prime h1
    have hpd : p ∣ orderOf a := Nat.minFac_dvd _
    set m := orderOf a / p with hm
    have hmp : m * p = orderOf a := Nat.div_mul_cancel hpd
    have hm0 : m ≠ 0 := fun h => by rw [h, zero_mul] at hmp; omega
    have hbord : orderOf (a ^ m) = p := by
      rw [orderOf_pow_of_dvd hm0 ⟨p, hmp.symm⟩, ← hmp,
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm0)]
    have hb1 : a ^ m ≠ 1 := fun h => by
      rw [h, orderOf_one] at hbord
      exact hpp.one_lt.ne hbord
    have := hgen _ (pow_mem haA m) hb1
    rw [← hgen a haA ha] at this
    have h4 := congrArg (fun K : Subgroup G => Nat.card K) this
    simp only [Nat.card_zpowers] at h4
    rw [← h4, hbord]
    exact hpp
  choose a ha hp using hA
  have hpair : ∀ x y, x ≠ y → Commute (a x) (a y) ∧ orderOf (a x) ≠ orderOf (a y) := by
    intro x y hxy
    obtain ⟨z, hz⟩ := join_cyclic φ hxy
    have hax : zpowers (a x) ≤ zpowers z := by
      rw [ha, hz]; exact φ.monotone (by simp)
    have hay : zpowers (a y) ≤ zpowers z := by
      rw [ha, hz]; exact φ.monotone (by simp)
    obtain ⟨i, hi⟩ := mem_zpowers_iff.mp (hax (mem_zpowers (a x)))
    obtain ⟨j, hj⟩ := mem_zpowers_iff.mp (hay (mem_zpowers (a y)))
    refine ⟨by rw [← hi, ← hj]; exact (Commute.refl z).zpow_zpow i j, fun h => ?_⟩
    have hz0 : IsOfFinOrder z := by
      by_contra hinf
      have hinj := injective_zpow_iff_not_isOfFinOrder.mpr hinf
      have h1 : (a x) ^ (orderOf (a x)) = 1 := pow_orderOf_eq_one _
      have h1' : z ^ (i * (orderOf (a x) : ℤ)) = 1 := by
        rw [zpow_mul, hi, zpow_natCast, h1]
      have h2 := hinj (a₁ := i * (orderOf (a x) : ℤ)) (a₂ := 0) (by simpa using h1')
      have h3 : (orderOf (a x) : ℤ) ≠ 0 := by exact_mod_cast (hp x).ne_zero
      have h4 : i = 0 := (mul_eq_zero.mp h2).resolve_right h3
      rw [h4, zpow_zero] at hi
      have h5 := hp x
      rw [← hi, orderOf_one] at h5
      exact Nat.not_prime_one h5
    have : Finite (zpowers z) := hz0.finite_zpowers
    have hcard : Nat.card ((zpowers (a x)).subgroupOf (zpowers z)) =
        Nat.card ((zpowers (a y)).subgroupOf (zpowers z)) := by
      rw [Nat.card_congr (subgroupOfEquivOfLe hax).toEquiv,
        Nat.card_congr (subgroupOfEquivOfLe hay).toEquiv, Nat.card_zpowers, Nat.card_zpowers, h]
    have heq := IsCyclic.subgroup_eq_iff_card_eq.mpr hcard
    have : zpowers (a x) = zpowers (a y) := by
      rw [← map_subgroupOf_eq_of_le hax, heq, map_subgroupOf_eq_of_le hay]
    rw [ha, ha] at this
    exact hxy (Set.singleton_injective (φ.injective this))
  have hgen : closure (Set.range a) = ⊤ := by
    have h : φ.symm (closure (Set.range a)) = ⊤ := by
      refine Set.eq_univ_of_forall fun x => ?_
      have hx : φ {x} ≤ closure (Set.range a) := by
        rw [← ha x, zpowers_le]
        exact subset_closure ⟨x, rfl⟩
      exact φ.le_symm_apply.mpr hx rfl
    rw [φ.symm_apply_eq.mp h, OrderIso.map_top]
  have hcomm : ∀ x y, a x * a y = a y * a x := by
    intro x y
    by_cases h : x = y
    · rw [h]
    · exact (hpair x y h).1
  have hcentral : ∀ y g, a y * g = g * a y := by
    intro y g
    have hle : closure (Set.range a) ≤ centralizer {a y} := by
      rw [closure_le]
      rintro _ ⟨x, rfl⟩
      exact mem_centralizer_singleton_iff.mpr (hcomm x y)
    exact (mem_centralizer_singleton_iff.mp (hle (hgen ▸ mem_top g))).symm
  have habel : ∀ g k : G, g * k = k * g := by
    intro g k
    have hle : closure (Set.range a) ≤ centralizer {k} := by
      rw [closure_le]
      rintro _ ⟨x, rfl⟩
      exact mem_centralizer_singleton_iff.mpr (hcentral x k)
    exact mem_centralizer_singleton_iff.mp (hle (hgen ▸ mem_top g))
  let _ : CommGroup G := { ‹Group G› with mul_comm := habel }
  let P : X → Nat.Primes := fun x => ⟨orderOf (a x), hp x⟩
  have hPinj : Function.Injective P := by
    intro x y h
    by_contra hxy
    exact (hpair x y hxy).2 (congrArg Subtype.val h)
  let S : Set Nat.Primes := Set.range P
  let e : X ≃ S := Equiv.ofInjective P hPinj
  refine ⟨S, ⟨e⟩, ?_⟩
  have hord : ∀ s : S, orderOf (a (e.symm s)) = (s.1 : ℕ) := by
    intro s
    have : P (e.symm s) = s.1 := by
      have := congrArg Subtype.val (e.apply_symm_apply s)
      exact this
    exact congrArg Subtype.val this
  let f : (s : S) → ZMod (s.1 : ℕ) →+ Additive G := fun s =>
    ZMod.lift (s.1 : ℕ) ⟨zmultiplesHom (Additive G) (Additive.ofMul (a (e.symm s))), by
      apply Additive.toMul.injective
      simp [← hord s, pow_orderOf_eq_one]⟩
  have hf : ∀ (s : S) (v : ZMod (s.1 : ℕ)),
      f s v = Additive.ofMul (a (e.symm s) ^ v.val) := by
    intro s v
    have h1 : f s ((v.val : ℤ) : ZMod (s.1 : ℕ)) =
        Additive.ofMul (a (e.symm s) ^ v.val) := by
      simp only [f, ZMod.lift_coe]
      show (v.val : ℤ) • Additive.ofMul (a (e.symm s)) = _
      rw [natCast_zsmul]
      rfl
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val] at h1
  let ψ : GS S →+ Additive G := DFinsupp.sumAddHom f
  have hsurj : Function.Surjective ψ := by
    have h1 : ∀ x, a x ∈ AddSubgroup.toSubgroup' ψ.range := by
      intro x
      refine ⟨DFinsupp.single (e x) 1, ?_⟩
      have : Fact (Nat.Prime ((e x).1 : ℕ)) := primeFact S (e x)
      simp only [ψ, DFinsupp.sumAddHom_single, hf, ZMod.val_one, pow_one, e.symm_apply_apply]
      rfl
    have h2 : closure (Set.range a) ≤ AddSubgroup.toSubgroup' ψ.range :=
      (closure_le _).mpr (Set.range_subset_iff.mpr h1)
    intro g
    exact h2 (hgen ▸ mem_top (Additive.toMul g))
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    by_contra hg0
    have hsum : ψ g = Additive.ofMul (∏ s ∈ g.support, a (e.symm s) ^ (g s).val) := by
      simp only [ψ, DFinsupp.sumAddHom_apply, DFinsupp.sum, hf, ofMul_prod]
    have hprod : ∏ s ∈ g.support, a (e.symm s) ^ (g s).val = 1 :=
      Additive.ofMul.injective (hsum.symm.trans hg)
    have hpow : ∀ s ∈ g.support, orderOf (a (e.symm s) ^ (g s).val) = (s.1 : ℕ) := by
      intro s hs
      have hs0 : g s ≠ 0 := DFinsupp.mem_support_iff.mp hs
      have hv : (g s).val ≠ 0 := fun h => hs0 ((ZMod.val_eq_zero _).mp h)
      have hlt : (g s).val < (s.1 : ℕ) := ZMod.val_lt _
      rw [Nat.Coprime.orderOf_pow, hord]
      rw [hord]
      exact (Nat.coprime_of_lt_prime hv hlt s.1.2)
    have h3 := order_of_prod (K := G) (fun s : S => a (e.symm s) ^ (g s).val) g.support
      (fun s hs t ht hst => by
        rw [hpow s hs, hpow t ht]
        exact (Nat.coprime_primes s.1.2 t.1.2).mpr fun h => hst (Subtype.ext (Subtype.ext h)))
    rw [hprod, orderOf_one, Finset.prod_congr rfl hpow] at h3
    obtain ⟨s, hs⟩ := Finset.nonempty_of_ne_empty
      (fun h => hg0 (DFinsupp.support_eq_empty.mp h))
    have h4 : (s.1 : ℕ) ∣ 1 := h3 ▸ Finset.dvd_prod_of_mem (fun r : S => (r.1 : ℕ)) hs
    exact s.1.2.not_dvd_one h4
  let E : Additive G ≃+ GS S := (AddEquiv.ofBijective ψ ⟨hinj, hsurj⟩).symm
  exact ⟨AddEquiv.toMultiplicativeRight E⟩

lemma GS_finite (S : Set Nat.Primes) [Fintype S] :
    IsCyclic (Multiplicative (GS S)) ∧ Nat.card (Multiplicative (GS S)) = ∏ p : S, (p.1 : ℕ) := by
  classical
  have hc : Pairwise (Function.onFun Nat.Coprime fun p : S => (p.1 : ℕ)) := fun p q h =>
    (Nat.coprime_primes p.1.2 q.1.2).mpr fun e => h (Subtype.ext (Subtype.ext e))
  let E : ZMod (∏ p : S, (p.1 : ℕ)) ≃+ GS S :=
    (ZMod.prodEquivPi _ hc).toAddEquiv.trans
      { DFinsupp.equivFunOnFintype.symm with map_add' := fun x y => by ext; rfl }
  have : IsAddCyclic (GS S) := isAddCyclic_of_surjective E.toAddMonoidHom E.surjective
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_congr Multiplicative.toAdd, ← Nat.card_congr E.toEquiv, Nat.card_zmod]

/-- Atom `x.grp.order.mixed-sheet.21.solution`. -/
theorem sheet21 :
    (∀ S : Set Nat.Primes, ∃ φ : Set S ≃o AddSubgroup (GS S),
      ∀ (T : Set S) (f : GS S), f ∈ φ T ↔ ∀ p, p ∉ T → f p = 0) ∧
    (∀ (G : Type) [Group G] (X : Type) (_ : Set X ≃o Subgroup G),
      ∃ S : Set Nat.Primes, Nonempty (X ≃ S) ∧ Nonempty (G ≃* Multiplicative (GS S))) ∧
    (Nonempty (Set (Set.univ : Set Nat.Primes) ≃o
        Subgroup (Multiplicative (GS Set.univ))) ∧
      Infinite (Multiplicative (GS Set.univ)) ∧
      (∀ g : Multiplicative (GS Set.univ), IsOfFinOrder g) ∧
      ¬ IsCyclic (Multiplicative (GS Set.univ))) ∧
    (∀ (S : Set Nat.Primes) [Fintype S], IsCyclic (Multiplicative (GS S)) ∧
      Nat.card (Multiplicative (GS S)) = ∏ p : S, (p.1 : ℕ)) ∧
    (∀ (G : Type) [Group G] (X : Type) [Finite X] (_ : Set X ≃o Subgroup G),
      IsCyclic G ∧ Squarefree (Nat.card G)) := by
  classical
  have hfin : ∀ (S : Set Nat.Primes) (g : Multiplicative (GS S)), IsOfFinOrder g := by
    intro S g
    set f : GS S := Multiplicative.toAdd g with hf
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨∏ p ∈ f.support, (p.1 : ℕ), Finset.prod_pos fun p _ => p.1.2.pos, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, ← hf]
    ext q
    rw [DFinsupp.smul_apply, nsmul_eq_mul, DFinsupp.zero_apply]
    by_cases hq : q ∈ f.support
    · have : ((∏ p ∈ f.support, (p.1 : ℕ) : ℕ) : ZMod (q.1 : ℕ)) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact Finset.dvd_prod_of_mem (fun p : S => (p.1 : ℕ)) hq
      rw [this, zero_mul]
    · rw [DFinsupp.notMem_support_iff.mp hq, mul_zero]
  have huniv : Infinite (Set.univ : Set Nat.Primes) := Set.infinite_univ.to_subtype
  have hinf : Infinite (Multiplicative (GS Set.univ)) := by
    have : Function.Injective fun p : (Set.univ : Set Nat.Primes) =>
        Multiplicative.ofAdd (DFinsupp.single p (1 : ZMod (p.1 : ℕ)) : GS Set.univ) := by
      intro p q h
      have h' := Multiplicative.ofAdd.injective h
      by_contra hpq
      have := DFunLike.congr_fun h' p
      rw [DFinsupp.single_eq_same, DFinsupp.single_eq_of_ne hpq] at this
      exact one_ne_zero this
    exact Infinite.of_injective _ this
  refine ⟨fun S => ⟨GTiso S, fun T f => Iff.rfl⟩, fun G _ X φ => structure_of_boolean G X φ,
    ⟨⟨mulIso _⟩, hinf, hfin _, fun hc => ?_⟩, fun S _ => GS_finite S, fun G _ X _ φ => ?_⟩
  · obtain ⟨g, hg⟩ := hc.exists_generator
    have h1 : (zpowers g : Set (Multiplicative (GS Set.univ))) = Set.univ :=
      Set.eq_univ_of_forall hg
    have : Finite (zpowers g) := (hfin _ g).finite_zpowers
    have h2 := Set.toFinite (zpowers g : Set (Multiplicative (GS Set.univ)))
    rw [h1] at h2
    exact Set.infinite_univ h2
  · obtain ⟨S, ⟨e⟩, ⟨E⟩⟩ := structure_of_boolean G X φ
    have : Finite S := Finite.of_equiv X e
    have := Fintype.ofFinite S
    obtain ⟨hc, hn⟩ := GS_finite S
    refine ⟨isCyclic_of_surjective E.symm.toMonoidHom E.symm.surjective, ?_⟩
    rw [Nat.card_congr E.toEquiv, hn]
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p _ q _ h => ?_)
      (fun p _ => p.1.2.squarefree)
    refine Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes p.1.2 q.1.2).mpr fun e => ?_)
    exact h (Subtype.ext (Subtype.ext e))

/-! ## Shared facts on lattices -/

lemma distrib_of_cmp {L : Type*} [Lattice L] (x y z : L) (h : y ≤ z ∨ z ≤ y) :
    x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := by
  rcases h with h | h
  · rw [sup_eq_right.mpr h, sup_eq_right.mpr (inf_le_inf_left x h)]
  · rw [sup_eq_left.mpr h, sup_eq_left.mpr (inf_le_inf_left x h)]

lemma chain_small (G : Type*) [Group G] [Finite G] (h : Nat.card G ≤ 3) (H K : Subgroup G) :
    H ≤ K ∨ K ≤ H := by
  have h0 : 0 < Nat.card G := Nat.card_pos
  have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 := by omega
  rcases this with h1 | h1
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h1).1
    exact Or.inl (le_of_eq (Subsingleton.elim _ _))
  · have hp : (Nat.card G).Prime := by
      rcases h1 with h1 | h1 <;> rw [h1] <;> norm_num
    have := Fact.mk hp
    rcases H.eq_bot_or_eq_top_of_prime_card with h2 | h2
    · exact Or.inl (h2 ▸ bot_le)
    · exact Or.inr (h2 ▸ le_top)

abbrev C4 := Multiplicative (ZMod 4)

lemma C4_cases (H : Subgroup C4) :
    H = ⊥ ∨ H = zpowers (Multiplicative.ofAdd (2 : ZMod 4)) ∨ H = ⊤ := by
  by_cases h1 : Multiplicative.ofAdd (1 : ZMod 4) ∈ H
  · refine Or.inr (Or.inr (eq_top_iff.mpr fun g _ => ?_))
    have : ∀ g : C4, ∃ n : Fin 4, g = Multiplicative.ofAdd (1 : ZMod 4) ^ (n : ℕ) := by
      decide
    obtain ⟨n, rfl⟩ := this g
    exact pow_mem h1 _
  by_cases h3 : Multiplicative.ofAdd (3 : ZMod 4) ∈ H
  · refine Or.inr (Or.inr (eq_top_iff.mpr fun g _ => ?_))
    have : ∀ g : C4, ∃ n : Fin 4, g = Multiplicative.ofAdd (3 : ZMod 4) ^ (n : ℕ) := by
      decide
    obtain ⟨n, rfl⟩ := this g
    exact pow_mem h3 _
  have key : ∀ g ∈ H, g = 1 ∨ g = Multiplicative.ofAdd (2 : ZMod 4) := by
    intro g hg
    have : ∀ g : C4, g = 1 ∨ g = Multiplicative.ofAdd (2 : ZMod 4) ∨
        g = Multiplicative.ofAdd (1 : ZMod 4) ∨ g = Multiplicative.ofAdd (3 : ZMod 4) := by
      decide
    rcases this g with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (h ▸ hg) h1
    · exact absurd (h ▸ hg) h3
  by_cases h2 : Multiplicative.ofAdd (2 : ZMod 4) ∈ H
  · refine Or.inr (Or.inl (le_antisymm (fun g hg => ?_) (zpowers_le.mpr h2)))
    rcases key g hg with rfl | rfl
    · exact one_mem _
    · exact mem_zpowers _
  · refine Or.inl ((eq_bot_iff_forall _).mpr fun g hg => ?_)
    rcases key g hg with h | h
    · exact h
    · exact absurd (h ▸ hg) h2

lemma C4_chain (H K : Subgroup C4) : H ≤ K ∨ K ≤ H := by
  rcases C4_cases H with rfl | rfl | rfl
  · exact Or.inl bot_le
  · rcases C4_cases K with rfl | rfl | rfl
    · exact Or.inr bot_le
    · exact Or.inl le_rfl
    · exact Or.inl le_top
  · exact Or.inr le_top

/-- `C₄` has the chain `1 < C₂ < C₄` as its subgroups. -/
lemma C4_three : (⊥ : Subgroup C4) < zpowers (Multiplicative.ofAdd (2 : ZMod 4)) ∧
    zpowers (Multiplicative.ofAdd (2 : ZMod 4)) < ⊤ := by
  constructor
  · rw [bot_lt_iff_ne_bot, Ne, zpowers_eq_bot]
    decide
  · refine lt_top_iff_ne_top.mpr fun h => ?_
    have h1 : Multiplicative.ofAdd (1 : ZMod 4) ∈ zpowers (Multiplicative.ofAdd (2 : ZMod 4)) :=
      h ▸ mem_top _
    rw [mem_zpowers_iff_mem_range_orderOf] at h1
    have h2 : orderOf (Multiplicative.ofAdd (2 : ZMod 4)) = 2 :=
      orderOf_eq_prime (by decide) (by decide)
    rw [h2] at h1
    revert h1
    decide

abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)

lemma card_V4 : Nat.card V4 = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma mem_zp2 {G : Type*} [Group G] (a g : G) (ha : a ^ 2 = 1) (h : g ∈ zpowers a) :
    g = 1 ∨ g = a := by
  obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp h
  have h2 : a ^ (2 : ℤ) = 1 := by exact_mod_cast ha
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    rw [hk, ← two_mul, zpow_mul, h2, one_zpow]
  · right
    rw [hk, zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]

lemma V4_not_distrib : ∃ x y z : Subgroup V4, x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z) := by
  set a : V4 := Multiplicative.ofAdd (1, 0) with ha
  set b : V4 := Multiplicative.ofAdd (0, 1) with hb
  set c : V4 := Multiplicative.ofAdd (1, 1) with hc
  have sq : ∀ g : V4, g ^ 2 = 1 := by decide
  refine ⟨zpowers a, zpowers b, zpowers c, fun h => ?_⟩
  have h1 : zpowers a ⊓ zpowers b = ⊥ := by
    refine (eq_bot_iff_forall _).mpr fun g hg => ?_
    rcases mem_zp2 _ _ (sq a) hg.1 with h | h
    · exact h
    rcases mem_zp2 _ _ (sq b) hg.2 with h' | h'
    · exact h'
    exact absurd (h.symm.trans h') (by rw [ha, hb]; decide)
  have h2 : zpowers a ⊓ zpowers c = ⊥ := by
    refine (eq_bot_iff_forall _).mpr fun g hg => ?_
    rcases mem_zp2 _ _ (sq a) hg.1 with h | h
    · exact h
    rcases mem_zp2 _ _ (sq c) hg.2 with h' | h'
    · exact h'
    exact absurd (h.symm.trans h') (by rw [ha, hc]; decide)
  have h3 : a ∈ zpowers b ⊔ zpowers c := by
    have : a = b * c := by rw [ha, hb, hc]; decide
    rw [this]
    exact mul_mem (Subgroup.mem_sup_left (mem_zpowers b)) (Subgroup.mem_sup_right (mem_zpowers c))
  rw [h1, h2, sup_idem] at h
  have h4 : a ∈ (⊥ : Subgroup V4) := h ▸ ⟨mem_zpowers a, h3⟩
  rw [mem_bot, ha] at h4
  revert h4
  decide

/-! ## Mixed sheet 20 -/

lemma three_primes {n : ℕ} (hn : Squarefree n) (h : n.primeFactors.card = 3) : 30 ≤ n := by
  rw [← Nat.prod_primeFactors_of_squarefree hn]
  obtain ⟨a, b, c, hab, hac, hbc, hs⟩ := Finset.card_eq_three.mp h
  have hp : ∀ x ∈ ({a, b, c} : Finset ℕ), x.Prime := fun x hx =>
    Nat.prime_of_mem_primeFactors (hs ▸ hx)
  have ha := hp a (by simp)
  have hb := hp b (by simp)
  have hc := hp c (by simp)
  rw [hs, Finset.prod_insert (by simp [hab, hac]), Finset.prod_insert (by simp [hbc]),
    Finset.prod_singleton]
  by_contra hlt
  have a2 := ha.two_le
  have b2 := hb.two_le
  have c2 := hc.two_le
  have key : ∀ x y z : ℕ, 2 ≤ y → 2 ≤ z → x * (y * z) < 30 → x ≤ 7 := by
    intro x y z hy hz h
    have : x * 4 ≤ x * (y * z) := Nat.mul_le_mul_left x (Nat.mul_le_mul hy hz)
    omega
  have la : a ≤ 7 := key a b c b2 c2 (by omega)
  have lb : b ≤ 7 := key b a c a2 c2 (by rw [Nat.mul_left_comm]; omega)
  have lc : c ≤ 7 := key c a b a2 b2 (by rw [Nat.mul_comm, Nat.mul_assoc]; omega)
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    first | omega | (revert ha hb hc; decide)

def P2 : Nat.Primes := ⟨2, Nat.prime_two⟩
def P3 : Nat.Primes := ⟨3, Nat.prime_three⟩
def P5 : Nat.Primes := ⟨5, Nat.prime_five⟩

lemma C30_lattice : Nonempty (Set (Fin 3) ≃o Subgroup (Multiplicative (ZMod 30))) := by
  classical
  set S : Set Nat.Primes := (({P2, P3, P5} : Finset Nat.Primes) : Set Nat.Primes) with hS
  have : Fintype S := Fintype.ofFinset {P2, P3, P5} (fun x => by simp [hS])
  obtain ⟨hc, hn⟩ := GS_finite S
  have hprod : ∏ p : S, (p.1 : ℕ) = 30 := by
    rw [← Finset.prod_subtype (p := fun x => x ∈ S) ({P2, P3, P5} : Finset Nat.Primes)
      (fun x => by simp [hS]) (fun p : Nat.Primes => (p : ℕ))]
    decide
  have hcard : Fintype.card S = 3 := by
    rw [Fintype.card_of_subtype ({P2, P3, P5} : Finset Nat.Primes) (fun x => by simp [hS])]
    decide
  have E : Multiplicative (GS S) ≃* Multiplicative (ZMod 30) := by
    refine mulEquivOfCyclicCardEq ?_
    rw [hn, hprod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let e : Fin 3 ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨(e.toOrderIsoSet).trans ((mulIso S).trans E.mapSubgroup)⟩

lemma complemented_of_sq (E : Type*) [Group E] (h : ∀ g : E, g ^ 2 = 1) (H : Subgroup E) :
    ∃ K : Subgroup E, H ⊓ K = ⊥ ∧ H ⊔ K = ⊤ := by
  have hinv : ∀ g : E, g⁻¹ = g := fun g => inv_eq_of_mul_eq_one_right (by rw [← sq, h])
  let _ : CommGroup E := { ‹Group E› with
    mul_comm := fun a b => by rw [← hinv (a * b), mul_inv_rev, hinv, hinv] }
  let _ : Module (ZMod 2) (Additive E) :=
    AddCommGroup.zmodModule (n := 2) (fun x => h (Additive.toMul x))
  let e : Subgroup E ≃o Submodule (ZMod 2) (Additive E) :=
    Subgroup.toAddSubgroup.trans (AddSubgroup.toZModSubmodule 2)
  obtain ⟨W, hW⟩ := exists_isCompl (e H)
  refine ⟨e.symm W, ?_⟩
  have := hW.map e.symm
  rw [e.symm_apply_apply] at this
  exact ⟨this.inf_eq_bot, this.sup_eq_top⟩

/-- Atom `x.grp.order.mixed-sheet.20.solution`. -/
theorem sheet20 :
    -- (a)
    (Nonempty (Set (Fin 3) ≃o Subgroup (Multiplicative (ZMod 30))) ∧
      Nat.card (Multiplicative (ZMod 30)) = 30 ∧
      ∀ (G : Type) [Group G] [Finite G] (_ : Set (Fin 3) ≃o Subgroup G), 30 ≤ Nat.card G) ∧
    -- (b)
    ((∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 3 →
        (∀ H K : Subgroup G, H ≤ K ∨ K ≤ H) ∧
        ∀ x y z : Subgroup G, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) ∧
      (∀ x y z : Subgroup C4, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) ∧
      Nat.card V4 = 4 ∧ (∀ H : Subgroup V4, ∃ K, H ⊓ K = ⊥ ∧ H ⊔ K = ⊤) ∧
      (∃ x y z : Subgroup V4, x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z))) ∧
    -- (c)
    (((⊥ : Subgroup C4) < zpowers (Multiplicative.ofAdd (2 : ZMod 4)) ∧
        zpowers (Multiplicative.ofAdd (2 : ZMod 4)) < ⊤ ∧
        ¬ ∃ K : Subgroup C4, zpowers (Multiplicative.ofAdd (2 : ZMod 4)) ⊓ K = ⊥ ∧
          zpowers (Multiplicative.ofAdd (2 : ZMod 4)) ⊔ K = ⊤) ∧
      (∀ x y z : Subgroup (Multiplicative ℤ), x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) ∧
      ¬ ∃ K : Subgroup (Multiplicative ℤ), zpowers (Multiplicative.ofAdd (2 : ℤ)) ⊓ K = ⊥ ∧
          zpowers (Multiplicative.ofAdd (2 : ℤ)) ⊔ K = ⊤) ∧
    -- (d)
    ((∀ (E : Type) [Group E], (∀ g : E, g ^ 2 = 1) →
        ∀ H : Subgroup E, ∃ K : Subgroup E, H ⊓ K = ⊥ ∧ H ⊔ K = ⊤) ∧
      Infinite (Multiplicative (ℕ →₀ ZMod 2)) ∧
      ∀ g : Multiplicative (ℕ →₀ ZMod 2), g ^ 2 = 1) := by
  refine ⟨⟨C30_lattice, ?_, fun G _ _ φ => ?_⟩,
    ⟨fun G _ _ h => ⟨chain_small G h, fun x y z => distrib_of_cmp x y z (chain_small G h y z)⟩,
      fun x y z => distrib_of_cmp x y z (C4_chain y z), card_V4,
      complemented_of_sq V4 (by decide), V4_not_distrib⟩,
    ⟨⟨C4_three.1, C4_three.2, ?_⟩, distributive_of_cyclic, ?_⟩,
    ⟨fun E _ h => complemented_of_sq E h, ?_, fun g => ?_⟩⟩
  · rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  · obtain ⟨-, hsq, -, hcard⟩ := boolean_lattice_by_atoms G (Fin 3) φ
    exact three_primes hsq (by rw [← hcard]; simp)
  · rintro ⟨K, h1, h2⟩
    rcases C4_chain (zpowers (Multiplicative.ofAdd (2 : ZMod 4))) K with h | h
    · rw [inf_eq_left.mpr h] at h1
      exact C4_three.1.ne' h1
    · rw [sup_eq_left.mpr h] at h2
      exact C4_three.2.ne h2
  · rintro ⟨K, h1, h2⟩
    have hK : K = ⊥ := by
      refine (eq_bot_iff_forall _).mpr fun k hk => ?_
      have h3 : k ^ (2 : ℤ) ∈ zpowers (Multiplicative.ofAdd (2 : ℤ)) ⊓ K := by
        refine ⟨mem_zpowers_iff.mpr ⟨Multiplicative.toAdd k, ?_⟩, zpow_mem hk _⟩
        apply Multiplicative.toAdd.injective
        simp only [toAdd_zpow, toAdd_ofAdd, smul_eq_mul]
        ring
      rw [h1, mem_bot] at h3
      have h4 := congrArg Multiplicative.toAdd h3
      simp only [toAdd_zpow, toAdd_one, smul_eq_mul] at h4
      apply Multiplicative.toAdd.injective
      rw [toAdd_one]
      omega
    rw [hK, sup_bot_eq] at h2
    have h5 : Multiplicative.ofAdd (1 : ℤ) ∈ zpowers (Multiplicative.ofAdd (2 : ℤ)) :=
      h2 ▸ mem_top _
    obtain ⟨n, hn⟩ := mem_zpowers_iff.mp h5
    have h6 := congrArg Multiplicative.toAdd hn
    simp only [toAdd_zpow, toAdd_ofAdd, smul_eq_mul] at h6
    omega
  · have : Infinite (ℕ →₀ ZMod 2) := inferInstance
    exact Infinite.of_injective _ Multiplicative.ofAdd.injective
  · apply Multiplicative.toAdd.injective
    ext n
    rw [toAdd_pow, toAdd_one, smul_apply, zero_apply]
    exact (by decide : ∀ x : ZMod 2, 2 • x = 0) _

/-! ## Modular lattices 01 -/

abbrev a12 : A4 := ⟨swap 0 1 * swap 2 3, by rw [Perm.mem_alternatingGroup]; decide⟩
abbrev a13 : A4 := ⟨swap 0 2 * swap 1 3, by rw [Perm.mem_alternatingGroup]; decide⟩
abbrev a14 : A4 := ⟨swap 0 3 * swap 1 2, by rw [Perm.mem_alternatingGroup]; decide⟩

def Vf : Finset A4 := {1, a12, a13, a14}

def Vsub : Subgroup A4 where
  carrier := {g | g ∈ Vf}
  one_mem' := by show (1 : A4) ∈ Vf; decide
  mul_mem' := fun {a b} ha hb => by
    have : ∀ a ∈ Vf, ∀ b ∈ Vf, a * b ∈ Vf := by decide +kernel
    exact this a ha b hb
  inv_mem' := fun {a} ha => by
    have : ∀ a ∈ Vf, a⁻¹ ∈ Vf := by decide +kernel
    exact this a ha

lemma mem_zpd3 (g : A4) (h : g ∈ zpowers d3) : g = 1 ∨ g = d3 ∨ g = d3 ^ 2 := by
  have h3 := (mem_cyc d3 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) g).mp h
  clear h
  revert h3
  revert g
  decide +kernel

lemma ml1a : zpowers a12 ≤ Vsub ∧ zpowers a12 ⊔ (zpowers d3 ⊓ Vsub) = zpowers a12 ∧
    (zpowers a12 ⊔ zpowers d3) ⊓ Vsub = Vsub ∧ zpowers a12 ≠ Vsub := by
  have hle : zpowers a12 ≤ Vsub := zpowers_le.mpr (show a12 ∈ Vf by decide)
  have hbot : zpowers d3 ⊓ Vsub = ⊥ := by
    refine (eq_bot_iff_forall _).mpr fun g hg => ?_
    have hv : g ∈ Vf := hg.2
    rcases mem_zpd3 g hg.1 with h | h | h
    · exact h
    · rw [h] at hv; exact absurd hv (by decide +kernel)
    · rw [h] at hv; exact absurd hv (by decide +kernel)
  have htop : zpowers a12 ⊔ zpowers d3 = ⊤ := by
    refine eq_top_iff.mpr fun g _ => ?_
    have key : ∀ g : A4, ∃ i j : Fin 3, ∃ k : Fin 3,
        g = (d3 ^ (i : ℕ) * a12 * (d3 ^ (i : ℕ))⁻¹) ^ (j : ℕ) *
          (d3 * a12 * d3⁻¹) ^ 0 * d3 ^ (k : ℕ) ∨
        g = (d3 ^ (i : ℕ) * a12 * (d3 ^ (i : ℕ))⁻¹) ^ (j : ℕ) * d3 ^ (k : ℕ) := by
      decide +kernel
    have hd : d3 ∈ zpowers a12 ⊔ zpowers d3 := Subgroup.mem_sup_right (mem_zpowers _)
    have ha : a12 ∈ zpowers a12 ⊔ zpowers d3 := Subgroup.mem_sup_left (mem_zpowers _)
    obtain ⟨i, j, k, h | h⟩ := key g <;> rw [h]
    · exact mul_mem (mul_mem (pow_mem (mul_mem (mul_mem (pow_mem hd _) ha)
        (inv_mem (pow_mem hd _))) _) (pow_mem (mul_mem (mul_mem hd ha) (inv_mem hd)) _))
        (pow_mem hd _)
    · exact mul_mem (pow_mem (mul_mem (mul_mem (pow_mem hd _) ha)
        (inv_mem (pow_mem hd _))) _) (pow_mem hd _)
  refine ⟨hle, by rw [hbot, sup_bot_eq], by rw [htop, top_inf_eq], fun h => ?_⟩
  have : a13 ∈ zpowers a12 := h ▸ (show a13 ∈ Vf by decide)
  rcases mem_zp2 a12 a13 (by decide +kernel) this with h | h
  · exact absurd h (by decide +kernel)
  · exact absurd h (by decide +kernel)

abbrev Q8 := QuaternionGroup 2

open QuaternionGroup in
lemma ml1b :
    let x := zpowers (a 2 : Q8)
    let y := zpowers (a 1 : Q8)
    let z := zpowers (xa 0 : Q8)
    (a 2 : Q8) * a 2 = 1 ∧ (a 2 : Q8) ≠ 1 ∧ x ≤ z ∧ x ⊔ (y ⊓ z) = x ∧ (x ⊔ y) ⊓ z = x := by
  intro x y z
  have hxy : x ≤ y := zpowers_le.mpr (mem_zpowers_iff.mpr ⟨2, by decide⟩)
  have hxz : x ≤ z := zpowers_le.mpr (mem_zpowers_iff.mpr ⟨2, by decide⟩)
  have hyz : y ⊓ z = x := by
    refine le_antisymm (fun g hg => ?_) (le_inf hxy hxz)
    have h1 : orderOf (a 1 : Q8) = 4 := orderOf_a_one
    have h2 : orderOf (xa 0 : Q8) = 4 := orderOf_xa 0
    have m1 := mem_zpowers_iff_mem_range_orderOf.mp hg.1
    have m2 := mem_zpowers_iff_mem_range_orderOf.mp hg.2
    rw [h1] at m1
    rw [h2] at m2
    have : ∀ g : Q8, g ∈ (Finset.range 4).image ((a 1 : Q8) ^ ·) →
        g ∈ (Finset.range 4).image ((xa 0 : Q8) ^ ·) → g = 1 ∨ g = a 2 := by
      decide +kernel
    rcases this g m1 m2 with rfl | rfl
    · exact one_mem _
    · exact mem_zpowers _
  refine ⟨by decide, by decide, hxz, by rw [hyz, sup_idem], ?_⟩
  rw [sup_eq_right.mpr hxy, hyz]

/-- Atom `x.grp.order.modular-lattice.01.solution`. -/
theorem modular01 :
    -- (a)
    ((Vsub.Normal ∧ Nat.card Vsub = 4) ∧ zpowers a12 ≤ Vsub ∧
      zpowers a12 ⊔ (zpowers d3 ⊓ Vsub) = zpowers a12 ∧
      (zpowers a12 ⊔ zpowers d3) ⊓ Vsub = Vsub ∧ zpowers a12 ≠ Vsub) ∧
    -- (b)
    (let x := zpowers (QuaternionGroup.a 2 : Q8)
     let y := zpowers (QuaternionGroup.a 1 : Q8)
     let z := zpowers (QuaternionGroup.xa 0 : Q8)
     x ≤ z ∧ x ⊔ (y ⊓ z) = x ∧ (x ⊔ y) ⊓ z = x) ∧
    -- (c) in `D(30)` meet is gcd and join is lcm
    (2 ∣ 6 ∧ 6 ∣ 30 ∧ 15 ∣ 30 ∧ Nat.lcm 2 (Nat.gcd 15 6) = 6 ∧
      Nat.gcd (Nat.lcm 2 15) 6 = 6) := by
  refine ⟨⟨⟨⟨fun n hn g => ?_⟩, ?_⟩, ml1a⟩, ⟨ml1b.2.2.1, ml1b.2.2.2.1, ml1b.2.2.2.2⟩, by decide⟩
  · have : ∀ n ∈ Vf, ∀ g : A4, g * n * g⁻¹ ∈ Vf := by decide +kernel
    exact this n hn g
  · have : Nat.card Vsub = Vf.card := by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
    rw [this]; decide +kernel

/-! ## Modular lattices 02 -/

inductive M3 | bot | p | q | r | top
  deriving DecidableEq

instance : Fintype M3 := ⟨{.bot, .p, .q, .r, .top}, fun x => by cases x <;> decide⟩

def M3.le (a b : M3) : Prop := a = .bot ∨ b = .top ∨ a = b
instance : DecidableRel M3.le := fun a b => by unfold M3.le; infer_instance
def M3.sup (a b : M3) : M3 := if M3.le a b then b else if M3.le b a then a else .top
def M3.inf (a b : M3) : M3 := if M3.le a b then a else if M3.le b a then b else .bot

instance : Lattice M3 where
  le := M3.le
  le_refl := by show ∀ a : M3, M3.le a a; decide
  le_trans := by show ∀ a b c : M3, M3.le a b → M3.le b c → M3.le a c; decide
  le_antisymm := by show ∀ a b : M3, M3.le a b → M3.le b a → a = b; decide
  sup := M3.sup
  le_sup_left := by show ∀ a b : M3, M3.le a (M3.sup a b); decide
  le_sup_right := by show ∀ a b : M3, M3.le b (M3.sup a b); decide
  sup_le := by show ∀ a b c : M3, M3.le a c → M3.le b c → M3.le (M3.sup a b) c; decide
  inf := M3.inf
  inf_le_left := by show ∀ a b : M3, M3.le (M3.inf a b) a; decide
  inf_le_right := by show ∀ a b : M3, M3.le (M3.inf a b) b; decide
  le_inf := by show ∀ a b c : M3, M3.le a b → M3.le a c → M3.le a (M3.inf b c); decide

lemma M3_modular : ∀ x y z : M3, x ≤ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z := by
  show ∀ x y z : M3, M3.le x z → M3.sup x (M3.inf y z) = M3.inf (M3.sup x y) z
  decide

lemma small_distrib (L : Type*) [Lattice L] [Finite L] (h : Nat.card L ≤ 4) (x y z : L) :
    x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := by
  classical
  have := Fintype.ofFinite L
  by_cases hc : y ≤ z ∨ z ≤ y
  · exact distrib_of_cmp x y z hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have n1 : y ⊓ z ≠ y := fun e => h1 (inf_eq_left.mp e)
  have n2 : y ⊓ z ≠ z := fun e => h2 (inf_eq_right.mp e)
  have n3 : y ≠ z := fun e => h1 e.le
  have n4 : y ≠ y ⊔ z := fun e => h2 (sup_eq_left.mp e.symm)
  have n5 : z ≠ y ⊔ z := fun e => h1 (sup_eq_right.mp e.symm)
  have n6 : y ⊓ z ≠ y ⊔ z := fun e => n1 (le_antisymm inf_le_left (e ▸ le_sup_left))
  have hx : x ∈ ({y ⊓ z, y, z, y ⊔ z} : Finset L) := by
    by_contra hx
    have h5 : (insert x ({y ⊓ z, y, z, y ⊔ z} : Finset L)).card = 5 := by
      rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem (by simp [n1, n2, n6]),
        Finset.card_insert_of_notMem (by simp [n3, n4]),
        Finset.card_insert_of_notMem (by simpa using n5), Finset.card_singleton]
    have := Finset.card_le_univ (insert x ({y ⊓ z, y, z, y ⊔ z} : Finset L))
    rw [Nat.card_eq_fintype_card] at h
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with e | e | e | e <;> rw [e]
  · rw [inf_eq_left.mpr (inf_le_left.trans le_sup_left : y ⊓ z ≤ y ⊔ z),
      inf_eq_left.mpr (inf_le_left : y ⊓ z ≤ y), inf_eq_left.mpr (inf_le_right : y ⊓ z ≤ z),
      sup_idem]
  · rw [inf_sup_self, inf_idem, sup_inf_self]
  · rw [inf_idem, inf_eq_left.mpr (le_sup_right : z ≤ y ⊔ z),
      sup_eq_right.mpr (inf_le_left : z ⊓ y ≤ z)]
  · rw [inf_idem, inf_eq_right.mpr (le_sup_left : y ≤ y ⊔ z),
      inf_eq_right.mpr (le_sup_right : z ≤ y ⊔ z)]

/-- The order of `N₅` on `0, a, c, b, 1` numbered `0, 1, 2, 3, 4`. -/
def n5le (i j : Fin 5) : Prop := i = 0 ∨ j = 4 ∨ i = j ∨ (i = 1 ∧ j = 2)

/-- Exponents `(α, β)` stand for the divisor `2^α 3^β` of 12. -/
abbrev D12 := Fin 3 × Fin 2
def dval (d : D12) : ℕ := 2 ^ (d.1 : ℕ) * 3 ^ (d.2 : ℕ)

lemma D12_is : (∀ x y : D12, x ≤ y ↔ dval x ∣ dval y) ∧
    (∀ n, n ∣ 12 ↔ ∃ d : D12, dval d = n) := by
  refine ⟨by decide, fun n => ⟨fun h => ?_, ?_⟩⟩
  · have h1 : n ≤ 12 := Nat.le_of_dvd (by norm_num) h
    have : ∀ n ∈ Finset.range 13, n ∣ 12 → ∃ d : D12, dval d = n := by decide
    exact this n (Finset.mem_range.mpr (by omega)) h
  · rintro ⟨d, rfl⟩
    revert d
    decide

def emb : Fin 5 → D12 := ![(0, 0), (1, 0), (2, 0), (0, 1), (2, 1)]

/-- Atom `x.grp.order.modular-lattice.02.solution`. -/
theorem modular02 :
    -- (a) true
    (∀ (L : Type) [Lattice L], (∀ x y z : L, x ≤ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z) →
      ∀ (S : Sublattice L) (x y z : S), x ≤ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z) ∧
    -- (b) true
    (∀ x y z : M3, x ≤ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z) ∧
    -- (c) false
    ((M3.p ⊓ (M3.q ⊔ M3.r) = M3.p) ∧ (M3.p ⊓ M3.q) ⊔ (M3.p ⊓ M3.r) = M3.bot ∧
      M3.p ≠ M3.bot) ∧
    -- (d) true
    (∀ (L : Type) [Lattice L] [Finite L], Nat.card L ≤ 4 →
      ∀ x y z : L, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) ∧
    -- (e) false: five elements of D(12) ordered like N5
    ((∀ x y : D12, x ≤ y ↔ dval x ∣ dval y) ∧ (∀ n, n ∣ 12 ↔ ∃ d : D12, dval d = n) ∧
      List.ofFn (fun i => dval (emb i)) = [1, 2, 4, 3, 12] ∧
      Function.Injective emb ∧ (∀ i j, emb i ≤ emb j ↔ n5le i j) ∧
      (∀ x y z : D12, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) ∧
      ∀ x y z : D12, x ≤ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z) := by
  refine ⟨fun L _ h S x y z hxz => Subtype.ext (h x.1 y.1 z.1 hxz), M3_modular,
    by decide, fun L _ _ h => small_distrib L h, D12_is.1, D12_is.2, by decide, by decide,
    ?_, fun x y z => inf_sup_left x y z, fun x y z h => (sup_inf_assoc_of_le y h).symm⟩
  unfold n5le
  decide

/-! ## Modular lattices 04 -/

abbrev S3 := Perm (Fin 3)

lemma S3_card : Nat.card S3 = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl

lemma S3_normal (N : Subgroup S3) [hN : N.Normal] :
    N = ⊥ ∨ N = alternatingGroup (Fin 3) ∨ N = ⊤ := by
  by_cases hodd : ∃ g ∈ N, Perm.sign g = -1
  · obtain ⟨g, hg, hs⟩ := hodd
    refine Or.inr (Or.inr (eq_top_iff.mpr fun h _ => ?_))
    have key : ∀ g : S3, Perm.sign g = -1 → ∀ h : S3, h = 1 ∨ h = g ∨
        (∃ b : S3, h = b * g * b⁻¹) ∨ ∃ b : S3, h = g * (b * g * b⁻¹) := by
      decide +kernel
    rcases key g hs h with rfl | rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact one_mem _
    · exact hg
    · exact hN.conj_mem g hg b
    · exact mul_mem hg (hN.conj_mem g hg b)
  · have hle : N ≤ alternatingGroup (Fin 3) := by
      intro g hg
      rw [Perm.mem_alternatingGroup]
      rcases Int.units_eq_one_or (Perm.sign g) with h | h
      · exact h
      · exact absurd ⟨g, hg, h⟩ hodd
    have h3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
      rw [Nat.card_eq_fintype_card]; decide +kernel
    have : Fact (Nat.card (alternatingGroup (Fin 3))).Prime :=
      ⟨by rw [h3]; exact Nat.prime_three⟩
    rcases (N.subgroupOf (alternatingGroup (Fin 3))).eq_bot_or_eq_top_of_prime_card with h | h
    · left
      rw [subgroupOf_eq_bot, disjoint_iff, inf_eq_left.mpr hle] at h
      exact h
    · right; left
      exact le_antisymm hle (subgroupOf_eq_top.mp h)

lemma S3_normal_chain (H K : Subgroup S3) [H.Normal] [K.Normal] : H ≤ K ∨ K ≤ H := by
  rcases S3_normal H with rfl | rfl | rfl
  · exact Or.inl bot_le
  · rcases S3_normal K with rfl | rfl | rfl
    · exact Or.inr bot_le
    · exact Or.inl le_rfl
    · exact Or.inl le_top
  · exact Or.inr le_top

lemma S3_modular (x y z : Subgroup S3) (h : x ≤ z) : x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z := by
  rcases eq_or_ne x z with rfl | hne
  · rw [inf_comm y x, sup_inf_self, inf_comm, inf_sup_self]
  rcases eq_or_ne x ⊥ with rfl | hx
  · rw [bot_sup_eq, bot_sup_eq]
  rcases eq_or_ne z ⊤ with rfl | hz
  · rw [inf_top_eq, inf_top_eq]
  exfalso
  have d1 : Nat.card x ∣ Nat.card z := card_dvd_of_le h
  have d2 : Nat.card z ∣ 6 := S3_card ▸ card_subgroup_dvd_card z
  have x1 : Nat.card x ≠ 1 := fun e => hx (eq_bot_of_card_eq _ e)
  have z6 : Nat.card z ≠ 6 := fun e => hz (eq_top_of_card_eq _ (e.trans S3_card.symm))
  have hxz : Nat.card x ≠ Nat.card z := fun e => hne (eq_of_le_of_card_ge h e.ge)
  have z0 : 0 < Nat.card z := Nat.card_pos
  have zle : Nat.card z ≤ 6 := Nat.le_of_dvd (by norm_num) d2
  have x0 : 0 < Nat.card x := Nat.card_pos
  have xle : Nat.card x ≤ Nat.card z := Nat.le_of_dvd z0 d1
  revert d1 d2 x1 z6 hxz z0 zle x0 xle
  generalize Nat.card x = a
  generalize Nat.card z = b
  intro d1 d2 x1 z6 hxz z0 zle x0 xle
  interval_cases b <;> interval_cases a <;> omega

abbrev C6 := Multiplicative (ZMod 6)

/-- Atom `x.grp.order.modular-lattice.04.solution`. -/
theorem modular04 :
    -- (a)
    (Nat.card V4 = 4 ∧ (∃ x y z : Subgroup V4, x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z)) ∧
      (∀ (G : Type) [Group G] [Finite G], Nat.card G < 4 →
        ∀ x y z : Subgroup G, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) ∧
      (∀ x y z : Subgroup C4, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z))) ∧
    -- (b)
    ((∃ a b : S3, a * b ≠ b * a) ∧
      ∀ x y z : Subgroup S3, x.Normal → y.Normal → z.Normal →
        x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) ∧
    -- (c)
    ((∀ x y z : Subgroup S3, x ≤ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z) ∧
      ∃ H K : Subgroup S3, (H : Set S3) * K ≠ (K : Set S3) * H) ∧
    -- (d)
    ((∀ x y z : Subgroup C6, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) ∧
      ∃ H K : Subgroup C6, Nat.card H = 2 ∧ Nat.card K = 3 ∧ ¬ H ≤ K ∧ ¬ K ≤ H) := by
  refine ⟨⟨card_V4, V4_not_distrib, fun G _ _ h x y z =>
      distrib_of_cmp x y z (chain_small G (by omega) y z),
      fun x y z => distrib_of_cmp x y z (C4_chain y z)⟩,
    ⟨⟨swap 0 1, swap 0 2, by decide⟩, fun x y z _ hy hz =>
      distrib_of_cmp x y z (S3_normal_chain y z)⟩,
    ⟨S3_modular, zpowers (swap 0 1), zpowers (swap 0 2), fun h => ?_⟩,
    distributive_of_cyclic, ?_⟩
  · have h1 : (swap 0 1 * swap 0 2 : S3) ∈
        (zpowers (swap 0 1 : S3) : Set S3) * (zpowers (swap 0 2 : S3) : Set S3) :=
      Set.mul_mem_mul (mem_zpowers _) (mem_zpowers _)
    rw [h] at h1
    obtain ⟨u, hu, v, hv, huv⟩ := Set.mem_mul.mp h1
    rcases mem_zp2 (swap 0 2 : S3) u (by decide) hu with rfl | rfl <;>
      rcases mem_zp2 (swap 0 1 : S3) v (by decide) hv with rfl | rfl <;>
      revert huv <;> decide
  · have h2 : orderOf (Multiplicative.ofAdd (3 : ZMod 6)) = 2 :=
      orderOf_eq_prime (by decide) (by decide)
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h3 : orderOf (Multiplicative.ofAdd (2 : ZMod 6)) = 3 :=
      orderOf_eq_prime (by decide) (by decide)
    have c2 := (Nat.card_zpowers (Multiplicative.ofAdd (3 : ZMod 6))).trans h2
    have c3 := (Nat.card_zpowers (Multiplicative.ofAdd (2 : ZMod 6))).trans h3
    refine ⟨_, _, c2, c3, fun h => ?_, fun h => ?_⟩
    · have := card_dvd_of_le h
      rw [c2, c3] at this
      omega
    · have := card_dvd_of_le h
      rw [c2, c3] at this
      omega

/-! ## Modular lattices 05 -/

/-- Atom `x.grp.order.modular-lattice.05.solution`. -/
theorem modular05 :
    (∀ (L : Type*) [Lattice L],
      (∀ x y z : L, x ≤ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z) ↔
      ∀ x y z : L, (x ⊓ z) ⊔ (y ⊓ z) = ((x ⊓ z) ⊔ y) ⊓ z) ∧
    (∀ (L₁ L₂ : Type*) [Lattice L₁] [Lattice L₂],
      (∀ x y z : L₁, x ≤ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z) →
      (∀ x y z : L₂, x ≤ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z) →
      ∀ x y z : L₁ × L₂, x ≤ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z) ∧
    (∀ (L M : Type*) [Lattice L] [Lattice M] (f : LatticeHom L M), Function.Surjective f →
      (∀ x y z : L, x ≤ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z) →
      ∀ x y z : M, x ≤ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z) ∧
    (∀ (L₁ L₂ : Type*) [Lattice L₁] [Lattice L₂],
      (∀ x y z : L₁, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) →
      (∀ x y z : L₂, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) →
      ∀ x y z : L₁ × L₂, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) ∧
    (∀ (L M : Type*) [Lattice L] [Lattice M] (f : LatticeHom L M), Function.Surjective f →
      (∀ x y z : L, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) →
      ∀ x y z : M, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L _
    refine ⟨fun h x y z => h _ y z inf_le_right, fun h x y z hxz => ?_⟩
    have := h x y z
    rwa [inf_eq_left.mpr hxz] at this
  · intro L₁ L₂ _ _ h1 h2 x y z h
    exact Prod.ext (h1 _ _ _ h.1) (h2 _ _ _ h.2)
  · intro L M _ _ f hf h u v w huw
    have id : ∀ x y z : L, (x ⊓ z) ⊔ (y ⊓ z) = ((x ⊓ z) ⊔ y) ⊓ z :=
      fun x y z => h _ y z inf_le_right
    obtain ⟨x, rfl⟩ := hf u
    obtain ⟨y, rfl⟩ := hf v
    obtain ⟨z, rfl⟩ := hf w
    have := congrArg f (id x y z)
    simpa only [SupHomClass.map_sup, InfHomClass.map_inf, inf_eq_left.mpr huw] using this
  · intro L₁ L₂ _ _ h1 h2 x y z
    exact Prod.ext (h1 _ _ _) (h2 _ _ _)
  · intro L M _ _ f hf h u v w
    obtain ⟨x, rfl⟩ := hf u
    obtain ⟨y, rfl⟩ := hf v
    obtain ⟨z, rfl⟩ := hf w
    simpa only [SupHomClass.map_sup, InfHomClass.map_inf] using congrArg f (h x y z)

/-! ## Modular lattices 06 -/

/-- Atom `x.grp.order.modular-lattice.06.solution`: the lines A to F, and that G is false. -/
theorem modular06 (L : Type*) [Lattice L] (x y z : L) (hxz : x ≤ z)
    (hne : x ⊔ (y ⊓ z) ≠ (x ⊔ y) ⊓ z) :
    let u := x ⊔ (y ⊓ z)
    let v := (x ⊔ y) ⊓ z
    -- A
    u < v ∧
    -- B
    v ⊓ y = y ⊓ z ∧
    -- C
    (y ⊓ z ≤ u ⊓ y ∧ u ⊓ y ≤ v ⊓ y ∧ u ⊓ y = y ⊓ z) ∧
    -- D
    u ⊔ y = x ⊔ y ∧
    -- E
    (u ⊔ y ≤ v ⊔ y ∧ v ⊔ y ≤ (x ⊔ y) ⊔ y ∧ v ⊔ y = x ⊔ y) ∧
    -- F
    (u ⊓ y = v ⊓ y ∧ u ⊔ y = v ⊔ y ∧
      ∀ s ∈ ({y ⊓ z, u, v, y, x ⊔ y} : Set L), ∀ t ∈ ({y ⊓ z, u, v, y, x ⊔ y} : Set L),
        s ⊓ t ∈ ({y ⊓ z, u, v, y, x ⊔ y} : Set L) ∧
        s ⊔ t ∈ ({y ⊓ z, u, v, y, x ⊔ y} : Set L)) ∧
    -- G is false
    ¬ u ⊓ y < v ⊓ y := by
  intro u v
  have huv : u ≤ v :=
    le_inf (sup_le_sup_left inf_le_left x) (sup_le hxz inf_le_right)
  have A : u < v := lt_of_le_of_ne huv hne
  have pu : y ⊓ z ≤ u := le_sup_right
  have vq : v ≤ x ⊔ y := inf_le_left
  have B : v ⊓ y = y ⊓ z := by
    refine le_antisymm (le_inf inf_le_right (inf_le_left.trans inf_le_right)) ?_
    exact le_inf (le_inf (inf_le_left.trans le_sup_right) inf_le_right) inf_le_left
  have C1 : y ⊓ z ≤ u ⊓ y := le_inf pu inf_le_left
  have C2 : u ⊓ y ≤ v ⊓ y := inf_le_inf_right y huv
  have C : u ⊓ y = y ⊓ z := le_antisymm (B ▸ C2) C1
  have D : u ⊔ y = x ⊔ y := by
    show x ⊔ (y ⊓ z) ⊔ y = x ⊔ y
    rw [sup_assoc, sup_eq_right.mpr (inf_le_left : y ⊓ z ≤ y)]
  have E1 : u ⊔ y ≤ v ⊔ y := sup_le_sup_right huv y
  have E2 : v ⊔ y ≤ (x ⊔ y) ⊔ y := sup_le_sup_right vq y
  have E : v ⊔ y = x ⊔ y :=
    le_antisymm (E2.trans_eq (by rw [sup_assoc, sup_idem])) (D ▸ E1)
  have F1 : u ⊓ y = v ⊓ y := C.trans B.symm
  have F2 : u ⊔ y = v ⊔ y := D.trans E.symm
  refine ⟨A, B, ⟨C1, C2, C⟩, D, ⟨E1, E2, E⟩, ⟨F1, F2, ?_⟩, F1 ▸ lt_irrefl _⟩
  have py : y ⊓ z ≤ y := inf_le_left
  have pv : y ⊓ z ≤ v := pu.trans huv
  have uq : u ≤ x ⊔ y := huv.trans vq
  have yq : y ≤ x ⊔ y := le_sup_right
  have pq : y ⊓ z ≤ x ⊔ y := py.trans yq
  intro s hs t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
  rcases hs with h | h | h | h | h <;> rcases ht with h' | h' | h' | h' | h' <;> rw [h, h'] <;>
    simp [inf_comm y u, inf_comm y v, sup_comm y u, sup_comm y v, C, B, D, E, huv, pu, pv, py, uq,
      vq, yq, pq]

end Arche.Lessons.Sol.L2.B22
