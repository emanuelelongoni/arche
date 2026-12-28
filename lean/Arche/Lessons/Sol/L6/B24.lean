import Mathlib
import Arche.Lessons.Astra.PgroupsOrderPCubed1.Classification
import Arche.Lessons.Astra.PgroupsOrderPSquared1.Models
import Arche.Lessons.Nilpotent.FrattiniOfProduct
import Arche.Lessons.Nilpotent.FrattiniOfNormalSubgroups

/-! Certificates for exercise solutions on nilpotent groups and the Frattini subgroup. -/

namespace Arche.Lessons.Sol.L6.B24

open Subgroup DihedralGroup

/-! ### Finite computation of generated subgroups -/

section Tools
variable {G : Type*} [Group G] [DecidableEq G]

def step (S T : Finset G) : Finset G := T ∪ (T ×ˢ S).image (fun p => p.1 * p.2)

def cl (S : Finset G) (k : ℕ) : Finset G := (step S)^[k] {1}

lemma cl_le (S : Finset G) (H : Subgroup G) (h : ∀ s ∈ S, s ∈ H) (k : ℕ) : ∀ x ∈ cl S k, x ∈ H := by
  induction k with
  | zero => intro x hx; simp [cl] at hx; subst hx; exact H.one_mem
  | succ k ih =>
    intro x hx
    rw [cl, Function.iterate_succ_apply'] at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact ih x hx
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_product] at hab
      exact H.mul_mem (ih a hab.1) (h b hab.2)

lemma top_of_cl [Fintype G] (S : Finset G) (H : Subgroup G) (h : ∀ s ∈ S, s ∈ H) (k : ℕ)
    (e : cl S k = Finset.univ) : H = ⊤ :=
  eq_top_iff.mpr fun x _ => cl_le S H h k x (e ▸ Finset.mem_univ x)

def IsSub (s : Finset G) : Prop := (1 : G) ∈ s ∧ (∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) ∧ ∀ a ∈ s, a⁻¹ ∈ s

instance (s : Finset G) : Decidable (IsSub s) := by unfold IsSub; infer_instance

def mk (s : Finset G) (h : IsSub s) : Subgroup G where
  carrier := s
  one_mem' := h.1
  mul_mem' := fun ha hb => h.2.1 _ ha _ hb
  inv_mem' := fun ha => h.2.2 _ ha

omit [DecidableEq G] in
lemma mem_mk {s : Finset G} {h : IsSub s} {x : G} : x ∈ mk s h ↔ x ∈ s := Iff.rfl

lemma coatom_mk [Fintype G] (s : Finset G) (h : IsSub s) (ne : s ≠ Finset.univ) (k : ℕ)
    (big : ∀ g ∉ s, cl (insert g s) k = Finset.univ) : IsCoatom (mk s h) := by
  constructor
  · intro e
    exact ne (Finset.eq_univ_iff_forall.mpr fun x => mem_mk.mp (e ▸ mem_top x))
  · intro K hK
    obtain ⟨g, gK, gs⟩ := exists_mem_notMem_of_lt hK
    refine top_of_cl (insert g s) K (fun x hx => ?_) k (big g gs)
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact gK
    · exact hK.le hx

lemma closure_eq_mk [Fintype G] (S s : Finset G) (h : IsSub s) (sub : S ⊆ s) (k : ℕ)
    (gen : s ⊆ cl S k) : closure (S : Set G) = mk s h := by
  apply le_antisymm
  · rw [closure_le]; exact fun x hx => sub hx
  · intro x hx
    exact cl_le S _ (fun y hy => subset_closure hy) k x (gen hx)

/-- Pairs generate exactly when they lie in no subgroup of the list. -/
lemma pair_iff [Fintype G] (L : List (Finset G)) (hL : ∀ s ∈ L, IsSub s ∧ s ≠ Finset.univ) (k : ℕ)
    (d : ∀ x y : G, (∃ s ∈ L, x ∈ s ∧ y ∈ s) ∨ cl {x, y} k = Finset.univ) (x y : G) :
    closure ({x, y} : Set G) = ⊤ ↔ ¬ ∃ s ∈ L, x ∈ s ∧ y ∈ s := by
  constructor
  · rintro e ⟨s, hs, hx, hy⟩
    have : closure ({x, y} : Set G) ≤ mk s (hL s hs).1 := by
      rw [closure_le]
      rintro z (rfl | rfl)
      exacts [hx, hy]
    rw [e] at this
    exact (hL s hs).2 (Finset.eq_univ_iff_forall.mpr fun z => this (mem_top z))
  · intro n
    refine top_of_cl {x, y} _ (fun z hz => subset_closure ?_) k ((d x y).resolve_left n)
    simpa using hz

lemma pair_count [Fintype G] (L : List (Finset G)) (hL : ∀ s ∈ L, IsSub s ∧ s ≠ Finset.univ) (k m : ℕ)
    (d : ∀ x y : G, (∃ s ∈ L, x ∈ s ∧ y ∈ s) ∨ cl {x, y} k = Finset.univ)
    (c : (Finset.univ.filter fun p : G × G => ¬ ∃ s ∈ L, p.1 ∈ s ∧ p.2 ∈ s).card = m) :
    Nat.card {p : G × G // closure ({p.1, p.2} : Set G) = ⊤} = m := by
  have e : {p : G × G // closure ({p.1, p.2} : Set G) = ⊤} ≃
      {p : G × G // ¬ ∃ s ∈ L, p.1 ∈ s ∧ p.2 ∈ s} :=
    Equiv.subtypeEquivRight fun p : G × G => pair_iff L hL k d p.1 p.2
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact c

end Tools

/-- A central `p`-th power of order dividing `p` lies in the Frattini subgroup, when every maximal
subgroup is normalised suitably; here `z` central suffices. -/
lemma central_pow_mem_frattini {G : Type*} [Group G] (a : G) (p : ℕ) (cen : a ^ p ∈ center G)
    (ord : (a ^ p) ^ p = 1) : a ^ p ∈ frattini G := by
  have key : ∀ M : Subgroup G, IsCoatom M → a ^ p ∈ M := by
    intro M hM
    by_contra h
    set z := a ^ p with hz
    have : (zpowers z).Normal := ⟨fun n hn g => by
      have nc : n ∈ center G := (zpowers_le.mpr cen) hn
      rw [mem_center_iff.mp nc g, mul_inv_cancel_right]
      exact hn⟩
    have top : M ⊔ zpowers z = ⊤ :=
      hM.2 _ (lt_of_le_of_ne le_sup_left fun e => h (e ▸ Subgroup.mem_sup_right (mem_zpowers z)))
    obtain ⟨m, hm, y, hy, e⟩ := mem_sup_of_normal_right.mp (top ▸ mem_top a)
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hy
    have c : Commute m (z ^ n) :=
      (mem_center_iff.mp (zpow_mem cen n) m)
    have : z = m ^ p := by
      rw [hz, ← e, c.mul_pow]
      have : (z ^ n) ^ p = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ord, one_zpow]
      rw [this, mul_one]
    exact h (this ▸ pow_mem hm p)
  rw [frattini, Order.radical, mem_iInf]
  intro M
  rw [mem_iInf]
  intro hM
  exact key M hM

lemma frattini_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (frattini G).map e.toMonoidHom = frattini H :=
  OrderIso.map_radical e.mapSubgroup

lemma frattini_card_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (frattini G) = Nat.card (frattini H) := by
  rw [← frattini_equiv e]
  exact Nat.card_congr (e.subgroupMap _).toEquiv

/-! ### Exercise 4: abelian groups -/

section Abelian

lemma exists_linear_ne_zero (K A : Type*) [Field K] [AddCommGroup A] [Module K A] (v : A)
    (hv : v ≠ 0) : ∃ f : A →+ K, f v ≠ 0 := by
  have h := (Module.forall_dual_apply_eq_zero_iff K v).not.mpr hv
  obtain ⟨f, hf⟩ := not_forall.mp h
  exact ⟨LinearMap.toAddMonoidHom f, hf⟩

lemma exists_addHom_ne_zero (p : ℕ) [Fact p.Prime] (A : Type*) [AddCommGroup A]
    (h : ∀ a : A, p • a = 0) (v : A) (hv : v ≠ 0) : ∃ f : A →+ ZMod p, f v ≠ 0 := by
  let _ : Module (ZMod p) A := AddCommGroup.zmodModule h
  exact exists_linear_ne_zero (ZMod p) A v hv

variable {G : Type*} [CommGroup G]

lemma exists_prime_pow_mem (M : Subgroup G) (hM : IsCoatom M) :
    ∃ p : ℕ, p.Prime ∧ ∀ x : G, x ^ p ∈ M := by
  have : IsSimpleOrder (Subgroup (G ⧸ M)) := by
    have h : IsSimpleOrder (Set.Ici M) := Set.isSimpleOrder_Ici_iff_isCoatom.mpr hM
    have e : Subgroup (G ⧸ M) ≃o Set.Ici M := QuotientGroup.comapMk'OrderIso M
    exact e.isSimpleOrder
  have : Nontrivial (G ⧸ M) := Subgroup.nontrivial_iff.mp inferInstance
  have : IsSimpleGroup (G ⧸ M) := ⟨fun H _ => eq_bot_or_eq_top H⟩
  have prime : (Nat.card (G ⧸ M)).Prime := IsSimpleGroup.prime_card
  refine ⟨_, prime, fun x => ?_⟩
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
  exact pow_card_eq_one'

lemma frattini_abelian : frattini G = ⨅ p : Nat.Primes, (powMonoidHom (p : ℕ) : G →* G).range := by
  apply le_antisymm
  · refine le_iInf fun ⟨p, hp⟩ x hx => ?_
    have : Fact p.Prime := ⟨hp⟩
    set P := (powMonoidHom p : G →* G).range with hP
    by_contra hxP
    let V := Additive (G ⧸ P)
    have killed : ∀ v : V, p • v = 0 := by
      intro v
      obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul v)
      apply Additive.toMul.injective
      rw [toMul_nsmul, toMul_zero, ← hy, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact ⟨y, rfl⟩
    let v : V := Additive.ofMul (QuotientGroup.mk x)
    have vne : v ≠ 0 := fun h => hxP ((QuotientGroup.eq_one_iff x).mp (congrArg Additive.toMul h))
    obtain ⟨f, hf⟩ := exists_addHom_ne_zero p V killed v vne
    let φ : G →* Multiplicative (ZMod p) :=
      (AddMonoidHom.toMultiplicativeRight f).comp (QuotientGroup.mk' P)
    have surj : Function.Surjective φ := by
      intro c
      let c' : ZMod p := Multiplicative.toAdd c
      obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective
        (Additive.toMul ((c' * (f v)⁻¹).val • v))
      refine ⟨y, ?_⟩
      apply Multiplicative.toAdd.injective
      change f (Additive.ofMul (QuotientGroup.mk' P y)) = c'
      rw [QuotientGroup.mk'_apply, hy, ofMul_toMul, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val,
        inv_mul_cancel_right₀ hf]
    have idx : φ.ker.index = p := by
      rw [index_ker, MonoidHom.range_eq_top.mpr surj, card_top]
      exact Nat.card_zmod p
    have co : IsCoatom φ.ker := by
      refine ⟨fun h => ?_, fun K hK => ?_⟩
      · rw [h, index_top] at idx; exact hp.one_lt.ne idx
      · have d : K.index ∣ p := idx ▸ index_dvd_of_le hK.le
        rcases (Nat.dvd_prime hp).mp d with h | h
        · exact index_eq_one.mp h
        · have r := relIndex_mul_index hK.le
          rw [h, idx] at r
          have : φ.ker.relIndex K = 1 := Nat.eq_of_mul_eq_mul_right hp.pos (r.trans (one_mul p).symm)
          exact absurd (relIndex_eq_one.mp this) (not_le_of_gt hK)
    have : x ∈ φ.ker := frattini_le_coatom co hx
    apply hf
    exact congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp this)
  · intro x hx
    rw [frattini, Order.radical, mem_iInf]
    intro M
    rw [mem_iInf]
    intro hM
    obtain ⟨p, hp, h⟩ := exists_prime_pow_mem M hM
    obtain ⟨y, rfl⟩ := mem_iInf.mp hx ⟨p, hp⟩
    exact h y

end Abelian

lemma frattini_zmod (n : ℕ) (hn : n ≠ 0) :
    frattini (Multiplicative (ZMod n)) =
      zpowers (Multiplicative.ofAdd ((∏ p ∈ n.primeFactors, p : ℕ) : ZMod n)) := by
  have : NeZero n := ⟨hn⟩
  rw [frattini_abelian]
  set r := ∏ p ∈ n.primeFactors, p with hr
  apply le_antisymm
  · intro x hx
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    have h : ∀ p ∈ n.primeFactors, p ∣ a.val := by
      intro p hp
      obtain ⟨pp, pn, -⟩ := Nat.mem_primeFactors.mp hp
      obtain ⟨y, hy⟩ := mem_iInf.mp hx ⟨p, pp⟩
      have e : p • Multiplicative.toAdd y = a := congrArg Multiplicative.toAdd hy
      rw [← ZMod.natCast_eq_zero_iff]
      have := congrArg (ZMod.castHom pn (ZMod p)) e
      rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ZMod.castHom_apply,
        ZMod.cast_eq_val] at this
      exact this.symm
    have : r ∣ a.val := Finset.prod_primes_dvd _
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) h
    obtain ⟨k, hk⟩ := this
    refine mem_zpowers_iff.mpr ⟨(k : ℤ), ?_⟩
    apply Multiplicative.toAdd.injective
    rw [toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, zsmul_eq_mul, Int.cast_natCast]
    conv_rhs => rw [← ZMod.natCast_zmod_val a, hk, Nat.cast_mul, mul_comm]
  · rw [zpowers_le, mem_iInf]
    rintro ⟨p, pp⟩
    by_cases pn : p ∣ n
    · have : p ∣ r := Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨pp, pn, hn⟩)
      obtain ⟨k, hk⟩ := this
      refine ⟨Multiplicative.ofAdd (k : ZMod n), ?_⟩
      apply Multiplicative.toAdd.injective
      change p • (k : ZMod n) = (r : ZMod n)
      rw [hk, nsmul_eq_mul, Nat.cast_mul]
    · have co : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd pp).mpr pn
      refine ⟨Multiplicative.ofAdd ((p : ZMod n)⁻¹ * r), ?_⟩
      apply Multiplicative.toAdd.injective
      change p • ((p : ZMod n)⁻¹ * r) = (r : ZMod n)
      rw [nsmul_eq_mul, ← mul_assoc, ZMod.coe_mul_inv_eq_one p co, one_mul]

/-- x.grp.nilpotent.frattini-subgroup.04.solution -/
theorem abelianFrattini :
    (∀ (G : Type*) [CommGroup G],
      frattini G = ⨅ p : Nat.Primes, (powMonoidHom (p : ℕ) : G →* G).range) ∧
    frattini (Multiplicative ℤ) = ⊥ ∧
    frattini (Multiplicative ℚ) = ⊤ ∧
    ∀ n : ℕ, n ≠ 0 → frattini (Multiplicative (ZMod n)) =
      zpowers (Multiplicative.ofAdd ((∏ p ∈ n.primeFactors, p : ℕ) : ZMod n)) := by
  refine ⟨fun G _ => frattini_abelian, ?_, ?_, frattini_zmod⟩
  · rw [eq_bot_iff, frattini_abelian]
    intro x hx
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    obtain ⟨p, hp, pp⟩ := Nat.exists_infinite_primes (a.natAbs + 1)
    obtain ⟨y, hy⟩ := mem_iInf.mp hx ⟨p, pp⟩
    have e : p • Multiplicative.toAdd y = a := congrArg Multiplicative.toAdd hy
    have d : (p : ℤ) ∣ a := ⟨Multiplicative.toAdd y, by rw [← e, nsmul_eq_mul]⟩
    have : a = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by rw [Int.natAbs_natCast]; omega)
    rw [this]; exact one_mem _
  · rw [eq_top_iff, frattini_abelian]
    refine le_iInf fun ⟨p, pp⟩ x _ => ?_
    refine ⟨Multiplicative.ofAdd (Multiplicative.toAdd x / p), ?_⟩
    apply Multiplicative.toAdd.injective
    change p • (Multiplicative.toAdd x / p) = Multiplicative.toAdd x
    rw [nsmul_eq_mul, mul_div_cancel₀]
    exact_mod_cast pp.ne_zero

lemma card_frattini_zmod (n r m : ℕ) (hn : n ≠ 0) (h : ∏ p ∈ n.primeFactors, p = r)
    (o : n / n.gcd r = m) :
    frattini (Multiplicative (ZMod n)) = zpowers (Multiplicative.ofAdd (r : ZMod n)) ∧
      Nat.card (frattini (Multiplicative (ZMod n))) = m := by
  have : NeZero n := ⟨hn⟩
  have e := frattini_zmod n hn
  rw [h] at e
  refine ⟨e, ?_⟩
  rw [e, Nat.card_zpowers, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe _ hn, o]

lemma rad_prime_pow (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) : ∏ q ∈ (p ^ k).primeFactors, q = p := by
  rw [Nat.primeFactors_prime_pow hk hp, Finset.prod_singleton]

lemma rad12 : ∏ q ∈ (12 : ℕ).primeFactors, q = 6 := by
  have : (12 : ℕ).primeFactors = {2, 3} := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]; rfl
  rw [this]; rfl

lemma rad30 : ∏ q ∈ (30 : ℕ).primeFactors, q = 30 := by
  have : (30 : ℕ).primeFactors = {2, 3, 5} := by
    rw [show (30 : ℕ) = 2 ^ 1 * 3 ^ 1 * 5 ^ 1 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_five]; rfl
  rw [this]; rfl

lemma rad72 : ∏ q ∈ (72 : ℕ).primeFactors, q = 6 := by
  have : (72 : ℕ).primeFactors = {2, 3} := by
    rw [show (72 : ℕ) = 2 ^ 3 * 3 ^ 2 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]; rfl
  rw [this]; rfl

/-- x.grp.nilpotent.frattini-subgroup.01.solution -/
theorem cyclicFrattini :
    (frattini (Multiplicative (ZMod 8)) = zpowers (Multiplicative.ofAdd (2 : ZMod 8)) ∧
      Nat.card (frattini (Multiplicative (ZMod 8))) = 4) ∧
    (frattini (Multiplicative (ZMod 12)) = zpowers (Multiplicative.ofAdd (6 : ZMod 12)) ∧
      Nat.card (frattini (Multiplicative (ZMod 12))) = 2) ∧
    (frattini (Multiplicative (ZMod 30)) = ⊥ ∧
      Nat.card (frattini (Multiplicative (ZMod 30))) = 1) ∧
    (frattini (Multiplicative (ZMod 72)) = zpowers (Multiplicative.ofAdd (6 : ZMod 72)) ∧
      Nat.card (frattini (Multiplicative (ZMod 72))) = 12) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact card_frattini_zmod 8 2 4 (by norm_num) (rad_prime_pow 2 3 Nat.prime_two (by norm_num))
      (by decide)
  · exact card_frattini_zmod 12 6 2 (by norm_num) rad12 (by decide)
  · obtain ⟨a, b⟩ := card_frattini_zmod 30 30 1 (by norm_num) rad30 (by decide)
    exact ⟨eq_bot_of_card_eq _ b, b⟩
  · exact card_frattini_zmod 72 6 12 (by norm_num) rad72 (by decide)

/-! ### Exercise 19 -/

/-- x.grp.nilpotent.finite-characterisation.19.solution -/
theorem sl2NoTwelve :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 ∧
    ∀ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)), Nat.card H ≠ 12 := by
  have c : Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  refine ⟨c, fun H hH => ?_⟩
  have i : H.index = 2 := by
    have := H.card_mul_index
    rw [hH, c] at this; omega
  have big : 12 < (Finset.univ.image fun p : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) ×
      Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) => p.1 ^ 2 * p.2 ^ 2).card := by decide +kernel
  have sub : ((Finset.univ.image fun p : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) ×
      Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) => p.1 ^ 2 * p.2 ^ 2) : Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))) ⊆
      (H : Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))) := by
    intro x hx
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
    exact H.mul_mem (sq_mem_of_index_two i _) (sq_mem_of_index_two i _)
  have := Set.ncard_le_ncard sub (Set.toFinite _)
  rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq] at this
  change _ ≤ Nat.card H at this
  omega

/-! ### Dihedral groups -/

lemma frattini_le_mk {G : Type*} [Group G] {s : Finset G} {h : IsSub s} (c : IsCoatom (mk s h))
    {x : G} (hx : x ∈ frattini G) : x ∈ s := frattini_le_coatom c hx

def isRot {n : ℕ} : DihedralGroup n → Bool
  | .r _ => true
  | .sr _ => false

def dkey {n : ℕ} (j : ZMod n) : DihedralGroup n → ZMod n
  | .r k => k
  | .sr k => k - j

def rot (n : ℕ) [NeZero n] : Finset (DihedralGroup n) :=
  Finset.univ.filter fun x => isRot x = true

def dsub (n p : ℕ) [NeZero n] (j : ZMod n) : Finset (DihedralGroup n) :=
  Finset.univ.filter fun x => (dkey j x).val % p = 0

lemma d_top {n : ℕ} [NeZero n] (H : Subgroup (DihedralGroup n)) (j : ZMod n)
    (h1 : r 1 ∈ H) (h2 : sr j ∈ H) : H = ⊤ := by
  have hr : ∀ k : ZMod n, r k ∈ H := fun k => by
    have := H.pow_mem h1 k.val
    rwa [r_one_pow, ZMod.natCast_zmod_val] at this
  rw [eq_top_iff]
  rintro (k | k) -
  · exact hr k
  · have := H.mul_mem h2 (hr (k - j))
    rwa [sr_mul_r, add_sub_cancel] at this

lemma d_rot {n p : ℕ} [NeZero n] (H : Subgroup (DihedralGroup n)) (j : ZMod n)
    (neg : ∀ k : ZMod n, (k - j).val % p ≠ 0 → (j - k).val % p ≠ 0)
    (h2 : sr j ∈ H) (no : ¬ ∀ x ∈ H, x ∈ dsub n p j) : ∃ k : ZMod n, r k ∈ H ∧ k.val % p ≠ 0 := by
  push Not at no
  obtain ⟨x, hx, nx⟩ := no
  cases x with
  | r k => exact ⟨k, hx, fun h => nx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
  | sr k =>
    refine ⟨j - k, ?_, neg k (fun h => nx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))⟩
    have := H.mul_mem hx h2
    rwa [sr_mul_sr] at this

lemma d_le_rot {n : ℕ} [NeZero n] (H : Subgroup (DihedralGroup n)) (no : ∀ j, sr j ∉ H) :
    ∀ x ∈ H, x ∈ rot n := by
  rintro (k | k) hx
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  · exact absurd hx (no k)

lemma d6_cover (H : Subgroup (DihedralGroup 6)) (ne : H ≠ ⊤) :
    (∀ x ∈ H, x ∈ rot 6) ∨ (∀ x ∈ H, x ∈ dsub 6 2 0) ∨ (∀ x ∈ H, x ∈ dsub 6 2 5) ∨
    (∀ x ∈ H, x ∈ dsub 6 3 0) ∨ (∀ x ∈ H, x ∈ dsub 6 3 5) ∨ (∀ x ∈ H, x ∈ dsub 6 3 4) := by
  by_cases h : ∃ j, sr j ∈ H
  swap
  · exact .inl (d_le_rot H (not_exists.mp h))
  obtain ⟨j, hj⟩ := h
  have two : ∀ j : ZMod 6, dsub 6 2 j = dsub 6 2 0 ∨ dsub 6 2 j = dsub 6 2 5 := by decide
  have three : ∀ j : ZMod 6, dsub 6 3 j = dsub 6 3 0 ∨ dsub 6 3 j = dsub 6 3 5 ∨
      dsub 6 3 j = dsub 6 3 4 := by decide
  have n2 : ∀ j k : ZMod 6, (k - j).val % 2 ≠ 0 → (j - k).val % 2 ≠ 0 := by decide
  have n3 : ∀ j k : ZMod 6, (k - j).val % 3 ≠ 0 → (j - k).val % 3 ≠ 0 := by decide
  by_cases a : ∀ x ∈ H, x ∈ dsub 6 2 j
  · rcases two j with e | e <;> rw [e] at a
    exacts [.inr (.inl a), .inr (.inr (.inl a))]
  by_cases b : ∀ x ∈ H, x ∈ dsub 6 3 j
  · rcases three j with e | e | e <;> rw [e] at b
    exacts [.inr (.inr (.inr (.inl b))), .inr (.inr (.inr (.inr (.inl b)))),
      .inr (.inr (.inr (.inr (.inr b))))]
  obtain ⟨k, hk, k2⟩ := d_rot H j (n2 j) hj a
  obtain ⟨l, hl, l3⟩ := d_rot H j (n3 j) hj b
  have comb : ∀ k l : ZMod 6, k.val % 2 ≠ 0 → l.val % 3 ≠ 0 →
      ∃ m n : Fin 6, (r k : DihedralGroup 6) ^ m.val * r l ^ n.val = r 1 := by decide
  obtain ⟨m, n, e⟩ := comb k l k2 l3
  exact absurd (d_top H j (e ▸ H.mul_mem (H.pow_mem hk _) (H.pow_mem hl _)) hj) ne

lemma d9_cover (H : Subgroup (DihedralGroup 9)) (ne : H ≠ ⊤) :
    (∀ x ∈ H, x ∈ rot 9) ∨ (∀ x ∈ H, x ∈ dsub 9 3 0) ∨ (∀ x ∈ H, x ∈ dsub 9 3 8) ∨
    (∀ x ∈ H, x ∈ dsub 9 3 7) := by
  by_cases h : ∃ j, sr j ∈ H
  swap
  · exact .inl (d_le_rot H (not_exists.mp h))
  obtain ⟨j, hj⟩ := h
  have three : ∀ j : ZMod 9, dsub 9 3 j = dsub 9 3 0 ∨ dsub 9 3 j = dsub 9 3 8 ∨
      dsub 9 3 j = dsub 9 3 7 := by decide
  have n3 : ∀ j k : ZMod 9, (k - j).val % 3 ≠ 0 → (j - k).val % 3 ≠ 0 := by decide
  by_cases b : ∀ x ∈ H, x ∈ dsub 9 3 j
  · rcases three j with e | e | e <;> rw [e] at b
    exacts [.inr (.inl b), .inr (.inr (.inl b)), .inr (.inr (.inr b))]
  obtain ⟨l, hl, l3⟩ := d_rot H j (n3 j) hj b
  have comb : ∀ l : ZMod 9, l.val % 3 ≠ 0 → ∃ m : Fin 9, (r l : DihedralGroup 9) ^ m.val = r 1 := by
    decide
  obtain ⟨m, e⟩ := comb l l3
  exact absurd (d_top H j (e ▸ H.pow_mem hl _) hj) ne

lemma coatom_iff_of_list {G : Type*} [Group G] (L : List (Subgroup G)) (co : ∀ M ∈ L, IsCoatom M)
    (cover : ∀ H : Subgroup G, H ≠ ⊤ → ∃ M ∈ L, H ≤ M) (H : Subgroup G) : IsCoatom H ↔ H ∈ L := by
  refine ⟨fun h => ?_, co H⟩
  obtain ⟨M, hM, le⟩ := cover H h.1
  rcases eq_or_lt_of_le le with e | lt
  · exact e ▸ hM
  · exact absurd (h.2 M lt) (co M hM).1

lemma dcoatom (n : ℕ) [NeZero n] (s : Finset (DihedralGroup n)) (S : Finset (DihedralGroup n))
    (h : IsSub s ∧ s ≠ Finset.univ ∧ (∀ g ∉ s, cl (insert g s) 4 = Finset.univ) ∧ S ⊆ s ∧
      s ⊆ cl S 12) :
    IsCoatom (closure (S : Set (DihedralGroup n))) ∧
      Nat.card (closure (S : Set (DihedralGroup n))) = s.card ∧
      ∀ x, x ∈ closure (S : Set (DihedralGroup n)) ↔ x ∈ s := by
  obtain ⟨a, b, c, d, e⟩ := h
  rw [closure_eq_mk S s a d 12 e]
  exact ⟨coatom_mk s a b 4 c, Nat.card_eq_finsetCard s, fun _ => Iff.rfl⟩

set_option maxHeartbeats 2000000 in
/-- x.grp.nilpotent.frattini-subgroup.02.solution -/
theorem dihedralMaximal :
    let A : Subgroup (DihedralGroup 6) := closure {r 1}
    let B : Subgroup (DihedralGroup 6) := closure {r 2, sr 0}
    let C : Subgroup (DihedralGroup 6) := closure {r 2, sr (-1)}
    let D : Subgroup (DihedralGroup 6) := closure {r 3, sr 0}
    let E : Subgroup (DihedralGroup 6) := closure {r 3, sr (-1)}
    let F : Subgroup (DihedralGroup 6) := closure {r 3, sr (-2)}
    let P : Subgroup (DihedralGroup 9) := closure {r 1}
    let Q : Subgroup (DihedralGroup 9) := closure {r 3, sr 0}
    let R : Subgroup (DihedralGroup 9) := closure {r 3, sr (-1)}
    let S : Subgroup (DihedralGroup 9) := closure {r 3, sr (-2)}
    ((∀ H, IsCoatom H ↔ H ∈ [A, B, C, D, E, F]) ∧ [A, B, C, D, E, F].Nodup ∧
      [A, B, C, D, E, F].map (fun M : Subgroup (DihedralGroup 6) => Nat.card M) = [6, 6, 6, 4, 4, 4] ∧
      A ⊓ B ⊓ C ⊓ D ⊓ E ⊓ F = ⊥ ∧ frattini (DihedralGroup 6) = ⊥) ∧
    (∀ x : DihedralGroup 6, x ≠ 1 →
      ∃ X : Set (DihedralGroup 6), closure (insert x X) = ⊤ ∧ closure X ≠ ⊤) ∧
    ((∀ H, IsCoatom H ↔ H ∈ [P, Q, R, S]) ∧ [P, Q, R, S].Nodup ∧
      [P, Q, R, S].map (fun M : Subgroup (DihedralGroup 9) => Nat.card M) = [9, 6, 6, 6] ∧
      P ⊓ Q ⊓ R ⊓ S = closure {r 3} ∧ frattini (DihedralGroup 9) = closure {r 3}) ∧
    ∀ X : Set (DihedralGroup 9), closure (insert (r 3) X) = ⊤ → closure X = ⊤ := by
  intro A B C D E F P Q R S
  have hA := dcoatom 6 (rot 6) {r 1} (by decide +kernel)
  have hB := dcoatom 6 (dsub 6 2 0) {r 2, sr 0} (by decide +kernel)
  have hC := dcoatom 6 (dsub 6 2 5) {r 2, sr (-1)} (by decide +kernel)
  have hD := dcoatom 6 (dsub 6 3 0) {r 3, sr 0} (by decide +kernel)
  have hE := dcoatom 6 (dsub 6 3 5) {r 3, sr (-1)} (by decide +kernel)
  have hF := dcoatom 6 (dsub 6 3 4) {r 3, sr (-2)} (by decide +kernel)
  have hP := dcoatom 9 (rot 9) {r 1} (by decide +kernel)
  have hQ := dcoatom 9 (dsub 9 3 0) {r 3, sr 0} (by decide +kernel)
  have hR := dcoatom 9 (dsub 9 3 8) {r 3, sr (-1)} (by decide +kernel)
  have hS := dcoatom 9 (dsub 9 3 7) {r 3, sr (-2)} (by decide +kernel)
  simp only [Finset.coe_insert, Finset.coe_singleton] at hA hB hC hD hE hF hP hQ hR hS
  change IsCoatom A ∧ Nat.card A = _ ∧ ∀ x, x ∈ A ↔ _ at hA
  change IsCoatom B ∧ Nat.card B = _ ∧ ∀ x, x ∈ B ↔ _ at hB
  change IsCoatom C ∧ Nat.card C = _ ∧ ∀ x, x ∈ C ↔ _ at hC
  change IsCoatom D ∧ Nat.card D = _ ∧ ∀ x, x ∈ D ↔ _ at hD
  change IsCoatom E ∧ Nat.card E = _ ∧ ∀ x, x ∈ E ↔ _ at hE
  change IsCoatom F ∧ Nat.card F = _ ∧ ∀ x, x ∈ F ↔ _ at hF
  change IsCoatom P ∧ Nat.card P = _ ∧ ∀ x, x ∈ P ↔ _ at hP
  change IsCoatom Q ∧ Nat.card Q = _ ∧ ∀ x, x ∈ Q ↔ _ at hQ
  change IsCoatom R ∧ Nat.card R = _ ∧ ∀ x, x ∈ R ↔ _ at hR
  change IsCoatom S ∧ Nat.card S = _ ∧ ∀ x, x ∈ S ↔ _ at hS
  have co6 : ∀ M ∈ [A, B, C, D, E, F], IsCoatom M := by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨hA.1, hB.1, hC.1, hD.1, hE.1, hF.1⟩
  have co9 : ∀ M ∈ [P, Q, R, S], IsCoatom M := by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨hP.1, hQ.1, hR.1, hS.1⟩
  have cov6 : ∀ H : Subgroup (DihedralGroup 6), H ≠ ⊤ → ∃ M ∈ [A, B, C, D, E, F], H ≤ M := by
    intro H ne
    rcases d6_cover H ne with h | h | h | h | h | h
    exacts [⟨A, by simp, fun x hx => (hA.2.2 x).mpr (h x hx)⟩,
      ⟨B, by simp, fun x hx => (hB.2.2 x).mpr (h x hx)⟩,
      ⟨C, by simp, fun x hx => (hC.2.2 x).mpr (h x hx)⟩,
      ⟨D, by simp, fun x hx => (hD.2.2 x).mpr (h x hx)⟩,
      ⟨E, by simp, fun x hx => (hE.2.2 x).mpr (h x hx)⟩,
      ⟨F, by simp, fun x hx => (hF.2.2 x).mpr (h x hx)⟩]
  have cov9 : ∀ H : Subgroup (DihedralGroup 9), H ≠ ⊤ → ∃ M ∈ [P, Q, R, S], H ≤ M := by
    intro H ne
    rcases d9_cover H ne with h | h | h | h
    exacts [⟨P, by simp, fun x hx => (hP.2.2 x).mpr (h x hx)⟩,
      ⟨Q, by simp, fun x hx => (hQ.2.2 x).mpr (h x hx)⟩,
      ⟨R, by simp, fun x hx => (hR.2.2 x).mpr (h x hx)⟩,
      ⟨S, by simp, fun x hx => (hS.2.2 x).mpr (h x hx)⟩]
  have nd : ∀ {G : Type} [Group G] [DecidableEq G] (l : List (Subgroup G)) (t : List (Finset G)),
      List.Forall₂ (fun M s => ∀ x, x ∈ M ↔ x ∈ s) l t → t.Nodup → l.Nodup := by
    intro G _ _ l t h nt
    have key : l.map (fun M : Subgroup G => (M : Set G)) = t.map (fun s : Finset G => (s : Set G)) := by
      clear nt
      induction h with
      | nil => rfl
      | cons h _ ih =>
        simp only [List.map_cons, ih, List.cons.injEq, and_true]
        exact Set.ext h
    exact List.Nodup.of_map (fun M : Subgroup G => (M : Set G))
      (key ▸ nt.map Finset.coe_injective)
  have i6 : A ⊓ B ⊓ C ⊓ D ⊓ E ⊓ F = ⊥ := by
    have d : ∀ x : DihedralGroup 6, x ∈ rot 6 → x ∈ dsub 6 2 0 → x ∈ dsub 6 2 5 →
        x ∈ dsub 6 3 0 → x ∈ dsub 6 3 5 → x ∈ dsub 6 3 4 → x = 1 := by decide
    rw [eq_bot_iff]
    intro x hx
    simp only [mem_inf] at hx
    obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d'⟩, e⟩, f⟩ := hx
    exact mem_bot.mpr (d x ((hA.2.2 x).mp a) ((hB.2.2 x).mp b) ((hC.2.2 x).mp c)
      ((hD.2.2 x).mp d') ((hE.2.2 x).mp e) ((hF.2.2 x).mp f))
  have f6 : frattini (DihedralGroup 6) = ⊥ := by
    rw [eq_bot_iff, ← i6]
    intro x hx
    simp only [mem_inf]
    exact ⟨⟨⟨⟨⟨frattini_le_coatom hA.1 hx, frattini_le_coatom hB.1 hx⟩,
      frattini_le_coatom hC.1 hx⟩, frattini_le_coatom hD.1 hx⟩, frattini_le_coatom hE.1 hx⟩,
      frattini_le_coatom hF.1 hx⟩
  have low : closure {(r 3 : DihedralGroup 9)} ≤ frattini (DihedralGroup 9) := by
    rw [closure_le, Set.singleton_subset_iff, SetLike.mem_coe, frattini, Order.radical, mem_iInf]
    intro M
    rw [mem_iInf]
    intro hM
    have := (coatom_iff_of_list _ co9 cov9 M).mp hM
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl
    exacts [(hP.2.2 _).mpr (by decide), (hQ.2.2 _).mpr (by decide),
      (hR.2.2 _).mpr (by decide), (hS.2.2 _).mpr (by decide)]
  have i9 : P ⊓ Q ⊓ R ⊓ S = closure {r 3} := by
    apply le_antisymm
    · have d : ∀ x : DihedralGroup 9, x ∈ rot 9 → x ∈ dsub 9 3 0 → x ∈ dsub 9 3 8 →
          x ∈ dsub 9 3 7 → ∃ m : Fin 3, (r 3) ^ m.val = x := by decide
      intro x hx
      simp only [mem_inf] at hx
      obtain ⟨⟨⟨a, b⟩, c⟩, d'⟩ := hx
      obtain ⟨m, rfl⟩ := d x ((hP.2.2 x).mp a) ((hQ.2.2 x).mp b) ((hR.2.2 x).mp c)
        ((hS.2.2 x).mp d')
      exact pow_mem (subset_closure rfl) _
    · rw [closure_le, Set.singleton_subset_iff]
      simp only [coe_inf, Set.mem_inter_iff, SetLike.mem_coe]
      exact ⟨⟨⟨(hP.2.2 _).mpr (by decide), (hQ.2.2 _).mpr (by decide)⟩,
        (hR.2.2 _).mpr (by decide)⟩, (hS.2.2 _).mpr (by decide)⟩
  have f9 : frattini (DihedralGroup 9) = closure {r 3} := by
    refine le_antisymm ?_ low
    rw [← i9]
    intro x hx
    simp only [mem_inf]
    exact ⟨⟨⟨frattini_le_coatom hP.1 hx, frattini_le_coatom hQ.1 hx⟩,
      frattini_le_coatom hR.1 hx⟩, frattini_le_coatom hS.1 hx⟩
  refine ⟨⟨coatom_iff_of_list _ co6 cov6, ?_, ?_, i6, f6⟩, ?_,
    ⟨coatom_iff_of_list _ co9 cov9, ?_, ?_, i9, f9⟩, ?_⟩
  · exact nd _ [rot 6, dsub 6 2 0, dsub 6 2 5, dsub 6 3 0, dsub 6 3 5, dsub 6 3 4]
      (.cons hA.2.2 (.cons hB.2.2 (.cons hC.2.2 (.cons hD.2.2 (.cons hE.2.2 (.cons hF.2.2 .nil))))))
      (by decide)
  · simp only [List.map_cons, List.map_nil, hA.2.1, hB.2.1, hC.2.1, hD.2.1, hE.2.1, hF.2.1]
    decide
  · intro x hx
    have d : ∀ x : DihedralGroup 6, x ≠ 1 → ∃ X ∈ [({r 2, sr 0} : Finset (DihedralGroup 6)),
        {r 3, sr 0}, {r 1}], cl (insert x X) 8 = Finset.univ ∧
        ∃ s ∈ [dsub 6 2 0, dsub 6 3 0, rot 6], X ⊆ s := by decide +kernel
    obtain ⟨X, -, gen, s, hs, sub⟩ := d x hx
    refine ⟨X, top_of_cl (insert x X) _ (fun y hy => subset_closure ?_) 8 gen, fun e => ?_⟩
    · simpa using hy
    · have : ∃ M ∈ [A, B, C, D, E, F], (∀ y, y ∈ M ↔ y ∈ s) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl
        exacts [⟨B, by simp, hB.2.2⟩, ⟨D, by simp, hD.2.2⟩, ⟨A, by simp, hA.2.2⟩]
      obtain ⟨M, hM, mem⟩ := this
      have : closure (X : Set (DihedralGroup 6)) ≤ M := by
        rw [closure_le]; exact fun y hy => (mem y).mpr (sub hy)
      rw [e, top_le_iff] at this
      exact (co6 M hM).1 this
  · exact nd _ [rot 9, dsub 9 3 0, dsub 9 3 8, dsub 9 3 7]
      (.cons hP.2.2 (.cons hQ.2.2 (.cons hR.2.2 (.cons hS.2.2 .nil)))) (by decide)
  · simp only [List.map_cons, List.map_nil, hP.2.1, hQ.2.1, hR.2.1, hS.2.1]
    decide
  · intro X h
    apply frattini_nongenerating
    rw [eq_top_iff, ← h, closure_le, Set.insert_subset_iff]
    exact ⟨Subgroup.mem_sup_right (low (subset_closure rfl)),
      fun y hy => Subgroup.mem_sup_left (subset_closure hy)⟩

/-! ### Frattini subgroups of small groups -/

lemma frattini_bot_of_two_transitive (G : Type*) [Group G] {n : ℕ} [Nontrivial (Fin n)]
    [MulAction G (Fin n)] [MulAction.IsPretransitive G (Fin n)]
    (two : MulAction.IsMultiplyPretransitive G (Fin n) 2)
    (triv : ∀ x : G, (∀ i : Fin n, x • i = i) → x = 1) : frattini G = ⊥ := by
  have := MulAction.isPreprimitive_of_is_two_pretransitive two
  rw [eq_bot_iff]
  intro x hx
  exact mem_bot.mpr (triv x fun i => frattini_le_coatom
    (MulAction.IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive (G := G) i) hx)

lemma frattini_S3 : frattini (Equiv.Perm (Fin 3)) = ⊥ :=
  frattini_bot_of_two_transitive _ (n := 3) (Equiv.Perm.isMultiplyPretransitive (Fin 3) 2)
    (fun _ h => Equiv.ext h)

lemma frattini_S4 : frattini (Equiv.Perm (Fin 4)) = ⊥ :=
  frattini_bot_of_two_transitive _ (n := 4) (Equiv.Perm.isMultiplyPretransitive (Fin 4) 2)
    (fun _ h => Equiv.ext h)

lemma frattini_A4 : frattini (alternatingGroup (Fin 4)) = ⊥ := by
  have two : MulAction.IsMultiplyPretransitive (alternatingGroup (Fin 4)) (Fin 4) 2 := by
    have := alternatingGroup.isMultiplyPretransitive (Fin 4)
    simpa using this
  have : MulAction.IsPretransitive (alternatingGroup (Fin 4)) (Fin 4) :=
    alternatingGroup.isPretransitive_of_three_le_card (Fin 4) (by simp)
  exact frattini_bot_of_two_transitive _ two (fun _ h => Subtype.ext (Equiv.ext h))

lemma frattini_D4 : frattini (DihedralGroup 4) = zpowers (r 2) ∧
    Nat.card (frattini (DihedralGroup 4)) = 2 := by
  have e : frattini (DihedralGroup 4) = zpowers (r 2) := by
    apply le_antisymm
    · intro x hx
      have hA := dcoatom 4 (rot 4) {r 1} (by decide +kernel)
      have hB := dcoatom 4 (dsub 4 2 0) {r 2, sr 0} (by decide +kernel)
      have d : ∀ x : DihedralGroup 4, x ∈ rot 4 → x ∈ dsub 4 2 0 → ∃ m : Fin 2, (r 2) ^ m.val = x := by
        decide
      obtain ⟨m, rfl⟩ := d x ((hA.2.2 x).mp (frattini_le_coatom hA.1 hx))
        ((hB.2.2 x).mp (frattini_le_coatom hB.1 hx))
      exact pow_mem (mem_zpowers _) _
    · rw [zpowers_le]
      have h2 : (r 1 : DihedralGroup 4) ^ 2 = r 2 := by decide
      rw [← h2]
      refine central_pow_mem_frattini _ 2 ?_ (by decide)
      rw [mem_center_iff]
      decide
  refine ⟨e, ?_⟩
  rw [e, Nat.card_zpowers, orderOf_eq_prime (p := 2) (by decide) (by decide)]

lemma frattini_C4 : frattini (Multiplicative (ZMod 4)) = zpowers (Multiplicative.ofAdd 2) ∧
    Nat.card (frattini (Multiplicative (ZMod 4))) = 2 :=
  card_frattini_zmod 4 2 2 (by norm_num) (rad_prime_pow 2 2 Nat.prime_two (by norm_num)) (by decide)

lemma frattini_C_prime (p : ℕ) (hp : p.Prime) : frattini (Multiplicative (ZMod p)) = ⊥ := by
  rw [frattini_zmod p hp.ne_zero]
  have := rad_prime_pow p 1 hp one_ne_zero
  rw [pow_one] at this
  rw [this, ZMod.natCast_self, ofAdd_zero, zpowers_one_eq_bot]

lemma card_prod_sub {G H : Type*} [Group G] [Group H] (A : Subgroup G) (B : Subgroup H) :
    Nat.card (A.prod B) = Nat.card A * Nat.card B := by
  rw [Nat.card_congr (A.prodEquiv B).toEquiv, Nat.card_prod]

/-- x.grp.nilpotent.frattini-subgroup.03.solution -/
theorem productFrattini :
    let c : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
    orderOf c = 4 ∧
    (frattini (alternatingGroup (Fin 4) × Multiplicative (ZMod 4)) =
        (⊥ : Subgroup (alternatingGroup (Fin 4))).prod (zpowers (c ^ 2)) ∧
      Nat.card (frattini (alternatingGroup (Fin 4) × Multiplicative (ZMod 4))) = 2) ∧
    (frattini (Multiplicative (ZMod 4) × Equiv.Perm (Fin 3)) =
        (zpowers (c ^ 2)).prod (⊥ : Subgroup (Equiv.Perm (Fin 3))) ∧
      Nat.card (frattini (Multiplicative (ZMod 4) × Equiv.Perm (Fin 3))) = 2) ∧
    frattini (Multiplicative (ZMod 2) × Equiv.Perm (Fin 3)) = ⊥ ∧
    (frattini (DihedralGroup 4 × Multiplicative (ZMod 3)) =
        (zpowers (r 2 : DihedralGroup 4)).prod (⊥ : Subgroup (Multiplicative (ZMod 3))) ∧
      Nat.card (frattini (DihedralGroup 4 × Multiplicative (ZMod 3))) = 2) := by
  intro c
  have hc : c ^ 2 = Multiplicative.ofAdd (2 : ZMod 4) := by decide
  have o : orderOf c = 4 := by
    rw [show c = Multiplicative.ofAdd 1 from rfl, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have z : Nat.card (zpowers (c ^ 2)) = 2 := by
    rw [hc, ← frattini_C4.1]; exact frattini_C4.2
  have d : Nat.card (zpowers (r 2 : DihedralGroup 4)) = 2 := by
    rw [← frattini_D4.1]; exact frattini_D4.2
  have e1 : frattini (alternatingGroup (Fin 4) × Multiplicative (ZMod 4)) =
      (⊥ : Subgroup (alternatingGroup (Fin 4))).prod (zpowers (c ^ 2)) := by
    rw [Arche.Lessons.Nilpotent.FrattiniOfProduct.frattini_prod, frattini_A4, frattini_C4.1, hc]
  have e2 : frattini (Multiplicative (ZMod 4) × Equiv.Perm (Fin 3)) =
      (zpowers (c ^ 2)).prod (⊥ : Subgroup (Equiv.Perm (Fin 3))) := by
    rw [Arche.Lessons.Nilpotent.FrattiniOfProduct.frattini_prod, frattini_S3, frattini_C4.1, hc]
  have e4 : frattini (DihedralGroup 4 × Multiplicative (ZMod 3)) =
      (zpowers (r 2 : DihedralGroup 4)).prod (⊥ : Subgroup (Multiplicative (ZMod 3))) := by
    rw [Arche.Lessons.Nilpotent.FrattiniOfProduct.frattini_prod, frattini_D4.1, frattini_C_prime 3 Nat.prime_three]
  refine ⟨o, ⟨e1, ?_⟩, ⟨e2, ?_⟩, ?_, ⟨e4, ?_⟩⟩
  · rw [e1, card_prod_sub, card_bot, z]
  · rw [e2, card_prod_sub, card_bot, z]
  · rw [Arche.Lessons.Nilpotent.FrattiniOfProduct.frattini_prod, frattini_S3, frattini_C_prime 2 Nat.prime_two, bot_prod_bot]
  · rw [e4, card_prod_sub, card_bot, d]

/-! ### Exercise 5 -/

def fD4 : DihedralGroup 4 →* Equiv.Perm (Fin 4) :=
  MonoidHom.mk' (fun x => match x with
    | .r k => finRotate 4 ^ k.val
    | .sr k => Equiv.swap 0 2 * finRotate 4 ^ k.val) (by decide +kernel)

/-- x.grp.nilpotent.frattini-subgroup.05.solution -/
theorem trueOrFalse :
    (∀ (G : Type*) [Group G] [Finite G], (frattini G).Normal ∧
      (∀ K : Subgroup G, K ⊔ frattini G = ⊤ → K = ⊤) ∧
      ∀ N : Subgroup G, N.Normal → (∀ K : Subgroup G, N ⊔ K = ⊤ → K = ⊤) → N ≤ frattini G) ∧
    (Nat.card (frattini (Multiplicative (ZMod 8))) = 4 ∧
      Nat.card (frattini (frattini (Multiplicative (ZMod 8)))) = 2) ∧
    (frattini (Equiv.Perm (Fin 4)) = ⊥ ∧
      (let H : Subgroup (Equiv.Perm (Fin 4)) := closure {finRotate 4, Equiv.swap 0 2};
        Nonempty (DihedralGroup 4 ≃* H) ∧ Nat.card (frattini H) = 2) ∧
      (let K : Subgroup (Equiv.Perm (Fin 4)) := closure {finRotate 4};
        Nat.card K = 4 ∧ frattini K ≠ ⊥)) ∧
    ∀ (G : Type*) [Group G] [Finite G], frattini G = ⊥ →
      ∀ N : Subgroup G, N.Normal → frattini N = ⊥ := by
  refine ⟨fun G _ _ => ⟨inferInstance, fun K h => frattini_nongenerating h, ?_⟩, ?_, ?_, ?_⟩
  · intro N _ h
    rw [frattini, Order.radical]
    refine le_iInf fun M => le_iInf fun hM => ?_
    by_contra c
    have : N ⊔ M = ⊤ := by
      rw [sup_comm]
      exact hM.2 _ (lt_of_le_of_ne le_sup_left fun e => c (e ▸ le_sup_right))
    exact hM.1 (h M this)
  · have c8 := (cyclicFrattini.1).2
    have : IsCyclic (frattini (Multiplicative (ZMod 8))) := inferInstance
    have e : frattini (Multiplicative (ZMod 8)) ≃* Multiplicative (ZMod 4) :=
      mulEquivOfCyclicCardEq (by rw [c8, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
    exact ⟨c8, (frattini_card_equiv e).trans frattini_C4.2⟩
  · refine ⟨frattini_S4, ?_, ?_⟩
    · intro H
      have inj : Function.Injective fD4 := by
        rw [injective_iff_map_eq_one]; decide +kernel
      have gen : closure {(r 1 : DihedralGroup 4), sr 0} = ⊤ :=
        d_top _ 0 (subset_closure (by simp)) (subset_closure (by simp))
      have rng : fD4.range = H := by
        rw [MonoidHom.range_eq_map, ← gen, MonoidHom.map_closure, Set.image_pair]
        have a : fD4 (r 1) = finRotate 4 := by decide
        have b : fD4 (sr 0) = Equiv.swap 0 2 := by decide
        rw [a, b]
      let e : DihedralGroup 4 ≃* H := (MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr rng)
      exact ⟨⟨e⟩, (frattini_card_equiv e).symm.trans frattini_D4.2⟩
    · intro K
      have o : orderOf (finRotate 4) = 4 :=
        (orderOf_eq_iff (by norm_num)).mpr ⟨by decide, fun m hm hm0 => by
          interval_cases m <;> decide⟩
      have cK : Nat.card K = 4 := by
        have : K = zpowers (finRotate 4) := (zpowers_eq_closure _).symm
        rw [this, Nat.card_zpowers, o]
      refine ⟨cK, fun h => ?_⟩
      have : IsCyclic K := by
        have : K = zpowers (finRotate 4) := (zpowers_eq_closure _).symm
        rw [this]; infer_instance
      have e : K ≃* Multiplicative (ZMod 4) :=
        mulEquivOfCyclicCardEq (by rw [cK, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
      have := (frattini_card_equiv e).trans frattini_C4.2
      rw [h, card_bot] at this
      exact absurd this (by norm_num)
  · intro G _ _ h N _
    have := Arche.Lessons.Nilpotent.FrattiniOfNormalSubgroups.frattini_normal_le N
    rw [h, le_bot_iff, map_eq_bot_iff_of_injective _ N.subtype_injective] at this
    exact this

/-! ### Exercise 6 -/

def qa : QuaternionGroup 2 → Bool
  | .a _ => true
  | .xa _ => false

def qk : QuaternionGroup 2 → ZMod (2 * 2)
  | .a k => k
  | .xa k => k

def a4P (i : Option (Fin 4)) (g : alternatingGroup (Fin 4)) : Prop :=
  match i with
  | none => g * g = 1
  | some i => g.1 i = i

instance (i : Option (Fin 4)) (g : alternatingGroup (Fin 4)) : Decidable (a4P i g) := by
  cases i <;> unfold a4P <;> infer_instance

def A4bad (x y : alternatingGroup (Fin 4)) : Prop := ∃ i, a4P i x ∧ a4P i y

instance (x y : alternatingGroup (Fin 4)) : Decidable (A4bad x y) := by
  unfold A4bad; infer_instance

lemma isSub_filter {G : Type*} [Group G] [Fintype G] [DecidableEq G] (P : G → Prop) [DecidablePred P]
    (h1 : P 1) (hm : ∀ a b, P a → P b → P (a * b)) (hi : ∀ a, P a → P a⁻¹) (ne : ∃ g, ¬ P g) :
    IsSub (Finset.univ.filter P) ∧ Finset.univ.filter P ≠ Finset.univ := by
  refine ⟨⟨by simpa using h1, fun a ha b hb => ?_, fun a ha => ?_⟩, fun e => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢; exact hm a b ha hb
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact hi a ha
  · obtain ⟨g, hg⟩ := ne
    have : g ∈ Finset.univ.filter P := by rw [e]; exact Finset.mem_univ g
    exact hg (Finset.mem_filter.mp this).2

def a4List : List (Finset (alternatingGroup (Fin 4))) :=
  [none, some 0, some 1, some 2, some 3].map fun i => Finset.univ.filter (a4P i)

lemma a4_mem (i : Option (Fin 4)) : i ∈ [none, some 0, some 1, some 2, some (3 : Fin 4)] := by
  revert i; decide

lemma a4_bad (x y : alternatingGroup (Fin 4)) : (∃ s ∈ a4List, x ∈ s ∧ y ∈ s) ↔ A4bad x y := by
  constructor
  · rintro ⟨s, hs, hx, hy⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
    exact ⟨i, (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2⟩
  · rintro ⟨i, hx, hy⟩
    exact ⟨_, List.mem_map.mpr ⟨i, a4_mem i, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩

lemma a4_each : ∀ i : Option (Fin 4), a4P i 1 ∧ (∀ a b, a4P i a → a4P i b → a4P i (a * b)) ∧
    (∀ a, a4P i a → a4P i a⁻¹) ∧ ∃ g, ¬ a4P i g := by decide +kernel

lemma a4_proper : ∀ s ∈ a4List, IsSub s ∧ s ≠ Finset.univ := by
  intro s hs
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
  obtain ⟨a, b, c, d⟩ := a4_each i
  exact isSub_filter _ a b c d

lemma a4_cover' : ∀ x y : alternatingGroup (Fin 4), A4bad x y ∨ cl {x, y} 4 = Finset.univ := by
  decide +kernel

lemma a4_cover (x y : alternatingGroup (Fin 4)) :
    (∃ s ∈ a4List, x ∈ s ∧ y ∈ s) ∨ cl {x, y} 4 = Finset.univ :=
  (a4_cover' x y).imp_left (a4_bad x y).mpr

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

/-- The four lines of `F_3^2`. -/
def vec : Fin 4 → (Fin 2 → ZMod 3) := ![![1, 0], ![0, 1], ![1, 1], ![1, 2]]

def onLine (g : SL) (v w : Fin 2 → ZMod 3) : Prop := g.1.mulVec v = w ∨ g.1.mulVec v = -w

instance (g : SL) (v w : Fin 2 → ZMod 3) : Decidable (onLine g v w) := by
  unfold onLine; infer_instance

def act (g : SL) (i : Fin 4) : Fin 4 :=
  if onLine g (vec i) (vec 0) then 0 else if onLine g (vec i) (vec 1) then 1
  else if onLine g (vec i) (vec 2) then 2 else 3

lemma act_inv : ∀ (g : SL) (i : Fin 4), act g⁻¹ (act g i) = i ∧ act g (act g⁻¹ i) = i := by
  decide +kernel

def perm (g : SL) : Equiv.Perm (Fin 4) :=
  ⟨act g, act g⁻¹, fun i => (act_inv g i).1, fun i => (act_inv g i).2⟩

lemma perm_even : ∀ g : SL, Equiv.Perm.sign (perm g) = 1 := by decide +kernel

lemma act_mul : ∀ (g h : SL) (i : Fin 4), act (g * h) i = act g (act h i) := by decide +kernel

def φ : SL →* alternatingGroup (Fin 4) :=
  MonoidHom.mk' (fun g => ⟨perm g, Equiv.Perm.mem_alternatingGroup.mpr (perm_even g)⟩)
    fun g h => Subtype.ext (Equiv.ext (act_mul g h))

def w : SL := ⟨!![0, -1; 1, 0], by decide⟩

lemma ker_le : φ.ker ≤ frattini SL := by
  have z : w ^ 2 ∈ frattini SL := by
    refine central_pow_mem_frattini w 2 ?_ (by decide +kernel)
    have c : ∀ g : SL, g * w ^ 2 = w ^ 2 * g := by decide +kernel
    exact mem_center_iff.mpr c
  have k : ∀ g : SL, (∀ i, act g i = i) → g = 1 ∨ g = w ^ 2 := by decide +kernel
  intro g hg
  have : ∀ i, act g i = i := fun i =>
    congrArg (fun σ : alternatingGroup (Fin 4) => σ.1 i) (MonoidHom.mem_ker.mp hg)
  rcases k g this with rfl | rfl
  exacts [one_mem _, z]

def slP (i : Option (Fin 4)) (g : SL) : Prop :=
  match i with
  | none => g ^ 4 = 1
  | some i => onLine g (vec i) (vec i)

instance (i : Option (Fin 4)) (g : SL) : Decidable (slP i g) := by
  cases i <;> unfold slP <;> infer_instance

def SLbad (x y : SL) : Prop := ∃ i, slP i x ∧ slP i y

instance (x y : SL) : Decidable (SLbad x y) := by
  unfold SLbad; infer_instance

lemma sl_each : ∀ i : Option (Fin 4), slP i 1 ∧ (∀ a b, slP i a → slP i b → slP i (a * b)) ∧
    (∀ a, slP i a → slP i a⁻¹) ∧ ∃ g, ¬ slP i g := by decide +kernel

lemma sl_cover : ∀ x y : SL, SLbad x y ∨ ¬ A4bad (φ x) (φ y) := by decide +kernel

lemma sl_count : (Finset.univ.filter fun p : SL × SL => ¬ SLbad p.1 p.2).card = 384 := by
  decide +kernel

lemma sl2_pairs : Nat.card {p : SL × SL // Subgroup.closure ({p.1, p.2} : Set SL) = ⊤} = 384 := by
  have iff : ∀ p : SL × SL, Subgroup.closure ({p.1, p.2} : Set SL) = ⊤ ↔ ¬ SLbad p.1 p.2 := by
    rintro ⟨x, y⟩
    constructor
    · rintro e ⟨i, hx, hy⟩
      obtain ⟨a, b, c, d⟩ := sl_each i
      have proper := isSub_filter _ a b c d
      have : Subgroup.closure ({x, y} : Set SL) ≤ mk _ proper.1 := by
        rw [closure_le]
        rintro z (rfl | rfl)
        exacts [Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩]
      rw [e] at this
      exact proper.2 (Finset.eq_univ_iff_forall.mpr fun z => this (mem_top z))
    · intro n
      have top := (pair_iff a4List a4_proper 4 a4_cover (φ x) (φ y)).mpr
        (fun h => ((sl_cover x y).resolve_left n) ((a4_bad _ _).mp h))
      apply frattini_nongenerating
      rw [eq_top_iff]
      intro g _
      have : φ g ∈ (Subgroup.closure ({x, y} : Set SL)).map φ := by
        rw [MonoidHom.map_closure, Set.image_pair, top]; trivial
      obtain ⟨h, hh, e⟩ := this
      have k : h⁻¹ * g ∈ frattini SL := ker_le (by
        rw [MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel])
      have := Subgroup.mul_mem _ (Subgroup.mem_sup_left (T := frattini SL) hh)
        (Subgroup.mem_sup_right (S := Subgroup.closure ({x, y} : Set SL)) k)
      rwa [mul_inv_cancel_left] at this
  have e : {p : SL × SL // Subgroup.closure ({p.1, p.2} : Set SL) = ⊤} ≃
      {p : SL × SL // ¬ SLbad p.1 p.2} := Equiv.subtypeEquivRight iff
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact sl_count

set_option maxHeartbeats 1000000 in
/-- x.grp.nilpotent.frattini-subgroup.06.solution -/
theorem generatingPairs :
    Nat.card {p : alternatingGroup (Fin 4) × alternatingGroup (Fin 4) //
      Subgroup.closure ({p.1, p.2} : Set (alternatingGroup (Fin 4))) = ⊤} = 96 ∧
    Nat.card {p : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) ×
      Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) //
      Subgroup.closure ({p.1, p.2} : Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))) = ⊤} = 384 ∧
    Nat.card {p : DihedralGroup 4 × DihedralGroup 4 //
      Subgroup.closure ({p.1, p.2} : Set (DihedralGroup 4)) = ⊤} = 24 ∧
    Nat.card {p : QuaternionGroup 2 × QuaternionGroup 2 //
      Subgroup.closure ({p.1, p.2} : Set (QuaternionGroup 2)) = ⊤} = 24 ∧
    let G := Multiplicative (ZMod 4) × Multiplicative (ZMod 2)
    Nat.card {p : G × G // Subgroup.closure ({p.1, p.2} : Set G) = ⊤} = 24 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine pair_count a4List a4_proper 4 96 a4_cover ?_
    rw [Finset.filter_congr fun p _ => not_congr (a4_bad p.1 p.2)]
    decide +kernel
  · exact sl2_pairs
  · exact pair_count [rot 4, dsub 4 2 0, dsub 4 2 1] (by decide +kernel) 4 24 (by decide +kernel)
      (by decide +kernel)
  · exact pair_count (G := QuaternionGroup 2)
      [Finset.univ.filter (fun x => qa x = true),
       Finset.univ.filter (fun x => (qk x).val % 2 = 0),
       Finset.univ.filter (fun x => ((qk x).val + if qa x then 0 else 1) % 2 = 0)]
      (by decide +kernel) 4 24 (by decide +kernel) (by decide +kernel)
  · intro G
    exact pair_count (G := G)
      [Finset.univ.filter (fun x => x.2 = 1),
       Finset.univ.filter (fun x => (Multiplicative.toAdd x.1).val % 2 = 0),
       Finset.univ.filter (fun x => ((Multiplicative.toAdd x.1).val +
          (Multiplicative.toAdd x.2).val) % 2 = 0)]
      (by decide +kernel) 4 24 (by decide +kernel) (by decide +kernel)

/-! ### Exercise 18: nilpotent groups of small order -/

open Arche.Lessons.Astra.PgroupsOrderPCubed1 Arche.Lessons.PGroups

universe u

abbrev C (n : ℕ) : Type := Multiplicative (ZMod n)

lemma card_C (n : ℕ) : Nat.card (C n) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- `A` lists the groups of order `m` up to isomorphism, each exactly once. -/
structure Classif (m : ℕ) {ι : Type} (A : ι → GrpCat.{0}) : Prop where
  card : ∀ i, Nat.card (A i) = m
  sep : ∀ i j, Nonempty (A i ≃* A j) → i = j
  comp : ∀ (G : Type u) [Group G], Nat.card G = m → ∃ i, Nonempty (G ≃* A i)

/-- `A` lists the nilpotent groups of order `n` up to isomorphism, each exactly once. -/
structure NilClassif (n : ℕ) {ι : Type} (A : ι → GrpCat.{0}) : Prop where
  card : ∀ i, Nat.card (A i) = n
  nil : ∀ i, Group.IsNilpotent (A i)
  sep : ∀ i j, Nonempty (A i ≃* A j) → i = j
  comp : ∀ (G : Type u) [Group G] [Group.IsNilpotent G], Nat.card G = n → ∃ i, Nonempty (G ≃* A i)

lemma sylow_normal_card {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G] (p : ℕ)
    [Fact p.Prime] (a : ℕ) (m : ℕ) (co : p.Coprime m) (hm : m ≠ 0) (h : Nat.card G = p ^ a * m) :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = p ^ a := by
  have pp : p.Prime := Fact.out
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have n : P.toSubgroup.Normal := by
    have := (Group.isNilpotent_of_finite_tfae (G := G)).out 1 4
    exact this.mp inferInstance p inferInstance P
  refine ⟨P, n, ?_⟩
  rw [P.card_eq_multiplicity, h]
  congr 1
  rw [Nat.factorization_mul (pow_ne_zero _ pp.ne_zero) hm, add_apply,
    pp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd ((Nat.Prime.coprime_iff_not_dvd pp).mp co), add_zero]

lemma product_classif (p a r b : ℕ) [Fact p.Prime] [Fact r.Prime] (ne : p ≠ r)
    {ι κ : Type} {A : ι → GrpCat.{0}} {B : κ → GrpCat.{0}}
    (hA : Classif.{u} (p ^ a) A) (hB : Classif.{u} (r ^ b) B) :
    NilClassif.{u} (p ^ a * r ^ b) (fun x : ι × κ => GrpCat.of (A x.1 × B x.2)) := by
  have pp : p.Prime := Fact.out
  have rp : r.Prime := Fact.out
  have co : (p ^ a).Coprime (r ^ b) := Nat.Coprime.pow a b ((Nat.coprime_primes pp rp).mpr ne)
  have fa : ∀ i, Finite (A i) := fun i =>
    Nat.finite_of_card_ne_zero (by rw [hA.card i]; exact pow_ne_zero _ pp.ne_zero)
  have fb : ∀ j, Finite (B j) := fun j =>
    Nat.finite_of_card_ne_zero (by rw [hB.card j]; exact pow_ne_zero _ rp.ne_zero)
  refine ⟨fun x => ?_, fun x => ?_, fun x y ⟨e⟩ => ?_, fun G _ _ h => ?_⟩
  · change Nat.card (A x.1 × B x.2) = _
    rw [Nat.card_prod, hA.card, hB.card]
  · change Group.IsNilpotent (A x.1 × B x.2)
    have := fa x.1
    have := fb x.2
    have : Group.IsNilpotent (A x.1) := (IsPGroup.of_card (hA.card x.1)).isNilpotent
    have : Group.IsNilpotent (B x.2) := (IsPGroup.of_card (hB.card x.2)).isNilpotent
    infer_instance
  · change (A x.1 × B x.2) ≃* (A y.1 × B y.2) at e
    have := fa x.1
    have := fa y.1
    have := fb x.2
    have := fb y.2
    have left : Nonempty (A x.1 ≃* A y.1) := by
      let f : A x.1 →* A y.1 := (MonoidHom.fst _ _).comp (e.toMonoidHom.comp (MonoidHom.inl _ _))
      have inj : Function.Injective f := by
        rw [injective_iff_map_eq_one]
        intro g hg
        have o1 : orderOf (e (g, 1)).2 ∣ p ^ a := by
          refine (orderOf_map_dvd ((MonoidHom.snd _ _).comp
            (e.toMonoidHom.comp (MonoidHom.inl _ _))) g).trans ?_
          rw [← hA.card x.1]; exact orderOf_dvd_natCard g
        have o2 : orderOf (e (g, 1)).2 ∣ r ^ b := by
          rw [← hB.card y.2]; exact orderOf_dvd_natCard _
        have two : (e (g, 1)).2 = 1 := orderOf_eq_one_iff.mp
          (Nat.eq_one_of_dvd_coprimes co o1 o2)
        have : e (g, 1) = 1 := Prod.ext hg two
        rw [EmbeddingLike.map_eq_one_iff] at this
        exact congrArg Prod.fst this
      exact ⟨MulEquiv.ofBijective f
        ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj, by rw [hA.card, hA.card]⟩)⟩
    have right : Nonempty (B x.2 ≃* B y.2) := by
      let f : B x.2 →* B y.2 := (MonoidHom.snd _ _).comp (e.toMonoidHom.comp (MonoidHom.inr _ _))
      have inj : Function.Injective f := by
        rw [injective_iff_map_eq_one]
        intro g hg
        have o1 : orderOf (e (1, g)).1 ∣ r ^ b := by
          refine (orderOf_map_dvd ((MonoidHom.fst _ _).comp
            (e.toMonoidHom.comp (MonoidHom.inr _ _))) g).trans ?_
          rw [← hB.card x.2]; exact orderOf_dvd_natCard g
        have o2 : orderOf (e (1, g)).1 ∣ p ^ a := by
          rw [← hA.card y.1]; exact orderOf_dvd_natCard _
        have two : (e (1, g)).1 = 1 := orderOf_eq_one_iff.mp
          (Nat.eq_one_of_dvd_coprimes co o2 o1)
        have : e (1, g) = 1 := Prod.ext two hg
        rw [EmbeddingLike.map_eq_one_iff] at this
        exact congrArg Prod.snd this
      exact ⟨MulEquiv.ofBijective f
        ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj, by rw [hB.card, hB.card]⟩)⟩
    exact Prod.ext (hA.sep _ _ left) (hB.sep _ _ right)
  · have : Finite G := Nat.finite_of_card_ne_zero
      (by rw [h]; exact mul_ne_zero (pow_ne_zero _ pp.ne_zero) (pow_ne_zero _ rp.ne_zero))
    obtain ⟨P, nP, cP⟩ := sylow_normal_card (G := G) p a (r ^ b)
      (Nat.Coprime.pow_right b ((Nat.coprime_primes pp rp).mpr ne)) (pow_ne_zero _ rp.ne_zero) h
    obtain ⟨Q, nQ, cQ⟩ := sylow_normal_card (G := G) r b (p ^ a)
      (Nat.Coprime.pow_right a ((Nat.coprime_primes rp pp).mpr ne.symm)) (pow_ne_zero _ pp.ne_zero)
      (h.trans (mul_comm _ _))
    have dis : Disjoint P Q := disjoint_of_coprime_natCard (by rw [cP, cQ]; exact co)
    let f : P × Q →* G := MonoidHom.noncommCoprod P.subtype Q.subtype
      (fun x y => commute_of_normal_of_disjoint P Q nP nQ dis x y x.2 y.2)
    have inj : Function.Injective f := by
      rw [injective_iff_map_eq_one]
      rintro ⟨x, y⟩ hxy
      change (x : G) * (y : G) = 1 at hxy
      have hx : (x : G) ∈ Q := by
        rw [eq_inv_of_mul_eq_one_left hxy]; exact Q.inv_mem y.2
      have x1 : (x : G) = 1 := disjoint_def.mp dis x.2 hx
      have y1 : (y : G) = 1 := by rwa [x1, one_mul] at hxy
      exact Prod.ext (Subtype.ext x1) (Subtype.ext y1)
    let e : P × Q ≃* G := MulEquiv.ofBijective f
      ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj, by rw [Nat.card_prod, cP, cQ, h]⟩)
    obtain ⟨i, ⟨u⟩⟩ := hA.comp P cP
    obtain ⟨j, ⟨v⟩⟩ := hB.comp Q cQ
    exact ⟨(i, j), ⟨e.symm.trans (u.prodCongr v)⟩⟩

lemma classif_prime (p : ℕ) [Fact p.Prime] :
    Classif.{u} p (fun _ : Fin 1 => GrpCat.of (C p)) := by
  refine ⟨fun _ => card_C p, fun i j _ => Subsingleton.elim i j, fun G _ h => ⟨0, ?_⟩⟩
  have : IsCyclic G := isCyclic_of_prime_card h
  exact ⟨mulEquivOfCyclicCardEq (h.trans (card_C p).symm)⟩

def two (p : ℕ) : Fin 2 → GrpCat.{0} := ![GrpCat.of (C (p ^ 2)), GrpCat.of (C p × C p)]

lemma classif_two (p : ℕ) [Fact p.Prime] : Classif.{u} (p ^ 2) (two p) := by
  have base := Arche.Lessons.Astra.PgroupsOrderPSquared1.Models.largest (G := C (p ^ 2))
    (p := p) (card_C _)
  obtain ⟨c1, c2, -, nb, -⟩ := base
  have ne : ¬ Nonempty (C (p ^ 2) ≃* C p × C p) := fun h => nb ⟨⟨MulEquiv.refl _⟩, h⟩
  refine ⟨?_, ?_, fun G _ h => ?_⟩
  · intro i; fin_cases i
    exacts [c1, c2]
  · intro i j h; fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h ne
    · exact absurd (h.map MulEquiv.symm) ne
    · rfl
  · obtain ⟨-, -, o, -⟩ := Arche.Lessons.Astra.PgroupsOrderPSquared1.Models.largest (p := p) h
    rcases o with o | o
    exacts [⟨0, o⟩, ⟨1, o⟩]

def five (p : ℕ) (D Q : Type) [Group D] [Group Q] : Fin 5 → GrpCat.{0} :=
  ![GrpCat.of (C (p ^ 3)), GrpCat.of (C (p ^ 2) × C p), GrpCat.of (Fin 3 → C p), GrpCat.of D,
    GrpCat.of Q]

lemma classif_five (p : ℕ) (D Q : Type) [Group D] [Group Q]
    (F : ∀ (G : Type u) [Group G], Nat.card G = p ^ 3 → Eight.Five p D Q G)
    (F0 : Eight.Five p D Q (C (p ^ 3))) : Classif.{u} (p ^ 3) (five p D Q) := by
  have s := F0
  have c1 := (s.cross (C (p ^ 3))).1
  have c2 := (s.cross (C (p ^ 3))).2
  have c3 := (s.cross (C (p ^ 2) × C p)).1
  have c4 := (s.cross (C (p ^ 2) × C p)).2
  have c5 := (s.cross (Fin 3 → C p)).1
  have c6 := (s.cross (Fin 3 → C p)).2
  refine ⟨?_, ?_, fun G _ h => ?_⟩
  · intro i; fin_cases i
    exacts [s.sizes.1, s.sizes.2.1, s.sizes.2.2.1, s.sizes.2.2.2.1, s.sizes.2.2.2.2]
  · intro i j h; fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd h s.separate₁
      | exact absurd (h.map MulEquiv.symm) s.separate₁
      | exact absurd h s.separate₂
      | exact absurd (h.map MulEquiv.symm) s.separate₂
      | exact absurd h s.separate₃
      | exact absurd (h.map MulEquiv.symm) s.separate₃
      | exact absurd h s.separate₄
      | exact absurd (h.map MulEquiv.symm) s.separate₄
      | exact absurd h c1
      | exact absurd (h.map MulEquiv.symm) c1
      | exact absurd h c2
      | exact absurd (h.map MulEquiv.symm) c2
      | exact absurd h c3
      | exact absurd (h.map MulEquiv.symm) c3
      | exact absurd h c4
      | exact absurd (h.map MulEquiv.symm) c4
      | exact absurd h c5
      | exact absurd (h.map MulEquiv.symm) c5
      | exact absurd h c6
      | exact absurd (h.map MulEquiv.symm) c6
  · rcases (F G h).complete with o | o | o | o | o
    exacts [⟨0, o⟩, ⟨1, o⟩, ⟨2, o⟩, ⟨3, o⟩, ⟨4, o⟩]

lemma classif_eight : Classif.{u} (2 ^ 3) (five 2 (DihedralGroup 4) (QuaternionGroup 2)) :=
  classif_five 2 _ _
    (fun _ _ h => ((Classification.certificate (p := 2) h).2 rfl).1)
    ((Classification.certificate (p := 2) (card_C _)).2 rfl).1

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

lemma classif_125 : Classif.{u} (5 ^ 3)
    (five 5 (HeisenbergRecognition.Heis 5) (PSquaredByPRecognition.Model 5)) :=
  classif_five 5 _ _
    (fun _ _ h => ((Classification.certificate (p := 5) h).1 (by norm_num)).1)
    ((Classification.certificate (p := 5) (card_C _)).1 (by norm_num)).1

/-- x.grp.nilpotent.finite-characterisation.18.solution -/
theorem nilpotentCounts :
    NilClassif.{u} 24 (fun x : Fin 5 × Fin 1 =>
      GrpCat.of (five 2 (DihedralGroup 4) (QuaternionGroup 2) x.1 × C 3)) ∧
    NilClassif.{u} 72 (fun x : Fin 5 × Fin 2 =>
      GrpCat.of (five 2 (DihedralGroup 4) (QuaternionGroup 2) x.1 × two 3 x.2)) ∧
    NilClassif.{u} 200 (fun x : Fin 5 × Fin 2 =>
      GrpCat.of (five 2 (DihedralGroup 4) (QuaternionGroup 2) x.1 × two 5 x.2)) ∧
    NilClassif.{u} 500 (fun x : Fin 2 × Fin 5 =>
      GrpCat.of (two 2 x.1 × five 5 (HeisenbergRecognition.Heis 5)
        (PSquaredByPRecognition.Model 5) x.2)) ∧
    Fintype.card (Fin 5 × Fin 1) = 5 ∧ Fintype.card (Fin 5 × Fin 2) = 10 ∧
    Fintype.card (Fin 2 × Fin 5) = 10 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · have h := product_classif 2 3 3 1 (by norm_num) classif_eight
      (by rw [pow_one]; exact classif_prime 3)
    exact h
  · exact product_classif 2 3 3 2 (by norm_num) classif_eight (classif_two 3)
  · exact product_classif 2 3 5 2 (by norm_num) classif_eight (classif_two 5)
  · exact product_classif 2 2 5 3 (by norm_num) (classif_two 2) classif_125

end Arche.Lessons.Sol.L6.B24
