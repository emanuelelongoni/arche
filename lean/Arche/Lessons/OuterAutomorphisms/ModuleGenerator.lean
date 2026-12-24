import Arche.Lessons.OuterAutomorphisms.Shared
import Arche.Lessons.LieRings.VanishingCohomology

/-!
# The module has one generator

Step 3 of the proof of Gaschütz's theorem. A finite `p`-group `Q ≠ 1` acts faithfully on a finite
abelian `p`-group `A` with `H¹(Q, A) = 0`, and each automorphism of the module `A` of `p`-power
order is the action of a central element of `Q`.
-/

namespace Arche.Lessons.OuterAutomorphisms.ModuleGenerator

open Shared LieRings.VanishingShared LieRings.VanishingCohomology Finset

variable {Q A : Type*} [Group Q] [AddCommGroup A] [DistribMulAction Q A] {p : ℕ}

/-- The second claim of step 2: automorphisms of the module of `p`-power order come from `Z(Q)`. -/
def Realised (p : ℕ) (Q A : Type*) [Group Q] [AddCommGroup A] [DistribMulAction Q A] : Prop :=
  ∀ β : A ≃+ A, (∀ (q : Q) (a : A), β (q • a) = q • β a) → (∃ k, ∀ a, β^[p ^ k] a = a) →
    ∃ x ∈ Subgroup.center Q, ∀ a : A, x • a = β a

/-- The subgroup `R = pA + I_Q A`. -/
def rad (p : ℕ) (Q A : Type*) [Group Q] [AddCommGroup A] [DistribMulAction Q A] : AddSubgroup A :=
  (nsmulAddMonoidHom p : A →+ A).range ⊔ augmentation Q A

theorem nsmul_mem_rad (a : A) : p • a ∈ rad p Q A :=
  AddSubgroup.mem_sup_left ⟨a, rfl⟩

theorem sub_mem_rad (q : Q) (a : A) : q • a - a ∈ rad p Q A :=
  AddSubgroup.mem_sup_right (AddSubgroup.subset_closure ⟨q, a, rfl⟩)

/-- For a central `x` of order `p` the elements fixed by `x` are the `∑_{i<p} xⁱ b`. This is
`A^X = N_X(A)`. -/
theorem fixed_iff [hp : Fact p.Prime] [Finite Q] [Finite A] (hQ : IsPGroup p Q)
    (hA : ∃ n, Nat.card A = p ^ n) (h1 : Van1 Q A) {x : Q} (hx : x ∈ Subgroup.center Q)
    (ho : orderOf x = p) (a : A) : x • a = a ↔ ∃ b, ∑ i ∈ range p, x ^ i • b = a := by
  let X := Subgroup.zpowers x
  let g : X := ⟨x, Subgroup.mem_zpowers x⟩
  have hg : ∀ y : X, y ∈ Subgroup.zpowers g := by
    rintro ⟨y, m, rfl⟩
    exact ⟨m, rfl⟩
  have hX : X ≤ Subgroup.center Q := by simpa [X] using hx
  have hc := (vanishingCohomology hQ hA h1).2.2 X hX (by rw [Nat.card_zpowers, ho])
  have hS (b : A) : norm X b = ∑ i ∈ range p, x ^ i • b := by
    rw [norm_eq_S hg, S, show orderOf g = p from (Subgroup.orderOf_mk x _).trans ho]
    rfl
  constructor
  · intro ha
    obtain ⟨b, hb⟩ := (step1 hg hc).2 a ha
    exact ⟨b, (hS b).symm.trans hb⟩
  · rintro ⟨b, rfl⟩
    rw [← hS]
    exact smul_norm g b

section
variable [hp : Fact p.Prime] [Finite Q] [Finite A] [Nontrivial Q] (hQ : IsPGroup p Q)
  (hA : ∃ n, Nat.card A = p ^ n) (h1 : Van1 Q A) (hf : ∀ q : Q, (∀ a : A, q • a = a) → q = 1)
  (hr : Realised p Q A)
include hQ hA h1

omit [Nontrivial Q] in
/-- `A/R ≅ Z/pZ`, and so `A/R` and `Z[p]` have the same number of elements. -/
theorem index_rad : (rad p Q A).index =
    Nat.card (nsmulAddMonoidHom p : FixedPoints.addSubgroup Q A →+ _).ker := by
  obtain ⟨-, ⟨hN, hI, -⟩, -⟩ := vanishingCohomology hQ hA h1
  let Z := FixedPoints.addSubgroup Q A
  let N : A →+ Z := (norm Q : A →+ A).codRestrict Z fun a q => smul_norm q a
  have hNs : Function.Surjective N := fun z => by
    obtain ⟨a, ha⟩ : (z : A) ∈ (norm Q : A →+ A).range := by rw [hN]; exact z.2
    exact ⟨a, Subtype.ext ha⟩
  let P : AddSubgroup Z := (nsmulAddMonoidHom p : Z →+ Z).range
  have hR : rad p Q A = P.comap N := by
    ext a
    constructor
    · intro ha
      refine (sup_le ?_ ?_ : rad p Q A ≤ P.comap N) ha
      · rintro _ ⟨b, rfl⟩
        exact ⟨N b, (map_nsmul N p b).symm⟩
      · rw [← hI]
        intro b hb
        have : N b = 0 := Subtype.ext hb
        exact show N b ∈ P by rw [this]; exact P.zero_mem
    · rintro ⟨z, hz⟩
      obtain ⟨b, rfl⟩ := hNs z
      have : a - p • b ∈ augmentation Q A := by
        rw [← hI]
        have h := congrArg Subtype.val hz
        change p • norm Q b = norm Q a at h
        change norm Q (a - p • b) = 0
        rw [map_sub, map_nsmul, h, sub_self]
      have h2 := AddSubgroup.add_mem _ (AddSubgroup.mem_sup_right this : _ ∈ rad p Q A)
        (nsmul_mem_rad (Q := Q) (p := p) b)
      rwa [sub_add_cancel] at h2
  rw [hR, AddSubgroup.index_comap_of_surjective _ hNs]
  have e1 := AddSubgroup.card_ker_mul_card_range (nsmulAddMonoidHom p : Z →+ Z)
  have e2 := P.card_mul_index
  rw [← e1, mul_comm] at e2
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos e2

/-- `Z ⊆ R`: an element of `Z` is a norm `∑ qa`, which is `|Q| a` modulo `I_Q A`. -/
theorem fixed_le_rad {z : A} (hz : ∀ q : Q, q • z = z) : z ∈ rad p Q A := by
  obtain ⟨-, ⟨hN, -, -⟩, -⟩ := vanishingCohomology hQ hA h1
  obtain ⟨a, rfl⟩ : z ∈ (norm Q : A →+ A).range := by rw [hN]; exact hz
  have := Fintype.ofFinite Q
  have e : (norm Q : A →+ A) a = (∑ q : Q, (q • a - a)) + Nat.card Q • a := by
    rw [norm_apply, sum_sub_distrib, sum_const, card_univ, Nat.card_eq_fintype_card,
      sub_add_cancel]
  rw [e]
  refine add_mem (sum_mem fun q _ => sub_mem_rad q a) ?_
  obtain ⟨n, hn0, hn⟩ := hQ.nontrivial_iff_card.1 inferInstance
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
  rw [hn, pow_succ', mul_smul]
  exact nsmul_mem_rad _

include hf hr

/-- A homomorphism `φ ≠ 0` that is trivial on `R` and has its image in `Z[p]` is `x - 1` for a
central `x` of order `p`, and `R = ker φ`. -/
theorem kernel_of_hom (φ : A →+ A) (h0 : φ ≠ 0) (hR : ∀ a ∈ rad p Q A, φ a = 0)
    (hZ : ∀ a, (∀ q : Q, q • φ a = φ a) ∧ p • φ a = 0) :
    ∃ x ∈ Subgroup.center Q, orderOf x = p ∧ (∀ a, x • a = a + φ a) ∧
      ∀ a, φ a = 0 → a ∈ rad p Q A := by
  have hφ (a : A) : φ (φ a) = 0 := hR _ (fixed_le_rad hQ hA h1 (hZ a).1)
  have hinv (q : Q) (a : A) : φ (q • a) = φ a := by
    have := hR _ (sub_mem_rad q a)
    rwa [map_sub, sub_eq_zero] at this
  obtain ⟨x, hx, hxa⟩ := hr (oneAdd φ hφ) (fun q a => by
      change q • a + φ (q • a) = q • (a + φ a)
      rw [hinv, smul_add, (hZ a).1]) ⟨1, fun a => by rw [pow_one, oneAdd_pow, (hZ a).2, add_zero]⟩
  replace hxa : ∀ a, x • a = a + φ a := hxa
  have hpow (n : ℕ) (a : A) : x ^ n • a = a + n • φ a := by
    rw [← oneAdd_pow φ hφ]
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, ih, Function.iterate_succ_apply', hxa]; rfl
  have ho : orderOf x = p := by
    refine orderOf_eq_prime (hf _ fun a => by rw [hpow, (hZ a).2, add_zero]) fun h => h0 ?_
    ext a
    have := hxa a
    rwa [h, one_smul, left_eq_add] at this
  refine ⟨x, hx, ho, hxa, fun a ha => ?_⟩
  obtain ⟨b, rfl⟩ := (fixed_iff hQ hA h1 hx ho a).1 (by rw [hxa, ha, add_zero])
  have e : ∑ i ∈ range p, x ^ i • b = (∑ i ∈ range p, (x ^ i • b - b)) + p • b := by
    rw [sum_sub_distrib, sum_const, card_range, sub_add_cancel]
  rw [e]
  exact add_mem (sum_mem fun i _ => sub_mem_rad _ _) (nsmul_mem_rad b)

/-- Step 3. -/
theorem step3 : (rad p Q A).index = p ∧ ∃ x ∈ Subgroup.center Q, orderOf x = p ∧
    Nat.card (diff x : A →+ A).range = p ∧ (∀ a : A, p • (x • a - a) = 0) ∧
    ∀ a : A, x • a = a ↔ a ∈ rad p Q A := by
  -- the number `r` is at least `1`
  obtain ⟨z, hz, hz0, hzp⟩ : ∃ z : A, (∀ q : Q, q • z = z) ∧ z ≠ 0 ∧ p • z = 0 := by
    have hnt : p ∣ Nat.card A := by
      obtain ⟨n, hn⟩ := hA
      rcases n with - | n
      · exfalso
        have := (Nat.card_eq_one_iff_unique.1 (hn.trans (pow_zero p))).1
        obtain ⟨q, hq⟩ := exists_ne (1 : Q)
        exact hq (hf q fun a => Subsingleton.elim _ _)
      · rw [hn]; exact dvd_pow_self p n.succ_ne_zero
    have hd : p ∣ Nat.card (FixedPoints.addSubgroup Q A) :=
      (Nat.modEq_zero_iff_dvd.1 ((hQ.card_modEq_card_fixedPoints (α := A)).symm.trans
        (Nat.modEq_zero_iff_dvd.2 hnt)))
    obtain ⟨z, hz⟩ := exists_prime_addOrderOf_dvd_card' p hd
    refine ⟨z, z.2, fun h => ?_, ?_⟩
    · rw [show z = 0 from Subtype.ext h, addOrderOf_zero] at hz
      exact hp.out.one_lt.ne hz
    · have := addOrderOf_nsmul_eq_zero z
      rw [hz] at this
      exact congrArg Subtype.val this
  have hidx : (rad p Q A).index ≠ 1 := by
    rw [index_rad hQ hA h1]
    intro h
    have := (Nat.card_eq_one_iff_unique.1 h).1
    have h2 := Subsingleton.elim (⟨⟨z, hz⟩, Subtype.ext hzp⟩ :
      (nsmulAddMonoidHom p : FixedPoints.addSubgroup Q A →+ _).ker) 0
    exact hz0 (congrArg Subtype.val (congrArg Subtype.val h2))
  -- a homomorphism of rank one is not injective unless `r = 1`
  obtain ⟨φ, h0, hR, hφz⟩ := exists_hom (rad p Q A) (fun h => hidx (by rw [h]; simp))
    (fun a => nsmul_mem_rad a) hzp hz0
  have hZ (a : A) : (∀ q : Q, q • φ a = φ a) ∧ p • φ a = 0 := by
    obtain ⟨n, hn⟩ := hφz a
    have hn' : n • z = φ a := hn
    rw [← hn']
    refine ⟨fun q => ?_, by rw [smul_comm, hzp, smul_zero]⟩
    rw [← DistribSMul.toAddMonoidHom_apply A q (n • z), map_zsmul]
    exact congrArg _ (hz q)
  obtain ⟨x, hx, ho, hxa, hker⟩ := kernel_of_hom hQ hA h1 hf hr φ h0 hR hZ
  have hk : φ.ker = rad p Q A := le_antisymm hker hR
  have hcard : (rad p Q A).index = Nat.card φ.range := by rw [← hk, AddSubgroup.index_ker]
  have hd : Nat.card φ.range ∣ p := by
    have h2 : φ.range ≤ AddSubgroup.zmultiples z := by rintro _ ⟨a, rfl⟩; exact hφz a
    have h3 := AddSubgroup.card_dvd_of_le h2
    rwa [Nat.card_zmultiples, addOrderOf_eq_prime hzp hz0] at h3
  have hi : (rad p Q A).index = p := by
    rw [hcard] at hidx ⊢
    exact (hp.out.eq_one_or_self_of_dvd _ hd).resolve_left hidx
  have hdiff : (diff x : A →+ A) = φ := by
    ext a
    change x • a - a = φ a
    rw [hxa, add_sub_cancel_left]
  refine ⟨hi, x, hx, ho, by rw [hdiff, ← hcard, hi], fun a => ?_, fun a => ?_⟩
  · rw [hxa, add_sub_cancel_left, (hZ a).2]
  · rw [hxa, add_eq_left]
    exact ⟨hker a, hR a⟩

end

/-- If `A/R` has the order `p` and `a ∉ R`, then `A = ℤa + R`. -/
theorem exists_zsmul_add [hp : Fact p.Prime] {R : AddSubgroup A} (hi : R.index = p) {a : A}
    (ha : a ∉ R) (b : A) : ∃ k : ℤ, ∃ r ∈ R, b = k • a + r := by
  have h := mem_zmultiples_of_prime_card (G := A ⧸ R) (g := (a : A ⧸ R)) (g' := (b : A ⧸ R))
    (p := p) hi fun h => ha ((QuotientAddGroup.eq_zero_iff a).1 h)
  obtain ⟨k, hk⟩ := h
  refine ⟨k, b - k • a, ?_, by abel⟩
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zsmul, sub_eq_zero]
  exact hk.symm

/-- If an element `a` is moved by all `q ≠ 1`, then `|Q| ≤ |R|`, since `qa - a ∈ R`. -/
theorem card_le [Finite A] {a : A} (h : ∀ q : Q, q • a = a → q = 1) :
    Nat.card Q ≤ Nat.card (rad p Q A) := by
  refine Nat.card_le_card_of_injective (fun q => ⟨q • a - a, sub_mem_rad q a⟩) fun q r hqr => ?_
  have h2 : q • a = r • a := sub_left_injective (congrArg Subtype.val hqr)
  exact (inv_mul_eq_one.1 (h (r⁻¹ * q) (by rw [mul_smul, h2, inv_smul_smul]))).symm

end Arche.Lessons.OuterAutomorphisms.ModuleGenerator
