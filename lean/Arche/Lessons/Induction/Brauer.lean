import Arche.Lessons.Induction.Monomial
import Mathlib.GroupTheory.Sylow

/-!
# Brauer's theorem on induced characters (`grp.induction.brauer`)
-/
noncomputable section
namespace Arche.Lessons.Induction.Brauer
open Representation Module Support Decomposition Clifford Monomial
open scoped Classical
attribute [local instance 2000] Fintype.ofFinite

universe u

/-- A group is elementary if it is a direct product `C × P`, where `P` is a `p`-group and `C` is
cyclic with an order prime to `p`. -/
def Elementary (H : Type u) [Group H] : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∃ (C P : Type u) (_ : Group C) (_ : Group P),
    IsCyclic C ∧ Finite C ∧ ¬ p ∣ Nat.card C ∧ IsPGroup p P ∧ Nonempty (H ≃* C × P)

/-- A group is almost elementary if it has a cyclic normal subgroup `C` with an order prime to `p`
whose index is a power of `p`. -/
def Almost (H : Type*) [Group H] : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∃ C : Subgroup H, C.Normal ∧ IsCyclic C ∧ ¬ p ∣ Nat.card C ∧ ∃ n, C.index = p ^ n

/-- The elementary groups are the almost elementary ones with a central subgroup `C`. -/
def Central (H : Type*) [Group H] : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∃ C : Subgroup H, C ≤ Subgroup.center H ∧ IsCyclic C ∧ ¬ p ∣ Nat.card C ∧
    ∃ n, C.index = p ^ n

section Groups
variable {H H' : Type*} [Group H] [Group H']

lemma comap_facts [Finite H] (f : H' →* H) (hf : Function.Injective f) {p : ℕ} (hp : p.Prime)
    (C : Subgroup H) [C.Normal] (h1 : IsCyclic C) (h2 : ¬ p ∣ Nat.card C) (h3 : ∃ n, C.index = p ^ n) :
    IsCyclic (C.comap f) ∧ ¬ p ∣ Nat.card (C.comap f) ∧ ∃ n, (C.comap f).index = p ^ n := by
  let g : C.comap f →* C := f.subgroupComap C
  have hg : Function.Injective g := fun a b h => Subtype.ext (hf (congrArg Subtype.val h))
  refine ⟨isCyclic_of_injective g hg, fun h => h2 (h.trans (Subgroup.card_dvd_of_injective g hg)), ?_⟩
  obtain ⟨n, hn⟩ := h3
  have : (C.comap f).index ∣ p ^ n := by
    rw [Subgroup.index_comap, ← hn]
    exact Subgroup.relIndex_dvd_index_of_normal C f.range
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp this
  exact ⟨m, hm⟩

/-- Subgroups of almost elementary groups are almost elementary. -/
lemma Almost.of_injective [Finite H] (h : Almost H) (f : H' →* H) (hf : Function.Injective f) :
    Almost H' := by
  obtain ⟨p, hp, C, nC, h1, h2, h3⟩ := h
  exact ⟨p, hp, C.comap f, inferInstance, comap_facts f hf hp C h1 h2 h3⟩

lemma Central.of_injective [Finite H] (h : Central H) (f : H' →* H) (hf : Function.Injective f) :
    Central H' := by
  obtain ⟨p, hp, C, cC, h1, h2, h3⟩ := h
  have : C.Normal := Subgroup.normal_of_le_center cC
  refine ⟨p, hp, C.comap f, fun x hx => Subgroup.mem_center_iff.mpr fun y => hf ?_,
    comap_facts f hf hp C h1 h2 h3⟩
  rw [map_mul, map_mul]
  exact Subgroup.mem_center_iff.mp (cC hx) _

/-- With a Sylow subgroup `P`: `H = C P` and `C ∩ P = 1`. -/
lemma sylow_facts [Finite H] {p : ℕ} [hp : Fact p.Prime] (C : Subgroup H)
    (h2 : ¬ p ∣ Nat.card C) (h3 : ∃ n, C.index = p ^ n) (P : Sylow p H) :
    C ⊓ (P : Subgroup H) = ⊥ ∧ Nat.card C * Nat.card P = Nat.card H := by
  obtain ⟨n, hn⟩ := h3
  constructor
  · rw [Subgroup.eq_bot_iff_card]
    have h4 : Nat.card (C ⊓ (P : Subgroup H) : Subgroup H) ∣ Nat.card C :=
      Subgroup.card_dvd_of_le inf_le_left
    obtain ⟨m, hm⟩ := (IsPGroup.iff_card.mp (P.isPGroup.to_le (inf_le_right : C ⊓ (P : Subgroup H) ≤ P)))
    rw [hm] at h4 ⊢
    rcases Nat.eq_zero_or_pos m with rfl | q
    · simp
    · exact absurd ((dvd_pow_self p q.ne').trans h4) h2
  · have h5 := C.card_mul_index
    rw [P.card_eq_multiplicity, ← h5, hn, Nat.factorization_mul Nat.card_pos.ne'
      (pow_ne_zero _ hp.out.ne_zero), add_apply, Nat.factorization_eq_zero_of_not_dvd h2,
      hp.out.factorization_pow]
    simp

lemma central_iff (H : Type u) [Group H] [Finite H] : Central H ↔ Elementary H := by
  constructor
  · rintro ⟨p, hp, C, cC, h1, h2, h3⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P⟩ : Nonempty (Sylow p H) := inferInstance
    obtain ⟨h4, h5⟩ := sylow_facts C h2 h3 P
    let f : C × (P : Subgroup H) →* H :=
      { toFun := fun a => a.1.1 * a.2.1
        map_one' := by simp
        map_mul' := fun a b => by
          have := Subgroup.mem_center_iff.mp (cC b.1.2) a.2.1
          change a.1.1 * b.1.1 * (a.2.1 * b.2.1) = a.1.1 * a.2.1 * (b.1.1 * b.2.1)
          rw [mul_assoc, ← mul_assoc b.1.1, ← this]; simp only [mul_assoc] }
    have inj : Function.Injective f := by
      refine (injective_iff_map_eq_one f).mpr fun a ha => ?_
      have h6 : a.1.1 = a.2.1⁻¹ := eq_inv_of_mul_eq_one_left ha
      have h7 : a.1.1 ∈ C ⊓ (P : Subgroup H) := ⟨a.1.2, by rw [h6]; exact (P : Subgroup H).inv_mem a.2.2⟩
      rw [h4, Subgroup.mem_bot] at h7
      have h8 : a.2.1 = 1 := by rw [h7] at h6; exact (inv_eq_one.mp h6.symm)
      exact Prod.ext (Subtype.ext h7) (Subtype.ext h8)
    have bij : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
      ⟨inj, by rw [Nat.card_prod]; exact h5⟩
    exact ⟨p, hp, C, (P : Subgroup H), inferInstance, inferInstance, h1, inferInstance, h2, P.isPGroup,
      ⟨(MulEquiv.ofBijective f bij).symm⟩⟩
  · rintro ⟨p, hp, C, P, _, _, h1, _, h2, h3, ⟨e⟩⟩
    have : Fact p.Prime := ⟨hp⟩
    have : Finite (C × P) := Finite.of_equiv _ e.toEquiv
    have : Finite P := Finite.of_surjective (Prod.snd : C × P → P) Prod.snd_surjective
    have K : Central (C × P) := by
      let i : C →* C × P := MonoidHom.inl C P
      have hi : Function.Injective i := fun a b h => congrArg Prod.fst h
      let e' := MonoidHom.ofInjective hi
      have cd : Nat.card i.range = Nat.card C := (Nat.card_congr e'.toEquiv).symm
      refine ⟨p, hp, i.range, ?_, isCyclic_of_surjective e' e'.surjective, by rwa [cd], ?_⟩
      · rintro _ ⟨c, rfl⟩
        refine Subgroup.mem_center_iff.mpr fun y => Prod.ext ?_ ?_
        · exact (IsCyclic.commGroup (α := C)).mul_comm _ _
        · simp [i]
      · obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp h3
        refine ⟨n, ?_⟩
        have := i.range.card_mul_index
        rw [cd, Nat.card_prod, hn] at this
        exact Nat.eq_of_mul_eq_mul_left Nat.card_pos this
    exact K.of_injective e.toMonoidHom e.injective

/-- Subgroups of elementary groups are elementary. -/
lemma Elementary.of_injective {H H' : Type u} [Group H] [Group H'] [Finite H] (h : Elementary H)
    (f : H' →* H) (hf : Function.Injective f) : Elementary H' := by
  have : Finite H' := Finite.of_injective f hf
  exact (central_iff H').mp (((central_iff H).mpr h).of_injective f hf)

/-- Elementary groups are nilpotent. -/
lemma Elementary.nilpotent {H : Type u} [Group H] [Finite H] (h : Elementary H) :
    Group.IsNilpotent H := by
  obtain ⟨p, hp, C, cC, _, _, n, hn⟩ := (central_iff H).mpr h
  have : Fact p.Prime := ⟨hp⟩
  have : C.Normal := Subgroup.normal_of_le_center cC
  have : IsPGroup p (H ⧸ C) := IsPGroup.of_card (n := n) hn
  have : Group.IsNilpotent (H ⧸ C) := this.isNilpotent
  exact Subgroup.isNilpotent_of_ker_le_center (QuotientGroup.mk' C) (by simpa using cC)
end Groups

/-- Step 1. A set `R` of integer functions that is closed under sums, differences and products
contains `1` if for all `x` and `p` some `f ∈ R` has a value at `x` that `p` does not divide. -/
lemma one_mem_of_primes {S : Type*} [Finite S] (R : NonUnitalSubring (S → ℤ))
    (h : ∀ (x : S) (p : ℕ), p.Prime → ∃ f ∈ R, ¬ (p : ℤ) ∣ f x) : (1 : S → ℤ) ∈ R := by
  have val (x : S) : ∃ f ∈ R, f x = 1 := by
    let I : AddSubgroup ℤ := R.toAddSubgroup.map (Pi.evalAddMonoidHom (fun _ : S => ℤ) x)
    obtain ⟨d, hd⟩ := IsAddCyclic.exists_generator (α := I)
    have h1 : d.1.natAbs = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      obtain ⟨f, hf, hfx⟩ := h x p hp
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hd ⟨f x, f, hf, rfl⟩)
      apply hfx
      rw [show f x = n * d.1 by rw [← smul_eq_mul]; exact (congrArg Subtype.val hn).symm]
      exact (Int.natCast_dvd.mpr hpd).mul_left n
    have h2 : (1 : ℤ) ∈ I := by
      rcases Int.natAbs_eq d.1 with q | q <;> rw [h1] at q
      · have := d.2
        rwa [q] at this
      · have := I.neg_mem d.2
        rwa [q, neg_neg] at this
    obtain ⟨f, hf, hfx⟩ := h2
    exact ⟨f, hf, hfx⟩
  choose f hf hfx using val
  -- expand the product of the functions `1 - f_x`, which is `0`
  have expand (A : Finset S) : 1 - ∏ x ∈ A, (1 - f x) ∈ R := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert a A ha ih =>
      rw [Finset.prod_insert ha]
      have := sub_mem (add_mem (hf a) ih) (mul_mem (hf a) ih)
      convert! this using 1
      ring
  have zero : ∏ x : S, (1 - f x) = 0 := by
    ext y
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ y) (by simp [hfx])
  have := expand Finset.univ
  rwa [zero, sub_zero] at this

section Step2
variable {G : Type u} [Group G] [Finite G]

/-- The value of `Ind 1_B` at `a` is the number of cosets that `a` fixes. (The coset `Hg` of the
prose is the inverse of the coset `g⁻¹H`.) -/
lemma fixed_count (B : Subgroup G) (a : G) :
    ind B.subtype 1 a = (Nat.card {q : G ⧸ B // a • q = q} : ℂ) := by
  have hB : (Nat.card B : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h1 (g : G) : (if m : (Equiv.inv G g) * a * (Equiv.inv G g)⁻¹ ∈ B then
      (1 : B → ℂ) ⟨_, m⟩ else 0) =
      if a • (QuotientGroup.mk g : G ⧸ B) = QuotientGroup.mk g then (1 : ℂ) else 0 := by
    have : (Equiv.inv G g) * a * (Equiv.inv G g)⁻¹ ∈ B ↔
        a • (QuotientGroup.mk g : G ⧸ B) = QuotientGroup.mk g := by
      rw [eq_comm, MulAction.Quotient.smul_mk, QuotientGroup.eq]
      simp [mul_assoc]
    by_cases q : a • (QuotientGroup.mk g : G ⧸ B) = QuotientGroup.mk g
    · rw [dite_eq_left (this.mpr q), ite_eq_left q]; rfl
    · rw [dite_eq_right (fun m => q (this.mp m)), ite_eq_right q]
  rw [ind_subgroup, ← Equiv.sum_comp (Equiv.inv G)]
  simp_rw [h1]
  rw [sum_quot B (fun q => if a • q = q then (1 : ℂ) else 0), smul_eq_mul, inv_mul_cancel_left₀ hB,
    Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Representatives of the double cosets exist. -/
lemma exists_representatives (H K : Subgroup G) :
    ∃ (ι : Type u) (_ : Finite ι) (r : ι → G), ∀ x, ∃! i, Dbl H K (r i) x := by
  let s : Setoid G :=
    { r := fun a b => Dbl H K a b
      iseqv := ⟨fun a => ⟨1, 1, by simp⟩, by
        rintro a b ⟨h, k, rfl⟩
        exact ⟨h⁻¹, k⁻¹, by simp [mul_assoc]⟩, by
        rintro a b c ⟨h, k, rfl⟩ ⟨h', k', rfl⟩
        exact ⟨h' * h, k * k', by simp [mul_assoc]⟩⟩ }
  refine ⟨Quotient s, inferInstance, fun i => i.out, fun x => ⟨Quotient.mk s x, ?_, fun i hi => ?_⟩⟩
  · exact Quotient.mk_out (s := s) x
  rw [← Quotient.out_eq i]
  exact Quotient.sound hi

/-- The characters `Ind_H^G 1` with almost elementary `H`. -/
def Perm (G : Type*) [Group G] [Finite G] : Set (G → ℂ) :=
  {f | ∃ H : Subgroup G, Almost H ∧ f = ind H.subtype 1}

/-- The integer combinations of these characters are closed under products. -/
lemma perm_mul {a b : G → ℂ} (ha : a ∈ AddSubgroup.closure (Perm G))
    (hb : b ∈ AddSubgroup.closure (Perm G)) : a * b ∈ AddSubgroup.closure (Perm G) := by
  induction ha, hb using AddSubgroup.closure_induction₂ with
  | mem x y hx hy =>
    obtain ⟨H, hH, rfl⟩ := hx
    obtain ⟨K, hK, rfl⟩ := hy
    obtain ⟨ι, _, r, hr⟩ := exists_representatives H K
    have one (M : Subgroup G) : ind M.subtype 1 =
        (coind M.subtype (Representation.trivial ℂ M ℂ)).character := by
      rw [coind_character]
      congr 1
      ext; simp [character, Representation.trivial]
    rw [one H, one K, trivialProduct H K r hr]
    refine sum_mem fun i _ => AddSubgroup.subset_closure ⟨meetG H K (r i), ?_,
      (one (meetG H K (r i))).symm⟩
    exact hK.of_injective (Subgroup.inclusion inf_le_left) (Subgroup.inclusion_injective _)
  | zero_left x hx => simp
  | zero_right x hx => simp
  | add_left x y z _ _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | add_right x y z _ _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
  | neg_left x y _ _ h => rw [neg_mul]; exact neg_mem h
  | neg_right x y _ _ h => rw [mul_neg]; exact neg_mem h

/-- For `x` and `p` there is an almost elementary subgroup `H` such that the number of cosets of
`H` that are fixed by `x` is not divisible by `p`. -/
lemma exists_almost (x : G) (p : ℕ) (hp : p.Prime) :
    ∃ H : Subgroup G, Almost H ∧ ¬ p ∣ Nat.card {q : G ⧸ H // x • q = q} := by
  have : Fact p.Prime := ⟨hp⟩
  -- `C` consists of the elements of `⟨x⟩` whose order is prime to `p`
  obtain ⟨a, m, hm, hx⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos x).ne' p hp.ne_one
  let C : Subgroup G := Subgroup.zpowers (x ^ p ^ a)
  have cardC : Nat.card C = m := by
    rw [Nat.card_zpowers, orderOf_pow, hx, Nat.gcd_eq_right (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ (pow_pos hp.pos a)]
  let L : Subgroup G := Subgroup.normalizer (C : Set G)
  have CL : C ≤ L := Subgroup.le_normalizer
  let C' : Subgroup L := C.subgroupOf L
  have nC' : C'.Normal := Subgroup.normal_in_normalizer
  -- `H/C` is a Sylow subgroup of `L/C`
  obtain ⟨S⟩ : Nonempty (Sylow p (L ⧸ C')) := inferInstance
  let H' : Subgroup L := (S : Subgroup (L ⧸ C')).comap (QuotientGroup.mk' C')
  have C'H' : C' ≤ H' := by
    intro c hc
    change QuotientGroup.mk' C' c ∈ (S : Subgroup (L ⧸ C'))
    rw [show QuotientGroup.mk' C' c = 1 from (QuotientGroup.eq_one_iff c).mpr hc]
    exact one_mem _
  have idx : ¬ p ∣ H'.index := by
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective C')]
    exact S.not_dvd_index
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp S.isPGroup
  have rel : C'.relIndex H' = p ^ n := by
    have h1 := Subgroup.relIndex_mul_index C'H'
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective C')] at h1
    have h2 := (S : Subgroup (L ⧸ C')).card_mul_index
    rw [hn] at h2
    have h3 : 0 < (S : Subgroup (L ⧸ C')).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    exact Nat.eq_of_mul_eq_mul_right h3 (h1.trans h2.symm)
  let H : Subgroup G := H'.map L.subtype
  have HL : H ≤ L := Subgroup.map_subtype_le H'
  have back : H.subgroupOf L = H' := Subgroup.comap_map_eq_self_of_injective L.subtype_injective H'
  have CH : C ≤ H := fun c hc => ⟨⟨c, CL hc⟩, C'H' hc, rfl⟩
  -- so `H` is almost elementary
  have alm' : Almost H' := by
    refine ⟨p, hp, C'.subgroupOf H', inferInstance, ?_, ?_, n, rel⟩
    · let f : C'.subgroupOf H' →* C := (L.subtype.comp (H'.subtype.comp
        (C'.subgroupOf H').subtype)).codRestrict C fun y => y.2
      exact isCyclic_of_injective f fun u v h =>
        Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : C => z.1) h)))
    · intro h
      let f : C'.subgroupOf H' →* C := (L.subtype.comp (H'.subtype.comp
        (C'.subgroupOf H').subtype)).codRestrict C fun y => y.2
      have inj : Function.Injective f := fun u v h =>
        Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : C => z.1) h)))
      have := h.trans (Subgroup.card_dvd_of_injective f inj)
      rw [cardC] at this
      exact hm this
  have alm : Almost H := alm'.of_injective
    (H'.equivMapOfInjective L.subtype L.subtype_injective).symm.toMonoidHom (MulEquiv.injective _)
  refine ⟨H, alm, ?_⟩
  -- an element of `H` whose order is prime to `p` lies in `C`
  have inC (y : G) (hy : y ∈ H) (hord : ¬ p ∣ orderOf y) : y ∈ C := by
    obtain ⟨y', hy', rfl⟩ := hy
    have h1 : y' ^ p ^ n ∈ C' := by
      have := Subgroup.pow_index_mem (C'.subgroupOf H') (⟨y', hy'⟩ : H')
      rw [show (C'.subgroupOf H').index = p ^ n from rel] at this
      exact this
    have h2 : (orderOf (L.subtype y')).Coprime (p ^ n) :=
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hord).symm.pow_right n
    obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime h2.symm
    rw [← hk]
    exact C.pow_mem h1 k
  -- the cosets that are fixed by `x` are cosets `gH` with `g ∈ L`
  have inL (g : G) (hg : g⁻¹ * x * g ∈ H) : g ∈ L := by
    have h1 : ∀ c ∈ C, g⁻¹ * c * g ∈ C := by
      intro c hc
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
      have e : g⁻¹ * (x ^ p ^ a) ^ k * g = ((g⁻¹ * x * g) ^ p ^ a) ^ k := by
        have := map_zpow (MulAut.conj g⁻¹) (x ^ p ^ a) k
        rw [map_pow] at this
        simpa using this
      rw [e]
      refine C.zpow_mem (inC _ (H.pow_mem hg _) ?_) k
      have : orderOf ((g⁻¹ * x * g) ^ p ^ a) = m := by
        have h2 : (g⁻¹ * x * g) ^ p ^ a = MulAut.conj g⁻¹ (x ^ p ^ a) := by
          rw [map_pow]; simp
        rw [h2, MulEquiv.orderOf_eq, ← Nat.card_zpowers]
        exact cardC
      rwa [this]
    have h2 : C.map (MulAut.conj g⁻¹).toMonoidHom = C := by
      apply Subgroup.eq_of_le_of_card_ge
      · rintro _ ⟨c, hc, rfl⟩
        simpa using h1 c hc
      · rw [Subgroup.card_map_of_injective (MulAut.conj g⁻¹).injective]
    have h3 : g⁻¹ ∈ L := by
      refine Subgroup.mem_normalizer_iff.mpr fun c => ⟨fun hc => ?_, fun hc => ?_⟩
      · simpa using h1 c hc
      · rw [← h2] at hc
        obtain ⟨c', hc', e⟩ := hc
        have : c' = c := (MulAut.conj g⁻¹).injective (by simpa [MulAut.conj_apply] using e)
        rwa [← this]
    simpa using L.inv_mem h3
  have xL : x ∈ L := by
    refine Subgroup.mem_normalizer_iff.mpr fun c => ?_
    have comm (c : G) (hc : c ∈ C) : x * c * x⁻¹ = c := by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
      have : Commute x ((x ^ p ^ a) ^ k) := ((Commute.refl x).pow_right _).zpow_right _
      rw [this.eq, mul_inv_cancel_right]
    refine ⟨fun hc => by rwa [comm c hc], fun hc => ?_⟩
    have := comm _ hc
    have : x * c * x⁻¹ = c := by
      have h4 : x * (x * c * x⁻¹) * x⁻¹ = x * c * x⁻¹ := this
      have h5 : x * c * x⁻¹ = c := by
        have := mul_right_cancel h4
        exact mul_left_cancel this
      exact h5
    rwa [this] at hc
  let x' : L := ⟨x, xL⟩
  have cnt : Nat.card {q : G ⧸ H // x • q = q} = Nat.card {q : L ⧸ H' // x' • q = q} := by
    have key (g : G) : x • (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk g ↔ g⁻¹ * x * g ∈ H := by
      rw [eq_comm, MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul, mul_assoc]
    have key' (g : L) : x' • (QuotientGroup.mk g : L ⧸ H') = QuotientGroup.mk g ↔
        g⁻¹ * x' * g ∈ H' := by
      rw [eq_comm, MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul, mul_assoc]
    have mem (y : L) : y.1 ∈ H ↔ y ∈ H' := by rw [← back]; rfl
    let F : {q : L ⧸ H' // x' • q = q} → {q : G ⧸ H // x • q = q} := fun q =>
      ⟨Quotient.liftOn' q.1 (fun g => (QuotientGroup.mk g.1 : G ⧸ H)) (by
        intro u v h
        have h1 : u⁻¹ * v ∈ H' := QuotientGroup.leftRel_apply.mp h
        exact QuotientGroup.eq.mpr ((mem (u⁻¹ * v)).mpr h1)), by
        obtain ⟨q, hq⟩ := q
        induction q using QuotientGroup.induction_on with
        | H g => exact (key g.1).mpr ((mem (g⁻¹ * x' * g)).mpr ((key' g).mp hq))⟩
    refine (Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)).symm
    · rintro ⟨u, hu⟩ ⟨v, hv⟩ h
      induction u using QuotientGroup.induction_on with
      | H u =>
      induction v using QuotientGroup.induction_on with
      | H v =>
      have h1 : (QuotientGroup.mk u.1 : G ⧸ H) = QuotientGroup.mk v.1 := congrArg Subtype.val h
      exact Subtype.ext (QuotientGroup.eq.mpr ((mem (u⁻¹ * v)).mp (QuotientGroup.eq.mp h1)))
    · rintro ⟨q, hq⟩
      induction q using QuotientGroup.induction_on with
      | H g =>
      have h1 := (key g).mp hq
      let g' : L := ⟨g, inL g h1⟩
      exact ⟨⟨QuotientGroup.mk g', (key' g').mpr ((mem (g'⁻¹ * x' * g')).mp h1)⟩, rfl⟩
  rw [cnt]
  -- `C` acts trivially on these cosets, so `⟨x⟩` acts through a `p`-group, generated by `u`
  obtain ⟨t, _, ht⟩ : ∃ t < p ^ a, m * t ≡ 1 [MOD p ^ a] :=
    Nat.exists_mul_mod_eq_of_coprime 1 (((Nat.Prime.coprime_iff_not_dvd hp).mpr hm).symm.pow_right a)
      (pow_ne_zero _ hp.ne_zero)
  let u : L := x' ^ (m * t)
  have fix : ∀ q : L ⧸ H', x' • q = q ↔ u • q = q := by
    have cC : u * x'⁻¹ ∈ C' := by
      obtain ⟨z, hz⟩ := (Nat.modEq_iff_dvd.mp ht.symm)
      change x ^ (m * t) * x⁻¹ ∈ C
      refine Subgroup.mem_zpowers_iff.mpr ⟨z, ?_⟩
      rw [← zpow_natCast x (p ^ a), ← zpow_mul, ← zpow_natCast x (m * t), ← zpow_neg_one,
        ← zpow_add]
      congr 1
      push_cast at hz ⊢
      linarith
    have triv (c : L) (hc : c ∈ C') (q : L ⧸ H') : c • q = q := by
      induction q using QuotientGroup.induction_on with
      | H g =>
      rw [eq_comm, MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul, ← mul_assoc]
      have := C'H' (nC'.conj_mem c hc g⁻¹)
      rwa [inv_inv] at this
    intro q
    have h1 : u • q = x' • q := by
      have := triv _ cC (x' • q)
      rwa [← mul_smul, inv_mul_cancel_right] at this
    rw [h1]
  have pu : IsPGroup p (Subgroup.zpowers u) := by
    have hu : u ^ p ^ a = 1 := by
      apply Subtype.ext
      change (x ^ (m * t)) ^ p ^ a = 1
      rw [← pow_mul, show m * t * p ^ a = orderOf x * t by rw [hx]; ring, pow_mul, pow_orderOf_eq_one,
        one_pow]
    rintro ⟨y, hy⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    refine ⟨a, Subtype.ext ?_⟩
    change (u ^ k) ^ p ^ a = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hu, one_zpow]
  have := pu.card_modEq_card_fixedPoints (L ⧸ H')
  have e : Nat.card {q : L ⧸ H' // x' • q = q} =
      Nat.card (MulAction.fixedPoints (Subgroup.zpowers u) (L ⧸ H')) := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun q => ?_)
    rw [fix]
    constructor
    · rintro h ⟨y, hy⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      have : u ∈ MulAction.stabilizer L q := h
      exact (MulAction.stabilizer L q).zpow_mem this k
    · intro h
      exact h ⟨u, Subgroup.mem_zpowers u⟩
  rw [e]
  intro h
  exact idx ((this.dvd_iff dvd_rfl).mpr h)

/-- Step 2. The constant `1` is a sum with integer coefficients of characters `Ind_H^G 1` with
almost elementary `H`. -/
lemma one_mem_perm : (1 : G → ℂ) ∈ AddSubgroup.closure (Perm G) := by
  let R : NonUnitalSubring (G → ℤ) :=
    { carrier := {f | (fun x => (f x : ℂ)) ∈ AddSubgroup.closure (Perm G)}
      add_mem' := fun {f g} hf hg => by
        have hf' : (fun x => (f x : ℂ)) ∈ AddSubgroup.closure (Perm G) := hf
        have hg' : (fun x => (g x : ℂ)) ∈ AddSubgroup.closure (Perm G) := hg
        have := add_mem hf' hg'
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Int.cast_add]
        exact this
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, Pi.zero_apply, Int.cast_zero]
        exact zero_mem _
      neg_mem' := fun {f} hf => by
        have hf' : (fun x => (f x : ℂ)) ∈ AddSubgroup.closure (Perm G) := hf
        have := neg_mem hf'
        simp only [Set.mem_ofPred_eq, Pi.neg_apply, Int.cast_neg]
        exact this
      mul_mem' := fun {f g} hf hg => by
        have hf' : (fun x => (f x : ℂ)) ∈ AddSubgroup.closure (Perm G) := hf
        have hg' : (fun x => (g x : ℂ)) ∈ AddSubgroup.closure (Perm G) := hg
        have := perm_mul hf' hg'
        simp only [Set.mem_ofPred_eq, Pi.mul_apply, Int.cast_mul]
        exact this }
  have h := one_mem_of_primes R fun x p hp => by
    obtain ⟨H, hH, h⟩ := exists_almost x p hp
    refine ⟨fun a => Nat.card {q : G ⧸ H // a • q = q}, AddSubgroup.subset_closure ⟨H, hH, ?_⟩, ?_⟩
    · ext a
      rw [fixed_count]
      push_cast; rfl
    · exact fun q => h (Int.natCast_dvd_natCast.mp q)
  have h' : (fun _ : G => ((1 : ℤ) : ℂ)) ∈ AddSubgroup.closure (Perm G) := h
  have e : (1 : G → ℂ) = fun _ : G => ((1 : ℤ) : ℂ) := by ext; simp
  rw [e]; exact h'
end Step2

section Step3
variable {G : Type u} [Group G] [Finite G]

/-- Characters induced from proper subgroups. -/
def FromProper (G : Type*) [Group G] [Finite G] : Set (G → ℂ) :=
  {f | ∃ H : Subgroup G, H ≠ ⊤ ∧ ∃ φ ∈ Chars ℂ H, f = ind H.subtype φ}

omit [Finite G] in
/-- Step 3, the stabiliser. Let `C` be cyclic and normal with an order prime to `p`, let `P` be a
`p`-subgroup and let `λ ≠ 1` be a character of `C` that is trivial on the elements that commute
with `P`. Then `λ` is not invariant under `G`. -/
lemma not_invariant {p : ℕ} [hp : Fact p.Prime] (C P : Subgroup G) [C.Normal]
    (h2 : ¬ p ∣ Nat.card C) (hP : IsPGroup p P) (lam : C →* ℂ)
    (triv : ∀ c : C, (∀ x ∈ P, x * c.1 = c.1 * x) → lam c = 1)
    (inv : ∀ g : G, ∀ c : C, lam (MulAut.conjNormal g c) = lam c) (c : C) : lam c = 1 := by
  -- `P` acts by conjugation on the coset `cK` of the kernel `K` of `λ`
  let X := {c' : C // lam c' = lam c}
  let act : MulAction P X :=
    { smul := fun x c' => ⟨MulAut.conjNormal x.1 c'.1, (inv x.1 c'.1).trans c'.2⟩
      one_smul := fun c' => Subtype.ext (by
        change MulAut.conjNormal (1 : G) c'.1 = c'.1
        rw [map_one]; rfl)
      mul_smul := fun x y c' => Subtype.ext (by
        change MulAut.conjNormal (x.1 * y.1) c'.1 = _
        rw [map_mul]; rfl) }
  have ne (a : C) : lam a ≠ 0 := fun h => by
    have := map_mul lam a a⁻¹
    rw [mul_inv_cancel, map_one, h, zero_mul] at this
    exact one_ne_zero this
  let K : Subgroup C :=
    { carrier := {a | lam a = 1}
      one_mem' := map_one lam
      mul_mem' := fun {a b} ha hb => by
        change lam (a * b) = 1
        rw [map_mul, show lam a = 1 from ha, show lam b = 1 from hb, one_mul]
      inv_mem' := fun {a} ha => by
        have := map_mul lam a a⁻¹
        rw [mul_inv_cancel, map_one, show lam a = 1 from ha, one_mul] at this
        exact this.symm }
  let e : K ≃ X :=
    { toFun := fun k => ⟨c * k.1, by rw [map_mul, show lam k.1 = 1 from k.2, mul_one]⟩
      invFun := fun x => ⟨c⁻¹ * x.1, by
        change lam (c⁻¹ * x.1) = 1
        rw [map_mul, x.2, ← map_mul, inv_mul_cancel, map_one]⟩
      left_inv := fun k => Subtype.ext (inv_mul_cancel_left _ _)
      right_inv := fun x => Subtype.ext (mul_inv_cancel_left _ _) }
  have card : ¬ p ∣ Nat.card X := by
    rw [← Nat.card_congr e]
    exact fun h => h2 (h.trans K.card_subgroup_dvd_card)
  obtain ⟨x, hx⟩ := hP.nonempty_fixed_point_of_prime_not_dvd_card X card
  have h3 : lam x.1 = 1 := triv x.1 fun y hy => by
    have h4 : MulAut.conjNormal y x.1 = x.1 := congrArg Subtype.val (hx ⟨y, hy⟩)
    have h5 : y * x.1.1 * y⁻¹ = x.1.1 := by
      rw [← MulAut.conjNormal_apply]; exact congrArg Subtype.val h4
    exact mul_inv_eq_iff_eq_mul.mp h5
  rw [← x.2, h3]

/-- Step 3, one constituent `χ`, by Clifford's theorem: if `χ` does not contain the trivial
character of `C` and is trivial on the elements of `C` that commute with `P`, then `χ` is induced
from a proper subgroup. -/
lemma constituent {p : ℕ} [Fact p.Prime] (C P : Subgroup G) [C.Normal] (h1 : IsCyclic C)
    (h2 : ¬ p ∣ Nat.card C) (hP : IsPGroup p P) {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (τ : Representation ℂ G V) [IsIrreducible τ]
    (none : pr (fun c : C => τ.character c.1) 1 = 0)
    (triv : ∀ c ∈ C, (∀ x ∈ P, x * c = c * x) → ∀ v, τ c v = v) : τ.character ∈ FromProper G := by
  have nt : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) τ.asModule
  obtain ⟨U, hU⟩ := exists_irr (res C τ)
  obtain ⟨-, ⟨e⟩⟩ := partB C τ U
  refine ⟨stab C U.toRepresentation.character, fun htop => ?_, _, char_mem _,
    (char_iso e).trans (coind_character _ _)⟩
  -- `λ` has degree one
  have : IsMulCommutative C := ⟨⟨(IsCyclic.commGroup (α := C)).mul_comm⟩⟩
  have d := IsIrreducible.finrank_eq_one_of_isMulCommutative U.toRepresentation
  let lam : C →* ℂ :=
    { toFun := U.toRepresentation.character
      map_one' := by rw [char_one, d, Nat.cast_one]
      map_mul' := fun a b => by
        obtain ⟨u, hu, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one d
          (U.toRepresentation a)
        obtain ⟨v, hv, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one d
          (U.toRepresentation b)
        unfold character
        rw [map_mul, hu, hv, smul_mul_smul_comm, map_smul, map_smul, map_smul,
          show (LinearMap.id : U.toSubmodule →ₗ[ℂ] U.toSubmodule) * LinearMap.id = LinearMap.id from
            rfl, LinearMap.trace_id, d]
        simp }
  have ne1 : U.toRepresentation.character ≠ 1 := by
    intro h1'
    have h7 : pr (res C τ).character U.toRepresentation.character = 0 := by rw [h1']; exact none
    rw [pr_char] at h7
    have h8 : finrank ℂ (U.toRepresentation.IntertwiningMap (res C τ)) = 0 := by exact_mod_cast h7
    let inc : U.toRepresentation.IntertwiningMap (res C τ) :=
      ⟨U.toSubmodule.subtype, fun _ => rfl⟩
    have h9 : inc = 0 := by
      have := finrank_zero_iff.mp h8
      exact Subsingleton.elim _ _
    have : Nontrivial U.toSubmodule :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℂ C) U.toRepresentation.asModule
    obtain ⟨u, hu⟩ := exists_ne (0 : U.toSubmodule)
    exact hu (Subtype.ext
      (congrArg (fun f : U.toRepresentation.IntertwiningMap (res C τ) => f u) h9))
  apply ne1
  ext c
  refine not_invariant C P h2 hP lam (fun c hc => ?_) (fun g c => ?_) c
  · change U.toRepresentation.character c = 1
    have : U.toRepresentation c = LinearMap.id := by
      ext u
      exact triv c.1 c.2 hc u.1
    rw [character, this, LinearMap.trace_id, d, Nat.cast_one]
  · have : g ∈ stab C U.toRepresentation.character := by rw [htop]; trivial
    exact congrFun this c

omit [Group G] [Finite G] in
lemma pr_one (M : Type*) [Group M] [Finite M] : pr (1 : M → ℂ) 1 = 1 := by
  have : (Nat.card M : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  simp [pr, ← Nat.card_eq_fintype_card, this]

/-- Step 3, the subtraction: a representation that contains the trivial character once, in `G` and
in `C`, and on which the elements of `C` that commute with `P` act trivially. -/
lemma subtract {p : ℕ} [Fact p.Prime] (C P : Subgroup G) [C.Normal] (h1 : IsCyclic C)
    (h2 : ¬ p ∣ Nat.card C) (hP : IsPGroup p P) {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (σ : Representation ℂ G V) (onceG : pr σ.character 1 = 1)
    (onceC : pr (fun c : C => σ.character c.1) 1 = 1)
    (triv : ∀ c ∈ C, (∀ x ∈ P, x * c = c * x) → ∀ v, σ c v = v) :
    ∃ F ∈ AddSubgroup.closure (FromProper G), (1 : G → ℂ) = σ.character - F := by
  have one (M : Type _) [Group M] : (Representation.trivial ℂ M ℂ).character = 1 := by
    ext; simp [character, Representation.trivial]
  obtain ⟨n, T, hT, hsum⟩ := splitChars σ
  have prsum {M : Type _} [Group M] [Finite M] (F : Fin n → M → ℂ) (b : M → ℂ) :
      pr (∑ i, F i) b = ∑ i, pr (F i) b := by
    simp only [pr, Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
  have oneIrr (M : Type _) [Group M] [Finite M] : (1 : M → ℂ) ∈ Irr ℂ M :=
    irr_of_norm (AddSubgroup.subset_closure chars_one) (pr_one M) (n := 1) (by simp)
  have dich {M : Type _} [Group M] [Finite M] (s : M → ℂ) (hs : s ∈ Irr ℂ M) :
      pr s 1 = if s = 1 then 1 else 0 := by
    split_ifs with e
    · rw [e, pr_one]
    · obtain ⟨k, τ, _, rfl⟩ := hs
      obtain ⟨l, τ', _, h⟩ := oneIrr M
      rw [← h] at e ⊢
      exact pr_ne _ _ e
  let χ : Fin n → G → ℂ := fun i => (T i).toRepresentation.character
  have hχ (i : Fin n) : χ i ∈ Irr ℂ G := by have := hT i; exact irr_mem _
  have cnt : (Finset.univ.filter fun i => χ i = 1).card = 1 := by
    rw [hsum, prsum] at onceG
    have : ∑ i, (if χ i = 1 then (1 : ℂ) else 0) = 1 :=
      (Finset.sum_congr rfl fun i _ => (dich _ (hχ i)).symm).trans onceG
    rw [Finset.sum_boole] at this
    exact_mod_cast this
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp cnt
  have is1 (i : Fin n) : χ i = 1 ↔ i = i₀ := by
    have : i ∈ (Finset.univ.filter fun i => χ i = 1) ↔ i ∈ ({i₀} : Finset (Fin n)) := by rw [hi₀]
    simpa using this
  -- the other constituents do not contain the trivial character of `C`
  have natural (i : Fin n) : ∃ k : ℕ, pr (fun c : C => χ i c.1) 1 = k := by
    have : (1 : C → ℂ) = (Representation.trivial ℂ C ℂ).character := (one C).symm
    rw [this]
    exact ⟨_, pr_char _ ((T i).toRepresentation.comp C.subtype)⟩
  have none (i : Fin n) (hi : i ≠ i₀) : pr (fun c : C => χ i c.1) 1 = 0 := by
    choose k hk using natural
    have e : ∑ i, pr (fun c : C => χ i c.1) 1 = 1 := by
      rw [← prsum, ← onceC, hsum]
      congr 1
      ext c; simp [χ]
    rw [Finset.sum_congr rfl fun i _ => hk i] at e
    have e' : ∑ i, k i = 1 := by exact_mod_cast e
    have k0 : k i₀ = 1 := by
      have := hk i₀
      rw [(is1 i₀).mpr rfl] at this
      have h6 : pr (fun _ : C => (1 : ℂ)) 1 = 1 := pr_one C
      exact_mod_cast this.symm.trans h6
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), k0] at e'
    have e'' : ∑ j ∈ Finset.univ.erase i₀, k j = 0 := by omega
    rw [hk, Finset.sum_eq_zero_iff.mp e'' i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩),
      Nat.cast_zero]
  -- each other constituent is induced from a proper subgroup, by Clifford's theorem
  have ind_proper (i : Fin n) (hi : i ≠ i₀) : χ i ∈ FromProper G := by
    have := hT i
    exact constituent C P h1 h2 hP (T i).toRepresentation (none i hi) fun c hc hc' w =>
      Subtype.ext (triv c hc hc' w.1)
  refine ⟨∑ i ∈ Finset.univ.erase i₀, χ i, sum_mem fun i hi =>
    AddSubgroup.subset_closure (ind_proper i (Finset.ne_of_mem_erase hi)), ?_⟩
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  change _ = χ i₀ + _ - _
  rw [(is1 i₀).mpr rfl]
  exact (add_sub_cancel_right _ _).symm

/-- Step 3. If `G` is almost elementary but not elementary, the constant `1` is a sum with integer
coefficients of characters that are induced from proper subgroups. -/
lemma one_mem_proper (h : Almost G) (hn : ¬ Elementary G) :
    (1 : G → ℂ) ∈ AddSubgroup.closure (FromProper G) := by
  obtain ⟨p, hp, C, nC, h1, h2, h3⟩ := h
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨S⟩ : Nonempty (Sylow p G) := inferInstance
  let P : Subgroup G := S
  obtain ⟨h4, h5⟩ := sylow_facts C h2 h3 S
  have cC (a b : G) (ha : a ∈ C) (hb : b ∈ C) : a * b = b * a :=
    congrArg Subtype.val ((IsCyclic.commGroup (α := C)).mul_comm ⟨a, ha⟩ ⟨b, hb⟩)
  -- `G = C P`
  have fac (g : G) : ∃ c ∈ C, ∃ x ∈ P, g = c * x := by
    have hc : Subgroup.IsComplement' C P :=
      Subgroup.isComplement'_of_card_mul_and_disjoint h5 (disjoint_iff.mpr h4)
    obtain ⟨⟨c, x⟩, hcx⟩ := hc.2 g
    exact ⟨c, c.2, x, x.2, hcx.symm⟩
  -- `Z`, the elements of `C` that commute with `P`, is central
  let Z : Subgroup G := C ⊓ Subgroup.centralizer (P : Set G)
  have Zcomm (z : G) (hz : z ∈ Z) (g : G) : g * z = z * g := by
    obtain ⟨c, hc, x, hx, rfl⟩ := fac g
    have e1 : x * z = z * x := Subgroup.mem_centralizer_iff.mp hz.2 x hx
    rw [mul_assoc, e1, ← mul_assoc, cC c z hc hz.1, mul_assoc]
  have ZC : ¬ C ≤ Z := by
    intro hCZ
    apply hn
    rw [← central_iff]
    exact ⟨p, hp, C, fun c hc => Subgroup.mem_center_iff.mpr (Zcomm c (hCZ hc)), h1, h2, h3⟩
  -- `E = Z P`
  let E : Subgroup G :=
    { carrier := {g | ∃ z ∈ Z, ∃ x ∈ P, g = z * x}
      one_mem' := ⟨1, one_mem _, 1, one_mem _, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨z, hz, x, hx, rfl⟩ ⟨z', hz', x', hx', rfl⟩
        refine ⟨z * z', mul_mem hz hz', x * x', mul_mem hx hx', ?_⟩
        rw [mul_assoc, ← mul_assoc x, Zcomm z' hz' x]; simp only [mul_assoc]
      inv_mem' := by
        rintro _ ⟨z, hz, x, hx, rfl⟩
        refine ⟨z⁻¹, inv_mem hz, x⁻¹, inv_mem hx, ?_⟩
        rw [mul_inv_rev, Zcomm _ (inv_mem hz)] }
  have ZE (z : G) (hz : z ∈ Z) : z ∈ E := ⟨z, hz, 1, one_mem _, by simp⟩
  have EC (c : G) (hc : c ∈ C) (hE : c ∈ E) : c ∈ Z := by
    obtain ⟨z, hz, x, hx, rfl⟩ := hE
    have hx' : x ∈ C := by
      have := C.mul_mem (C.inv_mem hz.1) hc
      rwa [inv_mul_cancel_left] at this
    have : x ∈ C ⊓ (S : Subgroup G) := ⟨hx', hx⟩
    rw [h4, Subgroup.mem_bot] at this
    rwa [this, mul_one]
  have Etop : E ≠ ⊤ := fun h => ZC fun c hc => EC c hc (h ▸ Subgroup.mem_top c)
  -- the induced representation and its restriction to `C`
  let σ := coind E.subtype (Representation.trivial ℂ E ℂ)
  have one (M : Type _) [Group M] : (Representation.trivial ℂ M ℂ).character = 1 := by
    ext; simp [character, Representation.trivial]
  have chE : σ.character = ind E.subtype 1 := by rw [coind_character, one]
  have resC : (fun c : C => σ.character c.1) = ind (meet E C 1).subtype 1 := by
    have hr : ∀ x : G, ∃! i : Unit, Dbl E C ((fun _ => 1 : Unit → G) i) x := by
      intro x
      refine ⟨(), ?_, fun _ _ => rfl⟩
      obtain ⟨c, hc, y, hy, e⟩ := fac x⁻¹
      refine ⟨⟨y⁻¹, 1, one_mem _, y⁻¹, inv_mem hy, by simp⟩, ⟨c⁻¹, inv_mem hc⟩, ?_⟩
      change x = y⁻¹ * 1 * c⁻¹
      rw [← inv_inv x, e]; simp
    obtain ⟨e⟩ := mackey E C (Representation.trivial ℂ E ℂ) (fun _ : Unit => (1 : G)) hr
    refine ((char_iso e).trans (char_directSum _)).trans ?_
    rw [Finset.sum_eq_single () (by simp) (by simp), coind_character]
    exact congrArg _ (one _)
  -- the trivial character occurs exactly once, in `G` and in `C`
  have onceG : pr σ.character 1 = 1 := by
    rw [chE, reciprocity _ _ _ (by simp)]
    exact pr_one E
  have onceC : pr (fun c : C => σ.character c.1) 1 = 1 := by
    rw [resC, reciprocity _ _ _ (by simp)]
    exact pr_one _
  -- `Z` acts trivially on the induced space
  have Ztriv (z : G) (hz : z ∈ Z) (f : coindV E.subtype (Representation.trivial ℂ E ℂ)) :
      σ z f = f := by
    ext g
    change f.1 (g * z) = f.1 g
    rw [Zcomm z hz g]
    exact f.2 ⟨z, ZE z hz⟩ g
  -- subtract the other constituents
  obtain ⟨F, hF, e⟩ := subtract C P h1 h2 S.isPGroup σ onceG onceC fun c hc hc' =>
    Ztriv c ⟨hc, Subgroup.mem_centralizer_iff.mpr hc'⟩
  rw [e, chE]
  exact sub_mem (AddSubgroup.subset_closure ⟨E, Etop, 1, chars_one, rfl⟩) hF
end Step3

section Step4
/-- Characters induced from elementary subgroups. -/
def FromElementary (G : Type u) [Group G] [Finite G] : Set (G → ℂ) :=
  {f | ∃ E : Subgroup G, Elementary E ∧ ∃ φ ∈ Chars ℂ E, f = ind E.subtype φ}

/-- A combination for the constant `1` on `H`, multiplied by a character of `H` and induced. -/
lemma lift {G : Type u} [Group G] [Finite G] (H : Subgroup G)
    (h : (1 : H → ℂ) ∈ AddSubgroup.closure (FromElementary H)) {φ : H → ℂ} (hφ : φ ∈ Chars ℂ H) :
    ind H.subtype φ ∈ AddSubgroup.closure (FromElementary G) := by
  have h1 : φ ∈ AddSubgroup.closure (FromElementary H) := by
    have key : ∀ f ∈ AddSubgroup.closure (FromElementary H),
        φ * f ∈ AddSubgroup.closure (FromElementary H) := by
      intro f hf
      induction hf using AddSubgroup.closure_induction with
      | mem f hf =>
        obtain ⟨E, hE, ψ, hψ, rfl⟩ := hf
        refine AddSubgroup.subset_closure ⟨E, hE, _, chars_mul (chars_comp E.subtype hφ) hψ, ?_⟩
        exact mul_ind _ _ _ fun g x => virt_conj (AddSubgroup.subset_closure hφ) g x
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
      | neg a _ ha => rw [mul_neg]; exact neg_mem ha
    simpa using key 1 h
  refine ind_closure H.subtype (fun f hf => ?_) h1
  obtain ⟨E, hE, ψ, hψ, rfl⟩ := hf
  rw [ind_map]
  let e := E.equivMapOfInjective H.subtype H.subtype_injective
  exact AddSubgroup.subset_closure ⟨E.map H.subtype,
    hE.of_injective e.symm.toMonoidHom e.symm.injective, _, chars_comp e.symm.toMonoidHom hψ, rfl⟩

/-- Step 4, for almost elementary groups: repeat the third step. -/
lemma one_mem_almost (n : ℕ) : ∀ (H : Type u) [Group H] [Finite H], Almost H → Nat.card H = n →
    (1 : H → ℂ) ∈ AddSubgroup.closure (FromElementary H) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H _ _ hH hn
  by_cases hE : Elementary H
  · refine AddSubgroup.subset_closure ⟨⊤, hE.of_injective _ (⊤ : Subgroup H).subtype_injective, 1,
      chars_one, ?_⟩
    exact (ind_top 1 (by simp)).symm
  · have := one_mem_proper hH hE
    refine (AddSubgroup.closure_le _).mpr ?_ this
    rintro _ ⟨K, hK, φ, hφ, rfl⟩
    refine lift K (ih _ ?_ K (hH.of_injective _ K.subtype_injective) rfl) hφ
    rw [← hn]
    exact lt_of_le_of_ne (Subgroup.card_le_card_group K) fun h => hK (K.card_eq_iff_eq_top.mp h)

/-- The characters of `G` of the form `Ind_E^G λ` with `E` elementary and `λ` of degree `1` generate
the characters of an elementary group. -/
lemma elementary_monomial {E : Type u} [Group E] [Finite E] (hE : Elementary E) :
    Virt ℂ E ≤ AddSubgroup.closure (LinInd (G := E) fun H => Elementary H) := by
  have := hE.nilpotent
  rw [virt_eq]
  refine AddSubgroup.closure_mono ?_
  rintro _ ⟨n, ρ, _, rfl⟩
  obtain ⟨H, L, ⟨e⟩⟩ := monomial E _ ρ
  exact ⟨H, hE.of_injective _ H.subtype_injective, L, (char_iso e).symm⟩

/-- `grp.induction.brauer.proof`. Every character of a finite group is a sum with integer
coefficients of characters `Ind_E^G λ` with elementary subgroups `E` and characters `λ` of degree
`1`. -/
theorem brauer {G : Type u} [Group G] [Finite G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ρ.character ∈ AddSubgroup.closure (LinInd fun E : Subgroup G => Elementary E) := by
  -- the constant `1`, from almost elementary subgroups to elementary ones
  have one : (1 : G → ℂ) ∈ AddSubgroup.closure (FromElementary G) := by
    refine (AddSubgroup.closure_le _).mpr ?_ (one_mem_perm (G := G))
    rintro _ ⟨H, hH, rfl⟩
    exact lift H (one_mem_almost _ H hH rfl) chars_one
  -- multiply by the character
  have hρ : ρ.character ∈ AddSubgroup.closure (FromElementary G) := by
    have key : ∀ f ∈ AddSubgroup.closure (FromElementary G),
        ρ.character * f ∈ AddSubgroup.closure (FromElementary G) := by
      intro f hf
      induction hf using AddSubgroup.closure_induction with
      | mem f hf =>
        obtain ⟨E, hE, ψ, hψ, rfl⟩ := hf
        refine AddSubgroup.subset_closure
          ⟨E, hE, _, chars_mul (chars_comp E.subtype (char_mem ρ)) hψ, ?_⟩
        exact mul_ind _ _ _ fun g x => ρ.char_conj x g
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
      | neg a _ ha => rw [mul_neg]; exact neg_mem ha
    simpa using key 1 one
  -- characters of elementary groups are induced from characters of degree one
  refine (AddSubgroup.closure_le _).mpr ?_ hρ
  rintro _ ⟨E, hE, φ, hφ, rfl⟩
  refine ind_closure E.subtype (fun f hf => ?_)
    (elementary_monomial hE (AddSubgroup.subset_closure hφ))
  obtain ⟨H, hH, L, rfl⟩ := hf
  rw [coind_character, ind_map]
  let e := H.equivMapOfInjective E.subtype E.subtype_injective
  exact AddSubgroup.subset_closure ⟨H.map E.subtype,
    hH.of_injective e.symm.toMonoidHom e.symm.injective, L.comp e.symm.toMonoidHom,
    coind_character _ _⟩
end Step4
end Arche.Lessons.Induction.Brauer
