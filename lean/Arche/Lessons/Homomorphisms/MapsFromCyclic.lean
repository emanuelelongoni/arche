import Mathlib
import Arche.Lessons.Cosets.CentreAndCentralisers
import Arche.Lessons.Foundations.GeneratedSubgroup

namespace Arche.Lessons.Homomorphisms.MapsFromCyclic

section Principal

open Subgroup
variable {G H : Type*} [Group G] [Group H]

-- determined-on-generators.proof-equaliser-subgroup
def agreementSubgroup (f g : G →* H) : Subgroup G where
  carrier := {x | f x = g x}
  one_mem' := by change f 1 = g 1; rw [map_one, map_one]
  mul_mem' {x y} hx hy := by
    change f x = g x at hx
    change f y = g y at hy
    change f (x*y) = g (x*y)
    rw [map_mul, map_mul, hx, hy]
  inv_mem' {x} hx := by
    change f x = g x at hx
    change f x⁻¹ = g x⁻¹
    rw [map_inv, map_inv, hx]

theorem agreementOnClosureBySubgroup (f g : G →* H) (S : Set G)
    (h : Set.EqOn f g S) : Set.EqOn f g (closure S) :=
  fun _ hx => (closure_le (agreementSubgroup f g)).mpr h hx

theorem equalOnGenerators (f g : G →* H) (S : Set G) (gen : closure S = ⊤)
    (h : Set.EqOn f g S) : f = g := by
  ext x
  exact agreementOnClosureBySubgroup f g S h (by rw [gen]; trivial : x ∈ closure S)

-- determined-on-generators.proof-evaluate-words
private def signedValue {S : Set G} (l : S × Bool) : G :=
  if l.2 then (l.1 : G)⁻¹ else l.1

private def signedImage {S : Set G} (f : G →* H) (l : S × Bool) : H :=
  if l.2 then (f l.1)⁻¹ else f l.1

theorem evaluateSignedWord (f : G →* H) (S : Set G) (w : List (S × Bool)) :
    f (w.map signedValue).prod = (w.map (signedImage f)).prod := by
  induction w using List.reverseRecOn with
  | nil => exact map_one f
  | append_singleton w l ih =>
    simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, map_mul, ih]
    obtain ⟨s, b⟩ := l
    cases b <;> simp [signedValue, signedImage]

theorem agreementOnClosureByWords (f g : G →* H) (S : Set G)
    (h : Set.EqOn f g S) : Set.EqOn f g (closure S) := by
  intro x hx
  rw [Arche.Lessons.Foundations.GeneratedSubgroup.closureIsWords] at hx
  obtain ⟨w, hw⟩ := hx
  change (w.map signedValue).prod = x at hw
  rw [← hw, evaluateSignedWord, evaluateSignedWord]
  congr 1
  apply List.map_congr_left
  rintro ⟨s,b⟩ _
  cases b <;> simp [signedImage, h s.property]

theorem agreementSetEqualsItsClosure (f g : G →* H) :
    {x | f x = g x} = (closure {x | f x = g x} : Set G) :=
  Set.Subset.antisymm subset_closure (agreementOnClosureByWords f g _ (fun _ hx => hx))

-- homs-from-cyclic.proof-exponents-agree
private abbrev Compatible (a : G) (h : H) := orderOf a = 0 ∨ h ^ orderOf a = 1

private theorem matchingExponents (a : G) (h : H) (condition : Compatible a h)
    {k l : ℤ} (e : a ^ k = a ^ l) : h ^ k = h ^ l := by
  have zero : a ^ (k-l) = 1 := by rw [zpow_sub, e, mul_inv_cancel]
  rcases condition with infinite | finite
  · have dvd := orderOf_dvd_iff_zpow_eq_one.mpr zero
    rw [infinite, Nat.cast_zero, zero_dvd_iff] at dvd
    rw [sub_eq_zero.mp dvd]
  · obtain ⟨q,hq⟩ := orderOf_dvd_iff_zpow_eq_one.mpr zero
    have hz : h ^ (k-l) = 1 := by
      rw [hq, zpow_mul, zpow_natCast, finite, one_zpow]
    calc
      h^k = h^(k-l)*h^l := by rw [← zpow_add]; congr 1; omega
      _ = h^l := by rw [hz, one_mul]

private theorem isPower (a : G) (gen : zpowers a = ⊤) (x : G) :
    ∃ k : ℤ, a ^ k = x :=
  mem_zpowers_iff.mp (by rw [gen]; trivial : x ∈ zpowers a)

noncomputable def byMatchingExponents (a : G) (gen : zpowers a = ⊤) (h : H)
    (condition : Compatible a h) : G →* H := by
  let value := fun x => h ^ (isPower a gen x).choose
  have atPower (k : ℤ) : value (a^k) = h^k :=
    matchingExponents a h condition (isPower a gen (a^k)).choose_spec
  refine { toFun := value, map_one' := ?_, map_mul' := ?_ }
  · simpa only [zpow_zero] using atPower 0
  · intro x y
    obtain ⟨k, rfl⟩ := isPower a gen x
    obtain ⟨l, rfl⟩ := isPower a gen y
    rw [← zpow_add, atPower, atPower, atPower, zpow_add]

theorem byMatchingExponents_apply (a : G) (gen : zpowers a = ⊤) (h : H)
    (condition : Compatible a h) (k : ℤ) :
    byMatchingExponents a gen h condition (a^k) = h^k :=
  matchingExponents a h condition (isPower a gen (a^k)).choose_spec

theorem homDeterminedByGenerator (a : G) (gen : zpowers a = ⊤) (f g : G →* H)
    (eq : f a = g a) : f = g := by
  ext x
  obtain ⟨k, rfl⟩ := isPower a gen x
  rw [map_zpow, map_zpow, eq]

theorem generatorImageCondition (a : G) (f : G →* H) :
    (f a)^orderOf a = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]

-- homs-from-cyclic.proof-normal-form
private noncomputable def naturalNormalForm (a : G) (gen : zpowers a = ⊤)
    (positive : 0 < orderOf a) : Fin (orderOf a) ≃ G :=
  Equiv.ofBijective (fun k : Fin (orderOf a) => a ^ k.val) (by
    constructor
    · intro k l e
      exact Fin.ext (pow_injOn_Iio_orderOf k.isLt l.isLt e)
    · intro x
      obtain ⟨z, rfl⟩ := isPower a gen x
      have npos : (0 : ℤ) < orderOf a := by exact_mod_cast positive
      have hz := Int.emod_nonneg z (ne_of_gt npos)
      have hlt := Int.emod_lt_of_pos z npos
      refine ⟨⟨(z % (orderOf a : ℤ)).toNat, ?_⟩, ?_⟩
      · exact_mod_cast (Int.toNat_of_nonneg hz).symm ▸ hlt
      · change a ^ (z % (orderOf a : ℤ)).toNat = a ^ z
        rw [← zpow_natCast, Int.toNat_of_nonneg hz, zpow_mod_orderOf])

noncomputable def byNormalFormCarry (a : G) (gen : zpowers a = ⊤) (positive : 0 < orderOf a)
    (h : H) (hh : h ^ orderOf a = 1) : G →* H := by
  let e := naturalNormalForm a gen positive
  let value := fun x => h ^ (e.symm x).val
  have atPower (k : Fin (orderOf a)) : value (a ^ k.val) = h ^ k.val := by
    change h ^ (e.symm (e k)).val = h ^ k.val
    rw [e.symm_apply_apply]
  refine { toFun := value, map_one' := ?_, map_mul' := ?_ }
  · simpa only [pow_zero] using atPower ⟨0, positive⟩
  · intro x y
    obtain ⟨r, rfl⟩ := e.surjective x
    obtain ⟨s, rfl⟩ := e.surjective y
    change value (a ^ r.val * a ^ s.val) = value (a ^ r.val) * value (a ^ s.val)
    rw [← pow_add, atPower r, atPower s, ← pow_add]
    by_cases small : r.val + s.val < orderOf a
    · exact atPower ⟨_, small⟩
    · let k := r.val+s.val-orderOf a
      have bound : k < orderOf a := by dsimp [k]; omega
      have carry : r.val+s.val = k+orderOf a := by dsimp [k]; omega
      rw [carry, pow_add a, pow_orderOf_eq_one, mul_one, pow_add h, hh, mul_one]
      exact atPower ⟨k, bound⟩

theorem byNormalFormCarry_generator (a : G) (gen : zpowers a = ⊤)
    (positive : 0 < orderOf a) (h : H) (hh : h ^ orderOf a = 1) :
    byNormalFormCarry a gen positive h hh a = h := by
  let e := naturalNormalForm a gen positive
  change h ^ (e.symm a).val = h
  by_cases hn : orderOf a = 1
  · have one : (e.symm a).val = 0 := by
      have bound := (e.symm a).isLt
      omega
    rw [one, pow_zero]
    simpa only [hn, pow_one] using hh.symm
  · have hlt : 1 < orderOf a := by omega
    have eh : e ⟨1,hlt⟩ = a := pow_one a
    have hs : e.symm a = ⟨1,hlt⟩ := (congrArg e.symm eh.symm).trans (e.symm_apply_apply _)
    rw [hs]
    exact pow_one h

-- homs-from-cyclic.proof-graph-subgroup
private theorem graphCoordinates (a : G) (h : H) (x : G) (y : H) :
    (x,y) ∈ zpowers (a,h) ↔ ∃ k : ℤ, a^k = x ∧ h^k = y := by
  rw [mem_zpowers_iff]
  constructor
  · rintro ⟨k,e⟩
    exact ⟨k, congrArg Prod.fst e, congrArg Prod.snd e⟩
  · rintro ⟨k,hx,hy⟩
    exact ⟨k, Prod.ext hx hy⟩

private theorem graphVerticalTrivial (a : G) (h : H) (condition : Compatible a h)
    {z : H} (hz : ((1 : G),z) ∈ zpowers (a,h)) : z = 1 := by
  obtain ⟨k,hx,hy⟩ := (graphCoordinates a h 1 z).mp hz
  have e : a^k = a^(0 : ℤ) := by rw [hx, zpow_zero]
  rw [← hy, matchingExponents a h condition e, zpow_zero]

private theorem graphUnique (a : G) (h : H) (condition : Compatible a h)
    (x : G) (y y' : H) (hy : (x,y) ∈ zpowers (a,h)) (hy' : (x,y') ∈ zpowers (a,h)) :
    y = y' := by
  have vertical := (zpowers (a,h)).mul_mem ((zpowers (a,h)).inv_mem hy) hy'
  change (x⁻¹*x,y⁻¹*y') ∈ zpowers (a,h) at vertical
  rw [inv_mul_cancel] at vertical
  exact inv_mul_eq_one.mp (graphVerticalTrivial a h condition vertical)

noncomputable def byGraphSubgroup (a : G) (gen : zpowers a = ⊤)
    (h : H) (condition : Compatible a h) : G →* H := by
  have column (x : G) : ∃ y : H, (x,y) ∈ zpowers (a,h) := by
    obtain ⟨k,hk⟩ := isPower a gen x
    exact ⟨h^k, (graphCoordinates a h x (h^k)).mpr ⟨k,hk,rfl⟩⟩
  exact { toFun := fun x => (column x).choose
          map_one' := graphUnique a h condition 1 _ _ (column 1).choose_spec (one_mem _)
          map_mul' := fun x y => graphUnique a h condition (x*y) _ _ (column (x*y)).choose_spec
            ((zpowers (a,h)).mul_mem (column x).choose_spec (column y).choose_spec) }

theorem byGraphSubgroup_generator (a : G) (gen : zpowers a = ⊤)
    (h : H) (condition : Compatible a h) : byGraphSubgroup a gen h condition a = h := by
  apply graphUnique a h condition a
  · exact (Exists.choose_spec (p := fun y : H => (a,y) ∈ zpowers (a,h)) _)
  · exact (graphCoordinates a h a h).mpr ⟨1, zpow_one a, zpow_one h⟩

theorem subgroupOfProductIsGraphIff (P : Subgroup (G × H)) :
    (∃ f : G →* H, P = f.graph) ↔
      (∀ x : G, ∃ y : H, (x,y) ∈ P) ∧ (∀ y : H, ((1 : G),y) ∈ P → y = 1) := by
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨fun x => ⟨f x,rfl⟩, fun y hy => by
      change f 1 = y at hy
      rw [map_one] at hy
      exact hy.symm⟩
  · rintro ⟨covers,vertical⟩
    have unique (x : G) (y z : H) (hy : (x,y) ∈ P) (hz : (x,z) ∈ P) : y = z := by
      have prod := P.mul_mem (P.inv_mem hy) hz
      change (x⁻¹*x,y⁻¹*z) ∈ P at prod
      rw [inv_mul_cancel] at prod
      exact inv_mul_eq_one.mp (vertical _ prod)
    let f : G →* H :=
      { toFun := fun x => (covers x).choose
        map_one' := unique 1 _ _ (covers 1).choose_spec P.one_mem
        map_mul' := fun x y => unique (x*y) _ _ (covers (x*y)).choose_spec
          (P.mul_mem (covers x).choose_spec (covers y).choose_spec) }
    refine ⟨f, Subgroup.ext ?_⟩
    rintro ⟨x,y⟩
    change (x,y) ∈ P ↔ f x = y
    refine ⟨fun h => unique x _ y (covers x).choose_spec h, fun h => ?_⟩
    rw [← h]
    exact (covers x).choose_spec

-- counting-homs-from-cyclic.proof-read-off
noncomputable def generatorImageEquiv (a : G) (gen : zpowers a = ⊤) :
    (G →* H) ≃ {h : H // h ^ orderOf a = 1} where
  toFun f := ⟨f a, generatorImageCondition a f⟩
  invFun h := byMatchingExponents a gen h.val (Or.inr h.property)
  left_inv f := by
    apply homDeterminedByGenerator a gen
    simpa only [zpow_one] using byMatchingExponents_apply a gen (f a)
      (Or.inr (generatorImageCondition a f)) 1
  right_inv h := by
    apply Subtype.ext
    simpa only [zpow_one] using byMatchingExponents_apply a gen h.val
      (Or.inr h.property) 1

noncomputable def integerMapEquiv :
    (Multiplicative ℤ →* H) ≃ H := by
  let a := Multiplicative.ofAdd (1 : ℤ)
  have gen : zpowers a = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro x
    exact mem_zpowers_iff.mpr ⟨Multiplicative.toAdd x, by
      change Multiplicative.ofAdd (Multiplicative.toAdd x * 1) = x
      rw [mul_one]
      rfl⟩
  have infinite : orderOf a = 0 := by
    rw [orderOf_eq_zero_iff']
    intro n positive eq
    change Multiplicative.ofAdd ((n : ℤ) * 1) = Multiplicative.ofAdd 0 at eq
    change (n : ℤ) * 1 = 0 at eq
    omega
  exact (generatorImageEquiv a gen).trans {
    toFun := Subtype.val
    invFun := fun h => ⟨h, by rw [infinite, pow_zero]⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem rangeIsGeneratedByImage (a : G) (gen : zpowers a = ⊤) (f : G →* H) :
    f.range = zpowers (f a) := by
  ext h
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨k, rfl⟩ := isPower a gen x
    exact mem_zpowers_iff.mpr ⟨k, (map_zpow f a k).symm⟩
  · intro hx
    obtain ⟨k,hk⟩ := mem_zpowers_iff.mp hx
    exact ⟨a^k, (map_zpow f a k).trans hk⟩

theorem finiteCyclicInjectiveIffImageOrder [Finite G] (a : G) (gen : zpowers a = ⊤)
    (f : G →* H) :
    Function.Injective f ↔ orderOf (f a) = orderOf a := by
  let f₀ : G → f.range := fun x => ⟨f x, ⟨x,rfl⟩⟩
  have surj : Function.Surjective f₀ := fun ⟨_,⟨x,hx⟩⟩ => ⟨x, Subtype.ext hx⟩
  have inj : Function.Injective f ↔ Function.Injective f₀ :=
    ⟨fun h _ _ e => h (congrArg Subtype.val e), fun h _ _ e => h (Subtype.ext e)⟩
  have fin : Finite f.range := Finite.of_surjective f₀ surj
  let := Fintype.ofFinite G
  let := Fintype.ofFinite f.range
  have count : Fintype.card f.range = orderOf (f a) := by
    rw [← Nat.card_eq_fintype_card, rangeIsGeneratedByImage a gen f, Nat.card_zpowers]
  have sourceCount : Fintype.card G = orderOf a := by
    rw [orderOf_eq_card_of_zpowers_eq_top gen, Nat.card_eq_fintype_card]
  rw [inj, ← count, ← sourceCount]
  exact ⟨fun injective => (Fintype.card_congr (Equiv.ofBijective f₀ ⟨injective,surj⟩)).symm,
    fun eq => ((Fintype.bijective_iff_surjective_and_card f₀).mpr ⟨surj, eq.symm⟩).1⟩

-- homs-between-cyclic.proof-solve-the-congruence
theorem cyclicCongruence (m n t : ℕ) (hn : 0 < n) :
    n ∣ t*m ↔ n / (m.gcd n) ∣ t := by
  let d := m.gcd n
  let m' := m/d
  let n' := n/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_right m hn
  have hm : d*m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have hnn : d*n' = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have coprime : n'.Coprime m' := (Nat.coprime_div_gcd_div_gcd hd).symm
  change n ∣ t*m ↔ n' ∣ t
  calc
    n ∣ t*m ↔ d*n' ∣ d*(t*m') := by
      rw [← hnn, ← hm]
      rw [show t * (d*m') = d * (t*m') by ring]
    _ ↔ n' ∣ t*m' := Nat.mul_dvd_mul_iff_left hd
    _ ↔ n' ∣ t := ⟨fun h => coprime.dvd_of_dvd_mul_right h, fun h => dvd_mul_of_dvd_left h _⟩

noncomputable def cyclicRootsByCongruence (c : H) (gen : zpowers c = ⊤)
    (positive : 0 < orderOf c) (m : ℕ) :
    Fin (m.gcd (orderOf c)) ≃ {h : H // h^m = 1} := by
  let n := orderOf c
  let d := m.gcd n
  let b := n/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_right m positive
  have mul : d*b = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have hb : 0 < b := Nat.pos_of_ne_zero fun hz => by
    exact (ne_of_gt positive) (by simpa only [hz, mul_zero] using mul.symm)
  have root (t : ℕ) : (c^t)^m = 1 ↔ b ∣ t := by
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one]
    exact cyclicCongruence m n t positive
  let encode : Fin d → {h : H // h^m = 1} := fun j =>
    ⟨c ^ (j.val*b), (root _).mpr ⟨j.val, Nat.mul_comm _ _⟩⟩
  have bound (j : Fin d) : j.val * b < n := by
    rw [← mul]
    exact Nat.mul_lt_mul_of_pos_right j.isLt hb
  refine Equiv.ofBijective encode ⟨?_, ?_⟩
  · intro j k eq
    have val := congrArg Subtype.val eq
    have same := pow_injOn_Iio_orderOf (bound j) (bound k) val
    exact Fin.ext ((Nat.mul_left_inj (ne_of_gt hb)).mp same)
  · intro ⟨x,hx⟩
    obtain ⟨t, rfl⟩ := (naturalNormalForm c gen positive).surjective x
    change (c^t.val)^m = 1 at hx
    obtain ⟨j,hj⟩ := (root t.val).mp hx
    have js : j < d := by
      have ht := t.isLt
      change t.val < n at ht
      rw [hj, ← mul, Nat.mul_comm d b] at ht
      exact Nat.lt_of_mul_lt_mul_left ht
    exact ⟨⟨j,js⟩, Subtype.ext (congrArg (fun k : ℕ => c^k) (hj.trans (Nat.mul_comm _ _)).symm)⟩

-- homs-between-cyclic.proof-unique-subgroup
theorem cyclicHasUniqueSubgroupOfDivisorOrder [IsCyclic H] [Finite H]
    {d : ℕ} (dvd : d ∣ Nat.card H) : ∃! D : Subgroup H, Nat.card D = d := by
  obtain ⟨c, hc⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  let D := zpowers (c^(orderOf c / d))
  refine ⟨D, ?_, ?_⟩
  · have hs : orderOf c ≠ 0 := by rw [hc]; exact ne_of_gt Nat.card_pos
    change Nat.card (zpowers (c^(orderOf c / d))) = d
    rw [Nat.card_zpowers, orderOf_pow_orderOf_div hs (hc ▸ dvd)]
  · intro E he
    apply IsCyclic.subgroup_eq_iff_card_eq.mpr
    change Nat.card E = Nat.card (zpowers (c^(orderOf c / d)))
    have hd : d ∣ orderOf c := hc ▸ dvd
    have hcne : orderOf c ≠ 0 := by rw [hc]; exact ne_of_gt Nat.card_pos
    rw [Nat.card_zpowers, orderOf_pow_orderOf_div hcne hd, he]

theorem cyclicRootsByUniqueSubgroup [IsCyclic H] [Finite H] (m : ℕ)
    (D : Subgroup H) (size : Nat.card D = m.gcd (Nat.card H)) :
    {x : H | x^m = 1} = D := by
  ext x
  constructor
  · intro hx
    have hx' : x^m = 1 := hx
    have hd := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hx') (orderOf_dvd_natCard x)
    obtain ⟨E, hE, _⟩ := cyclicHasUniqueSubgroupOfDivisorOrder (H := D) (size.symm ▸ hd)
    have cardAmbient : Nat.card (E.map D.subtype) = orderOf x :=
      (Nat.card_congr (E.equivMapOfInjective D.subtype Subtype.val_injective).toEquiv).symm.trans hE
    have same : E.map D.subtype = zpowers x := by
      apply IsCyclic.subgroup_eq_iff_card_eq.mpr
      rwa [Nat.card_zpowers]
    have xm : x ∈ E.map D.subtype := same.symm ▸ mem_zpowers x
    obtain ⟨z,_,e⟩ := xm
    exact e ▸ z.property
  · intro hx
    obtain ⟨g, generates⟩ := IsCyclic.exists_generator (α := D)
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (generates (⟨x,hx⟩ : D))
    have hg : g ^ Nat.card D = 1 := by
      rw [← orderOf_eq_card_of_forall_mem_zpowers generates, pow_orderOf_eq_one]
    have hxDsub : (⟨x,hx⟩ : D) ^ Nat.card D = 1 := by
      rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hg, one_zpow]
    have hxD : x ^ Nat.card D = 1 := congrArg Subtype.val hxDsub
    have vd := Nat.gcd_dvd_left m (Nat.card H)
    rw [← size] at vd
    obtain ⟨j,rfl⟩ := vd
    change x ^ (Nat.card D * j) = 1
    rw [pow_mul, hxD, one_pow]

theorem cyclicHomCountByUniqueSubgroup [IsCyclic H] [Finite H]
    (a : G) (gen : zpowers a = ⊤) :
    Nat.card (G →* H) = Nat.gcd (orderOf a) (Nat.card H) := by
  let m := orderOf a
  obtain ⟨D, hD, _⟩ := cyclicHasUniqueSubgroupOfDivisorOrder (H := H)
    (Nat.gcd_dvd_right m (Nat.card H))
  rw [Nat.card_congr (generatorImageEquiv a gen)]
  change Nat.card {x : H // x ∈ {y : H | y^m = 1}} = _
  rw [cyclicRootsByUniqueSubgroup m D hD]
  exact hD

theorem cyclicHomCountByCongruence (a : G) (gen : zpowers a = ⊤)
    (c : H) (targetGen : zpowers c = ⊤) (positive : 0 < orderOf c) :
    Nat.card (G →* H) = Nat.gcd (orderOf a) (orderOf c) := by
  let e := (generatorImageEquiv (H := H) a gen).trans
    (cyclicRootsByCongruence c targetGen positive (orderOf a)).symm
  rw [Nat.card_congr e, Nat.card_fin]

private def cyclicPowerMap (c : H) (gen : zpowers c = ⊤) (k : ℕ) : H →* H where
  toFun x := x^k
  map_one' := one_pow _
  map_mul' x y := by
    obtain ⟨i, rfl⟩ := isPower c gen x
    obtain ⟨j, rfl⟩ := isPower c gen y
    exact ((Commute.refl c).zpow_zpow i j).mul_pow _

theorem cyclicPowersCompose (c : H) (gen : zpowers c = ⊤) (k l : ℕ) :
    (cyclicPowerMap c gen k).comp (cyclicPowerMap c gen l) = cyclicPowerMap c gen (k*l) := by
  ext x
  change (x^l)^k = x^(k*l)
  rw [← pow_mul, Nat.mul_comm l k]

theorem cyclicEndomorphismsByTheirGenerator (c : H) (gen : zpowers c = ⊤)
    (positive : 0 < orderOf c) :
    Function.Bijective (fun k : Fin (orderOf c) => cyclicPowerMap c gen k.val) := by
  constructor
  · intro j k eq
    exact Fin.ext (pow_injOn_Iio_orderOf j.isLt k.isLt
      (congrArg (fun f : H →* H => f c) eq))
  · intro f
    obtain ⟨k, hk⟩ := (naturalNormalForm c gen positive).surjective (f c)
    exact ⟨k, homDeterminedByGenerator c gen (cyclicPowerMap c gen k.val) f hk⟩

theorem cyclicEndomorphismsByCounting (c : H) [IsCyclic H] [Finite H]
    (gen : zpowers c = ⊤) :
    Function.Bijective (fun k : Fin (orderOf c) => cyclicPowerMap c gen k.val) := by
  have count : Nat.card (H →* H) = orderOf c := by
    rw [cyclicHomCountByUniqueSubgroup c gen, ← orderOf_eq_card_of_zpowers_eq_top gen, Nat.gcd_self]
  classical
  let : Finite (H →* H) :=
    Finite.of_injective (fun f : H →* H => (f : H → H)) DFunLike.coe_injective
  let : Fintype (H →* H) := Fintype.ofFinite _
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, ?_⟩
  · intro j k eq
    exact Fin.ext (pow_injOn_Iio_orderOf j.isLt k.isLt
      (congrArg (fun f : H →* H => f c) eq))
  · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, count]

theorem cyclicPowersDependOnResidue (c : H) (gen : zpowers c = ⊤) {k l : ℕ}
    (eq : k ≡ l [MOD orderOf c]) :
    cyclicPowerMap c gen k = cyclicPowerMap c gen l := by
  apply homDeterminedByGenerator c gen
  exact pow_eq_pow_iff_modEq.mpr eq

theorem abelianRootsFormSubgroup {A : Type*} [CommGroup A] (m : ℕ) :
    ∃ D : Subgroup A, (D : Set A) = {x : A | x^m = 1} := by
  refine ⟨{ carrier := {x : A | x^m = 1}
            one_mem' := one_pow m
            mul_mem' := ?_
            inv_mem' := ?_ }, rfl⟩
  · intro x y hx hy
    change x^m = 1 at hx
    change y^m = 1 at hy
    change (x*y)^m = 1
    rw [mul_pow, hx, hy, mul_one]
  · intro x hx
    change x^m = 1 at hx
    change x⁻¹^m = 1
    rw [inv_pow, hx, inv_one]

end Principal

section

open Finset Subgroup

private abbrev McExampleC (n : ℕ) := Multiplicative (ZMod n)
private abbrev McExampleS3 := Equiv.Perm (Fin 3)
private def mcExampleA (n : ℕ) : McExampleC n := Multiplicative.ofAdd 1
private def mcExampleT : McExampleS3 := Equiv.swap 0 1
private def mcExampleU : McExampleS3 := Equiv.swap 0 2
private def mcExampleV : McExampleS3 := Equiv.swap 1 2
private def mcExampleP : McExampleS3 := mcExampleT * mcExampleV

private def mcExampleIntHom {G : Type*} [Group G] (a : G) : Multiplicative ℤ →* G where
  toFun k := a ^ k.toAdd
  map_one' := zpow_zero _
  map_mul' x y := by
    change a ^ (x.toAdd + y.toAdd) = a ^ x.toAdd * a ^ y.toAdd
    exact zpow_add _ _ _

private theorem mcExampleIntValue {G : Type*} [Group G] (f : Multiplicative ℤ →* G) (k : ℤ) :
    f (Multiplicative.ofAdd k) = f (Multiplicative.ofAdd (1 : ℤ)) ^ k := by
  have represents : (Multiplicative.ofAdd (1 : ℤ)) ^ k = Multiplicative.ofAdd k := by
    change (k • (1 : ℤ)) = k
    simp
  rw [← represents, map_zpow]

private def mcExampleIntEquiv {G : Type*} [Group G] : (Multiplicative ℤ →* G) ≃ G where
  toFun f := f (Multiplicative.ofAdd (1 : ℤ))
  invFun := mcExampleIntHom
  left_inv f := MonoidHom.ext fun n => (mcExampleIntValue f n.toAdd).symm
  right_inv a := zpow_one a

private theorem mcExamplePowOfMod {G : Type*} [Group G] {n : ℕ} (a : G) (an : a ^ n = 1) (k : ℕ) :
    a ^ (k % n) = a ^ k := by
  have d := orderOf_dvd_iff_pow_eq_one.mpr an
  calc
    a ^ (k % n) = a ^ ((k % n) % orderOf a) := (pow_mod_orderOf _ _).symm
    _ = a ^ (k % orderOf a) := by rw [Nat.mod_mod_of_dvd _ d]
    _ = a ^ k := pow_mod_orderOf _ _

private def mcExampleCyclicHom {G : Type*} [Group G] (n : ℕ) [NeZero n] (a : G) (an : a ^ n = 1) :
    McExampleC n →* G where
  toFun k := a ^ k.toAdd.val
  map_one' := by
    change a ^ (0 : ZMod n).val = 1
    rw [ZMod.val_zero, pow_zero]
  map_mul' x y := by
    change a ^ (x.toAdd + y.toAdd).val = a ^ x.toAdd.val * a ^ y.toAdd.val
    rw [ZMod.val_add, ← pow_add]
    exact mcExamplePowOfMod a an _

private theorem mcExampleCyclicValue {G : Type*} [Group G] {n : ℕ} [NeZero n]
    (f : McExampleC n →* G) (k : McExampleC n) : f k = f (mcExampleA n) ^ k.toAdd.val := by
  have cast (m : ℕ) : (mcExampleA n) ^ m = Multiplicative.ofAdd (m : ZMod n) := by
    change (m • (1 : ZMod n)) = (m : ZMod n)
    simp
  rw [← map_pow, cast, ZMod.natCast_zmod_val]
  rfl

private theorem mcExampleGeneratorPower (n : ℕ) [NeZero n] : mcExampleA n ^ n = 1 := by
  change n • (1 : ZMod n) = 0
  simp [nsmul_eq_mul]

private def mcExampleCyclicEquiv {G : Type*} [Group G] (n : ℕ) [NeZero n] :
    (McExampleC n →* G) ≃ {a : G // a ^ n = 1} where
  toFun f := ⟨f (mcExampleA n), by rw [← map_pow, mcExampleGeneratorPower, map_one]⟩
  invFun h := mcExampleCyclicHom n h.val h.property
  left_inv f := MonoidHom.ext fun k => by
    change f (mcExampleA n) ^ k.toAdd.val = f k
    exact (mcExampleCyclicValue f k).symm
  right_inv a := Subtype.ext (by
    change a.val ^ (1 : ZMod n).val = a.val
    by_cases h : n = 1
    · subst n
      have eq : a.val = 1 := by simpa using a.property
      rw [eq, one_pow]
    · rw [ZMod.val_one'' h, pow_one])

theorem mapsFromCyclicIntegerOpening :
    Nat.card (Multiplicative ℤ →* McExampleS3) = 6 ∧
    (∀ n : ℤ, mcExampleIntHom mcExampleP (Multiplicative.ofAdd n) = 1 ↔ (3 : ℤ) ∣ n) ∧
    ((mcExampleIntHom mcExampleP).range : Set McExampleS3) = ({1, mcExampleP, mcExampleP⁻¹} : Set McExampleS3) ∧
    ∀ k : ℤ, k • (1 : ℤ) = 0 ↔ k = 0 := by
  have orderP : orderOf mcExampleP = 3 := orderOf_eq_prime (p := 3) (by decide) (by decide)
  refine ⟨(Nat.card_congr mcExampleIntEquiv).trans (Nat.card_eq_fintype_card.trans (by decide)), ?_, ?_, ?_⟩
  · intro n
    change mcExampleP ^ n = 1 ↔ _
    rw [zpow_eq_one_iff_modEq, orderP, Int.modEq_zero_iff_dvd]
    rfl
  · ext x
    change (∃ n : Multiplicative ℤ, mcExampleP ^ n.toAdd = x) ↔ _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, rfl⟩
      rw [← zpow_mod_orderOf mcExampleP, orderP]
      have h₀ : 0 ≤ n.toAdd % 3 := Int.emod_nonneg _ (by decide)
      have h₁ : n.toAdd % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
      interval_cases h : n.toAdd % 3
      · exact Or.inl (by decide)
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr (by decide))
    · rintro (rfl | rfl | rfl)
      · exact ⟨Multiplicative.ofAdd 0, by decide⟩
      · exact ⟨Multiplicative.ofAdd 1, by decide⟩
      · exact ⟨Multiplicative.ofAdd (-1), by decide⟩
  · intro k
    simp

private def mcExampleS3Four : Finset McExampleS3 := {1, mcExampleT, mcExampleU, mcExampleV}

theorem mapsFromCyclicC4Opening :
    (univ.filter (fun x : McExampleS3 => x ^ 4 = 1)) = mcExampleS3Four ∧
    Nat.card (McExampleC 4 →* McExampleS3) = 4 ∧
    mcExampleCyclicHom 4 mcExampleT (by decide) 1 = 1 ∧
    mcExampleCyclicHom 4 mcExampleT (by decide) (mcExampleA 4) = mcExampleT ∧
    mcExampleCyclicHom 4 mcExampleT (by decide) (mcExampleA 4 ^ 2) = 1 ∧
    mcExampleCyclicHom 4 mcExampleT (by decide) (mcExampleA 4 ^ 3) = mcExampleT ∧
    mcExampleA 4 = mcExampleA 4 ^ (5 : ℤ) ∧ mcExampleA 4 = mcExampleA 4 ^ (-3 : ℤ) := by
  have size : Nat.card {x : McExampleS3 // x ^ 4 = 1} = 4 := by
    let eq : {x : McExampleS3 // x ^ 4 = 1} ≃ (univ.filter (fun x : McExampleS3 => x ^ 4 = 1)) :=
      Equiv.subtypeEquivProp (funext fun x => propext (by simp))
    exact (Nat.card_congr eq).trans ((Nat.card_eq_finsetCard _).trans (by decide))
  exact ⟨by decide, (Nat.card_congr (mcExampleCyclicEquiv 4)).trans size,
    map_one _, by change mcExampleT ^ (1 : ℕ) = _; rw [pow_one],
    by change mcExampleT ^ (2 : ℕ) = 1; decide,
    by change mcExampleT ^ (3 : ℕ) = mcExampleT; decide, by decide, by decide⟩

theorem mapsFromCyclicManyExponentsRemark :
    mcExampleA 6 ^ (2 : ℤ) = mcExampleA 6 ^ (8 : ℤ) ∧
    mcExampleA 6 ^ (2 : ℤ) = mcExampleA 6 ^ (14 : ℤ) ∧
    mcExampleA 6 ^ (2 : ℤ) = mcExampleA 6 ^ (-4 : ℤ) ∧
    (mcExampleA 4 ^ 2) ^ (2 : ℤ) = 1 ∧ (mcExampleA 4 ^ 2) ^ (8 : ℤ) = 1 ∧
    (mcExampleA 4 ^ 2) ^ (14 : ℤ) = 1 ∧ (mcExampleA 4 ^ 2) ^ (-4 : ℤ) = 1 ∧
    mcExampleA 4 ^ (2 : ℤ) ≠ mcExampleA 4 ^ (8 : ℤ) := by decide

section MatrixQuaternionExamples

open Matrix

private abbrev McMatrix := Matrix (Fin 2) (Fin 2) ℂ
private def mcMatA : McMatrix := !![Complex.I, 0; 0, -Complex.I]
private def mcMatB : McMatrix := !![0, 1; -1, 0]
private def mcMatC : McMatrix := !![0, Complex.I; Complex.I, 0]

theorem mapsFromCyclicQuaternionMatrixProducts :
    mcMatA ^ 2 = -1 ∧ mcMatB ^ 2 = -1 ∧ mcMatC ^ 2 = -1 ∧
    mcMatA * mcMatB = mcMatC ∧ mcMatB * mcMatC = mcMatA ∧ mcMatC * mcMatA = mcMatB ∧
    mcMatB * mcMatA = -mcMatC ∧ mcMatC * mcMatB = -mcMatA ∧ mcMatA * mcMatC = -mcMatB := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [pow_two, mcMatA, mcMatB, mcMatC, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

private abbrev McExampleQ8 := QuaternionGroup 2
private def mcQi : McExampleQ8 := QuaternionGroup.a 1
private def mcQj : McExampleQ8 := QuaternionGroup.xa 0
private def mcQk : McExampleQ8 := mcQi * mcQj
private def mcQz : McExampleQ8 := QuaternionGroup.a 2
private def mcQOrder4 : Finset McExampleQ8 := {mcQi, mcQj, mcQk, mcQz * mcQi, mcQz * mcQj, mcQz * mcQk}

private theorem mcQAllFourth (x : McExampleQ8) : x ^ 4 = 1 :=
  (by decide : ∀ x : McExampleQ8, x ^ 4 = 1) x

private theorem mcOrder4OfFourth {G : Type*} [Group G] {x : G} (four : x ^ 4 = 1) :
    orderOf x = 4 ↔ x ^ 2 ≠ 1 := by
  constructor
  · intro o h
    have d := orderOf_dvd_iff_pow_eq_one.mpr h
    rw [o] at d
    exact (by decide : ¬ (4 : ℕ) ∣ 2) d
  · intro h
    have d := orderOf_dvd_iff_pow_eq_one.mpr four
    have m : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) d
    interval_cases eq : orderOf x
    · exfalso
      have impossible : ¬ (0 : ℕ) ∣ 4 := by decide
      exact impossible d
    · exact (h (orderOf_dvd_iff_pow_eq_one.mp (eq.symm ▸ (by decide : 1 ∣ 2)))).elim
    · exact (h (orderOf_dvd_iff_pow_eq_one.mp (eq.symm ▸ dvd_rfl))).elim
    · exfalso
      have impossible : ¬ (3 : ℕ) ∣ 4 := by decide
      exact impossible d
    · rfl

private theorem mcExampleC4InjectiveIff {G : Type*} [Group G] (f : McExampleC 4 →* G) :
    Function.Injective f ↔ (f (mcExampleA 4)) ^ 2 ≠ 1 := by
  constructor
  · intro hinj eq
    have coll := hinj ((map_pow f _ 2).trans (eq.trans (map_one f).symm))
    exact (by decide : mcExampleA 4 ^ 2 ≠ 1) coll
  · intro h
    have pow4 : f (mcExampleA 4) ^ 4 = 1 := (mcExampleCyclicEquiv 4 f).property
    have ord := (mcOrder4OfFourth pow4).mpr h
    apply (MonoidHom.ker_eq_bot_iff f).mp
    ext x
    change f x = 1 ↔ x = 1
    constructor
    · intro fx
      rw [mcExampleCyclicValue, ← orderOf_dvd_iff_pow_eq_one, ord] at fx
      have val : x.toAdd.val = 0 := by
        have hpos := x.toAdd.val_lt
        obtain ⟨k, hk⟩ := fx
        by_cases k0 : k = 0
        · exact hk.trans (by simp [k0])
        · have lo : 4 ≤ 4 * k := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero k0)
          omega
      exact (ZMod.val_eq_zero ..).mp val
    · rintro rfl
      exact map_one f

private def mcExampleQImage (x : McExampleQ8) : Finset McExampleQ8 :=
  (univ : Finset (Fin 4)).image (fun k => x ^ k.val)

theorem mapsFromCyclicQuaternionC4AndC2Counts :
    Nat.card (McExampleC 4 →* McExampleQ8) = 8 ∧
    Nat.card {f : McExampleC 4 →* McExampleQ8 // Function.Injective f} = 6 ∧
    Nat.card (McExampleC 2 →* McExampleQ8) = 2 ∧
    (∀ x : McExampleQ8, x ∈ mcQOrder4 ↔ orderOf x = 4) ∧
    mcExampleQImage mcQj = {1, mcQj, mcQz, mcQz * mcQj} ∧
    (∀ x ∈ mcQOrder4, mcExampleQImage x = mcExampleQImage mcQi ∨
      mcExampleQImage x = mcExampleQImage mcQj ∨ mcExampleQImage x = mcExampleQImage mcQk) ∧
    (∀ x ∈ ({mcQi, mcQj, mcQk} : Finset McExampleQ8),
      (mcQOrder4.filter (fun y => mcExampleQImage y = mcExampleQImage x)) = {x, x ^ 3}) := by
  let eqAll : {x : McExampleQ8 // x ^ 4 = 1} ≃ McExampleQ8 := {
    toFun := Subtype.val
    invFun x := ⟨x, mcQAllFourth x⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have iq (x : McExampleQ8) : x ∈ mcQOrder4 ↔ x ^ 2 ≠ 1 :=
    (by decide : ∀ x, x ∈ mcQOrder4 ↔ x ^ 2 ≠ 1) x
  let eqFiltered : {x : {x : McExampleQ8 // x ^ 4 = 1} // x.val ∈ mcQOrder4} ≃
      {x : McExampleQ8 // x ∈ mcQOrder4} :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨⟨x.val, mcQAllFourth x.val⟩, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let injEq : {f : McExampleC 4 →* McExampleQ8 // Function.Injective f} ≃
      {x : McExampleQ8 // x ∈ mcQOrder4} :=
    ((mcExampleCyclicEquiv 4).subtypeEquiv (fun f => (mcExampleC4InjectiveIff f).trans (iq _).symm)).trans eqFiltered
  let twoEq : {x : McExampleQ8 // x ^ 2 = 1} ≃ ({1, mcQz} : Finset McExampleQ8) :=
    Equiv.subtypeEquivProp (funext fun x => propext ((by decide : ∀ x : McExampleQ8, x ^ 2 = 1 ↔ x ∈ ({1, mcQz} : Finset McExampleQ8)) x))
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide, by decide⟩
  · exact (Nat.card_congr ((mcExampleCyclicEquiv 4).trans eqAll)).trans (Nat.card_eq_fintype_card.trans (by decide))
  · exact (Nat.card_congr injEq).trans ((Nat.card_eq_finsetCard mcQOrder4).trans (by decide))
  · exact (Nat.card_congr ((mcExampleCyclicEquiv 2).trans twoEq)).trans ((Nat.card_eq_finsetCard _).trans (by decide))
  · intro x
    exact (iq x).trans (mcOrder4OfFourth (mcQAllFourth x)).symm

theorem mapsFromCyclicQuaternionC4BExample :
    let f := mcExampleCyclicHom 4 mcQj (mcQAllFourth mcQj)
    Function.Injective f ∧ f 1 = 1 ∧ f (mcExampleA 4) = mcQj ∧ f (mcExampleA 4 ^ 2) = mcQz ∧
    f (mcExampleA 4 ^ 3) = mcQz * mcQj ∧ (f.range : Set McExampleQ8) = mcExampleQImage mcQj := by
  intro f
  have e : f (mcExampleA 4) = mcQj := pow_one _
  refine ⟨?_, map_one _, e, ?_, ?_, ?_⟩
  · apply (mcExampleC4InjectiveIff f).mpr
    rw [e]
    decide
  · rw [map_pow, e]
    decide
  · rw [map_pow, e]
    decide
  · ext x
    change (∃ j : McExampleC 4, mcQj ^ j.toAdd.val = x) ↔ x ∈ mcExampleQImage mcQj
    exact (by decide : ∀ x, (∃ j : McExampleC 4, mcQj ^ j.toAdd.val = x) ↔ x ∈ mcExampleQImage mcQj) x

end MatrixQuaternionExamples
section KleinFourAndC6Examples

private abbrev McV4 := Multiplicative (ZMod 2 × ZMod 2)
private abbrev McQTwo := {x : McExampleQ8 // x ^ 2 = 1}
private def mcVu : McV4 := Multiplicative.ofAdd (1, 0)
private def mcVw : McV4 := Multiplicative.ofAdd (0, 1)
private def mcVab : McV4 := mcVu * mcVw
private def mcVPowerWord (v : McV4) : McV4 := mcVu ^ v.toAdd.1.val * mcVw ^ v.toAdd.2.val

private theorem mcVWords (x : McV4) : mcVPowerWord x = x :=
  (by decide : ∀ x : McV4, mcVPowerWord x = x) x

private theorem mcQTwoChoices (x : McExampleQ8) : x ^ 2 = 1 ↔ x = 1 ∨ x = mcQz :=
  (by decide : ∀ x : McExampleQ8, x ^ 2 = 1 ↔ x = 1 ∨ x = mcQz) x

private theorem mcQTwoCard : Nat.card McQTwo = 2 := by
  let e : McQTwo ≃ ({1, mcQz} : Finset McExampleQ8) :=
    Equiv.subtypeEquivProp (funext fun x => propext ((mcQTwoChoices x).trans
      ((by decide : ∀ x : McExampleQ8, x ∈ ({1, mcQz} : Finset McExampleQ8) ↔ x = 1 ∨ x = mcQz) x).symm))
  exact (Nat.card_congr e).trans ((Nat.card_eq_finsetCard _).trans (by decide))

private def mcVToQ8 (X Y : McQTwo) : McV4 →* McExampleQ8 where
  toFun x := X.val ^ x.toAdd.1.val * Y.val ^ x.toAdd.2.val
  map_one' := by change X.val ^ (0 : ℕ) * Y.val ^ (0 : ℕ) = 1; simp
  map_mul' x y := by
    change X.val ^ (x.toAdd.1 + y.toAdd.1).val * Y.val ^ (x.toAdd.2 + y.toAdd.2).val = _
    rw [ZMod.val_add, ZMod.val_add, mcExamplePowOfMod _ X.property, mcExamplePowOfMod _ Y.property,
      pow_add, pow_add]
    have commute : Commute Y.val X.val :=
      (by decide : ∀ a b : McExampleQ8, a ^ 2 = 1 → b ^ 2 = 1 → a * b = b * a)
        Y.val X.val Y.property X.property
    change (X.val ^ x.toAdd.1.val * X.val ^ y.toAdd.1.val) *
        (Y.val ^ x.toAdd.2.val * Y.val ^ y.toAdd.2.val) =
      (X.val ^ x.toAdd.1.val * Y.val ^ x.toAdd.2.val) *
        (X.val ^ y.toAdd.1.val * Y.val ^ y.toAdd.2.val)
    calc
      _ = X.val ^ x.toAdd.1.val * (X.val ^ y.toAdd.1.val * Y.val ^ x.toAdd.2.val) * Y.val ^ y.toAdd.2.val := by group
      _ = X.val ^ x.toAdd.1.val * (Y.val ^ x.toAdd.2.val * X.val ^ y.toAdd.1.val) * Y.val ^ y.toAdd.2.val := by
        rw [(commute.pow_pow x.toAdd.2.val y.toAdd.1.val).eq]
      _ = _ := by group

private def mcVHomEquiv : (McV4 →* McExampleQ8) ≃ McQTwo × McQTwo where
  toFun f := (⟨f mcVu, by rw [← map_pow, show mcVu ^ 2 = 1 by decide, map_one]⟩,
    ⟨f mcVw, by rw [← map_pow, show mcVw ^ 2 = 1 by decide, map_one]⟩)
  invFun x := mcVToQ8 x.1 x.2
  left_inv f := MonoidHom.ext fun x => by
    change f mcVu ^ x.toAdd.1.val * f mcVw ^ x.toAdd.2.val = f x
    rw [← map_pow, ← map_pow, ← map_mul]
    exact congrArg f (mcVWords x)
  right_inv x := Prod.ext (Subtype.ext (by
      change x.1.val ^ (1 : ℕ) * x.2.val ^ (0 : ℕ) = x.1.val
      simp))
    (Subtype.ext (by
      change x.1.val ^ (0 : ℕ) * x.2.val ^ (1 : ℕ) = x.2.val
      simp))

private def mcScalarMinus : McQTwo := ⟨mcQz, by decide⟩

theorem mapsFromCyclicKleinToQuaternionCount :
    mcVu ^ 2 = 1 ∧ mcVw ^ 2 = 1 ∧ mcVab = mcVw * mcVu ∧
    Nat.card (McV4 →* McExampleQ8) = 4 ∧
    (∀ f : McV4 →* McExampleQ8, (f.range : Set McExampleQ8) ⊆ ({1, mcQz} : Set McExampleQ8)) ∧
    (∀ f : McV4 →* McExampleQ8, ¬ Function.Injective f) ∧
    ¬ ∃ S : Subgroup McExampleQ8, Nonempty (McV4 ≃* S) := by
  have all : ∀ x : McV4, x ^ 2 = 1 := by decide
  have contain (f : McV4 →* McExampleQ8) (v : McV4) : f v ^ 2 = 1 := by
    rw [← map_pow, all, map_one]
  have no (f : McV4 →* McExampleQ8) : ¬ Function.Injective f := by
    intro injective
    let g : McV4 → McQTwo := fun v => ⟨f v, contain f v⟩
    have injectiveG : Function.Injective g := fun _ _ h => injective (congrArg Subtype.val h)
    have h := Nat.card_le_card_of_injective g injectiveG
    have four : Nat.card McV4 = 4 := Nat.card_eq_fintype_card.trans (by decide)
    rw [mcQTwoCard] at h
    omega
  refine ⟨by decide, by decide, by decide, ?_, ?_, no, ?_⟩
  · rw [Nat.card_congr mcVHomEquiv, Nat.card_prod, mcQTwoCard]
  · intro f
    rintro x ⟨v, rfl⟩
    exact (mcQTwoChoices _).mp (contain f v)
  · rintro ⟨S, ⟨e⟩⟩
    exact no (S.subtype.comp e.toMonoidHom) (Subtype.val_injective.comp e.injective)

theorem mapsFromCyclicKleinToQuaternionMinusMinus :
    let f := mcVToQ8 mcScalarMinus mcScalarMinus
    f 1 = 1 ∧ f mcVu = mcQz ∧ f mcVw = mcQz ∧ f mcVab = 1 ∧
    (f.ker : Set McV4) = ({1, mcVab} : Set McV4) ∧
    (f.range : Set McExampleQ8) = ({1, mcQz} : Set McExampleQ8) := by
  let f := mcVToQ8 mcScalarMinus mcScalarMinus
  have v (x : McV4) : f x = mcQz ^ x.toAdd.1.val * mcQz ^ x.toAdd.2.val := rfl
  refine ⟨map_one f, ?_, ?_, ?_, ?_, ?_⟩
  · rw [v]
    decide
  · rw [v]
    decide
  · rw [v]
    decide
  · ext x
    change f x = 1 ↔ x ∈ ({1, mcVab} : Set McV4)
    rw [v]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (by decide : ∀ x : McV4, mcQz ^ x.toAdd.1.val * mcQz ^ x.toAdd.2.val = 1 ↔ x = 1 ∨ x = mcVab) x
  · ext x
    change (∃ v : McV4, mcQz ^ v.toAdd.1.val * mcQz ^ v.toAdd.2.val = x) ↔ x ∈ ({1, mcQz} : Set McExampleQ8)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (by decide : ∀ x, (∃ v : McV4, mcQz ^ v.toAdd.1.val * mcQz ^ v.toAdd.2.val = x) ↔ x = 1 ∨ x = mcQz) x

private def mcC6Pow (k : ℕ) : McExampleC 6 →* McExampleC 6 where
  toFun x := x ^ k
  map_one' := one_pow _
  map_mul' x y := (Commute.all x y).mul_pow k

private def mcC6Range (k : Fin 6) : Finset (McExampleC 6) := univ.image (fun x => x ^ k.val)
private def mcC6Kernel (k : Fin 6) : Finset (McExampleC 6) := univ.filter (fun x => x ^ k.val = 1)
private def mcC6Order2 : Finset (McExampleC 6) := {1, mcExampleA 6 ^ 3}
private def mcC6Order3 : Finset (McExampleC 6) := {1, mcExampleA 6 ^ 2, mcExampleA 6 ^ 4}

theorem mapsFromCyclicC6EndomorphismTables :
    (∀ f : McExampleC 6 →* McExampleC 6, ∃! k : Fin 6, f = mcC6Pow k.val) ∧
    (∀ k : Fin 6, mcC6Pow k.val (mcExampleA 6) = mcExampleA 6 ^ k.val) ∧
    mcC6Range = ![{1}, univ, mcC6Order3, mcC6Order2, mcC6Order3, univ] ∧
    mcC6Kernel = ![univ, {1}, mcC6Order2, mcC6Order3, mcC6Order2, {1}] ∧
    (∀ k : Fin 6, Function.Bijective (mcC6Pow k.val) ↔ k = 1 ∨ k = 5) ∧
    (mcC6Pow 5).comp (mcC6Pow 5) = mcC6Pow 1 ∧
    (mcC6Pow 2).comp (mcC6Pow 3) = mcC6Pow 0 ∧
    (mcC6Pow 4).comp (mcC6Pow 4) = mcC6Pow 4 := by
  have word (x : McExampleC 6) : mcExampleA 6 ^ x.toAdd.val = x := by
    change Multiplicative.ofAdd (x.toAdd.val • (1 : ZMod 6)) = x
    rw [nsmul_one, ZMod.natCast_zmod_val]
    rfl
  have table (k : Fin 6) : mcExampleA 6 ^ k.val = Multiplicative.ofAdd (k.val : ZMod 6) := by
    change Multiplicative.ofAdd (k.val • (1 : ZMod 6)) = _
    rw [nsmul_one]
  refine ⟨?_, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    let k : Fin 6 := ⟨(f (mcExampleA 6)).toAdd.val, (f (mcExampleA 6)).toAdd.val_lt⟩
    have val : f (mcExampleA 6) = mcExampleA 6 ^ k.val := (word _).symm
    refine ⟨k, MonoidHom.ext fun x => ?_, fun l eq => ?_⟩
    · rw [mcExampleCyclicValue, val, ← pow_mul]
      change _ = x ^ k.val
      calc
        _ = mcExampleA 6 ^ (x.toAdd.val * k.val) := by rw [mul_comm]
        _ = (mcExampleA 6 ^ x.toAdd.val) ^ k.val := by rw [pow_mul]
        _ = x ^ k.val := congrArg (· ^ k.val) (word x)
    · have h := congrArg (fun m : McExampleC 6 →* McExampleC 6 => m (mcExampleA 6)) eq
      change f (mcExampleA 6) = mcExampleA 6 ^ l.val at h
      rw [val, table, table] at h
      apply Fin.ext
      have e := congrArg (fun x : McExampleC 6 => x.toAdd.val) h
      change (k.val : ZMod 6).val = (l.val : ZMod 6).val at e
      rw [ZMod.val_natCast_of_lt k.isLt, ZMod.val_natCast_of_lt l.isLt] at e
      exact e.symm
  · funext k
    exact (by decide : ∀ k : Fin 6, mcC6Range k = ![{1}, univ, mcC6Order3, mcC6Order2, mcC6Order3, univ] k) k
  · funext k
    exact (by decide : ∀ k : Fin 6, mcC6Kernel k = ![univ, {1}, mcC6Order2, mcC6Order3, mcC6Order2, {1}] k) k
  · intro k
    have inj : (∀ x y : McExampleC 6, x ^ k.val = y ^ k.val → x = y) ↔ k = 1 ∨ k = 5 :=
      (by decide : ∀ k : Fin 6, (∀ x y : McExampleC 6, x ^ k.val = y ^ k.val → x = y) ↔ k = 1 ∨ k = 5) k
    exact Finite.injective_iff_bijective.symm.trans inj
  · exact MonoidHom.ext (by decide : ∀ x : McExampleC 6, (x ^ (5 : ℕ)) ^ (5 : ℕ) = x ^ (1 : ℕ))
  · exact MonoidHom.ext (by decide : ∀ x : McExampleC 6, (x ^ (3 : ℕ)) ^ (2 : ℕ) = x ^ (0 : ℕ))
  · exact MonoidHom.ext (by decide : ∀ x : McExampleC 6, (x ^ (4 : ℕ)) ^ (4 : ℕ) = x ^ (4 : ℕ))

end KleinFourAndC6Examples
section Counterexamples

theorem mapsFromCyclicFalseUnrestrictedGenerator :
    (∀ f : McExampleC 2 →* McExampleC 3, f (mcExampleA 2) ≠ mcExampleA 3) ∧
    mcExampleA 2 ^ 0 = mcExampleA 2 ^ 2 ∧ mcExampleA 3 ^ 0 ≠ mcExampleA 3 ^ 2 ∧
    (∀ f : PUnit →* McExampleC 3, f 1 ≠ mcExampleA 3) := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · intro f bad
    have orderCondition : f (mcExampleA 2) ^ 2 = 1 := (mcExampleCyclicEquiv 2 f).property
    rw [bad] at orderCondition
    exact (by decide : mcExampleA 3 ^ 2 ≠ 1) orderCondition
  · intro f
    rw [map_one]
    decide

theorem mapsFromCyclicFalseTwoIndependentGeneratorImages :
    orderOf mcVu = 2 ∧ orderOf mcVw = 2 ∧ orderOf mcVab = 2 ∧
    orderOf mcExampleT = 2 ∧ orderOf mcExampleU = 2 ∧
    mcExampleT * mcExampleU = mcExampleP⁻¹ ∧ mcExampleU * mcExampleT = mcExampleP ∧
    orderOf (mcExampleT * mcExampleU) = 3 ∧
    (∀ f : McV4 →* McExampleS3, f mcVu = mcExampleT → f mcVw = mcExampleU → False) ∧
    (∀ f : McV4 →* McExampleS3, f mcVu * f mcVw = f mcVw * f mcVu) ∧
    ¬ orderOf mcQi ∣ orderOf mcVu := by
  have twoU : orderOf mcVu = 2 := orderOf_eq_prime (p := 2) (by decide) (by decide)
  have twoV : orderOf mcVw = 2 := orderOf_eq_prime (p := 2) (by decide) (by decide)
  refine ⟨twoU, twoV, orderOf_eq_prime (p := 2) (by decide) (by decide),
    orderOf_eq_prime (p := 2) (by decide) (by decide),
    orderOf_eq_prime (p := 2) (by decide) (by decide),
    by decide, by decide, orderOf_eq_prime (p := 3) (by decide) (by decide), ?_, ?_, ?_⟩
  · intro f hu hw
    have square : f mcVab ^ 2 = 1 := by rw [← map_pow, show mcVab ^ 2 = 1 by decide, map_one]
    rw [mcVab, map_mul, hu, hw] at square
    exact (by decide : (mcExampleT * mcExampleU) ^ 2 ≠ 1) square
  · intro f
    rw [← map_mul, ← map_mul, mul_comm mcVu mcVw]
  · rw [twoU, (mcOrder4OfFourth (mcQAllFourth mcQi)).mpr (by decide)]
    decide

private abbrev McEven := AddSubgroup.zmultiples (2 : ℤ)
private def mcEvenMultiple (k : ℤ) : McEven :=
  ⟨2 * k, Int.mem_zmultiples_iff.mpr ⟨k, rfl⟩⟩

private def mcHalve : McEven →+ ℤ where
  toFun z := z.val / 2
  map_zero' := by decide
  map_add' x y := by
    obtain ⟨k, hk⟩ := Int.mem_zmultiples_iff.mp x.property
    obtain ⟨l, hl⟩ := Int.mem_zmultiples_iff.mp y.property
    change (x.val + y.val) / 2 = x.val / 2 + y.val / 2
    omega

private def mcDivideRat : ℤ →+ ℚ where
  toFun n := (n : ℚ) / 2
  map_zero' := by simp
  map_add' x y := by push_cast; ring

theorem mapsFromCyclicFalseSubgroupExtension :
    (∀ k : ℤ, mcHalve (mcEvenMultiple k) = k) ∧
    (¬ ∃ F : ℤ →+ ℤ, ∀ z : McEven, F z.val = mcHalve z) ∧
    (∀ z : McEven, mcDivideRat z.val = (mcHalve z : ℚ)) := by
  have halve (k : ℤ) : mcHalve (mcEvenMultiple k) = k := by
    change (2 * k) / 2 = k
    omega
  refine ⟨halve, ?_, ?_⟩
  · rintro ⟨F, extension⟩
    have atTwo := extension (mcEvenMultiple 1)
    rw [halve] at atTwo
    change F 2 = 1 at atTwo
    have additive : F 2 = F 1 + F 1 := by norm_num only [← map_add]
    omega
  · intro z
    obtain ⟨k, hk⟩ := Int.mem_zmultiples_iff.mp z.property
    have hz : z = mcEvenMultiple k := Subtype.ext hk
    rw [hz, halve]
    change (↑(2 * k) : ℚ) / 2 = (k : ℚ)
    push_cast
    ring

private def mcS3SignToC2Value (x : McExampleS3) : McExampleC 2 :=
  if x.sign = 1 then 1 else mcExampleA 2

private def mcS3SignToC2 : McExampleS3 →* McExampleC 2 where
  toFun := mcS3SignToC2Value
  map_one' := by decide
  map_mul' := by
    exact (by decide : ∀ a b, mcS3SignToC2Value (a * b) = mcS3SignToC2Value a * mcS3SignToC2Value b)

private theorem mcS3CycleKilled (f : McExampleS3 →* McExampleC 2) : f mcExampleP = 1 := by
  have h : f mcExampleP ^ 3 = 1 := by
    rw [← map_pow, show mcExampleP ^ 3 = 1 by decide, map_one]
  exact (by decide : ∀ x : McExampleC 2, x ^ 3 = 1 → x = 1) _ h

theorem mapsFromCyclicFalseHomCountSymmetry :
    Nat.card (McExampleC 2 →* McExampleS3) = 4 ∧
    Nat.card (McExampleS3 →* McExampleC 2) = 2 := by
  let sol : {x : McExampleS3 // x ^ 2 = 1} ≃ mcExampleS3Four :=
    Equiv.subtypeEquivProp (funext fun x => propext ((by decide : ∀ x : McExampleS3,
      x ^ 2 = 1 ↔ x ∈ mcExampleS3Four) x))
  refine ⟨(Nat.card_congr ((mcExampleCyclicEquiv 2).trans sol)).trans
    ((Nat.card_eq_finsetCard _).trans (by decide)), ?_⟩
  let eval (f : McExampleS3 →* McExampleC 2) := f mcExampleT
  have injective : Function.Injective eval := by
    intro f g agree
    apply MonoidHom.ext
    intro x
    have words : ∀ x : McExampleS3, ∃ k : Fin 3,
        x = mcExampleP ^ k.val ∨ x = mcExampleT * mcExampleP ^ k.val := by decide
    obtain ⟨k, rfl | rfl⟩ := words x
    · simp [mcS3CycleKilled]
    · simpa only [map_mul, map_pow, mcS3CycleKilled, one_pow, mul_one] using agree
  have surjective : Function.Surjective eval := by
    intro x
    have cases : ∀ x : McExampleC 2, x = 1 ∨ x = mcExampleA 2 := by decide
    rcases cases x with rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨mcS3SignToC2, by decide⟩
  exact (Nat.card_congr (Equiv.ofBijective eval ⟨injective, surjective⟩)).trans
    (Nat.card_eq_fintype_card.trans (by decide))

private def mcC3Twist (x : McExampleC 3) : McExampleC 3 :=
  if x = mcExampleA 3 ^ 2 then 1 else x

theorem mapsFromCyclicFalseAgreementForBareMaps :
    mcC3Twist 1 = 1 ∧ mcC3Twist (mcExampleA 3) = mcExampleA 3 ∧
    mcC3Twist (mcExampleA 3 ^ 2) = 1 ∧
    mcC3Twist (mcExampleA 3 * mcExampleA 3) ≠ mcC3Twist (mcExampleA 3) * mcC3Twist (mcExampleA 3) ∧
    (univ.filter fun x => id x = mcC3Twist x) = {1, mcExampleA 3} ∧
    mcExampleA 3 ∈ ({1, mcExampleA 3} : Finset (McExampleC 3)) ∧
    mcExampleA 3 * mcExampleA 3 ∉ ({1, mcExampleA 3} : Finset (McExampleC 3)) := by
  decide

end Counterexamples
section CatalogExamples

private def mcVToComm {G : Type*} [CommGroup G]
    (X Y : {x : G // x ^ 2 = 1}) : McV4 →* G where
  toFun x := X.val ^ x.toAdd.1.val * Y.val ^ x.toAdd.2.val
  map_one' := by change X.val ^ (0 : ℕ) * Y.val ^ (0 : ℕ) = 1; simp
  map_mul' x y := by
    change X.val ^ (x.toAdd.1 + y.toAdd.1).val * Y.val ^ (x.toAdd.2 + y.toAdd.2).val = _
    rw [ZMod.val_add, ZMod.val_add, mcExamplePowOfMod _ X.property, mcExamplePowOfMod _ Y.property,
      pow_add, pow_add]
    have commute : Commute Y.val X.val := Commute.all _ _
    change (X.val ^ x.toAdd.1.val * X.val ^ y.toAdd.1.val) *
        (Y.val ^ x.toAdd.2.val * Y.val ^ y.toAdd.2.val) =
      (X.val ^ x.toAdd.1.val * Y.val ^ x.toAdd.2.val) *
        (X.val ^ y.toAdd.1.val * Y.val ^ y.toAdd.2.val)
    calc
      _ = X.val ^ x.toAdd.1.val * (X.val ^ y.toAdd.1.val * Y.val ^ x.toAdd.2.val) * Y.val ^ y.toAdd.2.val := by group
      _ = X.val ^ x.toAdd.1.val * (Y.val ^ x.toAdd.2.val * X.val ^ y.toAdd.1.val) * Y.val ^ y.toAdd.2.val := by
        rw [(commute.pow_pow x.toAdd.2.val y.toAdd.1.val).eq]
      _ = _ := by group

private def mcVHomCommEquiv (G : Type*) [CommGroup G] :
    (McV4 →* G) ≃ {x : G // x ^ 2 = 1} × {x : G // x ^ 2 = 1} where
  toFun f := (⟨f mcVu, by rw [← map_pow, show mcVu ^ 2 = 1 by decide, map_one]⟩,
    ⟨f mcVw, by rw [← map_pow, show mcVw ^ 2 = 1 by decide, map_one]⟩)
  invFun x := mcVToComm x.1 x.2
  left_inv f := MonoidHom.ext fun x => by
    change f mcVu ^ x.toAdd.1.val * f mcVw ^ x.toAdd.2.val = f x
    rw [← map_pow, ← map_pow, ← map_mul]
    exact congrArg f (mcVWords x)
  right_inv x := Prod.ext (Subtype.ext (by
      change x.1.val ^ (1 : ℕ) * x.2.val ^ (0 : ℕ) = x.1.val
      simp))
    (Subtype.ext (by
      change x.1.val ^ (0 : ℕ) * x.2.val ^ (1 : ℕ) = x.2.val
      simp))

private def mcVRootsEquiv (n : ℕ) :
    {x : McV4 // x ^ n = 1} ≃
      {x : McExampleC 2 // x ^ n = 1} × {x : McExampleC 2 // x ^ n = 1} where
  toFun x := (⟨Multiplicative.ofAdd x.val.toAdd.1, congrArg (fun y : McV4 => Multiplicative.ofAdd y.toAdd.1) x.property⟩,
    ⟨Multiplicative.ofAdd x.val.toAdd.2, congrArg (fun y : McV4 => Multiplicative.ofAdd y.toAdd.2) x.property⟩)
  invFun x := ⟨Multiplicative.ofAdd (x.1.val.toAdd, x.2.val.toAdd),
    Prod.ext x.1.property x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem mapsFromCyclicSmallCatalogCountsSymmetric :
    (∀ m n : Fin 5, Nat.card (McExampleC (m.val + 1) →* McExampleC (n.val + 1)) =
      Nat.card (McExampleC (n.val + 1) →* McExampleC (m.val + 1))) ∧
    (∀ n : Fin 5, Nat.card (McExampleC (n.val + 1) →* McV4) =
      Nat.card (McV4 →* McExampleC (n.val + 1))) := by
  constructor
  · intro m n
    rw [Nat.card_congr (mcExampleCyclicEquiv (m.val + 1)),
      Nat.card_congr (mcExampleCyclicEquiv (n.val + 1))]
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    fin_cases m <;> fin_cases n <;> decide
  · intro n
    rw [Nat.card_congr ((mcExampleCyclicEquiv (n.val + 1)).trans (mcVRootsEquiv (n.val + 1))),
      Nat.card_congr (mcVHomCommEquiv (McExampleC (n.val + 1)))]
    rw [Nat.card_prod, Nat.card_prod]
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    fin_cases n <;> decide

end CatalogExamples
section SupplementalNamedClaims

theorem mapsFromCyclicKleinExponentsDependOnParity (x : McQTwo)
    (i j : ℤ) (parity : i ≡ j [ZMOD 2]) : x.val ^ i = x.val ^ j := by
  obtain ⟨k, rfl⟩ := Int.modEq_iff_add_fac.mp parity
  have two : x.val ^ (2 : ℤ) = 1 := by exact_mod_cast x.property
  rw [zpow_add, zpow_mul, two, one_zpow, mul_one]

theorem mapsFromCyclicKleinKernelGeneratedByDiagonal :
    (mcVToQ8 mcScalarMinus mcScalarMinus).ker = zpowers mcVab := by
  have result := mapsFromCyclicKleinToQuaternionMinusMinus
  ext x
  change x ∈ ((mcVToQ8 mcScalarMinus mcScalarMinus).ker : Set McV4) ↔ x ∈ zpowers mcVab
  rw [result.2.2.2.2.1, Subgroup.mem_zpowers_iff]
  have two : orderOf mcVab = 2 := orderOf_eq_prime (p := 2) (by decide) (by decide)
  constructor
  · intro hx
    rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx : x = 1 ∨ x = mcVab) with rfl | rfl
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩
  · rintro ⟨k, rfl⟩
    rw [← zpow_mod_orderOf mcVab, two]
    have r : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases r with r | r <;> simp [r]

theorem mapsFromCyclicC6CompositesMultiplyResidues (k l : ℕ) :
    (mcC6Pow k).comp (mcC6Pow l) = mcC6Pow ((k * l) % 6) := by
  apply MonoidHom.ext
  intro x
  change (x ^ l) ^ k = x ^ ((k * l) % 6)
  have periodic : ∀ x : McExampleC 6, x ^ 6 = 1 := by decide
  rw [← pow_mul, mul_comm l k, mcExamplePowOfMod x (periodic x)]

open Matrix in
private theorem mcMatMinusOneNotOne : (-1 : McMatrix) ≠ 1 := by
  intro h
  have e := congrArg (fun M : McMatrix => M (0 : Fin 2) 0) h
  norm_num [Matrix.one_apply] at e

open Matrix in
theorem mapsFromCyclicQuaternionMatrixExactPowers :
    (1 : McMatrix) ^ 1 = 1 ∧ (-1 : McMatrix) ^ 2 = 1 ∧ (-1 : McMatrix) ≠ 1 ∧
    mcMatA ^ 2 ≠ 1 ∧ mcMatA ^ 4 = 1 ∧ (-mcMatA) ^ 2 ≠ 1 ∧ (-mcMatA) ^ 4 = 1 ∧
    mcMatB ^ 2 ≠ 1 ∧ mcMatB ^ 4 = 1 ∧ (-mcMatB) ^ 2 ≠ 1 ∧ (-mcMatB) ^ 4 = 1 ∧
    mcMatC ^ 2 ≠ 1 ∧ mcMatC ^ 4 = 1 ∧ (-mcMatC) ^ 2 ≠ 1 ∧ (-mcMatC) ^ 4 = 1 := by
  have square (M : McMatrix) (h : M ^ 2 = -1) :
      M ^ 2 ≠ 1 ∧ M ^ 4 = 1 ∧ (-M) ^ 2 ≠ 1 ∧ (-M) ^ 4 = 1 := by
    have negSquare : (-M) ^ 2 = M ^ 2 := by simp [pow_two]
    have fourth : M ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, h]
      simp
    rw [negSquare, show (-M) ^ 4 = M ^ 4 by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, negSquare]]
    exact ⟨h ▸ mcMatMinusOneNotOne, fourth, h ▸ mcMatMinusOneNotOne, fourth⟩
  have t := mapsFromCyclicQuaternionMatrixProducts
  obtain ⟨an, af, ann, anf⟩ := square mcMatA t.1
  obtain ⟨bn, bf, bnn, bnf⟩ := square mcMatB t.2.1
  obtain ⟨cn, cf, cnn, cnf⟩ := square mcMatC t.2.2.1
  exact ⟨one_pow _, by simp, mcMatMinusOneNotOne, an, af, ann, anf, bn, bf, bnn, bnf, cn, cf, cnn, cnf⟩

end SupplementalNamedClaims

end

section

section IntegerAndNormalFormExercises

open Subgroup

variable {G H : Type*} [Group G] [Group H]

private abbrev MapsExInt := Multiplicative ℤ
private abbrev mapsExIntOne : MapsExInt := Multiplicative.ofAdd 1

-- x.grp.homs.maps-from-cyclic.02, the exponent rule on the additive integers.
def mapsEx02IntegerPowers (b : G) : MapsExInt →* G where
  toFun n := b ^ n.toAdd
  map_one' := zpow_zero b
  map_mul' x y := zpow_add b x.toAdd y.toAdd

theorem mapsEx02IntegerPowersOne (b : G) : mapsEx02IntegerPowers b mapsExIntOne = b := zpow_one b

theorem mapsEx02IntegerPowersUnique (f : MapsExInt →* G) (b : G) (image : f mapsExIntOne = b) :
    f = mapsEx02IntegerPowers b := by
  have zero : f (Multiplicative.ofAdd (0 : ℤ)) = 1 := by
    let x := f (Multiplicative.ofAdd (0 : ℤ))
    have duplicate : x = x * x := f.map_mul (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 0)
    have cancel := congrArg (fun y : G => x⁻¹ * y) duplicate
    simpa only [inv_mul_cancel, inv_mul_cancel_left] using cancel.symm
  have positive (n : ℕ) : f (Multiplicative.ofAdd (n : ℤ)) = b ^ n := by
    induction n with
    | zero => simpa only [Nat.cast_zero, pow_zero] using zero
    | succ n ih =>
      change f (Multiplicative.ofAdd (n : ℤ) * mapsExIntOne) = b ^ (n + 1)
      rw [map_mul, ih, image, pow_succ]
  apply MonoidHom.ext
  intro k
  change f (Multiplicative.ofAdd k.toAdd) = b ^ k.toAdd
  rcases k.toAdd with n | n
  · rw [show Int.ofNat n = (n : ℤ) from rfl, zpow_natCast]
    exact positive n
  · change f ((Multiplicative.ofAdd ((n + 1 : ℕ) : ℤ))⁻¹) = b ^ (-((n + 1 : ℕ) : ℤ))
    rw [map_inv, positive, zpow_neg, zpow_natCast]

theorem mapsEx02EveryIntegerHom (f : MapsExInt →* G) :
    ∃! b : G, f = mapsEx02IntegerPowers b := by
  refine ⟨f mapsExIntOne, mapsEx02IntegerPowersUnique f _ rfl, ?_⟩
  intro b eq
  have one := congrArg (fun f : MapsExInt →* G => f mapsExIntOne) eq
  rw [mapsEx02IntegerPowersOne] at one
  exact one.symm

-- Transport through the bijective exponent map of the given infinite cyclic group.
noncomputable def mapsEx02InfiniteCyclicEquiv (a : H) (infinite : ¬ IsOfFinOrder a) :
    MapsExInt ≃* zpowers a := by
  let f : MapsExInt →* zpowers a :=
    { toFun := fun n => ⟨a ^ n.toAdd, zpow_mem_zpowers a n.toAdd⟩
      map_one' := Subtype.ext (zpow_zero a)
      map_mul' x y := Subtype.ext (zpow_add _ x.toAdd y.toAdd) }
  apply MulEquiv.ofBijective f
  constructor
  · intro x y he
    have eq : a ^ x.toAdd = a ^ y.toAdd := congrArg Subtype.val he
    have order : orderOf a = 0 := orderOf_eq_zero_iff.mpr infinite
    rw [zpow_eq_zpow_iff_modEq, order] at eq
    exact Int.modEq_zero_iff.mp eq
  · rintro ⟨x, k, rfl⟩
    exact ⟨Multiplicative.ofAdd k, rfl⟩

theorem mapsEx02InfiniteInverseProduct (a : H) (infinite : ¬ IsOfFinOrder a) (m n : ℤ) :
    (mapsEx02InfiniteCyclicEquiv a infinite).symm
      ((⟨a ^ m, zpow_mem_zpowers a m⟩ : zpowers a) * ⟨a ^ n, zpow_mem_zpowers a n⟩) =
      Multiplicative.ofAdd (m + n) := by
  apply (mapsEx02InfiniteCyclicEquiv a infinite).injective
  rw [MulEquiv.apply_symm_apply]
  exact Subtype.ext ((zpow_add _ _ _).symm)

private abbrev mapsExGenerator (a : H) : zpowers a := ⟨a, mem_zpowers a⟩

noncomputable def mapsEx02InfiniteCyclicPowers (a : H) (infinite : ¬ IsOfFinOrder a) (b : G) :
    zpowers a →* G :=
  (mapsEx02IntegerPowers b).comp (mapsEx02InfiniteCyclicEquiv a infinite).symm.toMonoidHom

theorem mapsEx02InfiniteCyclicFormula (a : H) (infinite : ¬ IsOfFinOrder a) (b : G) (k : ℤ) :
    mapsEx02InfiniteCyclicPowers a infinite b ⟨a ^ k, zpow_mem_zpowers a k⟩ = b ^ k := by
  let e := mapsEx02InfiniteCyclicEquiv a infinite
  change mapsEx02IntegerPowers b (e.symm (e (Multiplicative.ofAdd k))) = _
  rw [e.symm_apply_apply]
  rfl

theorem mapsEx02EveryInfiniteCyclicHom (a : H) (infinite : ¬ IsOfFinOrder a)
    (f : zpowers a →* G) :
    ∃! b : G, f = mapsEx02InfiniteCyclicPowers a infinite b := by
  let e := mapsEx02InfiniteCyclicEquiv a infinite
  have gen : e mapsExIntOne = mapsExGenerator a := Subtype.ext (zpow_one _)
  have matched : f.comp e.toMonoidHom = mapsEx02IntegerPowers (f (mapsExGenerator a)) :=
    mapsEx02IntegerPowersUnique _ _ (by change f (e mapsExIntOne) = _; rw [gen])
  refine ⟨f (mapsExGenerator a), ?_, ?_⟩
  · apply MonoidHom.ext
    intro x
    have he := congrArg (fun u : MapsExInt →* G => u (e.symm x)) matched
    change f (e (e.symm x)) = mapsEx02IntegerPowers (f (mapsExGenerator a)) (e.symm x) at he
    rw [e.apply_symm_apply] at he
    exact he
  · intro b eq
    have he := congrArg (fun u : zpowers a →* G => u (mapsExGenerator a)) eq
    change f (mapsExGenerator a) = mapsEx02IntegerPowers b (e.symm (mapsExGenerator a)) at he
    rw [← gen, e.symm_apply_apply, mapsEx02IntegerPowersOne] at he
    simpa only [gen] using he.symm

private theorem mapsEx03NormalFormBijective (a : H) (finite : IsOfFinOrder a) :
    Function.Bijective (fun i : Fin (orderOf a) => (⟨a ^ i.val, npow_mem_zpowers a i.val⟩ : zpowers a)) := by
  classical
  constructor
  · intro i j eq
    exact Fin.ext (pow_injOn_Iio_orderOf i.isLt j.isLt (congrArg Subtype.val eq))
  · intro x
    obtain ⟨i, hi, eq⟩ := Finset.mem_image.mp (finite.mem_zpowers_iff_mem_range_orderOf.mp x.property)
    exact ⟨⟨i, Finset.mem_range.mp hi⟩, Subtype.ext eq⟩

private noncomputable def mapsEx03NormalForm (a : H) (finite : IsOfFinOrder a) :
    Fin (orderOf a) ≃ zpowers a :=
  Equiv.ofBijective _ (mapsEx03NormalFormBijective a finite)

-- x.grp.homs.maps-from-cyclic.03, the exact missing product after reducing i+j.
theorem mapsEx03ProductRemainder (b : G) {m i j q r : ℕ} (period : b ^ m = 1)
    (division : i + j = q * m + r) :
    b ^ i * b ^ j = b ^ r := by
  calc
    b ^ i * b ^ j = b ^ (i + j) := (pow_add _ _ _).symm
    _ = b ^ (q * m + r) := congrArg (fun n => b ^ n) division
    _ = (b ^ m) ^ q * b ^ r := by rw [pow_add, mul_comm q m, pow_mul]
    _ = b ^ r := by rw [period, one_pow, one_mul]

theorem mapsEx03SingleCarry {m : ℕ} (i j : Fin m) :
    (i.val + j.val) / m = 0 ∨ (i.val + j.val) / m = 1 := by
  have small : (i.val + j.val) / m < 2 :=
    (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt i.isLt)).mpr (by have hi := i.isLt; have hj := j.isLt; omega)
  exact Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp small)

noncomputable def mapsEx03HomByRemainder (a : H) (finite : IsOfFinOrder a) (b : G)
    (period : b ^ orderOf a = 1) : zpowers a →* G := by
  let e := mapsEx03NormalForm a finite
  let value := fun x => b ^ (e.symm x).val
  have eval (i : Fin (orderOf a)) : value (e i) = b ^ i.val := by simp [value]
  refine {toFun := value, map_one' := ?_, map_mul' := ?_}
  · have eq : e ⟨0, finite.orderOf_pos⟩ = 1 := Subtype.ext (pow_zero a)
    simpa only [eq, pow_zero] using eval ⟨0, finite.orderOf_pos⟩
  · intro x y
    obtain ⟨i, rfl⟩ := e.surjective x
    obtain ⟨j, rfl⟩ := e.surjective y
    let r : Fin (orderOf a) := ⟨(i.val + j.val) % orderOf a, Nat.mod_lt _ finite.orderOf_pos⟩
    let q := (i.val + j.val) / orderOf a
    have div : i.val + j.val = q * orderOf a + r.val := by
      simpa only [q, r, mul_comm] using (Nat.div_add_mod (i.val + j.val) (orderOf a)).symm
    have eq : e i * e j = e r := Subtype.ext (mapsEx03ProductRemainder a (pow_orderOf_eq_one _) div)
    rw [eq, eval, eval, eval]
    exact (mapsEx03ProductRemainder b period div).symm

theorem mapsEx03BoundedPowers (a : H) (finite : IsOfFinOrder a) (b : G)
    (period : b ^ orderOf a = 1) (k : Fin (orderOf a)) :
    mapsEx03HomByRemainder a finite b period ⟨a ^ k.val, npow_mem_zpowers a k.val⟩ = b ^ k.val := by
  let e := mapsEx03NormalForm a finite
  change b ^ (e.symm (e k)).val = b ^ k.val
  rw [e.symm_apply_apply]

theorem mapsEx03GeneratorImage (a : H) (finite : IsOfFinOrder a) (b : G)
    (period : b ^ orderOf a = 1) :
    mapsEx03HomByRemainder a finite b period (mapsExGenerator a) = b := by
  by_cases small : orderOf a = 1
  · have ia := orderOf_eq_one_iff.mp small
    rw [small, pow_one] at period
    have mem : mapsExGenerator a = 1 := Subtype.ext ia
    rw [mem, map_one, period]
  · have bound : 1 < orderOf a := by have p := finite.orderOf_pos; omega
    simpa only [pow_one] using mapsEx03BoundedPowers a finite b period ⟨1, bound⟩

theorem mapsEx03EveryHom (a : H) (finite : IsOfFinOrder a) (f : zpowers a →* G) :
    ∃! b : {b : G // b ^ orderOf a = 1}, f = mapsEx03HomByRemainder a finite b.val b.property := by
  have zero : f (mapsExGenerator a) ^ orderOf a = 1 := by
    rw [← map_pow]
    have eq : (mapsExGenerator a) ^ orderOf a = 1 := Subtype.ext (pow_orderOf_eq_one _)
    rw [eq, map_one]
  let b₀ : {b : G // b ^ orderOf a = 1} := ⟨f (mapsExGenerator a), zero⟩
  refine ⟨b₀, ?_, ?_⟩
  · apply MonoidHom.ext
    intro x
    obtain ⟨i, rfl⟩ := (mapsEx03NormalForm a finite).surjective x
    change f (mapsExGenerator a ^ i.val) =
      mapsEx03HomByRemainder a finite b₀.val b₀.property ⟨a ^ i.val, npow_mem_zpowers a i.val⟩
    rw [map_pow, mapsEx03BoundedPowers]
  · intro b e
    apply Subtype.ext
    have h := congrArg (fun g : zpowers a →* G => g (mapsExGenerator a)) e
    rw [mapsEx03GeneratorImage] at h
    exact h.symm

end IntegerAndNormalFormExercises
section HomomorphismsFromResiduesExercises

open Subgroup

variable {G : Type*} [Group G]

private abbrev MapsExCyclic (n : ℕ) := Multiplicative (ZMod n)
private abbrev mapsExResidueGenerator (n : ℕ) : MapsExCyclic n := Multiplicative.ofAdd 1

private def mapsExIntegerAdditiveImage (b : G) : ℤ →+ Additive G where
  toFun k := Additive.ofMul (b ^ k)
  map_zero' := zpow_zero b
  map_add' x y := zpow_add b x y

private def mapsExResidueMap (n : ℕ) (b : G) (period : b ^ n = 1) : MapsExCyclic n →* G :=
  (ZMod.lift n ⟨mapsExIntegerAdditiveImage b,
    by change b ^ (n : ℤ) = 1; rwa [zpow_natCast]⟩).toMultiplicativeLeft

private theorem mapsExResidueMapInt (n : ℕ) (b : G) (period : b ^ n = 1) (k : ℤ) :
    mapsExResidueMap n b period (Multiplicative.ofAdd (k : ZMod n)) = b ^ k := by
  change (ZMod.lift n ⟨mapsExIntegerAdditiveImage b, _⟩ (k : ZMod n)).toMul = _
  rw [ZMod.lift_coe]
  rfl

private theorem mapsExResidueMapVal (n : ℕ) [NeZero n] (b : G) (period : b ^ n = 1) (k : MapsExCyclic n) :
    mapsExResidueMap n b period k = b ^ k.toAdd.val := by
  have h := mapsExResidueMapInt n b period (k.toAdd.val : ℤ)
  rwa [Int.cast_natCast, ZMod.natCast_zmod_val, zpow_natCast] at h

private theorem mapsExResidueMapOne (n : ℕ) (b : G) (period : b ^ n = 1) :
    mapsExResidueMap n b period (mapsExResidueGenerator n) = b := by
  simpa only [Int.cast_one, zpow_one] using mapsExResidueMapInt n b period 1

private theorem mapsExGeneratorPower (n : ℕ) (k : ℤ) :
    (mapsExResidueGenerator n) ^ k = Multiplicative.ofAdd (k : ZMod n) := by
  change k • (1 : ZMod n) = k
  exact zsmul_one k

private theorem mapsExGeneratorPeriod (n : ℕ) : mapsExResidueGenerator n ^ n = 1 := by
  rw [← zpow_natCast, mapsExGeneratorPower, Int.cast_natCast, ZMod.natCast_self]
  rfl

private theorem mapsExAnyResidueMap (n : ℕ) (f : MapsExCyclic n →* G) (k : ℤ) :
    f (Multiplicative.ofAdd (k : ZMod n)) = f (mapsExResidueGenerator n) ^ k := by
  rw [← mapsExGeneratorPower, map_zpow]

private def mapsExResidueHomEquiv (n : ℕ) :
    (MapsExCyclic n →* G) ≃ {b : G // b ^ n = 1} where
  toFun f := ⟨f (mapsExResidueGenerator n), by rw [← map_pow, mapsExGeneratorPeriod, map_one]⟩
  invFun b := mapsExResidueMap n b.val b.property
  left_inv f := by
    apply MonoidHom.ext
    intro x
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.toAdd
    have eq : Multiplicative.ofAdd (k : ZMod n) = x := hk
    change mapsExResidueMap n (f (mapsExResidueGenerator n)) _ x = f x
    rw [← eq, mapsExResidueMapInt, mapsExAnyResidueMap]
  right_inv b := Subtype.ext (mapsExResidueMapOne _ _ _)

private theorem mapsExResidueImages (n : ℕ) (f : MapsExCyclic n →* G) :
    f.range = zpowers (f (mapsExResidueGenerator n)) := by
  apply le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.toAdd
    have eq : Multiplicative.ofAdd (k : ZMod n) = x := hk
    rw [← eq, mapsExAnyResidueMap]
    exact zpow_mem_zpowers _ _
  · exact (zpowers_le (H := f.range)).mpr ⟨mapsExResidueGenerator n, rfl⟩

private theorem mapsExResidueInjectiveIff (n : ℕ) (f : MapsExCyclic n →* G) :
    Function.Injective f ↔ orderOf (f (mapsExResidueGenerator n)) = n := by
  constructor
  · intro inj
    exact (orderOf_injective f inj _).trans (ZMod.addOrderOf_one n)
  · intro order x y he
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.toAdd
    obtain ⟨l, hl⟩ := ZMod.intCast_surjective y.toAdd
    have xeq : Multiplicative.ofAdd (k : ZMod n) = x := hk
    have yeq : Multiplicative.ofAdd (l : ZMod n) = y := hl
    rw [← xeq, ← yeq, mapsExAnyResidueMap, mapsExAnyResidueMap] at he
    have congr := zpow_eq_zpow_iff_modEq.mp he
    rw [order] at congr
    rw [← xeq, ← yeq]
    exact (ZMod.intCast_eq_intCast_iff k l n).mpr congr

private abbrev mapsExC4Two : MapsExCyclic 4 := Multiplicative.ofAdd 2
private abbrev mapsExC6Three : MapsExCyclic 6 := Multiplicative.ofAdd 3
private def mapsEx01SixToFour : MapsExCyclic 6 →* MapsExCyclic 4 :=
  mapsExResidueMap 6 mapsExC4Two (by decide)
private def mapsEx01FourToSix : MapsExCyclic 4 →* MapsExCyclic 6 :=
  mapsExResidueMap 4 mapsExC6Three (by decide)

-- The divisibility tests used to find the generator images, for all integer exponents.
theorem mapsEx01DivisibilityTests (t : ℤ) :
    (((mapsExResidueGenerator 4) ^ t) ^ (6 : ℕ) = 1 ↔ Even t) ∧
    (((mapsExResidueGenerator 6) ^ t) ^ (4 : ℕ) = 1 ↔ (3 : ℤ) ∣ t) := by
  have order4 : orderOf (mapsExResidueGenerator 4) = 4 := ZMod.addOrderOf_one 4
  have order6 : orderOf (mapsExResidueGenerator 6) = 6 := ZMod.addOrderOf_one 6
  constructor
  · rw [← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, order4]
    change (4 : ℤ) ∣ t * 6 ↔ Even t
    rw [even_iff_two_dvd]
    omega
  · rw [← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, order6]
    change (6 : ℤ) ∣ t * 4 ↔ (3 : ℤ) ∣ t
    omega

-- x.grp.homs.maps-from-cyclic.01, the two possible images in each direction and the two counts.
theorem mapsEx01PossibleGeneratorImages :
    (∀ x : MapsExCyclic 4, x ^ 6 = 1 ↔ x = 1 ∨ x = mapsExC4Two) ∧
    (∀ x : MapsExCyclic 6, x ^ 4 = 1 ↔ x = 1 ∨ x = mapsExC6Three) ∧
    Nat.card (MapsExCyclic 6 →* MapsExCyclic 4) = Nat.gcd 6 4 ∧
    Nat.card (MapsExCyclic 4 →* MapsExCyclic 6) = Nat.gcd 4 6 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [Nat.card_congr (mapsExResidueHomEquiv 6 : (_ →* MapsExCyclic 4) ≃ _)]
    rw [Nat.subtype_card (Finset.univ.filter (fun x : MapsExCyclic 4 => x ^ 6 = 1))
      (fun x => by simp)]
    decide
  · rw [Nat.card_congr (mapsExResidueHomEquiv 4 : (_ →* MapsExCyclic 6) ≃ _)]
    rw [Nat.subtype_card (Finset.univ.filter (fun x : MapsExCyclic 6 => x ^ 4 = 1))
      (fun x => by simp)]
    decide

theorem mapsEx01AllMaps :
    (∀ f : MapsExCyclic 6 →* MapsExCyclic 4, f = 1 ∨ f = mapsEx01SixToFour) ∧
    (∀ f : MapsExCyclic 4 →* MapsExCyclic 6, f = 1 ∨ f = mapsEx01FourToSix) := by
  constructor
  · intro f
    have period := (mapsExResidueHomEquiv 6 f).property
    change f (mapsExResidueGenerator 6) ^ 6 = 1 at period
    rcases (mapsEx01PossibleGeneratorImages.1 _).mp period with t | nontrivial
    · left
      apply (mapsExResidueHomEquiv 6).injective
      apply Subtype.ext
      change f (mapsExResidueGenerator 6) = 1
      exact t
    · right
      apply (mapsExResidueHomEquiv 6).injective
      apply Subtype.ext
      change f (mapsExResidueGenerator 6) = mapsEx01SixToFour (mapsExResidueGenerator 6)
      rw [mapsEx01SixToFour, mapsExResidueMapOne]
      exact nontrivial
  · intro f
    have period := (mapsExResidueHomEquiv 4 f).property
    change f (mapsExResidueGenerator 4) ^ 4 = 1 at period
    rcases (mapsEx01PossibleGeneratorImages.2.1 _).mp period with t | nontrivial
    · left
      apply (mapsExResidueHomEquiv 4).injective
      apply Subtype.ext
      change f (mapsExResidueGenerator 4) = 1
      exact t
    · right
      apply (mapsExResidueHomEquiv 4).injective
      apply Subtype.ext
      change f (mapsExResidueGenerator 4) = mapsEx01FourToSix (mapsExResidueGenerator 4)
      rw [mapsEx01FourToSix, mapsExResidueMapOne]
      exact nontrivial

theorem mapsEx01TrivialImageAndKernel (n m : ℕ) :
    (1 : MapsExCyclic n →* MapsExCyclic m).range = ⊥ ∧
    (1 : MapsExCyclic n →* MapsExCyclic m).ker = ⊤ := by
  constructor
  · ext x
    exact ⟨fun ⟨_, h⟩ => mem_bot.mpr h.symm, fun h => ⟨1, (mem_bot.mp h).symm⟩⟩
  · ext x
    exact ⟨fun _ => mem_top _, fun _ => MonoidHom.mem_ker.mpr rfl⟩

theorem mapsEx01SixToFourKernelImage :
    mapsEx01SixToFour (mapsExResidueGenerator 6) = mapsExC4Two ∧
    (mapsEx01SixToFour.range : Set (MapsExCyclic 4)) = {1, mapsExC4Two} ∧
    (mapsEx01SixToFour.ker : Set (MapsExCyclic 6)) =
      {1, Multiplicative.ofAdd 2, Multiplicative.ofAdd 4} := by
  have values (x : MapsExCyclic 6) : mapsEx01SixToFour x = mapsExC4Two ^ x.toAdd.val :=
    mapsExResidueMapVal _ _ _ _
  refine ⟨mapsExResidueMapOne _ _ _, ?_, ?_⟩
  · ext y
    change (∃ x : MapsExCyclic 6, mapsEx01SixToFour x = y) ↔ y = 1 ∨ y = mapsExC4Two
    simp only [values]
    exact (by decide : ∀ y : MapsExCyclic 4, (∃ x : MapsExCyclic 6, mapsExC4Two ^ x.toAdd.val = y) ↔
      y = 1 ∨ y = mapsExC4Two) y
  · ext x
    change mapsEx01SixToFour x = 1 ↔ x = 1 ∨ x = Multiplicative.ofAdd 2 ∨ x = Multiplicative.ofAdd 4
    rw [values]
    exact (by decide : ∀ x : MapsExCyclic 6, mapsExC4Two ^ x.toAdd.val = 1 ↔
      x = 1 ∨ x = Multiplicative.ofAdd 2 ∨ x = Multiplicative.ofAdd 4) x

theorem mapsEx01FourToSixKernelImage :
    mapsEx01FourToSix (mapsExResidueGenerator 4) = mapsExC6Three ∧
    (mapsEx01FourToSix.range : Set (MapsExCyclic 6)) = {1, mapsExC6Three} ∧
    (mapsEx01FourToSix.ker : Set (MapsExCyclic 4)) = {1, Multiplicative.ofAdd 2} := by
  have values (x : MapsExCyclic 4) : mapsEx01FourToSix x = mapsExC6Three ^ x.toAdd.val :=
    mapsExResidueMapVal _ _ _ _
  refine ⟨mapsExResidueMapOne _ _ _, ?_, ?_⟩
  · ext y
    change (∃ x : MapsExCyclic 4, mapsEx01FourToSix x = y) ↔ y = 1 ∨ y = mapsExC6Three
    simp only [values]
    exact (by decide : ∀ y : MapsExCyclic 6, (∃ x : MapsExCyclic 4, mapsExC6Three ^ x.toAdd.val = y) ↔
      y = 1 ∨ y = mapsExC6Three) y
  · ext x
    change mapsEx01FourToSix x = 1 ↔ x = 1 ∨ x = Multiplicative.ofAdd 2
    rw [values]
    exact (by decide : ∀ x : MapsExCyclic 4, mapsExC6Three ^ x.toAdd.val = 1 ↔
      x = 1 ∨ x = Multiplicative.ofAdd 2) x

end HomomorphismsFromResiduesExercises
section SmallSymmetricHomomorphismsExercise

open Subgroup

private abbrev MapsExS4 := Equiv.Perm (Fin 4)

private def mapsEx04PermutationsByCycles (lengths : Multiset ℕ) : Finset MapsExS4 :=
  Finset.univ.filter (fun x => x.cycleType = lengths)

private def mapsEx04PowersTable (p : MapsExS4) : Finset MapsExS4 :=
  Finset.univ.image (fun i : Fin 4 => p ^ i.val)

private def mapsEx04ImageTables : Finset (Finset MapsExS4) :=
  (Finset.univ.filter (fun p : MapsExS4 => p ^ 4 = 1)).image mapsEx04PowersTable

private def mapsEx04OrderImageTables (n : ℕ) : Finset (Finset MapsExS4) :=
  (Finset.univ.filter (fun p : MapsExS4 => p.cycleType.lcm = n)).image mapsEx04PowersTable

-- x.grp.homs.maps-from-cyclic.04, cycle-type counts and grouping of the images.
theorem mapsEx04CycleCounts :
    (mapsEx04PermutationsByCycles (∅ : Multiset ℕ)).card = 1 ∧
    (mapsEx04PermutationsByCycles ({2} : Multiset ℕ)).card = 6 ∧
    (mapsEx04PermutationsByCycles ({2, 2} : Multiset ℕ)).card = 3 ∧
    (mapsEx04PermutationsByCycles ({3} : Multiset ℕ)).card = 8 ∧
    (mapsEx04PermutationsByCycles ({4} : Multiset ℕ)).card = 6 ∧
    (Finset.univ.filter (fun p : MapsExS4 => p ^ 4 = 1)).card = 16 := by
  decide

theorem mapsEx04ImageTablesCount :
    mapsEx04ImageTables = mapsEx04OrderImageTables 1 ∪ mapsEx04OrderImageTables 2 ∪
      mapsEx04OrderImageTables 4 ∧
    (mapsEx04OrderImageTables 1).card = 1 ∧ (mapsEx04OrderImageTables 2).card = 9 ∧
    (mapsEx04OrderImageTables 4).card = 3 ∧ mapsEx04ImageTables.card = 13 := by
  decide

private theorem mapsEx04PowerTableCarrier (p : MapsExS4) (period : p ^ 4 = 1) :
    (mapsEx04PowersTable p : Set MapsExS4) = (zpowers p : Set MapsExS4) := by
  let f := mapsExResidueMap 4 p period
  have image := mapsExResidueImages 4 f
  change f.range = zpowers (mapsExResidueMap 4 p period (mapsExResidueGenerator 4)) at image
  rw [mapsExResidueMapOne] at image
  rw [← image]
  ext y
  constructor
  · intro hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    refine ⟨Multiplicative.ofAdd (i.val : ZMod 4), ?_⟩
    change mapsExResidueMap 4 p period (Multiplicative.ofAdd (i.val : ZMod 4)) = _
    rw [mapsExResidueMapVal]
    change p ^ (i.val : ZMod 4).val = p ^ i.val
    rw [ZMod.val_natCast_of_lt i.isLt]
  · rintro ⟨x, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨⟨x.toAdd.val, ZMod.val_lt x.toAdd⟩, Finset.mem_univ _, ?_⟩
    exact (mapsExResidueMapVal 4 p period x).symm

theorem mapsEx04InverseDoesNotChangeImage (p : MapsExS4) (period : p ^ 4 = 1) :
    mapsEx04PowersTable p⁻¹ = mapsEx04PowersTable p := by
  have inversePeriod : (p⁻¹) ^ 4 = 1 := by rw [inv_pow, period, inv_one]
  apply Finset.coe_injective
  rw [mapsEx04PowerTableCarrier p⁻¹ inversePeriod, mapsEx04PowerTableCarrier p period, zpowers_inv]

theorem mapsEx04FourCyclesShareOnlyWithTheirInverse (p q : MapsExS4)
    (hp : p.cycleType = ({4} : Multiset ℕ)) (hq : q.cycleType = ({4} : Multiset ℕ)) :
    mapsEx04PowersTable p = mapsEx04PowersTable q ↔ p = q ∨ p = q⁻¹ :=
  (by decide : ∀ p q : MapsExS4, p.cycleType = ({4} : Multiset ℕ) →
    q.cycleType = ({4} : Multiset ℕ) →
    (mapsEx04PowersTable p = mapsEx04PowersTable q ↔ p = q ∨ p = q⁻¹)) p q hp hq

-- The count is of actual subgroups, identified with their distinct finite carriers.
theorem mapsEx04NumberOfImageSubgroups :
    Nat.card (Set.range (fun f : MapsExCyclic 4 →* MapsExS4 => f.range)) = 13 := by
  classical
  let I := Set.range (fun f : MapsExCyclic 4 →* MapsExS4 => f.range)
  let e (N : I) : ↥mapsEx04ImageTables := by
    refine ⟨(N.val : Set MapsExS4).toFinset, ?_⟩
    obtain ⟨f, hf⟩ := N.property
    let x := f (mapsExResidueGenerator 4)
    have xp : x ^ 4 = 1 := (mapsExResidueHomEquiv 4 f).property
    apply Finset.mem_image.mpr
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, xp⟩, ?_⟩
    apply Finset.coe_injective
    rw [Set.coe_toFinset, mapsEx04PowerTableCarrier x xp, ← mapsExResidueImages 4 f]
    exact congrArg (fun S : Subgroup MapsExS4 => (S : Set MapsExS4)) hf
  have eval (N : I) : ((e N).val : Set MapsExS4) = N.val := by
    change ↑((N.val : Set MapsExS4).toFinset) = (N.val : Set MapsExS4)
    exact Set.coe_toFinset _
  have bij : Function.Bijective e := by
    constructor
    · intro N M h
      apply Subtype.ext
      apply SetLike.coe_injective
      rw [← eval N, ← eval M, h]
    · intro t
      obtain ⟨x, hx, ht⟩ := Finset.mem_image.mp t.property
      have xp := (Finset.mem_filter.mp hx).2
      let f := mapsExResidueMap 4 x xp
      let N : I := ⟨f.range, f, rfl⟩
      refine ⟨N, Subtype.ext (Finset.coe_injective ?_)⟩
      rw [eval N, ← ht, mapsEx04PowerTableCarrier x xp]
      change (f.range : Set MapsExS4) = ↑(zpowers x)
      rw [mapsExResidueImages 4 f]
      change (zpowers (mapsExResidueMap 4 x xp (mapsExResidueGenerator 4)) : Set MapsExS4) = _
      rw [mapsExResidueMapOne]
  exact ((Nat.card_congr (Equiv.ofBijective e bij)).trans (Nat.card_eq_finsetCard _)).trans
    mapsEx04ImageTablesCount.2.2.2.2

theorem mapsEx04NumberOfHomomorphismsAndInjections :
    Nat.card (MapsExCyclic 4 →* MapsExS4) = 16 ∧
    Nat.card {f : MapsExCyclic 4 →* MapsExS4 // Function.Injective f} = 6 := by
  constructor
  · rw [Nat.card_congr (mapsExResidueHomEquiv 4 : (_ →* MapsExS4) ≃ _)]
    rw [Nat.subtype_card (Finset.univ.filter (fun p : MapsExS4 => p ^ 4 = 1))
      (fun p => by simp)]
    exact mapsEx04CycleCounts.2.2.2.2.2
  · let e : {f : MapsExCyclic 4 →* MapsExS4 // Function.Injective f} ≃ {p : MapsExS4 // orderOf p = 4} :=
      { toFun := fun f => ⟨f.val (mapsExResidueGenerator 4), (mapsExResidueInjectiveIff 4 _).mp f.property⟩
        invFun := fun p => by
          have period : p.val ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp p.property.dvd
          let f := mapsExResidueMap 4 p.val period
          refine ⟨f, (mapsExResidueInjectiveIff 4 f).mpr ?_⟩
          change orderOf (mapsExResidueMap 4 p.val period (mapsExResidueGenerator 4)) = 4
          rw [mapsExResidueMapOne, p.property]
        left_inv := fun f => Subtype.ext ((mapsExResidueHomEquiv 4).left_inv f.val)
        right_inv := fun p => Subtype.ext (mapsExResidueMapOne 4 p.val
          (orderOf_dvd_iff_pow_eq_one.mp p.property.dvd)) }
    rw [Nat.card_congr e, Nat.subtype_card
      (Finset.univ.filter (fun p : MapsExS4 => p.cycleType.lcm = 4))
      (fun p => by simp)]
    decide

end SmallSymmetricHomomorphismsExercise
section CompatibilityAgreementAndExtensionsExercises

open Subgroup

variable {G H : Type*} [Group G] [Group H]

-- x.grp.homs.maps-from-cyclic.05, a periodic exponent rule can descend only with the period condition.
theorem mapsEx05PeriodCondition (h : H) (n : ℕ) :
    (∀ k : ℤ, h ^ k = h ^ (k + n : ℤ)) ↔ h ^ n = 1 := by
  constructor
  · intro wellDefined
    have e := wellDefined 0
    rw [zero_add, zpow_zero, zpow_natCast] at e
    exact e.symm
  · intro period k
    rw [zpow_add, zpow_natCast, period, mul_one]

theorem mapsEx05InconsistentResidueRule :
    (mapsExResidueGenerator 2) ^ (0 : ℕ) = (mapsExResidueGenerator 2) ^ (2 : ℕ) ∧
    (mapsExResidueGenerator 3) ^ (0 : ℕ) ≠ (mapsExResidueGenerator 3) ^ (2 : ℕ) ∧
    ¬ ∃ f : MapsExCyclic 2 →* MapsExCyclic 3,
      f (mapsExResidueGenerator 2) = mapsExResidueGenerator 3 := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨f, gen⟩
  have contradiction : (mapsExResidueGenerator 3) ^ 2 = 1 := by
    rw [← gen, ← map_pow, mapsExGeneratorPeriod, map_one]
  exact (by decide : (mapsExResidueGenerator 3) ^ 2 ≠ 1) contradiction

private def mapsExAgreement (f g : G →* H) : Subgroup G where
  carrier := {x | f x = g x}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change f x = g x at hx
    change f y = g y at hy
    change f (x * y) = g (x * y)
    rw [map_mul, map_mul, hx, hy]
  inv_mem' {x} hx := by
    change f x = g x at hx
    change f x⁻¹ = g x⁻¹
    rw [map_inv, map_inv, hx]

-- x.grp.homs.maps-from-cyclic.06(a), use 4 - 3 = 1 in the agreement subgroup.
theorem mapsEx06ThreeAndFourSuffice (f g : MapsExCyclic 12 →* G)
    (three : f (Multiplicative.ofAdd 3) = g (Multiplicative.ofAdd 3))
    (four : f (Multiplicative.ofAdd 4) = g (Multiplicative.ofAdd 4)) : f = g := by
  let A := mapsExAgreement f g
  have e : (Multiplicative.ofAdd 4 : MapsExCyclic 12) *
      (Multiplicative.ofAdd 3 : MapsExCyclic 12)⁻¹ = mapsExResidueGenerator 12 := by decide
  have mem : mapsExResidueGenerator 12 ∈ A := e ▸ A.mul_mem four (A.inv_mem three)
  exact (mapsExResidueHomEquiv 12).injective (Subtype.ext mem)

theorem mapsEx06SixAndTenGenerateEvenIntegers :
    AddSubgroup.closure ({6, 10} : Set ℤ) = AddSubgroup.zmultiples (2 : ℤ) := by
  apply le_antisymm ?_ ?_
  · apply (AddSubgroup.closure_le (K := AddSubgroup.zmultiples (2 : ℤ))).mpr
    intro x h
    rcases Set.mem_insert_iff.mp h with rfl | last
    · exact Int.mem_zmultiples_iff.mpr (by decide)
    · obtain rfl := Set.mem_singleton_iff.mp last
      exact Int.mem_zmultiples_iff.mpr (by decide)
  · apply AddSubgroup.zmultiples_le.mpr
    let L := AddSubgroup.closure ({6, 10} : Set ℤ)
    have six : (6 : ℤ) ∈ L := AddSubgroup.subset_closure (by simp)
    have ten : (10 : ℤ) ∈ L := AddSubgroup.subset_closure (by simp)
    have eq : (2 : ℤ) • (6 : ℤ) - 10 = 2 := by decide
    exact eq ▸ L.sub_mem (L.zsmul_mem six 2) ten

-- x.grp.homs.maps-from-cyclic.06(b), the two maps from Z agree on 6 and 10 only.
theorem mapsEx06AgreementOnSixTenFails :
    let f : ℤ →+ ZMod 2 := 0
    let g : ℤ →+ ZMod 2 := Int.castAddHom (ZMod 2)
    f 6 = g 6 ∧ f 10 = g 10 ∧ f 1 ≠ g 1 ∧ f ≠ g := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro eq
  exact (by decide : (0 : ZMod 2) ≠ 1) (congrArg (fun h : ℤ →+ ZMod 2 => h 1) eq)

theorem mapsEx06AgreementOnExponentGCD (a : H) (f g : H →* G) (k l : ℤ)
    (h₁ : f (a ^ k) = g (a ^ k)) (h₂ : f (a ^ l) = g (a ^ l)) :
    f (a ^ (Int.gcd k l : ℤ)) = g (a ^ (Int.gcd k l : ℤ)) := by
  let A := mapsExAgreement f g
  have values : a ^ (k * Int.gcdA k l) * a ^ (l * Int.gcdB k l) ∈ A := by
    rw [zpow_mul, zpow_mul]
    exact A.mul_mem (A.zpow_mem h₁ _) (A.zpow_mem h₂ _)
  rw [← zpow_add, ← Int.gcd_eq_gcd_ab] at values
  exact values

theorem mapsEx06CoprimeWithOrderForcesEquality (n : ℕ) (f g : MapsExCyclic n →* G) (k l : ℤ)
    (coprime : Nat.gcd (Int.gcd k l) n = 1)
    (h₁ : f (Multiplicative.ofAdd (k : ZMod n)) = g (Multiplicative.ofAdd (k : ZMod n)))
    (h₂ : f (Multiplicative.ofAdd (l : ZMod n)) = g (Multiplicative.ofAdd (l : ZMod n))) : f = g := by
  let a := mapsExResidueGenerator n
  have one := mapsEx06AgreementOnExponentGCD a f g k l
    (by rw [mapsExGeneratorPower]; exact h₁) (by rw [mapsExGeneratorPower]; exact h₂)
  have two : f (a ^ (n : ℤ)) = g (a ^ (n : ℤ)) := by
    rw [zpow_natCast]
    change f (mapsExResidueGenerator n ^ n) = g (mapsExResidueGenerator n ^ n)
    rw [mapsExGeneratorPeriod, map_one, map_one]
  have final := mapsEx06AgreementOnExponentGCD a f g (Int.gcd k l : ℤ) (n : ℤ) one two
  have gcd : Int.gcd (Int.gcd k l : ℤ) (n : ℤ) = 1 := by simpa using coprime
  rw [gcd] at final
  change f (a ^ (1 : ℤ)) = g (a ^ (1 : ℤ)) at final
  rw [zpow_one] at final
  exact (mapsExResidueHomEquiv n).injective (Subtype.ext final)

-- For a common divisor r > 1, reduction to ZMod r supplies the opposite direction.
theorem mapsEx06NoncoprimeCounterexample (n : ℕ) (k l : ℤ)
    (large : 1 < Nat.gcd (Int.gcd k l) n) :
    let r := Nat.gcd (Int.gcd k l) n
    ∃ f g : MapsExCyclic n →* MapsExCyclic r,
      f (Multiplicative.ofAdd (k : ZMod n)) = g (Multiplicative.ofAdd (k : ZMod n)) ∧
      f (Multiplicative.ofAdd (l : ZMod n)) = g (Multiplicative.ofAdd (l : ZMod n)) ∧
      f (mapsExResidueGenerator n) ≠ g (mapsExResidueGenerator n) := by
  let r := Nat.gcd (Int.gcd k l) n
  let cast := ZMod.castHom (Nat.gcd_dvd_right (Int.gcd k l) n) (ZMod r)
  let f : MapsExCyclic n →* MapsExCyclic r := 1
  let g : MapsExCyclic n →* MapsExCyclic r := cast.toAddMonoidHom.toMultiplicative
  have d : (r : ℤ) ∣ (Int.gcd k l : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left (Int.gcd k l) n)
  have dk := d.trans (Int.gcd_dvd_left k l)
  have dl := d.trans (Int.gcd_dvd_right k l)
  have zero (u : ℤ) (hu : (r : ℤ) ∣ u) : g (Multiplicative.ofAdd (u : ZMod n)) = 1 := by
    change cast (u : ZMod n) = 0
    rw [map_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd u r).mpr hu
  refine ⟨f, g, (zero k dk).symm, (zero l dl).symm, ?_⟩
  intro eq
  have bad : (1 : ZMod r) = 0 := by
    change 0 = cast 1 at eq
    rw [map_one] at eq
    exact eq.symm
  have div : r ∣ 1 := Int.natCast_dvd_natCast.mp
    ((ZMod.intCast_zmod_eq_zero_iff_dvd 1 r).mp (by simpa only [Int.cast_one] using bad))
  exact (Nat.ne_of_gt large) (Nat.dvd_one.mp div)

-- x.grp.homs.maps-from-cyclic.07(a), multiplication by two gives coordinates on 2Z.
private abbrev MapsExEven := AddSubgroup.zmultiples (2 : ℤ)

private noncomputable def mapsEx07EvenToParity : MapsExEven →+ ZMod 2 :=
  (Int.castAddHom (ZMod 2)).comp (AddSubgroup.zmultiplesEquivInt (by decide : (2 : ℤ) ≠ 0)).toAddMonoidHom

theorem mapsEx07EvenToParityFormula (k : ℤ) :
    mapsEx07EvenToParity ⟨2 * k, Int.mem_zmultiples_iff.mpr ⟨k, rfl⟩⟩ = (k : ZMod 2) := by
  have h := AddSubgroup.zmultiplesEquivInt_apply_zsmul (by decide : (2 : ℤ) ≠ 0) k
  change (↑((AddSubgroup.zmultiplesEquivInt (by decide : (2 : ℤ) ≠ 0))
    ⟨2 * k, Int.mem_zmultiples_iff.mpr ⟨k, rfl⟩⟩) : ZMod 2) = _
  have e : (⟨2 * k, Int.mem_zmultiples_iff.mpr ⟨k, rfl⟩⟩ : MapsExEven) =
      ⟨k • (2 : ℤ), AddSubgroup.zsmul_mem_zmultiples 2 k⟩ :=
    Subtype.ext (show (2 * k : ℤ) = k • (2 : ℤ) by rw [Int.zsmul_eq_mul, mul_comm])
  rw [e, h]

theorem mapsEx07ParityCannotExtend :
    ¬ ∃ f : ℤ →+ ZMod 2, ∀ x : MapsExEven, f x.val = mapsEx07EvenToParity x := by
  rintro ⟨f, ext⟩
  have h := ext ⟨2 * 1, Int.mem_zmultiples_iff.mpr ⟨1, rfl⟩⟩
  rw [mapsEx07EvenToParityFormula] at h
  change f ((1 : ℤ) + 1) = 1 at h
  rw [map_add] at h
  exact (by decide : ∀ x : ZMod 2, x+x ≠ 1) (f 1) h

private abbrev MapsExC4Square := zpowers (Multiplicative.ofAdd (2 : ZMod 4))
private abbrev mapsExC4SquareGenerator : MapsExC4Square :=
  ⟨Multiplicative.ofAdd 2, mem_zpowers _⟩

private theorem mapsExC4SquarePeriod : mapsExC4SquareGenerator ^ 2 = 1 :=
  Subtype.ext (by decide : (Multiplicative.ofAdd (2 : ZMod 4)) ^ 2 = 1)

private noncomputable def mapsEx07FiniteParityEquiv : MapsExCyclic 2 ≃* MapsExC4Square := by
  let f := mapsExResidueMap 2 mapsExC4SquareGenerator mapsExC4SquarePeriod
  have gen : f (mapsExResidueGenerator 2) = mapsExC4SquareGenerator := mapsExResidueMapOne _ _ _
  have order : orderOf mapsExC4SquareGenerator = 2 := by
    exact (Subgroup.orderOf_coe mapsExC4SquareGenerator).symm.trans
      (orderOf_eq_prime (by decide : (Multiplicative.ofAdd (2 : ZMod 4)) ^ 2 = 1) (by decide))
  refine MulEquiv.ofBijective f ⟨(mapsExResidueInjectiveIff 2 f).mpr (gen.symm ▸ order), ?_⟩
  apply MonoidHom.range_eq_top.mp
  rw [mapsExResidueImages, gen]
  apply top_unique
  intro x _
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp x.property
  exact ⟨k, Subtype.ext hk⟩

-- x.grp.homs.maps-from-cyclic.07(b), the nonidentity generator is a square in C4.
theorem mapsEx07FiniteParityCannotExtend :
    let θ := mapsEx07FiniteParityEquiv.symm
    θ mapsExC4SquareGenerator = mapsExResidueGenerator 2 ∧
    ¬ ∃ F : MapsExCyclic 4 →* MapsExCyclic 2, ∀ x : MapsExC4Square, F x.val = θ x := by
  have gen : mapsEx07FiniteParityEquiv (mapsExResidueGenerator 2) = mapsExC4SquareGenerator := by
    change mapsExResidueMap 2 mapsExC4SquareGenerator mapsExC4SquarePeriod (mapsExResidueGenerator 2) = _
    exact mapsExResidueMapOne _ _ _
  have target : mapsEx07FiniteParityEquiv.symm mapsExC4SquareGenerator = mapsExResidueGenerator 2 :=
    gen ▸ mapsEx07FiniteParityEquiv.symm_apply_apply _
  refine ⟨target, ?_⟩
  rintro ⟨f, ext⟩
  have h := ext mapsExC4SquareGenerator
  change f (Multiplicative.ofAdd (2 : ZMod 4)) = mapsEx07FiniteParityEquiv.symm mapsExC4SquareGenerator at h
  rw [target, ← (show (mapsExResidueGenerator 4) ^ (2 : ℕ) = Multiplicative.ofAdd (2 : ZMod 4) by decide),
    map_pow] at h
  have all := (by decide : ∀ x : MapsExCyclic 2, x ^ 2 = 1) (f (mapsExResidueGenerator 4))
  exact (by decide : (1 : MapsExCyclic 2) ≠ mapsExResidueGenerator 2) (all.symm.trans h)

end CompatibilityAgreementAndExtensionsExercises

end

section

set_option maxRecDepth 9000

open Subgroup

abbrev MapsLateCyclic (n : ℕ) := Multiplicative (ZMod n)
private abbrev mapsLateGenerator (n : ℕ) : MapsLateCyclic n := Multiplicative.ofAdd 1

private theorem mapsLateGeneratorZPower (n : ℕ) (k : ℤ) :
    mapsLateGenerator n ^ k = Multiplicative.ofAdd (k : ZMod n) := by
  change k • (1 : ZMod n) = k
  exact zsmul_one k

private theorem mapsLateGenerated (n : ℕ) : zpowers (mapsLateGenerator n) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨k,hk⟩ := ZMod.intCast_surjective x.toAdd
  exact mem_zpowers_iff.mpr ⟨k,(mapsLateGeneratorZPower _ _).trans hk⟩

private theorem mapsLateGeneratorOrder (n : ℕ) : orderOf (mapsLateGenerator n) = n :=
  ZMod.addOrderOf_one n

private noncomputable def mapsLateHomImages {H : Type*} [Group H] (n : ℕ) :
    (MapsLateCyclic n →* H) ≃ {x : H // x^n=1} :=
  (generatorImageEquiv (mapsLateGenerator n) (mapsLateGenerated n)).trans
    (Equiv.subtypeEquivRight (by rw [mapsLateGeneratorOrder]; intro x; rfl))

private theorem mapsLateHomImagesValue {H : Type*} [Group H] (n : ℕ) (f : MapsLateCyclic n →* H) :
    (mapsLateHomImages n f).val = f (mapsLateGenerator n) := rfl

private def mapsLateExactOrder {H : Type*} [Group H] (x : H) (n : ℕ) : Prop :=
  x^n=1 ∧ ∀ k : Fin n, 0 < k.val → x^k.val ≠ 1

private instance {H : Type*} [Group H] [DecidableEq H] (x : H) (n : ℕ) :
    Decidable (mapsLateExactOrder x n) := by unfold mapsLateExactOrder; infer_instance

private theorem mapsLateExactOrderIff {H : Type*} [Group H] (x : H) {n : ℕ} (pos : 0 < n) :
    mapsLateExactOrder x n ↔ orderOf x = n := by
  rw [orderOf_eq_iff pos]
  exact ⟨fun h => ⟨h.1,fun k hlt hk => h.2 ⟨k,hlt⟩ hk⟩,
    fun h => ⟨h.1,fun k hk => h.2 k.val k.isLt hk⟩⟩

private def mapsLateRootCount (H : Type*) [Group H] [Fintype H] [DecidableEq H] (n : ℕ) : ℕ :=
  (Finset.univ.filter fun x : H => x^n=1).card

private def mapsLateExactCount (H : Type*) [Group H] [Fintype H] [DecidableEq H] (n : ℕ) : ℕ :=
  (Finset.univ.filter fun x : H => mapsLateExactOrder x n).card

private theorem mapsLateRootCountAsCard {H : Type*} [Group H] [Fintype H] [DecidableEq H] (n : ℕ) :
    mapsLateRootCount H n = Nat.card {x : H // x^n=1} := by
  have e : ↑(Finset.univ.filter fun x : H => x^n=1) = {x : H | x^n=1} := by ext x; simp
  exact (Set.ncard_coe_finset _).symm.trans (congrArg Set.ncard e)

private theorem mapsLateExactCountAsCard {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    {n : ℕ} (pos : 0 < n) : mapsLateExactCount H n = Nat.card {x : H // orderOf x = n} := by
  have e : ↑(Finset.univ.filter fun x : H => mapsLateExactOrder x n) = {x : H | orderOf x = n} := by
    ext x
    simp [mapsLateExactOrderIff _ pos]
  exact (Set.ncard_coe_finset _).symm.trans (congrArg Set.ncard e)

private abbrev maps08C := mapsLateGenerator 18

private def maps08Root (j : Fin 6) : {x : MapsLateCyclic 18 // x^12=1} :=
  ⟨maps08C^(3*j.val),(by decide : ∀ j : Fin 6, (maps08C^(3*j.val))^12=1) j⟩

private noncomputable def maps08HomEnumeration : Fin 6 ≃ (MapsLateCyclic 12 →* MapsLateCyclic 18) := by
  have inject (i j : Fin 6) : maps08C^(3*i.val) = maps08C^(3*j.val) → i=j := by decide +revert
  have onto : ∀ x : MapsLateCyclic 18, x^12=1 → ∃ j : Fin 6, maps08C^(3*j.val)=x := by decide
  let e := Equiv.ofBijective maps08Root ⟨fun i j h => inject i j (congrArg Subtype.val h),
     fun x => let ⟨j,h⟩ := onto x.val x.property; ⟨j,Subtype.ext h⟩⟩
  exact e.trans (mapsLateHomImages 12).symm

theorem mapsExercise08ImagesListed (j : Fin 6) :
    (maps08HomEnumeration j) (mapsLateGenerator 12) = maps08C^(3*j.val) := by
  change ((mapsLateHomImages 12) (maps08HomEnumeration j)).val = _
  unfold maps08HomEnumeration
  rw [Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem mapsExercise08SixHomomorphisms :
    Nat.card (MapsLateCyclic 12 →* MapsLateCyclic 18) = 6 :=
  (Nat.card_congr maps08HomEnumeration).symm.trans (Nat.card_fin 6)

theorem mapsExercise08NoInjectiveHom (f : MapsLateCyclic 12 →* MapsLateCyclic 18) :
    ¬ Function.Injective f := by
  intro inj
  have d := orderOf_dvd_natCard (f (mapsLateGenerator 12))
  have card : Nat.card (MapsLateCyclic 18) = 18 := by rw [Nat.card_eq_fintype_card]; decide
  rw [card,orderOf_injective f inj,mapsLateGeneratorOrder] at d
  exact (by decide : ¬ 12 ∣ 18) d

private theorem maps08ListedOrders :
    ∀ j : Fin 6, mapsLateExactOrder (maps08C^(3*j.val))
      (![1,6,3,2,3,6] j) := by decide

theorem mapsExercise08ConcreteImageOrders (j : Fin 6) :
    Nat.card (zpowers (maps08C^(3*j.val))) = (![1,6,3,2,3,6] j) := by
  rw [Nat.card_zpowers]
  have pos : 0 < (![1,6,3,2,3,6] j) := (by decide : ∀ j : Fin 6, 0 < (![1,6,3,2,3,6] j)) j
  exact (mapsLateExactOrderIff _ pos).mp (maps08ListedOrders j)

theorem mapsExercise08NamedImageMultiplicity :
    ([1,2,3,6,9,18] : List ℕ).map (fun d =>
      (Finset.univ.filter fun j : Fin 6 => (![1,6,3,2,3,6] j) = d).card) = [1,1,2,2,0,0] := by
  decide

private abbrev MapsLateA4 := alternatingGroup (Fin 4)
private abbrev MapsLateS3 := Equiv.Perm (Fin 3)
private abbrev MapsLateQ8 := QuaternionGroup 2

private noncomputable def mapsLateInjectiveImages {H : Type*} [Group H] {n : ℕ} [NeZero n] :
    {f : MapsLateCyclic n →* H // Function.Injective f} ≃ {x : H // orderOf x=n} := by
  have iff (f : MapsLateCyclic n →* H) :
      Function.Injective f ↔ orderOf (f (mapsLateGenerator n)) = n := by
    have h := finiteCyclicInjectiveIffImageOrder _ (mapsLateGenerated n) f
    simpa only [mapsLateGeneratorOrder] using h
  let e := (mapsLateHomImages (H := H) n)
  let root (x : {x : H // orderOf x=n}) : {x : H // x^n=1} :=
    ⟨x.val, orderOf_dvd_iff_pow_eq_one.mp (show orderOf x.val ∣ n by rw [x.property])⟩
  refine
    { toFun := fun f => ⟨(e f.val).val,(iff f.val).mp f.property⟩
      invFun := fun x => ⟨e.symm (root x),?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · apply (iff _).mpr
    have he := congrArg Subtype.val (e.apply_symm_apply (root x))
    change (e.symm (root x)) (mapsLateGenerator n) = x.val at he
    rw [he]
    exact x.property
  · intro f
    apply Subtype.ext
    apply e.injective
    rw [e.apply_symm_apply]
  · intro x
    apply Subtype.ext
    have he := congrArg (fun y : {x : H // x^n=1} => y.val) (e.apply_symm_apply (root x))
    exact he

theorem mapsExercise10HomAndInjectionCounts :
    Nat.card (MapsLateCyclic 2 →* MapsLateA4) = 4 ∧
    Nat.card (MapsLateCyclic 3 →* MapsLateA4) = 9 ∧
    Nat.card (MapsLateCyclic 6 →* MapsLateA4) = 12 ∧
    Nat.card {f : MapsLateCyclic 2 →* MapsLateA4 // Function.Injective f} = 3 ∧
    Nat.card {f : MapsLateCyclic 3 →* MapsLateA4 // Function.Injective f} = 8 ∧
    Nat.card {f : MapsLateCyclic 6 →* MapsLateA4 // Function.Injective f} = 0 := by
  exact ⟨(Nat.card_congr (mapsLateHomImages 2)).trans ((mapsLateRootCountAsCard 2).symm.trans (by decide)),
    (Nat.card_congr (mapsLateHomImages 3)).trans ((mapsLateRootCountAsCard 3).symm.trans (by decide)),
    (Nat.card_congr (mapsLateHomImages 6)).trans ((mapsLateRootCountAsCard 6).symm.trans (by decide)),
    (Nat.card_congr mapsLateInjectiveImages).trans ((mapsLateExactCountAsCard (by decide)).symm.trans (by decide)),
    (Nat.card_congr mapsLateInjectiveImages).trans ((mapsLateExactCountAsCard (by decide)).symm.trans (by decide)),
    (Nat.card_congr mapsLateInjectiveImages).trans ((mapsLateExactCountAsCard (by decide)).symm.trans (by decide))⟩

theorem mapsExercise10NoCyclicOrderSixInA4 (H : Subgroup MapsLateA4) [cyc : IsCyclic H] :
    Nat.card H ≠ 6 := by
  intro size
  let e : MapsLateCyclic 6 ≃* H := size ▸ zmodCyclicMulEquiv cyc
  have inj := H.subtype_injective.comp e.injective
  let f := H.subtype.comp e.toMonoidHom
  have noOrder : ∀ x : MapsLateA4, ¬ mapsLateExactOrder x 6 := by decide
  exact noOrder _ ((mapsLateExactOrderIff _ (by decide)).mpr
    ((orderOf_injective f inj _).trans (mapsLateGeneratorOrder 6)))

theorem mapsExercise11SameRootsAsGCD {G : Type*} [Group G] [Finite G] (n : ℕ) (x : G) :
    x^n=1 ↔ x^(n.gcd (Nat.card G))=1 := by
  rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one]
  exact ⟨fun h => Nat.dvd_gcd h (orderOf_dvd_natCard x),fun h => h.trans (Nat.gcd_dvd_left _ _)⟩

noncomputable def mapsExercise11SameHomCount {G : Type*} [Group G] [Finite G] (n : ℕ) :
    (MapsLateCyclic n →* G) ≃ (MapsLateCyclic (n.gcd (Nat.card G)) →* G) :=
  (mapsLateHomImages n).trans ((Equiv.subtypeEquivRight
    (fun x => mapsExercise11SameRootsAsGCD n x)).trans (mapsLateHomImages _).symm)

theorem mapsExercise11CoprimeHomTrivial {G : Type*} [Group G] [Finite G] {n : ℕ}
    (coprime : n.Coprime (Nat.card G)) (f : MapsLateCyclic n →* G) : f = 1 := by
  apply (mapsLateHomImages n).injective
  apply Subtype.ext
  rw [mapsLateHomImagesValue,mapsLateHomImagesValue]
  have root := (mapsExercise11SameRootsAsGCD n (f (mapsLateGenerator n))).mp
    (mapsLateHomImages n f).property
  have d : n.gcd (Nat.card G) = 1 := coprime
  simpa only [d,pow_one,MonoidHom.one_apply] using root

theorem mapsExercise12EveryImageIffExponent {G : Type*} [Group G] (n : ℕ) :
    Function.Surjective (fun f : MapsLateCyclic n →* G => f (mapsLateGenerator n)) ↔
      Monoid.exponent G ∣ n := by
  rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
  exact ⟨fun onto x => by
      obtain ⟨f,rfl⟩ := onto x
      exact (mapsLateHomImages n f).property,
    fun all x => ⟨(mapsLateHomImages n).symm ⟨x,all x⟩,
      congrArg Subtype.val ((mapsLateHomImages n).apply_symm_apply _)⟩⟩

theorem mapsExercise12S3CountFormula (n : ℕ) :
    Nat.card (MapsLateCyclic n →* MapsLateS3) = 1 + (if 2 ∣ n then 3 else 0) + (if 3 ∣ n then 2 else 0) := by
  have card : Nat.card MapsLateS3 = 6 := by rw [Nat.card_perm,Nat.card_fin]; decide
  let d := n.gcd 6
  have D : d ∣ 6 := Nat.gcd_dvd_right _ _
  have bound : d < 7 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) D)
  have f : ∀ d : Fin 7, d.val ∣ 6 → mapsLateRootCount MapsLateS3 d.val =
      1 + (if 2 ∣ d.val then 3 else 0) + (if 3 ∣ d.val then 2 else 0) := by decide
  have two : 2 ∣ d ↔ 2 ∣ n :=
    ⟨fun h => h.trans (Nat.gcd_dvd_left _ _),fun h => Nat.dvd_gcd h (by decide : 2 ∣ 6)⟩
  have three : 3 ∣ d ↔ 3 ∣ n :=
    ⟨fun h => h.trans (Nat.gcd_dvd_left _ _),fun h => Nat.dvd_gcd h (by decide : 3 ∣ 6)⟩
  calc
    Nat.card (MapsLateCyclic n →* MapsLateS3) = Nat.card (MapsLateCyclic d →* MapsLateS3) := by
      have h := Nat.card_congr (mapsExercise11SameHomCount (G := MapsLateS3) n)
      change _ = Nat.card (MapsLateCyclic (n.gcd (Nat.card MapsLateS3)) →* MapsLateS3) at h
      rw [card] at h
      exact h
    _ = mapsLateRootCount MapsLateS3 d := (Nat.card_congr (mapsLateHomImages d)).trans (mapsLateRootCountAsCard d).symm
    _ = _ := by simpa only [two,three] using f ⟨d,bound⟩ D

theorem mapsExercise12ConcreteRootTables :
    (List.range 12).map (fun i => mapsLateRootCount MapsLateS3 (i+1)) = [1,4,3,4,1,6,1,4,3,4,1,6] ∧
    [1,2,4].map (mapsLateRootCount MapsLateQ8) = [1,2,8] ∧
    [1,2,3,6].map (mapsLateRootCount MapsLateA4) = [1,4,9,12] := by decide

theorem mapsExercise12S3Exponent : Monoid.exponent MapsLateS3 = 6 := by
  let t : MapsLateS3 := Equiv.swap 0 1
  let r : MapsLateS3 := t*Equiv.swap 0 2
  have o2 : orderOf t = 2 := (mapsLateExactOrderIff t (by decide : 0 < 2)).mp (by decide)
  have o3 : orderOf r = 3 := (mapsLateExactOrderIff r (by decide : 0 < 3)).mp (by decide)
  have dvdTwo := Monoid.order_dvd_exponent t
  have dvdThree := Monoid.order_dvd_exponent r
  rw [o2] at dvdTwo
  rw [o3] at dvdThree
  exact Nat.dvd_antisymm (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr (by decide))
    (show Nat.lcm 2 3 ∣ _ from Nat.lcm_dvd dvdTwo dvdThree)

private def mapsExercise13Torsion (H : Type*) [CommGroup H] (m : ℕ) : Subgroup H where
  carrier := {x | x^m=1}
  one_mem' := one_pow _
  mul_mem' {x y} hx hy := by
    change (x*y)^m=1
    rw [mul_pow,show x^m=1 from hx,show y^m=1 from hy,mul_one]
  inv_mem' {x} hx := by change x⁻¹^m=1; rw [inv_pow,show x^m=1 from hx,inv_one]

noncomputable def mapsExercise13EvaluationMulEquiv {H : Type*} [CommGroup H] (m : ℕ) :
    (MapsLateCyclic m →* H) ≃* mapsExercise13Torsion H m where
  toEquiv := mapsLateHomImages m
  map_mul' _ _ := rfl

theorem mapsExercise13GroupLawPointwise {G H : Type*} [Group G] [CommGroup H]
    (f g : G →* H) (x y : G) :
    (f*g) (x*y) = (f*g) x * (f*g) y ∧
    (f⁻¹) (x*y) = (f⁻¹) x * (f⁻¹) y := by
  change f (x*y)*g (x*y) = f x*g x*(f y*g y) ∧
    (f (x*y))⁻¹ = (f x)⁻¹*(f y)⁻¹
  rw [map_mul,map_mul]
  constructor
  · ac_rfl
  · rw [mul_inv_rev,mul_comm]

theorem mapsExercise13CyclicOfGCD (m n : ℕ) [NeZero n] :
    IsCyclic (MapsLateCyclic m →* MapsLateCyclic n) ∧
    Nat.card (MapsLateCyclic m →* MapsLateCyclic n) = m.gcd n := by
  constructor
  · have cyclic : IsCyclic (MapsLateCyclic n) := isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨mapsLateGenerator n,mapsLateGenerated n⟩
    let : IsCyclic (MapsLateCyclic n) := cyclic
    exact (mapsExercise13EvaluationMulEquiv (H := MapsLateCyclic n) m).symm.isCyclic.mp inferInstance
  · exact (Nat.card_congr (mapsLateHomImages m)).trans
      ((Nat.card_congr (cyclicRootsByCongruence (mapsLateGenerator n) (mapsLateGenerated n)
        (by rw [mapsLateGeneratorOrder]; exact Nat.pos_of_neZero n) m)).symm.trans
        (by rw [Nat.card_fin,mapsLateGeneratorOrder]))

theorem mapsExercise13PointwiseCounterexample :
    ∃ (f g : MapsLateCyclic 2 →* MapsLateS3),
      f (mapsLateGenerator 2) = Equiv.swap 0 1 ∧ g (mapsLateGenerator 2) = Equiv.swap 0 2 ∧
      ¬ ∃ h : MapsLateCyclic 2 →* MapsLateS3, ∀ x, h x = f x*g x := by
  let e := mapsLateHomImages (H := MapsLateS3) 2
  let a : {x : MapsLateS3 // x^2=1} := ⟨Equiv.swap 0 1,by decide⟩
  let b : {x : MapsLateS3 // x^2=1} := ⟨Equiv.swap 0 2,by decide⟩
  have ha := congrArg Subtype.val (e.apply_symm_apply a)
  have hb := congrArg Subtype.val (e.apply_symm_apply b)
  change e.symm a (mapsLateGenerator 2) = a.val at ha
  change e.symm b (mapsLateGenerator 2) = b.val at hb
  refine ⟨e.symm a,e.symm b,ha,hb,?_⟩
  rintro ⟨h,hh⟩
  have sq := (e h).property
  change (h (mapsLateGenerator 2))^2 = 1 at sq
  rw [hh,ha,hb] at sq
  exact (by decide : (a.val*b.val)^2 ≠ 1) sq

end

section

theorem mapsExercise09AgreementOnGeneratedSubgroup {G H : Type*} [Group G] [Group H]
    (f g : G →* H) (S : Set G) (agree : Set.EqOn f g S) :
    Set.EqOn f g (Subgroup.closure S : Set G) := by
  let E := {x : G | f x = g x}
  have e : (1 : G) ∈ E := by change f 1 = g 1; rw [map_one,map_one]
  have div_closed (a b : G) (ha : a ∈ E) (hb : b ∈ E) : a*b⁻¹ ∈ E := by
    change f a = g a at ha
    change f b = g b at hb
    change f (a*b⁻¹) = g (a*b⁻¹)
    simp only [map_mul,map_inv,ha,hb]
  let subgroup : Subgroup G := Subgroup.ofDiv E ⟨1,e⟩ (fun a ha b hb => div_closed a b ha hb)
  have generated : Subgroup.closure S ≤ subgroup := (Subgroup.closure_le subgroup).mpr agree
  exact fun _ hx => generated hx

private abbrev Maps09S3 := Equiv.Perm (Fin 3)
private abbrev maps09t : Maps09S3 := Equiv.swap 0 1
private abbrev maps09u : Maps09S3 := Equiv.swap 0 2
private abbrev maps09v : Maps09S3 := Equiv.swap 1 2
private abbrev maps09rho : Maps09S3 := maps09t*maps09u
private def maps09difference (x : Maps09S3) : Maps09S3 := x * (MulAut.conj maps09t x)⁻¹

theorem mapsExercise09DifferenceFailure :
    (MulAut.conj maps09t) maps09u = maps09v ∧
    (MulAut.conj maps09t) maps09rho = maps09rho⁻¹ ∧
    maps09difference maps09t = 1 ∧ maps09difference maps09u = maps09rho ∧
    maps09difference (maps09t*maps09u) = maps09rho⁻¹ ∧
    maps09difference (maps09t*maps09u) ≠ maps09difference maps09t * maps09difference maps09u := by
  decide

private theorem maps14RationalCyclicStep {A : Type*} [AddCommGroup A] (f : ℚ →+ A)
    (m : ℤ) {n : ℕ} (pos : 0 < n) :
    f ((m : ℚ)/n) = m • f (1/(n : ℚ)) ∧
    n • f ((m : ℚ)/n) = m • f 1 := by
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
  constructor
  · rw [← map_zsmul]
    congr 1
    rw [zsmul_eq_mul]
    ring
  · rw [← map_nsmul, ← map_zsmul]
    congr 1
    rw [nsmul_eq_mul,zsmul_eq_mul,mul_one]
    field_simp

theorem mapsExercise14RationalToIntegerZero (f : ℚ →+ ℤ) : f = 0 := by
  have one : f 1 = 0 := by
    let n := (f 1).natAbs + 1
    have pos : 0 < n := Nat.succ_pos _
    have eq := (maps14RationalCyclicStep f 1 pos).2
    rw [one_zsmul,nsmul_eq_mul] at eq
    have div : n ∣ (f 1).natAbs := Int.natCast_dvd.mp ⟨_,eq.symm⟩
    by_contra h
    have p : 0 < (f 1).natAbs := Int.natAbs_pos.mpr h
    exact (Nat.not_succ_le_self _) (Nat.le_of_dvd p div)
  ext x
  have e := (maps14RationalCyclicStep f x.num x.den_pos).2
  rw [Rat.num_div_den,one,zsmul_zero,nsmul_eq_mul] at e
  have nzero : (x.den : ℤ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  exact (mul_eq_zero.mp e).resolve_left nzero

def mapsExercise14RationalMultiplication (q : ℚ) : ℚ →+ ℚ where
  toFun x := q*x
  map_zero' := mul_zero _
  map_add' := mul_add _

theorem mapsExercise14RationalToRationalExact (f : ℚ →+ ℚ) :
    f = mapsExercise14RationalMultiplication (f 1) := by
  ext x
  have e := (maps14RationalCyclicStep f x.num x.den_pos).2
  rw [Rat.num_div_den,nsmul_eq_mul,zsmul_eq_mul] at e
  change f x = f 1 * x
  have hn : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  apply mul_left_cancel₀ hn
  have denmul : (x.den : ℚ)*x = (x.num : ℚ) := by
    calc
      (x.den : ℚ)*x = (x.den : ℚ)*((x.num : ℚ)/x.den) := congrArg _ (Rat.num_div_den x).symm
      _ = (x.num : ℚ) := by field_simp
  rw [e, ← mul_assoc, mul_comm (x.den : ℚ) (f 1), mul_assoc, denmul, mul_comm]

def mapsExercise14RationalHomEvaluation : (ℚ →+ ℚ) ≃ ℚ where
  toFun f := f 1
  invFun := mapsExercise14RationalMultiplication
  left_inv f := (mapsExercise14RationalToRationalExact f).symm
  right_inv q := mul_one q

end

section

open Subgroup
open scoped BigOperators

private abbrev Maps15Z2 := Multiplicative (ℤ × ℤ)
private abbrev Maps15Z3 := Multiplicative (ℤ × ℤ × ℤ)
private abbrev maps15AxisA : Maps15Z2 := Multiplicative.ofAdd (1,0)
private abbrev maps15AxisB : Maps15Z2 := Multiplicative.ofAdd (0,1)
private abbrev maps15Axis1 : Maps15Z3 := Multiplicative.ofAdd (1,0,0)
private abbrev maps15Axis2 : Maps15Z3 := Multiplicative.ofAdd (0,1,0)
private abbrev maps15Axis3 : Maps15Z3 := Multiplicative.ofAdd (0,0,1)

abbrev Maps15Pairs (G : Type*) [Group G] := {p : G × G // p.1*p.2 = p.2*p.1}
abbrev Maps15Triples (G : Type*) [Group G] :=
  {p : G × G × G // Commute p.1 p.2.1 ∧ Commute p.1 p.2.2 ∧ Commute p.2.1 p.2.2}

section
variable {G : Type*} [Group G]

def mapsExercise15PowersOfCommutingPair (x y : G) (comm : Commute x y) : Maps15Z2 →* G where
  toFun p := x^p.toAdd.1*y^p.toAdd.2
  map_one' := by change x^(0 : ℤ)*y^(0 : ℤ)=1; simp
  map_mul' p q := by
    change x^(p.toAdd.1+q.toAdd.1)*y^(p.toAdd.2+q.toAdd.2) =
      x^p.toAdd.1*y^p.toAdd.2*(x^q.toAdd.1*y^q.toAdd.2)
    rw [zpow_add,zpow_add]
    calc
      x^p.toAdd.1*x^q.toAdd.1*(y^p.toAdd.2*y^q.toAdd.2) =
          x^p.toAdd.1*(x^q.toAdd.1*y^p.toAdd.2)*y^q.toAdd.2 := by simp only [mul_assoc]
      _ = _ := by
        rw [(comm.zpow_zpow q.toAdd.1 p.toAdd.2).eq]
        simp only [mul_assoc]

private theorem maps15PairImageFormula (f : Maps15Z2 →* G) (p : Maps15Z2) :
    f p = f maps15AxisA ^ p.toAdd.1 * f maps15AxisB ^ p.toAdd.2 := by
  have axes : maps15AxisA ^ p.toAdd.1 * maps15AxisB ^ p.toAdd.2 = p := by
    apply Multiplicative.toAdd.injective
    change (p.toAdd.1 • (1 : ℤ) + p.toAdd.2 • (0 : ℤ),
      p.toAdd.1 • (0 : ℤ) + p.toAdd.2 • (1 : ℤ)) = p.toAdd
    simp
  rw [← map_zpow f,← map_zpow f,← map_mul f,axes]

def mapsExercise15HomPairs : (Maps15Z2 →* G) ≃ Maps15Pairs G where
  toFun f := ⟨(f maps15AxisA,f maps15AxisB), by
    change f maps15AxisA*f maps15AxisB = f maps15AxisB*f maps15AxisA
    rw [← map_mul f,← map_mul f]
    exact congrArg f (by decide : maps15AxisA*maps15AxisB=maps15AxisB*maps15AxisA)⟩
  invFun p := mapsExercise15PowersOfCommutingPair p.val.1 p.val.2 p.property
  left_inv f := by
    apply MonoidHom.ext
    intro p
    exact (maps15PairImageFormula f p).symm
  right_inv p := Subtype.ext (Prod.ext (by
    change p.val.1^(1 : ℤ)*p.val.2^(0 : ℤ) = p.val.1
    simp) (by
    change p.val.1^(0 : ℤ)*p.val.2^(1 : ℤ) = p.val.2
    simp))

theorem mapsExercise15UniqueIffCommute (x y : G) :
    (∃! f : Maps15Z2 →* G, f maps15AxisA = x ∧ f maps15AxisB = y) ↔ Commute x y := by
  constructor
  · intro h
    obtain ⟨f,⟨hx,hy⟩,_⟩ := h
    exact hx ▸ hy ▸ (mapsExercise15HomPairs f).property
  · intro h
    let f : Maps15Z2 →* G := mapsExercise15HomPairs.symm ⟨(x,y),h⟩
    have e := mapsExercise15HomPairs.apply_symm_apply (⟨(x,y),h⟩ : Maps15Pairs G)
    refine ⟨f,⟨congrArg (fun p : Maps15Pairs G => p.val.1) e,
      congrArg (fun p : Maps15Pairs G => p.val.2) e⟩,?_⟩
    intro g hg
    apply mapsExercise15HomPairs.injective
    exact (Subtype.ext (Prod.ext hg.1 hg.2)).trans e.symm

theorem mapsExercise15HomPairsByClasses [Finite G] :
    Nat.card (Maps15Z2 →* G) = Nat.card G * Nat.card (ConjClasses G) := by
  rw [Nat.card_congr mapsExercise15HomPairs,
    Arche.Lessons.Cosets.CentreAndCentralisers.centreExercise17CommutingPairsByClasses, Nat.mul_comm]

private def maps15TripleMap (p : Maps15Triples G) : Maps15Z3 →* G where
  toFun z := p.val.1 ^ z.toAdd.1 * mapsExercise15PowersOfCommutingPair p.val.2.1 p.val.2.2
    p.property.2.2 (Multiplicative.ofAdd z.toAdd.2)
  map_one' := by
    change p.val.1^(0 : ℤ)*mapsExercise15PowersOfCommutingPair p.val.2.1 p.val.2.2 p.property.2.2 1=1
    rw [zpow_zero,map_one,mul_one]
  map_mul' a b := by
    let f := mapsExercise15PowersOfCommutingPair p.val.2.1 p.val.2.2 p.property.2.2
    change p.val.1^(a.toAdd.1+b.toAdd.1)*f (Multiplicative.ofAdd a.toAdd.2 * Multiplicative.ofAdd b.toAdd.2) =
      p.val.1^a.toAdd.1*f (Multiplicative.ofAdd a.toAdd.2)*(p.val.1^b.toAdd.1*f (Multiplicative.ofAdd b.toAdd.2))
    have h : Commute (p.val.1^b.toAdd.1) (f (Multiplicative.ofAdd a.toAdd.2)) :=
      (p.property.1.zpow_zpow _ _).mul_right (p.property.2.1.zpow_zpow _ _)
    rw [zpow_add,map_mul]
    calc
      _ = p.val.1^a.toAdd.1*(p.val.1^b.toAdd.1*f (Multiplicative.ofAdd a.toAdd.2))*f (Multiplicative.ofAdd b.toAdd.2) := by
        simp only [mul_assoc]
      _ = _ := by rw [h.eq]; simp only [mul_assoc]

private theorem maps15TripleImageFormula (f : Maps15Z3 →* G) (p : Maps15Z3) :
    f p = f maps15Axis1 ^ p.toAdd.1 * (f maps15Axis2 ^ p.toAdd.2.1 * f maps15Axis3 ^ p.toAdd.2.2) := by
  have axes : maps15Axis1 ^ p.toAdd.1 * (maps15Axis2 ^ p.toAdd.2.1 * maps15Axis3 ^ p.toAdd.2.2) = p := by
    apply Multiplicative.toAdd.injective
    change (p.toAdd.1 • (1 : ℤ) + (p.toAdd.2.1 • (0 : ℤ) + p.toAdd.2.2 • (0 : ℤ)),
      p.toAdd.1 • (0 : ℤ) + (p.toAdd.2.1 • (1 : ℤ) + p.toAdd.2.2 • (0 : ℤ)),
      p.toAdd.1 • (0 : ℤ) + (p.toAdd.2.1 • (0 : ℤ) + p.toAdd.2.2 • (1 : ℤ))) = p.toAdd
    simp
  rw [← map_zpow f,← map_zpow f,← map_zpow f,← map_mul f,← map_mul f,axes]

def mapsExercise15HomTriples : (Maps15Z3 →* G) ≃ Maps15Triples G where
  toFun f := ⟨(f maps15Axis1,f maps15Axis2,f maps15Axis3),⟨(Commute.all _ _).map f,
    (Commute.all _ _).map f,(Commute.all _ _).map f⟩⟩
  invFun := maps15TripleMap
  left_inv f := by
    apply MonoidHom.ext
    intro p
    exact (maps15TripleImageFormula f p).symm
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change p.val.1^(1 : ℤ)*(p.val.2.1^(0 : ℤ)*p.val.2.2^(0 : ℤ)) = p.val.1
      simp
    · apply Prod.ext
      · change p.val.1^(0 : ℤ)*(p.val.2.1^(1 : ℤ)*p.val.2.2^(0 : ℤ)) = p.val.2.1
        simp
      · change p.val.1^(0 : ℤ)*(p.val.2.1^(0 : ℤ)*p.val.2.2^(1 : ℤ)) = p.val.2.2
        simp

private abbrev maps15C (x : G) := centralizer ({x} : Set G)

private def maps15TriplesByFirst : Maps15Triples G ≃ Σ x : G, Maps15Pairs (maps15C x) where
  toFun p := ⟨p.val.1, ⟨⟨⟨p.val.2.1,mem_centralizer_singleton_iff.mpr p.property.1.symm⟩,
    ⟨p.val.2.2,mem_centralizer_singleton_iff.mpr p.property.2.1.symm⟩⟩,
      Subtype.ext p.property.2.2.eq⟩⟩
  invFun p := ⟨(p.1,p.2.val.1.val,p.2.val.2.val),
    ⟨(mem_centralizer_singleton_iff.mp p.2.val.1.property).symm,
      (mem_centralizer_singleton_iff.mp p.2.val.2.property).symm,
      congrArg Subtype.val p.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem mapsExercise15HomTriplesByCentralisers [Fintype G] :
    Nat.card (Maps15Z3 →* G) =
      ∑ x : G, Nat.card (maps15C x)*Nat.card (ConjClasses (maps15C x)) := by
  rw [Nat.card_congr mapsExercise15HomTriples,Nat.card_congr maps15TriplesByFirst,Nat.card_sigma]
  simp only [Arche.Lessons.Cosets.CentreAndCentralisers.centreExercise17CommutingPairsByClasses,Nat.mul_comm]

private theorem maps15CentraliserClassCountsInvariant (a b : G)
    (same : ConjClasses.mk a = ConjClasses.mk b) :
    Nat.card (ConjClasses (maps15C a)) = Nat.card (ConjClasses (maps15C b)) := by
  obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp same)
  have hc : maps15C b = Arche.Lessons.Cosets.Conjugation.conjugateSubgroupByImage g (maps15C a) := by
    change MulAut.conj g a = b at hg
    rw [← hg]
    exact Arche.Lessons.Cosets.CentreAndCentralisers.centraliserOfConjugateByTransport g a
  let e := (Arche.Lessons.Cosets.Conjugation.conjugateSubgroupIsomorphism g (maps15C a)).trans
    (MulEquiv.subgroupCongr hc.symm)
  exact Nat.card_congr
    { toFun := ConjClasses.map e.toMonoidHom
      invFun := ConjClasses.map e.symm.toMonoidHom
      left_inv := ConjClasses.forall_isConj.mpr (fun x => congrArg ConjClasses.mk (e.symm_apply_apply x))
      right_inv := ConjClasses.forall_isConj.mpr (fun x => congrArg ConjClasses.mk (e.apply_symm_apply x)) }

theorem mapsExercise15HomTriplesRegroupByClasses [Fintype G] [Fintype (ConjClasses G)]
    (rep : ConjClasses G → G) (representative : ∀ K, ConjClasses.mk (rep K) = K) :
    Nat.card (Maps15Z3 →* G) =
      Nat.card G * ∑ K : ConjClasses G, Nat.card (ConjClasses (maps15C (rep K))) := by
  classical
  rw [mapsExercise15HomTriplesByCentralisers,Finset.mul_sum]
  let f (x : G) := Nat.card (maps15C x) * Nat.card (ConjClasses (maps15C x))
  rw [show (∑ x : G, Nat.card (maps15C x)*Nat.card (ConjClasses (maps15C x))) = ∑ x : G, f x from rfl,
    ← Finset.sum_fiberwise Finset.univ ConjClasses.mk f]
  apply Finset.sum_congr rfl
  intro K _
  let a := rep K
  have fibres : Finset.univ.filter (fun x : G => ConjClasses.mk x = K) = K.carrier.toFinset := by
    ext x
    simp [ConjClasses.mem_carrier_iff_mk_eq]
  have count (x : G) (hx : x ∈ K.carrier.toFinset) :
      Nat.card (maps15C x) = Nat.card (maps15C a) := by
    have same := (ConjClasses.mem_carrier_iff_mk_eq.mp (Set.mem_toFinset.mp hx)).trans (representative K).symm
    have indices : (maps15C x).index = (maps15C a).index := by
      rw [Subgroup.index_centralizer_eq_ncard,Subgroup.index_centralizer_eq_ncard]
      exact congrArg (fun c : ConjClasses G => c.carrier.ncard) same
    have order := (maps15C x).index_mul_card
    rw [indices] at order
    exact Nat.eq_of_mul_eq_mul_left (Subgroup.index_pos (H := maps15C a))
      (order.trans (maps15C a).index_mul_card.symm)
  rw [fibres,Finset.sum_const_nat (m := f a) (fun x hx => by
    have same := (ConjClasses.mem_carrier_iff_mk_eq.mp (Set.mem_toFinset.mp hx)).trans (representative K).symm
    simp only [f,count x hx,maps15CentraliserClassCountsInvariant x a same])]
  have card : K.carrier.toFinset.card = (maps15C a).index := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      ← representative K,Subgroup.index_centralizer_eq_ncard]
    rfl
  rw [card,show f a = _ from rfl,← mul_assoc,(maps15C a).index_mul_card]

end


private abbrev Maps15S3 := Equiv.Perm (Fin 3)
private abbrev Maps15A4 := alternatingGroup (Fin 4)
private abbrev Maps15Q8 := QuaternionGroup 2
private abbrev maps15t : Maps15S3 := Equiv.swap 0 1
private abbrev maps15rho : Maps15S3 := maps15t*Equiv.swap 0 2

private theorem maps15ClassCountForReps {G : Type*} [Group G] {n : ℕ} (rep : Fin n → G)
    (cover : ∀ a : G, ∃ i : Fin n, ∃ g : G, MulAut.conj g (rep i) = a)
    (unique : ∀ i j : Fin n, ∀ g : G, MulAut.conj g (rep i) = rep j → i=j) :
    Nat.card (ConjClasses G) = n := by
  let f := ConjClasses.mk ∘ rep
  have inj : Function.Injective f := by
    intro i j h
    obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
    exact unique i j g hg
  have onto : Function.Surjective f := by
    intro K
    obtain ⟨a,rfl⟩ := ConjClasses.mk_surjective K
    obtain ⟨i,g,hg⟩ := cover a
    exact ⟨i,ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g,hg⟩)⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)).symm.trans (Nat.card_fin n)

theorem mapsExercise15PairCountsS3Q8A4 :
    Nat.card (Maps15Z2 →* Maps15S3) = 18 ∧ Nat.card (Maps15Z2 →* Maps15Q8) = 40 ∧
    Nat.card (Maps15Z2 →* Maps15A4) = 48 := by
  let q : Fin 5 → Maps15Q8 := ![1,QuaternionGroup.a 2,QuaternionGroup.a 1,
    QuaternionGroup.xa 0,QuaternionGroup.a 1*QuaternionGroup.xa 0]
  have cq := maps15ClassCountForReps q (by decide) (by decide)
  have sizeQ : Nat.card Maps15Q8 = 8 := Nat.card_eq_fintype_card.trans (by decide)
  have old := Arche.Lessons.Cosets.CentreAndCentralisers.centreExercise17ExampleCounts
  exact ⟨(Nat.card_congr mapsExercise15HomPairs).trans old.2.2.2.1,
    (mapsExercise15HomPairsByClasses (G := Maps15Q8)).trans (by rw [cq,sizeQ]),
    (Nat.card_congr mapsExercise15HomPairs).trans old.2.2.2.2.1⟩

private theorem maps15AbelianClasses {H : Type*} [Group H] (ab : ∀ a b : H, a*b=b*a) :
    Nat.card (ConjClasses H) = Nat.card H := by
  apply Eq.symm
  apply Nat.card_congr
  apply Equiv.ofBijective ConjClasses.mk
  refine ⟨?_, ConjClasses.mk_surjective⟩
  intro a b eq
  obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp eq)
  rw [ab g a,mul_assoc,mul_inv_cancel,mul_one] at hg
  exact hg

private theorem maps15CentraliserFromFinset {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x : G) :
    Nat.card (maps15C x) = (Finset.univ.filter fun y : G => y*x=x*y).card := by
  have eq : ((maps15C x) : Set G) = ↑(Finset.univ.filter fun y : G => y*x=x*y) := by
    ext y
    simp [mem_centralizer_singleton_iff,commute_iff_eq]
  exact (congrArg Set.ncard eq).trans (Set.ncard_coe_finset _)

theorem mapsExercise15S3NamedCentraliserClassCounts :
    Nat.card (ConjClasses (maps15C (1 : Maps15S3))) = 3 ∧
    Nat.card (ConjClasses (maps15C maps15t)) = 2 ∧
    Nat.card (ConjClasses (maps15C maps15rho)) = 3 := by
  have top : maps15C (1 : Maps15S3) = ⊤ := by
    ext y
    simp [maps15C,mem_centralizer_singleton_iff]
  have abT : ∀ y z : Maps15S3, y*maps15t=maps15t*y → z*maps15t=maps15t*z → y*z=z*y := by decide
  have abR : ∀ y z : Maps15S3, y*maps15rho=maps15rho*y → z*maps15rho=maps15rho*z → y*z=z*y := by decide
  refine ⟨?_,(maps15AbelianClasses (fun y z => Subtype.ext (abT y.val z.val
    (mem_centralizer_singleton_iff.mp y.property).eq (mem_centralizer_singleton_iff.mp z.property).eq))).trans
      ((maps15CentraliserFromFinset maps15t).trans (by decide)),
    (maps15AbelianClasses (fun y z => Subtype.ext (abR y.val z.val
    (mem_centralizer_singleton_iff.mp y.property).eq (mem_centralizer_singleton_iff.mp z.property).eq))).trans
      ((maps15CentraliserFromFinset maps15rho).trans (by decide))⟩
  rw [top]
  let e := (Subgroup.topEquiv : (⊤ : Subgroup Maps15S3) ≃* Maps15S3)
  have classes := Nat.card_congr
    ({ toFun := ConjClasses.map e.toMonoidHom
       invFun := ConjClasses.map e.symm.toMonoidHom
       left_inv := ConjClasses.forall_isConj.mpr (fun x => congrArg ConjClasses.mk (e.symm_apply_apply x))
       right_inv := ConjClasses.forall_isConj.mpr (fun x => congrArg ConjClasses.mk (e.apply_symm_apply x)) } :
       ConjClasses (⊤ : Subgroup Maps15S3) ≃ ConjClasses Maps15S3)
  exact classes.trans Arche.Lessons.Cosets.CentreAndCentralisers.centreExercise17ExampleCounts.1

theorem mapsExercise15S3TripleCount :
    Nat.card (Maps15Z3 →* Maps15S3) = 6*(3+2+3) := by
  let : Fintype (ConjClasses Maps15S3) := Fintype.ofFinite _
  let rep : Fin 3 → Maps15S3 := ![1,maps15t,maps15rho]
  let classOf := ConjClasses.mk ∘ rep
  have inj : Function.Injective classOf := by
    intro i j h
    obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
    exact (by decide : ∀ i j : Fin 3, ∀ g : Maps15S3, MulAut.conj g (rep i) = rep j → i=j) i j g hg
  have onto : Function.Surjective classOf := by
    intro K
    obtain ⟨a,rfl⟩ := ConjClasses.mk_surjective K
    obtain ⟨i,g,hg⟩ := (by decide : ∀ a : Maps15S3, ∃ i : Fin 3, ∃ g : Maps15S3, MulAut.conj g (rep i) = a) a
    exact ⟨i,ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g,hg⟩)⟩
  let e := Equiv.ofBijective classOf ⟨inj,onto⟩
  let pick := rep ∘ e.symm
  have pickRep (K : ConjClasses Maps15S3) : ConjClasses.mk (pick K) = K :=
    e.apply_symm_apply K
  rw [mapsExercise15HomTriplesRegroupByClasses pick pickRep]
  let f (i : Fin 3) := Nat.card (ConjClasses (maps15C (rep i)))
  let g (K : ConjClasses Maps15S3) := Nat.card (ConjClasses (maps15C (pick K)))
  have reindex : (∑ i : Fin 3, f i) = ∑ K : ConjClasses Maps15S3, g K :=
    Fintype.sum_equiv e f g (fun i => by
      have pickEval : pick (e i) = rep i := congrArg rep (e.symm_apply_apply i)
      change Nat.card (ConjClasses (maps15C (rep i))) = Nat.card (ConjClasses (maps15C (pick (e i))))
      rw [pickEval])
  change Nat.card Maps15S3 * (∑ K : ConjClasses Maps15S3, g K) = _
  rw [← reindex,Fin.sum_univ_three]
  obtain ⟨id,transp,cycle⟩ := mapsExercise15S3NamedCentraliserClassCounts
  change Nat.card Maps15S3 * (Nat.card (ConjClasses (maps15C (1 : Maps15S3))) +
    Nat.card (ConjClasses (maps15C maps15t)) + Nat.card (ConjClasses (maps15C maps15rho))) = _
  have s3 : Nat.card Maps15S3 = 6 := by rw [Nat.card_perm,Nat.card_fin]; decide
  rw [s3,id,transp,cycle]

end

section

theorem mapsExercise08ListedHomRangeOrder (j : Fin 6) :
    Nat.card (maps08HomEnumeration j).range = (![1,6,3,2,3,6] j) := by
  rw [rangeIsGeneratedByImage _ (mapsLateGenerated 12),mapsExercise08ImagesListed]
  exact mapsExercise08ConcreteImageOrders j

theorem mapsExercise08SubgroupImageMultiplicity (H : Subgroup (MapsLateCyclic 18)) :
    Nat.card {f : MapsLateCyclic 12 →* MapsLateCyclic 18 // f.range = H} =
      (Finset.univ.filter fun j : Fin 6 => (![1,6,3,2,3,6] j) = Nat.card H).card := by
  let : IsCyclic (MapsLateCyclic 18) := isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨mapsLateGenerator 18,mapsLateGenerated 18⟩
  let row (j : Fin 6) := (![1,6,3,2,3,6] j)
  have fRange (j : Fin 6) : row j = Nat.card H ↔ (maps08HomEnumeration j).range = H := by
    change (![1,6,3,2,3,6] j) = Nat.card H ↔ (maps08HomEnumeration j).range = H
    rw [← mapsExercise08ListedHomRangeOrder j]
    constructor
    · intro size
      refine le_antisymm (IsCyclic.subgroup_le_iff_card_dvd.mpr ?_)
        (IsCyclic.subgroup_le_iff_card_dvd.mpr ?_) <;> rw [size]
    · exact congrArg (fun K : Subgroup (MapsLateCyclic 18) => Nat.card K)
  let e : {j : Fin 6 // row j = Nat.card H} ≃
      {f : MapsLateCyclic 12 →* MapsLateCyclic 18 // f.range = H} :=
    maps08HomEnumeration.subtypeEquiv fRange
  calc
    Nat.card {f : MapsLateCyclic 12 →* MapsLateCyclic 18 // f.range = H} =
        Nat.card {j : Fin 6 // row j = Nat.card H} := Nat.card_congr e.symm
    _ = _ := Nat.subtype_card _ (fun j => by simp [row])

theorem mapsExercise12AbelianRootsDivideCard {G : Type*} [CommGroup G] [Finite G] (n : ℕ) :
    Nat.card {x : G // x^n=1} ∣ Nat.card G :=
  (mapsExercise13Torsion G n).card_subgroup_dvd_card

theorem mapsExercise12S3SquareRootsNotSubgroup (H : Subgroup MapsLateS3) :
    (H : Set MapsLateS3) ≠ {x | x^2=1} := by
  intro eq
  have roots : Nat.card {x : MapsLateS3 // x^2=1} = 4 :=
    (mapsLateRootCountAsCard 2).symm.trans (by decide)
  have size : Nat.card MapsLateS3 = 6 := by rw [Nat.card_perm,Nat.card_fin]; decide
  have d := H.card_subgroup_dvd_card
  change Nat.card (H : Set MapsLateS3) ∣ Nat.card MapsLateS3 at d
  rw [eq] at d
  change Nat.card {x : MapsLateS3 // x^2=1} ∣ Nat.card MapsLateS3 at d
  rw [roots,size] at d
  exact (by decide : ¬ 4 ∣ 6) d

end

end Arche.Lessons.Homomorphisms.MapsFromCyclic
