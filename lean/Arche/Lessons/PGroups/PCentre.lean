import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.ClassEquation
import Mathlib.GroupTheory.QuotientGroup.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.Group

namespace Arche.Lessons.PGroups.PCentre
open Subgroup MulAction
universe u
variable {G : Type u} [Group G] [Finite G] {p n : ℕ} [hp : Fact p.Prime]

omit hp in
private theorem finishCentre (h : p ∣ Nat.card (center G)) :
    p ∣ Nat.card (center G) ∧ p ≤ Nat.card (center G) ∧
    p - 1 ≤ Nat.card {z : center G // z ≠ 1} := by
  have b := Nat.le_of_dvd Nat.card_pos h
  refine ⟨h, b, ?_⟩
  have e := Set.ncard_add_ncard_compl ({1} : Set (center G))
  rw [Set.ncard_singleton, Set.ncard] at e
  change 1 + Nat.card {z : center G // z ≠ 1} = _ at e
  omega

private theorem finishNormal (H : Subgroup G) (h : p ∣ Nat.card H) :
    p ∣ Nat.card H ∧ p ≤ Nat.card H ∧ H ≠ ⊥ := by
  have b := Nat.le_of_dvd Nat.card_pos h
  exact ⟨h, b, H.one_lt_card_iff_ne_bot.mp (hp.out.one_lt.trans_le b)⟩

private theorem subgroupDvd (h : Nat.card G = p ^ n) (H : Subgroup G) (hne : H ≠ ⊥) :
    p ∣ Nat.card H := by
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp.out).mp (h ▸ H.card_subgroup_dvd_card : Nat.card H ∣ p ^ n)
  have hk0 : k ≠ 0 := by
    intro e
    exact (H.one_lt_card_iff_ne_bot.mpr hne).ne' (by simpa [e] using hk)
  rw [hk]
  exact dvd_pow_self _ hk0

theorem centreFixed (h : Nat.card G = p ^ n) (hn : 0 < n) :
    p ∣ Nat.card (center G) ∧ p ≤ Nat.card (center G) ∧
    p - 1 ≤ Nat.card {z : center G // z ≠ 1} := by
  -- s1–s3. Use the conjugation action and identify its fixed points.
  have act := (IsPGroup.of_card h).of_equiv ConjAct.toConjAct
  have count := act.card_modEq_card_fixedPoints G
  rw [ConjAct.fixedPoints_eq_center, h] at count
  -- s4–s5
  exact finishCentre (Nat.modEq_zero_iff_dvd.mp
    (count.symm.trans (dvd_pow_self p hn.ne').modEq_zero_nat))

-- Restrict conjugation to a normal subgroup, optionally restricting the actors too.
@[instance_reducible]
private def conjugation (A N : Subgroup G) [N.Normal] : MulAction A N where
  smul g x := ⟨g.val * x.val * g.val⁻¹, Normal.conj_mem _ x.property _⟩
  one_smul x := Subtype.ext (by change (1 : G) * x.val * 1⁻¹ = x.val; simp)
  mul_smul g k x := Subtype.ext (by
    change (g.val * k.val) * x.val * (g.val * k.val)⁻¹ =
      g.val * (k.val * x.val * k.val⁻¹) * g.val⁻¹
    group)

theorem normalFixed (h : Nat.card G = p ^ n) (N : Subgroup G) [N.Normal] (hne : N ≠ ⊥) :
    p ∣ Nat.card (N ⊓ center G : Subgroup G) ∧ p ≤ Nat.card (N ⊓ center G : Subgroup G) ∧
    N ⊓ center G ≠ ⊥ := by
  -- s1
  let A : Subgroup G := ⊤
  let _ := conjugation A N
  -- s2
  have fixed (x : N) : x ∈ fixedPoints A N ↔ x.val ∈ center G := by
    rw [mem_center_iff]
    constructor
    · intro hx g
      exact mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val (hx ⟨g, mem_top g⟩))
    · intro hx g
      exact Subtype.ext (mul_inv_eq_iff_eq_mul.mpr (hx g.val))
  let e : fixedPoints A N ≃ (N ⊓ center G : Subgroup G) :=
    ⟨fun x => ⟨x.val.val, x.val.property, (fixed _).mp x.property⟩,
     fun x => ⟨⟨x.val, x.property.1⟩, (fixed _).mpr x.property.2⟩,
     fun _ => rfl, fun _ => rfl⟩
  -- s3–s5
  have d := subgroupDvd h N hne
  have c := ((IsPGroup.of_card h).to_subgroup A).card_modEq_card_fixedPoints N
  rw [Nat.card_congr e] at c
  exact finishNormal _ (Nat.modEq_zero_iff_dvd.mp (c.symm.trans d.modEq_zero_nat))

omit [Finite G] in
private theorem sizeIndex (x : G) :
    Nat.card (ConjClasses.mk x).carrier = (centralizer ({x} : Set G)).index := by
  have e := index_stabilizer (ConjAct G) x
  rw [ConjAct.orbit_eq_carrier_conjClasses, Set.ncard] at e
  rw [centralizer_eq_comap_stabilizer]
  exact e.symm.trans ((stabilizer (ConjAct G) x).index_comap_of_surjective
    (f := ConjAct.toConjAct.toMonoidHom) ConjAct.toConjAct.surjective).symm

private theorem sizes (h : Nat.card G = p ^ n) (x : G) :
    (∃ k ≤ n, Nat.card (ConjClasses.mk x).carrier = p ^ k) ∧
    (Nat.card (ConjClasses.mk x).carrier = 1 ↔ x ∈ center G) := by
  constructor
  · rw [sizeIndex]
    apply (Nat.dvd_prime_pow hp.out).mp
    rw [← h]
    exact index_dvd_card _
  · classical
    let _ := Fintype.ofFinite G
    rw [← ConjAct.orbit_eq_carrier_conjClasses, Nat.card_eq_fintype_card,
      ← mem_fixedPoints_iff_card_orbit_eq_one, ConjAct.fixedPoints_eq_center]
    rfl

theorem centreClasses (h : Nat.card G = p ^ n) (hn : 0 < n) :
    p ∣ Nat.card (center G) ∧ p ≤ Nat.card (center G) ∧
    p - 1 ≤ Nat.card {z : center G // z ≠ 1} := by
  classical
  let _ := Fintype.ofFinite G
  -- s1. The positive exponent excludes the trivial group.
  -- s2–s3. Only noncentral classes remain in the sum.
  have term (c : ConjClasses G) (hc : c ∈ ConjClasses.noncenter G) :
      p ∣ Nat.card c.carrier := by
    rcases c with ⟨x⟩
    ·
      obtain ⟨⟨k, _, hk⟩, one⟩ := sizes h x
      have big : 1 < Nat.card (ConjClasses.mk x).carrier := by
        change 1 < (ConjClasses.mk x).carrier.ncard
        rw [Set.one_lt_ncard_iff_nontrivial]
        exact hc
      change p ∣ Nat.card (ConjClasses.mk x).carrier
      have outside := mt one.mpr big.ne'
      rw [hk]
      exact dvd_pow_self _ fun e => outside (one.mp (by rw [hk, e, pow_zero]))
  -- s4–s6
  have eq := Group.nat_card_center_add_sum_card_noncenter_eq_card G
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, h] at eq
  apply finishCentre
  have d : p ∣ ∑ c : ConjClasses.noncenter G, Nat.card c.val.carrier :=
    Finset.dvd_sum fun c _ => term c.val c.property
  apply (Nat.dvd_add_iff_left d).mpr
  rw [eq]
  exact dvd_pow_self _ hn.ne'

theorem classSizes (h : Nat.card G = p ^ n) :
    (∀ x : G, (∃ k ≤ n, Nat.card (ConjClasses.mk x).carrier = p ^ k) ∧
      (Nat.card (ConjClasses.mk x).carrier = 1 ↔ x ∈ center G)) ∧
    Nat.card (center G) ≡ Nat.card G [MOD p] ∧
    ∀ x : G, x ∉ center G → ∃ k, 1 ≤ k ∧ k + 2 ≤ n ∧
      Nat.card (ConjClasses.mk x).carrier = p ^ k := by
  -- s1
  refine ⟨sizes h, ?_, ?_⟩
  · -- s2
    rcases n with _ | n
    · rw [pow_zero] at h
      have b := card_le_card_group (center G)
      have a : 0 < Nat.card (center G) := Nat.card_pos
      rw [show Nat.card (center G) = Nat.card G by omega]
    · exact (centreClasses h (Nat.succ_pos n)).1.modEq_zero_nat.trans
        (show p ∣ Nat.card G by rw [h]; exact dvd_pow_self _ (Nat.succ_ne_zero _)).modEq_zero_nat.symm
  · intro x hx
    -- s3
    obtain ⟨⟨k, kn, hk⟩, one⟩ := sizes h x
    have pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun e => hx (one.mp (by simp [hk, e]))
    -- s4
    let C := centralizer ({x} : Set G)
    have lt : center G < C := lt_of_le_not_ge (center_le_centralizer _) fun l =>
      hx (l (mem_centralizer_singleton_iff.mpr rfl))
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp.out).mp
      (show Nat.card C ∣ p ^ n by rw [← h]; exact C.card_subgroup_dvd_card)
    obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp.out).mp
      (show Nat.card (center G) ∣ p ^ a by rw [← ha]; exact card_dvd_of_le lt.le)
    have gap := card_lt_of_lt lt
    rw [ha, hb, Nat.pow_lt_pow_iff_right hp.out.one_lt] at gap
    have bound : p * Nat.card (center G) ≤ Nat.card C := by
      rw [hb, ha, mul_comm, ← pow_succ]
      exact Nat.pow_le_pow_right hp.out.pos gap
    -- s5
    have lower := (centreClasses h (by omega)).2.1
    have sq : p ^ 2 ≤ Nat.card C := by
      rw [pow_two]
      exact (Nat.mul_le_mul_left p lower).trans bound
    refine ⟨k, pos, (Nat.pow_le_pow_iff_right hp.out.one_lt).mp ?_, hk⟩
    rw [pow_add, ← hk, sizeIndex, ← h]
    exact (Nat.mul_le_mul_left C.index sq).trans_eq C.index_mul_card

theorem normalClasses (h : Nat.card G = p ^ n) (N : Subgroup G) [N.Normal] (hne : N ≠ ⊥) :
    p ∣ Nat.card (N ⊓ center G : Subgroup G) ∧ p ≤ Nat.card (N ⊓ center G : Subgroup G) ∧
    N ⊓ center G ≠ ⊥ := by
  classical
  let _ := Fintype.ofFinite G
  let S := (N : Set G).toFinset
  let T := S.filter fun x => x ∉ center G
  let f := ConjClasses.mk (α := G)
  -- s1. Each fibre meeting T is the entire ambient class.
  have fiber (x : G) (hx : x ∈ T) :
      T.filter (fun y => f y = f x) = (f x).carrier.toFinset := by
    simp only [T, S, Finset.mem_filter, Set.mem_toFinset, SetLike.mem_coe] at hx
    ext y
    rw [Set.mem_toFinset, ConjClasses.mem_carrier_iff_mk_eq, Finset.mem_filter]
    refine ⟨And.right, fun e => ⟨?_, e⟩⟩
    obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp e.symm)
    have hy : y ∈ N := hg ▸ Normal.conj_mem x hx.1 g
    have nz : y ∉ center G := fun z => hx.2 ((sizes h x).2.mp (by
      unfold f at e; rw [← e]; exact (sizes h y).2.mpr z))
    simp [T, S, hy, nz]
  -- s2. The singleton criterion leaves only positive powers in T.
  have d : p ∣ ∑ c ∈ T.image f, (T.filter fun y => f y = c).card := by
    apply Finset.dvd_sum
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    rw [fiber x hx, Set.toFinset_card, ← Nat.card_eq_fintype_card]
    obtain ⟨⟨k, _, eq⟩, one⟩ := sizes h x
    have hk : k ≠ 0 := fun e => (Finset.mem_filter.mp hx).2 (one.mp (by rw [eq, e, pow_zero]))
    change p ∣ Nat.card (ConjClasses.mk x).carrier
    rw [eq]
    exact dvd_pow_self _ hk
  -- s3. Sum by class, then add the central singletons.
  have sum := Finset.sum_fiberwise_of_maps_to
    (s := T) (t := T.image f) (g := f) (fun _ hx => Finset.mem_image_of_mem f hx)
    (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at sum
  rw [sum] at d
  have split := Finset.card_filter_add_card_filter_not (s := S) (fun x => x ∈ center G)
  have central : S.filter (fun x => x ∈ center G) =
      ((N ⊓ center G : Subgroup G) : Set G).toFinset := by ext; simp [S]
  rw [central, Set.toFinset_card, ← Nat.card_eq_fintype_card] at split
  -- s4–s5
  apply finishNormal
  apply (Nat.dvd_add_iff_left d).mpr
  rw [show Nat.card (N ⊓ center G : Subgroup G) + T.card = S.card from split]
  simpa [S, Nat.card_eq_fintype_card] using subgroupDvd h N hne

-- s3 prerequisite. Count fixed cosets to force normality. Maximality
-- then forces a subgroup of order p in the quotient to be the whole quotient.
private theorem maximalIndex (h : Nat.card G = p ^ n) (M : Subgroup G) (hm : IsCoatom M) :
    M.Normal ∧ M.index = p := by
  classical
  have div : p ∣ Nat.card (G ⧸ M) := by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp.out).mp
      (show M.index ∣ p ^ n by rw [← h]; exact index_dvd_card _)
    have nz : k ≠ 0 := fun e => hm.1 (index_eq_one.mp (by simpa [e] using hk))
    rw [← index_eq_card, hk]
    exact dvd_pow_self _ nz
  have fix : ((1 : G) : G ⧸ M) ∈ fixedPoints M (G ⧸ M) :=
    Sylow.mem_fixedPoints_mul_left_cosets_iff_mem_normalizer.mpr (one_mem _)
  obtain ⟨q, hq, ne⟩ := ((IsPGroup.of_card h).to_subgroup M
    ).exists_fixed_point_of_prime_dvd_card_of_fixed_point _ div fix
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have ng := Sylow.mem_fixedPoints_mul_left_cosets_iff_mem_normalizer.mp hq
  have norm : M.Normal := normalizer_eq_top_iff.mp (hm.2 _
    (lt_of_le_not_ge le_normalizer fun l => ne (QuotientGroup.eq.mpr (by simpa using l ng))))
  refine ⟨norm, ?_⟩
  have simple : IsSimpleOrder (Subgroup (G ⧸ M)) := by
    rwa [(QuotientGroup.comapMk'OrderIso M).isSimpleOrder_iff, Set.isSimpleOrder_Ici_iff_isCoatom]
  let _ := Fintype.ofFinite (G ⧸ M)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := G ⧸ M) p
    (by rwa [← Nat.card_eq_fintype_card])
  have top := (IsSimpleOrder.eq_bot_or_eq_top (zpowers x)).resolve_left fun e =>
    hp.out.ne_one (by rw [← hx, zpowers_eq_bot.mp e, orderOf_one])
  rw [index_eq_card, ← orderOf_eq_card_of_zpowers_eq_top top, hx]

private theorem centreInduction (h : Nat.card G = p ^ n) (hn : 0 < n) :
    center G ≠ ⊥ := by
  classical
  induction n generalizing G with
  | zero => omega
  | succ n ih =>
    by_cases small : n = 0
    · -- s2
      simp only [small, zero_add, pow_one] at h
      rw [center_eq_top_iff.mpr (isCyclic_of_prime_card h).isMulCommutative]
      apply (⊤ : Subgroup G).one_lt_card_iff_ne_bot.mp
      rw [card_top, h]
      exact hp.out.one_lt
    -- s3
    have big : 1 < Nat.card G := by rw [h]; exact one_lt_pow₀ hp.out.one_lt (by omega)
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp big
    obtain ⟨M, hm, _⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup G)).resolve_left bot_ne_top
    obtain ⟨norm, index⟩ := maximalIndex h M hm
    have order : Nat.card M = p ^ n := by
      have e := M.card_mul_index
      rw [index, h, pow_succ] at e
      exact Nat.eq_of_mul_eq_mul_right hp.out.pos e
    have d := subgroupDvd order (center M) (ih order (by omega))
    -- s4. A conjugate of a central element of M commutes with every m in M.
    let Z := (center M).map M.subtype
    have zn : Z.Normal := by
      constructor
      rintro _ ⟨z, hz, rfl⟩ g
      refine ⟨⟨g * z.val * g⁻¹, norm.conj_mem _ z.property g⟩, ?_, rfl⟩
      apply mem_center_iff.mpr
      intro m
      have swap : (g⁻¹ * m.val * g) * z.val = z.val * (g⁻¹ * m.val * g) :=
        congrArg Subtype.val (mem_center_iff.mp hz ⟨g⁻¹ * m.val * g, by
          simpa only [inv_inv] using norm.conj_mem _ m.property g⁻¹⟩)
      apply Subtype.ext
      change m.val * (g * z.val * g⁻¹) = (g * z.val * g⁻¹) * m.val
      calc
        _ = g * ((g⁻¹ * m.val * g) * z.val) * g⁻¹ := by group
        _ = g * (z.val * (g⁻¹ * m.val * g)) * g⁻¹ := by rw [swap]
        _ = _ := by group
    have zd : p ∣ Nat.card Z := by
      unfold Z
      rw [card_map_of_injective M.subtype_injective]
      exact d
    -- s5
    obtain ⟨g, hg⟩ : ∃ g : G, g ∉ M := by
      by_contra! all
      exact hm.1 (top_unique fun x _ => all x)
    let A := zpowers g
    let _ := conjugation A Z
    have fix : (1 : Z) ∈ fixedPoints A Z := by
      intro a
      apply Subtype.ext
      change a.val * 1 * a.val⁻¹ = 1
      simp
    obtain ⟨z, hz, ne⟩ := ((IsPGroup.of_card h).to_subgroup A
      ).exists_fixed_point_of_prime_dvd_card_of_fixed_point Z zd fix
    have gz : Commute g z.val :=
      mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val (hz ⟨g, mem_zpowers g⟩))
    -- s6. Write x as a power of g times an element of M.
    have central : z.val ∈ center G := by
      apply mem_center_iff.mpr
      intro x
      obtain ⟨i, hi⟩ := mem_zpowers_iff.mp
        (mem_zpowers_of_prime_card (show Nat.card (G ⧸ M) = p from index)
          (g' := (x : G ⧸ M)) (mt (QuotientGroup.eq_one_iff g).mp hg))
      rw [← QuotientGroup.mk_zpow] at hi
      let m : M := ⟨(g ^ i)⁻¹ * x, QuotientGroup.eq.mp hi⟩
      have mz : Commute m.val z.val := by
        obtain ⟨w, hw, ew⟩ := z.property
        rw [← ew]
        exact congrArg Subtype.val (mem_center_iff.mp hw m)
      have e : g ^ i * m.val = x := mul_inv_cancel_left _ _
      exact e ▸ (gz.zpow_left i).mul_left mz
    intro bot
    rw [bot, mem_bot] at central
    exact ne (Subtype.ext central.symm)

theorem centreMaximal (h : Nat.card G = p ^ n) (hn : 0 < n) :
    p ∣ Nat.card (center G) ∧ p ≤ Nat.card (center G) ∧
    p - 1 ≤ Nat.card {z : center G // z ≠ 1} := by
  -- s1. Apply Lagrange after the induction establishes nontriviality.
  exact finishCentre (subgroupDvd h _ (centreInduction h hn))

end Arche.Lessons.PGroups.PCentre
