import Arche.Lessons.Astra.ZooSymmetricGroupS41.Sylow
import Arche.Lessons.CertFour.PermSmall.NormalS4
import Arche.Lessons.Astra.ZooSymmetricGroupS41.Six


namespace Arche.Lessons.Astra.ZooSymmetricGroupS41.Census

open Equiv Equiv.Perm Subgroup MulAction
open Arche.Lessons.CertFour.PermSmall.Shared
open Arche.Lessons.CertFour.PermSmall.NormalS4
open scoped Pointwise
abbrev G := Perm (Fin 4)
abbrev L := Subgroup G
abbrev t : G := swap 0 1
abbrev a : G := c[0,1,2]
abbrev b : G := c[0,1,2,3]
abbrev C (x : G) := Subgroup.centralizer ({x} : Set G)
abbrev O (H : L) := orbit (ConjAct G) H

lemma orb_size (H : L) : Nat.card (O H) * Nat.card (normalizer (H : Set G)) = 24 := by
  let e : stabilizer (ConjAct G) H ≃ normalizer (H : Set G) :=
    Equiv.subtypeEquiv ConjAct.toConjAct.symm.toEquiv fun g => conjAct_pointwise_smul_iff
  rw [← Nat.card_congr e, Nat.card_congr (orbitEquivQuotientStabilizer (ConjAct G) H)]
  exact (stabilizer (ConjAct G) H).index_mul_card.trans
    ((Nat.card_congr ConjAct.toConjAct.toEquiv).symm.trans card_S4)

lemma by_norm (H : L) (P : G → Prop) [DecidablePred P]
    (hp : ∀ g, g ∈ normalizer (H : Set G) ↔ P g) (k : ℕ)
    (h : (Finset.univ.filter P).card * k = 24) : Nat.card (O H) = k := by
  have eq : Nat.card (normalizer (H : Set G)) = (Finset.univ.filter P).card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl G) hp)
  apply mul_left_cancel₀ (Nat.card_pos (α := normalizer (H : Set G))).ne'
  rw [mul_comm _ (Nat.card (O H)),orb_size,eq,h]

lemma norm_gen (x : G) (n : ℕ) (hx : orderOf x = n) (k : ℕ)
    (h : (Finset.univ.filter (fun g : G =>
      g * x * g⁻¹ ∈ (Finset.range n).image (fun i => x^i))).card * k = 24) :
    Nat.card (O (zpowers x)) = k := by
  refine by_norm _ _ ?_ k h
  intro g
  rw [← hx, ← (isOfFinOrder_of_finite x).mem_zpowers_iff_mem_range_orderOf]
  constructor
  · intro hn; exact (mem_normalizer_iff.mp hn x).mp (mem_zpowers x)
  intro hg
  rw [← conjAct_pointwise_smul_iff]
  change (zpowers x).map (MulAut.conj g).toMonoidHom = zpowers x
  apply eq_of_le_of_card_ge
  · rw [MonoidHom.map_zpowers]; exact zpowers_le.mpr hg
  · rw [card_map_of_injective (MulAut.conj g).injective]

lemma lengths : orderOf t = 2 ∧ orderOf d1 = 2 ∧ orderOf a = 3 ∧ orderOf b = 4 := by
  simp only [← lcm_cycleType]; decide +kernel

set_option maxHeartbeats 3000000 in
lemma cyclic_counts :
    Nat.card (O (zpowers t)) = 6 ∧ Nat.card (O (zpowers d1)) = 3 ∧
    Nat.card (O (zpowers a)) = 4 ∧ Nat.card (O (zpowers b)) = 3 := by
  obtain ⟨ht,hd,ha,hb⟩ := lengths
  exact ⟨norm_gen _ _ ht 6 (by decide +kernel), norm_gen _ _ hd 3 (by decide +kernel),
    norm_gen _ _ ha 4 (by decide +kernel), norm_gen _ _ hb 3 (by decide +kernel)⟩

lemma cmem (x y : G) : y ∈ C x ↔ y*x = x*y := mem_centralizer_singleton_iff

lemma csize : Nat.card (C t) = 4 := by
  let _ : DecidablePred (· ∈ C t) := fun y => decidable_of_iff _ (cmem t y).symm
  rw [Nat.card_eq_fintype_card]; decide +kernel

set_option maxHeartbeats 6000000 in
lemma ccount : Nat.card (O (C t)) = 3 := by
  refine by_norm _ (fun g => ∀ y : G, y*t = t*y ↔ (g*y*g⁻¹)*t = t*(g*y*g⁻¹)) ?_ 3 ?_
  · intro g; simp only [mem_normalizer_iff,cmem]
  decide +kernel

lemma orbit_card {H K : L} (h : K ∈ O H) : Nat.card K = Nat.card H := by
  obtain ⟨g,rfl⟩ := h
  change Nat.card (H.map (MulAut.conj (ConjAct.ofConjAct g)).toMonoidHom) = _
  exact card_map_of_injective (MulAut.conj _).injective

lemma normal_size (H : L) [H.Normal] : Nat.card (O H) = 1 := by
  have h := orb_size H
  rw [normalizer_eq_top, card_top,card_S4] at h
  omega



lemma orb_gen {x y : G} (h : x.cycleType = y.cycleType) : zpowers y ∈ O (zpowers x) := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr h)
  exact ⟨ConjAct.toConjAct g,MonoidHom.map_zpowers (MulAut.conj g).toMonoidHom x⟩

lemma prime {H : L} {p : ℕ} (hp : p.Prime) (h : Nat.card H = p) :
    ∃ x : G, x.cycleType.lcm = p ∧ H = zpowers x := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p (show p ∣ Nat.card H by rw [h])
  refine ⟨x.val, by rw [lcm_cycleType,orderOf_coe,hx],?_⟩
  exact (eq_of_le_of_card_ge (zpowers_le.mpr x.property)
    (by rw [Nat.card_zpowers,orderOf_coe,hx,h])).symm

lemma order2 {H : L} (h : Nat.card H = 2) : H ∈ O (zpowers t) ∨ H ∈ O (zpowers d1) := by
  obtain ⟨x,hx,rfl⟩ := prime Nat.prime_two h
  have tr : ∀ x : G, x.cycleType.lcm = 2 →
      t.cycleType = x.cycleType ∨ d1.cycleType = x.cycleType := by decide +kernel
  exact (tr x hx).imp orb_gen orb_gen

lemma order3 {H : L} (h : Nat.card H = 3) : H ∈ O (zpowers a) := by
  obtain ⟨x,hx,rfl⟩ := prime Nat.prime_three h
  exact orb_gen ((show ∀ x : G, x.cycleType.lcm = 3 → a.cycleType = x.cycleType
    by decide +kernel) x hx)

lemma klein (H : L) (n : Nat.card H = 4) (sq : ∀ x : H, x^2 = 1) : IsKleinFour H := by
  refine ⟨n,Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one sq) ?_⟩
  have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x,hx⟩ := exists_ne (1 : H)
  have he : orderOf x = 2 := orderOf_eq_prime (sq x) hx
  exact he ▸ Monoid.order_dvd_exponent x

lemma order4 {H : L} (h : Nat.card H = 4) :
    H ∈ O (zpowers b) ∨ H = V ∨ H ∈ O (C t) := by
  by_cases cyc : IsCyclic H
  · obtain ⟨x,hx⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp cyc
    have eq : zpowers x.val = H := eq_of_le_of_card_ge (zpowers_le.mpr x.property)
      (by rw [Nat.card_zpowers,orderOf_coe,hx])
    left
    rw [← eq]
    apply orb_gen
    apply (show ∀ y : G, y.cycleType.lcm = 4 → b.cycleType = y.cycleType by decide +kernel)
    rw [lcm_cycleType,orderOf_coe,hx,h]
  have sq (x : H) : x^2 = 1 := by
    have ne : orderOf x ≠ Nat.card H := fun e => cyc
      (isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨x,e⟩)
    have d := orderOf_dvd_natCard x
    apply orderOf_dvd_iff_pow_eq_one.mp
    have : orderOf x ∣ 4 := by rwa [h] at d
    have := Nat.le_of_dvd (by decide : 0 < 4) this
    interval_cases orderOf x <;> omega
  by_cases has : ∃ y ∈ H, t.cycleType = y.cycleType
  · obtain ⟨y,hy,ht⟩ := has
    obtain ⟨g,rfl⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr ht)
    refine Or.inr (Or.inr ⟨ConjAct.toConjAct g,?_⟩)
    let f := (MulAut.conj g).toMonoidHom
    change (C t).map f = H
    have : IsKleinFour H := klein H h sq
    have comm := IsKleinFour.isMulCommutative (G := H)
    have le : H ≤ (C t).map f := by
      intro y hy'
      refine ⟨(MulAut.conj g).symm y, (cmem _ _).mpr ?_, (MulAut.conj g).apply_symm_apply _⟩
      apply (MulAut.conj g).injective
      rw [map_mul,map_mul,MulEquiv.apply_symm_apply]
      exact congrArg Subtype.val (mul_comm' (⟨y,hy'⟩ : H) ⟨_,hy⟩)
    exact (eq_of_le_of_card_ge le (by rw [card_map_of_injective (MulAut.conj g).injective,
      csize,h])).symm
  right; left
  apply eq_of_le_of_card_ge _ (by rw [card_V,h])
  intro y hy
  exact (show ∀ y : G, y^2 = 1 → t.cycleType ≠ y.cycleType → y ∈ V by decide +kernel)
    y (congrArg Subtype.val (sq ⟨y,hy⟩)) (fun e => has ⟨y,hy,e⟩)

lemma order12 {H : L} (h : Nat.card H = 12) : H = A 4 := by
  have hh := H.index_mul_card
  rw [h,card_S4] at hh
  rcases sumsS H (normal_of_index_eq_two (by omega)) with rfl|rfl|e|rfl
  · rw [card_bot] at h; contradiction
  · rw [card_V] at h; contradiction
  · exact e
  · rw [card_top,card_S4] at h; contradiction


lemma of_fix {X : Type} [MulAction G X] (x : X) (all : ∀ y, ∃ g : G, g • x = y) :
    O (stabilizer G x) = Set.range (stabilizer G : X → L) := by
  ext K
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨ConjAct.ofConjAct g • x,stabilizer_smul_eq_stabilizer_map_conj _ _⟩
  rintro ⟨y,rfl⟩
  obtain ⟨g,rfl⟩ := all y
  exact ⟨ConjAct.toConjAct g,(stabilizer_smul_eq_stabilizer_map_conj _ _).symm⟩

lemma six_range : O (Six.stab 3) = Set.range Six.stab :=
  of_fix _ (fun y => ⟨swap 3 y,swap_apply_left _ _⟩)

lemma eight_range : O (stabilizer G p1) = Set.range (stabilizer G : Pairing → L) := by
  apply of_fix
  intro y
  rcases pairing_cases y with rfl|rfl|rfl
  · exact ⟨1,one_smul _ _⟩
  · exact ⟨swap 1 2,by decide +kernel⟩
  · exact ⟨swap 1 3,by decide +kernel⟩

lemma klein_types : IsKleinFour V ∧ IsKleinFour (C t) := by
  refine ⟨klein _ card_V ?_,klein _ csize ?_⟩
  · exact fun x => Subtype.ext ((show ∀ x : G, x ∈ V → x^2 = 1 by decide +kernel) x.val x.property)
  · exact fun x => Subtype.ext ((show ∀ x : G, x*t = t*x → x^2 = 1 by decide +kernel)
      x.val ((cmem _ _).mp x.property))

lemma generators : C t = closure ({t, swap 2 3} : Set G) := by
  apply le_antisymm
  · intro x hx
    have e : ∀ x : G, x*t = t*x → x = 1 ∨ x = t ∨ x = swap 2 3 ∨ x = t * swap 2 3 := by decide +kernel
    have ht : t ∈ closure ({t, swap 2 3} : Set G) := subset_closure (by simp)
    have hs : swap 2 3 ∈ closure ({t, swap 2 3} : Set G) := subset_closure (by simp)
    rcases e x ((cmem _ _).mp hx) with rfl|rfl|rfl|rfl
    exacts [one_mem _,ht,hs,mul_mem ht hs]
  rw [Subgroup.closure_le]
  rintro x (rfl|hx)
  · exact (cmem _ _).mpr rfl
  rw [Set.mem_singleton_iff] at hx
  subst x
  exact (cmem _ _).mpr (by decide)

noncomputable def rep : Fin 11 → L :=
  ![⊥, zpowers t, zpowers d1, zpowers a, zpowers b, V, C t,
    Six.stab 3, stabilizer G p1, A 4, ⊤]
def orders : Fin 11 → ℕ := ![1,2,2,3,4,4,4,6,8,12,24]
def sizes : Fin 11 → ℕ := ![1,6,3,4,3,1,3,4,3,1,1]


lemma table (i : Fin 11) : Nat.card (rep i) = orders i ∧ Nat.card (O (rep i)) = sizes i := by
  obtain ⟨l,m,n,o⟩ := lengths
  obtain ⟨q,r,s,u⟩ := cyclic_counts
  fin_cases i
  · exact ⟨card_bot,normal_size ⊥⟩
  · exact ⟨(Nat.card_zpowers t).trans l,q⟩
  · exact ⟨(Nat.card_zpowers d1).trans m,r⟩
  · exact ⟨(Nat.card_zpowers a).trans n,s⟩
  · exact ⟨(Nat.card_zpowers b).trans o,u⟩
  · exact ⟨card_V,normal_size V⟩
  · exact ⟨csize,ccount⟩
  · refine ⟨Six.size 3,?_⟩
    change Nat.card (O (Six.stab 3)) = 4
    rw [six_range,Nat.card_coe_set_eq,Set.ncard_range_of_injective Six.stab_inj,Nat.card_fin]
  · refine ⟨Sylow.eight p1,?_⟩
    change Nat.card (O (stabilizer G p1)) = 3
    rw [eight_range,Nat.card_coe_set_eq,Set.ncard_range_of_injective Sylow.P_inj,
      Nat.card_eq_fintype_card,card_pairing]
  · exact ⟨card_A4,normal_size (A 4)⟩
  · exact ⟨(card_top (G := G)).trans card_S4,normal_size ⊤⟩

lemma cover (H : L) : ∃ i, H ∈ O (rep i) := by
  have dv := H.card_subgroup_dvd_card
  rw [card_S4] at dv
  have h : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 ∨ Nat.card H = 4 ∨
      Nat.card H = 6 ∨ Nat.card H = 8 ∨ Nat.card H = 12 ∨ Nat.card H = 24 := by
    have := Nat.le_of_dvd (by decide : 0 < 24) dv
    interval_cases Nat.card H <;> omega
  rcases h with h|h|h|h|h|h|h|h
  · rw [card_eq_one.mp h]; exact ⟨0,mem_orbit_self _⟩
  · rcases order2 h with q|q
    · exact ⟨1,q⟩
    exact ⟨2,q⟩
  · exact ⟨3,order3 h⟩
  · rcases order4 h with q|rfl|q
    · exact ⟨4,q⟩
    · exact ⟨5,mem_orbit_self _⟩
    exact ⟨6,q⟩
  · exact ⟨7, six_range.symm ▸ (show H ∈ Set.range Six.stab from
      by obtain ⟨x,rfl⟩ := (Six.order_iff H).mp h; exact ⟨x,rfl⟩)⟩
  · refine ⟨8,?_⟩
    change H ∈ O (stabilizer G p1)
    rw [eight_range]
    obtain ⟨p,rfl⟩ := (Sylow.order_eight H).mp h
    exact ⟨p,rfl⟩
  · rw [order12 h]; exact ⟨9,mem_orbit_self _⟩
  rw [eq_top_of_card_eq H (h.trans card_S4.symm)]
  exact ⟨10,mem_orbit_self _⟩

lemma unlike : O (zpowers b) ≠ O (C t) := by
  intro h
  obtain ⟨g,e⟩ := orbit_eq_iff.mp h
  change g • C t = zpowers b at e
  have m : b ∈ g • C t := by rw [e]; exact mem_zpowers b
  obtain ⟨x,hx,he⟩ := m
  have k := klein_types.2
  have sq : x^2 = 1 := (pow_two x).trans (congrArg Subtype.val (IsKleinFour.mul_self (⟨x,hx⟩ : C t)))
  have f : b^2 = 1 := by
    rw [← he]
    change (MulAut.conj (ConjAct.ofConjAct g) x)^2 = _
    rw [← map_pow,sq,map_one]
  exact (by decide : b^2 ≠ 1) f

lemma disj {H : L} {i j : Fin 11} (hi : H ∈ O (rep i)) (hj : H ∈ O (rep j)) : i = j := by
  have h := (orbit_eq_iff.mpr hi).symm.trans (orbit_eq_iff.mpr hj)
  have a : orders i = orders j := by
    rw [← (table i).1, ← (table j).1, ← orbit_card hi, ← orbit_card hj]
  change O (rep i) = O (rep j) at h
  have b : sizes i = sizes j := by rw [← (table i).2, ← (table j).2,h]
  have check : ∀ i j, orders i = orders j → sizes i = sizes j →
      i = j ∨ i = 4 ∧ j = 6 ∨ i = 6 ∧ j = 4 := by decide +kernel
  rcases check i j a b with eq|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact eq
  · exact (unlike h).elim
  exact (unlike h.symm).elim


lemma count_if (p : ℕ → Prop) [DecidablePred p] :
    Nat.card {H : L // p (Nat.card H)} =
      ∑ i : Fin 11, if p (orders i) then sizes i else 0 := by
  classical
  let R (i : Fin 11) := (O (rep i)).toFinset
  let I := Finset.univ.filter (fun i => p (orders i))
  have mem (H : L) (i : Fin 11) : H ∈ R i ↔ H ∈ O (rep i) := Set.mem_toFinset
  have eq : {H : L | p (Nat.card H)} = (↑(I.biUnion R) : Set L) := by
    ext H
    rw [Set.mem_ofPred,Finset.mem_coe, Finset.mem_biUnion]
    constructor
    · intro h
      obtain ⟨i,hi⟩ := cover H
      rw [orbit_card hi,(table i).1] at h
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,(mem H i).mpr hi⟩
    rintro ⟨i,hi,h⟩
    rw [orbit_card ((mem H i).mp h),(table i).1]
    exact (Finset.mem_filter.mp hi).2
  have pair : (I : Set (Fin 11)).PairwiseDisjoint R := by
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr fun {H} hi hj =>
      ne (disj ((mem H i).mp hi) ((mem H j).mp hj))
  change Nat.card ↥{H : L | p (Nat.card H)} = _
  rw [eq,Nat.card_coe_set_eq,Set.ncard_coe_finset,Finset.card_biUnion pair,← Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (table i).2, Nat.card_eq_fintype_card]
  exact Set.toFinset_card _

lemma overall : Nat.card L = 30 := by
  have h := count_if (fun _ => True)
  simp only [ite_true, Nat.card_subtype_true] at h
  exact h.trans (by decide)

noncomputable def number (k : ℕ) := Nat.card {H : L // Nat.card H = k}

lemma totals : [1,2,3,4,6,8,12,24].map number = [1,9,4,7,4,3,1,1] := by
  have h (k : ℕ) : number k = ∑ i, if orders i = k then sizes i else 0 :=
    count_if (· = k)
  simp only [List.map_cons,List.map_nil,h]
  decide

lemma normals (i : Fin 11) : (rep i).Normal ↔ sizes i = 1 := by
  rw [← (table i).2]
  constructor
  · intro hn; exact normal_size _
  intro hn
  apply Normal.of_conjugate_fixed
  intro g
  have : Subsingleton ↥(O (rep i)) := (Nat.card_eq_one_iff_unique.mp hn).1
  exact congrArg Subtype.val (Subsingleton.elim
    (⟨_,⟨ConjAct.toConjAct g,rfl⟩⟩ : O (rep i)) ⟨_,mem_orbit_self _⟩)


lemma divisors (d : ℕ) (hd : d ∣ 24) : ∃ H : L, Nat.card H = d := by
  have le := Nat.le_of_dvd (by decide : 0 < 24) hd
  have e : ∃ i, orders i = d := by
    interval_cases d <;> first | omega | decide
  obtain ⟨i,rfl⟩ := e
  exact ⟨rep i,(table i).1⟩

/-- Rows in the order of the table. The library's p1 pairs 0 with 1 and 2 with 3,
so it is the splitting called Π₃ in the text. -/
theorem certificate :
    Nat.card L = 30 ∧ [1,2,3,4,6,8,12,24].map number = [1,9,4,7,4,3,1,1] ∧
    (∀ H : L, ∃! i : Fin 11, H ∈ O (rep i)) ∧
    (∀ i, Nat.card (rep i) = orders i ∧ Nat.card (O (rep i)) = sizes i ∧
      ((rep i).Normal ↔ sizes i = 1)) ∧
    rep 6 = closure ({t, swap 2 3} : Set G) ∧
    IsCyclic (rep 1) ∧ IsCyclic (rep 2) ∧ IsCyclic (rep 3) ∧ IsCyclic (rep 4) ∧
    IsKleinFour (rep 5) ∧ IsKleinFour (rep 6) ∧
    Nonempty (rep 7 ≃* Perm (Fin 3)) ∧ Nonempty (rep 8 ≃* DihedralGroup 4) ∧
    (∀ d : ℕ, d ∣ 24 → ∃ H : L, Nat.card H = d) := by
  refine ⟨overall,totals,?_,fun i => ⟨(table i).1,(table i).2,normals i⟩,
    generators,isCyclic_zpowers t,isCyclic_zpowers d1,isCyclic_zpowers a,isCyclic_zpowers b,
    klein_types.1,klein_types.2,⟨Six.iso 3⟩,Sylow.dihedral p1,divisors⟩
  intro H
  obtain ⟨i,hi⟩ := cover H
  exact ⟨i,hi,fun _ hj => disj hj hi⟩

end Arche.Lessons.Astra.ZooSymmetricGroupS41.Census
