import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group

namespace Arche.Lessons.Sylow.WielandtCounting
open MulAction Set
open scoped Pointwise Classical
variable {G : Type*} [Group G]

def right (H : Subgroup G) (s : G) := (· * s) '' (H : Set G)

lemma size (H : Subgroup G) (s : G) : (right H s).ncard = Nat.card H :=
  ncard_image_of_injective _ (mul_left_injective s)

-- s1: the pointwise action supplies the subgroup. s2: each block lies inside.
lemma inside (S : Set G) {s : G} (hs : s ∈ S) :
    right (stabilizer G S) s ⊆ S := by
  rintro _ ⟨g,hg,rfl⟩
  have e : g • S = S := hg
  exact e ▸ (show g * s ∈ g • S from ⟨s,hs,rfl⟩)

lemma blocks (H : Subgroup G) {s t : G} (ht : t ∈ right H s) :
    right H t = right H s := by
  obtain ⟨g,hg,rfl⟩ := ht
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a*g,H.mul_mem ha hg,mul_assoc ..⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a*g⁻¹,H.mul_mem ha (H.inv_mem hg), by group⟩

theorem unionCosets (S : Set G) (hf : S.Finite) (hn : S.Nonempty) :
    let H := stabilizer G S
    let B := right H '' S
    (∀ s ∈ S, right H s ⊆ S ∧ (H : Set G) ⊆ (· * s⁻¹) '' S) ∧
    Finite H ∧ Nat.card H ≤ S.ncard ∧
    (⋃ b ∈ B, b) = S ∧ B.PairwiseDisjoint id ∧
    S.ncard = B.ncard * Nat.card H ∧ Nat.card H ∣ S.ncard := by
  intro H B
  have cover : (⋃ b ∈ B, b) = S := by
    ext x
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨_,⟨s,hs,rfl⟩,hx⟩
      exact inside S hs hx
    · exact fun hx => ⟨_,⟨x,hx,rfl⟩,1,H.one_mem,one_mul x⟩
  -- s3: translate back by the inverse
  have back (s) (hs : s ∈ S) : (H : Set G) ⊆ (· * s⁻¹) '' S := by
    intro g hg
    exact ⟨g*s,inside S hs ⟨g,hg,rfl⟩,by simp⟩
  obtain ⟨s,hs⟩ := hn
  have fin := hf.image (· * s⁻¹)
  have bound := ncard_le_ncard (back s hs) fin
  rw [ncard_image_of_injective _ (mul_left_injective _)] at bound
  -- s4: distinct blocks are disjoint and have equal size
  have dis : B.PairwiseDisjoint id := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ ne
    exact Set.disjoint_left.mpr fun x hx hy => ne ((blocks H hx).symm.trans (blocks H hy))
  have fb : B.Finite := hf.image _
  have sub : ∀ b ∈ B, b.Finite := by
    rintro _ ⟨u,hu,rfl⟩
    exact hf.subset (inside S hu)
  have count : S.ncard = B.ncard * Nat.card H := by
    calc
      _ = (⋃ b ∈ B, b).ncard := congrArg Set.ncard cover.symm
      _ = ∑ᶠ b ∈ B, b.ncard := fb.ncard_biUnion (s := id) sub dis
      _ = ∑ᶠ _ ∈ B, Nat.card H := by
        apply finsum_mem_congr rfl
        rintro _ ⟨u,hu,rfl⟩
        exact size H u
      _ = _ := by rw [finsum_mem_eq_finite_toFinset_sum (fun _ => Nat.card H) fb, Finset.sum_const,
                       smul_eq_mul, ncard_eq_toFinset_card B fb]
  exact ⟨fun u hu => ⟨inside S hu,back u hu⟩,(fin.subset (back s hs)).to_subtype,
    bound,cover,dis,count,⟨_,count.trans (mul_comm ..)⟩⟩
#print axioms unionCosets

lemma cosetStab (S : Set G) (hf : S.Finite) (hn : S.Nonempty)
    (L : Subgroup G) (s : G) (e : S = right L s) : L = stabilizer G S := by
  have b := unionCosets S hf hn
  have le : (L : Set G) ⊆ (stabilizer G S : Set G) := by
    intro g hg
    change g • S = S
    rw [e]
    ext x
    constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
      exact ⟨g*a,L.mul_mem hg ha,mul_assoc ..⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨g⁻¹*a*s,⟨_,L.mul_mem (L.inv_mem hg) ha,rfl⟩,by change g*(g⁻¹*a*s) = _; group⟩
  apply SetLike.coe_injective
  apply eq_of_subset_of_ncard_le le _ (Set.finite_coe_iff.mpr b.2.1)
  exact b.2.2.1.trans_eq (e ▸ size L s : S.ncard = Nat.card L)

theorem subsetLemma (S : Set G) (hf : S.Finite) (hn : S.Nonempty) :
    let H := stabilizer G S
    (∀ s ∈ S, right H s ⊆ S) ∧ (⋃ b ∈ right H '' S, b) = S ∧
    (right H '' S).PairwiseDisjoint id ∧ Nat.card H ∣ S.ncard ∧
    (Nat.card H = S.ncard ↔ ∃ L s, S = right L s) ∧
    (∀ L s, S = right L s → L = H) ∧
    (Nat.card H = S.ncard → ∀ s ∈ S,
      let K := H.map (MulAut.conj s⁻¹).toMonoidHom
      S = s • (K : Set G) ∧ orbit G S = range (fun x : G => x • (K : Set G)) ∧
      ∀ T ∈ orbit G S, (1 : G) ∈ T ↔ T = (K : Set G)) := by
  -- s1 and s2: stabilizer and disjoint right cosets
  intro H
  have b := (unionCosets S hf hn).2.2.2
  -- s3: equality and its converse
  have full (he : Nat.card H = S.ncard) (s) (hs : s ∈ S) : S = right H s :=
    (eq_of_subset_of_ncard_le (inside S hs) (by rw [size]; exact he.ge) hf).symm
  refine ⟨fun _ h => inside S h,b.1,b.2.1,b.2.2.2,?_,cosetStab S hf hn,?_⟩
  · constructor
    · obtain ⟨s,hs⟩ := hn
      exact fun he => ⟨H,s,full he s hs⟩
    · rintro ⟨L,s,e⟩
      exact (congrArg (fun U : Subgroup G => Nat.card U) (cosetStab S hf hn L s e)).symm.trans
        ((size L s).symm.trans (congrArg Set.ncard e.symm))
  -- s4: change sides by conjugating H
  intro he s hs K
  have side : S = s • (K : Set G) := by
    rw [full he s hs]
    ext x
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact ⟨_,⟨g,hg,rfl⟩,by simp [smul_eq_mul, ← mul_assoc]⟩
    · rintro ⟨_,⟨g,hg,rfl⟩,rfl⟩
      exact ⟨g,hg,by simp [smul_eq_mul, ← mul_assoc]⟩
  have orb : orbit G S = range (fun x : G => x • (K : Set G)) := by
    rw [side, orbit_smul]
    rfl
  refine ⟨side,orb,?_⟩
  rw [orb]
  rintro _ ⟨x,rfl⟩
  exact ⟨fun h => (leftCoset_eq_iff K).mpr
    ((mem_leftCoset_iff x).mp h) |>.trans (one_smul G _),
    fun h => h.symm ▸ (show (1 : G) ∈ (K : Set G) from K.one_mem)⟩
#print axioms subsetLemma

section
variable {d : ℕ}

lemma translate (g : G) (S : powersetCard G d) :
    ((g • S : powersetCard G d) : Set G) = g • (S : Set G) := by
  rw [← powersetCard.coe_coe, powersetCard.coe_smul, Finset.coe_smul_finset]
  rfl

lemma stab (S : powersetCard G d) : stabilizer G S = stabilizer G (S : Set G) := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← translate]
  exact SetLike.coe_injective.eq_iff.symm

variable [Finite G]
lemma divides (S : powersetCard G d) (hd : 0 < d) : Nat.card (stabilizer G S) ∣ d := by
  rw [stab]
  simpa only [powersetCard.ncard_eq] using
    (unionCosets (S : Set G) (toFinite _) (powersetCard.coe_nonempty_iff.mpr hd)).2.2.2.2.2.2

omit [Finite G] in
lemma product {X : Type*} [MulAction G X] (x : X) :
    Nat.card (orbit G x) * Nat.card (stabilizer G x) = Nat.card G := by
  have e := (stabilizer G x).index_mul_card
  rw [index_stabilizer, Set.ncard_def] at e
  exact e

-- s3: one subgroup of the prescribed order, and exactly its translates
lemma exceptional {C : Type*} [CommGroup C] [Finite C] [IsCyclic C] (hd : 0 < d) (h : d ∣ Nat.card C) :
    ∃ Z : powersetCard C d, Nat.card (stabilizer C Z) = d ∧
      ∀ S : powersetCard C d, Nat.card (stabilizer C S) = d → S ∈ orbit C Z := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := C)
  let L := Subgroup.zpowers (g ^ (orderOf g / d))
  have hl : Nat.card L = d := by
    unfold L
    rw [ Nat.card_zpowers]
    exact orderOf_pow_orderOf_div (hg.symm ▸ Nat.card_pos.ne') (hg.symm ▸ h)
  let := Fintype.ofFinite C
  let Z : powersetCard C d := ⟨(L : Set C).toFinset, by
    rw [powersetCard.mem_iff, Set.toFinset_card, ← Nat.card_eq_fintype_card]; exact hl⟩
  have ez : (Z : Set C) = L := Set.coe_toFinset (L : Set C)
  have one : (Z : Set C) = right L 1 := by simp [ez,right]
  refine ⟨Z,?_,?_⟩
  · rw [stab, ← cosetStab _ (toFinite _) (powersetCard.coe_nonempty_iff.mpr hd) L 1 one,hl]
  intro S hs
  rw [stab] at hs
  have same : stabilizer C (S : Set C) = L :=
    IsCyclic.subgroup_eq_iff_card_eq.mpr (hs.trans hl.symm)
  obtain ⟨s,hs'⟩ := (powersetCard.coe_nonempty_iff (s := S)).mpr hd
  have incl := inside (S : Set C) hs'
  rw [same] at incl
  refine ⟨s,SetLike.coe_injective ?_⟩
  rw [translate,ez]
  have sides : s • (L : Set C) = right L s := by
    change (s * ·) '' (L : Set C) = _
    simp only [right,mul_comm s]
  rw [sides]
  exact eq_of_subset_of_ncard_le incl (by rw [size,hl,powersetCard.ncard_eq]) (toFinite _)
end

variable {p n m k : ℕ}

lemma cyclicResidue {C : Type} [CommGroup C] [Finite C] [IsCyclic C] (hc : Nat.card C = p^n*m) (hp : p.Prime) (hk : k ≤ n) :
    (p^n*m).choose (p^k) ≡ p^(n-k)*m [MOD p^(n-k+1)] := by
  let X := powersetCard C (p^k)
  let Q := orbitRel.Quotient C X
  let := Fintype.ofFinite X
  have count : Nat.card X = (p^n*m).choose (p^k) := by
    rw [← hc]; exact powersetCard.card C _
  -- s2: determine orbit size from stabilizer order
  have calcSize (S : X) (j) (hj : j ≤ n) (e : Nat.card (stabilizer C S) = p^j) :
      Nat.card (orbit C S) = p^(n-j)*m := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos j)
    rw [← e,product,hc,e,mul_right_comm,← pow_add,Nat.sub_add_cancel hj]
  -- s3: single exceptional orbit
  obtain ⟨Z,hz,unique⟩ := exceptional (C := C) (pow_pos hp.pos k)
    (hc.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow p hk) m)
  let q : Q := Quotient.mk'' Z
  let f := fun w : Q => Nat.card (orbit C w.out)
  have fq : f q = p^(n-k)*m := by
    have e : orbit C q.out = orbit C Z :=
      orbit_eq_iff.mpr (orbitRel_apply.mp (Quotient.eq''.mp (Quotient.out_eq' q)))
    exact (congrArg (fun U : Set X => Nat.card U) e).trans (calcSize Z k hk hz)
  -- s4: add the remaining multiples
  have rest : p^(n-k+1) ∣ ∑ w ∈ Finset.univ.erase q, f w := by
    apply Finset.dvd_sum
    intro w hw
    obtain ⟨j,hj,e⟩ := (Nat.dvd_prime_pow hp).mp (divides w.out (pow_pos hp.pos k))
    have lt : j < k := by
      refine lt_of_le_of_ne hj fun eq => (Finset.mem_erase.mp hw).1 ?_
      subst j
      exact (Quotient.out_eq' w).symm.trans (Quotient.eq''.mpr
        (orbitRel_apply.mpr (unique w.out e)))
    unfold f
    rw [calcSize _ j (hj.trans hk) e]
    exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
  have sum : Nat.card X = ∑ w : Q, f w :=
    (Nat.card_congr (selfEquivSigmaOrbits C X)).trans Nat.card_sigma
  rw [← count,sum,← Finset.add_sum_erase _ f (Finset.mem_univ q),fq]
  simpa using (Nat.ModEq.refl (p^(n-k)*m)).add (Nat.modEq_zero_iff_dvd.mpr rest)

lemma residue (hp : p.Prime) (hm : 0 < m) (hk : k ≤ n) :
    (p^n*m).choose (p^k) ≡ p^(n-k)*m [MOD p^(n-k+1)] := by
  -- s1: take the cyclic group, including order one
  let : NeZero (p^n*m) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) hm.ne'⟩
  let C := Multiplicative (ZMod (p^n*m))
  have hc : Nat.card C = p^n*m := Nat.card_zmod _
  exact cyclicResidue hc hp hk

-- s5: specialize and test the two consecutive divisibilities
theorem binomial (hp : p.Prime) (hm : 0 < m) (hk : k ≤ n) :
    (p^n*m).choose (p^k) ≡ p^(n-k)*m [MOD p^(n-k+1)] ∧
    (p^n*m).choose (p^n) ≡ m [MOD p] ∧
    (¬ p ∣ m → p^(n-k) ∣ (p^n*m).choose (p^k) ∧
      ¬ p^(n-k+1) ∣ (p^n*m).choose (p^k) ∧ ¬ p ∣ (p^n*m).choose (p^n)) := by
  have r := residue hp hm hk
  have top : (p^n*m).choose (p^n) ≡ m [MOD p] := by
    simpa using residue hp hm (le_refl n)
  refine ⟨r,top,fun h => ⟨(r.dvd_iff (pow_dvd_pow p (Nat.le_succ _))).mpr
    (dvd_mul_right _ _),?_,mt (top.dvd_iff dvd_rfl).mp h⟩⟩
  rw [r.dvd_iff dvd_rfl,pow_succ,Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)]
  exact h
#print axioms binomial

theorem wielandt (G : Type*) [Group G] [Finite G] (hp : p.Prime)
    (hg : Nat.card G = p^n*m) (hm : ¬ p ∣ m) :
    ∃ H : Subgroup G, Nat.card H = p^n := by
  -- s1: translation on subsets of the full size
  let X := powersetCard G (p^n)
  let := Fintype.ofFinite X
  have count : Nat.card X = (p^n*m).choose (p^n) := by
    rw [← hg]; exact powersetCard.card G _
  -- s2: use the cyclic count
  have escapes : ¬ p ∣ Nat.card X := by
    rw [count]
    exact ((binomial hp (Nat.pos_of_ne_zero (fun e : m = 0 => hm (by rw [e]; exact dvd_zero p)))
      (le_refl n)).2.2 hm).2.2
  -- s3: sum and transfer the prime power
  have someOrbit : ∃ S : X, ¬ p ∣ Nat.card (orbit G S) := by
    by_contra! h
    apply escapes
    have e : Nat.card X = ∑ w : orbitRel.Quotient G X, Nat.card (orbit G w.out) :=
      (Nat.card_congr (selfEquivSigmaOrbits G X)).trans Nat.card_sigma
    rw [e]
    exact Finset.dvd_sum fun w _ => h w.out
  obtain ⟨S,hS⟩ := someOrbit
  have lower : p^n ∣ Nat.card (stabilizer G S) := by
    apply ((hp.coprime_iff_not_dvd.mpr hS).pow_left n).dvd_of_dvd_mul_left
    rw [product,hg]
    exact dvd_mul_right _ _
  -- s4: the opposite divisibility from the right cosets
  have upper := divides S (pow_pos hp.pos n)
  -- s5
  exact ⟨stabilizer G S,Nat.dvd_antisymm upper lower⟩
#print axioms wielandt
end Arche.Lessons.Sylow.WielandtCounting

