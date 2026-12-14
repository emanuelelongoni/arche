import Mathlib
import Arche.Lessons.PGroups.UniqueInvolution
import Arche.Lessons.PGroups.QuaternionQuotient
import Arche.Lessons.Linear.InvolutionsAndQuaternionsInSL2
import Arche.Lessons.Linear.NonsplitTorus
import Arche.Lessons.Linear.SylowOfSL2

/-! Proof certificate for
grp.linear.sylow-subgroups-of-sl2.proof-a-single-involution-forces-quaternion.
The two auxiliary files establish the classification implication and central quotient used here. -/

namespace Arche.Lessons.Linear.SylowOfSL2ByOneInvolution

open Matrix SylowOfSL2
noncomputable section
variable {F : Type*} [Field F]
local notation "G" => Matrix.SpecialLinearGroup (Fin 2) F
local notation "V" => Fin 2 → F
local notation "U" => MonoidHom.range (unipotentMap (F := F))
local notation "q" => Nat.card F

-- sylow-p: unipotentMap.map_mul' multiplies the matrices entry by entry
-- (quoted result: grp.linear.elementary-matrix-relations, part 1).
-- unipotentSylow uses cardSL2 (grp.linear.order-of-sl), FiniteField.card and
-- Sylow.ofCard (grp.sylow.first-facts) after removing both adjacent factors.
variable [Finite F] (p : ℕ) [CharP F p] [Fact p.Prime]

variable (F) in
def Defining : Prop :=
  (unipotentSylow (F := F) p).toSubgroup = U ∧ Nat.card U = q ∧
  Nonempty (Multiplicative F ≃* U) ∧ (∀ x y : U, x*y = y*x) ∧ ∀ x : U, x^p = 1

theorem sylowP : Defining F p := by
  refine ⟨rfl, cardUnipotent, ⟨unipotentEquiv⟩, ?_, unipotentPowChar p⟩
  intro x y
  apply (unipotentEquiv (F := F)).symm.injective
  rw [map_mul, map_mul, mul_comm]

-- fixed-line
def Fix (P : Subgroup G) : Set (V) := {v | ∀ u ∈ P, u • v = v}
def first (F : Type*) [Field F] : Fin 2 → F := ![1,0]

omit [Finite F] in
theorem fixedU (v : V) : v ∈ Fix U ↔ v 1 = 0 := by
  constructor
  · intro h
    have e := congrFun (h _ ⟨Multiplicative.ofAdd 1, rfl⟩) 0
    change ((!![1,1;0,1] : Matrix (Fin 2) (Fin 2) F) *ᵥ v) 0 = v 0 at e
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using e
  · rintro h _ ⟨a,rfl⟩
    change (!![1,a.toAdd;0,1] : Matrix (Fin 2) (Fin 2) F) *ᵥ v = v
    funext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h]

omit [Finite F] in
theorem fixedSpan (v : V) : v ∈ Fix U ↔ ∃ c : F, c • first F = v := by
  rw [fixedU]
  constructor
  · intro h
    refine ⟨v 0, ?_⟩
    funext i
    fin_cases i <;> simp [first, h]
  · rintro ⟨c,rfl⟩
    simp [first]

-- Equation (1), expressed by membership in the inverse image.
omit [Finite F] [CharP F p] [Fact p.Prime] in
theorem transport (P : Sylow p G) (g : G) (v : V) :
    v ∈ Fix (g • P).toSubgroup ↔ g⁻¹ • v ∈ Fix P.toSubgroup := by
  constructor
  · intro h u hu
    have e := h _ (show g*u*g⁻¹ ∈ (g • P).toSubgroup from ⟨u,hu,rfl⟩)
    rw [mul_smul, mul_smul] at e
    exact (inv_smul_eq_iff.mpr e.symm).symm
  · rintro h _ ⟨u,hu,rfl⟩
    change (g*u*g⁻¹) • v = v
    rw [mul_smul, mul_smul, h u hu, smul_inv_smul]

omit [Finite F] in
theorem column (g : G) : g • first F ∈ Fix U ↔ g.val 1 0 = 0 := by
  rw [fixedU]
  change (g.val *ᵥ first F) 1 = 0 ↔ _
  simp [mulVec, dotProduct, Fin.sum_univ_two, first]

include p in
theorem normalizer (g : G) :
    g ∈ Subgroup.normalizer (U : Set G) ↔ g.val 1 0 = 0 := by
  let P := unipotentSylow (F := F) p
  change g ∈ Subgroup.normalizer (P : Set G) ↔ _
  rw [← Sylow.smul_eq_iff_mem_normalizer]
  constructor
  · intro h
    apply (column g).mp
    change g • first F ∈ Fix P.toSubgroup
    rw [← h, transport, inv_smul_smul]
    exact (fixedU _).mpr rfl
  · intro hz
    let a := g.val 0 0
    have hd := g.det_coe
    rw [det_fin_two, hz, mul_zero, sub_zero] at hd
    have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one hd
    have conj (c : F) : g * unipotentMap (.ofAdd c) * g⁻¹ =
        unipotentMap (.ofAdd (a^2*c)) := by
      apply Subtype.ext
      change g.val * !![1,c;0,1] * g.val.adjugate = !![1,a^2*c;0,1]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hz, a] <;>
        first | exact hd | linear_combination hd | ring
    apply Sylow.ext
    apply le_antisymm
    · rintro _ ⟨_,⟨c,rfl⟩,rfl⟩
      exact ⟨.ofAdd (a^2*c.toAdd), (conj c.toAdd).symm⟩
    · rintro _ ⟨c,rfl⟩
      let d := c.toAdd / a^2
      refine ⟨_, ⟨Multiplicative.ofAdd d,rfl⟩, ?_⟩
      change g * unipotentMap (.ofAdd d) * g⁻¹ = unipotentMap c
      rw [conj, show a^2*d = c.toAdd from mul_div_cancel₀ _ (pow_ne_zero _ ha)]
      rfl

-- Count the two free entries as in cardUnipotentNormalizer, now using (1).
include p in
theorem cardNormalizer :
    Nat.card (Subgroup.normalizer (U : Set G)) = q * (q - 1) := by
  let B := Subgroup.normalizer (U : Set G)
  have lowerLeft (g : B) : g.val.val 1 0 = 0 :=
    (normalizer p g.val).mp g.property
  have diagonal (g : B) : g.val.val 0 0 * g.val.val 1 1 = 1 := by
    have h := g.val.det_coe
    rw [det_fin_two, lowerLeft g, mul_zero, sub_zero] at h
    exact h
  let e : B → Fˣ × F := fun g =>
    (Units.mk0 (g.val.val 0 0) (left_ne_zero_of_mul_eq_one (diagonal g)),
      g.val.val 0 1)
  have he : Function.Bijective e := by
    constructor
    · intro a b h
      have ha := congrArg (fun x : Fˣ × F => (x.1 : F)) h
      have hb := congrArg Prod.snd h
      change a.val.val 0 0 = b.val.val 0 0 at ha
      have hd : a.val.val 1 1 = b.val.val 1 1 := by
        apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (diagonal a))
        calc
          _ = 1 := diagonal a
          _ = b.val.val 0 0 * b.val.val 1 1 := (diagonal b).symm
          _ = _ := by rw [ha]
      apply Subtype.ext
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j
      · exact ha
      · exact hb
      · exact (lowerLeft a).trans (lowerLeft b).symm
      · exact hd
    · rintro ⟨a, b⟩
      let g : G := ⟨!![(a : F), b; 0, (↑a⁻¹ : F)], by simp [det_fin_two]⟩
      refine ⟨⟨g, (normalizer p g).2 rfl⟩, ?_⟩
      apply Prod.ext
      · apply Units.ext
        rfl
      · rfl
  change Nat.card B = _
  rw [Nat.card_congr (Equiv.ofBijective e he), Nat.card_prod, Nat.card_units, mul_comm]

-- count-p: grp.sylow.counting, part 1
theorem countP : Nat.card (Sylow p G) = q + 1 := by
  rw [Sylow.card_eq_index_normalizer (unipotentSylow (F := F) p)]
  let B := Subgroup.normalizer (U : Set G)
  have h := B.card_mul_index
  rw [show Nat.card B = _ from cardNormalizer (F := F) p, cardSL2] at h
  have hq : 1 < q := Finite.one_lt_card
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (by omega)) h

local notation "Lines" => Projectivization F (Fin 2 → F)

theorem lineOf (P : Sylow p G) :
    ∃ L : Lines, (L.submodule : Set (V)) = Fix P.toSubgroup := by
  -- grp.sylow.conjugacy: the pretransitive Sylow action
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq G (unipotentSylow (F := F) p) P
  have hn : g • first F ≠ 0 := by
    intro h
    have e : first F = 0 := (MulAction.injective g) (h.trans (smul_zero g).symm)
    simpa [first] using congrFun e 0
  refine ⟨Projectivization.mk F _ hn, ?_⟩
  rw [Projectivization.submodule_mk]
  ext v
  rw [SetLike.mem_coe, Submodule.mem_span_singleton, transport, coeUnipotentSylow, fixedSpan]
  exact exists_congr fun c => by rw [← smul_comm g c, eq_comm (a := c • first F), inv_smul_eq_iff, eq_comm (a := v)]

theorem lineCount : Nat.card Lines = q + 1 := by
  have hq : 1 < q := Finite.one_lt_card
  -- Projectivization.card'' counts nonzero vectors in fibres of size q - 1.
  rw [Projectivization.card'', Nat.card_fun, Nat.card_fin,
    show q^2 - 1 = (q+1)*(q-1) by simpa using Nat.sq_sub_sq q 1,
    Nat.mul_div_cancel _ (by omega)]

theorem linesBijective :
    ∃ f : Sylow p G → Lines, Function.Bijective f ∧
      ∀ P, ((f P).submodule : Set (V)) = Fix P.toSubgroup := by
  classical
  choose f hf using lineOf (F := F) p
  refine ⟨f, ?_, hf⟩
  let _ := Fintype.ofFinite (Sylow p G)
  let _ := Fintype.ofFinite Lines
  rw [Fintype.bijective_iff_injective_and_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, countP p, lineCount, eq_self_iff_true, and_true]
  let R := unipotentSylow (F := F) p
  intro P Q e
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq G R P
  obtain ⟨h,rfl⟩ := MulAction.exists_smul_eq G R Q
  have same : Fix (g • R).toSubgroup = Fix (h • R).toSubgroup := by rw [← hf, ← hf, e]
  have hv : g • first F ∈ Fix (h • R).toSubgroup := by
    rw [← same, transport, inv_smul_smul]
    exact (fixedU _).mpr rfl
  rw [transport, ← mul_smul] at hv
  have hn : (h⁻¹*g) • R = R :=
    Sylow.smul_eq_iff_mem_normalizer.mpr ((normalizer p _).mpr ((column _).mp hv))
  rw [mul_smul] at hn
  exact inv_smul_eq_iff.mp hn

-- cyclic-overgroup: split diagonal torus.
def diag : Fˣ →* G where
  toFun a := ⟨!![(a : F),0;0,(↑a⁻¹ : F)], by simp [det_fin_two]⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    apply Subtype.ext
    change (!![(↑(a*b) : F),0;0,(↑(a*b)⁻¹ : F)] : Matrix (Fin 2) (Fin 2) F) =
      !![(a : F),0;0,(↑a⁻¹ : F)] * !![(b : F),0;0,(↑b⁻¹ : F)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem split : IsCyclic (diag (F := F)).range ∧ Nat.card (diag (F := F)).range = q-1 := by
  have hi : Function.Injective (diag (F := F)) := by
    intro a b e
    exact Units.ext (congrArg (fun x : G => x.val 0 0) e)
  let e := MonoidHom.ofInjective hi
  -- grp.abelian.finite-subgroup-of-field-cyclic: Mathlib's IsCyclic Fˣ instance
  -- from isCyclic_of_injective_ringHom (Units.coeHom F) Units.val_injective.
  exact ⟨e.isCyclic.mp inferInstance, (Nat.card_congr e.symm.toEquiv).trans (Nat.card_units F)⟩

-- Kernel of determinant on T, viewed in SL₂ by forgetting the ambient GL₂ units.
theorem nonsplit : ∃ A : Subgroup G, IsCyclic A ∧ q+1 ∣ Nat.card A := by
  obtain ⟨g,hg⟩ := NonsplitTorus.existence (F := F)
  let T := NonsplitTorus.C g.val hg
  obtain ⟨_,ht,hcy⟩ := NonsplitTorus.cyclic g.val hg
  let D := GeneralLinearGroup.det.comp T.subtype
  let A := T.comap Matrix.SpecialLinearGroup.toGL
  have eq : A.map Matrix.SpecialLinearGroup.toGL = D.ker.map T.subtype := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      refine ⟨⟨_,ha⟩, ?_, rfl⟩
      exact Units.ext a.det_coe
    · rintro ⟨t,ht',rfl⟩
      have hr : t.val ∈ (Matrix.SpecialLinearGroup.toGL (n := Fin 2) (R := F)).range := by
        rw [Matrix.SpecialLinearGroup.range_toGL_eq_ker_det]
        exact ht'
      obtain ⟨a,ha⟩ := hr
      exact ⟨a, show Matrix.SpecialLinearGroup.toGL a ∈ T by rw [ha]; exact t.property, ha⟩
  let e := (A.equivMapOfInjective _ Matrix.SpecialLinearGroup.toGL_injective).trans
    ((MulEquiv.subgroupCongr eq).trans (D.ker.equivMapOfInjective _ T.subtype_injective).symm)
  have : IsCyclic T := hcy
  refine ⟨A, e.isCyclic.mpr inferInstance, ?_⟩
  rw [Nat.card_congr e.toEquiv]
  -- grp.homs.first-isomorphism and grp.cosets.lagrange
  have hi : D.ker.index ∣ q-1 := by
    rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange D).toEquiv,
      ← Nat.card_units]
    exact D.range.card_subgroup_dvd_card
  obtain ⟨d,hd⟩ := hi
  have hc : D.ker.index * Nat.card D.ker = q^2-1 := D.ker.index_mul_card.trans ht
  have hp : 0 < D.ker.index := Nat.pos_of_dvd_of_pos ⟨d,hd⟩ (by have : 1 < q := Finite.one_lt_card; omega)
  rw [show q^2-1 = (q-1)*(q+1) by simpa [mul_comm] using Nat.sq_sub_sq q 1,
    hd, mul_assoc] at hc
  exact ⟨d,(Nat.eq_of_mul_eq_mul_left hp hc).trans (mul_comm ..)⟩

-- sylow-r: isolate the full prime power before constructing any Sylow subgroup.
omit [Fact p.Prime] in
theorem oddFactor (r : ℕ) [Fact r.Prime]
    (hr₂ : r ≠ 2) (hrp : r ≠ p) (hr : r ∣ Nat.card G) :
    let size := Nat.card F
    (r ∣ size-1 ∧ ¬ r ∣ size+1 ∧ r ^ (Nat.card G).factorization r = r ^ (size-1).factorization r) ∨
    (r ∣ size+1 ∧ ¬ r ∣ size-1 ∧ r ^ (Nat.card G).factorization r = r ^ (size+1).factorization r) := by
  let : Fintype F := Fintype.ofFinite F
  let size := Nat.card F
  have hq : 1 < size := Finite.one_lt_card
  have rp : r.Prime := Fact.out
  obtain ⟨n, pp, hn⟩ := FiniteField.card F p
  have hqn : size = p ^ (n : ℕ) := by simpa [size, Nat.card_eq_fintype_card] using hn
  have hnr : ¬ r ∣ size := by
    rw [hqn]
    exact fun h => hrp (Nat.prime_eq_prime_of_dvd_pow rp pp h)
  have notBoth (h₁ : r ∣ size-1) (h₂ : r ∣ size+1) : False := by
    have h := Nat.dvd_sub h₂ h₁
    have hd : r ∣ 2 := by
      convert h using 1
      omega
    exact hr₂ ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp hd)
  have hc := congrArg (fun m : ℕ => r ^ m.factorization r) (cardSL2 (F := F))
  rw [cardSL2] at hr
  change r ^ (Nat.card G).factorization r = r ^ (size * (size - 1) * (size + 1)).factorization r at hc
  change r ∣ size * (size - 1) * (size + 1) at hr
  rw [Nat.factorization_mul (Nat.mul_ne_zero (by omega) (by omega)) (by omega), Finsupp.add_apply,
    Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnr, zero_add] at hc
  rcases rp.dvd_mul.mp hr with h | h
  · have h₁ := (rp.dvd_mul.mp h).resolve_left hnr
    have h₂ := notBoth h₁
    exact Or.inl ⟨h₁, h₂, by simpa only [Nat.factorization_eq_zero_of_not_dvd h₂, add_zero] using hc⟩
  · have h₁ := fun h₁ => notBoth h₁ h
    exact Or.inr ⟨h, h₁, by simpa only [Nat.factorization_eq_zero_of_not_dvd h₁, zero_add] using hc⟩

-- quoted result: grp.foundations.subgroups-of-cyclic, part 2.
-- Take the appropriate power of a generator. Part 1 is Subgroup.isCyclic.
theorem cyclicSubgroup (A : Subgroup G) [IsCyclic A] {m : ℕ} (hm : m ∣ Nat.card A) :
    ∃ B : Subgroup A, Nat.card B = m ∧ IsCyclic B := by
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := A)
  rw [← hx] at hm
  refine ⟨Subgroup.zpowers (x ^ (orderOf x / m)), ?_, inferInstance⟩
  rw [Nat.card_zpowers, orderOf_pow_orderOf_div (orderOf_pos x).ne' hm]

theorem inOvergroup (r : ℕ) [Fact r.Prime] (A : Subgroup G) [IsCyclic A]
    (hd : r ^ (Nat.card G).factorization r ∣ Nat.card A) :
    ∀ S : Sylow r G, IsCyclic S ∧ Nat.card S = r ^ (Nat.card G).factorization r := by
  obtain ⟨B,hB,cy⟩ := cyclicSubgroup A hd
  let e := B.equivMapOfInjective _ A.subtype_injective
  have hc := (Nat.card_congr e.symm.toEquiv).trans hB
  let R := Sylow.ofCard (B.map A.subtype) hc
  -- Sylow.equiv is conjugation by a witness of MulAction.exists_smul_eq.
  intro S
  let i := R.equiv S
  exact ⟨i.isCyclic.mp (e.isCyclic.mp cy), (Nat.card_congr i.symm.toEquiv).trans hc⟩

variable (F) in
def OddPart : Prop :=
  ∀ r : ℕ, ∀ [Fact r.Prime], r ≠ 2 → r ≠ p → r ∣ Nat.card G →
    (r ∣ q-1 ∧ ¬ r ∣ q+1 ∧ ∀ S : Sylow r G, IsCyclic S ∧ Nat.card S = r ^ (q-1).factorization r) ∨
    (r ∣ q+1 ∧ ¬ r ∣ q-1 ∧ ∀ S : Sylow r G, IsCyclic S ∧ Nat.card S = r ^ (q+1).factorization r)

omit [Fact p.Prime] in
theorem sylowR : OddPart F p := by
  intro r _ h₂ hp hr
  rcases oddFactor p r h₂ hp hr with ⟨h,k,e⟩ | ⟨h,k,e⟩
  · obtain ⟨cy,ha⟩ := split (F := F)
    refine .inl ⟨h,k,?_⟩
    rw [← e]
    exact inOvergroup r diag.range (by rw [ha,e]; exact Nat.ordProj_dvd _ _)
  · obtain ⟨A,cy,ha⟩ := nonsplit (F := F)
    refine .inr ⟨h,k,?_⟩
    rw [← e]
    exact inOvergroup r A (by rw [e]; exact (Nat.ordProj_dvd _ _).trans ha)

/-- Parts 1 and 2 only, through sylow-r. -/
theorem partsOneTwo :
    Defining F p ∧
    (∀ g : G, g ∈ Subgroup.normalizer (U : Set G) ↔ g.val 1 0 = 0) ∧
    Nat.card (Subgroup.normalizer (U : Set G)) = q*(q-1) ∧
    Nat.card (Sylow p G) = q+1 ∧
    (∀ P : Sylow p G, ∃ g : G, g • unipotentSylow p = P) ∧
    Nat.card Lines = q+1 ∧
    (∃ f : Sylow p G → Lines, Function.Bijective f ∧
      ∀ P, ((f P).submodule : Set (V)) = Fix P.toSubgroup) ∧ OddPart F p :=
  ⟨sylowP p, normalizer p, cardNormalizer p, countP p,
    fun P => MulAction.exists_smul_eq G _ P, lineCount, linesBijective p, sylowR p⟩

-- one-involution: consecutive even numbers, one divisible by four.
theorem lowerBound (a : ℕ) (ha : 1 < a) (ho : a % 2 = 1) :
    3 ≤ (a^2-1).factorization 2 := by
  have ht : 1 < a^2 := by nlinarith
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : a^2-1 ≠ 0)).mp
  rw [show a^2-1 = (a-1)*(a+1) by simpa [mul_comm] using Nat.sq_sub_sq a 1]
  rcases show 4 ∣ a-1 ∨ 4 ∣ a+1 by omega with h | h
  · exact Nat.mul_dvd_mul h (by omega : 2 ∣ a+1)
  · change 2*4 ∣ (a-1)*(a+1)
    exact Nat.mul_dvd_mul (by omega : 2 ∣ a-1) h

theorem oddCard (h : (2 : F) ≠ 0) : q % 2 = 1 := by
  let _ := Fintype.ofFinite F
  have hc : ringChar F ≠ 2 := by
    intro e
    have : CharP F 2 := e ▸ ringChar.charP F
    exact h (by exact_mod_cast CharP.cast_eq_zero F 2)
  simpa [Nat.card_eq_fintype_card] using FiniteField.odd_card_of_char_ne_two hc

-- grp.sylow.maximal-has-full-order: sylowTwoCard uses Sylow.card_eq_multiplicity.
-- grp.actions.cauchy: exists_prime_orderOf_dvd_card'.
theorem oneInvolution (h : (2 : F) ≠ 0) (S : Sylow 2 G) :
    let n := (q^2-1).factorization 2
    3 ≤ n ∧ Nat.card S = 2^n ∧ (-1 : G) ∈ S ∧
    (∀ x : S, orderOf x = 2 ↔ x.val = -1) ∧
    ∃! H : Subgroup S, Nat.card H = 2 := by
  have hn := lowerBound q Finite.one_lt_card (oddCard h)
  have hc := sylowTwoCard h S
  have hd : 2 ∣ Nat.card S := by rw [hc]; exact dvd_pow_self _ (by omega)
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' 2 hd
  have only (y : S) : orderOf y = 2 ↔ y.val = -1 := by
    rw [← Subgroup.orderOf_coe y, InvolutionsAndQuaternionsInSL2.orderTwoOdd h]
  have ex := (only x).mp hx
  refine ⟨hn,hc,ex ▸ x.property,only,Subgroup.zpowers x,(Nat.card_zpowers x).trans hx,?_⟩
  intro H hH
  change Nat.card H = 2 at hH
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' 2 (show 2 ∣ Nat.card H by rw [hH])
  have e : y.val = x := Subtype.ext (((only y.val).mp ((Subgroup.orderOf_coe y).trans hy)).trans ex.symm)
  exact (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (e ▸ y.property))
    (by rw [hH, Nat.card_zpowers, hx])).symm

-- not-cyclic: grp.sylow.containment via IsPGroup.exists_le_sylow and conjugacy.
theorem notCyclic (h : (2 : F) ≠ 0) (S : Sylow 2 G) :
    (∃ (H : Subgroup G) (g : G), Nat.card H = 8 ∧ (∃ u v : H, u*v ≠ v*u) ∧
      H.map (MulAut.conj g⁻¹).toMonoidHom ≤ S.toSubgroup) ∧ ¬ IsCyclic S := by
  obtain ⟨display,existsQ⟩ := InvolutionsAndQuaternionsInSL2.quaternions (F := F)
  obtain ⟨x,y,hxy⟩ := existsQ.1
  obtain ⟨_,_,_,_,_,_,_,H,_,info⟩ := display x y hxy
  obtain ⟨hc,hn,_⟩ := info h
  obtain ⟨P,hP⟩ := (IsPGroup.of_card (show Nat.card H = 2^3 from hc)).exists_le_sylow
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq G S P
  have le : H.map (MulAut.conj g⁻¹).toMonoidHom ≤ S.toSubgroup := by
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨b,hb,rfl⟩ := hP ha
    change g⁻¹ * (g*b*g⁻¹) * (g⁻¹)⁻¹ ∈ S
    simpa [mul_assoc] using hb
  refine ⟨⟨H,g,hc,hn,le⟩,fun cy => ?_⟩
  let e := H.equivMapOfInjective (MulAut.conj g⁻¹).toMonoidHom (MulAut.conj g⁻¹).injective
  have : IsCyclic H := e.isCyclic.mpr (Subgroup.isCyclic_of_le le)
  obtain ⟨u,v,ne⟩ := hn
  exact ne (IsMulCommutative.is_comm.comm u v)

-- quotient: grp.linear.centre-of-gl via memCentreIff (Matrix.SpecialLinearGroup.mem_center_iff).
local notation "Z" => Subgroup.center G

omit [Finite F] in
theorem centre (h : (2 : F) ≠ 0) : (Z : Set G) = {1,-1} ∧ Nat.card Z = 2 := by
  have he : (Z : Set G) = {1,-1} := Set.ext fun x => memCentreIff x
  have hn := (orderOf_eq_prime_iff.mp
    ((InvolutionsAndQuaternionsInSL2.orderTwoOdd h (-1)).mpr rfl)).2
  refine ⟨he,?_⟩
  change Nat.card ↥(Z : Set G) = 2
  rw [he]
  exact Set.ncard_pair hn.symm

-- grp.sylow.sylow-of-quotient: Sylow.mapSurjective and Sylow.mapSurjective_surjective.
theorem quotientTwo (h : (2 : F) ≠ 0) :
    let image := fun S : Sylow 2 G => S.mapSurjective (QuotientGroup.mk'_surjective Z)
    Function.Surjective image ∧ ∀ S : Sylow 2 G, Z ≤ S.toSubgroup ∧
      Nonempty ((S ⧸ (Z).subgroupOf S.toSubgroup) ≃* image S) ∧
      Nat.card (image S) = 2 ^ ((q^2-1).factorization 2 - 1) := by
  refine ⟨Sylow.mapSurjective_surjective _ _, fun S => ?_⟩
  obtain ⟨hn,hc,hm,_⟩ := oneInvolution h S
  have le : Z ≤ S.toSubgroup := by
    intro x hx
    rcases (memCentreIff x).mp hx with rfl | rfl
    · exact S.one_mem
    · exact hm
  let f := (QuotientGroup.mk' Z).comp S.toSubgroup.subtype
  have hk : f.ker = (Z).subgroupOf S.toSubgroup := by
    ext x
    change QuotientGroup.mk' Z x.val = 1 ↔ x.val ∈ Z
    exact QuotientGroup.eq_one_iff _
  have hr : f.range = S.toSubgroup.map (QuotientGroup.mk' Z) := by simp [f, MonoidHom.range_comp]
  let e := (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    ((QuotientGroup.quotientKerEquivRange f).trans (MulEquiv.subgroupCongr hr))
  refine ⟨le,⟨e⟩,?_⟩
  change Nat.card (S.toSubgroup.map (QuotientGroup.mk' Z)) = _
  rw [← Nat.card_congr e.toEquiv]
  have hc' := Subgroup.card_eq_card_quotient_mul_card_subgroup ((Z).subgroupOf S.toSubgroup)
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe le).toEquiv, (centre h).2, hc] at hc'
  apply Nat.mul_right_cancel (by decide : 0 < 2)
  rw [← hc', ← pow_succ, Nat.sub_add_cancel (by omega)]

-- quotient: expand the square in the four odd residue classes modulo eight.
theorem residue (a : ℕ) (ha : 1 < a) (ho : a % 2 = 1) :
    (a^2-1).factorization 2 = 3 ↔ a % 8 = 3 ∨ a % 8 = 5 := by
  have hn := lowerBound a ha ho
  have ht : 1 < a^2 := by nlinarith
  have h4 : 16 ∣ a^2-1 ↔ 4 ≤ (a^2-1).factorization 2 :=
    Nat.prime_two.pow_dvd_iff_le_factorization (k := 4) (by omega)
  obtain ⟨t,ht'⟩ : ∃ t : ℤ, (a : ℤ) = 8*t+1 ∨ (a : ℤ) = 8*t-1 ∨
      (a : ℤ) = 8*t+3 ∨ (a : ℤ) = 8*t-3 := by
    by_cases h : a % 8 ≤ 3
    · exact ⟨(a : ℤ)/8, by omega⟩
    · exact ⟨(a : ℤ)/8+1, by omega⟩
  rcases ht' with e|e|e|e
  · have : ((a^2 : ℕ) : ℤ) = 16*(4*t^2+t)+1 := by push_cast; rw [e]; ring
    omega
  · have : ((a^2 : ℕ) : ℤ) = 16*(4*t^2-t)+1 := by push_cast; rw [e]; ring
    omega
  · have : ((a^2 : ℕ) : ℤ) = 16*(4*t^2+3*t)+9 := by push_cast; rw [e]; ring
    omega
  · have : ((a^2 : ℕ) : ℤ) = 16*(4*t^2-3*t)+9 := by push_cast; rw [e]; ring
    omega

-- quotient: use Lagrange on both inclusions, then the first isomorphism theorem.
theorem quotientOdd (h : (2 : F) ≠ 0) (r : ℕ) [Fact r.Prime] (hr : r ≠ 2) :
    let image := fun P : Sylow r G => P.mapSurjective (QuotientGroup.mk'_surjective Z)
    Function.Surjective image ∧ ∀ P : Sylow r G, P.toSubgroup ⊓ Z = ⊥ ∧
      ∃ e : P ≃* image P, ∀ x : P, (e x).val = QuotientGroup.mk' Z x.val := by
  refine ⟨Sylow.mapSurjective_surjective _ _, fun P => ?_⟩
  have hi : P.toSubgroup ⊓ Z = ⊥ := by
    have d := Subgroup.card_dvd_of_le (show P.toSubgroup ⊓ Z ≤ Z from inf_le_right)
    have b := Subgroup.card_dvd_of_le (show P.toSubgroup ⊓ Z ≤ P.toSubgroup from inf_le_left)
    rw [(centre h).2] at d
    apply Subgroup.card_eq_one.mp
    refine ((Nat.dvd_prime Nat.prime_two).mp d).resolve_right fun he => ?_
    rw [he, P.card_eq_multiplicity] at b
    exact hr (Nat.prime_eq_prime_of_dvd_pow Nat.prime_two Fact.out b).symm
  let f := (QuotientGroup.mk' Z).comp P.toSubgroup.subtype
  have hk : f.ker = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hz : x.val ∈ Z := (QuotientGroup.eq_one_iff _).mp hx
    have he : x.val ∈ P.toSubgroup ⊓ Z := ⟨x.property,hz⟩
    rw [hi, Subgroup.mem_bot] at he
    exact Subgroup.mem_bot.mpr (Subtype.ext he)
  have he : f.range = P.toSubgroup.map (QuotientGroup.mk' Z) := by simp [f, MonoidHom.range_comp]
  let e := (@QuotientGroup.quotientBot ↥P _).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hk.symm).trans
      ((QuotientGroup.quotientKerEquivRange f).trans (MulEquiv.subgroupCongr he)))
  exact ⟨hi,e,fun _ => rfl⟩

open Arche.Lessons.PGroups

-- The only involution determines the subgroup killed by the projection.
private theorem transportCentre (h : (2 : F) ≠ 0) (S : Sylow 2 G)
    {m : ℕ} (hm : 2 ≤ m) (e : S ≃* QuaternionGroup m) :
    Nonempty ((S ⧸ (Z).subgroupOf S.toSubgroup) ≃* QuaternionQuotient.CentralQuotient m) := by
  let f := (QuotientGroup.mk' (Subgroup.center (QuaternionGroup m))).comp e.toMonoidHom
  have sur : Function.Surjective f := (QuotientGroup.mk'_surjective _).comp e.surjective
  have ho : orderOf (QuaternionGroup.a m : QuaternionGroup m) = 2 := by
    rw [← QuaternionGroup.a_one_pow,orderOf_pow_of_dvd (by omega)
      (by rw [QuaternionGroup.orderOf_a_one]; simp),QuaternionGroup.orderOf_a_one,
      Nat.mul_div_cancel _ (by omega)]
  obtain ⟨_,_,_,only,_⟩ := oneInvolution h S
  have pre : (e.symm (QuaternionGroup.a m)).val = -1 :=
    (only _).mp ((e.symm.orderOf_eq _).trans ho)
  have hk : (Z).subgroupOf S.toSubgroup = f.ker := by
    ext x
    change x.val ∈ Z ↔ QuotientGroup.mk (e x) = (1 : QuaternionQuotient.CentralQuotient m)
    rw [memCentreIff,QuotientGroup.eq_one_iff,QuaternionQuotient.memCentre hm]
    constructor
    · rintro (hx|hx)
      · exact .inl ((congrArg e (show x = 1 from Subtype.ext hx)).trans (map_one e))
      · exact .inr ((congrArg e (Subtype.ext (hx.trans pre.symm))).trans (e.apply_symm_apply _))
    · rintro (hx|hx)
      · exact .inl (congrArg Subtype.val (e.injective (hx.trans (map_one e).symm)))
      · exact .inr ((congrArg Subtype.val (e.injective (hx.trans (e.apply_symm_apply _).symm))).trans pre)
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hk).trans
    (QuotientGroup.quotientKerEquivOfSurjective f sur)⟩

/-- Parts 3 and 4. First classify from the unique involution. Then exclude the
cyclic case by the copy of Q₈ and transport the central quotient. -/
theorem twoAndQuotient (h : (2 : F) ≠ 0) :
    let n := (q^2-1).factorization 2
    let image := fun S : Sylow 2 G => S.mapSurjective (QuotientGroup.mk'_surjective Z)
    3 ≤ n ∧ (n = 3 ↔ q % 8 = 3 ∨ q % 8 = 5) ∧
    (Z : Set G) = {1,-1} ∧ Function.Surjective image ∧
    (∀ S : Sylow 2 G, Nat.card S = 2^n ∧ (-1 : G) ∈ S ∧
      (∀ x : S, orderOf x = 2 ↔ x.val = -1) ∧
      Nonempty (S ≃* QuaternionGroup (2^(n-2))) ∧ Z ≤ S.toSubgroup ∧
      Nonempty ((S ⧸ (Z).subgroupOf S.toSubgroup) ≃* image S) ∧
      Nat.card (image S) = 2^(n-1) ∧
      (4 ≤ n → Nonempty (image S ≃* DihedralGroup (2^(n-2)))) ∧
      (n = 3 → Nonempty (image S ≃* Multiplicative (ZMod 2 × ZMod 2)))) ∧
    (∀ r : ℕ, ∀ [Fact r.Prime], r ≠ 2 →
      let proj := fun P : Sylow r G => P.mapSurjective (QuotientGroup.mk'_surjective Z)
      Function.Surjective proj ∧ ∀ P : Sylow r G, P.toSubgroup ⊓ Z = ⊥ ∧
        ∃ e : P ≃* proj P, ∀ x : P, (e x).val = QuotientGroup.mk' Z x.val) := by
  intro n image
  have hn := lowerBound q Finite.one_lt_card (oddCard h)
  refine ⟨hn,residue q Finite.one_lt_card (oddCard h),(centre h).1,(quotientTwo h).1,?_,
    fun r _ hr => quotientOdd h r hr⟩
  intro S
  obtain ⟨_,hc,hm,only,_⟩ := oneInvolution h S
  have dichotomy := UniqueInvolution.classify (IsPGroup.of_card hc)
    (fun a b ha hb => Subtype.ext (((only a).mp ha).trans ((only b).mp hb).symm)) hc hn
  obtain ⟨e⟩ := dichotomy.resolve_left (notCyclic h S).2
  obtain ⟨le,⟨iso⟩,count⟩ := (quotientTwo h).2 S
  have bound : 2 ≤ 2^(n-2) := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ n-2 by change 3 ≤ n at hn; omega)
  obtain ⟨eqv⟩ := transportCentre h S bound e
  let f := iso.symm.trans eqv
  refine ⟨hc,hm,only,⟨e⟩,le,⟨iso⟩,count,fun _ => ⟨f.trans (QuaternionQuotient.quotientEquiv bound)⟩,?_⟩
  intro small
  obtain ⟨k⟩ := QuaternionQuotient.kleinEquiv
  have fe : Nonempty (image S ≃* QuaternionQuotient.CentralQuotient (2^(n-2))) := ⟨f⟩
  rw [small] at fe
  exact ⟨fe.some.trans k⟩

/-- All four parts of grp.linear.sylow-subgroups-of-sl2. -/
theorem sylowSubgroups :
    (Defining F p ∧
    (∀ g : G, g ∈ Subgroup.normalizer (U : Set G) ↔ g.val 1 0 = 0) ∧
    Nat.card (Subgroup.normalizer (U : Set G)) = q*(q-1) ∧
    Nat.card (Sylow p G) = q+1 ∧
    (∀ P : Sylow p G, ∃ g : G, g • unipotentSylow p = P) ∧
    Nat.card Lines = q+1 ∧
    (∃ f : Sylow p G → Lines, Function.Bijective f ∧
      ∀ P, ((f P).submodule : Set (V)) = Fix P.toSubgroup) ∧ OddPart F p) ∧
    ((2 : F) ≠ 0 →
    let n := (q^2-1).factorization 2
    let image := fun S : Sylow 2 G => S.mapSurjective (QuotientGroup.mk'_surjective Z)
    3 ≤ n ∧ (n = 3 ↔ q % 8 = 3 ∨ q % 8 = 5) ∧
    (Z : Set G) = {1,-1} ∧ Function.Surjective image ∧
    (∀ S : Sylow 2 G, Nat.card S = 2^n ∧ (-1 : G) ∈ S ∧
      (∀ x : S, orderOf x = 2 ↔ x.val = -1) ∧
      Nonempty (S ≃* QuaternionGroup (2^(n-2))) ∧ Z ≤ S.toSubgroup ∧
      Nonempty ((S ⧸ (Z).subgroupOf S.toSubgroup) ≃* image S) ∧
      Nat.card (image S) = 2^(n-1) ∧
      (4 ≤ n → Nonempty (image S ≃* DihedralGroup (2^(n-2)))) ∧
      (n = 3 → Nonempty (image S ≃* Multiplicative (ZMod 2 × ZMod 2)))) ∧
    (∀ r : ℕ, ∀ [Fact r.Prime], r ≠ 2 →
      let proj := fun P : Sylow r G => P.mapSurjective (QuotientGroup.mk'_surjective Z)
      Function.Surjective proj ∧ ∀ P : Sylow r G, P.toSubgroup ⊓ Z = ⊥ ∧
        ∃ e : P ≃* proj P, ∀ x : P, (e x).val = QuotientGroup.mk' Z x.val)) :=
  ⟨partsOneTwo p, twoAndQuotient⟩

end
end Arche.Lessons.Linear.SylowOfSL2ByOneInvolution
