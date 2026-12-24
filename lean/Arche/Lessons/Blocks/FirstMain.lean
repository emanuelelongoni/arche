import Arche.Lessons.Blocks.BrauerMap
import Arche.Lessons.Blocks.DefectGroup

namespace Arche.Lessons.Blocks.FirstMain

open MonoidAlgebra Shared BrauerMap DefectGroup
open scoped Pointwise
noncomputable section
attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] {G : Type*} [Group G]

/-- The ring `R = Z(K[C])^N`, as a subring of `K[G]`: the elements supported in `C` and fixed by `N`.
Since `C ≤ N`, they are central in `K[C]`. -/
def R (K : Type*) [Field K] (D : Subgroup G) : Subring K[G] where
  carrier := {a | Supp D a ∧ Fixed (Subgroup.normalizer (D : Set G)) a}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨fun x hx => ?_, ha'.mul hb'⟩
    by_contra n
    refine hx ?_
    rw [coeff_mul_apply_left]
    refine Finset.sum_eq_zero fun g hg => ?_
    have hg := ha g (Finsupp.mem_support_iff.1 hg)
    change a.coeff g * b.coeff (g⁻¹ * x) = 0
    by_contra m
    exact n (by simpa using Subgroup.mul_mem _ hg (hb _ (right_ne_zero_of_mul m)))
  one_mem' := by
    refine ⟨fun x hx => ?_, fun h _ => map_one _⟩
    rw [one_def, coeff_single, Finsupp.single_apply] at hx
    have : x = 1 := by by_contra n; exact hx (by rw [ite_eq_right n])
    rw [this]; exact Subgroup.one_mem _
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨fun x hx => ?_, fun h hh => by rw [map_add, ha' h hh, hb' h hh]⟩
    by_contra n
    have h1 : a.coeff x = 0 := by by_contra m; exact n (ha x m)
    have h2 : b.coeff x = 0 := by by_contra m; exact n (hb x m)
    exact hx (by change a.coeff x + b.coeff x = 0; rw [h1, h2, add_zero])
  zero_mem' := ⟨fun x hx => absurd rfl hx, fun h _ => map_zero _⟩
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨fun x hx => ha x (fun m => hx (by change -a.coeff x = 0; rw [m, neg_zero])),
      fun h hh => by rw [map_neg, ha' h hh]⟩

/-- An element supported in `H` commutes with the elements fixed by `H`. -/
theorem comm_of_fixed {H : Subgroup G} {a b : K[G]} (ha : ∀ x, a.coeff x ≠ 0 → x ∈ H)
    (hb : Fixed H b) : a * b = b * a := by
  have e : a = ∑ x ∈ a.coeff.support, single x (a.coeff x) := (sum_coeff_single a).symm
  rw [e, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h := hb x (ha x (Finsupp.mem_support_iff.1 hx))
  have e' : (single x⁻¹ 1 * single x 1 : K[G]) = 1 := by simp [single_mul_single, one_def]
  have e2 : (single x (a.coeff x) : K[G]) = a.coeff x • single x 1 := by simp
  rw [e2, smul_mul_assoc, mul_smul_comm]
  conv_rhs => rw [← h, cj_apply, mul_assoc _ _ (single x 1), e', mul_one]

instance (D : Subgroup G) : CommRing (R K D) :=
  { (inferInstance : Ring (R K D)) with
    mul_comm := fun a b => Subtype.ext (comm_of_fixed
      (fun x hx => (Subgroup.centralizer_le_normalizer _ (a.2.1 x hx))) b.2.2) }

variable [Finite G]

/-- `e` lies in the ideal `I' = K[C]_D^N` of `R`. -/
def InI' {D : Subgroup G} (e : R K D) : Prop :=
  ∃ a : K[G], Supp D a ∧ Fixed D a ∧ tr D (Subgroup.normalizer (D : Set G)) a = e

/-- `I'` is an ideal of `R`. -/
theorem mul_InI' {D : Subgroup G} {e : R K D} (he : InI' e) (f : R K D) : InI' (f * e) := by
  obtain ⟨a, ha, ha', ea⟩ := he
  refine ⟨f * a, fun x hx => ?_, (f.2.2.mono Subgroup.le_normalizer).mul ha', ?_⟩
  · by_contra n
    refine hx ?_
    rw [coeff_mul_apply_left]
    refine Finset.sum_eq_zero fun g hg => ?_
    have hg := f.2.1 g (Finsupp.mem_support_iff.1 hg)
    change (f : K[G]).coeff g * a.coeff (g⁻¹ * x) = 0
    by_contra m
    exact n (by simpa using Subgroup.mul_mem _ hg (ha _ (right_ne_zero_of_mul m)))
  · rw [← mul_tr Subgroup.le_normalizer f.2.2 ha', ea]; rfl

section Step4
variable (p : ℕ) [Fact p.Prime] [CharP K p] {D : Subgroup G} (hD : IsPGroup p D)

/-- `Br` maps `Z(A)` into `R`, and it is a homomorphism of rings. -/
def φ : Subalgebra.center K K[G] →+* R K D where
  toFun z := ⟨br D (z : K[G]), br_supp D _, br_fixed le_rfl ((fixed_top.2 z.2).mono le_top)⟩
  map_one' := Subtype.ext (br_of_supp (R K D).one_mem.1)
  map_mul' a b := Subtype.ext (br_mul p hD ((fixed_top.2 a.2).mono le_top)
    ((fixed_top.2 b.2).mono le_top))
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- Step 2. `Br` maps `I` into `I'`. -/
theorem φ_mem {z : Subalgebra.center K K[G]} (hz : z ∈ I K D) : InI' (φ p hD z) := by
  obtain ⟨a, ha, ea⟩ := hz
  refine ⟨br D a, br_supp D a, br_fixed Subgroup.le_normalizer ha, ?_⟩
  rw [← br_tr p hD ha, ea]; rfl

/-- Step 2. `Br` maps `I` onto `I'`. -/
theorem φ_onto {e : R K D} (he : InI' e) : ∃ x ∈ I K D, φ p hD x = e := by
  obtain ⟨a, ha, ha', ea⟩ := he
  refine ⟨⟨tr D ⊤ a, fixed_top.1 (tr_fixed ha')⟩, ⟨a, ha', rfl⟩, Subtype.ext ?_⟩
  change br D (tr D ⊤ a) = _
  rw [br_tr p hD ha', br_of_supp ha, ea]

theorem φ_ne_zero {b : Subalgebra.center K K[G]} : φ p hD b ≠ 0 ↔ br D (b : K[G]) ≠ 0 :=
  not_congr Subtype.ext_iff

theorem defect_iff' {b : Subalgebra.center K K[G]} (hb : Primitive b) :
    IsDefect b D ↔ b ∈ I K D ∧ φ p hD b ≠ 0 := by
  rw [φ_ne_zero]; exact defect_iff p hD hb

/-- Step 4. The image of a block with the defect group `D` is primitive in `R`. -/
theorem φ_primitive {b : Subalgebra.center K K[G]} (hb : Primitive b) (h : IsDefect b D) :
    Primitive (φ p hD b) := by
  obtain ⟨hI, h0⟩ := (defect_iff' p hD hb).1 h
  have he : φ p hD b * φ p hD b = φ p hD b := by rw [← map_mul, hb.2.1]
  refine primitive_of_only h0 he fun f hf => ?_
  -- `e f` lies in `eI' = Br(bI)`
  obtain ⟨x, hx, ex⟩ := φ_onto p hD (mul_InI' (φ_mem p hD hI) f)
  have ef : φ p hD b * f = φ p hD (b * x) := by
    rw [map_mul, ex]; linear_combination -f * he
  rcases hb.nilpotent_or_unit x with n | ⟨y, hy⟩
  · left
    have n' : IsNilpotent (φ p hD b * f) := by rw [ef]; exact n.map _
    refine IsIdempotentElem.eq_zero_of_isNilpotent ?_ n'
    change _ * _ * (_ * _) = _
    linear_combination f * f * he + φ p hD b * hf
  · right
    have : φ p hD b = φ p hD y * (φ p hD b * f) := by rw [ef, ← map_mul, hy]
    linear_combination (f - 1) * this + φ p hD y * φ p hD b * hf

/-- Step 4. Different blocks have different images. -/
theorem φ_injective {b c : Subalgebra.center K K[G]} (hb : Primitive b) (hc : Primitive c)
    (h : IsDefect b D) (e : φ p hD b = φ p hD c) : b = c := by
  by_contra n
  have : φ p hD b * φ p hD b = 0 := by
    conv_lhs => rw [e]
    rw [← e, mul_comm]
    conv_lhs => rw [mul_comm]
    nth_rw 2 [e]
    rw [← map_mul, hb.mul_eq_zero hc n, map_zero]
  exact ((defect_iff' p hD hb).1 h).2 (by rw [← this, ← map_mul, hb.2.1])

/-- Step 4. Every primitive idempotent of `R` in `I'` is the image of a block with the defect
group `D`. -/
theorem φ_surjective {e : R K D} (he : Primitive e) (hI : InI' e) :
    ∃ b, Primitive b ∧ IsDefect b D ∧ φ p hD b = e := by
  obtain ⟨s, hs, es⟩ := sum_primitive (R := Subalgebra.center K K[G]) K
  have idem {b : Subalgebra.center K K[G]} (hb : Primitive b) : φ p hD b * φ p hD b = φ p hD b := by
    rw [← map_mul, hb.2.1]
  have : ∃ b ∈ s, e * φ p hD b = e := by
    by_contra hc
    push Not at hc
    apply he.1
    have : e = (s.map fun b => e * φ p hD b).sum := by
      rw [Multiset.sum_map_mul_left, ← map_multiset_sum, es, map_one, mul_one]
    rw [this]
    refine Multiset.sum_eq_zero fun x hx => ?_
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
    exact (he.only (idem (hs b hb))).resolve_right (hc b hb)
  obtain ⟨b, hbs, hb⟩ := this
  have pb := hs b hbs
  obtain ⟨x, hx, ex⟩ := φ_onto p hD hI
  have ebx : φ p hD (b * x) = e := by rw [map_mul, ex, mul_comm, hb]
  have hbI : b ∈ I K D := by
    rcases pb.nilpotent_or_unit x with n | ⟨y, hy⟩
    · exact absurd (ebx ▸ n.map (φ p hD)) he.not_nilpotent
    · rw [← hy]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hx)
  have b0 : φ p hD b ≠ 0 := fun h => he.1 (by rw [← hb, h, mul_zero])
  have hd := (defect_iff' p hD pb).2 ⟨hbI, b0⟩
  refine ⟨b, pb, hd, ?_⟩
  rcases (φ_primitive p hD pb hd).only he.2.1 with h | h
  · exact absurd (by rw [← hb, mul_comm, h]) he.1
  · rw [← h, mul_comm, hb]

/-- The blocks of `G` with the defect group `D`. -/
def BlocksWith (K : Type*) [Field K] (D : Subgroup G) :=
  {b : Subalgebra.center K K[G] // Primitive b ∧ IsDefect b D}

/-- Step 4. `b ↦ Br(b)` is a bijection from the blocks of `G` with the defect group `D` to the
primitive idempotents of `R` in `I'`. -/
theorem bijection : Function.Bijective (fun b : BlocksWith K D =>
    (⟨φ p hD b.1, φ_primitive p hD b.2.1 b.2.2, φ_mem p hD b.2.2.1⟩ :
      {e : R K D // Primitive e ∧ InI' e})) := by
  refine ⟨fun b c h => Subtype.ext (φ_injective p hD b.2.1 c.2.1 b.2.2 (congrArg Subtype.val h)),
    fun e => ?_⟩
  obtain ⟨b, hb, hd, he⟩ := φ_surjective p hD e.2.1 e.2.2
  exact ⟨⟨b, hb, hd⟩, Subtype.ext he⟩

end Step4

/-! ### Step 5: the group `N` in place of `G` -/
section Step5
variable (D : Subgroup G)

local notation "N" => Subgroup.normalizer (D : Set G)
/-- `D` as a subgroup of `N`. -/
abbrev D' : Subgroup N := D.subgroupOf N

/-- The inclusion `K[N] → K[G]`. -/
def ι : K[N] →+* K[G] := mapDomainRingHom K (Subgroup.normalizer (D : Set G)).subtype

omit [Finite G] in
theorem coeff_ι (a : K[N]) (x : N) : (ι D a).coeff x = a.coeff x :=
  Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ x

omit [Finite G] in
theorem coeff_ι_not (a : K[N]) {x : G} (hx : x ∉ N) : (ι D a).coeff x = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨y, rfl⟩; exact hx y.2)

omit [Finite G] in
theorem ι_injective : Function.Injective (ι (K := K) D) := fun a b h => by
  ext x; rw [← coeff_ι, h, coeff_ι]

omit [Finite G] in
theorem ι_cj (n : N) (a : K[N]) : ι D (cj n a) = cj (n : G) (ι D a) := by
  ext x
  rw [coeff_cj]
  by_cases hx : x ∈ N
  · have := coeff_ι D (cj n a) ⟨x, hx⟩
    rw [coeff_cj, ← coeff_ι] at this; exact this
  · rw [coeff_ι_not D _ hx, coeff_ι_not D _ fun h => hx ?_]
    simpa [mul_assoc] using Subgroup.mul_mem _ (Subgroup.mul_mem _ n.2 h) (Subgroup.inv_mem _ n.2)

omit [Finite G] in
/-- The normaliser of `D` in `N` is `N`. -/
theorem normalizer_D' : Subgroup.normalizer (D' D : Set N) = ⊤ := by
  have : (D' D).Normal := Subgroup.normal_in_normalizer
  exact Subgroup.normalizer_eq_top _

omit [Finite G] in
/-- The centraliser of `D` in `N` is `C_G(D)`. -/
theorem mem_centralizer_D' (x : N) : x ∈ Subgroup.centralizer (D' D : Set N) ↔
    (x : G) ∈ Subgroup.centralizer (D : Set G) := by
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  exact ⟨fun h d hd => congrArg Subtype.val (h ⟨d, Subgroup.le_normalizer hd⟩ hd),
    fun h d hd => Subtype.ext (h d hd)⟩

omit [Finite G] in
theorem supp_ι (a : K[N]) : Supp D (ι D a) ↔ Supp (D' D) a := by
  constructor
  · intro h x hx
    exact (mem_centralizer_D' D x).2 (h x (by rw [coeff_ι]; exact hx))
  · intro h x hx
    by_cases hn : x ∈ N
    · exact (mem_centralizer_D' D ⟨x, hn⟩).1 (h _ (by rw [← coeff_ι]; exact hx))
    · exact absurd (coeff_ι_not D a hn) hx

omit [Finite G] in
theorem fixed_ι {H : Subgroup G} (l : H ≤ N) (a : K[N]) :
    Fixed H (ι D a) ↔ Fixed (H.subgroupOf N) a := by
  constructor
  · intro h x hx; exact ι_injective D (by rw [ι_cj]; exact h x hx)
  · intro h x hx; rw [← ι_cj D ⟨x, l hx⟩, h ⟨x, l hx⟩ hx]

omit [Finite G] in
/-- Every element supported in `C` comes from `K[N]`. -/
theorem exists_ι {a : K[G]} (h : Supp D a) : ∃ a', ι D a' = a := by
  refine ⟨ofCoeff (a.coeff.comapDomain Subtype.val Subtype.val_injective.injOn), ?_⟩
  ext x
  by_cases hx : x ∈ N
  · have := coeff_ι (K := K) D (ofCoeff (a.coeff.comapDomain Subtype.val
      Subtype.val_injective.injOn)) ⟨x, hx⟩
    rw [this]; rfl
  · rw [coeff_ι_not D _ hx]
    by_contra m
    exact hx (Subgroup.centralizer_le_normalizer _ (h x (Ne.symm m)))

theorem ι_tr {a : K[N]} (ha : Fixed (D' D) a) : ι D (tr (D' D) ⊤ a) = tr D N (ι D a) := by
  have ha' : Fixed D (ι D a) := (fixed_ι D Subgroup.le_normalizer a).2 ha
  rw [tr, tr, map_sum]
  let f : N ⧸ D' D → G ⧸ D := Quotient.map' Subtype.val fun a b h =>
    QuotientGroup.leftRel_apply.2 (Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 h))
  have hf (n : N) : f n = ((n : G) : G ⧸ D) := rfl
  refine Finset.sum_bij (fun x _ => f x) ?_ ?_ ?_ ?_
  · intro x _
    induction x using QuotientGroup.induction_on with | H n =>
    exact mem_cosets.2 ⟨n, n.2, rfl⟩
  · intro x _ y _ e
    induction x using QuotientGroup.induction_on with | H n =>
    induction y using QuotientGroup.induction_on with | H m =>
    exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (QuotientGroup.eq.1 e))
  · intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_cosets.1 hy
    exact ⟨((⟨n, hn⟩ : N) : N ⧸ D' D), mem_cosets.2 ⟨_, trivial, rfl⟩, rfl⟩
  · intro x _
    induction x using QuotientGroup.induction_on with | H n =>
    rw [cj_out ha, ι_cj, hf, cj_out ha']

/-- The ring `R` is the same for `N` and for `G`. -/
def ringEquiv : R K (D' D) ≃+* R K D :=
  RingEquiv.ofBijective
    ({ toFun := fun a => ⟨ι D a, (supp_ι D _).2 a.2.1, (fixed_ι D le_rfl _).2 (by
          have := a.2.2; rw [normalizer_D'] at this; rwa [Subgroup.subgroupOf_self])⟩
       map_one' := Subtype.ext (map_one _)
       map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
       map_zero' := Subtype.ext (map_zero _)
       map_add' := fun a b => Subtype.ext (map_add _ _ _) } : R K (D' D) →+* R K D)
    ⟨fun a b h => Subtype.ext (ι_injective D (congrArg Subtype.val h)), fun a => by
      obtain ⟨a', h⟩ := exists_ι D a.2.1
      refine ⟨⟨a', (supp_ι D _).1 (h ▸ a.2.1), ?_⟩, Subtype.ext h⟩
      rw [normalizer_D', ← Subgroup.subgroupOf_self]
      exact (fixed_ι D le_rfl _).1 (h ▸ a.2.2)⟩

omit [Finite G] in
theorem coe_ringEquiv (a : R K (D' D)) : (ringEquiv D a : K[G]) = ι D a := rfl

/-- The ideal `I'` is the same for `N` and for `G`. -/
theorem InI'_ringEquiv (a : R K (D' D)) : InI' (ringEquiv D a) ↔ InI' a := by
  constructor
  · rintro ⟨x, hx, hx', ex⟩
    obtain ⟨y, rfl⟩ := exists_ι D hx
    have hy := (fixed_ι D Subgroup.le_normalizer y).1 hx'
    refine ⟨y, (supp_ι D _).1 hx, hy, ι_injective D ?_⟩
    rw [normalizer_D', ι_tr D hy, ex]; rfl
  · rintro ⟨y, hy, hy', ey⟩
    refine ⟨ι D y, (supp_ι D _).2 hy, (fixed_ι D Subgroup.le_normalizer y).2 hy', ?_⟩
    rw [normalizer_D'] at ey
    rw [← ι_tr D hy', ey]; rfl

omit [Finite G] in
theorem primitive_map {A B : Type*} [CommRing A] [CommRing B] (f : A ≃+* B) {e : A}
    (h : Primitive e) : Primitive (f e) := by
  refine primitive_of_only (by simpa using h.1) (by rw [← map_mul, h.2.1]) fun g hg => ?_
  have e' : f (e * f.symm g) = f e * g := by simp
  rcases h.only (f := f.symm g) (by rw [← map_mul, hg]) with h | h
  · left; rw [← e', h, map_zero]
  · right; rw [← e', h]

omit [Finite G] in
theorem primitive_equiv {A B : Type*} [CommRing A] [CommRing B] (f : A ≃+* B) (e : A) :
    Primitive (f e) ↔ Primitive e := by
  exact ⟨fun h => by simpa using primitive_map f.symm h, primitive_map f⟩

/-- Both sets of blocks are mapped bijectively onto the same set of idempotents. -/
def idempotents : {e : R K (D' D) // Primitive e ∧ InI' e} ≃ {e : R K D // Primitive e ∧ InI' e} :=
  (ringEquiv D).toEquiv.subtypeEquiv fun a =>
    and_congr (primitive_equiv (ringEquiv D) a).symm (InI'_ringEquiv D a).symm

end Step5

/-- `Br(a)` as an element of `K[C_G(D)]`. -/
def Br (D : Subgroup G) (a : K[G]) : K[Subgroup.centralizer (D : Set G)] :=
  ofCoeff (a.coeff.comapDomain Subtype.val Subtype.val_injective.injOn)

/-- `Br(a)` for an element `a` of `K[N]`, as an element of the same ring `K[C_G(D)]`. -/
def BrN (D : Subgroup G) (a : K[Subgroup.normalizer (D : Set G)]) :
    K[Subgroup.centralizer (D : Set G)] :=
  ofCoeff (a.coeff.comapDomain (Subgroup.inclusion (Subgroup.centralizer_le_normalizer _))
    (Subgroup.inclusion_injective _).injOn)

omit [Finite G] in
theorem Br_eq_iff (D : Subgroup G) (a : K[G]) (a' : K[Subgroup.normalizer (D : Set G)]) :
    Br D a = BrN D a' ↔ br D a = ι D (br (D' D) a') := by
  constructor
  · intro h
    ext x
    by_cases hx : x ∈ Subgroup.centralizer (D : Set G)
    · have h1 : (Br D a).coeff ⟨x, hx⟩ = (BrN D a').coeff ⟨x, hx⟩ := by rw [h]
      have hn := Subgroup.centralizer_le_normalizer _ hx
      have h2 := coeff_ι D (br (D' D) a') ⟨x, hn⟩
      rw [coeff_br, ite_eq_left ((mem_centralizer_D' D _).2 hx)] at h2
      rw [h2, coeff_br, ite_eq_left hx]
      exact h1
    · have := (supp_ι D _).2 (br_supp (D' D) a')
      rw [coeff_br, ite_eq_right hx]
      by_contra m
      exact hx (this x (Ne.symm m))
  · intro h
    ext x
    have hn := Subgroup.centralizer_le_normalizer _ x.2
    have h2 := coeff_ι D (br (D' D) a') ⟨x, hn⟩
    rw [coeff_br, ite_eq_left ((mem_centralizer_D' D _).2 x.2), ← h, coeff_br, ite_eq_left x.2] at h2
    exact h2

/-- **`grp.modular-representations.first-main-theorem.proof`.** Brauer's first main theorem: a
bijection between the blocks of `G` and the blocks of `N = N_G(D)` with the defect group `D`, in which
`b` corresponds to `b'` exactly if `Br(b) = Br(b')`. -/
theorem firstMain (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [IsAlgClosed K] [CharP K p]
    (G : Type*) [Group G] [Finite G] (D : Subgroup G) (hD : IsPGroup p D) :
    ∃ e : {b : Subalgebra.center K K[G] // Primitive b ∧ IsDefect b D} ≃
        {b' : Subalgebra.center K K[Subgroup.normalizer (D : Set G)] //
          Primitive b' ∧ IsDefect b' (D.subgroupOf (Subgroup.normalizer (D : Set G)))},
      ∀ b b', e b = b' ↔ Br D (b.1 : K[G]) = BrN D (b'.1 : K[Subgroup.normalizer (D : Set G)]) := by
  have hD' : IsPGroup p (D' D) := hD.comap_subtype
  let f := Equiv.ofBijective _ (bijection (K := K) p hD)
  let f' := Equiv.ofBijective _ (bijection (K := K) p hD')
  refine ⟨f.trans ((f'.trans (idempotents D)).symm), fun b b' => ?_⟩
  rw [Br_eq_iff]
  change (f'.trans (idempotents D)).symm (f b) = b' ↔ _
  refine (Equiv.symm_apply_eq _).trans ?_
  rw [Subtype.ext_iff, Subtype.ext_iff]
  rfl

end
end Arche.Lessons.Blocks.FirstMain
