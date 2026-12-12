import Mathlib
import Arche.Lessons.Nilpotent.FittingSolvable
import Arche.Lessons.Cosets.Statements.NormalIntersectionAndProduct

namespace Arche.Lessons.Nilpotent.FittingActions

open Fitting FittingSolvable Subgroup
open scoped commutatorElement Pointwise

variable {G : Type*} [Group G]

attribute [local instance] fittingSubgroup_characteristic

/-- quoted result: grp.homs.outer-automorphism-group. -/
local instance innerNormal : (MulAut.conj (G := G)).range.Normal := by
  constructor
  rintro _ ⟨x, rfl⟩ a
  refine ⟨a x, ?_⟩
  ext y
  simp [MulAut.mul_apply, MulAut.conj_apply]

/-- quoted result: grp.homs.n-over-c with Mathlib's MulAut.conjNormal. -/
private theorem actionKernel (H : Subgroup G) [H.Normal] :
    (MulAut.conjNormal (H := H)).ker = centralizer (H : Set G) := by
  ext g
  rw [MonoidHom.mem_ker, mem_centralizer_iff]
  constructor
  · intro h x hx
    have e := MulAut.conjNormal_apply g (⟨x,hx⟩ : H)
    rw [h] at e
    exact (mul_inv_eq_iff_eq_mul.mp e.symm).symm
  · intro h
    apply MulEquiv.ext
    intro x
    exact Subtype.ext (mul_inv_eq_iff_eq_mul.mpr (h x x.property).symm)

/-- quoted result: grp.homs.first-isomorphism, Mathlib kerLift_injective. -/
private theorem induced {D : Type*} [Group D] (φ : G →* D) (N : Subgroup G) [N.Normal]
    (e : φ.ker = N) :
    ∃ ψ : G ⧸ N →* D, Function.Injective ψ ∧ ∀ g, ψ (QuotientGroup.mk' N g) = φ g := by
  subst N
  exact ⟨QuotientGroup.kerLift φ, QuotientGroup.kerLift_injective φ, fun _ => rfl⟩

/-- quoted result: grp.homs.inner-automorphisms, part 3, in product form. -/
private theorem innerCard [Finite G] :
    Nat.card G = Nat.card (center G) * Nat.card (MulAut.conj (G := G)).range := by
  have k : (MulAut.conj (G := G)).ker = center G := by
    ext x
    rw [MonoidHom.mem_ker, mem_center_iff]
    constructor
    · intro h y
      have e := MulAut.conj_apply x y
      rw [h] at e
      exact (mul_inv_eq_iff_eq_mul.mp e.symm).symm
    · intro h
      exact MulEquiv.ext fun y => mul_inv_eq_iff_eq_mul.mpr (h y).symm
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange
    (MulAut.conj (G := G))).toEquiv, mul_comm, ← k]
  exact card_eq_card_quotient_mul_card_subgroup _

/-- grp.nilpotent.quotient-by-fitting-embeds.proof-conjugation-action-on-f. -/
theorem conjugationActionOnF (G : Type*) [Group G] [Finite G] [Group.IsSolvable G] :
    let F := fittingSubgroup G
    let γ := MulAut.conjNormal (H := F)
    let Inn := (MulAut.conj (G := F)).range
    let δ := (QuotientGroup.mk' Inn).comp γ
    γ.ker = centralizer (F : Set G) ∧ γ.ker = (center F).map F.subtype ∧
    Function.Injective (QuotientGroup.kerLift γ) ∧
    (∀ g, γ g ∈ Inn ↔ g ∈ F) ∧ δ.ker = F ∧
    (∃ ψ : G ⧸ F →* MulAut F ⧸ Inn, Function.Injective ψ ∧
      ∀ g, ψ (QuotientGroup.mk' F g) = δ g) ∧
    Nat.card G ∣ Nat.card (center F) * Nat.card (MulAut F) ∧
    Nat.card (center F) * Nat.card (MulAut F) = Nat.card F * Nat.card (MulAut F ⧸ Inn) ∧
    Nat.card G ≤ Nat.card (center F) * Nat.card (MulAut F) := by
  intro F γ Inn δ
  obtain ⟨hc, hz⟩ := fitting_self_centralising (G := G)
  -- act
  have act : γ.ker = (center F).map F.subtype := (actionKernel F).trans hz
  have embed := QuotientGroup.kerLift_injective γ
  -- inner (core)
  have inner (g : G) : γ g ∈ Inn ↔ g ∈ F := by
    constructor
    · rintro ⟨f, he⟩
      have diff : (f : G)⁻¹ * g ∈ centralizer (F : Set G) := by
        rw [← actionKernel, MonoidHom.mem_ker, map_mul, map_inv, MulAut.conjNormal_val]
        exact inv_mul_eq_one.mpr he
      simpa using F.mul_mem f.property (hc diff)
    · intro hg
      exact ⟨⟨g,hg⟩, (MulAut.conjNormal_val (h := (⟨g,hg⟩ : F))).symm⟩
  have ker : δ.ker = F := by
    ext g
    change γ g ∈ (QuotientGroup.mk' Inn).ker ↔ g ∈ F
    rw [QuotientGroup.ker_mk', inner]
  refine ⟨actionKernel F, act, embed, inner, ker, induced δ F ker, ?_⟩
  -- bound: Lagrange on the embedded quotient, and Mathlib's quotient order formula.
  have dvd : Nat.card (G ⧸ γ.ker) ∣ Nat.card (MulAut F) := by
    rw [Nat.card_congr (MonoidHom.ofInjective embed).toEquiv]
    exact (Cosets.Statements.Lagrange.lagrange _).2.2.2.2.1
  have size : Nat.card γ.ker = Nat.card (center F) := by
    rw [act]
    exact Nat.card_congr ((center F).equivMapOfInjective F.subtype F.subtype_injective).symm.toEquiv
  have d : Nat.card G ∣ Nat.card (center F) * Nat.card (MulAut F) := by
    rw [card_eq_card_quotient_mul_card_subgroup γ.ker, size, mul_comm]
    exact Nat.mul_dvd_mul_left _ dvd
  refine ⟨d, ?_, Nat.le_of_dvd (Nat.mul_pos Nat.card_pos Nat.card_pos) d⟩
  rw [card_eq_card_quotient_mul_card_subgroup Inn, innerCard (G := F)]
  change _ = Nat.card (center F) * Nat.card Inn * _
  ac_rfl


/-- quoted result: grp.nilpotent.wielandt-derived-in-frattini. -/
private theorem derivedInFrattini (F : Type*) [Group F] [Finite F] [Group.IsNilpotent F] :
    commutator F ≤ frattini F := by
  refine le_iInf fun M ↦ le_iInf fun hM ↦ ?_
  let : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hM
  have hprime := (M.isCoatom_iff_index_prime.mp hM)
  rw [Subgroup.index_eq_card] at hprime
  let : Fact (Nat.card (F ⧸ M)).Prime := ⟨hprime⟩
  let : IsCyclic (F ⧸ M) := isCyclic_of_prime_card rfl
  simpa using Group.Abelianization.commutator_le_ker (QuotientGroup.mk' M)

/-- quoted result: grp.nilpotent.frattini-of-normal-subgroup, part 2. -/
private theorem frattiniNormal [Finite G] (F : Subgroup G) [F.Normal] :
    (frattini F).map F.subtype ≤ frattini G := by
  let A := (frattini F).map F.subtype
  let : A.Normal := by dsimp [A]; infer_instance
  have hA : A ≤ frattini G := by
    refine le_iInf fun M ↦ le_iInf fun hM ↦ ?_
    by_contra hle
    have hs : M ⊔ A = ⊤ := hM.2 _
      (lt_of_le_not_ge le_sup_left fun h ↦ hle (le_sup_right.trans h))
    have hsub : M.comap F.subtype ⊔ frattini F = ⊤ := by
      apply top_unique
      intro x _
      have hx : (x : G) ∈ M ⊔ A := by rw [hs]; exact Subgroup.mem_top _
      obtain ⟨m, hm, a, ha, heq⟩ := Subgroup.mem_sup_of_normal_right.mp hx
      obtain ⟨y, hy, rfl⟩ := ha
      have hmF : m ∈ F := by
        change m * (y : G) = (x : G) at heq
        rw [← mul_inv_cancel_right m (y : G), heq]
        exact F.mul_mem x.property (F.inv_mem y.property)
      exact Subgroup.mem_sup_of_normal_right.mpr
        ⟨⟨m, hmF⟩, hm, y, hy, Subtype.ext heq⟩
    have htop := frattini_nongenerating hsub
    apply hle
    rintro a ⟨y, _, rfl⟩
    change y ∈ M.comap F.subtype
    rw [htop]
    exact Subgroup.mem_top _
  exact hA

/-- grp.series.minimal-normal-subgroup. -/
def MinimalNormal (N : Subgroup G) : Prop :=
  N.Normal ∧ N ≠ ⊥ ∧ ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N

/-- grp.series.socle, the join of all minimal normal subgroups. -/
def socle (G : Type*) [Group G] : Subgroup G := sSup {N | MinimalNormal N}

/-- quoted result: grp.series.socle, part 1, via normality of joins. -/
private theorem normalJoin (T : Set (Subgroup G)) (h : ∀ M ∈ T, MinimalNormal M) :
    (sSup T).Normal :=
  (Cosets.Statements.NormalIntersectionAndProduct.normalIntersectionAndProduct
    (ι := Unit)).2.2.2.1 T (fun M hm => (h M hm).1) |>.2.2.1

/-- grp.cosets.dedekind-law in join form for a normal left factor. -/
private theorem splitJoin (L A K : Subgroup G) [A.Normal] (al : A ≤ L)
    (full : A ⊔ K = ⊤) : L = A ⊔ (L ⊓ K) := by
  refine le_antisymm ?_ (sup_le al inf_le_left)
  intro x hx
  have hx' : x ∈ A ⊔ K := full.symm ▸ mem_top _
  obtain ⟨a, ha, k, hk, e⟩ := mem_sup_of_normal_left.mp hx'
  have law := (Cosets.Statements.DedekindLaw.dedekindLaw L A K al).1
  obtain ⟨y, hy, z, hz, eq⟩ := Set.mem_mul.mp
    (law.symm ▸ (show x ∈ _ from And.intro (Set.mem_mul.mpr ⟨a,ha,k,hk,e⟩) hx) :
      x ∈ (A : Set G) * ((K : Set G) ∩ (L : Set G)))
  exact mem_sup_of_normal_left.mpr ⟨y,hy,z,⟨hz.2,hz.1⟩,eq⟩

/-- grp.nilpotent.fitting-of-frattini-free.proof-complement-and-split-into-minimal-normal-subgroups.
K normalises the intersection, and the supplement centralises it. -/
private theorem intersectionNormal (D A K : Subgroup G) [D.Normal] [IsMulCommutative D]
    (ad : A ≤ D) (full : A ⊔ K = ⊤) : (D ⊓ K).Normal := by
  apply normalizer_eq_top_iff.mp
  apply top_unique
  rw [← full]
  refine sup_le ((ad.trans (le_centralizer_iff_isMulCommutative.mpr inferInstance)).trans
    ((centralizer_le (show D ⊓ K ≤ D from inf_le_left)).trans (centralizer_le_normalizer _))) ?_
  intro k hk
  apply mem_normalizer_iff.mpr
  intro x
  simp only [mem_inf]
  exact and_congr (mem_normalizer_iff.mp (D.normalizer_eq_top.symm ▸ mem_top k) x)
    (mem_normalizer_iff.mp (le_normalizer hk) x)

/-- quoted result: grp.nilpotent.abelian-normal-complemented. -/
private theorem complemented [Finite G] (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (avoid : A ⊓ frattini G = ⊥) : ∃ K : Subgroup G, A ⊔ K = ⊤ ∧ A ⊓ K = ⊥ := by
  obtain ⟨K, full, least⟩ := WellFoundedLT.exists_minimal inferInstance
    {K : Subgroup G | A ⊔ K = ⊤} ⟨⊤, sup_top_eq A⟩
  change A ⊔ K = ⊤ at full
  let D := A ⊓ K
  let : D.Normal := intersectionNormal A A K le_rfl full
  have inside : D ≤ frattini G := by
    refine le_iInf fun M => le_iInf fun hm => ?_
    by_contra outside
    have all : D ⊔ M = ⊤ := hm.2 _ (lt_of_le_not_ge le_sup_right
      fun h => outside (le_sup_left.trans h))
    have split := splitJoin K D M inf_le_right all
    have smaller : A ⊔ (K ⊓ M) = ⊤ := by
      calc
        _ = A ⊔ (D ⊔ (K ⊓ M)) := by rw [← sup_assoc, sup_eq_left.mpr (show D ≤ A from inf_le_left)]
        _ = ⊤ := by rw [← split, full]
    have km : K ≤ M := (least smaller inf_le_left).trans inf_le_right
    exact outside (inf_le_right.trans km)
  exact ⟨K, full, bot_unique ((le_inf (show D ≤ A from inf_le_left) inside).trans avoid.le)⟩


/-- quoted result: grp.solvable.minimal-normal-elementary-abelian.
Extend minimalNormalOfSolvable by taking the subgroup killed by p. -/
private theorem elementary [Finite G] [Group.IsSolvable G] (M : Subgroup G)
    (h : MinimalNormal M) : IsMulCommutative M ∧
    ∃ p a : ℕ, p.Prime ∧ Nat.card M = p ^ a ∧ 0 < a ∧ ∀ x ∈ M, x ^ p = (1 : G) := by
  obtain ⟨ab,p,a,hp,size,pos⟩ := minimalNormalOfSolvable M h.1 h.2.1 h.2.2
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := M) p (size.symm ▸ dvd_pow_self p pos.ne')
  let T : Subgroup G :=
    { carrier := {y | y ∈ M ∧ y ^ p = 1}
      one_mem' := ⟨M.one_mem, one_pow _⟩
      mul_mem' := by
        rintro y z ⟨hy,ey⟩ ⟨hz,ez⟩
        have c : Commute y z := mem_centralizer_iff.mp
          (le_centralizer_iff_isMulCommutative.mpr ab hz) y hy
        exact ⟨M.mul_mem hy hz, by rw [c.mul_pow, ey, ez, one_mul]⟩
      inv_mem' := by
        rintro y ⟨hy,ey⟩
        exact ⟨M.inv_mem hy, by rw [inv_pow, ey, inv_one]⟩ }
  have tn : T.Normal := by
    constructor
    rintro y ⟨hy,ey⟩ g
    refine ⟨h.1.conj_mem y hy g, ?_⟩
    change (MulAut.conj g y) ^ p = 1
    rw [← map_pow, ey, map_one]
  have ne : T ≠ ⊥ := by
    intro e
    have mem : (x : G) ∈ T := ⟨x.property, by rw [← hx]; exact congrArg M.subtype (pow_orderOf_eq_one x)⟩
    rw [e, mem_bot] at mem
    rw [show x = 1 from Subtype.ext mem, orderOf_one] at hx
    exact hp.ne_one hx.symm
  have eq := (h.2.2 T tn (fun _ hy => hy.1)).resolve_left ne
  exact ⟨ab,p,a,hp,size,pos,fun y hy => (show y ∈ T from eq.symm ▸ hy).2⟩

/-- quoted result: grp.series.socle, part 2. A minimal generating subfamily
is independent since each member meets the join of the others normally. -/
private theorem socleFactors [Finite G] :
    ∃ T : Set (Subgroup G), (∀ M ∈ T, MinimalNormal M) ∧
      iSupIndep (fun M : T => M.val) ∧ (⨆ M : T, M.val) = socle G := by
  let U := {M : Subgroup G | MinimalNormal M}
  obtain ⟨T, ⟨sub,gen⟩, least⟩ := WellFoundedLT.exists_minimal inferInstance
    {T : Set (Subgroup G) | T ⊆ U ∧ sSup T = socle G} ⟨U, Set.Subset.rfl, rfl⟩
  refine ⟨T, fun _ h => sub h, iSupIndep_def.mpr ?_, ((sSup_eq_iSup' T).symm.trans gen)⟩
  intro i
  let R := T \ {i.val}
  have rt : R ⊆ T := Set.sdiff_subset
  have nr := normalJoin R (fun _ h => sub (rt h))
  have mi : MinimalNormal i.val := sub i.property
  have dis : Disjoint i.val (sSup R) := by
    rw [disjoint_iff]
    refine (mi.2.2 _ (by have := mi.1; infer_instance) inf_le_left).resolve_right ?_
    intro eq
    have le : i.val ≤ sSup R := inf_eq_left.mp eq
    have rg : sSup R = socle G := by
      rw [← gen]
      refine le_antisymm (sSup_le_sSup rt) (sSup_le fun M hm => ?_)
      by_cases e : M = i.val
      · exact e.symm ▸ le
      exact le_sSup (show M ∈ R from ⟨hm,e⟩)
    exact (least ⟨rt.trans sub,rg⟩ rt i.property).2 rfl
  exact dis.mono_right (iSup_le fun j => iSup_le fun ne =>
    le_sSup (show j.val ∈ R from ⟨j.property, fun e => ne (Subtype.ext e)⟩))


/-- grp.nilpotent.fitting-of-frattini-free.proof-complement-and-split-into-minimal-normal-subgroups.
The index set T is finite since G is finite. Independence and generation by
normal factors express the internal direct product, including the empty one. -/
theorem complementAndSplitIntoMinimalNormalSubgroups (G : Type*) [Group G] [Finite G]
    (hPhi : frattini G = ⊥) :
    let F := fittingSubgroup G
    IsMulCommutative F ∧ (Group.IsSolvable G →
      F = socle G ∧
      (∃ T : Set (Subgroup G), T.Finite ∧ iSupIndep (fun M : T => M.val) ∧
        (⨆ M : T, M.val) = F ∧ ∀ M ∈ T, MinimalNormal M ∧ IsMulCommutative M ∧
          ∃ p a : ℕ, p.Prime ∧ Nat.card M = p ^ a ∧ 0 < a ∧ ∀ x ∈ M, x ^ p = (1 : G)) ∧
      (∃ K : Subgroup G, F ⊔ K = ⊤ ∧ F ⊓ K = ⊥) ∧
      centralizer (F : Set G) = F ∧
      ∃ ψ : G ⧸ F →* MulAut F, Function.Injective ψ ∧
        ∀ g, ψ (QuotientGroup.mk' F g) = MulAut.conjNormal g) := by
  intro F
  -- abelian: Mathlib commutator_eq_bot_iff, grp.solvable.abelian-quotient-criterion.
  have abelian : IsMulCommutative F := by
    let : Group.IsNilpotent F := fittingSubgroup_isNilpotent
    apply (commutator_eq_bot_iff F).mp
    apply bot_unique
    intro x hx
    have mem : (x : G) ∈ frattini G :=
      frattiniNormal F ⟨x, derivedInFrattini F hx, rfl⟩
    rw [hPhi, mem_bot] at mem
    exact Subtype.ext mem
  refine ⟨abelian, fun solv => ?_⟩
  let S := socle G
  -- socle-inside
  have inside : S ≤ F := by
    refine sSup_le fun M (h : MinimalNormal M) => ?_
    have := (minimalNormalOfSolvable M h.1 h.2.1 h.2.2).1
    exact le_fittingSubgroup M h.1 inferInstance
  have sn : S.Normal := normalJoin _ (fun _ h => h)
  have sa : IsMulCommutative S := le_centralizer_iff_isMulCommutative.mp
    (inside.trans ((le_centralizer_iff_isMulCommutative.mpr abelian).trans (centralizer_le inside)))
  -- complement
  obtain ⟨K,full,dis⟩ := complemented S (by rw [hPhi, inf_bot_eq])
  -- nothing-left (core)
  have nothing : F ⊓ K = ⊥ := by
    have normal := intersectionNormal F S K inside full
    by_contra ne
    obtain ⟨M,le,hn,hne,hmin⟩ := minimalNormalBelow _ normal ne
    have ms : M ≤ S := le_sSup (show MinimalNormal M from ⟨hn,hne,hmin⟩)
    exact hne (bot_unique ((le_inf ms (le.trans inf_le_right)).trans dis.le))
  -- dedekind
  have eq : F = S := by
    calc
      F = S ⊔ (F ⊓ K) := splitJoin F S K inside full
      _ = S := by rw [nothing, sup_bot_eq]
  obtain ⟨T,mins,ind,gen⟩ := socleFactors (G := G)
  refine ⟨eq, ⟨T, Set.toFinite _, ind, gen.trans eq.symm,
    fun M h => ⟨mins M h, elementary M (mins M h)⟩⟩,
    ⟨K, by rw [eq, full], nothing⟩, ?_⟩
  -- faithful
  have central : centralizer (F : Set G) = F :=
    le_antisymm fitting_self_centralising.1 (le_centralizer_iff_isMulCommutative.mpr abelian)
  exact ⟨central, induced _ F ((actionKernel F).trans central)⟩


/-- grp.series.chief-series. No intermediate normal subgroup between K and H. -/
def ChiefFactor (H K : Subgroup G) : Prop :=
  H.Normal ∧ K.Normal ∧ K < H ∧
    ∀ L : Subgroup G, L.Normal → K ≤ L → L ≤ H → L = K ∨ L = H

/-- grp.series.chief-series. The n adjacent strict drops of a Fin (n+1)
chain from the top to the bottom are chief factors. -/
structure ChiefSeries (G : Type*) [Group G] where
  n : ℕ
  term : Fin (n + 1) → Subgroup G
  first : term 0 = ⊤
  last : term (Fin.last n) = ⊥
  step : ∀ i : Fin n, ChiefFactor (term i.castSucc) (term i.succ)

/-- grp.series.centraliser-of-a-chief-factor. The preimage of the centralizer
in the quotient, with the commutator membership test below. -/
def factorCentralizer (H K : Subgroup G) (hn : K.Normal) : Subgroup G :=
  (centralizer (H.map (QuotientGroup.mk' K) : Set (G ⧸ K))).comap (QuotientGroup.mk' K)

/-- grp.series.centraliser-of-a-chief-factor. Here ⁅g,h⁆ = g h g⁻¹ h⁻¹. -/
theorem memFactor (H K : Subgroup G) (hn : K.Normal) (g : G) :
    g ∈ factorCentralizer H K hn ↔ ∀ h ∈ H, ⁅g,h⁆ ∈ K := by
  let π := QuotientGroup.mk' K
  have test (h : G) : ⁅g,h⁆ ∈ K ↔ π h * π g = π g * π h := by
    have testKer : ⁅g,h⁆ ∈ K ↔ π ⁅g,h⁆ = 1 := QuotientGroup.eq_one_iff _ |>.symm
    rw [testKer, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm,
      eq_comm]
  simp only [test, factorCentralizer, mem_comap, mem_centralizer_iff]
  constructor
  · exact fun h x hx => h _ ⟨x,hx,rfl⟩
  · rintro h _ ⟨x,hx,rfl⟩
    exact h x hx

/-- quoted result: grp.series.minimal-normal-subgroups-commute, part 1. -/
private theorem insideOrApart (N F : Subgroup G) (m : MinimalNormal N) [F.Normal] :
    (N ⊓ F = ⊥ ∧ F ≤ centralizer (N : Set G)) ∨ N ≤ F := by
  have := m.1
  rcases m.2.2 (N ⊓ F) inferInstance inf_le_left with e | e
  · exact Or.inl ⟨e, le_centralizer_iff.mp
      (commutator_eq_bot_iff_le_centralizer.mp
        (commutator_eq_bot_of_disjoint (disjoint_iff.mpr e)))⟩
  exact Or.inr (inf_eq_left.mp e)

/-- grp.nilpotent.fitting-centralises-chief-factors.proof-meet-the-centre-of-f,
part 1, also applied in G/K. -/
private theorem minimalCase [Finite G] (N : Subgroup G) (m : MinimalNormal N) :
    let F := fittingSubgroup G
    F ≤ centralizer (N : Set G) ∧ (N ⊓ F = ⊥ ∨ N ≤ (center F).map F.subtype) := by
  intro F
  have := m.1
  -- inside-or-apart
  rcases insideOrApart N F m with ⟨dis,c⟩ | hNF
  · exact ⟨c, Or.inl dis⟩
  -- centre (core): Mathlib inf_center_ne_bot_of_normal, centerCharacteristic
  -- and normal_of_characteristic_of_normal.
  let : Group.IsNilpotent F := fittingSubgroup_isNilpotent
  let L := N.subgroupOf F
  have hmap : L.map F.subtype = N := map_subgroupOf_eq_of_le hNF
  have hL : L ≠ ⊥ := by
    intro e
    rw [e, Subgroup.map_bot] at hmap
    exact m.2.1 hmap.symm
  have : L.Normal := normal_subgroupOf
  have meet := Group.IsNilpotent.inf_center_ne_bot_of_normal hL
  let Z := (center F).map F.subtype
  let : Z.Normal := by unfold Z; infer_instance
  have ne : N ⊓ Z ≠ ⊥ := by
    intro e
    apply meet
    apply map_subtype_inj.mp
    rw [Subgroup.map_inf _ _ _ F.subtype_injective, hmap, Subgroup.map_bot]
    exact e
  have nz : N ≤ Z := inf_eq_left.mp
    ((m.2.2 _ inferInstance inf_le_left).resolve_left ne)
  refine ⟨le_centralizer_iff.mp (nz.trans ?_), Or.inr nz⟩
  unfold Z
  rw [← centralizer_inf_eq_center_map]
  exact inf_le_left

/-- quoted result: grp.series.chief-iff-minimal-normal-factors, forward direction. -/
private theorem chiefMinimal (H K : Subgroup G) (c : ChiefFactor H K) :
    let := c.2.1
    MinimalNormal (H.map (QuotientGroup.mk' K)) := by
  let := c.2.1
  let π := QuotientGroup.mk' K
  have sur := QuotientGroup.mk'_surjective K
  have ker : π.ker = K := QuotientGroup.ker_mk' K
  have back : (H.map π).comap π = H := comap_map_eq_self (ker.le.trans c.2.2.1.le)
  refine ⟨c.1.map π sur, ?_, fun L ln le => ?_⟩
  · rw [ne_eq, Subgroup.map_eq_bot_iff, ker]
    exact c.2.2.1.not_ge
  have low : K ≤ L.comap π := by
    apply ker.ge.trans
    exact comap_mono (show (⊥ : Subgroup (G ⧸ K)) ≤ L from bot_le)
  have high := (comap_mono (f := π) le).trans back.le
  have e : (L.comap π).map π = L := map_comap_eq_self_of_surjective sur L
  rcases c.2.2.2 _ (ln.comap π) low high with h | h
  · left
    rw [← e,h,Subgroup.map_eq_bot_iff,ker]
  · right
    rw [← e,h]

/-- grp.nilpotent.fitting-centralises-chief-factors.proof-meet-the-centre-of-f,
quotient. Mathlib Normal.map and Group.nilpotent_of_surjective. -/
private theorem quotientCase [Finite G] (H K : Subgroup G) (c : ChiefFactor H K) :
    fittingSubgroup G ≤ factorCentralizer H K c.2.1 := by
  let := c.2.1
  let F := fittingSubgroup G
  let : Group.IsNilpotent F := fittingSubgroup_isNilpotent
  let π := QuotientGroup.mk' K
  have normal := Normal.map (show F.Normal from inferInstance) π (QuotientGroup.mk'_surjective K)
  have nil : Group.IsNilpotent (F.map π) :=
    Group.nilpotent_of_surjective _ (MonoidHom.subgroupMap_surjective π F)
  have le := le_fittingSubgroup _ normal nil
  have central := (minimalCase _ (chiefMinimal H K c)).1
  intro f hf
  apply (memFactor H K c.2.1 f).mpr
  intro h hh
  have commute : π h * π f = π f * π h :=
    mem_centralizer_iff.mp (central (le ⟨f,hf,rfl⟩)) _ ⟨h,hh,rfl⟩
  apply (QuotientGroup.eq_one_iff _).mp
  change π ⁅f,h⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, commute]

/-- quoted result: grp.series.chief-factor-centraliser-properties, part 1.
Mathlib normal_centralizer in G/K, pulled back by Normal.comap. -/
private theorem factorNormal (H K : Subgroup G) (c : ChiefFactor H K) :
    (factorCentralizer H K c.2.1).Normal := by
  let := c.2.1
  have := c.1.map (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
  unfold factorCentralizer
  infer_instance

/-- grp.nilpotent.fitting-centralises-chief-factors, intersection for one series. -/
def intersection (s : ChiefSeries G) : Subgroup G :=
  ⨅ i : Fin s.n, factorCentralizer (s.term i.castSucc) (s.term i.succ) (s.step i).2.1

/-- grp.nilpotent.fitting-centralises-chief-factors.proof-meet-the-centre-of-f,
central-series. Compare the lower central series with I ∩ Gᵢ. -/
private theorem seriesBound (s : ChiefSeries G) : intersection s ≤ fittingSubgroup G := by
  let I := intersection s
  have normal : I.Normal :=
    (Cosets.Statements.NormalIntersectionAndProduct.normalIntersectionAndProduct).1
      _ (fun i : Fin s.n => factorNormal _ _ (s.step i))
  let J (i : Fin (s.n + 1)) := I ⊓ s.term i
  have drop (i : Fin s.n) : ⁅J i.castSucc, I⁆ ≤ J i.succ := by
    -- Mathlib commutator_comm swaps the generators by inversion.
    rw [commutator_comm]
    apply commutator_le.mpr
    intro y hy x hx
    have mem := (mem_iInf.mp (show y ∈ intersection s from hy)) i
    exact ⟨I.mul_mem (I.mul_mem (I.mul_mem hy hx.1) (I.inv_mem hy)) (I.inv_mem hx.1),
      (memFactor _ _ (s.step i).2.1 y).mp mem x hx.2⟩
  have bound (k : ℕ) (hk : k ≤ s.n) : I.lowerCentralSeries k ≤ J ⟨k,Nat.lt_succ_of_le hk⟩ := by
    induction k with
    | zero =>
      change I.lowerCentralSeries 0 ≤ I ⊓ s.term 0
      rw [lowerCentralSeries_zero, s.first, inf_top_eq]
    | succ k ih =>
      rw [lowerCentralSeries_succ]
      exact (commutator_mono (ih (Nat.le_of_succ_le hk)) le_rfl).trans (drop ⟨k,hk⟩)
  have last : I.lowerCentralSeries s.n ≤ I ⊓ s.term (Fin.last s.n) := bound s.n le_rfl
  rw [s.last, inf_bot_eq] at last
  exact le_fittingSubgroup I normal (isNilpotent_of_lowerCentralSeries_eq_bot (bot_unique last))

/-- quoted result: grp.series.chief-series-exists, part 2. Descend from H
through maximal proper G-normal subgroups, ending at the trivial group. -/
private theorem chainFrom [Finite G] (H : Subgroup G) (hn : H.Normal) :
    ∃ (n : ℕ) (t : Fin (n+1) → Subgroup G), t 0 = H ∧ t (Fin.last n) = ⊥ ∧
      ∀ i : Fin n, ChiefFactor (t i.castSucc) (t i.succ) := by
  by_cases e : H = ⊥
  · exact ⟨0,fun _ => H,rfl,e,fun i => Fin.elim0 i⟩
  obtain ⟨K, ⟨kn,lt⟩,maximal⟩ := WellFoundedGT.exists_maximal inferInstance
    {K : Subgroup G | K.Normal ∧ K < H} ⟨⊥,inferInstance,bot_lt_iff_ne_bot.mpr e⟩
  have chief : ChiefFactor H K := by
    refine ⟨hn,kn,lt,fun L ln kl lh => ?_⟩
    rcases lh.eq_or_lt with he | hl
    · exact Or.inr he
    exact Or.inl (le_antisymm (maximal ⟨ln,hl⟩ kl) kl)
  obtain ⟨n,t,start,finish,steps⟩ := chainFrom K kn
  refine ⟨n+1, Fin.cons H t, Fin.cons_zero .., ?_, ?_⟩
  · simpa only [Fin.cons_last] using finish
  intro i
  cases i using Fin.cases with
  | zero => simpa [start] using chief
  | succ i => simpa only [← Fin.succ_castSucc, Fin.cons_succ] using steps i
termination_by Nat.card H
decreasing_by exact Subgroup.card_lt_of_lt lt

/-- quoted result: grp.series.chief-series-exists applied to G itself. -/
private theorem existsSeries (G : Type*) [Group G] [Finite G] : Nonempty (ChiefSeries G) := by
  obtain ⟨n,t,a,b,c⟩ := chainFrom (⊤ : Subgroup G) inferInstance
  exact ⟨⟨n,t,a,b,c⟩⟩


/-- grp.nilpotent.fitting-centralises-chief-factors.proof-meet-the-centre-of-f.
The two intersections include the empty family for the trivial group. -/
theorem meetTheCentreOfF (G : Type*) [Group G] [Finite G] :
    let F := fittingSubgroup G
    (∀ N : Subgroup G, MinimalNormal N →
      F ≤ centralizer (N : Set G) ∧ (N ⊓ F = ⊥ ∨ N ≤ (center F).map F.subtype)) ∧
    (∀ H K : Subgroup G, ∀ c : ChiefFactor H K, F ≤ factorCentralizer H K c.2.1) ∧
    (∀ s : ChiefSeries G, F = intersection s) ∧
    F = ⨅ (H : Subgroup G) (K : Subgroup G) (c : ChiefFactor H K), factorCentralizer H K c.2.1 := by
  intro F
  -- inside-or-apart, centre (core): minimalCase contains both steps.
  have first := minimalCase (G := G)
  -- quotient: apply the same minimalCase in G/K.
  have second := quotientCase (G := G)
  -- central-series
  have upper := seriesBound (G := G)
  -- equality
  have eq (s : ChiefSeries G) : F = intersection s :=
    le_antisymm (le_iInf fun i => second _ _ (s.step i)) (upper s)
  refine ⟨first, second, eq, le_antisymm
    (le_iInf fun H => le_iInf fun K => le_iInf fun c => second H K c) ?_⟩
  obtain ⟨s⟩ := existsSeries G
  apply le_trans _ (eq s).ge
  exact le_iInf fun i => iInf_le_of_le (s.term i.castSucc)
    (iInf_le_of_le (s.term i.succ) (iInf_le _ (s.step i)))

end Arche.Lessons.Nilpotent.FittingActions
