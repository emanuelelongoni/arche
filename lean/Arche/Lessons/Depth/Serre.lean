import Arche.Lessons.Depth.AuslanderBuchsbaum
import Arche.Lessons.Depth.CohenMacaulay
import Arche.Lessons.Depth.Koszul
import TauCeti.RingTheory.RegularLocalRing.Basic

namespace Arche.Lessons.Depth.Serre
open IsLocalRing CategoryTheory RingTheory.Sequence
open Arche.Lessons.Depth.SharedB Arche.Lessons.Depth.Shared Arche.Lessons.Depth.Minimal
open Arche.Lessons.Depth.AuslanderBuchsbaum
universe u

section Quotient
variable {R : Type u} [CommRing R] [IsLocalRing R] {x : R}

lemma local_quotient (hx : x ∈ maximalIdeal R) : IsLocalRing (R ⧸ Ideal.span {x}) := by
  have : Nontrivial (R ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr fun h =>
    (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (h ▸ (Ideal.span_singleton_le_iff_mem _).mpr hx))
  exact .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

/-- `R/xR` in its two forms. -/
def quotEquiv (x : R) : QuotSMulTop x R ≃ₗ[R] R ⧸ Ideal.span {x} :=
  Submodule.quotEquivOfEq _ _ (by
    ext r
    rw [Submodule.mem_smul_pointwise_iff_exists, Ideal.mem_span_singleton]
    exact ⟨fun ⟨c, _, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, trivial, hc.symm⟩⟩)

end Quotient

-- Step 1. Generators `x₁, …, x_d` of the maximal ideal of a regular ring of dimension `d` form a
-- regular sequence, because each quotient is a regular ring and hence a domain.
lemma regular_sequence (n : ℕ) : ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R] (rs : List R),
    rs.length = n → Ideal.ofList rs = maximalIdeal R → ringKrullDim R = n →
    IsWeaklyRegular R rs := by
  induction n with
  | zero =>
    intro R _ _ rs h _ _
    rw [List.length_eq_zero_iff.mp h]; exact .nil R R
  | succ n ih =>
    intro R _ _ rs len gen dim
    obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_length_eq_add_one len
    have hr : r ∈ maximalIdeal R := gen ▸ Ideal.subset_span (by simp)
    have := local_quotient hr
    let q := Ideal.Quotient.mk (Ideal.span {r})
    have gen' : Ideal.ofList (rs.map q) = maximalIdeal (R ⧸ Ideal.span {r}) := by
      rw [← map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective, ← gen,
        Ideal.ofList_cons, Ideal.map_sup, Ideal.map_ofList, Ideal.map_quotient_self, bot_sup_eq]
    have low : ringKrullDim R ≤ ringKrullDim (R ⧸ Ideal.span {r}) + 1 := by
      have := ringKrullDim_le_ringKrullDim_quotient_add_card (R := R) {r}
        (by simpa [ringJacobson_eq_maximalIdeal] using hr)
      rwa [Finset.coe_singleton, Finset.card_singleton, Nat.cast_one] at this
    have up : (maximalIdeal (R ⧸ Ideal.span {r})).spanFinrank ≤ n := by
      classical
      rw [← gen', Ideal.ofList]
      refine (Submodule.spanFinrank_span_le_ncard_of_finite (List.finite_toSet _)).trans ?_
      have : {a | a ∈ rs.map q} = ((rs.map q).toFinset : Set _) := by ext; simp
      rw [this, Set.ncard_coe_finset]
      refine (List.toFinset_card_le _).trans ?_
      simpa using len.le
    have low' : (n : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ Ideal.span {r}) := by
      rw [dim, Nat.cast_succ] at low
      exact ENat.WithBot.add_le_add_one_right_iff.mp low
    have reg : IsRegularLocalRing (R ⧸ Ideal.span {r}) :=
      .of_spanFinrank_maximalIdeal_le _ ((by exact_mod_cast up : _ ≤ (n : WithBot ℕ∞)).trans low')
    have dim' : ringKrullDim (R ⧸ Ideal.span {r}) = n := le_antisymm
      ((ringKrullDim_le_spanFinrank_maximalIdeal _).trans (by exact_mod_cast up)) low'
    have ne : r ≠ 0 := by
      rintro rfl
      rw [ringKrullDim_eq_of_ringEquiv ((Ideal.quotEquivOfEq (by simp)).trans
        (RingEquiv.quotientBot R)), dim] at dim'
      norm_cast at dim'
      omega
    have later := ih _ (rs.map q) (by simpa using len) gen' dim'
    rw [isWeaklyRegular_cons_iff]
    refine ⟨fun a b h => mul_left_cancel₀ ne h, ?_⟩
    rw [(quotEquiv r).isWeaklyRegular_congr]
    exact (isWeaklyRegular_map_algebraMap_iff (R ⧸ Ideal.span {r}) (R ⧸ Ideal.span {r}) rs).mp later

section Koszul
open Arche.Lessons.Depth.Koszul
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {n : ℕ} (x : Fin n → R)

/-- The part `K_p` of the Koszul complex is free on the sets with `p` elements. -/
noncomputable def partEquiv (p : ℕ) : (K p : Submodule R (Chains R n)) ≃ₗ[R]
    ({I : Finset (Fin n) // I.card = p} → R) where
  toFun c I := c.1 I
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun I => if h : I.card = p then f ⟨I, h⟩ else 0, fun I hI => by simp [hI]⟩
  left_inv c := by
    ext I
    by_cases h : I.card = p
    · simp [h]
    · simp [h, c.2 I h]
  right_inv f := by ext ⟨I, h⟩; simp [h]

/-- The boundary `K_{p+1} → K_p`. -/
noncomputable def bd (p : ℕ) : (K (p + 1) : Submodule R (Chains R n)) →ₗ[R]
    (K p : Submodule R (Chains R n)) :=
  (boundary x).restrict fun _ hc => boundary_mem x hc

variable (gen : Ideal.span (Set.range x) = maximalIdeal R)
  (van : ∀ p > 0, Subsingleton (H x R p))

/-- Step 1. The Koszul complex of a regular sequence that generates `𝔪` is a free resolution of
the residue field. -/
noncomputable def koszulRes : Res R (ResidueField R) where
  X p := ModuleCat.of R (K p : Submodule R (Chains R n))
  d p := bd x p
  ε := Algebra.linearMap R (ResidueField R) ∘ₗ LinearMap.proj ∅ ∘ₗ (K 0).subtype
  surj v := by
    obtain ⟨a, rfl⟩ := residue_surjective v
    refine ⟨⟨e ∅ a, e_mem Finset.card_empty a⟩, ?_⟩
    change residue R ((Pi.single ∅ a : Chains R n) ∅) = _
    rw [Pi.single_eq_same]
  exact₀ c := by
    change residue R (c.1 ∅) = 0 ↔ _
    rw [residue_eq_zero_iff, ← gen, Ideal.mem_span_range_iff_exists_fun]
    have one (a : R) (i : Fin n) : boundary x (e {i} a) = e ∅ (a * x i) := by
      rw [boundary_e, Finset.sum_singleton]
      simp [before, Finset.filter_singleton, mul_comm]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨⟨∑ i, e {i} (a i), sum_mem fun i _ => e_mem (Finset.card_singleton i) _⟩, ?_⟩
      apply Subtype.ext
      change boundary x (∑ i, e {i} (a i)) = c.1
      simp only [map_sum, one]
      ext I
      by_cases hI : I = ∅
      · subst hI; simp [e, ha]
      · rw [c.2 I (by simpa using hI)]
        simp [Finset.sum_apply, e, Pi.single_eq_of_ne hI]
    · rintro ⟨b, rfl⟩
      rw [← Ideal.mem_span_range_iff_exists_fun]
      change (boundary x b.1) ∅ ∈ _
      rw [sum_e b.1, map_sum, Finset.sum_apply]
      refine sum_mem fun I _ => ?_
      rw [boundary_e, Finset.sum_apply]
      refine sum_mem fun i _ => ?_
      by_cases h : ∅ = I.erase i
      · rw [h, e, Pi.single_eq_same, smul_eq_mul, mul_right_comm]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      · rw [e, Pi.single_eq_of_ne h]; exact zero_mem _
  exact p c := by
    have z := (vanish_iff x (M := R)).mp (van (p + 1) p.succ_pos)
    constructor
    · intro h
      obtain ⟨b, hb, e⟩ := z ⟨c.2, congrArg Subtype.val h⟩
      exact ⟨⟨b, hb⟩, Subtype.ext e⟩
    · rintro ⟨b, rfl⟩
      exact Subtype.ext (boundary_boundary x b.1)
  proj p := .of_equiv (partEquiv (R := R) (n := n) p).symm

omit [IsNoetherianRing R] in
/-- Step 1. It is minimal, because its matrices have the entries `0` and `± xᵢ`. -/
lemma koszul_minimal : IsMinimal (koszulRes x gen van) where
  free p := .of_equiv (partEquiv (R := R) (n := n) p).symm
  finite p := .equiv (partEquiv (R := R) (n := n) p).symm
  small p := by
    rintro _ ⟨c, rfl⟩
    have hx (i) : x i ∈ maximalIdeal R := gen ▸ Ideal.subset_span ⟨i, rfl⟩
    have key (I : Finset (Fin n)) (hI : I.card = p + 1) (a : R) :
        bd x p ⟨e I a, e_mem hI a⟩ ∈
          maximalIdeal R • (⊤ : Submodule R (K p : Submodule R (Chains R n))) := by
      have : bd x p ⟨e I a, e_mem hI a⟩ = ∑ i : I, ((-1) ^ before I i * x i) •
          (⟨e (I.erase i) a, e_mem (by rw [Finset.card_erase_of_mem i.2, hI]; rfl) a⟩ :
            (K p : Submodule R (Chains R n))) := by
        apply Subtype.ext
        change boundary x (e I a) = _
        rw [boundary_e, ← Finset.sum_coe_sort]
        simp [e_smul]
      rw [this]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem_smul (Ideal.mul_mem_left _ _ (hx i)) trivial
    have : c = ∑ I : {I : Finset (Fin n) // I.card = p + 1},
        (⟨e I.1 (c.1 I), e_mem I.2 _⟩ : (K (p + 1) : Submodule R (Chains R n))) := by
      apply Subtype.ext
      ext J
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      by_cases hJ : J.card = p + 1
      · rw [Finset.sum_eq_single ⟨J, hJ⟩ (fun I _ h => Pi.single_eq_of_ne
          (fun k => h (Subtype.ext k.symm)) _) (by simp)]
        simp [e]
      · rw [c.2 J hJ]
        exact (Finset.sum_eq_zero fun I _ => Pi.single_eq_of_ne
          (fun k => hJ (by rw [k]; exact I.2)) _).symm
    change bd x p c ∈ _
    rw [this, map_sum]
    exact Submodule.sum_mem _ fun I _ => key _ I.2 _

end Koszul

/-- Step 1. `pd k = dim R` for a regular ring. -/
lemma dim_residue (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    pd R (ResidueField R) = ringKrullDim R := by
  obtain ⟨s, card, gen⟩ := 
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal R).fg_of_isNoetherianRing
  have dim := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  let n := s.card
  let rs := s.toList
  have len : rs.length = n := s.length_toList
  have gen' : Ideal.ofList rs = maximalIdeal R := by
    rw [← gen, Ideal.ofList]; congr 1; ext; simp [rs]
  have dim' : ringKrullDim R = n := by rw [← dim, ← card]
  have reg := regular_sequence n R rs len gen' dim'
  let x : Fin n → R := fun i => rs.get (i.cast len.symm)
  have gx : Ideal.span (Set.range x) = maximalIdeal R := by
    rw [← gen', Ideal.ofList]; congr 1; ext a
    simp only [Set.mem_range, x, Set.mem_ofPred, List.mem_iff_get]
    exact ⟨fun ⟨i, h⟩ => ⟨_, h⟩, fun ⟨i, h⟩ => ⟨i.cast len, h⟩⟩
  -- The depth is `n`, so the Koszul complex has homology in the degree `0` only.
  have hk := Koszul.koszul x gx R
  obtain ⟨ts, hts⟩ := Depth.extend (R := R) (M := R) rs
    ⟨reg, fun r hr => gen' ▸ Ideal.subset_span hr⟩
  have d := (Depth.depthTheorem (R := R) (M := R)).2.1 _ hts
  rw [List.length_append, len] at d
  have d' : depth R R = n := by have := hk.1; omega
  have van : ∀ p > 0, Subsingleton (Koszul.H x R p) := fun p hp =>
    hk.2.2 p (by rw [d']; omega)
  have min := koszul_minimal x gx van
  have fin := fun m => (dimensionByTor (koszulRes x gx van) min m).2
  -- `K_n ≠ 0` and `K_{n+1} = 0`.
  have zero : Subsingleton ((koszulRes x gx van).X (n + 1)) :=
    ⟨fun a b => Subtype.ext ((Koszul.high (Nat.lt_succ_self n) a.2).trans
      (Koszul.high (Nat.lt_succ_self n) b.2).symm)⟩
  have ne : ¬ Subsingleton ((koszulRes x gx van).X n) := fun h => by
    have := (partEquiv (R := R) (n := n) n).symm.toEquiv.subsingleton_congr.mpr h
    have : Nonempty {I : Finset (Fin n) // I.card = n} := ⟨⟨Finset.univ, by simp⟩⟩
    exact not_subsingleton ({I : Finset (Fin n) // I.card = n} → R) ‹_›
  rw [dim']
  refine le_antisymm ((fin n).mpr zero) ?_
  rw [projectiveDimension_ge_iff]
  intro h
  rcases Nat.eq_zero_or_pos n with z | z
  · rw [z, hasProjectiveDimensionLT_zero_iff_isZero, ModuleCat.isZero_iff_subsingleton] at h
    exact not_subsingleton (ResidueField R) h
  · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e : (koszulRes x gx van).X n = (koszulRes x gx van).X (m + 1) := congrArg _ hm
    have h' : HasProjectiveDimensionLE (ModuleCat.of R (ResidueField R)) m := by
      rw [HasProjectiveDimensionLE, ← hm]; exact h
    rw [e] at ne
    exact ne ((fin m).mp ((projectiveDimension_le_iff _ _).mpr h'))

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

-- Step 2. A field is the only case with a free residue field.
lemma positive_depth (h : pd R (ResidueField R) ≠ ⊤) (hm : maximalIdeal R ≠ ⊥) :
    depth R R ≠ 0 := fun z => by
  have := (auslanderBuchsbaum (ResidueField R) h).2.2 z
  obtain ⟨a, ha, a0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  let v := Module.Free.chooseBasis R (ResidueField R)
  obtain ⟨i⟩ := v.index_nonempty
  have kill : a • v i = 0 := by
    rw [Algebra.smul_def, ResidueField.algebraMap_eq, (residue_eq_zero_iff a).mpr ha, zero_mul]
  have := congrArg (fun w => v.repr w i) kill
  simp at this
  exact a0 this

omit [IsLocalRing R] [IsNoetherianRing R] in
lemma mem_product {I : Ideal R} {T : Finset (Ideal R)} {w : R} (hw : w ∈ I * ∏ P ∈ T, P) :
    w ∈ I ∧ ∀ P ∈ T, w ∈ P := by
  have both : w ∈ I ⊓ ∏ P ∈ T, P := Ideal.mul_le_inf hw
  refine ⟨both.1, fun P hP => ?_⟩
  have d : P ∣ ∏ Q ∈ T, Q := Finset.dvd_prod_of_mem (fun Q => Q) hP
  exact Ideal.le_of_dvd d both.2

omit [IsNoetherianRing R] in
/-- Step 2. The choice of `x = z + w`: it avoids finitely many prime ideals, none of which
contains `𝔪`. -/
lemma avoid (A : Finset (Ideal R)) (pr : ∀ P ∈ A, P.IsPrime)
    (out : ∀ P ∈ A, ¬ maximalIdeal R ≤ P) {z : R} (hz : z ∈ maximalIdeal R)
    (z2 : z ∉ maximalIdeal R ^ 2) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ ∀ P ∈ A, x ∉ P := by
  classical
  -- The maximal members, with and without `z`.
  obtain ⟨T₁, h₁⟩ : ∃ T : Finset (Ideal R), ∀ P, P ∈ T ↔
      P ∈ A ∧ (∀ Q ∈ A, P ≤ Q → P = Q) ∧ z ∈ P :=
    ⟨A.filter fun P => (∀ Q ∈ A, P ≤ Q → P = Q) ∧ z ∈ P, fun P => Finset.mem_filter⟩
  obtain ⟨T₂, h₂⟩ : ∃ T : Finset (Ideal R), ∀ P, P ∈ T ↔
      P ∈ A ∧ (∀ Q ∈ A, P ≤ Q → P = Q) ∧ z ∉ P :=
    ⟨A.filter fun P => (∀ Q ∈ A, P ≤ Q → P = Q) ∧ z ∉ P, fun P => Finset.mem_filter⟩
  have notJ : ¬ ∃ P ∈ T₁, maximalIdeal R ^ 2 * ∏ P ∈ T₂, P ≤ id P := by
    rintro ⟨P, hP, le⟩
    obtain ⟨PA, max, zP⟩ := (h₁ P).mp hP
    have p := pr P PA
    rcases p.mul_le.mp le with l | l
    · exact out P PA (p.le_of_pow_le l)
    · obtain ⟨Q, hQ, lQ⟩ := (Ideal.IsPrime.prod_le p).mp l
      obtain ⟨QA, maxQ, zQ⟩ := (h₂ Q).mp hQ
      exact zQ (maxQ P PA lQ ▸ zP)
  obtain ⟨w, hw, w1⟩ : ∃ w ∈ maximalIdeal R ^ 2 * ∏ P ∈ T₂, P, ∀ P ∈ T₁, w ∉ P := by
    by_contra! c
    refine notJ ((Ideal.subset_union_prime ⊥ ⊥
      (fun P hP _ _ => pr P ((h₁ P).mp hP).1)).mp fun w hw => ?_)
    obtain ⟨P, hP, h⟩ := c w hw
    exact Set.mem_iUnion₂.mpr ⟨P, hP, h⟩
  obtain ⟨wm, w2⟩ := mem_product hw
  refine ⟨z + w, add_mem hz (Ideal.pow_le_self two_ne_zero wm),
    fun k => z2 ((Ideal.add_mem_iff_left _ wm).mp k), fun P hP xP => ?_⟩
  obtain ⟨Q, le, hQ⟩ := A.exists_le_maximal hP
  have max : ∀ Q' ∈ A, Q ≤ Q' → Q = Q' := fun Q' h' l => le_antisymm l (hQ.2 h' l)
  have xQ : z + w ∈ Q := le xP
  by_cases zQ : z ∈ Q
  · exact w1 Q ((h₁ Q).mpr ⟨hQ.1, max, zQ⟩) ((Ideal.add_mem_iff_right _ zQ).mp xQ)
  · exact zQ ((Ideal.add_mem_iff_left _ (w2 Q ((h₂ Q).mpr ⟨hQ.1, max, zQ⟩))).mp xQ)

/-- Step 2. A regular element in `𝔪` outside `𝔪²`. -/
lemma good_element (h : pd R (ResidueField R) ≠ ⊤) (hm : maximalIdeal R ≠ ⊥) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ IsSMulRegular R x := by
  obtain ⟨y, hy, ry⟩ := Depth.exists_regular (positive_depth h hm)
  obtain ⟨z, hz, z2⟩ : ∃ z ∈ maximalIdeal R, z ∉ maximalIdeal R ^ 2 := by
    by_contra! all
    refine hm (Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal R) _
      (maximalIdeal R).fg_of_isNoetherianRing ?_ (ringJacobson_eq_maximalIdeal R).ge)
    intro z hz
    rw [smul_eq_mul, ← pow_two]; exact all z hz
  have fin := Associated.finite (R := R) (M := R)
  obtain ⟨x, hx, x2, av⟩ := avoid fin.toFinset (fun P hP => ((Set.Finite.mem_toFinset _).mp hP).1)
    (fun P hP le => by
      have : y ∈ {a : R | ¬ IsSMulRegular R a} := by
        rw [Associated.zeroDivisors]
        exact Set.mem_iUnion₂.mpr ⟨P, (Set.Finite.mem_toFinset _).mp hP, le hy⟩
      exact this ry) hz z2
  refine ⟨x, hx, x2, ?_⟩
  by_contra bad
  obtain ⟨P, hP, xP⟩ := Set.mem_iUnion₂.mp (Associated.zeroDivisors.le bad)
  exact av P ((Set.Finite.mem_toFinset _).mpr hP) xP

/-- Step 3. Generators `x, x₂, …, xₙ` of `𝔪` that give a basis of `𝔪/𝔪²`: the ideal
`J = (x₂, …, xₙ)` satisfies `𝔪 = (x) + J` and `x ∉ J`. -/
lemma complement {x : R} (hx : x ∈ maximalIdeal R) (x2 : x ∉ maximalIdeal R ^ 2) :
    ∃ J : Submodule R (maximalIdeal R), R ∙ (⟨x, hx⟩ : maximalIdeal R) ⊔ J = ⊤ ∧
      (⟨x, hx⟩ : maximalIdeal R) ∉ J := by
  let := Ideal.Quotient.field (maximalIdeal R)
  let k := R ⧸ maximalIdeal R
  let M := maximalIdeal R
  let N : Submodule R M := maximalIdeal R • ⊤
  let V := M ⧸ N
  have : Module.Finite k V := .of_restrictScalars_finite R _ _
  let ξ : M := ⟨x, hx⟩
  have ξ0 : N.mkQ ξ ≠ 0 := by
    rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    intro h
    apply x2
    have : M.subtype ξ ∈ N.map M.subtype := ⟨ξ, h, rfl⟩
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, smul_eq_mul,
      ← pow_two] at this
    exact this
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (k ∙ (N.mkQ ξ : V))
  let b := Module.finBasis k W
  choose y hy using fun i => N.mkQ_surjective (b i : V)
  let J := Submodule.span R (Set.range y)
  -- Residues of elements of `J` are in `W`.
  have JW : ∀ m ∈ J, (N.mkQ m : V) ∈ W := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem m hm => obtain ⟨i, rfl⟩ := hm; rw [hy]; exact (b i).2
    | zero => rw [map_zero]; exact zero_mem _
    | add a c _ _ ha hc => rw [map_add]; exact add_mem ha hc
    | smul r a _ ha =>
      rw [map_smul]
      exact W.smul_mem (Ideal.Quotient.mk (maximalIdeal R) r) ha
  refine ⟨J, ?_, fun hJ => ξ0 ?_⟩
  · -- Nakayama's lemma.
    rw [eq_top_iff]
    refine Submodule.le_of_le_smul_of_le_jacobson (I := maximalIdeal R)
      (IsNoetherian.noetherian _) (ringJacobson_eq_maximalIdeal R).ge fun m _ => ?_
    have hv : (N.mkQ m : V) ∈ (k ∙ (N.mkQ ξ : V)) ⊔ W := hW.sup_eq_top ▸ trivial
    obtain ⟨u, hu, w, hw, e⟩ := Submodule.mem_sup.mp hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    choose a ha using fun i => Ideal.Quotient.mk_surjective (b.repr ⟨w, hw⟩ i)
    have ew : N.mkQ (∑ i, a i • y i) = w := by
      have s := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)
      rw [map_sum]
      simp only [map_smul, hy]
      refine Eq.trans ?_ s
      rw [AddSubmonoidClass.coe_finsetSum]
      exact Finset.sum_congr rfl fun i _ => by rw [← ha]; rfl
    have z : N.mkQ (m - (c • ξ + ∑ i, a i • y i)) = 0 := by
      rw [map_sub, map_add, ew, map_smul, ← e]; exact sub_self _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at z
    refine Submodule.mem_sup.mpr ⟨_, Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩) (Submodule.sum_mem _ fun i _ =>
        J.smul_mem (a i) (Submodule.subset_span ⟨i, rfl⟩)), _, z, by abel⟩
  · exact (Submodule.disjoint_def.mp hW.disjoint) _ (Submodule.mem_span_singleton_self _) (JW ξ hJ)

open Pointwise in
/-- Step 3. The residue field is a direct summand of `𝔪/x𝔪` over `R/(x)`: the image of `(x)` is
isomorphic to it, and the image of `J` is a complement. -/
lemma summand {x : R} (hx : x ∈ maximalIdeal R) (x2 : x ∉ maximalIdeal R ^ 2)
    (reg : IsSMulRegular R x) :
    ∃ A B : Submodule (R ⧸ Ideal.span {x}) (Bar x (maximalIdeal R)), IsCompl A B ∧
      ∃ f : (R ⧸ Ideal.span {x}) →ₗ[R ⧸ Ideal.span {x}] A, Function.Surjective f ∧
        ∀ a : R, f (Ideal.Quotient.mk _ a) = 0 ↔ a ∈ maximalIdeal R := by
  obtain ⟨J, sum, notin⟩ := complement hx x2
  let ξ : maximalIdeal R := ⟨x, hx⟩
  let N : Submodule R (maximalIdeal R) := Ideal.span {x} • ⊤
  let q : maximalIdeal R →ₗ[R] Bar x (maximalIdeal R) := N.mkQ
  have memN (m : maximalIdeal R) : q m = 0 ↔ ∃ c : maximalIdeal R, m = x • c := by
    change N.mkQ m = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      show N = x • (⊤ : Submodule R (maximalIdeal R)) from Submodule.ideal_span_singleton_smul x ⊤,
      Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨c, _, h⟩ => ⟨c, h.symm⟩, fun ⟨c, h⟩ => ⟨c, trivial, h.symm⟩⟩
  -- `a x ∈ x𝔪` only for `a ∈ 𝔪`, because `x` is regular.
  have kill (a : R) : q (a • ξ) = 0 ↔ a ∈ maximalIdeal R := by
    rw [memN]
    constructor
    · rintro ⟨c, h⟩
      have h : a * x = x * c := congrArg Subtype.val h
      rw [mul_comm] at h
      rw [reg h]; exact c.2
    · intro ha; exact ⟨⟨a, ha⟩, Subtype.ext (mul_comm a x)⟩
  let S := R ⧸ Ideal.span {x}
  let B : Submodule S (Bar x (maximalIdeal R)) :=
    { carrier := q '' J
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, add_mem ha hb, map_add _ _ _⟩
      zero_mem' := ⟨0, zero_mem _, map_zero _⟩
      smul_mem' := by
        intro s v hv
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
        obtain ⟨a, ha, rfl⟩ := hv
        exact ⟨r • a, J.smul_mem r ha, rfl⟩ }
  have scalar (a : R) : (Ideal.Quotient.mk (Ideal.span {x}) a : S) • q ξ = q (a • ξ) := rfl
  refine ⟨S ∙ q ξ, B, ⟨?_, ?_⟩, LinearMap.toSpanSingleton S _ ⟨q ξ, Submodule.mem_span_singleton_self _⟩,
    ?_, fun a => ?_⟩
  · -- The intersection is zero.
    rw [Submodule.disjoint_def]
    intro v hv hB
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hv
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨b, hb, e⟩ := hB
    rw [scalar] at e ⊢
    rw [kill]
    -- `a x = b + x c`, so `(a - c) x ∈ J`; if `a` is a unit, then `x ∈ J`.
    obtain ⟨c, hc⟩ := (memN (a • ξ - b)).mp (by rw [map_sub, e, sub_self])
    have inJ : (a - c.1) • ξ ∈ J := by
      have : (a - c.1) • ξ = b := by
        have h1 : x • c = c.1 • ξ := Subtype.ext (mul_comm x c.1)
        rw [sub_smul, ← h1, ← hc]; abel
      rw [this]; exact hb
    by_contra ha
    have u : IsUnit (a - c.1) := by
      by_contra nu
      exact ha (by simpa using add_mem ((mem_maximalIdeal _).mpr nu) c.2)
    exact notin ((J.smul_mem_iff_of_isUnit u).mp inJ)
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    obtain ⟨m, rfl⟩ := N.mkQ_surjective v
    obtain ⟨u, hu, b, hb, rfl⟩ := Submodule.mem_sup.mp (sum.ge (trivial : m ∈ ⊤))
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    exact Submodule.mem_sup.mpr ⟨q (a • ξ), Submodule.mem_span_singleton.mpr
      ⟨Ideal.Quotient.mk _ a, rfl⟩, q b, ⟨b, hb, rfl⟩, rfl⟩
  · rintro ⟨v, hv⟩
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact ⟨s, rfl⟩
  · rw [← kill a, ← Submodule.coe_eq_zero]; rfl

/-- Step 4. `k` has finite projective dimension over `R/(x)`: its `Tor` with `k` is a direct
summand of that of `𝔪/x𝔪`. -/
lemma pd_quotient {x : R} (hx : x ∈ maximalIdeal R) (x2 : x ∉ maximalIdeal R ^ 2)
    (reg : IsSMulRegular R x) [IsLocalRing (R ⧸ Ideal.span {x})]
    (h : pd R (ResidueField R) ≠ ⊤) :
    pd (R ⧸ Ideal.span {x}) (ResidueField (R ⧸ Ideal.span {x})) ≠ ⊤ := by
  obtain ⟨n, hn⟩ := (projectiveDimension_ne_top_iff _).mp h
  -- The kernel of `R → k` is `𝔪`.
  have pm : pd R (maximalIdeal R) ≤ n := by
    have s : Function.Surjective (Algebra.linearMap R (ResidueField R)) := residue_surjective
    have := (pd_ker _ s n).mp (((projectiveDimension_le_iff _ _).mpr hn).trans
      (by exact_mod_cast n.le_succ))
    rwa [pd_congr (LinearEquiv.ofEq _ (maximalIdeal R) (by
      ext a; exact residue_eq_zero_iff a))] at this
  have regm : IsSMulRegular (maximalIdeal R) x := fun a b e =>
    Subtype.ext (reg (congrArg Subtype.val e))
  have pb := (dimensionOfQuotient (M := maximalIdeal R) hx reg regm).trans pm
  let S := R ⧸ Ideal.span {x}
  let k := ResidueField S
  obtain ⟨A, B, compl, f, sur, ker⟩ := summand hx x2 reg
  have e : Nonempty (A ≃ₗ[S] k) := by
    have kk : LinearMap.ker f = maximalIdeal S := by
      ext s
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective s
      rw [LinearMap.mem_ker, ker, ← map_maximalIdeal_of_surjective (Ideal.Quotient.mk
        (Ideal.span {x})) Ideal.Quotient.mk_surjective, ← Ideal.mem_comap,
        Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        Ideal.mk_ker, sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hx)]
    exact ⟨(f.quotKerEquivOfSurjective sur).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ kk⟩
  obtain ⟨e⟩ := e
  let r : Retract (ModuleCat.of S k) (ModuleCat.of S (Bar x (maximalIdeal R))) :=
    { i := ModuleCat.ofHom (A.subtype ∘ₗ e.symm.toLinearMap)
      r := ModuleCat.ofHom (e.toLinearMap ∘ₗ A.projectionOnto B compl)
      retract := by
        ext v
        change e (A.projectionOnto B compl (e.symm v : Bar x (maximalIdeal R))) = v
        rw [Submodule.projectionOnto_apply_left, LinearEquiv.apply_symm_apply] }
  have zero := (minimal (R := S) (M := Bar x (maximalIdeal R))).2.1.1 n |>.1.mp pb
  let T := (Tor' (ModuleCat.{u} S) (n + 1)).flip.obj (ModuleCat.of S k)
  have zero' : Subsingleton (tor S (n + 1) k k) := by
    have rT := r.map T
    have inj : Function.Injective rT.i.hom := by
      refine Function.LeftInverse.injective (g := rT.r.hom) fun v => ?_
      exact congrArg (fun φ : T.obj _ ⟶ T.obj _ => φ.hom v) rT.retract
    exact inj.subsingleton (β := tor S (n + 1) (Bar x (maximalIdeal R)) k)
  have := ((minimal (R := S) (M := k)).2.1.1 n).1.mpr zero'
  exact (projectiveDimension_ne_top_iff _).mpr ⟨n, (projectiveDimension_le_iff _ _).mp this⟩

/-- Step 4. A regular element lowers the dimension of the ring by one. -/
lemma dim_quotient {x : R} (hx : x ∈ maximalIdeal R) (reg : IsSMulRegular R x) :
    ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R := by
  have a : Module.annihilator R R = ⊥ := by
    rw [eq_bot_iff]; intro r hr; simpa using Module.mem_annihilator.mp hr 1
  have h := CohenMacaulay.dim_regular (M := R) hx reg
  rw [CohenMacaulay.dim_quot, Shared.dim, a, bot_sup_eq,
    ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)] at h
  exact h

/-- Step 4. `𝔪` has at most one generator more than the maximal ideal of `R/(x)`. -/
lemma generators {x : R} (hx : x ∈ maximalIdeal R) [IsLocalRing (R ⧸ Ideal.span {x})] :
    (maximalIdeal R).spanFinrank ≤ (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 := by
  classical
  obtain ⟨t, card, gen⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (maximalIdeal (R ⧸ Ideal.span {x})).fg_of_isNoetherianRing
  let q := Ideal.Quotient.mk (Ideal.span {x})
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {x}).hasRightInverse
  let s : Finset R := insert x (t.image g)
  have im : q '' (t.image g : Finset R) = t := by
    ext v; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; rw [hg a]; exact ha
    · intro hv; exact ⟨g v, ⟨v, hv, rfl⟩, hg v⟩
  have e : Ideal.span (s : Set R) = maximalIdeal R := by
    rw [Finset.coe_insert, Ideal.span_insert]
    have c : (Ideal.span ((t.image g : Finset R) : Set R)).map q = maximalIdeal _ := by
      rw [Ideal.map_span, im]; exact gen
    have c' := congrArg (Ideal.comap q) c
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, ← map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hx)] at c'
    rw [sup_comm]; exact c'
  rw [← e, ← card]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite s.finite_toSet).trans ?_
  rw [Set.ncard_coe_finset]
  exact (Finset.card_insert_le _ _).trans (by gcongr; exact Finset.card_image_le)

/-- Step 4. If `pd k < ∞`, then `R` is regular, by induction on the dimension. -/
lemma regular_of_pd (n : ℕ) : ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
    ringKrullDim R = n → pd R (ResidueField R) ≠ ⊤ → IsRegularLocalRing R := by
  induction n with
  | zero =>
    intro R _ _ _ dim h
    by_cases hm : maximalIdeal R = ⊥
    · exact .of_spanFinrank_maximalIdeal_le _ (by rw [hm, dim]; simp)
    · -- This case does not occur.
      exfalso
      obtain ⟨x, hx, x2, reg⟩ := good_element h hm
      have := local_quotient hx
      have d := dim_quotient hx reg
      obtain ⟨m, hm⟩ := CohenMacaulay.finiteDim (I := Ideal.span {x})
        (Ideal.Quotient.nontrivial_iff.mp inferInstance)
      rw [hm, dim] at d
      norm_cast at d
  | succ n ih =>
    intro R _ _ _ dim h
    have hm : maximalIdeal R ≠ ⊥ := fun hm => by
      rw [ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.mpr hm)] at dim
      norm_cast at dim
    obtain ⟨x, hx, x2, reg⟩ := good_element h hm
    have := local_quotient hx
    have d := dim_quotient hx reg
    rw [dim, Nat.cast_succ, ENat.WithBot.add_one_cancel] at d
    have r := ih (R ⧸ Ideal.span {x}) d (pd_quotient hx x2 reg h)
    have g := r.spanFinrank_maximalIdeal
    rw [d] at g
    have g' : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank = n := by exact_mod_cast g
    have := generators hx
    exact .of_spanFinrank_maximalIdeal_le _ (by
      rw [dim]; exact_mod_cast (by omega : (maximalIdeal R).spanFinrank ≤ n + 1))

/-- ring.depth.serre.proof: the three conditions are equivalent, and for a regular ring
`pd k = dim R` and `pd M ≤ dim R` for every finitely generated module `M`. -/
theorem serre : List.TFAE [
      IsRegularLocalRing R,
      ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M], pd R M ≠ ⊤,
      pd R (ResidueField R) ≠ ⊤] ∧
    (IsRegularLocalRing R → pd R (ResidueField R) = ringKrullDim R ∧
      ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
        pd R M ≤ ringKrullDim R) := by
  have last (_ : IsRegularLocalRing R) : pd R (ResidueField R) = ringKrullDim R ∧
      ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
        pd R M ≤ ringKrullDim R :=
    ⟨dim_residue R, fun M _ _ _ => dimensionOfResidueField.trans (dim_residue R).le⟩
  obtain ⟨n, hn⟩ := CohenMacaulay.finiteDim (R := R) (I := ⊥) bot_ne_top
  rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)] at hn
  refine ⟨?_, last⟩
  tfae_have 1 → 2 := fun h M _ _ _ t => by
    have := (last h).2 M
    rw [t, hn] at this
    exact absurd this (by rw [not_le]; exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top n))
  tfae_have 2 → 3 := fun h => h _
  tfae_have 3 → 1 := regular_of_pd n R hn
  tfae_finish

end Arche.Lessons.Depth.Serre
