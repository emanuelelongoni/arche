import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import TauCeti.GroupTheory.NormalSubgroup.MinimalNormal
import Arche.Lessons.GroupSeries.ChiefFactorCentralisers
import Arche.Lessons.GroupSeries.SimplePowers
import Arche.Lessons.Solvable.AbelianMinimalNormal

/-!
# The structure of chief factors

A finite chief factor is elementary abelian or a product of isomorphic non-abelian simple groups that
`G` permutes transitively. In a finite group a chief series refines to a composition series, and the
simple groups in its factors, counted with multiplicity, are the composition factors.
-/

namespace Arche.Lessons.GroupSeries.ChiefFactorStructure

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.ChiefByFactors Arche.Lessons.GroupSeries.ChiefFactorCentralisers
open Arche.Lessons.GroupSeries.SimplePowers

universe u v

variable {G : Type u} [Group G]

/-- Case (A) for `H / K`, with `k` factors: it is an elementary abelian `p`-group of order `p ^ k`;
written additively it is a vector space `V` over the field with `p` elements, of dimension `k`, on
which `G` acts by (invertible) linear maps, and the only invariant subspaces are `0` and `V`. -/
def CaseA (H K : Subgroup G) [H.Normal] [K.Normal] (k : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (∀ x y : Factor H K, x * y = y * x) ∧ (∀ x : Factor H K, x ^ p = 1) ∧
    Nat.card (Factor H K) = p ^ k ∧
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module (ZMod p) V)
      (e : Multiplicative V ≃* Factor H K) (ρ : Representation (ZMod p) G V),
      Module.finrank (ZMod p) V = k ∧
      (∀ g v, e (.ofAdd (ρ g v)) = action H K g (e (.ofAdd v))) ∧
      ∀ U : Submodule (ZMod p) V, (∀ g, ∀ v ∈ U, ρ g v ∈ U) → U = ⊥ ∨ U = ⊤

/-- Case (B) for `H / K`, with `k` factors: it is not abelian, and it is the internal direct product
of non-abelian simple subgroups `T₁, …, T_k`, isomorphic to one another. These are all the minimal
normal subgroups of `H / K`, and the action of `G` permutes them transitively. -/
def CaseB (H K : Subgroup G) [H.Normal] [K.Normal] (k : ℕ) : Prop :=
  (¬ ∀ x y : Factor H K, x * y = y * x) ∧ ∃ T : Fin k → Subgroup (Factor H K),
    IsInternalProduct T ∧ (∀ i, IsSimpleGroup (T i) ∧ ¬ ∀ x y : T i, x * y = y * x) ∧
    (∀ i j, Nonempty (T i ≃* T j)) ∧ (∀ M, MinimalNormal M ↔ ∃ i, M = T i) ∧
    (∀ g i, ∃ j, (T i).map (action H K g).toMonoidHom = T j) ∧
    ∀ i j, ∃ g, (T i).map (action H K g).toMonoidHom = T j

/-- `H / K` is the internal direct product of the `k ≥ 1` subgroups `T₁, …, T_k`, all isomorphic to
the simple group `R`. -/
structure IsDecomposition (H K : Subgroup G) [K.Normal] (k : ℕ) (R : Type v) [Group R]
    (T : Fin k → Subgroup (Factor H K)) : Prop where
  one_le : 1 ≤ k
  simple : IsSimpleGroup R
  product : IsInternalProduct T
  iso : ∀ i, Nonempty (T i ≃* R)

section PartOne

variable {H K : Subgroup G} [H.Normal] [K.Normal]

/-- An action by additive maps on a vector space over the field with `p` elements is linear. -/
def linearAction (p : ℕ) {V : Type v} [AddCommGroup V] [Module (ZMod p) V] (θ : G → V →+ V)
    (h1 : ∀ x, θ 1 x = x) (hm : ∀ g g' x, θ (g * g') x = θ g (θ g' x)) :
    Representation (ZMod p) G V where
  toFun g := (θ g).toZModLinearMap p
  map_one' := LinearMap.ext h1
  map_mul' g g' := LinearMap.ext (hm g g')

theorem linearAction_apply {p : ℕ} {V : Type v} [AddCommGroup V] [Module (ZMod p) V]
    {θ : G → V →+ V} {h1 : ∀ x, θ 1 x = x} {hm : ∀ g g' x, θ (g * g') x = θ g (θ g' x)} (g : G)
    (x : V) : linearAction p θ h1 hm g x = θ g x := rfl

/-- A basis identifies a finite vector space over the field with `p` elements with a product of groups
of order `p`. -/
noncomputable def vectorIso (p : ℕ) [Fact p.Prime] (V : Type v) [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] :
    Multiplicative V ≃* (Fin (Module.finrank (ZMod p) V) → Multiplicative (ZMod p)) :=
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  (AddEquiv.toMultiplicative (Module.finBasis (ZMod p) V).equivFun.toAddEquiv).trans
    (MulEquiv.piMultiplicative _)

/-- Case (A): the theorem on abelian minimal normal subgroups, applied to `H / K ≤ G / K`. -/
theorem caseA (hc : IsChiefFactor H K) [Finite (Factor H K)]
    (hab : ∀ x y : Factor H K, x * y = y * x) : ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧ CaseA H K k ∧
      Nonempty (Factor H K ≃* (Fin k → Multiplicative (ZMod p))) := by
  let E := toQuotient H K
  have hfin : Finite (inQuotient H K) := Finite.of_equiv _ E.toEquiv
  obtain ⟨p, hp, hpow, -, -, -⟩ :=
    Arche.Lessons.Solvable.AbelianMinimalNormal.elementary_by_torsion _
      ((chiefFactor_iff hc.1 hc.2.2.1).1 hc) (fun a ha b hb => by
        obtain ⟨x, hx⟩ := E.surjective ⟨a, ha⟩
        obtain ⟨y, hy⟩ := E.surjective ⟨b, hb⟩
        have := congrArg (fun z => (E z : G ⧸ K)) (hab x y)
        simpa [hx, hy] using this) hfin
  have hpow' (x : Factor H K) : x ^ p = 1 := E.injective (Subtype.ext (by
    rw [map_pow, map_one]; exact hpow _ (E x).2))
  have : Fact p.Prime := ⟨hp⟩
  let _ : CommGroup (Factor H K) := { mul_comm := hab }
  let V := Additive (Factor H K)
  let _ : Module (ZMod p) V := AddCommGroup.zmodModule fun x => congrArg Additive.ofMul (hpow' x.toMul)
  have : Finite V := inferInstanceAs (Finite (Factor H K))
  let e : Multiplicative V ≃* Factor H K := MulEquiv.multiplicativeAdditive _
  let θ (g : G) : V →+ V := MonoidHom.toAdditive (action H K g).toMonoidHom
  let ρ : Representation (ZMod p) G V := linearAction p θ
    (fun x => by
      change Additive.ofMul (action H K 1 x.toMul) = x
      rw [map_one]; rfl)
    fun g g' x => by
      change Additive.ofMul (action H K (g * g') x.toMul) =
        Additive.ofMul (action H K g (action H K g' x.toMul))
      rw [map_mul]; rfl
  have hcard : Nat.card (Factor H K) = p ^ Module.finrank (ZMod p) V :=
    Arche.Lessons.Solvable.AbelianMinimalNormal.card_eq_pow_dim (p := p) V
  have hk : 1 ≤ Module.finrank (ZMod p) V := by
    have := nontrivial_factor hc
    have h1 := Finite.one_lt_card (α := Factor H K)
    by_contra h
    rw [hcard, show Module.finrank (ZMod p) V = 0 by omega] at h1
    exact lt_irrefl _ h1
  refine ⟨_, p, hk, hp, ⟨p, hp, hab, hpow', hcard, V, inferInstance, inferInstance, e, ρ, rfl,
    fun g v => rfl, fun U hU => ?_⟩, ⟨?_⟩⟩
  · let U' : Subgroup (Factor H K) := AddSubgroup.toSubgroup' U.toAddSubgroup
    rcases eq_bot_or_top_of_invariant hc U' fun g x hx =>
        hU g (Additive.ofMul x) hx with h | h
    · left
      refine (Submodule.eq_bot_iff U).2 fun x hx => ?_
      have : x.toMul ∈ U' := hx
      rw [h] at this
      exact congrArg Additive.ofMul (Subgroup.mem_bot (G := Factor H K) |>.1 this)
    · right
      refine (Submodule.eq_top_iff' (p := U)).2 fun x => ?_
      have : x.toMul ∈ U' := h ▸ Subgroup.mem_top _
      exact this
  · exact e.symm.trans (vectorIso p V)

/-- Case (B): the structure of a finite minimal normal subgroup, applied to `H / K ≤ G / K`, gives an
isomorphism with `S × ⋯ × S`; the coordinate subgroups are the minimal normal subgroups, and the
product of one orbit is everything. -/
theorem caseB (hc : IsChiefFactor H K) [Finite (Factor H K)]
    (hab : ¬ ∀ x y : Factor H K, x * y = y * x) : ∃ k, 1 ≤ k ∧ CaseB H K k ∧
      ∃ (S : Type u) (_ : Group S), IsSimpleGroup S ∧ Nonempty (Factor H K ≃* (Fin k → S)) := by
  have hz : Subgroup.center (Factor H K) = ⊥ := (center_eq_bot_or_top hc).resolve_right fun h =>
    hab fun x y => (Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top x) y).symm
  have hm := (chiefFactor_iff hc.1 hc.2.2.1).1 hc
  have hm' : (inQuotient H K).IsMinimalNormal := ⟨hm.1, hm.2.1, fun M h hn => hm.2.2 M hn h⟩
  have hfin : Finite (inQuotient H K) := Finite.of_equiv _ (toQuotient H K).toEquiv
  obtain ⟨S, -, hS, k, ⟨e₀⟩⟩ := hm'.exists_mulEquiv_pi
  let e := (toQuotient H K).trans e₀
  obtain ⟨T, hT, hiso⟩ := exists_internal e
  have := nontrivial_factor hc
  have hk : 1 ≤ k := by
    by_contra h
    obtain rfl : k = 0 := by omega
    exact not_subsingleton _ e.toEquiv.subsingleton
  have hn := hT.normal
  have hs (i : Fin k) : IsSimpleGroup (T i) := by
    obtain ⟨f⟩ := hiso i
    have := f.toEquiv.nontrivial
    exact IsSimpleGroup.isSimpleGroup_of_surjective f.symm.toMonoidHom f.symm.surjective
  have hmin (i : Fin k) : (T i).IsMinimalNormal := Subgroup.isMinimalNormal_of_isSimpleGroup _
  -- a minimal normal subgroup different from all `T_i` commutes with all of them
  have hall (M : Subgroup (Factor H K)) (hM : M.IsMinimalNormal) : ∃ i, M = T i := by
    by_contra! hne
    refine hM.ne_bot ((Subgroup.eq_bot_iff_forall M).2 fun x hx => ?_)
    have hle : ⨆ i, T i ≤ Subgroup.centralizer {x} := iSup_le fun i y hy =>
      Subgroup.mem_centralizer_singleton_iff.2 (hM.commute_of_ne (hmin i) (hne i) hx hy).symm.eq
    rw [hT.generate] at hle
    have : x ∈ Subgroup.center (Factor H K) := Subgroup.mem_center_iff.2 fun y =>
      Subgroup.mem_centralizer_singleton_iff.1 (hle (Subgroup.mem_top y))
    rwa [hz, Subgroup.mem_bot] at this
  have hperm (g : G) (i : Fin k) : ∃ j, (T i).map (action H K g).toMonoidHom = T j :=
    hall _ ((hmin i).map_mulEquiv (action H K g))
  refine ⟨k, hk, ⟨hab, T, hT, fun i => ⟨hs i, fun hc' => hab fun x y => ?_⟩, fun i j => ?_,
    fun M => ⟨fun h => hall M ⟨h.1, h.2.1, fun L h1 h2 => h.2.2 L h2 h1⟩, ?_⟩, hperm, fun i j => ?_⟩,
    S, inferInstance, hS, ⟨e⟩⟩
  · obtain ⟨f⟩ := hiso i
    refine e.injective ?_
    rw [map_mul, map_mul]
    funext l
    apply f.symm.injective
    change f.symm (e x l * e y l) = f.symm (e y l * e x l)
    rw [map_mul, map_mul, hc']
  · obtain ⟨f⟩ := hiso i
    obtain ⟨f'⟩ := hiso j
    exact ⟨f.trans f'.symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨(hmin i).1, (hmin i).2.1, fun L h1 h2 => (hmin i).2.2 L h2 h1⟩
  · -- otherwise the product of the orbit of `T_i` misses `T_j`
    by_contra! hne
    let O : Subgroup (Factor H K) := ⨆ g : G, (T i).map (action H K g).toMonoidHom
    have hO : ∀ g, ∀ x ∈ O, action H K g x ∈ O := by
      intro g
      change O ≤ O.comap (action H K g).toMonoidHom
      refine iSup_le fun g' => ?_
      rintro _ ⟨x, hx, rfl⟩
      refine Subgroup.mem_iSup_of_mem (g * g') ⟨x, hx, ?_⟩
      change action H K (g * g') x = action H K g (action H K g' x)
      rw [map_mul]; rfl
    have hTO : T i ≤ O := le_iSup_of_le 1 fun x hx => ⟨x, hx, by
      change action H K 1 x = x
      rw [map_one]; rfl⟩
    have hle : O ≤ ⨆ l, ⨆ _ : l ≠ j, T l := iSup_le fun g => by
      obtain ⟨l, hl⟩ := hperm g i
      rw [hl]
      exact le_iSup₂_of_le l (fun h => hne g (h ▸ hl)) le_rfl
    rcases eq_bot_or_top_of_invariant hc O hO with h | h
    · exact (hmin i).ne_bot (le_bot_iff.1 (h ▸ hTO))
    · rw [h] at hle
      exact (hmin j).ne_bot ((iSupIndep_def.1 hT.indep j).eq_bot_of_le (le_top.trans hle))

/-- Part 1. -/
theorem part_one (hc : IsChiefFactor H K) [Finite (Factor H K)] :
    ∃ k, 1 ≤ k ∧ ((CaseA H K k ∧ ∀ l, ¬ CaseB H K l) ∨ (CaseB H K k ∧ ∀ l, ¬ CaseA H K l)) ∧
      ∃ (S : Type u) (_ : Group S), IsSimpleGroup S ∧ Nonempty (Factor H K ≃* (Fin k → S)) := by
  by_cases hab : ∀ x y : Factor H K, x * y = y * x
  · obtain ⟨k, p, hk, hp, hA, ⟨e⟩⟩ := caseA hc hab
    have : Fact p.Prime := ⟨hp⟩
    have hs : IsSimpleGroup (Multiplicative (ZMod p)) :=
      Group.is_simple_iff_prime_card.2 (by simpa using hp)
    let f : Multiplicative (ZMod p) ≃* ULift.{u} (Multiplicative (ZMod p)) := MulEquiv.ulift.symm
    exact ⟨k, hk, Or.inl ⟨hA, fun _ h => h.1 hab⟩, ULift (Multiplicative (ZMod p)), inferInstance,
      IsSimpleGroup.isSimpleGroup_of_surjective f.toMonoidHom f.surjective,
      ⟨e.trans (MulEquiv.piCongrRight fun _ => f)⟩⟩
  · obtain ⟨k, hk, hB, hS⟩ := caseB hc hab
    exact ⟨k, hk, Or.inr ⟨hB, fun _ ⟨_, _, h, _⟩ => hab h⟩, hS⟩

/-- The decomposition that part 2 starts from. -/
theorem exists_decomposition (hc : IsChiefFactor H K) [Finite (Factor H K)] :
    ∃ (k : ℕ) (R : Type u) (_ : Group R) (T : Fin k → Subgroup (Factor H K)),
      IsDecomposition H K k R T := by
  obtain ⟨k, hk, -, S, _, hS, ⟨e⟩⟩ := part_one hc
  obtain ⟨T, hT, h⟩ := exists_internal e
  exact ⟨k, S, inferInstance, T, hk, hS, hT, h⟩

end PartOne

section PartTwo

/-- The subgroups `X_j` with `X_j / K = P_{k-j}`, from `H` down to `K`. -/
theorem exists_lifted_chain {H K : Subgroup G} [K.Normal] (hKH : K ≤ H) {k : ℕ}
    {R : Type v} [Group R] {T : Fin k → Subgroup (Factor H K)} (h : IsDecomposition H K k R T) :
    ∃ X : ℕ → Subgroup G, X 0 = H ∧ X k = K ∧ ∀ j < k, X (j + 1) ≤ X j ∧
      FactorLike (X j) (X (j + 1)) R := by
  let q := QuotientGroup.mk' (K.subgroupOf H)
  refine ⟨fun j => ((partialProduct T (k - j)).comap q).map H.subtype, ?_, ?_, fun j hj => ⟨?_, ?_⟩⟩
  · dsimp only
    rw [Nat.sub_zero, partialProduct_last h.product, Subgroup.comap_top, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
  · dsimp only
    rw [Nat.sub_self, partialProduct_zero, MonoidHom.comap_bot, QuotientGroup.ker_mk',
      Subgroup.subgroupOf_map_subtype, inf_eq_left.2 hKH]
  · exact Subgroup.map_mono (Subgroup.comap_mono (partialProduct_mono (by omega)))
  · have h1 := partialProduct_factor h.product h.iso (j := k - (j + 1)) (by omega)
    rw [show k - (j + 1) + 1 = k - j by omega] at h1
    have h2 := factorIso_comap (f := q) (H' := partialProduct T (k - j))
      (K' := partialProduct T (k - (j + 1)))
      (by rw [MonoidHom.range_eq_top.2 (QuotientGroup.mk'_surjective _)]; exact le_top) h1.1
    exact factorLike_of_iso (factorIso_trans
      (factorIso_symm (factorIso_map_injective H.subtype_injective h2.1)) h2) h1

variable (S : Series G) (k : Fin S.length → ℕ) (R : Fin S.length → Type v) [∀ i, Group (R i)]

/-- `C` is a composition series that refines `S`: the term `S_i` is the term of `C` at the place
`p i`, and between `S_i` and `S_{i+1}` there are `k_i` factors, all isomorphic to `R_i`. -/
def IsBlockRefinement (C : Series G) (p : Fin (S.length + 1) → Fin (C.length + 1)) : Prop :=
  C.IsComposition ∧ StrictMono p ∧ p 0 = 0 ∧ p (Fin.last _) = Fin.last _ ∧
    (∀ i, S.term i = C.term (p i)) ∧
    ∀ i : Fin S.length, (p i.succ : ℕ) = p i.castSucc + k i ∧
      ∀ m : Fin C.length, p i.castSucc ≤ m.castSucc → m.castSucc < p i.succ →
        FactorLike (C.term m.castSucc) (C.term m.succ) (R i)

variable {S k R}

theorem exists_blockRefinement [∀ i, (S.term i).Normal] (hk : ∀ i, 1 ≤ k i)
    (hs : ∀ i, IsSimpleGroup (R i))
    (h : ∀ i, ∃ X : ℕ → Subgroup G, X 0 = S.term i.castSucc ∧ X (k i) = S.term i.succ ∧
      ∀ j < k i, X (j + 1) ≤ X j ∧ FactorLike (X j) (X (j + 1)) (R i)) :
    ∃ C p, IsBlockRefinement S k R C p := by
  choose X h0 h1 hX using h
  let k' (i : ℕ) : ℕ := if hi : i < S.length then k ⟨i, hi⟩ else 1
  let X' (i : ℕ) : ℕ → Subgroup G := if hi : i < S.length then X ⟨i, hi⟩ else fun _ => ⊥
  have ek (i : Fin S.length) : k' i = k i := dite_eq_left i.2
  have eX (i : Fin S.length) : X' i = X i := dite_eq_left i.2
  obtain ⟨g, hg, hg'⟩ := exists_glued k' (tm S) X' S.length
    (fun i hi => by rw [eX ⟨i, hi⟩, h0, term_castSucc])
    (fun i hi => by rw [eX ⟨i, hi⟩, ek ⟨i, hi⟩, h1, term_succ])
  have hstep (i : Fin S.length) (j : ℕ) (hj : j < k i) :
      g (offset k' i + j + 1) ≤ g (offset k' i + j) ∧
        FactorLike (g (offset k' i + j)) (g (offset k' i + j + 1)) (R i) := by
    have a := hg' i i.2 j (by rw [ek]; omega)
    have b := hg' i i.2 (j + 1) (by rw [ek]; omega)
    rw [← add_assoc] at b
    rw [a, b, eX]
    exact hX i j hj
  let n := offset k' S.length
  have hblock : ∀ m < n, ∃ i : Fin S.length, ∃ j < k i, m = offset k' i + j := fun m hm => by
    obtain ⟨i, hi, j, hj, e⟩ := exists_block k' _ m hm
    exact ⟨⟨i, hi⟩, j, ek ⟨i, hi⟩ ▸ hj, e⟩
  let C : Series G := mkSeries n g ((hg 0 (Nat.zero_le _)).trans (tm_zero S))
    ((hg _ le_rfl).trans (tm_length S)) fun m hm => by
      obtain ⟨i, j, hj, rfl⟩ := hblock m hm
      exact (hstep i j hj).1
  have hpos (i : ℕ) : 1 ≤ k' i := by
    change 1 ≤ dite _ _ _
    split_ifs
    exacts [hk _, le_rfl]
  have hmono : StrictMono (offset k') := strictMono_nat_of_lt_succ fun i => by
    rw [offset_succ]; have := hpos i; omega
  refine ⟨C, fun i => ⟨offset k' i, Nat.lt_succ_of_le (offset_mono k' (Nat.le_of_lt_succ i.2))⟩,
    fun m => ?_, fun a b hab => hmono hab, Fin.ext rfl, Fin.ext rfl, fun i => ?_, fun i => ⟨?_, ?_⟩⟩
  · obtain ⟨i, j, hj, e⟩ := hblock m m.2
    have := hs i
    have h2 := factorLike_simple (hstep i j hj).2
    rw [← e] at h2
    exact h2
  · exact (tm_val S i).symm.trans (hg i (Nat.le_of_lt_succ i.2)).symm
  · change offset k' (i + 1) = offset k' i + k i
    rw [offset_succ, ek]
  · intro m hm hm'
    have h3 : offset k' i ≤ m := hm
    have h4 : (m : ℕ) < offset k' (i + 1) := hm'
    rw [offset_succ, ek] at h4
    have h5 := (hstep i (m - offset k' i) (by omega)).2
    rw [show offset k' i + (m - offset k' i) = m by omega] at h5
    exact h5

/-- The place of the `j`-th factor of the block `i`. -/
def place {C : Series G} {p : Fin (S.length + 1) → Fin (C.length + 1)}
    (h : IsBlockRefinement S k R C p) (x : Σ i, Fin (k i)) : Fin C.length :=
  ⟨p x.1.castSucc + x.2, by
    have h1 := (h.2.2.2.2.2 x.1).1
    have h2 := (p x.1.succ).2
    have h3 := x.2.2
    omega⟩

theorem place_bijective {C : Series G} {p : Fin (S.length + 1) → Fin (C.length + 1)}
    (h : IsBlockRefinement S k R C p) : Function.Bijective (place h) := by
  have hb := fun i => (h.2.2.2.2.2 i).1
  constructor
  · rintro ⟨i, j⟩ ⟨i', j'⟩ e
    have e : (p i.castSucc + j : ℕ) = p i'.castSucc + j' := congrArg Fin.val e
    have key : ∀ (a b : Fin S.length) (l : Fin (k a)) (l' : Fin (k b)), a < b →
        (p a.castSucc + l : ℕ) ≠ p b.castSucc + l' := fun a b l l' hab => by
      have h1 : (p a.succ : ℕ) ≤ p b.castSucc := h.2.1.monotone (Fin.succ_le_castSucc_iff.2 hab)
      have := hb a
      have := l.2
      omega
    rcases lt_trichotomy i i' with hi | rfl | hi
    · exact absurd e (key _ _ _ _ hi)
    · obtain rfl : j = j' := Fin.ext (by omega)
      rfl
    · exact absurd e.symm (key _ _ _ _ hi)
  · intro m
    have key : ∀ i : Fin (S.length + 1), (m : ℕ) < p i → ∃ x, place h x = m := by
      intro i
      induction i using Fin.induction with
      | zero => intro hi; rw [h.2.2.1] at hi; exact absurd hi (Nat.not_lt_zero _)
      | succ i ih =>
        intro hi
        rcases lt_or_ge (m : ℕ) (p i.castSucc) with h1 | h1
        · exact ih h1
        · have := hb i
          exact ⟨⟨i, m - p i.castSucc, by omega⟩, Fin.ext (Nat.add_sub_cancel' h1)⟩
    refine key (Fin.last _) ?_
    rw [h.2.2.2.1]; exact m.2

/-- Part 3, for the whole group: by the theorem of Jordan and Hölder the factors of any composition
series are those of the series just built. -/
theorem composition_factors {C : Series G} {p : Fin (S.length + 1) → Fin (C.length + 1)}
    (h : IsBlockRefinement S k R C p) (hk : ∀ i, 1 ≤ k i) {D : Series G} (hD : D.IsComposition) :
    D.length = ∑ i, k i ∧ S.length ≤ D.length ∧ ∃ σ : (Σ i, Fin (k i)) ≃ Fin D.length,
      ∀ x, FactorLike (D.term (σ x).castSucc) (D.term (σ x).succ) (R x.1) := by
  obtain ⟨τ, hτ⟩ := jordan_holder h.1 hD
  let σ := (Equiv.ofBijective _ (place_bijective h)).trans τ
  have hl : D.length = ∑ i, k i := by
    have := Fintype.card_congr σ
    rw [Fintype.card_sigma] at this
    simpa using this.symm
  refine ⟨hl, ?_, σ, fun x => ?_⟩
  · rw [hl]
    calc S.length = ∑ _i : Fin S.length, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hk i
  · refine factorLike_of_iso (factorIso_symm (hτ (place h x))) ((h.2.2.2.2.2 x.1).2 _ ?_ ?_)
    · exact Nat.le_add_right _ _
    · have := (h.2.2.2.2.2 x.1).1
      have := x.2.2
      change (p x.1.castSucc + x.2 : ℕ) < p x.1.succ
      omega

end PartTwo

/-- grp.series.chief-factor-structure.proof-minimal-normal-subgroup-of-a-quotient -/
theorem chief_factor_structure (G : Type u) [Group G] :
    -- Part 1
    (∀ (H K : Subgroup G) [H.Normal] [K.Normal], IsChiefFactor H K → Finite (Factor H K) →
      ∃ k, 1 ≤ k ∧ ((CaseA H K k ∧ ∀ l, ¬ CaseB H K l) ∨ (CaseB H K k ∧ ∀ l, ¬ CaseA H K l)) ∧
        ∃ (S : Type u) (_ : Group S), IsSimpleGroup S ∧ Nonempty (Factor H K ≃* (Fin k → S))) ∧
    (Finite G → ∀ (S : Series G) [∀ i, (S.term i).Normal], S.IsChief →
      -- Part 2: the factors can be decomposed
      (∀ i : Fin S.length, ∃ (k : ℕ) (R : Type u) (_ : Group R)
        (T : Fin k → Subgroup (Factor (S.term i.castSucc) (S.term i.succ))),
        IsDecomposition _ _ k R T) ∧
      -- for any decompositions of the factors
      ∀ (k : Fin S.length → ℕ) (R : Fin S.length → Type u) [∀ i, Group (R i)]
        (T : ∀ i, Fin (k i) → Subgroup (Factor (S.term i.castSucc) (S.term i.succ))),
        (∀ i, IsDecomposition _ _ (k i) (R i) (T i)) →
        -- Part 2: the refinement
        (∃ C p, IsBlockRefinement S k R C p) ∧
        -- Part 3: the composition factors of `G`
        (∀ D : Series G, D.IsComposition → D.length = ∑ i, k i ∧ S.length ≤ D.length ∧
          ∃ σ : (Σ i, Fin (k i)) ≃ Fin D.length,
            ∀ x, FactorLike (D.term (σ x).castSucc) (D.term (σ x).succ) (R x.1)) ∧
        -- Part 3: the composition factors of one chief factor, and the uniqueness of `k i` and `R i`
        ∀ i, (∀ D : Series (Factor (S.term i.castSucc) (S.term i.succ)), D.IsComposition →
            D.length = k i ∧ ∀ j : Fin D.length, FactorLike (D.term j.castSucc) (D.term j.succ) (R i)) ∧
          ∀ (k' : ℕ) (R' : Type u) [Group R']
            (T' : Fin k' → Subgroup (Factor (S.term i.castSucc) (S.term i.succ))),
            IsDecomposition _ _ k' R' T' → k' = k i ∧ Nonempty (R' ≃* R i)) := by
  refine ⟨fun H K _ _ hc _ => part_one hc, fun _ S _ hS => ⟨fun i => ?_, fun k R _ T h => ?_⟩⟩
  · have h13 : S.IsChief ↔ ∀ i : Fin S.length, IsChiefFactor (S.term i.castSucc) (S.term i.succ) :=
      ((chief_by_factors G).2 S hS.1 hS.2.1).out 1 3
    exact exists_decomposition (h13.1 hS i)
  · obtain ⟨C, p, hC⟩ := exists_blockRefinement (S := S) (k := k) (R := R) (fun i => (h i).one_le)
      (fun i => (h i).simple) fun i => exists_lifted_chain (S.step i) (h i)
    refine ⟨⟨C, p, hC⟩, fun D hD => composition_factors hC (fun i => (h i).one_le) hD, fun i => ?_⟩
    have := (h i).simple
    refine ⟨fun D hD => composition_of_product (h i).product (h i).iso hD, fun k' R' _ T' h' => ?_⟩
    have := h'.simple
    exact product_unique (h i).product (h i).iso (h i).one_le h'.product h'.iso

end Arche.Lessons.GroupSeries.ChiefFactorStructure
