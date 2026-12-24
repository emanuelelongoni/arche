import Arche.Lessons.LieRepresentations.Pbw
import Arche.Lessons.LieStructure.Weights

/-! Step 3 of `ring.lie-structure.highest-weight.proof`: the representation `M(λ)`. It is the
quotient of `U(L)` by the left ideal of the elements `y - λ(y)` with `y ∈ B`, which is
`U(L) ⊗ ℂ` over `U(B)`. -/
namespace Arche.Lessons.LieStructure.Verma
open Module LieAlgebra LieAlgebras.Semisimple Shared Toral RootSpaces Base Weights
open LieRepresentations.Enveloping
attribute [local instance 100] LieRing.ofAssociativeRing
universe u w
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
variable {ι : Type} [Fintype ι]
variable (hL : NoSolvable L) (hH : IsMaxToral H) {a : ι → Dual ℂ H} {P : Set (Dual ℂ H)}

/-- The subalgebra `B = H ⊕ ⨁ L_α` over the positive roots. -/
def borel (H : LieSubalgebra ℂ L) (a : ι → Dual ℂ H) : LieSubalgebra ℂ L :=
  { ⨆ k : ι → ℕ, rootSpace H (∑ i, k i • a i) with
    lie_mem' := by
      intro x y hx hy
      change x ∈ ⨆ k : ι → ℕ, rootSpace H (∑ i, k i • a i) at hx
      change y ∈ ⨆ k : ι → ℕ, rootSpace H (∑ i, k i • a i) at hy
      change ⁅x, y⁆ ∈ ⨆ k : ι → ℕ, rootSpace H (∑ i, k i • a i)
      induction hx using Submodule.iSup_induction' with
      | mem k x hx =>
        refine family_lie _ hx (fun l => ⟨k + l, ?_⟩) y hy
        simp [add_smul, Finset.sum_add_distrib]
      | zero => rw [zero_lie]; exact Submodule.zero_mem _
      | add u v _ _ hu hv => rw [add_lie]; exact Submodule.add_mem _ hu hv }

/-- The sum `N⁻` of the root spaces of the negative roots. -/
def lower (H : LieSubalgebra ℂ L) (a : ι → Dual ℂ H) : Submodule ℂ L :=
  ⨆ k : {k : ι → ℕ // k ≠ 0}, rootSpace H (-∑ i, k.1 i • a i)

omit [FiniteDimensional ℂ L] in
lemma mem_borel {x : L} : x ∈ borel H a ↔ x ∈ ⨆ k : ι → ℕ, rootSpace H (∑ i, k i • a i) := Iff.rfl

omit [FiniteDimensional ℂ L] in
lemma pos_borel (hb : IsBase a P) {α : Dual ℂ H} (hα : α ∈ P) {x : L} (hx : x ∈ rootSpace H α) :
    x ∈ borel H a := by
  obtain ⟨k, rfl⟩ := hb.coord α hα
  exact Submodule.mem_iSup_of_mem k hx

include hL hH in
omit [Fintype ι] in
lemma H_borel [Fintype ι] {x : L} (hx : x ∈ H) : x ∈ borel H a := by
  refine Submodule.mem_iSup_of_mem 0 ?_
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_space hL hH]
  exact hx

include hL hH in
lemma compl (hb : IsBase a P) : IsCompl (lower H a) (borel H a).toSubmodule := by
  constructor
  · have ind := (decomposition hH.1).1
    rw [Submodule.disjoint_def]
    intro x h1 h2
    by_contra nx
    -- the two families have no common member
    let S : Set (Dual ℂ H) := Set.range fun k : ι → ℕ => ∑ i, k i • a i
    let T : Set (Dual ℂ H) := Set.range fun k : {k : ι → ℕ // k ≠ 0} => -∑ i, k.1 i • a i
    have dis : Disjoint T S := by
      rw [Set.disjoint_left]
      rintro _ ⟨k, rfl⟩ ⟨l, hl⟩
      have : ∑ i, (l + k.1) i • a i = ∑ i, (0 : ι → ℕ) i • a i := by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.zero_apply, zero_smul,
          Finset.sum_const_zero]
        rw [show ∑ i, l i • a i = _ from hl, neg_add_cancel]
      have := hb.injective this
      apply k.2
      funext i
      have := congrFun this i
      simp only [Pi.add_apply, Pi.zero_apply] at this
      simp only [Pi.zero_apply]; omega
    have d := ind.disjoint_biSup_biSup dis
    rw [iSup_range, iSup_range] at d
    exact nx (Submodule.disjoint_def.mp d x h1 h2)
  · rw [codisjoint_iff, eq_top_iff, ← sum_top hL hH]
    refine sup_le (fun x hx => Submodule.mem_sup_right (H_borel hL hH hx)) (iSup₂_le fun β hβ => ?_)
    rcases hb.sign β hβ with h | h
    · exact fun x hx => Submodule.mem_sup_right (pos_borel hb h hx)
    · obtain ⟨k, hk⟩ := hb.coord _ h
      have k0 : k ≠ 0 := by
        rintro rfl
        simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hk
        exact (hb.sub h).1 hk
      refine le_sup_of_le_left (le_iSup_of_le ⟨k, k0⟩ ?_)
      simp only
      rw [← hk, neg_neg]

/-- The linear function on `L` that is `λ` on `H` and `0` on the root spaces. -/
noncomputable def ext (l : Dual ℂ H) : L →ₗ[ℂ] ℂ := killingForm ℂ L (t hL hH l : L)

lemma ext_H (l : Dual ℂ H) (h : H) : ext hL hH l h = l h := t_spec hL hH l h
lemma ext_root (l : Dual ℂ H) {γ : Dual ℂ H} (hγ : γ ≠ 0) {x : L} (hx : x ∈ rootSpace H γ) :
    ext hL hH l x = 0 :=
  killing_zero hH.1 (α := 0) (β := γ) (by rwa [zero_add])
    (by rw [zero_space hL hH]; exact (t hL hH l).2) hx

/-- `λ` is zero on `[B, B]`. -/
lemma ext_lie (hb : IsBase a P) (l : Dual ℂ H) {x y : L} (hx : x ∈ borel H a) (hy : y ∈ borel H a) :
    ext hL hH l ⁅x, y⁆ = 0 := by
  rw [mem_borel] at hx hy
  induction hx using Submodule.iSup_induction' with
  | mem k x hx =>
    induction hy using Submodule.iSup_induction' with
    | mem m y hy =>
      by_cases z : k + m = 0
      · have k0 : k = 0 := by
          funext i; have := congrFun z i; simp only [Pi.add_apply, Pi.zero_apply] at this ⊢; omega
        have m0 : m = 0 := by rwa [k0, zero_add] at z
        subst k0; subst m0
        simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_space hL hH] at hx hy
        rw [commutative hH.1 x y hx hy, map_zero]
      · refine ext_root hL hH l ?_ (lie_mem hx hy)
        intro s
        apply z
        apply hb.injective
        simpa [add_smul, Finset.sum_add_distrib] using s
    | zero => rw [lie_zero, map_zero]
    | add u v _ _ hu hv => rw [lie_add, map_add, hu, hv, add_zero]
  | zero => rw [zero_lie, map_zero]
  | add u v _ _ hu hv => rw [add_lie, map_add, hu, hv, add_zero]

/-- An ordered word is a word in the letters of `N⁻` followed by one in the letters of `B`. -/
lemma split_word {n m : Type*} [LinearOrder n] [LinearOrder m] (w : List (n ⊕ₗ m))
    (h : w.Pairwise (· ≤ ·)) : ∃ (u : List n) (v : List m), u.Pairwise (· ≤ ·) ∧ v.Pairwise (· ≤ ·) ∧
      w = u.map (fun i => toLex (Sum.inl i)) ++ v.map fun j => toLex (Sum.inr j) := by
  induction w with
  | nil => exact ⟨[], [], .nil, .nil, rfl⟩
  | cons c w ih =>
    obtain ⟨hc, hw⟩ := List.pairwise_cons.mp h
    obtain ⟨u, v, hu, hv, rfl⟩ := ih hw
    rcases hd : ofLex c with i | j
    · have ec : c = toLex (Sum.inl i) := by rw [← hd]; rfl
      refine ⟨i :: u, v, List.pairwise_cons.mpr ⟨fun k hk => ?_, hu⟩, hv, by rw [ec]; rfl⟩
      have := hc (toLex (Sum.inl k)) (List.mem_append_left _ (List.mem_map_of_mem hk))
      rw [ec] at this
      exact Sum.Lex.inl_le_inl_iff.mp this
    · have ec : c = toLex (Sum.inr j) := by rw [← hd]; rfl
      cases u with
      | nil =>
        refine ⟨[], j :: v, .nil, List.pairwise_cons.mpr ⟨fun k hk => ?_, hv⟩, by rw [ec]; rfl⟩
        have := hc (toLex (Sum.inr k)) (List.mem_append_right _ (List.mem_map_of_mem hk))
        rw [ec] at this
        exact Sum.Lex.inr_le_inr_iff.mp this
      | cons k u =>
        have := hc (toLex (Sum.inl k)) (by simp)
        rw [ec] at this
        exact absurd this Sum.Lex.not_inr_le_inl

/-- Step 3: by the theorem of Poincaré, Birkhoff and Witt, with a basis of `N⁻` before one of `B`,
there is a linear function on `U(L)` that has any given values at the ordered products of the basis
of `N⁻` and is `0` on the left ideal of the `y - λ(y)`, `y ∈ B`. -/
theorem functional (hb : IsBase a P) (l : Dual ℂ H) {n : ℕ} (bN : Basis (Fin n) ℂ (lower H a))
    (ε : List (Fin n) → ℂ) : ∃ φ : U ℂ L →ₗ[ℂ] ℂ,
    (∀ u : List (Fin n), u.Pairwise (· ≤ ·) → φ (u.map fun i => iota ℂ L (bN i : L)).prod = ε u) ∧
    ∀ (z : U ℂ L), ∀ y ∈ borel H a,
      φ (z * (iota ℂ L y - algebraMap ℂ _ (ext hL hH l y))) = 0 := by
  classical
  let B := borel H a
  let bB := finBasis ℂ B
  let b : Basis (Fin _ ⊕ₗ Fin _) ℂ L :=
    ((bN.prod bB).map (Submodule.prodEquivOfIsCompl _ _ (compl hL hH hb))).reindex toLex
  have b1 (i) : b (toLex (Sum.inl i)) = (bN i : L) := by simp [b]; exact add_zero _
  have b2 (j) : b (toLex (Sum.inr j)) = (bB j : L) := by simp [b]; exact zero_add _
  obtain ⟨Q, hQ⟩ := LieRepresentations.Pbw.basis b
  -- the value at an ordered word: ε at its first part, λ at the letters of its second part
  let c : List (Fin n ⊕ₗ Fin (finrank ℂ B)) → ℂ := fun w =>
    ε (w.filterMap fun i => (ofLex i).getLeft?) *
      ((w.filterMap fun i => (ofLex i).getRight?).map fun j => ext hL hH l (bB j)).prod
  let φ : U ℂ L →ₗ[ℂ] ℂ := Q.constr ℂ fun w => c w.val
  have hφ (w) : φ (Q w) = c w.val := Q.constr_basis ℂ _ w
  -- the map U(B) → U(L) and the function λ on U(B)
  obtain ⟨j, hj, -⟩ := universal (K := ℂ) (L := B) (A := U ℂ L)
    ((iota ℂ L) ∘ₗ B.toSubmodule.subtype) fun x y => iota_lie (x : L) (y : L)
  obtain ⟨χ, hχ, -⟩ := universal (K := ℂ) (L := B) (A := ℂ)
    ((ext hL hH l) ∘ₗ B.toSubmodule.subtype) fun x y => by
      change ext hL hH l ⁅(x : L), (y : L)⁆ = _
      rw [ext_lie hL hH hb l x.2 y.2, mul_comm, sub_self]
  let ν := fun u : List (Fin n) => (u.map fun i => iota ℂ L (bN i : L)).prod
  have prodc (u : List (Fin n)) (v : List (Fin (finrank ℂ B))) :
      c (u.map (fun i => toLex (Sum.inl i)) ++ v.map fun j => toLex (Sum.inr j)) =
      ε u * (v.map fun j => ext hL hH l (bB j)).prod := by
    simp only [c, List.filterMap_append, List.filterMap_map]
    simp [Function.comp_def]
  have wordB (v : List (Fin (finrank ℂ B))) (x) (hx : x = (v.map fun j => iota ℂ B (bB j)).prod) :
      j x = (v.map fun i => iota ℂ L (bB i : L)).prod ∧
      χ x = (v.map fun i => ext hL hH l (bB i)).prod := by
    rw [hx]
    constructor
    · rw [map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun i _ => hj (bB i))
    · rw [map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun i _ => hχ (bB i))
  -- U(L) is free over U(B), so φ(n z) = ε(n) χ(z)
  have key (u : List (Fin n)) (hu : u.Pairwise (· ≤ ·)) (z : U ℂ B) : φ (ν u * j z) = ε u * χ z := by
    obtain ⟨R, hR⟩ := LieRepresentations.Pbw.basis bB
    suffices e : φ ∘ₗ LinearMap.mulLeft ℂ (ν u) ∘ₗ j.toLinearMap = ε u • χ.toLinearMap from
      LinearMap.congr_fun e z
    refine R.ext fun v => ?_
    obtain ⟨e1, e2⟩ := wordB v.1 (R v) (hR v)
    change φ (ν u * j (R v)) = ε u * χ (R v)
    have ow : (u.map (fun i => toLex (Sum.inl i)) ++
        v.1.map fun j => toLex (Sum.inr j) : List (Fin _ ⊕ₗ Fin _)).Pairwise (· ≤ ·) := by
      refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr (hu.imp Sum.Lex.inl_le_inl_iff.mpr),
        List.pairwise_map.mpr (v.2.imp Sum.Lex.inr_le_inr_iff.mpr), ?_⟩
      intro x hx y hy
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hy
      exact (Sum.Lex.inl_lt_inr i k).le
    have : ν u * j (R v) = Q ⟨_, ow⟩ := by
      rw [hQ, e1, List.map_append, List.prod_append, List.map_map, List.map_map]
      refine congrArg₂ (· * ·) (congrArg List.prod (List.map_congr_left fun i _ => ?_))
        (congrArg List.prod (List.map_congr_left fun i _ => ?_))
      · rw [Function.comp_apply, b1]
      · rw [Function.comp_apply, b2]
    rw [this, hφ, prodc, e2]
  refine ⟨φ, fun u hu => ?_, fun z y hy => ?_⟩
  · have := key u hu 1
    simpa [ν] using this
  · suffices e : φ ∘ₗ LinearMap.mulRight ℂ (iota ℂ L y - algebraMap ℂ _ (ext hL hH l y)) = 0 from
      LinearMap.congr_fun e z
    refine Q.ext fun w => ?_
    obtain ⟨u, v, hu, hv, e⟩ := split_word w.1 w.2
    let x : U ℂ B := (v.map fun j => iota ℂ B (bB j)).prod
    have qw : Q w = ν u * j x := by
      rw [hQ, e, (wordB v x rfl).1, List.map_append, List.prod_append, List.map_map, List.map_map]
      refine congrArg₂ (· * ·) (congrArg List.prod (List.map_congr_left fun i _ => ?_))
        (congrArg List.prod (List.map_congr_left fun i _ => ?_))
      · rw [Function.comp_apply, b1]
      · rw [Function.comp_apply, b2]
    have jy : iota ℂ L y = j (iota ℂ B ⟨y, hy⟩) := (hj ⟨y, hy⟩).symm
    change φ (Q w * (iota ℂ L y - algebraMap ℂ _ (ext hL hH l y))) = 0
    rw [qw, jy, ← AlgHom.commutes j, ← map_sub, mul_assoc, ← map_mul, key u hu, map_mul, map_sub,
      AlgHom.commutes, hχ]
    change ε u * (χ x * (ext hL hH l y - ext hL hH l y)) = 0
    rw [sub_self, mul_zero, mul_zero]

/-- The left ideal of `U(L)` generated by the `y - λ(y)` with `y ∈ B`. -/
noncomputable def leftIdeal (a : ι → Dual ℂ H) (l : Dual ℂ H) : Submodule ℂ (U ℂ L) :=
  Submodule.span ℂ {s | ∃ (z : U ℂ L) (y : L), y ∈ borel H a ∧
    s = z * (iota ℂ L y - algebraMap ℂ _ (ext hL hH l y))}

lemma leftIdeal_mul (l : Dual ℂ H) (x z : U ℂ L) (hz : z ∈ leftIdeal hL hH a l) :
    x * z ∈ leftIdeal hL hH a l := by
  have le : leftIdeal hL hH a l ≤ (leftIdeal hL hH a l).comap (LinearMap.mulLeft ℂ x) := by
    rw [leftIdeal, Submodule.span_le]
    rintro _ ⟨z, y, hy, rfl⟩
    exact Submodule.subset_span ⟨x * z, y, hy, (mul_assoc _ _ _).symm⟩
  exact le hz

include hL hH in
/-- Step 3: `M(λ)`, generated by a vector of highest weight `λ`, and its universal property. For any
basis of `N⁻` the ordered products applied to the vector are a basis. -/
theorem exists_verma_basis (hb : IsBase a P) (l : Dual ℂ H) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module ℂ M) (_ : LieRingModule L M)
      (_ : LieModule ℂ L M) (v : M), IsHighest P v l ∧
      (∀ N : LieSubmodule ℂ L M, v ∈ N → N = ⊤) ∧
      (∀ (V : Type w) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V] (x : V),
        IsHighest P x l → ∃ T : M →ₗ⁅ℂ,L⁆ V, T v = x) ∧
      ∀ (n : ℕ) (bN : Basis (Fin n) ℂ (lower H a)),
        LinearIndependent ℂ (fun u : LieRepresentations.Pbw.Ordered (Fin n) =>
          word (fun i => (bN i : L)) v u.1) ∧
        Submodule.span ℂ (Set.range fun u : LieRepresentations.Pbw.Ordered (Fin n) =>
          word (fun i => (bN i : L)) v u.1) = ⊤ := by
  classical
  let J := leftIdeal hL hH a l
  let M := U ℂ L ⧸ J
  let ρ : L →ₗ⁅ℂ⁆ End ℂ M :=
    { toFun := fun x => J.mapQ J (LinearMap.mulLeft ℂ (iota ℂ L x))
        fun z hz => leftIdeal_mul hL hH l _ z hz
      map_add' := fun x y => by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
        change J.mkQ (iota ℂ L (x + y) * z) = J.mkQ (iota ℂ L x * z) + J.mkQ (iota ℂ L y * z)
        rw [map_add, add_mul, map_add]
      map_smul' := fun c x => by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
        change J.mkQ (iota ℂ L (c • x) * z) = c • J.mkQ (iota ℂ L x * z)
        rw [map_smul, smul_mul_assoc, map_smul]
      map_lie' := fun {x y} => by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
        change J.mkQ (iota ℂ L ⁅x, y⁆ * z) =
          J.mkQ (iota ℂ L x * (iota ℂ L y * z)) - J.mkQ (iota ℂ L y * (iota ℂ L x * z))
        rw [iota_lie, sub_mul, map_sub, mul_assoc, mul_assoc] }
  let i1 : LieRingModule L M := LieRingModule.compLieHom M ρ
  let i2 : LieModule ℂ L M := LieModule.compLieHom M ρ
  have act (x : L) (z : U ℂ L) : ⁅x, J.mkQ z⁆ = J.mkQ (iota ℂ L x * z) := rfl
  let v : M := J.mkQ 1
  have bv (y : L) (hy : y ∈ borel H a) : ⁅y, v⁆ = ext hL hH l y • v := by
    change J.mkQ (iota ℂ L y * 1) = ext hL hH l y • J.mkQ 1
    rw [← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine Submodule.subset_span ⟨1, y, hy, ?_⟩
    rw [mul_one, one_mul, Algebra.algebraMap_eq_smul_one]
  refine ⟨M, inferInstance, inferInstance, i1, i2, v, ⟨?_, fun h => ?_, fun α hα x hx => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨φ, h1, h0⟩ := functional hL hH hb l (finBasis ℂ (lower H a)) fun _ => 1
    have h1 : φ 1 = 1 := h1 [] .nil
    intro z
    have m : (1 : U ℂ L) ∈ J := (Submodule.Quotient.mk_eq_zero J).mp z
    have le : J ≤ LinearMap.ker φ := by
      change leftIdeal hL hH a l ≤ _
      rw [leftIdeal, Submodule.span_le]
      rintro _ ⟨z, y, hy, rfl⟩
      exact h0 z y hy
    have := le m
    rw [LinearMap.mem_ker, h1] at this
    exact one_ne_zero this
  · rw [bv _ (H_borel hL hH h.2), ext_H]
  · rw [bv _ (pos_borel hb hα hx), ext_root hL hH l (hb.sub hα).1 hx, zero_smul]
  · intro N hN
    rw [eq_top_iff]
    intro m _
    obtain ⟨z, rfl⟩ := J.mkQ_surjective m
    refine generate (P := fun z : U ℂ L => ∀ x : U ℂ L, J.mkQ x ∈ N → J.mkQ (z * x) ∈ N)
      (fun c x hx => ?_) (fun y x hx => ?_) (fun p q hp hq x hx => ?_) (fun p q hp hq x hx => ?_)
      z 1 hN |> fun h => by rwa [mul_one] at h
    · rw [← Algebra.smul_def, map_smul]; exact N.smul_mem c hx
    · rw [← act]; exact N.lie_mem hx
    · rw [mul_assoc]; exact hp _ (hq _ hx)
    · rw [add_mul, map_add]; exact N.add_mem (hp _ hx) (hq _ hx)
  · intro V _ _ _ _ x hx
    obtain ⟨Φ, hΦ, -⟩ := universal (K := ℂ) (L := L) (A := End ℂ V)
      (LieModule.toEnd ℂ L V : L →ₗ[ℂ] End ℂ V) fun y z => by
        change LieModule.toEnd ℂ L V ⁅y, z⁆ = _
        rw [LieHom.map_lie, Ring.lie_def]; rfl
    let F : U ℂ L →ₗ[ℂ] V := (LinearMap.applyₗ x) ∘ₗ Φ.toLinearMap
    have F_mul (y : L) (z : U ℂ L) : F (iota ℂ L y * z) = ⁅y, F z⁆ := by
      change Φ (iota ℂ L y * z) x = _
      rw [map_mul, hΦ]; rfl
    have xb (y : L) (hy : y ∈ borel H a) : ⁅y, x⁆ = ext hL hH l y • x := by
      rw [mem_borel] at hy
      induction hy using Submodule.iSup_induction' with
      | mem k y hy =>
        by_cases k0 : k = 0
        · subst k0
          simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_space hL hH] at hy
          have := hx.2.1 ⟨y, hy⟩
          rw [← ext_H hL hH l] at this
          exact this
        · by_cases r : ∑ i, k i • a i ∈ roots H
          · rw [ext_root hL hH l r.1 hy, zero_smul]
            rcases hb.sign _ r with h | h
            · exact hx.2.2 _ h y hy
            · obtain ⟨m, hm⟩ := hb.coord _ h
              exfalso; apply k0
              have : ∑ i, (k + m) i • a i = ∑ i, (0 : ι → ℕ) i • a i := by
                simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.zero_apply, zero_smul,
                  Finset.sum_const_zero]
                rw [← hm, add_neg_cancel]
              have := hb.injective this
              funext i
              have := congrFun this i
              simp only [Pi.add_apply, Pi.zero_apply] at this ⊢; omega
          · have s0 : ∑ i, k i • a i ≠ 0 := fun s => k0 (hb.injective (by simpa using s))
            have : rootSpace H (∑ i, k i • a i) = ⊥ := by by_contra n; exact r ⟨s0, n⟩
            rw [this] at hy
            rw [(Submodule.mem_bot ℂ).mp hy, zero_lie, map_zero, zero_smul]
      | zero => rw [zero_lie, map_zero, zero_smul]
      | add u v _ _ hu hv => rw [add_lie, map_add, add_smul, hu, hv]
    have kill : J ≤ LinearMap.ker F := by
      change leftIdeal hL hH a l ≤ _
      rw [leftIdeal, Submodule.span_le]
      rintro _ ⟨z, y, hy, rfl⟩
      change Φ (z * (iota ℂ L y - algebraMap ℂ _ (ext hL hH l y))) x = 0
      rw [map_mul, map_sub, hΦ, AlgHom.commutes, mul_apply_eq_comp, LinearMap.sub_apply,
        Module.algebraMap_end_apply]
      change Φ z (⁅y, x⁆ - _) = 0
      rw [xb y hy, sub_self, map_zero]
    refine ⟨{ J.liftQ F kill with
      map_lie' := by
        intro y m
        obtain ⟨z, rfl⟩ := J.mkQ_surjective m
        exact F_mul y z }, ?_⟩
    change Φ 1 x = x
    rw [map_one]; rfl
  · intro n bN
    have wd (u : List (Fin n)) : word (fun i => (bN i : L)) v u =
        J.mkQ (u.map fun i => iota ℂ L (bN i : L)).prod := by
      induction u with
      | nil => rfl
      | cons i u ih => rw [word, ih, act, List.map_cons, List.prod_cons]
    constructor
    · -- the linear functions of the theorem above separate the ordered products
      rw [linearIndependent_iff]
      intro c hc
      ext u
      obtain ⟨φ, h1, h0⟩ := functional hL hH hb l bN fun w => if w = u.1 then 1 else 0
      have le : J ≤ LinearMap.ker φ := by
        change leftIdeal hL hH a l ≤ _
        rw [leftIdeal, Submodule.span_le]
        rintro _ ⟨z, y, hy, rfl⟩
        exact h0 z y hy
      have := congrArg (J.liftQ φ le) hc
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_zero] at this
      rw [Finsupp.zero_apply, ← this]
      have term (w : LieRepresentations.Pbw.Ordered (Fin n)) :
          J.liftQ φ le (c w • word (fun i => (bN i : L)) v w.1) = if w = u then c u else 0 := by
        rw [map_smul, wd]
        change c w • φ _ = _
        rw [h1 _ w.2]
        by_cases e : w = u
        · rw [e]; simp
        · rw [if_neg e, if_neg fun h => e (Subtype.ext h), smul_zero]
      rw [Finset.sum_congr rfl fun w _ => term w, Finset.sum_ite_eq' ]
      by_cases m : u ∈ c.support
      · rw [if_pos m]
      · rw [if_neg m, Finsupp.notMem_support_iff.mp m]
    · -- the letters of B at the end give factors
      let B := borel H a
      let bB := finBasis ℂ B
      let b : Basis (Fin n ⊕ₗ Fin (finrank ℂ B)) ℂ L :=
        ((bN.prod bB).map (Submodule.prodEquivOfIsCompl _ _ (compl hL hH hb))).reindex toLex
      have b1 (i) : b (toLex (Sum.inl i)) = (bN i : L) := by simp [b]; exact add_zero _
      have b2 (j) : b (toLex (Sum.inr j)) = (bB j : L) := by simp [b]; exact zero_add _
      obtain ⟨Q, hQ⟩ := LieRepresentations.Pbw.basis b
      have last (z : U ℂ L) (w : List (Fin (finrank ℂ B))) :
          ∃ c : ℂ, J.mkQ (z * (w.map fun j => iota ℂ L (bB j : L)).prod) = c • J.mkQ z := by
        induction w using List.reverseRecOn with
        | nil => exact ⟨1, by simp⟩
        | append_singleton w j ih =>
          obtain ⟨c, hc⟩ := ih
          refine ⟨ext hL hH l (bB j) * c, ?_⟩
          rw [mul_smul, ← hc, ← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          refine Submodule.subset_span ⟨z * (w.map fun j => iota ℂ L (bB j : L)).prod, bB j,
            (bB j).2, ?_⟩
          rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, mul_sub,
            mul_assoc, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
      rw [eq_top_iff]
      intro m _
      obtain ⟨z, rfl⟩ := J.mkQ_surjective m
      have hz : z ∈ Submodule.span ℂ (Set.range Q) := by rw [Q.span_eq]; trivial
      induction hz using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨w, rfl⟩ := h
        obtain ⟨x, y, hx, -, e⟩ := split_word w.1 w.2
        obtain ⟨c, hc⟩ := last (x.map fun i => iota ℂ L (bN i : L)).prod y
        have : Q w = (x.map fun i => iota ℂ L (bN i : L)).prod *
            (y.map fun j => iota ℂ L (bB j : L)).prod := by
          rw [hQ, e, List.map_append, List.prod_append, List.map_map, List.map_map]
          refine congrArg₂ (· * ·) (congrArg List.prod (List.map_congr_left fun i _ => ?_))
            (congrArg List.prod (List.map_congr_left fun i _ => ?_))
          · rw [Function.comp_apply, b1]
          · rw [Function.comp_apply, b2]
        rw [this, hc, ← wd]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add p q _ _ hp hq => rw [map_add]; exact Submodule.add_mem _ (hp trivial) (hq trivial)
      | smul c p _ hp => rw [map_smul]; exact Submodule.smul_mem _ c (hp trivial)

include hL hH in
/-- Step 3: `M(λ)` and its universal property. -/
theorem exists_verma (hb : IsBase a P) (l : Dual ℂ H) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module ℂ M) (_ : LieRingModule L M)
      (_ : LieModule ℂ L M) (v : M), IsHighest P v l ∧
      (∀ N : LieSubmodule ℂ L M, v ∈ N → N = ⊤) ∧
      ∀ (V : Type w) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V] (x : V),
        IsHighest P x l → ∃ T : M →ₗ⁅ℂ,L⁆ V, T v = x := by
  obtain ⟨M, _, _, _, _, v, h1, h2, h3, -⟩ := exists_verma_basis.{u, w} hL hH hb l
  exact ⟨M, _, _, _, _, v, h1, h2, h3⟩

end Arche.Lessons.LieStructure.Verma
