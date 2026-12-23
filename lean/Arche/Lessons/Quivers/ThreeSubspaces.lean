import Arche.Lessons.Quivers.Triples
import Arche.Lessons.Quivers.Gabriel
import Arche.Lessons.Quivers.KrullSchmidt

/-! Three subspaces of a space: the solution of `x.ring.quivers.three-subspaces`. -/

namespace Arche.Lessons.Quivers.ThreeSubspaces

open Finset Rep Triples Gabriel

universe u
variable {K : Type u} [Field K]

/-! ### Step 1: the dimension vectors -/

lemma form_eq (d : Fin 4 → ℤ) :
    form Q₃ d = d 0 ^ 2 + (d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2) - d 0 * (d 1 + d 2 + d 3) := by
  simp only [form, Fin.sum_univ_four, Fin.sum_univ_three]
  change d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 - (d 1 * d 0 + d 2 * d 0 + d 3 * d 0) = _
  ring

/-- The completed squares. -/
lemma four_form (d : Fin 4 → ℤ) : 4 * form Q₃ d =
    (2 * d 1 - d 0) ^ 2 + (2 * d 2 - d 0) ^ 2 + (2 * d 3 - d 0) ^ 2 + d 0 ^ 2 := by
  rw [form_eq]; ring

lemma pos (d : Fin 4 → ℤ) (hd : d ≠ 0) : 0 < form Q₃ d := by
  by_contra h
  have h1 := four_form d
  have a1 := sq_nonneg (2 * d 1 - d 0)
  have a2 := sq_nonneg (2 * d 2 - d 0)
  have a3 := sq_nonneg (2 * d 3 - d 0)
  have a0 := sq_nonneg (d 0)
  have b0 : d 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by omega)
  have b1 : 2 * d 1 - d 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by omega)
  have b2 : 2 * d 2 - d 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by omega)
  have b3 : 2 * d 3 - d 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by omega)
  refine hd (funext fun i => ?_)
  fin_cases i
  · exact b0
  · change d 1 = 0; omega
  · change d 2 = 0; omega
  · change d 3 = 0; omega

lemma connected : Q₃.Connected := by
  refine ⟨⟨0⟩, ?_⟩
  have h : ∀ i, Relation.EqvGen (fun i j => ∃ a, Q₃.src a = i ∧ Q₃.tgt a = j) i 0 :=
    Fin.cases (Relation.EqvGen.refl _) fun a => Relation.EqvGen.rel _ _ ⟨a, rfl, rfl⟩
  exact fun i j => (h i).trans _ _ _ ((h j).symm _ _)

/-- The nine vectors `(c; d₁, d₂, d₃)` with `c ≠ 0`. -/
def nine : Fin 9 → Fin 4 → ℤ := ![![1, 0, 0, 0], ![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1],
  ![1, 1, 1, 0], ![1, 1, 0, 1], ![1, 0, 1, 1], ![1, 1, 1, 1], ![2, 1, 1, 1]]

/-- The three vectors with `c = 0`. -/
def three : Fin 3 → Fin 4 → ℤ := ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

/-- The twelve vectors. -/
def twelve : Fin 3 ⊕ Fin 9 → Fin 4 → ℤ := Sum.elim three nine

lemma twelve_inj : Function.Injective twelve := by decide

/-- The nonnegative vectors with `q = 1`. -/
lemma roots : {d : Fin 4 → ℤ | (∀ i, 0 ≤ d i) ∧ form Q₃ d = 1} = Set.range twelve := by
  ext d
  constructor
  · rintro ⟨h0, h⟩
    have h1 := four_form d
    have a1 := sq_nonneg (2 * d 1 - d 0)
    have a2 := sq_nonneg (2 * d 2 - d 0)
    have a3 := sq_nonneg (2 * d 3 - d 0)
    have c0 := h0 0
    have c1 := h0 1
    have c2 := h0 2
    have c3 := h0 3
    -- `c ≤ 2`, and then all `d i ≤ 2`
    have b0 : d 0 ≤ 2 := by nlinarith
    have b1 : d 1 ≤ 2 := by nlinarith [sq_nonneg (d 0)]
    have b2 : d 2 ≤ 2 := by nlinarith [sq_nonneg (d 0)]
    have b3 : d 3 ≤ 2 := by nlinarith [sq_nonneg (d 0)]
    have hd : d = ![d 0, d 1, d 2, d 3] := by funext i; fin_cases i <;> rfl
    rw [form_eq] at h
    rw [hd]
    generalize d 0 = x at *
    generalize d 1 = y at *
    generalize d 2 = z at *
    generalize d 3 = t at *
    clear hd h0 h1 a1 a2 a3
    have key : ∀ x ∈ Finset.Icc (0 : ℤ) 2, ∀ y ∈ Finset.Icc (0 : ℤ) 2, ∀ z ∈ Finset.Icc (0 : ℤ) 2,
        ∀ t ∈ Finset.Icc (0 : ℤ) 2, x ^ 2 + (y ^ 2 + z ^ 2 + t ^ 2) - x * (y + z + t) = 1 →
          ∃ k, twelve k = ![x, y, z, t] := by decide +kernel
    exact key x (mem_Icc.2 ⟨c0, b0⟩) y (mem_Icc.2 ⟨c1, b1⟩) z (mem_Icc.2 ⟨c2, b2⟩) t
      (mem_Icc.2 ⟨c3, b3⟩) h
  · rintro ⟨k, rfl⟩
    simp only [Set.mem_ofPred_eq, form_eq]
    revert k; decide

/-- Step 1: the quiver has twelve indecomposable representations. -/
theorem card_classes : Nat.card (Quotient (indecSetoid K Q₃)) = 12 := by
  have h := (gabriel (K := K) connected pos).1
  rw [roots] at h
  rw [Nat.card_congr ((Equiv.Set.univ _).symm.trans h.equiv),
    Nat.card_congr (Equiv.ofInjective _ twelve_inj).symm]
  simp

lemma dimv_mem {V : Rep K Q₃} (hV : V.Indec) : ∃ k, twelve k = V.dimv := by
  have h := (gabriel (K := K) connected pos).1.mapsTo (Set.mem_univ (Quotient.mk _ ⟨V, hV⟩))
  rw [roots] at h
  exact h

/-! ### Step 2: triples of subspaces -/

/-- Among the indecomposable representations exactly those with `c ≠ 0` have injective maps. If a
map is not injective, a vector in its kernel splits off. -/
lemma injective_iff {V : Rep K Q₃} (hV : V.Indec) :
    (∀ a, Function.Injective (V.map a)) ↔ ∃ k, nine k = V.dimv := by
  obtain ⟨k, hk⟩ := dimv_mem hV
  rcases k with k | k
  · -- for `c = 0` a space different from `0` is mapped to `0`
    have h0 : V.dimv 0 = 0 := by rw [← hk]; exact (by decide : ∀ k, twelve (.inl k) 0 = 0) k
    have h1 : V.dimv k.succ = 1 := by
      rw [← hk]; exact (by decide : ∀ k : Fin 3, twelve (.inl k) k.succ = 1) k
    constructor
    · intro h
      have := LinearMap.finrank_le_finrank_of_injective (h k)
      unfold dimv at h0 h1
      change Module.finrank K (V.obj k.succ) ≤ Module.finrank K (V.obj 0) at this
      omega
    · rintro ⟨l, hl⟩
      have : nine l 0 = 0 := by rw [hl, h0]
      exact absurd this ((by decide : ∀ l, nine l 0 ≠ 0) l)
  · refine ⟨fun _ => ⟨k, hk⟩, fun _ a => ?_⟩
    by_contra h
    rw [injective_iff_map_eq_zero] at h
    push Not at h
    obtain ⟨v, hv, hv0⟩ := h
    obtain ⟨l, hl, -⟩ := Submodule.exists_le_ker_of_notMem (p := ⊥)
      (mt (Submodule.mem_bot K).1 hv0)
    have h1 : V.dimv = Pi.single a.succ 1 := by
      refine Reflect.dimv_of_split hV (v := v) hl (fun b k hj hk => ?_) fun b j hj hk => ?_
      · obtain rfl := Fin.succ_injective _ hj
        subst hk
        exact hv
      · exact absurd hk (Fin.succ_ne_zero a).symm
    have h2 : nine k 0 = 0 := by
      have := congrFun (hk.trans h1) 0
      rwa [Pi.single_eq_of_ne (Fin.succ_ne_zero a).symm] at this
    exact (by decide : ∀ k, nine k 0 ≠ 0) k h2

lemma nine_zero : ∀ k, nine k 0 = if k = 8 then 2 else 1 := by decide

/-- The nine indecomposable triples. -/
theorem nine_triples : ∃ T : Fin 9 → Triple K, (∀ k, (T k).Indec) ∧
    (∀ k l, (T k).Iso (T l) → k = l) ∧ (∀ T' : Triple K, T'.Indec → ∃ k, T'.Iso (T k)) ∧
    ∀ k, Module.finrank K (T k).U = if k = 8 then 2 else 1 := by
  have hG := (gabriel (K := K) connected pos).1
  have hex (k : Fin 9) : ∃ T : Triple K, T.rep.Indec ∧ T.rep.dimv = nine k := by
    have : nine k ∈ Set.range twelve := ⟨.inr k, rfl⟩
    rw [← roots] at this
    obtain ⟨⟨V, hV⟩, -, e⟩ := hG.surjOn this
    obtain ⟨T, h⟩ := exists_triple V ((injective_iff hV).2 ⟨k, e.symm⟩)
    exact ⟨T, hV.iso h, h.dimv.symm.trans e⟩
  choose T hT hd using hex
  refine ⟨T, fun k => (T k).indec_iff.1 (hT k), fun k l h => ?_, fun T' hT' => ?_, fun k => ?_⟩
  · have h1 := (((T k).iso_iff (T l)).2 h).dimv
    rw [hd, hd] at h1
    exact (by decide : Function.Injective nine) h1
  · have h1 := T'.indec_iff.2 hT'
    obtain ⟨k, hk⟩ := (injective_iff h1).1 T'.rep_inj
    refine ⟨k, (T'.iso_iff _).1 ?_⟩
    have h2 : dimClass K Q₃ (Quotient.mk _ ⟨T'.rep, h1⟩) =
      dimClass K Q₃ (Quotient.mk _ ⟨(T k).rep, hT k⟩) := hk.symm.trans (hd k).symm
    exact Quotient.exact (hG.injOn (Set.mem_univ _) (Set.mem_univ _) h2)
  · have h1 := congrFun (hd k) 0
    rw [nine_zero] at h1
    have h2 : Module.finrank K ((T k).rep.obj 0) = Module.finrank K (T k).U :=
      (Submodule.topEquiv (R := K) (M := (T k).U)).finrank_eq
    unfold dimv at h1
    rw [h2] at h1
    split_ifs at h1 ⊢ <;> exact_mod_cast h1

/-- The space is a direct sum of spaces of dimension `1` and `2` such that each `S i` is the direct
sum of its intersections with them. -/
theorem decomposition {U : Type u} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (S : Fin 3 → Submodule K U) : ∃ (r : ℕ) (P : Fin r → Submodule K U), DirectSum.IsInternal P ∧
      (∀ k, Module.finrank K (P k) = 1 ∨ Module.finrank K (P k) = 2) ∧
      ∀ i, (S i = ⨆ k, S i ⊓ P k) ∧ iSupIndep fun k => S i ⊓ P k := by
  classical
  let T : Triple K := ⟨U, S⟩
  obtain ⟨r, F, hF, e, he⟩ := KrullSchmidt.exists_decomposition T.rep
  let g : U ≃ₗ[K] ∀ k, (F k).obj 0 := (Submodule.topEquiv (R := K) (M := U)).symm.trans (e 0)
  let P (k : Fin r) : Submodule K U :=
    (LinearMap.range (LinearMap.single K (fun k => (F k).obj 0) k)).map g.symm.toLinearMap
  have hmem {k : Fin r} (x : (F k).obj 0) : g.symm (Pi.single k x) ∈ P k := ⟨_, ⟨x, rfl⟩, rfl⟩
  have hP0 {k : Fin r} {x : U} (hx : x ∈ P k) {l : Fin r} (hl : l ≠ k) : g x l = 0 := by
    obtain ⟨_, ⟨y, rfl⟩, rfl⟩ := hx
    change g (g.symm (Pi.single k y)) l = 0
    rw [LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne hl]
  -- the summands have injective maps too
  have hinj (k : Fin r) (a : Fin 3) : Function.Injective ((F k).map a) := by
    intro x y hxy
    have h1 : Function.Injective ((dsum F).map a) := by
      intro z w hzw
      have hz := he a ((e _).symm z)
      have hw := he a ((e _).symm w)
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at hz hw
      rw [hz, hw] at hzw
      exact (e _).symm.injective (T.rep_inj a ((e _).injective hzw))
    have h2 : (dsum F).map a (Pi.single k x) = (dsum F).map a (Pi.single k y) := by
      funext l
      rw [dsum_map, dsum_map]
      by_cases hl : l = k
      · subst hl; rw [Pi.single_eq_same, Pi.single_eq_same, hxy]
      · rw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hl]
    have := congrFun (h1 h2) k
    rwa [Pi.single_eq_same, Pi.single_eq_same] at this
  have hP : DirectSum.IsInternal P := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · intro k
      rw [Submodule.disjoint_def]
      intro x hx hx'
      have h1 : x ∈ LinearMap.ker (LinearMap.proj k ∘ₗ g.toLinearMap) :=
        (iSup₂_le fun l hl y hy => LinearMap.mem_ker.2 (hP0 hy hl.symm) :
          ⨆ l, ⨆ (_ : l ≠ k), P l ≤ _) hx'
      refine (LinearEquiv.map_eq_zero_iff g).1 (funext fun l => ?_)
      by_cases hl : l = k
      · subst hl; exact h1
      · exact hP0 hx hl
    · rw [eq_top_iff]
      intro x _
      have h1 : x = ∑ k, g.symm (Pi.single k (g x k)) := by
        rw [← map_sum, Finset.univ_sum_single, LinearEquiv.symm_apply_apply]
      rw [h1]
      exact Submodule.sum_mem _ fun k _ => Submodule.mem_iSup_of_mem k (hmem _)
  refine ⟨r, P, hP, fun k => ?_, fun i => ⟨le_antisymm (fun x hx => ?_)
    (iSup_le fun k => inf_le_left), hP.submodule_iSupIndep.mono fun k => inf_le_right⟩⟩
  · obtain ⟨l, hl⟩ := (injective_iff (hF k)).1 (hinj k)
    have h1 : Module.finrank K (P k) = Module.finrank K ((F k).obj 0) := by
      rw [LinearEquiv.finrank_map_eq, LinearMap.finrank_range_of_inj
        fun x y h => Pi.single_injective (M := fun k => (F k).obj 0) k h]
    have h2 := congrFun hl 0
    rw [nine_zero] at h2
    unfold dimv at h2
    rw [h1]
    split_ifs at h2 <;> omega
  · -- the components of `x` lie in `S i`
    let y : (dsum F).obj i.succ := e i.succ ⟨x, hx⟩
    let z (k : Fin r) : T.space i.succ := (e i.succ).symm (Pi.single k (y k))
    have h1 : ∑ k, z k = ⟨x, hx⟩ := by
      change ∑ k, (e i.succ).symm (Pi.single k (y k)) = _
      rw [← map_sum, Finset.univ_sum_single, LinearEquiv.symm_apply_apply]
    have h2 (k : Fin r) : (z k : U) ∈ P k := by
      have h3 : g (z k) = Pi.single k ((F k).map i (y k)) := by
        have h4 := he i (z k)
        simp only [LinearEquiv.coe_toLinearMap] at h4
        refine h4.symm.trans ?_
        change (dsum F).map i ((e i.succ) ((e i.succ).symm (Pi.single k (y k)))) = _
        rw [LinearEquiv.apply_symm_apply]
        funext l
        rw [dsum_map]
        by_cases hl : l = k
        · subst hl; rw [Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hl, map_zero]
      rw [← g.symm_apply_apply (z k : U), h3]
      exact hmem _
    have h5 : x = ∑ k, (z k : U) := by
      have := congrArg (T.space i.succ).subtype h1
      rw [map_sum] at this
      exact this.symm
    rw [h5]
    exact Submodule.sum_mem _ fun k _ => Submodule.mem_iSup_of_mem k ⟨(z k).2, h2 k⟩

/-- Certifies `x.ring.quivers.three-subspaces.solution`. A space of finite dimension with three
subspaces is a direct sum of spaces of dimension `1` and `2` such that each of the subspaces is the
direct sum of its intersections with them. Up to isomorphism there are nine indecomposable triples of
subspaces, eight with `dim U = 1` and one with `dim U = 2`. The quiver has twelve indecomposable
representations. -/
theorem three_subspaces :
    (∀ {U : Type u} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
      (S : Fin 3 → Submodule K U), ∃ (r : ℕ) (P : Fin r → Submodule K U), DirectSum.IsInternal P ∧
        (∀ k, Module.finrank K (P k) = 1 ∨ Module.finrank K (P k) = 2) ∧
        ∀ i, (S i = ⨆ k, S i ⊓ P k) ∧ iSupIndep fun k => S i ⊓ P k) ∧
    (∃ T : Fin 9 → Triple K, (∀ k, (T k).Indec) ∧ (∀ k l, (T k).Iso (T l) → k = l) ∧
      (∀ T' : Triple K, T'.Indec → ∃ k, T'.Iso (T k)) ∧
      ∀ k, Module.finrank K (T k).U = if k = 8 then 2 else 1) ∧
    Nat.card (Quotient (indecSetoid K Q₃)) = 12 :=
  ⟨decomposition, nine_triples, card_classes⟩

end Arche.Lessons.Quivers.ThreeSubspaces
