import Arche.Lessons.Astra.LinearBorelAndBruhat1.Common

noncomputable section
namespace Arche.Lessons.Astra.LinearBorelAndBruhat1.Bruhat
open Matrix Module Arche.Lessons.Catalogue.Sylow.SharedS08Flags
open scoped MatrixGroups
variable {F : Type*} [Field F] {n : ℕ}


abbrev Flag (F : Type*) [Field F] (n : ℕ) := CompleteFlag F (Fin n → F) n
variable (V W : Flag F n)

private lemma topSpace : V.space (Fin.last n) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [V.finrank_space, finrank_fin_fun, Fin.val_last]

private lemma first (j : Fin n) :
    ∃ (i : Fin n) (x : Fin n → F), x ∈ V.space i.succ ∧ x ∈ W.space j.succ ∧
      x ∉ W.space j.castSucc ∧ V.space i.castSucc ⊓ W.space j.succ ≤ W.space j.castSucc := by
  classical
  let s := Finset.univ.filter fun i : Fin (n+1) => ¬ V.space i ⊓ W.space j.succ ≤ W.space j.castSucc
  have hn : s.Nonempty := by
    refine ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [topSpace, top_inf_eq]
    intro h
    have := Submodule.finrank_mono h
    rw [W.finrank_space, W.finrank_space] at this
    simp at this
  have hm := Finset.min'_mem s hn
  generalize he : s.min' hn = m at hm
  have hh := (Finset.mem_filter.mp hm).2
  obtain ⟨x, ⟨hx, hx'⟩, hx''⟩ := Set.not_subset.mp
    (show ¬ (↑(V.space m ⊓ W.space j.succ) : Set (Fin n → F)) ⊆ W.space j.castSucc from hh)
  cases m using Fin.cases with
  | zero =>
    have hz : V.space 0 = ⊥ := Submodule.finrank_eq_zero.mp (V.finrank_space 0)
    change x ∈ V.space 0 at hx
    rw [hz, Submodule.mem_bot] at hx
    exact (hx'' (hx.symm ▸ Submodule.zero_mem _)).elim
  | succ i =>
    refine ⟨i, x, hx, hx', hx'', ?_⟩
    by_contra hb
    have := Finset.min'_le s i.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
    rw [he] at this
    exact (not_le_of_gt Fin.castSucc_lt_succ) this

private lemma ordered :
    ∃ (w : Equiv.Perm (Fin n)) (x : Fin n → Fin n → F),
      ∀ j, x j ∈ W.space j.succ ∧ x j ∉ W.space j.castSucc ∧
        x j ∈ V.space (w j).succ ∧ x j ∉ V.space (w j).castSucc := by
  choose p x hx hy hz hmin using first V W
  have hout (j) : x j ∉ V.space (p j).castSucc :=
    fun h => hz j (hmin j ⟨h, hy j⟩)
  have hne (j k : Fin n) (hjk : j < k) (he : p j = p k) : False := by
    let U := V.space (p j).castSucc
    have hlt : U < U ⊔ Submodule.span F {x j} :=
      lt_of_le_of_ne le_sup_left fun e => hout j (by
        change x j ∈ U
        rw [e]
        exact Submodule.mem_sup_right (Submodule.subset_span (by simp)))
    have heq : U ⊔ Submodule.span F {x j} = V.space (p j).succ := by
      apply Submodule.eq_of_le_of_finrank_le
        (sup_le (V.mono Fin.castSucc_lt_succ.le) ((Submodule.span_singleton_le_iff_mem ..).mpr (hx j)))
      have ht := Submodule.finrank_lt_finrank_of_lt hlt
      unfold U at ht
      rw [V.finrank_space] at ht ⊢
      exact ht
    have hk : x k ∈ U ⊔ Submodule.span F {x j} := by rw [heq, he]; exact hx k
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hk
    have hmem : v ∈ W.space k.castSucc :=
      ((Submodule.span_singleton_le_iff_mem ..).mpr (W.mono
        (show j.succ ≤ k.castSucc from hjk) (hy j))) hv
    apply hz k
    rw [← huv]
    refine Submodule.add_mem _ (hmin k ⟨?_, ?_⟩) hmem
    · rw [← he]; exact hu
    · rw [eq_sub_of_add_eq huv]
      exact Submodule.sub_mem _ (hy k) (W.mono Fin.castSucc_lt_succ.le hmem)
  have hi : Function.Injective p := fun j k h => le_antisymm
    (le_of_not_gt fun h' => hne k j h' h.symm) (le_of_not_gt fun h' => hne j k h' h)
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi), x,
    fun j => ⟨hy j, hz j, hx j, hout j⟩⟩

-- Adapt the flag-basis construction of SharedS08Flags.exists_smul_std to prescribed vectors.
private lemma adapted (w : Fin n → Fin n → F) (hw : ∀ i, w i ∈ W.space i.succ)
    (hw' : ∀ i, w i ∉ W.space i.castSucc) :
    ∃ b : Basis (Fin n) F (Fin n → F), (∀ i, b i = w i) ∧
      ∀ j, W.space j = Submodule.span F (w '' {i : Fin n | i.val < j.val}) := by
  -- The first `j` of the vectors span `W_j`.
  have hspan : ∀ j (hj : j ≤ n), Submodule.span F (w '' {i : Fin n | i.val < j}) =
      W.space ⟨j, Nat.lt_succ_of_le hj⟩ := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 : finrank F (W.space ⟨0, Nat.succ_pos n⟩) = 0 := W.finrank_space _
      rw [Submodule.finrank_eq_zero.1 h1]
      simp
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      have hsub : Submodule.span F (w '' {i : Fin n | i.val < j + 1}) ≤
          W.space ⟨j + 1, Nat.lt_succ_of_le hj⟩ := by
        rw [Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        exact W.mono (Fin.mk_le_mk.2 (Nat.succ_le_of_lt hi)) (hw i)
      have hlt' : W.space ⟨j, by omega⟩ < Submodule.span F (w '' {i : Fin n | i.val < j + 1}) := by
        rw [← ih]
        refine lt_of_le_of_ne (Submodule.span_mono (Set.image_mono fun i hi =>
          Nat.lt_succ_of_lt hi)) fun h => ?_
        apply hw' ⟨j, hj⟩
        change _ ∈ W.space ⟨j, _⟩
        rw [← ih, h]
        exact Submodule.subset_span ⟨⟨j, hj⟩, Nat.lt_succ_self j, rfl⟩
      have h1 := Submodule.finrank_lt_finrank_of_lt hlt'
      rw [W.finrank_space] at h1
      exact Submodule.eq_of_le_of_finrank_le hsub (by rw [W.finrank_space]; exact h1)
  have htop : ⊤ ≤ Submodule.span F (Set.range w) := by
    have h1 := hspan n le_rfl
    have h2 : W.space ⟨n, Nat.lt_succ_self n⟩ = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [W.finrank_space, finrank_fin_fun]
    rw [h2] at h1
    rw [← h1]
    exact Submodule.span_mono (Set.image_subset_range _ _)
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank htop (by simp)
  exact ⟨Basis.mk hli htop, fun i => Basis.mk_apply _ _ _, fun j => (hspan j (by omega)).symm⟩

def sameBasis (w : Equiv.Perm (Fin n)) : Prop :=
  ∃ b : Basis (Fin n) F (Fin n → F),
    (∀ i, V.space i = Submodule.span F (b '' {k : Fin n | k.val < i.val})) ∧
    ∀ j, W.space j = Submodule.span F ((b ∘ w) '' {k : Fin n | k.val < j.val})

lemma common : ∃ w, sameBasis V W w := by
  obtain ⟨w, x, h⟩ := ordered V W
  obtain ⟨_, _, hW⟩ := adapted W x (fun j => (h j).1) (fun j => (h j).2.1)
  obtain ⟨b, hb, hV⟩ := adapted V (x ∘ w.symm)
    (fun j => by simpa using (h (w.symm j)).2.2.1)
    (fun j => by simpa using (h (w.symm j)).2.2.2)
  refine ⟨w, b, fun i => by rw [funext hb]; exact hV i, ?_⟩
  have he : b ∘ w = x := funext fun j => by simp [hb]
  rw [he]
  exact hW

def count (p : Fin n → Prop) [DecidablePred p] (j : Fin (n+1)) :=
  (Finset.univ.filter fun k : Fin n => k.val < j.val ∧ p k).card

lemma jump (p : Fin n → Prop) [DecidablePred p] (j : Fin n) :
    count p j.castSucc < count p j.succ ↔ p j := by
  let s := Finset.univ.filter fun k : Fin n => k.val < j.val ∧ p k
  have he : (Finset.univ.filter fun k : Fin n => k.val < j.succ.val ∧ p k) =
      if p j then insert j s else s := by
    ext k
    simp [s]
    split <;> grind
  unfold count
  rw [he]
  have hn : j ∉ s := by simp [s]
  split <;> simp_all [s, Finset.card_insert_of_notMem]

variable {V W} {w : Equiv.Perm (Fin n)}

lemma dimension (hw : sameBasis V W w) (i j : Fin (n+1)) :
    finrank F (V.space i ⊓ W.space j : Submodule F (Fin n → F)) =
      count (fun k => (w k).val < i.val) j := by
  obtain ⟨b, hv, hu⟩ := hw
  let s := Finset.univ.filter fun k : Fin n => k.val < j.val ∧ (w k).val < i.val
  have he : V.space i ⊓ W.space j = Submodule.span F ((b ∘ w) '' (s : Set (Fin n))) := by
    rw [hv, hu, Set.image_comp, Set.image_comp]
    ext x
    rw [Submodule.mem_inf, Basis.mem_span_image, Basis.mem_span_image, Basis.mem_span_image,
      ← Set.subset_inter_iff]
    apply iff_of_eq; congr 1
    ext k
    simp [s, Equiv.image_eq_preimage_symm, and_comm]
  rw [he, Set.image_eq_range]
  have hi := (b.linearIndependent.comp w w.injective).comp (fun k : ↥s => k.1) Subtype.val_injective
  exact (finrank_span_eq_card hi).trans (Fintype.card_coe _)

theorem flags (V W : Flag F n) : ∃! w, sameBasis V W w := by
  obtain ⟨w, hw⟩ := common V W
  refine ⟨w, hw, fun v hv => ?_⟩
  ext j
  have test (i : Fin (n+1)) : (v j).val < i.val ↔ (w j).val < i.val := by
    rw [← jump (fun k => (v k).val < i.val) j, ← jump (fun k => (w k).val < i.val) j,
      ← dimension hv, ← dimension hv, ← dimension hw, ← dimension hw]
  exact le_antisymm (Nat.le_of_lt_succ ((test (w j).succ).mpr (Nat.lt_succ_self _)))
    (Nat.le_of_lt_succ ((test (v j).succ).mp (Nat.lt_succ_self _)))

lemma cols (g : GL (Fin n) F) (i : Fin (n+1)) :
    (g • std F n).space i = Submodule.span F (g.val.col '' {k : Fin n | k.val < i.val}) := by
  rw [smul_space]
  change (stdSpace F n i.val).map _ = _
  rw [stdSpace, Submodule.map_span, ← Set.image_comp]
  congr 2
  funext k
  change g.val *ᵥ Pi.single k 1 = g.val.col k
  rw [Matrix.mulVec_single_one]

lemma permCols (g : GL (Fin n) F) (w : Equiv.Perm (Fin n)) :
    (g * P F w).val.col = g.val.col ∘ w := by
  funext i j
  change (g.val * (P F w).val) j i = g.val j (w i)
  simp [Matrix.mul_apply, P_apply]

lemma orbit : sameBasis V W w ↔
    ∃ h : GL (Fin n) F, h • std F n = V ∧ (h * P F w) • std F n = W := by
  constructor
  · rintro ⟨b, hv, hu⟩
    have hg : IsUnit (Matrix.of fun i j => b j i) := linearIndependent_col_iff_isUnit.mp b.linearIndependent
    refine ⟨hg.unit, CompleteFlag.ext (funext fun i => ?_), CompleteFlag.ext (funext fun j => ?_)⟩
    · rw [cols, hv]; rfl
    · rw [cols, permCols, hu]; rfl
  · rintro ⟨h, rfl, rfl⟩
    have hi := linearIndependent_col_iff_isUnit.mpr h.isUnit
    have hs : ⊤ ≤ Submodule.span F (Set.range h.val.col) := by
      rw [← topSpace (h • std F n), cols]
      exact Submodule.span_mono (Set.image_subset_range _ _)
    refine ⟨Basis.mk hi hs, fun i => ?_, fun j => ?_⟩
    · rw [cols, Basis.coe_mk]
    · rw [cols, permCols, Basis.coe_mk]

lemma cell_iff (g : GL (Fin n) F) : g ∈ cell F w ↔ sameBasis (std F n) (g • std F n) w := by
  rw [orbit]
  constructor
  · rintro ⟨b, hb, c, hc, rfl⟩
    exact ⟨b, smul_std_iff.mpr hb, by rw [mul_smul (b * _), smul_std_iff.mpr hc]⟩
  · rintro ⟨b, hb, he⟩
    refine ⟨b, smul_std_iff.mp hb, (b * P F w)⁻¹ * g, smul_std_iff.mp ?_, by group⟩
    rw [mul_smul, ← he, inv_smul_smul]

theorem partition (g : GL (Fin n) F) : ∃! w : Equiv.Perm (Fin n), g ∈ cell F w := by
  simp_rw [cell_iff]
  exact flags _ _

theorem number (F : Type*) [Field F] (n : ℕ) :
    Nat.card (Set.range (cell F (n := n))) = n.factorial := by
  have hinj : Function.Injective (cell F (n := n)) := by
    intro w v h
    have hm : P F w ∈ cell F w := ⟨1, (B F n).one_mem, 1, (B F n).one_mem, by simp⟩
    exact (partition (P F w)).unique hm (h ▸ hm)
  rw [← Nat.card_congr (Equiv.ofInjective _ hinj), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

theorem orbits (V W : Flag F n) :
    ∃! w : Equiv.Perm (Fin n), (V,W) ∈ MulAction.orbit (GL (Fin n) F)
      (std F n, P F w • std F n) := by
  have he (v : Equiv.Perm (Fin n)) :
      (V,W) ∈ MulAction.orbit (GL (Fin n) F) (std F n, P F v • std F n) ↔ sameBasis V W v := by
    simp only [MulAction.mem_orbit_iff, orbit, mul_smul, Prod.smul_mk, Prod.mk.injEq]
  simp_rw [he]
  exact flags V W

variable {g : GL (Fin n) F}

theorem intersection (hg : g ∈ cell F w) (i j : Fin (n+1)) :
    finrank F ((std F n).space i ⊓ (g • std F n).space j : Submodule F (Fin n → F)) =
      count (fun k => (w k).val < i.val) j := dimension ((cell_iff g).mp hg) i j

def corner (g : GL (Fin n) F) (i : Fin n) (j : Fin (n+1)) :=
  (g.val.submatrix (fun k : {k : Fin n // i ≤ k} => k.1)
    (fun k : {k : Fin n // k.val < j.val} => k.1)).rank

lemma nullity (g : GL (Fin n) F) (i : Fin n) (j : Fin (n+1)) :
    corner g i j + finrank F ((std F n).space i.castSucc ⊓ (g • std F n).space j :
      Submodule F (Fin n → F)) = j.val := by
  let U := (g • std F n).space j
  let p := LinearMap.funLeft F F (fun k : {k : Fin n // i ≤ k} => k.1)
  have hk : p.ker = (std F n).space i.castSucc := by
    ext x
    change p x = 0 ↔ x ∈ stdSpace F n i.val
    rw [mem_stdSpace]
    exact ⟨fun h k hk => congrFun h ⟨k, hk⟩, fun h => funext fun k => h k.1 k.2⟩
  have hr : finrank F (U.map p) = corner g i j := by
    unfold U corner
    rw [cols, Submodule.map_span, ← Set.image_comp, Set.image_eq_range,
      ← Matrix.finrank_span_range_col]
    rfl
  have ht := (p.domRestrict U).finrank_range_add_finrank_ker
  have he := (Submodule.equivMapOfInjective U.subtype U.subtype_injective
    (p.domRestrict U).ker).finrank_eq
  rw [LinearMap.range_domRestrict, hr, he, LinearMap.ker_domRestrict,
    Submodule.map_comap_eq, Submodule.range_subtype, hk, inf_comm] at ht
  exact ht.trans ((g • std F n).finrank_space j)

theorem ranks (hg : g ∈ cell F w) (i : Fin n) (j : Fin (n+1)) :
    corner g i j = count (fun k => i ≤ w k) j := by
  have ht := nullity g i j
  rw [intersection hg] at ht
  let s := Finset.univ.filter fun k : Fin n => k.val < j.val
  have hs : s.card = j.val := by
    have := intersection hg (Fin.last n) j
    rw [topSpace, top_inf_eq, (g • std F n).finrank_space] at this
    simpa [s, count] using this.symm
  have he := Finset.card_filter_add_card_filter_not (s := s) (fun k => i ≤ w k)
  rw [hs] at he
  simp only [s, Finset.filter_filter, not_le, Fin.lt_def] at he
  simp only [count, Fin.val_castSucc] at ht ⊢
  omega

theorem recover (hg : g ∈ cell F w) (j : Fin n) :
    IsGreatest {i | corner g i j.castSucc < corner g i j.succ} (w j) := by
  have he (i : Fin n) : corner g i j.castSucc < corner g i j.succ ↔ i ≤ w j := by
    rw [ranks hg, ranks hg, jump]
  exact ⟨(he _).mpr le_rfl, fun i h => (he i).mp h⟩

theorem same_cell (g h : GL (Fin n) F) :
    (∃ w, g ∈ cell F w ∧ h ∈ cell F w) ↔ ∀ i j, corner g i j = corner h i j := by
  constructor
  · rintro ⟨_, hg, hh⟩ i j
    rw [ranks hg, ranks hh]
  · intro he
    obtain ⟨v, hv, _⟩ := partition g
    obtain ⟨w, hw, _⟩ := partition h
    have ve : v = w := by
      apply Equiv.ext; intro j
      have h₁ := recover hv j
      simp_rw [he] at h₁
      exact h₁.unique (recover hw j)
    exact ⟨w, ve ▸ hv, hw⟩


theorem certificate (F : Type*) [Field F] (n : ℕ) :
    (∀ g : GL (Fin n) F, ∃! w, g ∈ cell F w) ∧
    Nat.card (Set.range (cell F (n := n))) = n.factorial ∧
    (∀ (g : GL (Fin n) F) w, g ∈ cell F w →
      (∀ i j, corner g i j = count (fun k => i ≤ w k) j) ∧
      (∀ j, IsGreatest {i | corner g i j.castSucc < corner g i j.succ} (w j)) ∧
      ∀ i j, finrank F ((std F n).space i ⊓ (g • std F n).space j : Submodule F (Fin n → F)) =
        count (fun k => (w k).val < i.val) j) ∧
    (∀ g h : GL (Fin n) F, (∃ w, g ∈ cell F w ∧ h ∈ cell F w) ↔
      ∀ i j, corner g i j = corner h i j) ∧
    (∀ V W : Flag F n, ∃! w, sameBasis V W w) ∧
    ∀ V W : Flag F n, ∃! w : Equiv.Perm (Fin n), (V,W) ∈ MulAction.orbit (GL (Fin n) F)
      (std F n, P F w • std F n) :=
  ⟨partition, number F n, fun _ _ h => ⟨ranks h, recover h, intersection h⟩,
    same_cell, flags, orbits⟩

end Arche.Lessons.Astra.LinearBorelAndBruhat1.Bruhat
