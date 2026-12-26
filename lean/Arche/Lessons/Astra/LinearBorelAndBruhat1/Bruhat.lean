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

#check LinearMap.ker_domRestrict
#check LinearMap.range_domRestrict
#check Submodule.map_comap_eq
#check Submodule.finrank_map_eq_of_injective
#check Finset.card_filter_add_card_filter_not
#check Set.image_eq_range
#check Basis.mk_apply
