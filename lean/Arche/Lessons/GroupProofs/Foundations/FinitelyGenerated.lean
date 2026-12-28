import Mathlib.GroupTheory.Finiteness
import Mathlib.Order.Zorn
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Tactic

/-!
# Finitely generated groups: finite parts of generating sets, and maximal subgroups

A maximal subgroup is a coatom of the lattice of subgroups: a proper subgroup `M` such that every
subgroup strictly above `M` is the whole group.
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.Foundations.FinitelyGenerated

universe u

/-- The cited description of a generated subgroup: its elements are the values of words. -/
theorem exists_word {G : Type*} [Group G] {X : Set G} {g : G} (hg : g ∈ Subgroup.closure X) :
    ∃ l : List G, (∀ y ∈ l, y ∈ X ∨ y⁻¹ ∈ X) ∧ l.prod = g := by
  rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at hg
  obtain ⟨l, hl, h⟩ := Submonoid.exists_list_of_mem_closure hg
  exact ⟨l, hl, h⟩

/-- The cited theorem that a finitely generated group is countable: there are countably many words. -/
theorem countable_of_fg {G : Type*} [Group G] (hG : Group.FG G) : Countable G := by
  obtain ⟨A, hA, hAfin⟩ := Group.fg_iff.1 hG
  have : Countable ↥{y : G | y ∈ A ∨ y⁻¹ ∈ A} :=
    (hAfin.countable.union (hAfin.countable.preimage inv_injective)).to_subtype
  refine Function.Surjective.countable
    (f := fun l : List ↥{y : G | y ∈ A ∨ y⁻¹ ∈ A} => (l.map Subtype.val).prod) fun g => ?_
  obtain ⟨l, hl, h⟩ := exists_word (hA ▸ Subgroup.mem_top g)
  refine ⟨l.attachWith _ hl, ?_⟩
  change (l.attachWith _ hl).unattach.prod = g
  rw [List.unattach_attachWith, h]

/-- `grp.foundations.finite-subset-generates.proof-collect-the-letters`. Write each of finitely many
generators as a word in `X`; the finite set `F` of letters that occur generates. A generating subset
of `F` with the fewest elements is irredundant. -/
theorem finite_subset_collect_the_letters {G : Type*} [Group G] (hG : Group.FG G) (X : Set G)
    (hX : Subgroup.closure X = ⊤) :
    (∃ F ⊆ X, F.Finite ∧ Subgroup.closure F = ⊤) ∧
      ∃ F ⊆ X, F.Finite ∧ Subgroup.closure F = ⊤ ∧ ∀ T, T ⊂ F → Subgroup.closure T ≠ ⊤ := by
  have part1 : ∃ F ⊆ X, F.Finite ∧ Subgroup.closure F = ⊤ := by
    obtain ⟨A, hA, hAfin⟩ := Group.fg_iff.1 hG
    -- a word in `X` for each element
    have hword : ∀ g : G, ∃ l : List G, (∀ y ∈ l, y ∈ X ∨ y⁻¹ ∈ X) ∧ l.prod = g := fun g =>
      exists_word (hX ▸ Subgroup.mem_top g)
    choose w hw hwg using hword
    let F : Set G := {x | x ∈ X ∧ ∃ g ∈ A, x ∈ w g ∨ x⁻¹ ∈ w g}
    have hFfin : F.Finite := by
      have h1 : (⋃ g ∈ A, ({x | x ∈ w g} ∪ {x | x⁻¹ ∈ w g})).Finite := by
        refine hAfin.biUnion fun g _ => (List.finite_toSet (w g)).union ?_
        exact (List.finite_toSet (w g)).preimage inv_injective.injOn
      refine h1.subset ?_
      rintro x ⟨_, g, hg, h⟩
      exact Set.mem_biUnion hg h
    refine ⟨F, fun x hx => hx.1, hFfin, ?_⟩
    have hgen : A ⊆ Subgroup.closure F := by
      intro g hg
      rw [← hwg g]
      refine Subgroup.list_prod_mem _ fun y hy => ?_
      rcases hw g y hy with h | h
      · exact Subgroup.subset_closure ⟨h, g, hg, Or.inl hy⟩
      · refine inv_mem_iff.1 (Subgroup.subset_closure ⟨h, g, hg, Or.inr ?_⟩)
        rwa [inv_inv]
    exact top_le_iff.1 (hA ▸ (Subgroup.closure_le _).2 hgen)
  refine ⟨part1, ?_⟩
  obtain ⟨F, hFX, hF, hFgen⟩ := part1
  obtain ⟨F₀, ⟨hF₀, hgen⟩, hmin⟩ := Set.exists_min_image
    {T : Set G | T ⊆ F ∧ Subgroup.closure T = ⊤} Set.ncard
    (hF.finite_subsets.subset fun T hT => hT.1) ⟨F, subset_rfl, hFgen⟩
  have hfin := hF.subset hF₀
  refine ⟨F₀, hF₀.trans hFX, hfin, hgen, fun T hT hTgen => ?_⟩
  exact absurd (hmin T ⟨hT.subset.trans hF₀, hTgen⟩) (not_le.2 (Set.ncard_lt_ncard hT hfin))

/-- The theorem on maximal subgroups: in a finitely generated group every proper subgroup lies in a
maximal one, so a nontrivial finitely generated group has a maximal subgroup; and every proper
subgroup of a finite group lies in a maximal one. -/
def HasMaximalSubgroups : Prop :=
  ∀ (G : Type u) [Group G],
    (Group.FG G → ∀ H : Subgroup G, H ≠ ⊤ → ∃ M : Subgroup G, IsCoatom M ∧ H ≤ M) ∧
    (Group.FG G → Nontrivial G → ∃ M : Subgroup G, IsCoatom M) ∧
    (Finite G → ∀ H : Subgroup G, H ≠ ⊤ → ∃ M : Subgroup G, IsCoatom M ∧ H ≤ M)

/-- The two particular cases: take `H` trivial, and generate a finite group by all its elements. -/
theorem of_main
    (h : ∀ (G : Type u) [Group G], Group.FG G → ∀ H : Subgroup G, H ≠ ⊤ →
      ∃ M : Subgroup G, IsCoatom M ∧ H ≤ M) : HasMaximalSubgroups.{u} := by
  intro G _
  refine ⟨h G, fun hG _ => ?_, fun _ => h G ?_⟩
  · obtain ⟨M, hM, _⟩ := h G hG ⊥ bot_ne_top
    exact ⟨M, hM⟩
  · exact Group.fg_iff.2 ⟨Set.univ, Subgroup.closure_univ, Set.finite_univ⟩

theorem maximal_by_zorn (G : Type u) [Group G] (hG : Group.FG G) (H : Subgroup G) (hH : H ≠ ⊤) :
    ∃ M : Subgroup G, IsCoatom M ∧ H ≤ M := by
  obtain ⟨A, hA, hAfin⟩ := Group.fg_iff.1 hG
  obtain ⟨M, hM⟩ := zorn_le₀ {K : Subgroup G | H ≤ K ∧ K ≠ ⊤} (by
    intro C hC hchain
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨H, ⟨le_rfl, hH⟩, by simp⟩
    -- the union of the chain is a subgroup
    have hU : ∀ x, x ∈ sSup C ↔ ∃ K ∈ C, x ∈ K := fun x =>
      Subgroup.mem_sSup_of_directedOn hne hchain.directedOn
    refine ⟨sSup C, ⟨?_, ?_⟩, fun K hK => le_sSup hK⟩
    · obtain ⟨K, hK⟩ := hne
      exact (hC hK).1.trans (le_sSup hK)
    · intro htop
      -- one member of the chain contains any finite set of elements of the union
      have hone : ∀ T : Set G, T.Finite → ∃ K ∈ C, T ⊆ K := by
        intro T hT
        induction T, hT using Set.Finite.induction_on with
        | empty =>
          obtain ⟨K, hK⟩ := hne
          exact ⟨K, hK, Set.empty_subset _⟩
        | @insert s T _ _ ih =>
          obtain ⟨K, hK, hTK⟩ := ih
          obtain ⟨L, hL, hsL⟩ := (hU s).1 (htop ▸ Subgroup.mem_top s)
          rcases hchain.total hK hL with h | h
          · exact ⟨L, hL, Set.insert_subset hsL (hTK.trans h)⟩
          · exact ⟨K, hK, Set.insert_subset (h hsL) hTK⟩
      obtain ⟨K, hK, hAK⟩ := hone A hAfin
      exact (hC hK).2 (top_le_iff.1 (hA ▸ (Subgroup.closure_le K).2 hAK)))
  refine ⟨M, ⟨hM.prop.2, fun K hMK => ?_⟩, hM.prop.1⟩
  by_contra hK
  exact hMK.not_ge (hM.le_of_ge ⟨hM.prop.1.trans hMK.le, hK⟩ hMK.le)

/-- `grp.foundations.finitely-generated-has-maximal.proof-union-of-chain-stays-proper`. Zorn's lemma
for the proper subgroups containing `H`: the union of a nonempty chain is a proper subgroup, because
one member would contain the finitely many generators. -/
theorem has_maximal_union_of_chain : HasMaximalSubgroups.{u} :=
  of_main maximal_by_zorn

open Classical in
/-- One step of the construction: adjoin `g` unless this gives the whole group. -/
noncomputable def step {G : Type u} [Group G] (K : Subgroup G) (g : G) : Subgroup G :=
  if Subgroup.closure ((K : Set G) ∪ {g}) ≠ ⊤ then Subgroup.closure ((K : Set G) ∪ {g}) else K

/-- The subgroups `H_0 = H`, `H_(k+1) = step H_k g_(k+1)`; the list is numbered from zero. -/
noncomputable def tower {G : Type u} [Group G] (H : Subgroup G) (g : ℕ → G) : ℕ → Subgroup G
  | 0 => H
  | k + 1 => step (tower H g k) (g k)

theorem le_step {G : Type u} [Group G] (K : Subgroup G) (g : G) : K ≤ step K g := by
  unfold step
  split_ifs
  · exact fun x hx => Subgroup.subset_closure (Or.inl hx)
  · exact le_rfl

theorem step_ne_top {G : Type u} [Group G] (K : Subgroup G) (g : G) (hK : K ≠ ⊤) :
    step K g ≠ ⊤ := by
  unfold step
  split_ifs with h
  · exact h
  · exact hK

theorem maximal_by_enumeration (G : Type u) [Group G] (hG : Group.FG G) (H : Subgroup G)
    (hH : H ≠ ⊤) : ∃ M : Subgroup G, IsCoatom M ∧ H ≤ M := by
  obtain ⟨A, hA, hAfin⟩ := Group.fg_iff.1 hG
  -- a finitely generated group is countable, so its elements can be listed
  have hcount : Countable G := countable_of_fg hG
  obtain ⟨g, hg⟩ := exists_surjective_nat G
  have hmono : Monotone (tower H g) := monotone_nat_of_le_succ fun k => le_step _ _
  have hproper : ∀ k, tower H g k ≠ ⊤ := by
    intro k
    induction k with
    | zero => exact hH
    | succ k ih => exact step_ne_top _ _ ih
  have hmem : ∀ x, x ∈ (⨆ k, tower H g k) ↔ ∃ k, x ∈ tower H g k := fun x =>
    Subgroup.mem_iSup_of_directed hmono.directed_le
  refine ⟨⨆ k, tower H g k, ⟨?_, ?_⟩, le_iSup (tower H g) 0⟩
  · intro htop
    have hall : ∀ s : G, ∃ k, s ∈ tower H g k := fun s => (hmem s).1 (htop ▸ Subgroup.mem_top s)
    choose k hk using hall
    -- the largest index needed for a generator
    obtain ⟨m, hm⟩ := (hAfin.image k).bddAbove
    refine hproper m (top_le_iff.1 (hA ▸ (Subgroup.closure_le _).2 fun s hs => ?_))
    exact hmono (hm ⟨s, hs, rfl⟩) (hk s)
  · intro K hMK
    obtain ⟨x, hxK, hxM⟩ := exists_mem_notMem_of_lt hMK
    obtain ⟨k, rfl⟩ := hg x
    have hrefused : Subgroup.closure ((tower H g k : Set G) ∪ {g k}) = ⊤ := by
      by_contra h
      apply hxM
      refine (hmem _).2 ⟨k + 1, ?_⟩
      change g k ∈ step (tower H g k) (g k)
      rw [step, ite_eq_left h]
      exact Subgroup.subset_closure (Or.inr rfl)
    refine top_le_iff.1 (hrefused ▸ (Subgroup.closure_le K).2 (Set.union_subset ?_ ?_))
    · exact (le_iSup (tower H g) k).trans hMK.le
    · exact Set.singleton_subset_iff.2 hxK

/-- `grp.foundations.finitely-generated-has-maximal.proof-enumerate-the-elements`. List the elements
and adjoin each one unless this gives the whole group; the union of the increasing subgroups is proper
by finite generation and maximal because every element outside it was refused. -/
theorem has_maximal_enumerate : HasMaximalSubgroups.{u} :=
  of_main maximal_by_enumeration

end Arche.Lessons.GroupProofs.Foundations.FinitelyGenerated
