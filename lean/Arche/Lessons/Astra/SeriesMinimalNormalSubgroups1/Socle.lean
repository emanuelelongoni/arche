import Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Orbit

namespace Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Socle
open Arche.Lessons.Products.InternalDirectProduct
open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.SimplePowers
open Arche.Lessons.GroupSeries.NormalSubgroupsOfSimpleProducts

variable {G : Type*} [Group G]

def soc (G : Type*) [Group G] := ⨆ M : Subgroup G, ⨆ _ : MinimalNormal M, M

lemma below {M : Subgroup G} (h : MinimalNormal M) : M ≤ soc G :=
  le_iSup₂ (f := fun M (_ : MinimalNormal M) => M) M h

lemma fixed : (soc G).Characteristic := by
  apply Subgroup.characteristic_iff_le_comap.mpr
  intro e
  refine iSup₂_le fun M h => ?_
  exact Subgroup.map_le_iff_le_comap.mp (below (Find.transport e h))

lemma keep (s : Finset (Subgroup G)) (hs : ∀ M ∈ s, MinimalNormal M) :
    ∃ (r : ℕ) (H : ℕ → Subgroup G), (∀ i, (H i).Normal) ∧
      (∀ i < r, MinimalNormal (H i)) ∧ (∀ i < r, prefixJoin H i ⊓ H i = ⊥) ∧
      prefixJoin H r = ⨆ M ∈ s, M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0,fun _ => ⊥,fun _ => by dsimp; infer_instance, by simp, by simp, by simp [prefixJoin]⟩
  | @insert M s _ ih =>
    have hM := hs M (Finset.mem_insert_self _ _)
    obtain ⟨r,H,n,m,d,e⟩ := ih (fun L h => hs _ (Finset.mem_insert_of_mem h))
    rw [Finset.iSup_insert] 
    by_cases le : M ≤ prefixJoin H r
    · exact ⟨r,H,n,m,d,by rw [← e, sup_eq_right.mpr le]⟩
    let : M.Normal := hM.1
    let : ∀ i : Fin r, (H i.val).Normal := fun i => n _
    have dis := (hM.2.2 (prefixJoin H r ⊓ M) (by unfold prefixJoin; infer_instance)
      inf_le_right).resolve_right fun eq => le (eq.ge.trans inf_le_left)
    let K := Function.update H r M
    have eq (i : ℕ) (hi : i ≤ r) : prefixJoin K i = prefixJoin H i := by
      unfold prefixJoin
      exact iSup_congr fun j => Function.update_of_ne (show j.val ≠ r by omega) _ _
    refine ⟨r+1,K,?_,?_,?_,?_⟩
    · intro i
      by_cases he : i = r
      · simpa [K,he] using hM.1
      · simpa [K,he] using n i
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · simpa [K,lt.ne] using m i lt
      · simpa [K] using hM
    · intro i hi
      rw [eq i (by omega)]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · simpa [K,lt.ne] using d i lt
      · simpa [K] using dis
    · rw [prefixJoinSucc,eq _ le_rfl,e,sup_comm]
      simp [K]
def Decomposition (G : Type*) [Group G] : Prop :=
  ∃ (r : ℕ) (M : Fin r → Subgroup G), (∀ i, MinimalNormal (M i)) ∧
    (∃ e : (∀ i, M i) ≃* soc G, ∀ x, (e x : G) = (List.ofFn fun i => (x i : G)).prod) ∧
    ∃ (k : Fin r → ℕ) (T : ∀ i, Fin (k i + 1) → Subgroup (M i))
      (ht : ∀ i, IsInternalProduct (T i)), (∀ i j, IsSimpleGroup (T i j)) ∧
      ∃ f : (∀ i, ∀ j, T i j) ≃* soc G, ∀ x,
        (f x : G) = (List.ofFn fun i => (multiply (ht i) (x i) : G)).prod

lemma smaller [Finite G] (M : Subgroup G) (hm : MinimalNormal M) :
    ∃ (k : ℕ) (T : Fin (k+1) → Subgroup M), IsInternalProduct T ∧
      ∀ i, IsSimpleGroup (T i) := by
  let : M.Normal := hm.1
  obtain ⟨S,hs,simple,_⟩ := (Orbit.conjugates M hm).1
  obtain ⟨_,k,g,_,ht,_⟩ := Orbit.minimal_normal M hm S hs
  exact ⟨k,_,ht,fun i => (Orbit.iso (MulAut.conjNormal (H := M)) S (g i)).symm.isSimpleGroup⟩

lemma decompose [Finite G] : Decomposition G := by
  classical
  let s := (Set.toFinite {M : Subgroup G | MinimalNormal M}).toFinset
  have mem (M : Subgroup G) : M ∈ s ↔ MinimalNormal M := Set.Finite.mem_toFinset _
  obtain ⟨r,H,n,m,d,e⟩ := keep s fun M h => (mem M).mp h
  have eq : prefixJoin H r = soc G := by
    rw [e]
    simp only [mem, soc]
  obtain ⟨φ,hφ⟩ := orderedPrefixIsoByInduction H n r d
  let M (i : Fin r) := H i.val
  let ψ := φ.trans (MulEquiv.subgroupCongr eq)
  choose k T ht hs using fun i : Fin r => smaller (M i) (m i.val i.isLt)
  exact ⟨r,M,fun i => m _ i.isLt,⟨ψ,hφ⟩,k,T,ht,hs,
    (MulEquiv.piCongrRight fun i => multiply (ht i)).trans ψ,
    fun x => hφ (fun i => multiply (ht i) (x i))⟩

theorem socle (G : Type*) [Group G] :
    (soc G).Characteristic ∧ ((∀ M : Subgroup G, ¬MinimalNormal M) → soc G = ⊥) ∧
    (Finite G → Decomposition G ∧ (∀ L : Subgroup G, L.Normal → L ≠ ⊥ → L ⊓ soc G ≠ ⊥) ∧
      (Nontrivial G → soc G ≠ ⊥)) := by
  refine ⟨fixed, fun h => eq_bot_iff.mpr (iSup₂_le fun M hm => (h M hm).elim), fun fin => ?_⟩
  have ess (L : Subgroup G) (n : L.Normal) (ne : L ≠ ⊥) : L ⊓ soc G ≠ ⊥ := by
    obtain ⟨M,hm,le⟩ := Find.least L n ne
    exact fun eq => hm.2.1 (eq_bot_iff.mpr ((le_inf le (below hm)).trans_eq eq))
  exact ⟨decompose,ess,fun _ => by simpa using ess ⊤ inferInstance top_ne_bot⟩

end Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Socle
