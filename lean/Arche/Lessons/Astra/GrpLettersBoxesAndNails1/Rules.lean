import Arche.Lessons.Astra.GrpLettersBoxesAndNails1.Shared
import Arche.Lessons.Next.N2Letters.Nails

namespace Arche.Lessons.Astra.GrpLettersBoxesAndNails1.Rules

open Arche.Lessons.Next.N2Letters.Nails
variable {n : ℕ}
local notation "N" => Finset (Fin n)

lemma absorb {A B : N} (h : A ⊆ B) :
    (eraseNails B).comp (eraseNails A) = eraseNails B := by
  ext i
  by_cases hi : i ∈ A
  · simp [eraseNails, hi, h hi]
  · simp [eraseNails, hi]

theorem necessary (w : FreeGroup (Fin n)) (hw : w ≠ 1) : Good (fall w) := by
  have h0 : eraseNails (∅ : N) = MonoidHom.id _ := by ext; simp [eraseNails]
  have h1 : eraseNails (Finset.univ : N) = 1 := by ext; simp [eraseNails]
  refine ⟨by simpa [fall, h0], by simp [fall, h1], ?_⟩
  intro A ha B h
  change eraseNails A w = 1 at ha
  change eraseNails B w = 1
  rw [← absorb h, MonoidHom.comp_apply, ha, map_one]

def outside (F : Set N) : Set N :=
  {M | M ∉ F ∧ ∀ B, B ∉ F → M ⊆ B → B = M}

lemma extend {F : Set N} {A : N} (ha : A ∉ F) :
    ∃ M ∈ outside F, A ⊆ M := by
  let S : Set N := {B | B ∉ F ∧ A ⊆ B}
  obtain ⟨M, hM, hm⟩ := Set.Finite.exists_maximalFor id S (Set.toFinite S)
    ⟨A, ha, Finset.Subset.refl _⟩
  exact ⟨M, ⟨hM.1, fun B hb h => le_antisymm
    (hm (j := B) ⟨hb, hM.2.trans h⟩ h) h⟩, hM.2⟩

/-- Rename the recursive commutator to use exactly the nails outside M. -/
def Factor (M : N) (u : FreeGroup (Fin n)) : Prop :=
  ∃ (k : ℕ) (e : Fin (k+1) ≃ ↥(Mᶜ : N)),
    u = FreeGroup.map (fun j => (e j).val) (FreeGroup.mk (word k))

lemma factor_exists (M : N) (hM : M ≠ Finset.univ) : ∃ u, Factor M u := by
  have h : 0 < (Mᶜ : N).card := Finset.card_pos.mpr (by
    by_contra h
    exact hM (by simpa using h))
  let e := (finCongr (Nat.sub_add_cancel h)).trans (Mᶜ : N).equivFin.symm
  exact ⟨_, _, e, rfl⟩

lemma effect {M : N} {u : FreeGroup (Fin n)} (h : Factor M u) :
    u ≠ 1 ∧ ∀ A : N, eraseNails A u = if A ⊆ M then u else 1 := by
  obtain ⟨k, e, rfl⟩ := h
  let f : Fin (k+1) → Fin n := fun i => (e i).val
  have hf : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have hn := (nails.1 k).2.2
  refine ⟨fun he => hn.1 (FreeGroup.map_injective hf (he.trans (map_one _).symm)), ?_⟩
  intro A
  split
  · next h =>
      have eq : (eraseNails A).comp (FreeGroup.map f) = FreeGroup.map f := by
        ext i
        have hi : f i ∉ A := fun hi => Finset.mem_compl.mp (e i).property (h hi)
        simp [eraseNails, hi]
      exact DFunLike.congr_fun eq (FreeGroup.mk (word k))
  · next h =>
      obtain ⟨j, hj, hnj⟩ := Finset.not_subset.mp h
      obtain ⟨i, hi⟩ := e.surjective ⟨j, Finset.mem_compl.mpr hnj⟩
      have hfi : f i = j := congrArg Subtype.val hi
      have eq : (eraseNails A).comp (kill (f i)) = eraseNails A := by
        ext t
        by_cases ht : t = f i
        · subst t; simp [kill, eraseNails, hfi, hj]
        · simp [kill, ht]
      change eraseNails A (FreeGroup.map f _) = _
      rw [← eq, MonoidHom.comp_apply, kill_present hf, hn.2, map_one, map_one]


lemma all_one (L : List N) (g : N → FreeGroup (Fin n)) (h : ∀ M ∈ L, g M = 1) :
    (L.map g).prod = 1 := by
  apply List.prod_eq_one
  simpa using h

lemma one_left (L : List N) (g : N → FreeGroup (Fin n)) (M : N)
    (hd : L.Nodup) (hm : M ∈ L) (h : ∀ B ∈ L, B ≠ M → g B = 1) :
    (L.map g).prod = g M := by
  induction L with
  | nil => simp at hm
  | cons B L ih =>
    obtain ⟨hb, hd⟩ := List.nodup_cons.mp hd
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [all_one L g (fun C hc => h C (by simp [hc]) (by rintro rfl; contradiction)), mul_one]
    · rw [h B (by simp) (by rintro rfl; contradiction), one_mul]
      exact ih hd hm (fun C hc => h C (by simp [hc]))

/-- Any ordering of the maximal nonmembers and any ordering within each factor. -/
theorem product_rule {F : Set N} (hf : Good F)
    (L : List N) (hd : L.Nodup) (hl : ∀ M, M ∈ L ↔ M ∈ outside F)
    (u : N → FreeGroup (Fin n)) (hu : ∀ M ∈ L, Factor M (u M)) :
    fall (L.map u).prod = F := by
  ext A
  change eraseNails A (L.map u).prod = 1 ↔ _
  constructor
  · intro ha
    by_contra h
    obtain ⟨M, hm, ham⟩ := extend h
    have hml := (hl M).mpr hm
    have he : eraseNails M (L.map u).prod = 1 := by
      rw [← absorb ham, MonoidHom.comp_apply, ha, map_one]
    rw [map_list_prod, List.map_map, one_left L _ M hd hml] at he
    · simp only [Function.comp_apply, (effect (hu M hml)).2, ite_eq_left (Finset.Subset.refl _)] at he
      exact (effect (hu M hml)).1 he
    · intro B hb hne
      exact ((effect (hu B hb)).2 M).trans
        (ite_eq_right (fun hmb => hne (hm.2 B ((hl B).mp hb).1 hmb)))
  · intro ha
    rw [map_list_prod, List.map_map]
    apply all_one
    intro M hm
    exact ((effect (hu M hm)).2 A).trans
      (ite_eq_right (fun ham => ((hl M).mp hm).1 (hf.2.2 A ha M ham)))

theorem realize (F : Set N) (hf : Good F) : ∃ w, fall w = F := by
  classical
  let L := (outside F).toFinset.toList
  have hl : ∀ M, M ∈ L ↔ M ∈ outside F := by simp [L]
  have hx : ∀ M : N, ∃ u, M ∈ L → Factor M u := by
    intro M
    by_cases h : M ∈ L
    · obtain ⟨u, hu⟩ := factor_exists M (by
        rintro rfl
        exact ((hl _).mp h).1 hf.2.1)
      exact ⟨u, fun _ => hu⟩
    exact ⟨1, fun hh => (h hh).elim⟩
  choose u hu using hx
  exact ⟨_, product_rule hf L (Finset.nodup_toList _) hl u hu⟩

theorem certificate :
    (∀ w : FreeGroup (Fin n), w ≠ 1 → Good (fall w)) ∧
    (∀ F : Set N, Good F → ∃ w, fall w = F) ∧
    ∀ F : Set N, Good F → ∀ L : List N, L.Nodup → (∀ M, M ∈ L ↔ M ∈ outside F) →
      ∀ u : N → FreeGroup (Fin n), (∀ M ∈ L, Factor M (u M)) → fall (L.map u).prod = F :=
  ⟨necessary, realize, fun _ => product_rule⟩



def pairWord (a b : Fin 3) := commutator [(a,true)] [(b,true)]

theorem example_length :
    let s := pairWord 0 1 ++ pairWord 1 2 ++ pairWord 2 0
    s.length = 12 ∧ (FreeGroup.reduce s).length = 8 := by decide

end Arche.Lessons.Astra.GrpLettersBoxesAndNails1.Rules

