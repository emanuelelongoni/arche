import Mathlib
import Arche.Lessons.Simplicial.Chains

noncomputable section
namespace Arche.Lessons.Simplicial.Skeleton
open Arche.Lessons.Simplicial.Chains
variable (R : Type) [CommRing R] {n : ℕ} (a : Fin n) (k : ℕ)

def sk (n k : ℕ) : Complex (Fin n) :=
  ⟨{s | s.card ≤ k+1}, by simp, fun h g => (Finset.card_le_card g).trans h⟩

lemma high {j : ℕ} (h : k+1 < j) : C R (sk n k) j = ⊥ := by
  rw [← span_faces]
  have e : IsEmpty (Face (sk n k) j) := ⟨fun s =>
    h.not_ge (s.property.2 ▸ (show s.val.card ≤ k+1 from s.property.1))⟩
  simp

abbrev idx := ↥((Finset.univ.erase a).powersetCard (k+1))
def coneFace (s : idx a k) := insert a s.val

lemma size (s : idx a k) : (coneFace a k s).card = k+2 := by
  obtain ⟨h,g⟩ := Finset.mem_powersetCard.mp s.property
  exact (Finset.card_insert_of_notMem (fun ha => (Finset.mem_erase.mp (h ha)).1 rfl)).trans
    (congrArg Nat.succ g)

lemma small : C R (simplex (Finset.univ : Finset (Fin n))) (k+1) ≤ C R (sk n k) (k+1) := by
  rw [← span_faces]
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl⟩
  have m := basis_mem R (K := sk n k) (s := s.val) s.property.2.le
  rw [s.property.2] at m
  exact m

def cycles (s : idx a k) : Z R (sk n k) true (k+1) := by
  refine ⟨d R (basis R (coneFace a k s)), small R k ?_, ?_⟩
  · have h := basis_mem R (K := simplex Finset.univ) (s := coneFace a k s)
      (Finset.subset_univ _)
    rw [size] at h
    exact d_mem R h
  · apply LinearMap.mem_ker.mpr
    rw [diff, ite_eq_left (Or.inl rfl)]
    exact CliffordAlgebra.contractLeft_contractLeft _ _

lemma independent : LinearIndependent R (cycles R a k) := by
  apply LinearIndependent.of_comp (Z R (sk n k) true (k+1)).subtype
  apply LinearIndependent.of_comp (LinearMap.mulLeft R (vtx R a))
  have eq : (LinearMap.mulLeft R (vtx R a)) ∘
      ((Z R (sk n k) true (k+1)).subtype ∘ cycles R a k) = basis R ∘ coneFace a k := by
    funext s
    change vtx R a * d R (basis R (coneFace a k s)) = _
    have z : vtx R a * basis R (coneFace a k s) = 0 := by
      rw [canonical, ← word]
      apply word_zero
      simp only [List.nodup_cons, ← List.mem_toFinset, ordered_set, coneFace,
        Finset.mem_insert_self, not_true_eq_false, false_and, not_false_eq_true]
    exact (sub_eq_zero.mp ((d_join R a _).symm.trans (by rw [z,map_zero]))).symm
  rw [eq]
  apply (basis R).linearIndependent.comp
  intro s t e
  have rem (u : idx a k) : (coneFace a k u).erase a = u.val :=
    Finset.erase_insert (fun h => (Finset.mem_erase.mp
      ((Finset.mem_powersetCard.mp u.property).1 h)).1 rfl)
  exact Subtype.ext (by rw [← rem s, ← rem t, e])

lemma spanning : ⊤ ≤ Submodule.span R (Set.range (cycles R a k)) := by
  intro x _
  let f := (Z R (sk n k) true (k+1)).subtype
  suffices f x ∈ (Submodule.span R (Set.range (cycles R a k))).map f by
    obtain ⟨y,hy,e⟩ := this
    exact (show y = x from Subtype.val_injective e) ▸ hy
  rw [Submodule.map_span, ← Set.range_comp]
  have dx : d R x.val = 0 := by simpa [LinearMap.mem_ker,diff] using x.property.2
  have e : f x = d R (vtx R a * x.val) := by rw [d_join, dx,mul_zero,sub_zero]; rfl
  rw [e]
  have hx : x.val ∈ C R (sk n k) (k+1) := x.property.1
  rw [← span_faces] at hx
  generalize x.val = y at hx ⊢
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ u v => rw [mul_add,map_add]; exact Submodule.add_mem _ u v
  | smul r x _ u => rw [mul_smul_comm,map_smul]; exact Submodule.smul_mem _ r u
  | mem y hy =>
    obtain ⟨s,rfl⟩ := hy
    dsimp only
    rw [canonical, ← word]
    by_cases hn : (a :: ordered s.val).Nodup
    · have ha : a ∉ s.val := by
        simpa only [← List.mem_toFinset, ordered_set] using (List.nodup_cons.mp hn).1
      let t : idx a k := ⟨s.val, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_erase.mpr ⟨Finset.subset_univ _,ha⟩,s.property.2⟩⟩
      have m : d R (basis R (insert a s.val)) ∈ Submodule.span R (Set.range (f ∘ cycles R a k)) :=
        Submodule.subset_span ⟨t,rfl⟩
      rcases oriented R hn with g|g
      · rwa [g,List.toFinset_cons,ordered_set]
      · rw [g,List.toFinset_cons,ordered_set,map_neg]; exact Submodule.neg_mem _ m
    · simp [word_zero R hn]

/-- x.top.simplicial.skeleton.solution. The index j counts vertices, including augmentation. -/
theorem skeleton (hn : k < n) :
    (∀ j, j ≠ k+1 → Subsingleton (H R (sk n k) true j)) ∧
    Nonempty (Module.Basis (Fin ((n-1).choose (k+1))) R (H R (sk n k) true (k+1))) := by
  let b : Fin n := ⟨0,by omega⟩
  constructor
  · intro j hj
    suffices ∀ x : H R (sk n k) true j, x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      rw [Submodule.Quotient.mk_eq_zero]
      rcases lt_or_gt_of_ne hj with h|h
      · have dx : d R x.val = 0 := by simpa [LinearMap.mem_ker,diff] using x.property.2
        refine ⟨vtx R b * x.val, join_mem R b (K := sk n k) (fun s _ hs =>
          (Finset.card_insert_le _ _).trans (by omega)) x.property.1, ?_⟩
        simp [diff,d_join,dx]
      · have g : x.val ∈ C R (sk n k) j := x.property.1
        rw [high R k h,Submodule.mem_bot] at g
        rw [show x = 0 from Subtype.ext g]
        exact Submodule.zero_mem _
  · have z : (B R (sk n k) true (k+1)).comap (Z R (sk n k) true (k+1)).subtype = ⊥ := by
      simp [B, high R k (Nat.lt_succ_self _)]
    have c : Fintype.card (idx b k) = (n-1).choose (k+1) := by
      unfold idx
      rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp
    exact ⟨((Module.Basis.mk (independent R b k) (spanning R b k)).map
      (Submodule.quotEquivOfEqBot _ z).symm).reindex (Fintype.equivFinOfCardEq c)⟩
end Arche.Lessons.Simplicial.Skeleton
