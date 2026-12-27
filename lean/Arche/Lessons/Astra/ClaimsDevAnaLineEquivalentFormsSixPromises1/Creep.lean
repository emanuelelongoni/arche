import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaLineEquivalentFormsSixPromises1.Creep

open Set
variable {m : ℕ} (l r : Fin m → ℝ)

def can (s : ℝ) := s ≤ 1 ∧ ∃ i, s ∈ Ioo (l i) (r i)

def best (s : ℝ) (i : Fin m) :=
  s ∈ Ioo (l i) (r i) ∧ ∀ j, s ∈ Ioo (l j) (r j) → r j ≤ r i

def runs (s : ℕ → ℝ) :=
  s 0 = 0 ∧ ∀ n, can l r (s n) → ∃ i, best l r (s n) i ∧ s (n+1) = r i

theorem runnable : ∃ s, runs l r s := by
  classical
  have move (x : ℝ) : ∃ y, can l r x → ∃ i, best l r x i ∧ y = r i := by
    by_cases h : can l r x
    · let a := Finset.univ.filter fun i => x ∈ Ioo (l i) (r i)
      obtain ⟨i,hi⟩ := h.2
      obtain ⟨j,hj,hm⟩ := a.exists_max_image r ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
      exact ⟨r j, fun _ => ⟨j,⟨(Finset.mem_filter.mp hj).2, fun k hk =>
        hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)⟩,rfl⟩⟩
    · exact ⟨x, fun hx => (h hx).elim⟩
  choose step ok using move
  exact ⟨fun n => Nat.rec 0 (fun _ x => step x) n, rfl, fun n => ok _⟩

lemma stop (s : ℕ → ℝ) (hs : runs l r s) :
    ∃ n ≤ m, ¬ can l r (s n) := by
  by_contra! h
  choose i hi using fun n : Fin (m+1) => hs.2 n (h _ (by omega))
  have inc : StrictMono (fun n : Fin (m+1) => s (n.val+1)) := by
    intro a b ab
    change s (a.val+1) < s (b.val+1)
    have mono : StrictMonoOn s (Iic (m+1)) := by
      apply strictMonoOn_of_lt_succ ordConnected_Iic
      intro k _ _ hk
      change k+1 ≤ m+1 at hk
      obtain ⟨j,hj,e⟩ := hs.2 k (h k (by omega))
      change s k < s (k+1)
      rw [e]
      exact hj.1.2
    exact mono (mem_Iic.mpr (by omega)) (mem_Iic.mpr (by omega)) (by omega)
  have inj : Function.Injective i := fun a b eq =>
    inc.injective ((hi a).2.trans ((congrArg r eq).trans (hi b).2.symm))
  simpa using Fintype.card_le_of_injective i inj

/-- Every run including all ties. The endpoints after stopping are immaterial. -/
theorem certificate :
    (∃ s, runs l r s) ∧ ∀ s, runs l r s → ∃ n ≤ m,
      (∀ k < n, can l r (s k)) ∧ ¬ can l r (s n) ∧
      (∃ i : Fin n → Fin m, ∀ k : Fin n, best l r (s k.val) (i k) ∧ s (k.val+1) = r (i k)) ∧
      (s n ≤ 1 → IsLeast {x ∈ Icc (0:ℝ) 1 | ∀ j, x ∉ Ioo (l j) (r j)} (s n)) ∧
      (1 < s n → ∀ i : Fin n → Fin m,
        (∀ k : Fin n, best l r (s k.val) (i k) ∧ s (k.val+1) = r (i k)) →
        Icc (0:ℝ) 1 ⊆ ⋃ k, Ioo (l (i k)) (r (i k))) := by
  classical
  refine ⟨runnable l r,fun s hs => ?_⟩
  obtain ⟨m',hb,hhalt⟩ := stop l r s hs
  have ex : ∃ n, ¬ can l r (s n) := ⟨m',hhalt⟩
  let n := Nat.find ex
  have hn : n ≤ m := (Nat.find_min' ex hhalt).trans hb
  have endp : ¬ can l r (s n) := Nat.find_spec ex
  have go (k) (hk : k < n) : can l r (s k) := not_not.mp (Nat.find_min ex hk)
  have choices := fun k : Fin n => hs.2 k.val (go _ k.isLt)
  choose i hi using choices
  have swept (j : Fin n → Fin m)
      (hj : ∀ k : Fin n, best l r (s k.val) (j k) ∧ s (k.val+1) = r (j k))
      (k : ℕ) (hk : k ≤ n) :
      0 ≤ s k ∧ Ico (0:ℝ) (s k) ⊆ ⋃ t, Ioo (l (j t)) (r (j t)) := by
    induction k with
    | zero => simp [hs.1]
    | succ k ih =>
      obtain ⟨nn,cov⟩ := ih (by omega)
      let t : Fin n := ⟨k,hk⟩
      have mem : s k ∈ Ioo (l (j t)) (r (j t)) := (hj t).1.1
      rw [show s (k+1) = r (j t) from (hj t).2]
      refine ⟨nn.trans mem.2.le,fun x hx => ?_⟩
      rcases lt_or_ge x (s k) with h|h
      · exact cov ⟨hx.1,h⟩
      · exact mem_iUnion.mpr ⟨t,mem.1.trans_le h,hx.2⟩
  refine ⟨n,hn,go,endp,⟨i,hi⟩,?_,?_⟩
  · intro h
    obtain ⟨nn,cov⟩ := swept i hi n le_rfl
    refine ⟨⟨⟨nn,h⟩,fun j hj => endp ⟨h,j,hj⟩⟩,fun x hx => ?_⟩
    by_contra! lt
    obtain ⟨k,hk⟩ := mem_iUnion.mp (cov ⟨hx.1.1,lt⟩)
    exact hx.2 (i k) hk
  · intro h j hj x hx
    exact (swept j hj n le_rfl).2 ⟨hx.1,hx.2.trans_lt h⟩

end Arche.Lessons.Astra.ClaimsDevAnaLineEquivalentFormsSixPromises1.Creep
