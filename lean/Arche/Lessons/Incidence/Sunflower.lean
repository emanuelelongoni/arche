import Mathlib

open Finset
open scoped Pointwise Classical
namespace Arche.Lessons.Incidence.Sunflower
variable {α : Type*} [DecidableEq α]

def flower (F : Finset (Finset α)) (r : ℕ) :=
  ∃ D ⊆ F, D.card = r ∧ ∃ Y : Finset α, ∀ x ∈ D, ∀ y ∈ D, x ≠ y → x ∩ y = Y

def apart (D : Finset (Finset α)) :=
  ∀ x ∈ D, ∀ y ∈ D, x ≠ y → Disjoint x y

lemma emptyCore {D F : Finset (Finset α)} {r : ℕ} (sub : D ⊆ F)
    (sep : apart D) (big : r ≤ D.card) : flower F r := by
  obtain ⟨E,s,e⟩ := exists_subset_card_eq big
  exact ⟨E,s.trans sub,e,∅,fun x hx y hy ne =>
    disjoint_iff_inter_eq_empty.mp (sep x (s hx) y (s hy) ne)⟩

lemma popular (F : Finset (Finset α)) (k r : ℕ)
    (size : ∀ x ∈ F, x.card = k+1)
    (big : (k+1).factorial*(r-1)^(k+1) < F.card) (no : ¬ flower F r) :
    ∃ u, k.factorial*(r-1)^k < (F.filter fun x => u ∈ x).card := by
  let S := F.powerset.filter apart
  obtain ⟨D,d,mx⟩ := exists_max_image S card
    (show S.Nonempty from ⟨∅,by simp [S,apart]⟩)
  obtain ⟨s,sep⟩ := mem_filter.mp d
  have sub := mem_powerset.mp s
  have small : D.card < r := lt_of_not_ge (fun h => no (emptyCore sub sep h))
  let U := D.biUnion id
  have ub : U.card ≤ (r-1)*(k+1) := calc
    _ ≤ ∑ x ∈ D, x.card := card_biUnion_le
    _ = D.card*(k+1) := by
      rw [sum_congr rfl (fun x hx => size x (sub hx))]
      simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hits (x) (hx : x ∈ F) : ∃ u ∈ U, u ∈ x := by
    by_contra! miss
    have dis (y) (hy : y ∈ D) : Disjoint x y :=
      disjoint_left.mpr fun u hu hv => miss u (mem_biUnion.mpr ⟨y,hy,hv⟩) hu
    have out : x ∉ D := by
      intro h
      have e := disjoint_self.mp (dis x h)
      have := size x hx
      simp [e] at this
    have add : insert x D ∈ S := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx sub),?_⟩
      intro a ha b hb ne
      rcases mem_insert.mp ha with rfl|ia <;> rcases mem_insert.mp hb with rfl|ib
      · contradiction
      · exact dis _ ib
      · exact (dis _ ia).symm
      · exact sep _ ia _ ib ne
    simpa [card_insert_of_notMem out] using mx _ add
  let f (u : α) := F.filter fun x => u ∈ x
  have cov : F ⊆ U.biUnion f := by
    intro x hx
    obtain ⟨u,i,j⟩ := hits x hx
    exact mem_biUnion.mpr ⟨u,i,mem_filter.mpr ⟨hx,j⟩⟩
  by_contra! few
  apply big.not_ge
  calc
    _ ≤ ∑ u ∈ U, (f u).card := (card_le_card cov).trans card_biUnion_le
    _ ≤ ∑ _u ∈ U, k.factorial*(r-1)^k := sum_le_sum fun u _ => few u
    _ = U.card*(k.factorial*(r-1)^k) := by simp
    _ ≤ (r-1)*(k+1)*(k.factorial*(r-1)^k) := Nat.mul_le_mul_right _ ub
    _ = _ := by rw [Nat.factorial_succ,pow_succ]; ring

/-- comb.incidence.sunflower.proof. -/
theorem sunflower (F : Finset (Finset α)) (k r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r)
    (size : ∀ x ∈ F, x.card = k)
    (big : k.factorial*(r-1)^k < F.card) : flower F r := by
  induction k, hk using Nat.le_induction generalizing F with
  | base =>
    simp at big
    apply emptyCore (Subset.refl F) _ (by omega : r ≤ F.card)
    intro x hx y hy ne
    obtain ⟨a,rfl⟩ := card_eq_one.mp (size x hx)
    obtain ⟨b,rfl⟩ := card_eq_one.mp (size y hy)
    simpa using ne
  | succ k hk ih =>
    by_contra no
    obtain ⟨u,hu⟩ := popular F k r size big no
    let T := F.filter fun x => u ∈ x
    let E := T.image fun x => x.erase u
    have back (x) (hx : x ∈ T) : insert u (x.erase u) = x :=
      insert_erase (mem_filter.mp hx).2
    have cnt : E.card = T.card := by
      apply card_image_of_injOn
      intro x hx y hy eq
      exact (back x hx).symm.trans ((congrArg (insert u) eq).trans (back y hy))
    have reduced (x) (hx : x ∈ E) : x.card = k := by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨i,j⟩ := mem_filter.mp hy
      rw [card_erase_of_mem j,size y i,Nat.add_sub_cancel]
    obtain ⟨D,s,e,Y,core⟩ := ih E reduced (by rw [cnt]; exact hu)
    have lift (x) (hx : x ∈ D) : insert u x ∈ F ∧ u ∉ x := by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (s hx)
      rw [back y hy]
      exact ⟨(mem_filter.mp hy).1,notMem_erase _ _⟩
    apply no
    refine ⟨D.image (insert u),?_,?_,insert u Y,?_⟩
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact (lift x hx).1
    · rw [← e]
      apply card_image_of_injOn
      intro x hx y hy h
      simpa [(lift x hx).2,(lift y hy).2] using congrArg (fun z : Finset α => z.erase u) h
    · intro a ha b hb ne
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      rw [← core x hx y hy (fun eq => ne (congrArg (insert u) eq))]
      ext z
      simp only [mem_insert,mem_inter]
      tauto
/-- comb.incidence.sunflower.proof, allowing arbitrary families. -/
theorem arbitrary (F : Set (Finset α)) (k r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r)
    (size : ∀ x ∈ F, x.card = k)
    (big : ↑(k.factorial*(r-1)^k + 1) ≤ F.encard) :
    ∃ D : Finset (Finset α), ↑D ⊆ F ∧ D.card = r ∧
      ∃ Y : Finset α, ∀ x ∈ D, ∀ y ∈ D, x ≠ y → x ∩ y = Y := by
  obtain ⟨T,sub,e⟩ := Set.exists_subset_encard_eq big
  have ft : T.Finite := Set.finite_of_encard_eq_coe e
  have cnt : ft.toFinset.card = k.factorial*(r-1)^k + 1 := by
    rw [ft.encard_eq_coe_toFinset_card] at e
    exact_mod_cast e
  have s (x) (hx : x ∈ ft.toFinset) := sub (ft.mem_toFinset.mp hx)
  obtain ⟨D,d,h⟩ := sunflower ft.toFinset k r hk hr (fun x hx => size x (s x hx)) (by omega)
  exact ⟨D,fun x hx => s x (d hx),h⟩

end Arche.Lessons.Incidence.Sunflower
