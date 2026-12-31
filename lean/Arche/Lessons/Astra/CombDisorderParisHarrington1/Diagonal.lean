import Arche.Lessons.Astra.CombDisorderParisHarrington1.Bridge

/-! Infinite thinning one minimum at a time, and the finite Kanamori–McAloon conclusion. -/

noncomputable section
namespace Arche.Lessons.Astra.CombDisorderParisHarrington1.Diagonal

open Finset
open scoped Classical
open Arche.Lessons.Next.N7Ramsey.Infinite (Large large_sets)
open Arche.Lessons.Astra.CombDisorderParisHarrington1 Arche.Lessons.Astra.CombDisorderParisHarrington1.Shared

open Arche.Lessons.Ramsey

variable {r q k : ℕ} {X : Set ℕ} {f : Finset ℕ → ℕ}

/-- Totalise the colouring outside its domain. On the sets in the theorem the truncation
has no effect, as checked below after selecting the increasing diagonal. -/
def paint (f : Finset ℕ → ℕ) (a : ℕ) (S : Finset ℕ) : Fin (a + 1) :=
  ⟨min (f (insert a S)) a, Nat.lt_succ_of_le (min_le_right _ _)⟩

def Stage (f : Finset ℕ → ℕ) (r a v : ℕ) (U : Set ℕ) : Prop :=
  (∀ y ∈ U, a < y) ∧ Hypergraph.Uniform (fun S => (paint f a S).val) (r-1) U v

lemma step (hr : 2 ≤ r) (f : Finset ℕ → ℕ) (T : Set ℕ) (ht : T.Infinite) :
    ∃ a ∈ T, ∃ v U, Set.Infinite U ∧ U ⊆ T ∧ a ∉ U ∧ Stage f r a v U := by
  let a := Nat.find ht.nonempty
  have ha : a ∈ T := Nat.find_spec ht.nonempty
  obtain ⟨U,hu,inf,v,h⟩ := Hypergraph.infinitePart (r-1) (by omega)
    (T \ {a}) (ht.sdiff (Set.finite_singleton a)) (paint f a)
  refine ⟨a,ha,v.val,U,inf,fun _ h => (hu h).1,fun h => (hu h).2 rfl,?_,?_⟩
  · intro y hy
    exact lt_of_le_of_ne (Nat.find_min' ht.nonempty (hu hy).1)
      (fun e => (hu hy).2 (Set.mem_singleton_iff.mpr e.symm))
  · intro S hs ns
    exact congrArg Fin.val (h S hs ns)

theorem infinite_sets (hr : 1 ≤ r) (inf : X.Infinite) (reg : Regressive X r f) :
    ∃ H ⊆ X, Set.Infinite H ∧ Agree H r f := by
  by_cases one : r = 1
  · subst r
    exact ⟨X,Set.Subset.rfl,inf,agree_one X f⟩
  obtain ⟨x,v,U,inj,mem,stages,later⟩ := Infinite.thin inf (Stage f r) (step (by omega) f)
  have strict : StrictMono x := fun i j ij => (stages i).1 _ (later i j ij)
  have sub : Set.range x ⊆ X := by
    rintro _ ⟨i,rfl⟩
    exact mem i
  have same (S : Finset ℕ) (hs : (S : Set ℕ) ⊆ Set.range x) (ns : S.card = r)
      (i : ℕ) (e : first S = x i) : f S = v i := by
    have ha := first_mem (card_pos.mp (show 0 < S.card by omega))
    have rest : (↑(S.erase (first S)) : Set ℕ) ⊆ U i := by
      intro y hy
      obtain ⟨j,rfl⟩ := hs (mem_of_mem_erase hy)
      have lt := lt_of_erase hy
      rw [e] at lt
      exact later i j (strict.lt_iff_lt.mp lt)
    have h := (stages i).2 _ rest (by rw [card_erase_of_mem ha,ns])
    have b := reg S (hs.trans sub) ns (first S) ha
    change min (f (insert (x i) (S.erase (first S)))) (x i) = v i at h
    rwa [← e, insert_erase ha, min_eq_left b] at h
  refine ⟨Set.range x,sub,Set.infinite_range_of_injective inj,?_⟩
  intro S T hs ht ns nt e
  obtain ⟨i,hi⟩ := hs (first_mem (card_pos.mp (show 0 < S.card by omega)))
  exact (same S hs ns i hi.symm).trans (same T ht nt i (e.symm.trans hi.symm)).symm

def FiniteConclusion (r q k : ℕ) : Prop :=
  ∃ N : ℕ, ∀ f : Fin q → Finset ℕ → ℕ, (∀ j, Regressive (Set.Icc 1 N) r (f j)) →
    ∃ H ⊆ Icc 1 N, H.card = k ∧ ∀ j, Agree H r (f j)

theorem finite_sets (hr : 1 ≤ r) (hq : 1 ≤ q) (_hk : 1 ≤ k) :
    FiniteConclusion r q k := by
  by_cases one : r = 1
  · subst r
    exact ⟨k,fun f _ => ⟨Icc 1 k, Subset.rfl, by simp, fun j => agree_one _ _⟩⟩
  let s := k + r
  let m := s + 2 * r + 2
  obtain ⟨N,hN⟩ := large_sets.1 (r+1) (3 ^ q + 1) m (by omega) (Nat.succ_pos _) (by dsimp [m]; omega)
  refine ⟨N,?_⟩
  intro f reg
  obtain ⟨H,nh,bound,agree⟩ := Bridge.certificate (r := r) (s := s) (by omega) hq
    (by dsimp [s]; omega) rfl hN f reg
  have enough : k < H.card := by dsimp [s] at nh; omega
  obtain ⟨K,hK,nk⟩ := exists_subset_card_eq enough.le
  refine ⟨K,?_,nk,fun j => (agree j).mono hK⟩
  intro x hx
  obtain ⟨lo,hi⟩ := bound x (hK hx)
  exact mem_Icc.mpr ⟨by omega,hi.le⟩

/-- The final warning in the statement. Taking the minimum itself precludes a single
value even on any r+1 elements, regardless of the choice of N. -/
theorem not_constant (hr : 1 ≤ r) (X : Set ℕ) :
    Regressive X r first ∧ ∀ H : Finset ℕ, H.card = r + 1 →
      ¬ ∃ v, Hypergraph.Uniform first r (H : Set ℕ) v := by
  refine ⟨fun _ _ _ _ h => first_le h, ?_⟩
  rintro H nh ⟨v,hv⟩
  have ha := first_mem (card_pos.mp (show 0 < H.card by omega))
  let T := H.erase (first H)
  have nt : T.card = r := by unfold T; rw [card_erase_of_mem ha,nh]; omega
  have ne := first_mem (card_pos.mp (show 0 < T.card by omega))
  have gap : first H < first T := lt_of_erase ne
  obtain ⟨U,hu,nu⟩ := exists_subset_card_eq (show r-1 ≤ T.card by omega)
  have lo : ∀ x ∈ U, first H < x := fun _ h => lt_of_erase (hu h)
  have out : first H ∉ U := fun h => lt_irrefl _ (lo _ h)
  have h₁ := hv (insert (first H) U)
    (insert_subset_iff.mpr ⟨ha,hu.trans (erase_subset _ _)⟩ : insert (first H) U ⊆ H)
    (by rw [card_insert_of_notMem out,nu]; omega)
  have h₂ := hv T (erase_subset _ _) nt
  rw [first_insert lo] at h₁
  exact gap.ne (h₁.trans h₂.symm)

/-- comb.disorder.regressive, both assertions and the limitation on a single value. -/
theorem certificate (r : ℕ) (hr : 1 ≤ r) :
    (∀ X : Set ℕ, (∀ x ∈ X, 1 ≤ x) → X.Infinite →
      ∀ f : Finset ℕ → ℕ, Regressive X r f → ∃ H ⊆ X, Set.Infinite H ∧ Agree H r f) ∧
    (∀ q k : ℕ, 1 ≤ q → 1 ≤ k → FiniteConclusion r q k) ∧
    (∀ N : ℕ, ∃ f : Finset ℕ → ℕ, Regressive (Set.Icc 1 N) r f ∧
      ∀ H ⊆ Icc 1 N, H.card = r + 1 → ¬ ∃ v, Hypergraph.Uniform f r (H : Set ℕ) v) := by
  refine ⟨fun _ _ inf _ reg => infinite_sets hr inf reg, fun _ _ => finite_sets hr, ?_⟩
  intro N
  have h := not_constant hr (Set.Icc 1 N)
  exact ⟨first,h.1,fun H _ => h.2 H⟩

end Arche.Lessons.Astra.CombDisorderParisHarrington1.Diagonal
