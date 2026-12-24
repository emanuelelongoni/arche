import Mathlib

namespace Arche.Lessons.InfiniteSets.KonigSum

open Cardinal
universe u
variable {I : Type u} {X Y : I → Type u}

lemma missed {A B : Type u} (h : #A < #B) (f : A → B) :
    ∃ b, ∀ a, f a ≠ b := by
  by_contra! hn
  exact h.not_ge (mk_le_of_surjective (f := f) hn)

-- Step 1. Use the embeddings as inclusions and reserve a fresh coordinate value.
lemma singleCoordinate (h : ∀ i, #(X i) < #(Y i)) :
    Nonempty ((Σ i, X i) ↪ (∀ i, Y i)) := by
  classical
  let e (i : I) : X i ↪ Y i := Classical.choice (h i).le
  choose z hz using fun i => missed (h i) (e i)
  let g : (Σ i, X i) → ∀ i, Y i :=
    fun p => Function.update z p.1 (e p.1 p.2)
  have atIndex (i : I) (x : X i) : g ⟨i,x⟩ i = e i x := by simp [g]
  have elsewhere (i j : I) (x : X j) (hij : i ≠ j) :
      g ⟨j,x⟩ i = z i := by simp [g,hij]
  refine ⟨⟨g, ?_⟩⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  have hc := congrFun he i
  rw [atIndex] at hc
  have hij : i = j := by
    by_contra hn
    rw [elsewhere i j y hn] at hc
    exact hz i x hc
  subst j
  rw [atIndex] at hc
  rw [(e i).injective hc]

-- Step 2. A separate missed value for the diagonal of each proposed surjection.
lemma diagonal (h : ∀ i, #(X i) < #(Y i))
    (F : (Σ i, X i) → ∀ i, Y i) : ¬ Function.Surjective F := by
  choose y hy using fun i => missed (h i) (fun x => F ⟨i,x⟩ i)
  intro hs
  obtain ⟨⟨i,x⟩,he⟩ := hs y
  exact hy i x (congrFun he i)

/-- set.size.konig-sum.proof. Strict comparison by injection and diagonal omission. -/
theorem konig (h : ∀ i, #(X i) < #(Y i)) :
    #(Σ i, X i) < #(∀ i, Y i) := by
  have le : #(Σ i, X i) ≤ #(∀ i, Y i) := singleCoordinate h
  apply lt_of_le_of_ne le
  intro he
  obtain ⟨e⟩ := Cardinal.eq.mp he
  exact diagonal h e e.surjective

/-- set.size.konig-sum.proof. A countable cover of the reals has a full-sized member. -/
theorem realCover (A : ℕ → Set ℝ) (cover : ⋃ n, A n = Set.univ) :
    ∃ n, #(A n) = #ℝ := by
  by_contra! hn
  have small (n : ℕ) : #(A n) < #ℝ :=
    lt_of_le_of_ne (mk_set_le _) (hn n)
  have onto : Function.Surjective (fun p : Σ n, A n => p.2.val) := by
    intro x
    have hx : x ∈ ⋃ n, A n := by simp [cover]
    obtain ⟨n,h⟩ := Set.mem_iUnion.mp hx
    exact ⟨⟨n, x,h⟩,rfl⟩
  have bound : #ℝ < #(ℕ → ℝ) :=
    lt_of_le_of_lt (mk_le_of_surjective onto) (konig (Y := fun _ => ℝ) small)
  simp [mk_real, continuum_power_aleph0] at bound


/-- set.size.konig-sum.proof. The general inequality together with its real-line consequence. -/
theorem both :
    (∀ {J : Type u} {A B : J → Type u}, (∀ j, #(A j) < #(B j)) →
      #(Σ j, A j) < #(∀ j, B j)) ∧
    (∀ F : ℕ → Set ℝ, (⋃ n, F n) = Set.univ → ∃ n, #(F n) = #ℝ) :=
  ⟨fun h => konig h, realCover⟩

end Arche.Lessons.InfiniteSets.KonigSum
