import Mathlib

namespace Arche.Lessons.InfiniteSets.Countable

open Function Set
variable {X I : Type*}

private lemma pair : Injective (fun p : ℕ × ℕ => 2^p.1 * 3^p.2 : ℕ × ℕ → ℕ) := by
  rintro ⟨m,n⟩ ⟨a,b⟩ e
  have h := congrArg (fun z : ℕ => z.factorization 2) e
  have k := congrArg (fun z : ℕ => z.factorization 3) e
  simp [Nat.factorization_mul,Nat.factorization_pow,Nat.prime_two.factorization,
    Nat.prime_three.factorization] at h k
  exact Prod.ext h k

private lemma product {Y : Type*} [Countable X] [Countable Y] : Countable (X × Y) := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat X
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat Y
  exact (pair.comp (hf.prodMap hg)).countable

private lemma powers [Countable X] (n : ℕ) : Countable (Fin n → X) := by
  induction n with
  | zero => infer_instance
  | succ n ih =>
    let : Countable (X × (Fin n → X)) := product
    exact (Fin.consEquiv (fun _ : Fin (n+1) => X)).surjective.countable

private lemma rows [Countable I] (s : I → Set X) (h : ∀ i, (s i).Countable) :
    (⋃ i, s i).Countable := by
  let J := {i // (s i).Nonempty}
  by_cases hj : Nonempty J
  · obtain ⟨e,he⟩ := exists_surjective_nat J
    choose f hf using fun m => (Set.countable_iff_exists_surjective (e m).property).mp (h _)
    let : Countable (ℕ × ℕ) := pair.countable
    apply (countable_range (fun p : ℕ × ℕ => (f p.1 p.2).val)).mono
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨m,hm⟩ := he ⟨i,x,hi⟩
    have t : x ∈ s (e m).val := by rw [hm]; exact hi
    obtain ⟨n,hn⟩ := hf m ⟨x,t⟩
    exact ⟨(m,n),congrArg Subtype.val hn⟩
  · apply countable_empty.mono
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact (hj ⟨⟨i,x,hi⟩⟩).elim

private lemma sequences [Countable X] : Countable (List X) ∧ Countable (Finset X) := by
  classical
  have c : Countable (List X) := by
    rw [← countable_univ_iff]
    apply (rows (fun n => range (List.ofFn (α := X) (n := n))) (fun n => by
      let := powers (X := X) n
      exact countable_range _)).mono
    intro l _
    exact mem_iUnion.mpr ⟨l.length,l.get,List.ofFn_get l⟩
  exact ⟨c,Surjective.countable (f := List.toFinset) (fun s => ⟨s.toList,by simp⟩)⟩

private lemma fractions : Countable ℤ ∧ Countable ℚ := by
  have z : Countable ℤ := by
    rw [← countable_univ_iff]
    apply ((countable_range Int.ofNat).union (countable_range Int.negSucc)).mono
    rintro (n|n) _
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  refine ⟨z,?_⟩
  rw [← countable_univ_iff]
  apply (rows (fun n : ℕ => range (fun p : ℤ => (p : ℚ) / ↑(n+1))) (fun _ =>
    countable_range _)).mono
  intro q _
  exact mem_iUnion.mpr ⟨q.den-1,q.num,by rw [Nat.sub_add_cancel q.den_pos]; exact q.num_div_den⟩

/-- set.size.countable-union.proof — prime codes, row enumerations, lists and fractions. -/
theorem catalogue {Y : Type*} :
    Countable (ℕ × ℕ) ∧ (∀ n, Countable (Fin n → ℕ)) ∧
    (Countable I → ∀ s : I → Set Y, (∀ i, (s i).Countable) → (⋃ i, s i).Countable) ∧
    (Countable X → Countable (List X) ∧ Countable (Finset X)) ∧ Countable ℤ ∧ Countable ℚ :=
  ⟨pair.countable,powers,fun _ => rows,fun _ => sequences,fractions⟩

private lemma fresh [Infinite X] : Nonempty (ℕ ↪ X) := by
  classical
  choose c hc using (Infinite.exists_notMem_finset (α := X))
  let F : ℕ → Finset X := Nat.rec ∅ (fun _ t => insert (c t) t)
  have mono : Monotone F := monotone_nat_of_le_succ (fun i => Finset.subset_insert _ _)
  have diff {i j : ℕ} (h : i < j) : c (F i) ≠ c (F j) := by
    intro e
    apply hc (F j)
    rw [← e]
    exact mono h (Finset.mem_insert_self _ _)
  exact ⟨⟨fun i => c (F i),fun {i j} e => le_antisymm (le_of_not_gt fun h =>
    diff h e.symm) (le_of_not_gt fun h => diff h e)⟩⟩

private lemma shift (f : ℕ ↪ X) : Nonempty (Option X ≃ X) := by
  classical
  let g (x : X) := if h : x ∈ range f then f (h.choose+1) else x
  have next (n) : g (f n) = f (n+1) := by
    have h : f n ∈ range f := ⟨_,rfl⟩
    simp only [g,dite_eq_left h,f.injective h.choose_spec]
  have outside (x) (h : x ∉ range f) : g x = x := dite_eq_right h
  have misses (x) : g x ≠ f 0 := by
    by_cases h : x ∈ range f
    · obtain ⟨n,rfl⟩ := h; simp [next]
    · rw [outside _ h]; exact fun e => h ⟨0,e.symm⟩
  have inj : Injective g := by
    intro x y e
    by_cases h : x ∈ range f <;> by_cases k : y ∈ range f
    · obtain ⟨n,rfl⟩ := h; obtain ⟨m,rfl⟩ := k; simpa [next] using e
    · obtain ⟨n,rfl⟩ := h; rw [next,outside _ k] at e; exact (k ⟨_,e⟩).elim
    · obtain ⟨n,rfl⟩ := k; rw [next,outside _ h] at e; exact (h ⟨_,e.symm⟩).elim
    · rwa [outside _ h,outside _ k] at e
  refine ⟨Equiv.ofBijective (fun o => Option.elim o (f 0) g) ⟨?_,?_⟩⟩
  · rintro (_|x) (_|y) e
    · rfl
    · exact (misses y e.symm).elim
    · exact (misses x e).elim
    · exact congrArg some (inj e)
  · intro x
    by_cases h : x ∈ range f
    · obtain ⟨n,rfl⟩ := h
      cases n with
      | zero => exact ⟨none,rfl⟩
      | succ n => exact ⟨some (f n),next n⟩
    · exact ⟨some x,outside x h⟩

private lemma restrict (e : Option X ≃ X) : ∃ g : X → X, Injective g ∧ ¬ Surjective g :=
  ⟨e ∘ some,e.injective.comp (Option.some_injective X),fun h => by
    obtain ⟨x,hx⟩ := h (e none); cases e.injective hx⟩

/-- set.size.countable-subset.proof — Option adds a fresh point. -/
theorem hotel : (Infinite X → Nonempty (ℕ ↪ X) ∧ Nonempty (Option X ≃ X) ∧
    ∃ g : X → X, Injective g ∧ ¬ Surjective g) ∧
    (Finite X → IsEmpty (ℕ ↪ X) ∧ IsEmpty (Option X ≃ X) ∧
    ∀ g : X → X, Injective g → Surjective g) := by
  constructor
  · intro h
    obtain ⟨f⟩ := fresh (X := X)
    obtain ⟨e⟩ := shift f
    exact ⟨⟨f⟩,⟨e⟩,restrict e⟩
  · intro h
    have no (e : Option X ≃ X) : False := by
      obtain ⟨g,i,s⟩ := restrict e
      exact s (Finite.surjective_of_injective i)
    exact ⟨⟨fun f => (shift f).elim no⟩,⟨no⟩,fun _ => Finite.surjective_of_injective⟩


/-- set.size.countable-subset.proof — identify the extra point, including insertion of a member. -/
theorem insertion (s : Set X) (y : X) :
    (s.Infinite → Nonempty (ℕ ↪ s) ∧ Nonempty (↥(insert y s) ≃ s) ∧
      ∃ g : s → s, Injective g ∧ ¬ Surjective g) ∧
    (s.Finite → IsEmpty (ℕ ↪ s) ∧ (y ∉ s → IsEmpty (↥(insert y s) ≃ s)) ∧
      ∀ g : s → s, Injective g → Surjective g) := by
  classical
  have bridge (h : y ∉ s) : Nonempty (↥(insert y s) ≃ Option s) :=
    ⟨(Equiv.Set.insert h).trans (Equiv.optionEquivSumPUnit s).symm⟩
  constructor
  · intro hs
    obtain ⟨f,⟨e⟩,g⟩ := hotel.1 (infinite_coe_iff.mpr hs)
    refine ⟨f,?_,g⟩
    by_cases h : y ∈ s
    · exact ⟨Set.equivOfEq (insert_eq_of_mem h)⟩
    · exact ⟨(bridge h).some.trans e⟩
  · intro hs
    obtain ⟨f,no,g⟩ := hotel.2 hs.to_subtype
    exact ⟨f,fun h => ⟨fun e => no.false ((bridge h).some.symm.trans e)⟩,g⟩

end Arche.Lessons.InfiniteSets.Countable
