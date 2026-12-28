import Mathlib


namespace Arche.Lessons.Astra.ClaimsGrpFoundationsGeneratedSubgroup2.Words

open scoped Pointwise
variable {G K : Type*} [Group G] [Group K]

def products (A : Set G) := {x | ∃ l : List G, (∀ a ∈ l, a ∈ A) ∧ l.prod = x}

lemma words (S : Set G) :
    products (S ∪ S⁻¹) = (Subgroup.closure S : Set G) := by
  change products _ = ((Subgroup.closure S).toSubmonoid : Set G)
  rw [Subgroup.closure_toSubmonoid,Submonoid.closure_eq_image_prod]
  rfl

theorem words_are_the_smallest (S : Set G) :
    (∃ W : Subgroup G, (W : Set G) = products (S ∪ S⁻¹)) ∧
    S ⊆ products (S ∪ S⁻¹) ∧
    (∀ H : Subgroup G, S ⊆ H → products (S ∪ S⁻¹) ⊆ H) ∧
    products (S ∪ S⁻¹) = (Subgroup.closure S : Set G) := by
  rw [words]
  exact ⟨⟨_,rfl⟩,Subgroup.subset_closure,fun _ h => (Subgroup.closure_le _).mpr h,rfl⟩

def stage (S : Set G) : ℕ → Set G
  | 0 => {1}
  | k+1 => stage S k ∪ {x | ∃ y ∈ stage S k, ∃ s ∈ S ∪ S⁻¹, y*s = x}

lemma mono (S : Set G) : Monotone (stage S) :=
  monotone_nat_of_le_succ fun i => by rw [stage]; exact Set.subset_union_left

lemma lengthBound (S : Set G) (k : ℕ) (x : G) : x ∈ stage S k ↔
    ∃ l : List G, l.length ≤ k ∧ (∀ a ∈ l, a ∈ S ∪ S⁻¹) ∧ l.prod = x := by
  constructor
  · induction k generalizing x with
    | zero =>
      intro h
      exact ⟨[],le_rfl,by simp,(show x = 1 from h).symm⟩
    | succ k ih =>
      rw [stage]
      rintro (h|⟨y,hy,s,hs,rfl⟩)
      · obtain ⟨l,le,ok,e⟩ := ih x h
        exact ⟨l,le.trans k.le_succ,ok,e⟩
      · obtain ⟨l,le,ok,rfl⟩ := ih y hy
        refine ⟨l ++ [s],by simpa using le,?_,by simp⟩
        intro a ha
        rcases List.mem_append.mp ha with h|h
        · exact ok a h
        · exact (List.mem_singleton.mp h).symm ▸ hs
  · rintro ⟨l,le,ok,rfl⟩
    apply mono S le
    clear le k
    induction l using List.reverseRecOn with
    | nil => exact Set.mem_singleton _
    | append_singleton l s ih =>
      rw [List.length_append,List.length_singleton,stage]
      exact Or.inr ⟨l.prod,ih (fun a h => ok a (List.mem_append_left _ h)),
        s,ok s (by simp),by simp⟩

lemma total (S : Set G) : (⋃ k, stage S k) = (Subgroup.closure S : Set G) := by
  rw [← words]
  ext x
  simp only [Set.mem_iUnion,lengthBound,products,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k,l,_,h,e⟩
    exact ⟨l,h,e⟩
  · rintro ⟨l,h,e⟩
    exact ⟨_,l,le_rfl,h,e⟩

theorem steps (S : Set G) :
    (∀ k x, x ∈ stage S k ↔
      ∃ l : List G, l.length ≤ k ∧ (∀ a ∈ l, a ∈ S ∪ S⁻¹) ∧ l.prod = x) ∧
    (⋃ k, stage S k) = (Subgroup.closure S : Set G) ∧
    (∀ k, stage S (k+1) = stage S k → stage S k = (Subgroup.closure S : Set G)) ∧
    (Finite G → ∃ k, stage S (k+1) = stage S k) := by
  refine ⟨lengthBound S,total S,?_,?_⟩
  · intro k e
    rw [← total]
    refine Set.Subset.antisymm (Set.subset_iUnion _ k) (Set.iUnion_subset fun i => ?_)
    induction i with
    | zero => exact mono S (Nat.zero_le _)
    | succ i ih =>
      apply Set.Subset.trans _ e.subset
      rw [stage,stage]
      rintro x (h|⟨y,hy,s,hs,rfl⟩)
      · exact Or.inl (ih h)
      · exact Or.inr ⟨y,ih hy,s,hs,rfl⟩
  · intro fin
    by_contra! h
    have strict : StrictMono (stage S) := strictMono_nat_of_lt_succ fun k =>
      lt_of_le_of_ne (mono S k.le_succ) (Ne.symm (h k))
    have finN : Finite ℕ := Finite.of_injective _ strict.injective
    exact (not_finite ℕ)

theorem agree (S : Set G) (gen : Subgroup.closure S = ⊤)
    (f h : G →* K) (same : ∀ s ∈ S, f s = h s) : f = h := by
  have le : Subgroup.closure S ≤ f.eqLocus h := (Subgroup.closure_le _).mpr fun _ hs => same _ hs
  rw [gen] at le
  exact MonoidHom.ext fun x => le (Subgroup.mem_top x)

def ones := {z : ℤ | ∃ l : List ℤ, (∀ x ∈ l, x = 1) ∧ l.sum = z}

theorem no_inverses (S : Set G) (fin : ∀ x ∈ S, IsOfFinOrder x) :
    (Subgroup.closure S : Set G) = products S ∧
    ones = Set.Ici 0 ∧ (-1 : ℤ) ∉ ones ∧ ones ≠ Set.univ := by
  have e : ones = Set.Ici 0 := by
    ext z
    constructor
    · rintro ⟨l,ok,rfl⟩
      change 0 ≤ l.sum; exact List.sum_nonneg fun x h => by rw [ok x h]; decide
    · intro hz
      change 0 ≤ z at hz
      exact ⟨List.replicate z.toNat 1,fun x h => (List.mem_replicate.mp h).2,
        by simp [List.sum_replicate,hz]⟩
  rw [e]
  refine ⟨?_,rfl,by simp,fun h => (by decide : ¬ (0 : ℤ) ≤ -1) (show (-1:ℤ) ∈ Set.Ici 0 by rw [h]; trivial)⟩
  change ((Subgroup.closure S).toSubmonoid : Set G) = _
  rw [Subgroup.closure_toSubmonoid_of_isOfFinOrder fin,Submonoid.closure_eq_image_prod]
  rfl

end Arche.Lessons.Astra.ClaimsGrpFoundationsGeneratedSubgroup2.Words
