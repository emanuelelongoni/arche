import Mathlib

namespace Arche.Lessons.Ramsey.Pigeonhole
open Finset

/-- comb.ramsey.pigeonhole.proof, part (a). -/
theorem finiteBoxes {α : Type} [Fintype α] {m n : ℕ} (_hn : 1 ≤ n)
    (f : α → Fin n) (h : m*n < Fintype.card α) :
    ∃ b, m < (univ.filter (fun a => f a = b)).card := by
  by_contra! small
  have count := card_eq_sum_card_fiberwise (s := univ) (t := univ)
    (f := f) (fun _ _ => mem_univ _)
  apply h.not_ge
  rw [← card_univ, count]
  exact (sum_le_sum (fun b _ => small b)).trans (by simp [mul_comm])

/-- comb.ramsey.pigeonhole.proof, part (b). -/
theorem infiniteBoxes {α β : Type} [Infinite α] [Finite β] (f : α → β) :
    ∃ b, Set.Infinite {a | f a = b} := by
  by_contra! h
  have all : (⋃ b, {a | f a = b}) = Set.univ := by ext; simp
  exact Set.infinite_univ (α := α) (all ▸ Set.finite_iUnion h)

/-- comb.ramsey.pigeonhole.proof. More than mn objects means there is a
finite selection exceeding mn, even when the supply is infinite. -/
theorem pigeonhole {α : Type} :
    (∀ m n : ℕ, 1 ≤ n → ∀ f : α → Fin n, (∃ S : Finset α, m*n < S.card) →
      ∃ b, ∃ T : Finset α, m < T.card ∧ ∀ a ∈ T, f a = b) ∧
    (Infinite α → ∀ β : Type, Finite β → ∀ f : α → β, ∃ b, Set.Infinite {a | f a = b}) := by
  constructor
  · intro m n hn f h
    obtain ⟨S,hs⟩ := h
    obtain ⟨b,hb⟩ := finiteBoxes (m := m) hn (fun a : S => f a) (by simpa using hs)
    refine ⟨b,(univ.filter (fun a : S => f a = b)).map (Function.Embedding.subtype _),
      by rwa [card_map],?_⟩
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    exact (mem_filter.mp hx).2
  · intro inf β fin f
    exact infiniteBoxes f

private lemma collide {n : ℕ} {A : Finset ℕ} (size : A.card = n+1)
    (f : A → ℕ) (bound : ∀ a, f a < n) :
    ∃ a b : A, a.val < b.val ∧ f a = f b := by
  obtain ⟨a,b,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun a => (⟨f a,bound a⟩ : Fin n)) (by simp [size])
  rcases lt_or_gt_of_ne ne with l|l
  · exact ⟨a,b,l,congrArg Fin.val e⟩
  · exact ⟨b,a,l,congrArg Fin.val e.symm⟩

/-- comb.ramsey.divides.proof. Odd parts and consecutive pairs give separate collisions. -/
theorem divides {n : ℕ} (_hn : 1 ≤ n) (A : Finset ℕ)
    (rangeA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ 2*n) (size : A.card = n+1) :
    (∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a ∣ b) ∧
    (∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ Nat.Coprime a b) := by
  constructor
  · choose k m odd rep using fun a : A =>
      Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt (rangeA a a.property).1)
    obtain ⟨a,b,l,e⟩ := collide size (fun a => m a / 2) (by
      intro a
      obtain ⟨u,hu⟩ := odd a
      have le : m a ≤ a.val := by rw [rep a]; exact Nat.le_mul_of_pos_left _ (by positivity)
      have := (rangeA a a.property).2
      omega)
    obtain ⟨u,hu⟩ := odd a
    obtain ⟨v,hv⟩ := odd b
    have same : m a = m b := by omega
    rw [rep a,rep b,same] at l
    have kl : k a ≤ k b := by
      by_contra! h
      exact l.not_ge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h.le))
    refine ⟨a,a.property,b,b.property,?_,?_⟩ <;> rw [rep a,rep b,same]
    · exact l.ne
    · exact mul_dvd_mul_right (pow_dvd_pow _ kl) _
  · obtain ⟨a,b,l,e⟩ := collide size (fun a => (a.val-1)/2) (by
      intro a; have := rangeA a a.property; omega)
    have := rangeA a a.property
    have next : b.val = a.val+1 := by omega
    exact ⟨a,a.property,b,b.property,l.ne,by rw [next]; simp⟩

/-- comb.ramsey.subset-sum.proof. The interval of indices is zero-based. -/
theorem subsetSum {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℤ) :
    ∃ i j : ℕ, i < j ∧ j ≤ n ∧ (n : ℤ) ∣ ∑ k ∈ Ico i j, a k := by
  let s := fun i => ∑ k ∈ Finset.range i, a k
  let r : Fin (n+1) → Fin n := fun i =>
    ⟨(s i % n).toNat,by
      have := Int.emod_lt_of_pos (s i) (show (0:ℤ) < n by omega)
      omega⟩
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt r (by simp)
  wlog lt : i < j generalizing i j
  · exact this j i ne.symm e.symm (by omega)
  have eq := congrArg Fin.val e
  dsimp [r] at eq
  have mod : s i ≡ s j [ZMOD (n:ℤ)] := by
    have := Int.emod_nonneg (s i) (show (n:ℤ) ≠ 0 by omega)
    have := Int.emod_nonneg (s j) (show (n:ℤ) ≠ 0 by omega)
    unfold Int.ModEq
    omega
  refine ⟨i,j,lt,by omega,?_⟩
  have d := Int.modEq_iff_dvd.mp mod
  unfold s at d
  rwa [← sum_range_add_sum_Ico a (show i.val ≤ j.val from lt.le),add_sub_cancel_left] at d

/-- x.comb.ramsey.same-number-of-friends.solution. Exclude one extreme degree. -/
theorem friends {n : ℕ} (hn : 2 ≤ n) (f : Fin n → Fin n → Bool)
    (sym : ∀ i j, f i j = f j i) :
    ∃ i j, i ≠ j ∧ ((univ.erase i).filter (fun k => f i k)).card =
      ((univ.erase j).filter (fun k => f j k)).card := by
  let D := fun i => (univ.erase i).filter (fun k => f i k)
  have cap (i) : (D i).card ≤ n-1 := by
    simpa using card_le_card (show D i ⊆ univ.erase i from filter_subset _ _)
  have missing : ∃ m ∈ Finset.range n, ∀ i, (D i).card ≠ m := by
    by_cases h : ∃ i, (D i).card = 0
    · obtain ⟨i,hi⟩ := h
      refine ⟨n-1,mem_range.mpr (by omega),?_⟩
      intro j hj
      have ne : i ≠ j := by rintro rfl; omega
      have all := eq_of_subset_of_card_le (show D j ⊆ univ.erase j from filter_subset _ _)
        (by simp [hj])
      have edge := (mem_filter.mp (show i ∈ D j by rw [all]; simp [ne])).2
      have mem : j ∈ D i := mem_filter.mpr ⟨by simp [ne.symm],by rw [sym]; exact edge⟩
      exact (card_pos.mpr ⟨j,mem⟩).ne' hi
    · exact ⟨0,mem_range.mpr (by omega),not_exists.mp h⟩
  obtain ⟨m,hm,miss⟩ := missing
  obtain ⟨i,_,j,_,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := univ) (t := (Finset.range n).erase m) (f := fun i => (D i).card)
    (by rw [card_erase_of_mem hm,card_range,card_univ,Fintype.card_fin]; omega)
    (fun i _ => mem_erase.mpr ⟨miss i,mem_range.mpr (by dsimp only; have := cap i; omega)⟩)
  exact ⟨i,j,ne,e⟩


private lemma diameter (u v : ℝ) (hu : -1 ≤ u ∧ u ≤ 1) (hv : -1 ≤ v ∧ v ≤ 1)
    (hs : -1 ≤ u+v ∧ u+v ≤ 1) : u^2 + u*v + v^2 ≤ 1 := by
  have sq (x : ℝ) (h : -1 ≤ x ∧ x ≤ 1) : x^2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (show 0 ≤ x+1 by linarith)]
  rcases le_total 0 (u*v) with h|h
  · nlinarith [sq _ hs]
  rcases le_total 0 (u*(u+v)) with a|a
  · by_cases z : u = 0
    · simpa [z] using sq v hv
    have q : v*(u+v) ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ (sq_pos_of_ne_zero z)
      rw [show u^2*(v*(u+v)) = u*v*(u*(u+v)) by ring]
      exact mul_nonpos_of_nonpos_of_nonneg h a
    nlinarith [sq _ hu]
  · nlinarith [sq _ hv]

/-- x.comb.ramsey.triangle-darts.solution. Coordinates use two unit axes at 60 degrees. -/
theorem darts (x y : Fin 5 → ℝ)
    (inside : ∀ i, 0 ≤ x i ∧ 0 ≤ y i ∧ x i + y i ≤ 2) :
    ∃ i j, i ≠ j ∧ Real.sqrt ((x i-x j)^2 + (x i-x j)*(y i-y j) + (y i-y j)^2) ≤ 1 := by
  let box : Fin 5 → Fin 4 := fun i =>
    if 1 ≤ x i then 0 else if 1 ≤ y i then 1 else if x i+y i ≤ 1 then 2 else 3
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt box (by simp)
  refine ⟨i,j,ne,Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩⟩
  rw [one_pow]
  have hi := inside i
  have hj := inside j
  have bounds : (-1 ≤ x i-x j ∧ x i-x j ≤ 1) ∧ (-1 ≤ y i-y j ∧ y i-y j ≤ 1) ∧
      (-1 ≤ x i-x j+(y i-y j) ∧ x i-x j+(y i-y j) ≤ 1) := by
    unfold box at e
    split_ifs at e <;> try contradiction
    all_goals constructor <;> [skip; constructor] <;> constructor <;> linarith
  exact diameter _ _ bounds.1 bounds.2.1 bounds.2.2

end Arche.Lessons.Ramsey.Pigeonhole
