import Mathlib

/-! Certificate of `x.grp.products.infinite-products-and-direct-sums.01.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.FiniteSupportSequences

universe u

/-- The support of a dependent sequence, as a set of indices. -/
private def supp {G : ℕ → Type u} [∀ n, Zero (G n)] (x : ∀ n, G n) : Set ℕ :=
  {n | x n ≠ 0}

@[simp] private lemma mem_supp {G : ℕ → Type u} [∀ n, Zero (G n)]
    {x : ∀ n, G n} {n : ℕ} : n ∈ supp x ↔ x n ≠ 0 := Iff.rfl

/-- The sequences with finite support in a family of additive abelian groups. -/
private def FinSeq (G : ℕ → Type u) [∀ n, AddCommGroup (G n)] : Type u :=
  {x : ∀ n, G n // (supp x).Finite}

private lemma FinSeq.ext {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]
    {x y : FinSeq G} (h : ∀ n, x.1 n = y.1 n) : x = y :=
  Subtype.ext (funext h)

private lemma finSeq_add_support {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]
    {x y : ∀ n, G n} (hx : (supp x).Finite) (hy : (supp y).Finite) :
    (supp fun n => x n + y n).Finite := by
  refine (hx.union hy).subset ?_
  intro n hn
  simp only [mem_supp, Set.mem_union] at hn ⊢
  by_contra h
  rw [not_or] at h
  have hx0 : x n = 0 := by simpa using h.1
  have hy0 : y n = 0 := by simpa using h.2
  exact hn (by simp [hx0, hy0])

private lemma supp_neg {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]
    (x : ∀ n, G n) :
    supp (fun n => -x n) = supp x := by
  ext n
  simp only [mem_supp, ne_eq]
  constructor
  · intro h hx
    exact h (by simp [hx])
  · intro h hneg
    exact h (by simpa using hneg)

private lemma supp_zero (G : ℕ → Type u) [∀ n, AddCommGroup (G n)] :
    (supp (fun n : ℕ => (0 : G n))).Finite := by
  have h : supp (fun n : ℕ => (0 : G n)) = ∅ := by
    ext n
    simp [mem_supp]
  rw [h]
  exact Set.finite_empty

private lemma supp_finite_iff_eventually_zero {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]
    (x : ∀ n, G n) :
    (supp x).Finite ↔ ∃ N : ℕ, ∀ n, N < n → x n = 0 := by
  constructor
  · intro hx
    by_cases hne : hx.toFinset.Nonempty
    · refine ⟨hx.toFinset.max' hne, ?_⟩
      intro n hn
      by_contra hxn
      have hmem : n ∈ hx.toFinset := by
        rw [Set.Finite.mem_toFinset]
        exact hxn
      have hle := hx.toFinset.le_max' n hmem
      exact (not_lt_of_ge hle) hn
    · refine ⟨0, ?_⟩
      intro n hn
      by_contra hxn
      have hmem : n ∈ hx.toFinset := by
        rw [Set.Finite.mem_toFinset]
        exact hxn
      exact hne ⟨n, hmem⟩
  · rintro ⟨N, hN⟩
    have hsub : supp x ⊆ (Finset.range (N + 1) : Set ℕ) := by
      intro n hn
      simp only [mem_supp] at hn
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra hnot
      have hgt : N < n := by omega
      exact hn (hN n hgt)
    exact (Finset.finite_toSet (Finset.range (N + 1))).subset hsub

private def FinSeq.add {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]
    (x y : FinSeq G) : FinSeq G :=
  ⟨fun n => x.1 n + y.1 n, finSeq_add_support x.2 y.2⟩

private def FinSeq.zero (G : ℕ → Type u) [∀ n, AddCommGroup (G n)] : FinSeq G :=
  ⟨fun n => (0 : G n), supp_zero G⟩

private def FinSeq.neg {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]
    (x : FinSeq G) : FinSeq G :=
  ⟨fun n => -x.1 n, by
    rw [supp_neg]
    exact x.2⟩

private instance finSeqAdd {G : ℕ → Type u} [∀ n, AddCommGroup (G n)] :
    Add (FinSeq G) := ⟨FinSeq.add⟩

private instance finSeqZero (G : ℕ → Type u) [∀ n, AddCommGroup (G n)] :
    Zero (FinSeq G) := ⟨FinSeq.zero G⟩

private instance finSeqNeg {G : ℕ → Type u} [∀ n, AddCommGroup (G n)] :
    Neg (FinSeq G) := ⟨FinSeq.neg⟩

private lemma finSeq_add_assoc {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]
    (x y z : FinSeq G) :
    FinSeq.add (FinSeq.add x y) z = FinSeq.add x (FinSeq.add y z) := by
  apply FinSeq.ext
  intro n
  exact add_assoc (x.1 n) (y.1 n) (z.1 n)

private lemma finSeq_add_comm {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]
    (x y : FinSeq G) :
    FinSeq.add x y = FinSeq.add y x := by
  apply FinSeq.ext
  intro n
  exact add_comm (x.1 n) (y.1 n)

private lemma finSeq_add_zero {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]
    (x : FinSeq G) :
    FinSeq.add x (FinSeq.zero G) = x := by
  apply FinSeq.ext
  intro n
  exact add_zero (x.1 n)

private lemma finSeq_zero_add {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]
    (x : FinSeq G) :
    FinSeq.add (FinSeq.zero G) x = x := by
  apply FinSeq.ext
  intro n
  exact zero_add (x.1 n)

private lemma finSeq_neg_add_self {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]
    (x : FinSeq G) :
    FinSeq.add (FinSeq.neg x) x = FinSeq.zero G := by
  apply FinSeq.ext
  intro n
  exact neg_add_cancel (x.1 n)

private instance finSeqAddCommGroup (G : ℕ → Type u) [∀ n, AddCommGroup (G n)] :
    AddCommGroup (FinSeq G) where
  add := FinSeq.add
  add_assoc := finSeq_add_assoc
  zero := FinSeq.zero G
  zero_add := finSeq_zero_add
  add_zero := finSeq_add_zero
  neg := FinSeq.neg
  sub := fun x y => FinSeq.add x (FinSeq.neg y)
  sub_eq_add_neg := fun _ _ => rfl
  neg_add_cancel := finSeq_neg_add_self
  add_comm := finSeq_add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

private noncomputable def FinSeq.toDirectSum (G : ℕ → Type u) [∀ n, AddCommGroup (G n)]
    (x : FinSeq G) : DirectSum ℕ G :=
  DFinsupp.mk x.2.toFinset (fun i : (x.2.toFinset : Set ℕ) => x.1 (i : ℕ))

private lemma FinSeq.toDirectSum_apply (G : ℕ → Type u) [∀ n, AddCommGroup (G n)]
    (x : FinSeq G) (n : ℕ) :
    (FinSeq.toDirectSum G x) n = x.1 n := by
  unfold FinSeq.toDirectSum
  rw [DFinsupp.mk_apply]
  split_ifs with hn
  · rfl
  · have hnot : n ∉ supp x.1 := by
      intro hmem
      exact hn (by rw [Set.Finite.mem_toFinset]; exact hmem)
    have hx0 : x.1 n = 0 := by
      by_contra hne
      exact hnot (by simpa [mem_supp] using hne)
    rw [hx0]

private noncomputable def FinSeq.ofDirectSum (G : ℕ → Type u) [∀ n, AddCommGroup (G n)]
    (x : DirectSum ℕ G) : FinSeq G :=
  ⟨fun n => x n, by
    simpa only [supp] using DFinsupp.finite_support x⟩

private lemma FinSeq.ofDirectSum_toDirectSum (G : ℕ → Type u) [∀ n, AddCommGroup (G n)]
    (x : FinSeq G) :
    FinSeq.ofDirectSum G (FinSeq.toDirectSum G x) = x := by
  apply FinSeq.ext
  intro n
  exact FinSeq.toDirectSum_apply G x n

private lemma FinSeq.toDirectSum_ofDirectSum (G : ℕ → Type u) [∀ n, AddCommGroup (G n)]
    (x : DirectSum ℕ G) :
    FinSeq.toDirectSum G (FinSeq.ofDirectSum G x) = x := by
  apply DirectSum.ext
  intro n
  rw [FinSeq.toDirectSum_apply]
  rfl

private lemma FinSeq.toDirectSum_add (G : ℕ → Type u) [∀ n, AddCommGroup (G n)]
    (x y : FinSeq G) :
    FinSeq.toDirectSum G (x + y) =
      FinSeq.toDirectSum G x + FinSeq.toDirectSum G y := by
  apply DirectSum.ext
  intro n
  rw [FinSeq.toDirectSum_apply, DirectSum.add_apply, FinSeq.toDirectSum_apply,
    FinSeq.toDirectSum_apply]
  rfl

private noncomputable def FinSeq.addEquivDirectSum (G : ℕ → Type u)
    [∀ n, AddCommGroup (G n)] :
    FinSeq G ≃+ DirectSum ℕ G where
  toFun := FinSeq.toDirectSum G
  invFun := FinSeq.ofDirectSum G
  left_inv := FinSeq.ofDirectSum_toDirectSum G
  right_inv := FinSeq.toDirectSum_ofDirectSum G
  map_add' := FinSeq.toDirectSum_add G

theorem main (G : ℕ → Type u) [∀ n, AddCommGroup (G n)] :
    (∀ x : ∀ n, G n, (supp x).Finite ↔ ∃ N : ℕ, ∀ n, N < n → x n = 0) ∧
    (∀ x y : ∀ n, G n, (supp x).Finite → (supp y).Finite →
      (supp fun n => x n + y n).Finite) ∧
    (∀ x : ∀ n, G n, supp (fun n => -x n) = supp x) ∧
    (∀ x : ∀ n, G n, (supp x).Finite →
      (supp fun n => -x n).Finite) ∧
    (supp (fun n : ℕ => (0 : G n))).Finite ∧
    (∀ x y : FinSeq G, (∀ n, x.1 n = y.1 n) → x = y) ∧
    (∀ x y : FinSeq G, (x + y).1 = fun n => x.1 n + y.1 n) ∧
    ((0 : FinSeq G).1 = fun n => (0 : G n)) ∧
    (∀ x : FinSeq G, (-x).1 = fun n => -x.1 n) ∧
    (∀ x y z : FinSeq G, x + y + z = x + (y + z)) ∧
    (∀ x y : FinSeq G, x + y = y + x) ∧
    (∀ x : FinSeq G, x + 0 = x) ∧
    (∀ x : FinSeq G, 0 + x = x) ∧
    (∀ x : FinSeq G, x + (-x) = 0) ∧
    Nonempty (AddCommGroup (FinSeq G)) ∧
    Nonempty (FinSeq G ≃+ DirectSum ℕ G) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact supp_finite_iff_eventually_zero x
  · intro x y hx hy
    exact finSeq_add_support hx hy
  · intro x
    exact supp_neg x
  · intro x hx
    rw [supp_neg]
    exact hx
  · exact supp_zero G
  · intro x y h
    exact FinSeq.ext h
  · intro x y
    rfl
  · rfl
  · intro x
    rfl
  · intro x y z
    exact finSeq_add_assoc x y z
  · intro x y
    exact finSeq_add_comm x y
  · intro x
    exact finSeq_add_zero x
  · intro x
    exact finSeq_zero_add x
  · intro x
    change FinSeq.add x (FinSeq.neg x) = FinSeq.zero G
    rw [finSeq_add_comm x (FinSeq.neg x)]
    exact finSeq_neg_add_self x
  · exact ⟨(inferInstance : AddCommGroup (FinSeq G))⟩
  · exact ⟨FinSeq.addEquivDirectSum G⟩

end Arche.Lessons.EasyPieces.FiniteSupportSequences
