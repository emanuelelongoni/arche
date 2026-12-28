import Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Pieces

open Set Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Shared

private lemma transport {S : Set ℝ} {n : ℕ} (h : Pieces S n)
    (f : ℝ → ℝ) (hf : StrictMono f) (hs : Function.Surjective f) :
    Pieces (f '' S) n := by
  obtain ⟨a, b, hab, hd, rfl⟩ := h
  let e := StrictMono.orderIsoOfSurjective f hf hs
  refine ⟨fun i => e (a i), fun i => e (b i), fun i => e.strictMono (hab i), ?_, ?_⟩
  · intro i j hij
    rw [← e.image_Icc, ← e.image_Icc, disjoint_image_iff e.injective]
    exact hd i j hij
  · rw [image_iUnion]
    exact iUnion_congr fun i => e.image_Icc _ _

theorem scale {S : Set ℝ} {n : ℕ} (h : Pieces S n) {t : ℝ} (ht : 0 < t) :
    Pieces ((fun x => t*x) '' S) n :=
  transport h _ (fun _ _ hxy => mul_lt_mul_of_pos_left hxy ht)
    (fun y => ⟨y / t, mul_div_cancel₀ _ ht.ne'⟩)

private lemma join {S T : Set ℝ} {n : ℕ} (h : Pieces S n) (k : Pieces T n)
    (dis : Disjoint S T) : Pieces (S ∪ T) (n+n) := by
  obtain ⟨a, b, hab, hd, rfl⟩ := h
  obtain ⟨c, d, hcd, he, rfl⟩ := k
  let l := Sum.elim a c
  let r := Sum.elim b d
  let e : Fin (n+n) ≃ Fin n ⊕ Fin n := finSumFinEquiv.symm
  have sep (i j : Fin n) : Disjoint (Icc (a i) (b i)) (Icc (c j) (d j)) :=
    dis.mono (subset_iUnion (fun k => Icc (a k) (b k)) i)
      (subset_iUnion (fun k => Icc (c k) (d k)) j)
  have pair (i j : Fin n ⊕ Fin n) (hne : i ≠ j) :
      Disjoint (Icc (l i) (r i)) (Icc (l j) (r j)) := by
    rcases i with i | i <;> rcases j with j | j
    · exact hd i j (fun h => hne (congrArg Sum.inl h))
    · exact sep i j
    · exact (sep j i).symm
    · exact he i j (fun h => hne (congrArg Sum.inr h))
  refine ⟨fun i => l (e i), fun i => r (e i), ?_, fun i j h => pair _ _ (e.injective.ne h), ?_⟩
  · intro i
    change l (e i) < r (e i)
    rcases e i with j | j
    · exact hab j
    · exact hcd j
  · rw [e.surjective.iUnion_comp (fun i => Icc (l i) (r i)), iUnion_sum]
    rfl

theorem double {S : Set ℝ} {n : ℕ} (h : Pieces S n) (hb : S ⊆ Ico 0 2) :
    Pieces (splitSet S) (2*n) := by
  rw [two_mul, splitSet]
  apply join
  · exact transport h _ (fun _ _ hxy => by linarith) (fun y => ⟨3*y, by ring⟩)
  · exact transport h _ (fun _ _ hxy => by linarith) (fun y => ⟨3*y-2, by ring⟩)
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, eq⟩
    linarith [(hb hx).2, (hb hy).1]

end Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Pieces
