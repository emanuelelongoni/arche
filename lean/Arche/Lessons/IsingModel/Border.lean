import Arche.Lessons.IsingModel.Contours

/-!
The energy for plus boundary conditions in the plane as a sum over the edges with an end in `Λ`,
and the border between the two signs as a set of dual edges. This is used in
`prob.ising.peierls.proof` and in `prob.ising.duality.proof`.
-/

noncomputable section
namespace Arche.Lessons.IsingModel.Border
open Finset Contours Arche.Lessons.IsingModel.Monotone

/-- The edges with an end in `Λ`, named by the dual edges that cross them. -/
def touching (Λ : Finset (Fin 2 → ℤ)) : Finset D :=
  Λ.image (fun x => (true, x 0, x 1)) ∪ Λ.image (fun x => (true, x 0 - 1, x 1)) ∪
    (Λ.image (fun x => (false, x 0, x 1)) ∪ Λ.image (fun x => (false, x 0, x 1 - 1)))

lemma mem_touching {Λ : Finset (Fin 2 → ℤ)} {e : D} :
    e ∈ touching Λ ↔ e1 e ∈ Λ ∨ e2 e ∈ Λ := by
  obtain ⟨_ | _, a, b⟩ := e <;>
    simp only [touching, mem_union, mem_image, Prod.mk.injEq, e1, e2, reduceCtorEq, false_and,
      and_false, exists_false, or_false, false_or, true_and] <;>
    refine or_congr ⟨?_, fun h => ⟨_, h, by simp⟩⟩ ⟨?_, fun h => ⟨_, h, by simp⟩⟩ <;>
    rintro ⟨x, hx, rfl, rfl⟩ <;> simpa [vec] using hx

lemma nbs_eq (x : Fin 2 → ℤ) :
    nbs x = {![x 0 + 1, x 1], ![x 0, x 1 + 1], ![x 0 - 1, x 1], ![x 0, x 1 - 1]} := by
  ext y
  rw [mem_nbs, Nb, Fin.sum_univ_two, ← vec y]
  simp only [mem_insert, mem_singleton, Matrix.cons_val_zero, Matrix.cons_val_one]
  have inj (a b c d : ℤ) : ![a, b] = ![c, d] ↔ a = c ∧ b = d := by
    constructor
    · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨rfl, rfl⟩; rfl
  simp only [inj]
  rcases abs_cases (x 0 - y 0) with h | h <;> rcases abs_cases (x 1 - y 1) with k | k <;> omega

lemma sum_nbs (x : Fin 2 → ℤ) (g : (Fin 2 → ℤ) → ℝ) : ∑ y ∈ nbs x, g y =
    g ![x 0 + 1, x 1] + g ![x 0, x 1 + 1] + g ![x 0 - 1, x 1] + g ![x 0, x 1 - 1] := by
  have inj (a b c d : ℤ) : ![a, b] = ![c, d] ↔ a = c ∧ b = d := by
    constructor
    · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨rfl, rfl⟩; rfl
  rw [nbs_eq, sum_insert, sum_insert, sum_insert, sum_singleton]
  · ring
  all_goals simp only [mem_insert, mem_singleton, inj]; omega

/-- Count pairs of neighbours with the first point in `Λ` by the edges between them. -/
lemma double (Λ : Finset (Fin 2 → ℤ)) (g : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ) :
    ∑ x ∈ Λ, ∑ y ∈ nbs x, g x y =
      ∑ e ∈ touching Λ, ((if e1 e ∈ Λ then g (e1 e) (e2 e) else 0) +
        if e2 e ∈ Λ then g (e2 e) (e1 e) else 0) := by
  have first : ∑ e ∈ touching Λ with e1 e ∈ Λ, g (e1 e) (e2 e) =
      ∑ p ∈ (univ : Finset Bool) ×ˢ Λ, g p.2 (e2 (p.1, p.2 0, p.2 1)) := by
    refine sum_nbij' (fun e => (e.1, e1 e)) (fun p => (p.1, p.2 0, p.2 1)) ?_ ?_ ?_ ?_ ?_
    · intro e he; simpa using (mem_filter.mp he).2
    · intro p hp
      have : p.2 ∈ Λ := (mem_product.mp hp).2
      have q : e1 (p.1, p.2 0, p.2 1) ∈ Λ := by simpa [e1, vec] using this
      exact mem_filter.mpr ⟨mem_touching.mpr (.inl q), q⟩
    · intro e _; simp [e1]
    · intro p _; simp [e1, vec]
    · intro e _; simp [e1]
  have second : ∑ e ∈ touching Λ with e2 e ∈ Λ, g (e2 e) (e1 e) =
      ∑ x ∈ Λ, (g x ![x 0 - 1, x 1] + g x ![x 0, x 1 - 1]) := by
    trans ∑ p ∈ (univ : Finset Bool) ×ˢ Λ,
      g p.2 (if p.1 then ![p.2 0 - 1, p.2 1] else ![p.2 0, p.2 1 - 1])
    · refine sum_nbij' (fun e => (e.1, e2 e))
        (fun p => if p.1 then (true, p.2 0 - 1, p.2 1) else (false, p.2 0, p.2 1 - 1)) ?_ ?_ ?_ ?_ ?_
      · intro e he; simpa using (mem_filter.mp he).2
      · rintro ⟨t, x⟩ hp
        have : x ∈ Λ := (mem_product.mp hp).2
        have q : e2 (if t then (true, x 0 - 1, x 1) else (false, x 0, x 1 - 1)) ∈ Λ := by
          cases t <;> simpa [e2, vec] using this
        exact mem_filter.mpr ⟨mem_touching.mpr (.inr q), q⟩
      · rintro ⟨_ | _, a, b⟩ _ <;> simp [e2]
      · rintro ⟨_ | _, x⟩ _ <;> simp [e2, vec]
      · rintro ⟨_ | _, a, b⟩ _ <;> simp [e1, e2]
    · rw [sum_product, Fintype.sum_bool, ← sum_add_distrib]; simp
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, first, second, sum_product, Fintype.sum_bool,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_nbs]; simp only [e2]; ring

/-- The product of the spins at the ends of an edge. -/
def pr (s : (Fin 2 → ℤ) → Bool) (e : D) : ℝ := sp (s (e1 e)) * sp (s (e2 e))

/-- The energy is `β` times the sum of the products of the spins at the ends of the edges with an
end in `Λ`. -/
lemma energy (Λ : Finset (Fin 2 → ℤ)) (β : ℝ) {s : (Fin 2 → ℤ) → Bool}
    (hs : ∀ x ∉ Λ, s x = true) : E Λ β s = β * ∑ e ∈ touching Λ, pr s e := by
  have key : E Λ β s =
      ∑ x ∈ Λ, ∑ y ∈ nbs x, (if y ∈ Λ then β / 2 else β) * (sp (s x) * sp (s y)) := by
    rw [E, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter_add_sum_filter_not (nbs x) (· ∈ Λ)]
    congr 1
    · have : (nbs x).filter (· ∈ Λ) = Λ.filter (Nb x) := by ext y; simp [and_comm]
      rw [this, sum_filter, sum_div]
      refine sum_congr rfl fun y hy => ?_
      simp only [a, hy, ite_true]
      split_ifs <;> ring
    · rw [sum_congr rfl fun y hy => by
        rw [ite_eq_right (mem_filter.mp hy).2, hs y (mem_filter.mp hy).2, sp_true, mul_one],
        sum_const, nsmul_eq_mul]
      ring
  rw [key, double, mul_sum]
  refine sum_congr rfl fun e he => ?_
  have := mem_touching.mp he
  rw [pr]
  by_cases h1 : e1 e ∈ Λ <;> by_cases h2 : e2 e ∈ Λ <;> simp only [h1, h2, ite_true, ite_false]
  · ring
  · ring
  · ring
  · tauto

/-- The weight for plus boundary conditions; the configuration is continued by the spin 1. -/
lemma weight_plus (Λ : Finset (Fin 2 → ℤ)) (β : ℝ) (σ : Λ → Bool) :
    weight (bc Λ β plus) σ = Real.exp (β * ∑ e ∈ touching Λ, pr (ext Λ σ) e) := by
  rw [← energy Λ β fun x hx => ext_out σ hx, ← weight_grid, res_ext]

/-- The function that is 1 at the minus spins and 0 at the plus spins. -/
def neg (s : (Fin 2 → ℤ) → Bool) (x : Fin 2 → ℤ) : ZMod 2 := if s x then 0 else 1

/-- The dual edges that cross edges with different spins at the ends. -/
def border (Λ : Finset (Fin 2 → ℤ)) (s : (Fin 2 → ℤ) → Bool) : Finset D :=
  (touching Λ).filter fun e => s (e1 e) ≠ s (e2 e)

lemma border_change {Λ : Finset (Fin 2 → ℤ)} {s : (Fin 2 → ℤ) → Bool}
    (hs : ∀ x ∉ Λ, s x = true) (e : D) :
    neg s (e1 e) + neg s (e2 e) = chi (border Λ s) e := by
  by_cases he : e ∈ touching Λ
  · simp only [chi, border, mem_filter, he, true_and, neg]
    cases s (e1 e) <;> cases s (e2 e) <;> decide
  · have := mt mem_touching.mpr he
    rw [not_or] at this
    simp [chi, border, he, neg, hs _ this.1, hs _ this.2]

/-- Around a unit square the spin changes an even number of times. -/
lemma border_ev {Λ : Finset (Fin 2 → ℤ)} {s : (Fin 2 → ℤ) → Bool} (hs : ∀ x ∉ Λ, s x = true) :
    Ev (border Λ s) := border_even _ (border_change hs)

lemma neg_far {Λ : Finset (Fin 2 → ℤ)} {s : (Fin 2 → ℤ) → Bool} (hs : ∀ x ∉ Λ, s x = true) :
    ∃ N : ℕ, ∀ x, (∃ i, (N : ℤ) < |x i|) → neg s x = 0 := by
  refine far_of_finite (Λ.finite_toSet.subset fun x hx => ?_)
  by_contra no
  exact hx (by simp [neg, hs x no])

/-- The inside of the border is the set of the minus spins. -/
lemma border_inn {Λ : Finset (Fin 2 → ℤ)} {s : (Fin 2 → ℤ) → Bool} (hs : ∀ x ∉ Λ, s x = true) :
    inn (border Λ s) = neg s :=
  unique (fun e => (inn_change (border_ev hs) e).trans (border_change hs e).symm)
    (inn_far (border_ev hs)) (neg_far hs)

end Arche.Lessons.IsingModel.Border
