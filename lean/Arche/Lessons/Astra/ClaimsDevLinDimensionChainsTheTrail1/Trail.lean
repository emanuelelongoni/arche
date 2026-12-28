import Mathlib

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail1.Trail

open Function

variable {X : Type*}

private lemma later {f : X → X} {m n : ℕ} (hm : n < m) (y : X) :
    f^[m] y ∈ range (f^[n+1]) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨f^[k] y, (iterate_add_apply f (n+1) k y).symm⟩

theorem m2 (f : X → X) (hf : Injective f) (y : X) (hy : y ∉ range f) :
    (∀ n : ℕ, f^[n] y ∈ range (f^[n]) ∧ f^[n] y ∉ range (f^[n+1])) ∧
    StrictAnti (fun n : ℕ => range (f^[n])) ∧ Injective (fun n : ℕ => f^[n] y) := by
  have miss (n : ℕ) : f^[n] y ∉ range (f^[n+1]) := by
    rintro ⟨z, hz⟩
    exact hy ⟨z, hf.iterate n hz⟩
  refine ⟨fun n => ⟨⟨y, rfl⟩, miss n⟩, strictAnti_nat_of_succ_lt ?_, ?_⟩
  · intro n
    refine lt_of_le_not_ge ?_ (fun h => miss n (h ⟨y, rfl⟩))
    rintro _ ⟨z, rfl⟩
    exact ⟨f z, rfl⟩
  · intro n m h
    change f^[n] y = f^[m] y at h
    rcases lt_trichotomy n m with hn | hn | hn
    · exact (miss n (h.symm ▸ later (f := f) hn y : f^[n] y ∈ range (f^[n+1]))).elim
    · exact hn
    · exact (miss m (h ▸ later (f := f) hn y : f^[m] y ∈ range (f^[m+1]))).elim

private theorem onto (A : Set (Set X))
    (stop : ∀ s : ℕ → Set X, (∀ n, s n ∈ A) → ¬ StrictAnti s)
    (f : X → X) (hf : Injective f) (inside : ∀ n : ℕ, range (f^[n]) ∈ A) :
    Surjective f := by
  intro y
  by_contra hy
  exact stop _ inside (m2 f hf y hy).2.1

theorem m6 :
    (∀ (A : Set (Set X)), (∀ s : ℕ → Set X, (∀ n, s n ∈ A) → ¬ StrictAnti s) →
      ∀ f : X → X, Injective f → (∀ n : ℕ, range (f^[n]) ∈ A) → Surjective f) ∧
    (∀ (R : Type*) [CommRing R] [IsDomain R], (∀ s : ℕ → Ideal R, ¬ StrictAnti s) →
      ∀ a : R, a ≠ 0 →
      (∀ n : ℕ, range (fun x : R => a^n * x) = (Ideal.span {a^n} : Ideal R) ∧
        range ((fun x : R => a * x)^[n]) = range (fun x => a^n * x)) ∧
      Injective (fun x => a * x) ∧ ∃ x, a * x = 1) := by
  refine ⟨onto, ?_⟩
  intro R _ _ stop a ha
  have mul_inj : Injective (fun x => a * x) := mul_right_injective₀ ha
  have ideals (n : ℕ) : range (fun x : R => a^n * x) = (Ideal.span {a^n} : Ideal R) ∧
      range ((fun x : R => a * x)^[n]) = range (fun x => a^n * x) := by
    constructor
    · ext x
      rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      exact ⟨fun ⟨y, e⟩ => ⟨y, e.symm⟩, fun ⟨y, e⟩ => ⟨y, e.symm⟩⟩
    · apply congrArg Set.range
      funext x
      induction n with
      | zero => simp
      | succ n ih => rw [iterate_succ_apply', ih, pow_succ', mul_assoc]
  refine ⟨ideals, mul_inj, ?_⟩
  by_contra hy
  have h := (m2 _ mul_inj 1 hy).2.1
  apply stop (fun n => Ideal.span {a^n})
  intro i j hij
  have h' := h hij
  dsimp only at h'
  rw [(ideals j).2, (ideals j).1, (ideals i).2, (ideals i).1] at h'
  exact h'

private theorem merged (f : X → X) (hs : Surjective f) (hi : ¬ Injective f) (n : ℕ) :
    ∃ u v, f^[n] u ≠ f^[n] v ∧ f^[n+1] u = f^[n+1] v := by
  unfold Injective at hi
  push Not at hi
  obtain ⟨a, b, hab, hne⟩ := hi
  obtain ⟨u, hu⟩ := hs.iterate n a
  obtain ⟨v, hv⟩ := hs.iterate n b
  exact ⟨u, v, by rwa [hu, hv], by rwa [iterate_succ_apply', iterate_succ_apply', hu, hv]⟩

theorem m7 :
    (∀ f : X → X, Surjective f → ¬ Injective f → ∀ n : ℕ,
      ∃ u v, f^[n] u ≠ f^[n] v ∧ f^[n+1] u = f^[n+1] v) ∧
    (∀ (G : Type*) [Group G] (f : Monoid.End G), Surjective f → ¬ Injective f →
      StrictMono (fun n : ℕ => (f ^ n).ker)) := by
  refine ⟨merged, ?_⟩
  intro G _ f hs hi
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨u, v, huv, he⟩ := merged f hs hi n
  apply lt_of_le_not_ge
  · intro x hx
    change f^[n] x = 1 at hx
    change f^[n+1] x = 1
    rw [iterate_succ_apply', hx, map_one]
  · intro h
    have hm : u * v⁻¹ ∈ (f ^ (n+1)).ker := by
      change (f ^ (n+1)) (u * v⁻¹) = 1
      rw [map_mul, map_inv, mul_inv_eq_one]
      exact he
    have hh := h hm
    change (f ^ n) (u * v⁻¹) = 1 at hh
    rw [map_mul, map_inv, mul_inv_eq_one] at hh
    exact huv hh

noncomputable def term (n : ℕ) : Icc (0:ℝ) 1 :=
  ⟨1 / (n:ℝ), by
    refine ⟨by positivity, ?_⟩
    by_cases h : n = 0
    · simp [h]
    · exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h) |>.trans (by norm_num)⟩

theorem m10 :
    (∀ cl : Set X → Set X, (∀ A, A ⊆ cl A) → Monotone cl →
      ∀ f : X → X, Injective f → (∀ A, f '' cl A = cl (f '' A)) →
      cl (range f) = range f → ∀ y ∉ range f, ∀ n : ℕ,
        f^[n] y ∉ cl ((fun m : ℕ => f^[m] y) '' Ioi n)) ∧
    (∀ n : ℕ, 1 ≤ n → (term n).val = 1 / (n:ℝ) ∧
      term n ∉ closure (term '' Ioi n)) := by
  constructor
  · intro cl _ mono f hf comm closed y hy n
    have fixed (k : ℕ) : cl (range (f^[k+1])) = range (f^[k+1]) := by
      induction k with
      | zero => exact closed
      | succ k ih =>
        have e : range (f^[k+1+1]) = f '' range (f^[k+1]) := by
          rw [← Set.range_comp, iterate_succ' f (k+1)]
        rw [e, ← comm, ih]
    have sub : (fun m : ℕ => f^[m] y) '' Ioi n ⊆ range (f^[n+1]) := by
      rintro _ ⟨m, hm, rfl⟩
      exact later hm y
    intro h
    exact ((m2 f hf y hy).1 n).2 (fixed n ▸ mono sub h)
  · intro n hn
    refine ⟨rfl, ?_⟩
    have sub : term '' Ioi n ⊆ Iic (term (n+1)) := by
      rintro _ ⟨m, hm, rfl⟩
      change 1 / (m:ℝ) ≤ 1 / ((↑(n+1 : ℕ)):ℝ)
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show n+1 ≤ m from hm))
    have lt : term (n+1) < term n := by
      change 1 / ((↑(n+1 : ℕ)):ℝ) < 1 / (n:ℝ)
      exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.lt_succ_self n)
    exact fun h => lt.not_ge (closure_minimal sub isClosed_Iic h)

end Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail1.Trail
