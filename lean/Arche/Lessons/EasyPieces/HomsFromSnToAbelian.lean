import Mathlib

/-! Certificate of `x.grp.permutations.generators-of-sn.14.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.HomsFromSnToAbelian

theorem main (n : ℕ) (hn : 2 ≤ n) (A : Type*) [CommGroup A]
    (φ : Equiv.Perm (Fin n) →* A) :
    ∃ u : A,
      u = φ (Equiv.swap (Fin.castLE hn (0 : Fin 2))
        (Fin.castLE hn (1 : Fin 2))) ∧
      (∀ σ : Equiv.Perm (Fin n), σ.IsSwap → φ σ = u) ∧
      u ^ 2 = 1 ∧
      Set.range φ = {1, u} ∧
      (∀ ψ : Equiv.Perm (Fin n) →* A,
        ψ (Equiv.swap (Fin.castLE hn (0 : Fin 2))
          (Fin.castLE hn (1 : Fin 2))) = u → ψ = φ) := by
  let i : Fin n := Fin.castLE hn (0 : Fin 2)
  let j : Fin n := Fin.castLE hn (1 : Fin 2)
  have hij : i ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    simp [i, j] at hv
  let u : A := φ (Equiv.swap i j)
  have hconst : ∀ (f : Equiv.Perm (Fin n) →* A) (σ : Equiv.Perm (Fin n)),
      σ.IsSwap → f σ = f (Equiv.swap i j) := by
    intro f σ hσ
    rcases hσ with ⟨a, b, hab, rfl⟩
    have hconj : IsConj (Equiv.swap i j) (Equiv.swap a b) :=
      Equiv.Perm.isConj_swap hij hab
    have hconj' : IsConj (f (Equiv.swap i j)) (f (Equiv.swap a b)) :=
      f.map_isConj hconj
    exact (isConj_iff_eq.mp hconj').symm
  have hφconst : ∀ σ : Equiv.Perm (Fin n), σ.IsSwap → φ σ = u := hconst φ
  have hswap_mul : Equiv.swap i j * Equiv.swap i j = 1 := by
    ext x
    simp
  have humul : u * u = 1 := by
    calc
      u * u = φ (Equiv.swap i j) * φ (Equiv.swap i j) := rfl
      _ = φ (Equiv.swap i j * Equiv.swap i j) :=
        (map_mul φ (Equiv.swap i j) (Equiv.swap i j)).symm
      _ = φ 1 := by rw [hswap_mul]
      _ = 1 := map_one φ
  have hu2 : u ^ 2 = 1 := by
    simpa [pow_two] using humul
  have hmem : ∀ σ : Equiv.Perm (Fin n), φ σ = 1 ∨ φ σ = u := by
    intro σ
    refine Equiv.Perm.swap_induction_on σ ?_ ?_
    · left
      exact map_one φ
    · intro f x y hxy hf
      rw [map_mul]
      have hswap : φ (Equiv.swap x y) = u :=
        hφconst (Equiv.swap x y) ⟨x, y, hxy, rfl⟩
      rw [hswap]
      rcases hf with hf1 | hfu
      · right
        rw [hf1, mul_one]
      · left
        rw [hfu, humul]
  have himage : Set.range φ = {1, u} := by
    ext x
    constructor
    · rintro ⟨σ, rfl⟩
      rcases hmem σ with h | h
      · simp [h]
      · simp [h]
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨1, map_one φ⟩
      · exact ⟨Equiv.swap i j, rfl⟩
  have huniq : ∀ ψ : Equiv.Perm (Fin n) →* A,
      ψ (Equiv.swap i j) = u → ψ = φ := by
    intro ψ hψ
    apply MonoidHom.ext
    intro σ
    refine Equiv.Perm.swap_induction_on σ ?_ ?_
    · simp [map_one]
    · intro f x y hxy hf
      have hψswap : ψ (Equiv.swap x y) = u := by
        rw [hconst ψ (Equiv.swap x y) ⟨x, y, hxy, rfl⟩, hψ]
      have hφswap : φ (Equiv.swap x y) = u :=
        hφconst (Equiv.swap x y) ⟨x, y, hxy, rfl⟩
      rw [map_mul, map_mul, hψswap, hφswap, hf]
  exact ⟨u, rfl, hφconst, hu2, himage, huniq⟩

end Arche.Lessons.EasyPieces.HomsFromSnToAbelian
