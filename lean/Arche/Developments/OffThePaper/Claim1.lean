import Arche.Lessons.First.G1Infinity.Duality
import Arche.Lessons.First.G1Infinity.Desargues

set_option autoImplicit false

/-!
Certificate for the claim `m1` of `dev.geo.infinity.duality.off-the-paper`, stated in the sections
"Two words change places" and "The plane of lines".

The plane is `ℙ(W)` for `W = K^3`, Mathlib's `ℙ K (Fin 3 → K)`. A line is a set of points that is a
flat of dimension 1, as in the certificate of `geo.infinity.duality`. The point `[x : y : z]` is
`Projectivization.mk K ![x, y, z] _`.
-/

namespace Arche.Developments.OffThePaper.Claim1

open Module LinearAlgebra.Projectivization
open Arche.Lessons.First.G1Infinity.Dimension Arche.Lessons.First.G1Infinity.Duality
open Arche.Lessons.First.G1Infinity

section Plane
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- The two ways to say that a point lies on a flat. -/
theorem mem_projFlat {P : ℙ K W} {U : Submodule K W} : P ∈ projFlat U ↔ P.submodule ≤ U := by
  obtain ⟨w, hw, rfl⟩ := CrossRatio.IsPt.exists P
  rw [mk_mem, CrossRatio.IsPt.le_iff ⟨hw, rfl⟩]

/-- A line is `ℙ(U)` for a subspace `U` of dimension 2. -/
theorem line_iff {F : Set (ℙ K W)} :
    HasDim F 1 ↔ ∃ U : Submodule K W, F = projFlat U ∧ finrank K U = 2 := by
  constructor
  · rintro ⟨U, rfl, -, h⟩
    exact ⟨U, rfl, by omega⟩
  · rintro ⟨U, rfl, h⟩
    exact ⟨U, rfl, FiniteDimensional.of_finrank_pos (by omega), by omega⟩

/-- Two different lines of a projective plane have exactly one common point (with subspaces). -/
theorem meet (hW : finrank K W = 3) {l m : Submodule K W} (hl : finrank K l = 2)
    (hm : finrank K m = 2) (hlm : l ≠ m) :
    ∃! P : ℙ K W, P.submodule ≤ l ∧ P.submodule ≤ m := by
  have : FiniteDimensional K W := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨P, h1, h2⟩ := meet_of_le (n := 2) (by rw [hW]; norm_num)
    (line_iff.2 ⟨l, rfl, hl⟩) (line_iff.2 ⟨m, rfl, hm⟩) (by norm_num)
  rw [mem_projFlat] at h1 h2
  exact ⟨P, ⟨h1, h2⟩, fun Q hQ => Desargues.common_unique hl hm hlm hQ.1 hQ.2 h1 h2⟩

end Plane

variable {K : Type*} [Field K]

/-- The linear function `(x, y, z) ↦ a x + b y + c z` with the coefficients `u = (a, b, c)`. -/
def coord (u : Fin 3 → K) : Dual K (Fin 3 → K) :=
  u 0 • LinearMap.proj 0 + u 1 • LinearMap.proj 1 + u 2 • LinearMap.proj 2

theorem coord_apply (u w : Fin 3 → K) : coord u w = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := rfl

/-- The line `[a : b : c]`: the points `[x : y : z]` with `a x + b y + c z = 0`. -/
def line (u : Fin 3 → K) : Set (ℙ K (Fin 3 → K)) := projFlat (LinearMap.ker (coord u))

theorem mem_line {u w : Fin 3 → K} (hw : w ≠ 0) :
    Projectivization.mk K w hw ∈ line u ↔ u 0 * w 0 + u 1 * w 1 + u 2 * w 2 = 0 := by
  rw [line, mk_mem, LinearMap.mem_ker, coord_apply]

theorem coord_smul (c : K) (u : Fin 3 → K) : coord (c • u) = c • coord u := by
  ext i
  fin_cases i <;> simp [coord]

theorem coord_injective : Function.Injective (coord (K := K)) := by
  intro u v h
  have h' := fun w => congrArg (fun f : Dual K (Fin 3 → K) => f w) h
  simp only [coord_apply] at h'
  ext i
  fin_cases i
  · simpa using h' ![1, 0, 0]
  · simpa using h' ![0, 1, 0]
  · simpa using h' ![0, 0, 1]

theorem coord_ne_zero {u : Fin 3 → K} (hu : u ≠ 0) : coord u ≠ 0 := fun h =>
  hu (coord_injective (h.trans (by ext; simp [coord])))

/-- Every linear function on `K^3` has three coefficients. -/
theorem exists_coord (f : Dual K (Fin 3 → K)) : ∃ u, f = coord u := by
  refine ⟨fun i => f (Pi.single i 1), ?_⟩
  ext i
  fin_cases i <;> simp [coord]

theorem dim_plane : (finrank K (Fin 3 → K) : ℤ) = 2 + 1 := by simp

/-- The lines of the plane are its hyperplanes. -/
theorem hyperplane_iff {F : Set (ℙ K (Fin 3 → K))} : IsHyperplane F ↔ HasDim F 1 := by
  have h := isHyperplane_iff (n := 2) (dim_plane (K := K)) (F := F)
  rwa [show (2 : ℤ) - 1 = 1 by norm_num] at h

/-- A line is one point of the plane of lines. -/
theorem perp_of_line {F : Set (ℙ K (Fin 3 → K))} (hF : HasDim F 1) : ∃ p, perp F = {p} := by
  have hW := dim_plane (K := K)
  have hH : IsHyperplane F := hyperplane_iff.2 hF
  exact perp_hyperplane hW hH

/-- `ax + by + cz = 0` is the equation of a line. -/
theorem line_hasDim {u : Fin 3 → K} (hu : u ≠ 0) : HasDim (line u) 1 :=
  hyperplane_iff.1 ⟨coord u, coord_ne_zero hu, rfl⟩

/-- Every line has such an equation. -/
theorem exists_line {F : Set (ℙ K (Fin 3 → K))} (hF : HasDim F 1) : ∃ u, u ≠ 0 ∧ F = line u := by
  obtain ⟨f, hf, rfl⟩ := hyperplane_iff.2 hF
  obtain ⟨u, rfl⟩ := exists_coord f
  exact ⟨u, fun h => hf (by rw [h]; ext; simp [coord]), rfl⟩

/-- In the plane of lines, the line `[a : b : c]` is the point of its left side. -/
theorem perp_line {u : Fin 3 → K} (hu : u ≠ 0) :
    perp (line u) = {Projectivization.mk K (coord u) (coord_ne_zero hu)} := by
  obtain ⟨p, hp⟩ := perp_of_line (line_hasDim hu)
  have h : Projectivization.mk K (coord u) (coord_ne_zero hu) ∈ perp (line u) :=
    ⟨coord u, coord_ne_zero hu, fun w hw h => (mk_mem hw).1 h, rfl⟩
  rw [hp] at h ⊢
  rw [Set.mem_singleton_iff.1 h]

/-- The three numbers of a line are determined up to a common factor. -/
theorem line_eq_iff {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    line u = line v ↔ ∃ c : K, c ≠ 0 ∧ v = c • u := by
  constructor
  · intro h
    have h1 := perp_line hu
    rw [h, perp_line hv, Set.singleton_eq_singleton_iff, Projectivization.mk_eq_mk_iff'] at h1
    obtain ⟨c, hc⟩ := h1
    rw [← coord_smul] at hc
    have e := coord_injective hc
    exact ⟨c, fun h0 => hv (by rw [← e, h0, zero_smul]), e.symm⟩
  · rintro ⟨c, hc, rfl⟩
    rw [line, line, coord_smul, LinearMap.ker_smul _ _ hc]

theorem two_points {P Q : ℙ K (Fin 3 → K)} (hPQ : P ≠ Q) :
    ∃! F : Set (ℙ K (Fin 3 → K)), HasDim F 1 ∧ P ∈ F ∧ Q ∈ F := by
  refine ⟨projFlat (P.submodule ⊔ Q.submodule), ⟨line_iff.2 ⟨_, rfl, CrossRatio.finrank_sup hPQ⟩,
    mem_projFlat.2 le_sup_left, mem_projFlat.2 le_sup_right⟩, ?_⟩
  rintro F ⟨hF, hP, hQ⟩
  obtain ⟨U, rfl, hU⟩ := line_iff.1 hF
  rw [CrossRatio.eq_sup hU (mem_projFlat.1 hP) (mem_projFlat.1 hQ) hPQ]

theorem two_lines {F G : Set (ℙ K (Fin 3 → K))} (hF : HasDim F 1) (hG : HasDim G 1) (hFG : F ≠ G) :
    ∃! P, P ∈ F ∧ P ∈ G := by
  obtain ⟨U, rfl, hU⟩ := line_iff.1 hF
  obtain ⟨U', rfl, hU'⟩ := line_iff.1 hG
  simp only [mem_projFlat]
  exact meet (by simp) hU hU' fun h => hFG (by rw [h])

/-- The claim `m1`. -/
theorem certificate (K : Type*) [Field K] :
    -- through two different points there is exactly one line
    (∀ P Q : ℙ K (Fin 3 → K), P ≠ Q →
      ∃! F : Set (ℙ K (Fin 3 → K)), HasDim F 1 ∧ P ∈ F ∧ Q ∈ F) ∧
    -- two different lines have exactly one common point
    (∀ F G : Set (ℙ K (Fin 3 → K)), HasDim F 1 → HasDim G 1 → F ≠ G → ∃! P, P ∈ F ∧ P ∈ G) ∧
    -- `[x : y : z]` lies on `[a : b : c]` exactly if `ax + by + cz = 0`
    (∀ (a b c x y z : K) (h : ![x, y, z] ≠ 0),
      Projectivization.mk K ![x, y, z] h ∈ line ![a, b, c] ↔ a * x + b * y + c * z = 0) ∧
    -- each `(a, b, c) ≠ 0` gives a line, each line is given in this way, and exactly the multiples
    -- by a factor different from 0 give the same line
    (∀ u : Fin 3 → K, u ≠ 0 → HasDim (line u) 1) ∧
    (∀ F : Set (ℙ K (Fin 3 → K)), HasDim F 1 → ∃ u, u ≠ 0 ∧ F = line u) ∧
    (∀ u v : Fin 3 → K, u ≠ 0 → v ≠ 0 → (line u = line v ↔ ∃ c : K, c ≠ 0 ∧ v = c • u)) ∧
    -- `[1 : 0 : 2]` and `[0 : 1 : 3]` are different points, and the line through them is
    -- `[2 : 3 : -1]`
    (∀ (h : ![(1 : K), 0, 2] ≠ 0) (h' : ![(0 : K), 1, 3] ≠ 0),
      Projectivization.mk K _ h ≠ Projectivization.mk K _ h' ∧
      ∀ F : Set (ℙ K (Fin 3 → K)), (HasDim F 1 ∧ Projectivization.mk K _ h ∈ F ∧
        Projectivization.mk K _ h' ∈ F) ↔ F = line ![2, 3, -1]) ∧
    -- `x + 2z = 0` and `y + 3z = 0` are different lines, and their common point is `[2 : 3 : -1]`
    (line ![(1 : K), 0, 2] ≠ line ![0, 1, 3] ∧ ∀ (h : ![(2 : K), 3, -1] ≠ 0) (P : ℙ K (Fin 3 → K)),
      (P ∈ line ![1, 0, 2] ∧ P ∈ line ![0, 1, 3]) ↔ P = Projectivization.mk K _ h) ∧
    -- the line `[a : b : c]` is the point of the function `ax + by + cz` in `ℙ(W*)`
    (∀ (u : Fin 3 → K) (hu : u ≠ 0),
      perp (line u) = {Projectivization.mk K (coord u) (coord_ne_zero hu)}) ∧
    -- the lines through a point `P` are exactly the points of a line `Λ` of `ℙ(W*)`
    (∀ P : ℙ K (Fin 3 → K), ∃ Λ : Set (ℙ K (Dual K (Fin 3 → K))), HasDim Λ 1 ∧
      Set.BijOn (fun p : ℙ K (Dual K (Fin 3 → K)) => projFlat (LinearMap.ker p.rep)) Λ
        {F | HasDim F 1 ∧ P ∈ F} ∧
      ∀ F, HasDim F 1 → ∃ p, perp F = {p} ∧ (P ∈ F ↔ p ∈ Λ)) := by
  have e1 : ![(1 : K), 0, 2] ≠ 0 := fun h => by simpa using congrFun h 0
  have e2 : ![(0 : K), 1, 3] ≠ 0 := fun h => by simpa using congrFun h 1
  have e3 : ![(2 : K), 3, -1] ≠ 0 := fun h => by simpa using congrFun h 2
  -- `(0, 1, 3)` is not a multiple of `(1, 0, 2)`
  have nm : ∀ c : K, c • ![(1 : K), 0, 2] ≠ ![0, 1, 3] := fun c h => by simpa using congrFun h 1
  refine ⟨fun P Q => two_points, fun F G => two_lines, fun a b c x y z h => mem_line h,
    fun u => line_hasDim, fun F => exists_line, fun u v => line_eq_iff, ?_, ?_,
    fun u => perp_line, ?_⟩
  · intro h h'
    have hne : Projectivization.mk K _ h ≠ Projectivization.mk K _ h' := fun e => by
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 e.symm
      exact nm c hc
    have on : HasDim (line ![(2 : K), 3, -1]) 1 ∧ Projectivization.mk K _ h ∈ line ![(2 : K), 3, -1]
        ∧ Projectivization.mk K _ h' ∈ line ![(2 : K), 3, -1] :=
      ⟨line_hasDim e3, (mem_line h).2 (by simp), (mem_line h').2 (by simp)⟩
    exact ⟨hne, fun F => ⟨fun hF => (two_points hne).unique hF on, fun hF => hF ▸ on⟩⟩
  · have hne : line ![(1 : K), 0, 2] ≠ line ![0, 1, 3] := fun e => by
      obtain ⟨c, -, hc⟩ := (line_eq_iff e1 e2).1 e
      exact nm c hc.symm
    refine ⟨hne, fun h P => ?_⟩
    have on : Projectivization.mk K _ h ∈ line ![(1 : K), 0, 2] ∧
        Projectivization.mk K _ h ∈ line ![(0 : K), 1, 3] :=
      ⟨(mem_line h).2 (by simp), (mem_line h).2 (by simp)⟩
    exact ⟨fun hP => (two_lines (line_hasDim e1) (line_hasDim e2) hne).unique hP on,
      fun hP => hP ▸ on⟩
  · intro P
    have flatP : IsProjFlat ({P} : Set (ℙ K (Fin 3 → K))) := by
      obtain ⟨U, h, -⟩ := hasDim_zero_iff.2 ⟨P, rfl⟩
      exact ⟨U, h⟩
    -- a line contains `P` exactly if its point of `ℙ(W*)` lies in `{P}^⊥`
    have key : ∀ F, HasDim F 1 → ∀ p, perp F = {p} → (P ∈ F ↔ p ∈ perp {P}) := by
      intro F hF p hp
      obtain ⟨U, rfl, -⟩ := hF
      rw [← Set.singleton_subset_iff, perp_subset_iff flatP ⟨U, rfl⟩, hp, Set.singleton_subset_iff]
    have rep : ∀ p : ℙ K (Dual K (Fin 3 → K)), HasDim (projFlat (LinearMap.ker p.rep)) 1 ∧
        perp (projFlat (LinearMap.ker p.rep)) = {p} := by
      intro p
      obtain ⟨u, hu⟩ := exists_coord p.rep
      have hu0 : u ≠ 0 := fun h => p.rep_ne_zero (by rw [hu, h]; ext; simp [coord])
      refine ⟨hu ▸ line_hasDim hu0, ?_⟩
      have h := perp_line hu0
      simp only [line, ← hu] at h
      rw [h, p.mk_rep]
    refine ⟨perp {P}, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · have hW := dim_plane (K := K)
      have h0 : HasDim ({P} : Set (ℙ K (Fin 3 → K))) 0 := hasDim_zero_iff.2 ⟨P, rfl⟩
      have h := perp_hasDim hW h0
      rwa [show (2 : ℤ) - 1 - 0 = 1 by norm_num] at h
    · exact fun p hp => ⟨(rep p).1, (key _ (rep p).1 p (rep p).2).2 hp⟩
    · intro p _ q _ h
      have h1 := (rep p).2
      simp only at h
      rw [h, (rep q).2] at h1
      exact (Set.singleton_eq_singleton_iff.1 h1).symm
    · rintro F ⟨hF, hP⟩
      obtain ⟨p, hp⟩ := perp_of_line hF
      refine ⟨p, (key F hF p hp).1 hP, ?_⟩
      obtain ⟨U, rfl, -⟩ := hF
      exact perp_bijOn.injOn ⟨_, rfl⟩ ⟨_, rfl⟩ ((rep p).2.trans hp.symm)
    · intro F hF
      obtain ⟨p, hp⟩ := perp_of_line hF
      exact ⟨p, hp, key F hF p hp⟩

end Arche.Developments.OffThePaper.Claim1
