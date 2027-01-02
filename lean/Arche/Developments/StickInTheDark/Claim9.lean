import Arche.Developments.FreeRides.Claim8
import Arche.Lessons.First.W5Operators.DualNorm
import Arche.Lessons.First.W5Operators.Quotient

set_option autoImplicit false

namespace Arche.Developments.StickInTheDark.Claim9

/-!
Certificate for the claim `m9` of `dev.ana.operators.dual-norm.stick-in-the-dark`, the problem
"How far away is a subspace?".

The proof is the one of the page: the space `Q H` in which the vectors of `H` count as zero, with
the length `len` of a class, comes from the certificate of `ana.operators.quotient`, and the
measurement of this space from that of `ana.operators.dual-norm`. The closed subspace without a nearest point
is the kernel of the functional `f` on the real null sequences `c0`, by the certificate of the
problem "A class without a shortest vector" of `dev.ana.operators.quotient.free-rides`.
-/

open Filter Topology
open Arche.Lessons.First.W5Operators
open Arche.Lessons.First.W5Operators.Quotient (Q q len len_q len_le q_eq_zero_iff)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `f` is an honest measurement that shows `0` on all of `H`. -/
def Blind (H : Submodule ℝ V) (f : StrongDual ℝ V) : Prop := ‖f‖ ≤ 1 ∧ ∀ h ∈ H, f h = 0

/-- `|f x| = |f (x - h)| ≤ ‖x - h‖`. -/
theorem value_le {H : Submodule ℝ V} {f : StrongDual ℝ V} (hf : Blind H f) (x : V) {h : V}
    (hh : h ∈ H) : |f x| ≤ ‖x - h‖ := by
  have := (f.le_opNorm (x - h)).trans (mul_le_of_le_one_left (norm_nonneg _) hf.1)
  rwa [map_sub, hf.2 h hh, sub_zero] at this

/-- First take the class of a vector in `V/H`, and then apply an honest measurement of `V/H`. -/
theorem exists_blind {H : Submodule ℝ V} (hH : IsClosed (H : Set V)) {x : V} (hx : x ∉ H) :
    0 < len (q H x) ∧ ∃ f, Blind H f ∧ f x = len (q H x) := by
  have : Fact (IsClosed (H : Set V)) := ⟨hH⟩
  have ne : q H x ≠ 0 := fun h => hx (q_eq_zero_iff.1 h)
  obtain ⟨g, ng, hg⟩ := DualNorm.exists_functional (𝕜 := ℝ) ne
  have bound (y : V) : ‖((g : Q H →ₗ[ℝ] ℝ) ∘ₗ q H) y‖ ≤ 1 * ‖y‖ := by
    refine (g.le_opNorm (q H y)).trans ?_
    rw [ng]
    exact mul_le_mul_of_nonneg_left (len_le y) zero_le_one
  refine ⟨norm_pos_iff.2 ne, ((g : Q H →ₗ[ℝ] ℝ) ∘ₗ q H).mkContinuous 1 bound,
    ⟨LinearMap.mkContinuous_norm_le _ zero_le_one bound, fun h hh => ?_⟩, hg⟩
  change g (q H h) = 0
  rw [q_eq_zero_iff.2 hh, map_zero]

/-- The two answers for a closed subspace: the distance is the largest value of the honest
measurements that are `0` on it. -/
theorem distance (H : Submodule ℝ V) (hH : IsClosed (H : Set V)) (x : V) (hx : x ∉ H) (d : ℝ)
    (hd : IsGLB {r : ℝ | ∃ h ∈ H, r = ‖x - h‖} d) :
    -- no honest measurement that is `0` on `H` shows more than the distance
    (∀ f, Blind H f → |f x| ≤ d) ∧
    -- some honest measurement that is `0` on `H` shows it
    (0 < d ∧ ∃ f, Blind H f ∧ f x = d) ∧
    -- so the distance is a maximum
    IsGreatest {r : ℝ | ∃ f, Blind H f ∧ r = |f x|} d ∧
    -- a place `h` and a measurement `f` that agree are both the best
    ∀ h ∈ H, ∀ f, Blind H f → ‖x - h‖ = |f x| →
      ‖x - h‖ = d ∧ (∀ h' ∈ H, ‖x - h‖ ≤ ‖x - h'‖) ∧ ∀ f', Blind H f' → |f' x| ≤ |f x| := by
  have low (f) (hf : Blind H f) : |f x| ≤ d :=
    hd.2 (by rintro _ ⟨h, hh, rfl⟩; exact value_le hf x hh)
  have e : len (q H x) = d := by
    refine IsGLB.unique ?_ hd
    rw [len_q]
    have b : BddBelow (Set.range fun u : H => ‖x - u‖) :=
      ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
    convert isGLB_ciInf b using 1
    ext r
    simp [eq_comm]
  obtain ⟨pos, f₀, h₀, e₀⟩ := exists_blind hH hx
  rw [e] at pos e₀
  refine ⟨low, ⟨pos, f₀, h₀, e₀⟩, ⟨⟨f₀, h₀, by rw [e₀, abs_of_pos pos]⟩, ?_⟩,
    fun h hh f hf eq => ⟨le_antisymm (eq.trans_le (low f hf)) (hd.1 ⟨h, hh, rfl⟩),
      fun h' hh' => eq.trans_le (value_le hf x hh'), fun f' hf' => ?_⟩⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact low f hf
  · rw [← eq]
    exact value_le hf' x hh

open NotAttained (c0 f) in
/-- The claim `m9`. -/
theorem certificate :
    (∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (H : Submodule ℝ V),
      IsClosed (H : Set V) → ∀ x ∉ H, ∀ d : ℝ, IsGLB {r : ℝ | ∃ h ∈ H, r = ‖x - h‖} d →
      -- no honest measurement that is `0` on `H` shows more than the distance
      (∀ f, Blind H f → |f x| ≤ d) ∧
      -- some honest measurement that is `0` on `H` shows it
      (0 < d ∧ ∃ f, Blind H f ∧ f x = d) ∧
      -- so the distance is a maximum
      IsGreatest {r : ℝ | ∃ f, Blind H f ∧ r = |f x|} d ∧
      -- a place `h` and a measurement `f` that agree are both the best
      ∀ h ∈ H, ∀ f, Blind H f → ‖x - h‖ = |f x| →
        ‖x - h‖ = d ∧ (∀ h' ∈ H, ‖x - h‖ ≤ ‖x - h'‖) ∧ ∀ f', Blind H f' → |f' x| ≤ |f x|) ∧
    -- there may be no nearest point: `c0` holds the null sequences, with the largest size as length
    ((∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ↔ ∃ x : c0, ∀ n, x n = u n) ∧
      (∀ x : c0, IsGreatest (Set.range fun n => |x n|) ‖x‖) ∧ CompleteSpace c0 ∧
      -- a closed subspace `H` and a point `x` outside, at the distance 1/2
      ∃ (H : Submodule ℝ c0) (x : c0), IsClosed (H : Set c0) ∧ x ∉ H ∧
        IsGLB {r : ℝ | ∃ h ∈ H, r = ‖x - h‖} (1 / 2) ∧
        -- to each point of `H` there is another one that is nearer to `x`
        ∀ h ∈ H, ∃ h' ∈ H, ‖x - h'‖ < ‖x - h‖) := by
  refine ⟨fun V _ _ H hH x hx d hd => distance H hH x hx d hd, ?_⟩
  obtain ⟨⟨null, len⟩, -, -, -, ⟨-, mem, dist, no⟩, -⟩ := FreeRides.Claim8.certificate
  have glb : IsGLB {r : ℝ | ∃ h ∈ FreeRides.Claim6.U f, r = ‖FreeRides.Claim8.e - h‖} (1 / 2) := by
    rw [← dist]
    have b : BddBelow (Set.range fun u : FreeRides.Claim6.U f => ‖FreeRides.Claim8.e - u‖) :=
      ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
    convert isGLB_ciInf b using 1
    ext r
    simp [eq_comm]
  refine ⟨null, len, inferInstance, FreeRides.Claim6.U f, FreeRides.Claim8.e, ?_, ?_, glb,
    fun h hh => ?_⟩
  · have e : (FreeRides.Claim6.U f : Set c0) = f ⁻¹' {0} := Set.ext mem
    rw [e]
    exact isClosed_singleton.preimage f.continuous
  · rw [mem, FreeRides.Claim8.f_e]
    norm_num
  · have lt : 1 / 2 < ‖FreeRides.Claim8.e - h‖ :=
      lt_of_le_of_ne (glb.1 ⟨h, hh, rfl⟩) fun h' => no ⟨h, hh, h'.symm⟩
    obtain ⟨_, ⟨h', hh', rfl⟩, -, l⟩ := glb.exists_between lt
    exact ⟨h', hh', l⟩

end Arche.Developments.StickInTheDark.Claim9
