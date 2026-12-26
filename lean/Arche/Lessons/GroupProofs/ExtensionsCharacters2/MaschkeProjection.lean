import Arche.Lessons.GroupProofs.ExtensionsCharacters2.KernelImage
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.GroupProofs.ExtensionsCharacters2.MaschkeProjection
open Finset

variable {F G V : Type*} [Field F] [Group G] [Fintype G] [AddCommGroup V] [Module F V]
  (ρ : Representation F G V)

/-- Step 2: the average `|G|⁻¹ ∑ ρ(g) p ρ(g)⁻¹` of the conjugates of a linear map `p`. -/
def average (p : V →ₗ[F] V) : V →ₗ[F] V :=
  (Fintype.card G : F)⁻¹ • ∑ g : G, ρ g ∘ₗ p ∘ₗ ρ g⁻¹

lemma average_apply (p : V →ₗ[F] V) (v : V) :
    average ρ p v = (Fintype.card G : F)⁻¹ • ∑ g : G, ρ g (p (ρ g⁻¹ v)) := by
  simp [average, LinearMap.sum_apply]

/-- Step 1: a projection onto `W`, from a basis of `W` extended to a basis of `V`. -/
lemma projection (W : Submodule F V) : ∃ p : V →ₗ[F] V, (∀ v, p v ∈ W) ∧ ∀ w ∈ W, p w = w := by
  let b := Module.Basis.ofVectorSpace F W
  have ind : LinearIndepOn F id (Set.range fun i => (b i : V)) :=
    (b.linearIndependent.map' W.subtype W.ker_subtype).linearIndepOn_id
  let c := Module.Basis.extend ind
  classical
  let p : V →ₗ[F] V := c.constr F fun i => if (i : V) ∈ Set.range fun i => (b i : V) then (i : V) else 0
  have fixes (i) : p (b i) = b i := by
    have mem : (b i : V) ∈ Set.range fun i => (b i : V) := ⟨i, rfl⟩
    have := c.constr_basis F (fun i => if (i : V) ∈ Set.range fun i => (b i : V) then (i : V) else 0)
      ⟨b i, ind.subset_extend _ mem⟩
    rw [Module.Basis.extend_apply_self] at this
    exact this.trans (ite_eq_left mem)
  refine ⟨p, fun v => ?_, fun w hw => ?_⟩
  · have : p v ∈ LinearMap.range p := ⟨v, rfl⟩
    rw [Module.Basis.constr_range] at this
    refine Submodule.span_le.mpr ?_ this
    rintro _ ⟨i, rfl⟩
    dsimp only
    split_ifs with h
    · obtain ⟨j, hj⟩ := h
      rw [← hj]; exact (b j).2
    · exact W.zero_mem
  · have : p ∘ₗ W.subtype = W.subtype := b.ext fixes
    exact LinearMap.congr_fun this ⟨w, hw⟩

/-- Step 4: `ρ(h) π ρ(h)⁻¹ = π`, by the substitution `k = hg`. -/
lemma equivariant (p : V →ₗ[F] V) (h : G) : average ρ p ∘ₗ ρ h = ρ h ∘ₗ average ρ p := by
  have conj : ρ h ∘ₗ average ρ p ∘ₗ ρ h⁻¹ = average ρ p := by
    ext v
    simp only [LinearMap.comp_apply, average_apply, map_smul, map_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft h) fun k => ρ k (p (ρ k⁻¹ v))]
    exact sum_congr rfl fun g _ => by simp
  ext v
  have := LinearMap.congr_fun conj (ρ h v)
  simpa using this.symm

/-- Certifies `grp.extensions.maschke.proof-average-a-projection`. The complement is the kernel of the
averaged projection. `V` may have any dimension. -/
theorem maschke {G : Type*} [Group G] [Finite G] (hG : (Nat.card G : F) ≠ 0) (ρ : Representation F G V)
    (W : Submodule F V) (inv : ∀ g, ∀ w ∈ W, ρ g w ∈ W) :
    ∃ U : Submodule F V, (∀ g, ∀ u ∈ U, ρ g u ∈ U) ∧ IsCompl W U := by
  have := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hG
  obtain ⟨p, into, fixes⟩ := projection W
  let q := average ρ p
  -- Step 3
  have qinto (v : V) : q v ∈ W := by
    rw [average_apply]
    exact W.smul_mem _ (sum_mem fun g _ => inv g _ (into _))
  have qfixes (w : V) (hw : w ∈ W) : q w = w := by
    have term (g : G) : ρ g (p (ρ g⁻¹ w)) = w := by rw [fixes _ (inv g⁻¹ w hw)]; simp
    rw [average_apply, sum_congr rfl fun g _ => term g, sum_const, card_univ,
      ← Nat.cast_smul_eq_nsmul F, smul_smul, inv_mul_cancel₀ hG, one_smul]
  -- Step 5
  refine ⟨LinearMap.ker q, KernelImage.ker_invariant (equivariant ρ p), ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro w hw hk
    rw [← qfixes w hw]; exact hk
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro v
    refine Submodule.mem_sup.mpr ⟨q v, qinto v, v - q v, ?_, by abel⟩
    rw [LinearMap.mem_ker, map_sub, qfixes _ (qinto v), sub_self]

end Arche.Lessons.GroupProofs.ExtensionsCharacters2.MaschkeProjection
