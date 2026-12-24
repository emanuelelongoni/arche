import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.Tactic

/-!
The theorem of Krasner and Kaloujnine. The unrestricted regular wreath product is Mathlib's
`N ≀ᵣ Q`: its elements are pairs `(f, q)` with `f : Q → N`, and
`(f, q)(f', q') = (x ↦ f x * f' (q⁻¹ x), q q')`.
-/

namespace Arche.Lessons.Wreath.Embedding

open RegularWreathProduct

variable {E Q : Type*} [Group E] [Group Q]

/-- Step 1. The function `f_e` with `f_e(x) = s(x)⁻¹ e s(q⁻¹x)` has its values in the kernel. -/
lemma value_mem {π : E →* Q} {N : Subgroup E} (hN : ∀ e, e ∈ N ↔ π e = 1)
    {s : Q → E} (hs : ∀ x, π (s x) = x) (e : E) (x : Q) :
    (s x)⁻¹ * e * s ((π e)⁻¹ * x) ∈ N := by
  rw [hN, map_mul, map_mul, map_inv, hs, hs]
  group

/-- Steps 1 and 2. The homomorphism `Φ(e) = (f_e, π(e))`. -/
def Phi (π : E →* Q) (N : Subgroup E) (hN : ∀ e, e ∈ N ↔ π e = 1)
    (s : Q → E) (hs : ∀ x, π (s x) = x) : E →* N ≀ᵣ Q :=
  MonoidHom.mk' (fun e => ⟨fun x => ⟨(s x)⁻¹ * e * s ((π e)⁻¹ * x), value_mem hN hs e x⟩, π e⟩) <| by
    intro e e'
    apply RegularWreathProduct.ext
    · funext x
      apply Subtype.ext
      show (s x)⁻¹ * (e * e') * s ((π (e * e'))⁻¹ * x) =
        ((s x)⁻¹ * e * s ((π e)⁻¹ * x)) *
          ((s ((π e)⁻¹ * x))⁻¹ * e' * s ((π e')⁻¹ * ((π e)⁻¹ * x)))
      rw [map_mul, mul_inv_rev, mul_assoc (π e')⁻¹]
      group
    · exact map_mul π e e'

section
variable (π : E →* Q) (N : Subgroup E) (hN : ∀ e, e ∈ N ↔ π e = 1)
    (s : Q → E) (hs : ∀ x, π (s x) = x)

/-- Step 3. `Φ` is injective. -/
lemma Phi_injective : Function.Injective (Phi π N hN s hs) := by
  rw [injective_iff_map_eq_one]
  intro e h
  have h2 : π e = 1 := congrArg RegularWreathProduct.right h
  have h1 : (s 1)⁻¹ * e * s ((π e)⁻¹ * 1) = 1 :=
    congrArg Subtype.val (congrFun (congrArg RegularWreathProduct.left h) 1)
  rw [h2, inv_one, one_mul] at h1
  simpa using (mul_inv_eq_one.mp (by simpa using h1 : (s 1)⁻¹ * e * (s 1)⁻¹⁻¹ = 1))

/-- Step 3. `Φ(N) = Φ(E) ∩ N^Q`; the base `N^Q` is the kernel of the projection to `Q`. -/
lemma Phi_base : N.map (Phi π N hN s hs) = (Phi π N hN s hs).range ⊓ rightHom.ker := by
  ext w
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨⟨n, rfl⟩, (hN n).mp hn⟩
  · rintro ⟨⟨e, rfl⟩, he⟩
    exact ⟨e, (hN e).mpr he, rfl⟩

/-- Remark. Another choice of the representatives changes `Φ` by the conjugation with an element
of the base. -/
lemma Phi_choice (s' : Q → E) (hs' : ∀ x, π (s' x) = x) :
    ∃ b : N ≀ᵣ Q, b ∈ (rightHom : N ≀ᵣ Q →* Q).ker ∧
      ∀ e, Phi π N hN s' hs' e = b * Phi π N hN s hs e * b⁻¹ := by
  have mem (x : Q) : (s' x)⁻¹ * s x ∈ N := by rw [hN, map_mul, map_inv, hs, hs']; simp
  refine ⟨⟨fun x => ⟨_, mem x⟩, 1⟩, rfl, fun e => RegularWreathProduct.ext ?_ ?_⟩
  · funext x
    apply Subtype.ext
    show (s' x)⁻¹ * e * s' ((π e)⁻¹ * x) = ((s' x)⁻¹ * s x) *
      ((s (1⁻¹ * x))⁻¹ * e * s ((π e)⁻¹ * (1⁻¹ * x))) *
      ((s' (1 * ((1 * π e)⁻¹ * x)))⁻¹ * s (1 * ((1 * π e)⁻¹ * x)))⁻¹
    simp only [inv_one, one_mul]
    group
  · show π e = 1 * π e * 1⁻¹
    simp
end

/-- grp.wreath.embedding.proof. For a normal subgroup `N` of `E` there is an injective homomorphism
from `E` to the wreath product of `N` by `E/N` that is compatible with the projections, and
`Φ(N) = Φ(E) ∩ N^Q`. The order of the wreath product, for finite `N` and `Q`, is added. -/
theorem krasnerKaloujnine (N : Subgroup E) [N.Normal] :
    (∃ Φ : E →* N ≀ᵣ (E ⧸ N), Function.Injective Φ ∧
      rightHom.comp Φ = QuotientGroup.mk' N ∧ N.map Φ = Φ.range ⊓ rightHom.ker) ∧
    (Finite N → Finite (E ⧸ N) →
      Nat.card (N ≀ᵣ (E ⧸ N)) = Nat.card N ^ Nat.card (E ⧸ N) * Nat.card (E ⧸ N)) := by
  constructor
  · -- choose the representatives
    choose s hs using QuotientGroup.mk'_surjective N
    have hN : ∀ e, e ∈ N ↔ QuotientGroup.mk' N e = 1 :=
      fun e => (QuotientGroup.eq_one_iff e).symm
    exact ⟨Phi _ N hN s hs, Phi_injective _ N hN s hs, rfl, Phi_base _ N hN s hs⟩
  · intro _ _
    rw [Nat.card_congr (equivProd N (E ⧸ N)), Nat.card_prod, Nat.card_fun]

end Arche.Lessons.Wreath.Embedding
