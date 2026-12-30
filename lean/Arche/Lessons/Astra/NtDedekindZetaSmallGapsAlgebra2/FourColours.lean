import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.Table
import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.Density
import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.Lengths

/-! nt.dedekind-zeta.eg-four-colours. The classes in ℤ[√−14], prime norms, and lengths of products. -/

noncomputable section
namespace Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.FourColours

open Ideal
open Arche.Lessons.QuadraticIdeals.Forms (Form eval equivalent)
open Arche.Lessons.GenusTheory SharedForms TwoDiscriminants
open Arche.Lessons.GenusTheory.Shared (R nm Belongs absNorm_elem norm_coord lattice)
open scoped nonZeroDivisors
open Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.Shared

set_option maxHeartbeats 600000

open Powers Colours NumberField Module
open Arche.Lessons.DedekindZeta

theorem integers :
    w ^ 2 = -14 ∧
    (∀ z : O, ∃! t : ℤ × ℤ, z = (t.1 : O) + (t.2 : O) * w) ∧
    finrank ℚ Density.K = 2 ∧ Nonempty (𝓞 Density.K ≃+* O) ∧
    discr Density.K = -56 ∧ classNumber Density.K = 4 := by
  refine ⟨by decide, ?_, Density.degree, ⟨Density.model⟩, Density.disc, Density.number⟩
  intro z
  refine ⟨(z.re, z.im), ?_, ?_⟩
  · apply QuadraticAlgebra.ext <;> simp [w]
  · rintro ⟨x, y⟩ rfl
    simp [w]

theorem forms :
    (∀ x y, eval b1 x y = x ^ 2 + 14 * y ^ 2 ∧ eval b2 x y = 2 * x ^ 2 + 7 * y ^ 2 ∧
      eval b3 x y = 3 * x ^ 2 + 2 * x * y + 5 * y ^ 2 ∧
      eval b4 x y = 3 * x ^ 2 - 2 * x * y + 5 * y ^ 2) ∧
    (∀ f : F, equivalent f b1 ∨ equivalent f b2 ∨ equivalent f b3 ∨ equivalent f b4) ∧
    (¬ equivalent b1 b2 ∧ ¬ equivalent b1 b3 ∧ ¬ equivalent b1 b4 ∧
      ¬ equivalent b2 b3 ∧ ¬ equivalent b2 b4 ∧ ¬ equivalent b3 b4) ∧
    (cls b1 = 1 ∧ cls b2 = c ^ 2 ∧ cls b3 = c ∧ cls b4 = c ^ 3) := by
  refine ⟨?_, reduced, ?_, unit56, Q_class.symm.trans square_class.symm, P_class.symm, minus_class⟩
  · intro x y
    simp [eval, b1, b2, b3, b4]
    ring
  · obtain ⟨a, b, d, e, f, g⟩ := distinct56
    exact ⟨mt cls_iff.mpr a, mt cls_iff.mpr b, mt cls_iff.mpr d, mt cls_iff.mpr e,
      mt cls_iff.mpr f, mt cls_iff.mpr g⟩

theorem classes :
    Nat.card C = 4 ∧ P.val = span {3, 1 + w} ∧ Q.val = span {2, w} ∧
    P.val.IsPrime ∧ Q.val.IsPrime ∧ size P = 3 ∧ size Q = 2 ∧
    Q.val ^ 2 = span {2} ∧ ¬ Q.val.IsPrincipal ∧
    (∀ x y : ℤ, x ^ 2 + 14 * y ^ 2 ≠ 2) ∧
    (nm (2 - w) = 18 ∧ 2 - w ∈ P.val ∧ 2 - w ∉ (bar P).val ∧ 2 - w ∈ Q.val) ∧
    span {2 - w} = Q.val * P.val ^ 2 ∧ c = cl P ∧ c ^ 2 = (cl Q)⁻¹ ∧
    (cl Q)⁻¹ = cl Q ∧ cl Q ≠ 1 ∧ orderOf c = 4 ∧
    (∀ d : C, d ∈ Subgroup.zpowers c) ∧ (∀ d : C, d = 1 ∨ d = c ∨ d = c ^ 2 ∨ d = c ^ 3) :=
  ⟨card, rfl, rfl, P_prime, Q_prime, normP, normQ, ramified, Q_nonprincipal,
    avoid 2 (by decide) (by decide), small, small_ideal, rfl, square_class.trans q_inverse.symm,
    q_inverse, q_ne, order, generates, cycle⟩

/-- The two last classes have the same rational primes. The density is for
prime ideals of prime norm, and each set of rational primes is infinite. -/
theorem which_primes :
    type_of% classification ∧ type_of% Table.below ∧
    (∀ d : C, Primes.HasDensity (Density.row d) (1 / 4) ∧ (Density.row d).Infinite) ∧
    (∀ d : C, {p : ℕ | occurs p d}.Infinite) ∧ {p : ℕ | p.Prime ∧ represents b1 p}.Infinite := by
  refine ⟨classification, Table.below, Density.densities, Density.primes, ?_⟩
  have he : {p : ℕ | p.Prime ∧ represents b1 p} = {p : ℕ | occurs p 1} :=
    Set.ext fun p => (rows p).1.symm
  rw [he]
  exact Density.primes _

theorem two_lengths :
    (nm (5 + 2*w) = 81 ∧ 5 + 2*w ∈ P.val ∧ 5 + 2*w ∉ (bar P).val) ∧
    P.val ^ 4 = span {5 + 2*w} ∧ (P.val ^ 4).IsPrincipal ∧
    ((81 : O) = 3 * 3 * 3 * 3 ∧ (81 : O) = (5 + 2*w) * (5 - 2*w)) ∧
    Irreducible (3 : O) ∧ Irreducible (5 + 2*w) ∧ Irreducible (5 - 2*w) ∧
    (∀ x y : ℤ, x ^ 2 + 14 * y ^ 2 ≠ 3) ∧ type_of% (@Lengths.norms) ∧
    type_of% (@Lengths.factor) ∧ type_of% Lengths.not_principal ∧
    type_of% Lengths.lengths ∧ type_of% Lengths.at_most_two :=
  ⟨large, fourth.symm, ⟨⟨_, fourth.symm⟩⟩, Lengths.products, Lengths.three, Lengths.plus,
    Lengths.minus, avoid 3 (by decide) (by decide), @Lengths.norms, @Lengths.factor,
    Lengths.not_principal, Lengths.lengths, Lengths.at_most_two⟩

example : occurs 23 1 ∧ occurs 7 (c ^ 2) ∧ occurs 3 c ∧ occurs 3 (c ^ 3) :=
  ⟨((Table.below 23).1.mpr (by decide)).2, ((Table.below 7).2.1.mpr (by decide)).2,
    ((Table.below 3).2.2.1.mpr (by decide)).2, ((Table.below 3).2.2.2.mpr (by decide)).2⟩

theorem four_colours :
    type_of% integers ∧ type_of% forms ∧ type_of% classes ∧ type_of% which_primes ∧
    type_of% two_lengths :=
  ⟨integers, forms, classes, which_primes, two_lengths⟩

end Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.FourColours
