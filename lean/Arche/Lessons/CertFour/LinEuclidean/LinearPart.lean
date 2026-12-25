import Arche.Lessons.CertFour.LinEuclidean.Decomposition

namespace Arche.Lessons.CertFour.LinEuclidean.LinearPart
open Shared FollowBasis Decomposition

/-- The linear part, written down without any choice: `x ↦ f(x) - f(0)`. -/
def lin (f : Plane → Plane) : Plane → Plane := fun x => f x - f 0

lemma lin_eq (f : Plane → Plane) : lin f = t (-f 0) ∘ f := by
  funext x; simp [lin, t, sub_eq_add_neg]

lemma lin_mem {f : Plane → Plane} (hf : f ∈ E2) : lin f ∈ O2 := by
  rw [lin_eq]; exact back hf

/-- `f(y) - f(y') = L(f)(y - y')`, because the linear part is linear. -/
lemma difference {f : Plane → Plane} (hf : f ∈ E2) (y y' : Plane) : f y - f y' = lin f (y - y') := by
  have l : IsLinearMap ℝ (lin f) := (followBasis.2.2.2.1.1 _ (lin_mem hf)).1
  rw [l.map_sub]; simp [lin]

lemma lin_comp {f : Plane → Plane} (hf : f ∈ E2) (g : Plane → Plane) :
    lin (f ∘ g) = lin f ∘ lin g := by
  funext x; exact difference hf (g x) (g 0)

/-- The linear part as a homomorphism `E₂ → O₂`. -/
noncomputable def L : euclid →* orth :=
  MonoidHom.mk' (fun f => RulesMatrices.toOrth (lin f.1) (lin_mem f.2)) fun f g =>
    RulesMatrices.orth_ext (lin_comp f.2 g.1)

lemma coe_L (f : euclid) : ⇑(L f).1 = lin f.1 := rfl

lemma L_eq (f : euclid) (a : Plane) (s : orth) (h : f.1 = tp a * s.1) : L f = s := by
  apply RulesMatrices.orth_ext
  funext x
  rw [coe_L, lin, h]
  change s.1 x + a - (s.1 0 + a) = s.1 x
  rw [s.2.2]; abel

lemma L_surjective : Function.Surjective L := fun s =>
  ⟨⟨s.1, orth_le s.2⟩, L_eq _ 0 s (by rw [tp_zero, one_mul])⟩

/-- `L(f)` is the identity exactly when `f` is the translation by `f(0)`. -/
lemma mem_ker_iff (f : euclid) : L f = 1 ↔ f.1 = tp (f.1 0) := by
  constructor
  · intro h
    ext1 x
    have : lin f.1 x = x := congrArg (fun g : orth => g.1 x) h
    change f.1 x = x + f.1 0
    rw [← sub_eq_iff_eq_add]; exact this
  · intro h
    exact L_eq f (f.1 0) 1 (h.trans (mul_one _).symm)

lemma L_ker : L.ker = T := by
  ext f
  rw [MonoidHom.mem_ker, mem_ker_iff]
  change _ ↔ f.1 ∈ transl
  rw [mem_transl]
  refine ⟨fun h => ⟨_, h⟩, ?_⟩
  rintro ⟨a, h⟩
  rw [h]; congr 1
  change a = 0 + a
  rw [zero_add]

lemma normal : T.Normal := by rw [← L_ker]; infer_instance

/-- Part 1 again: the conjugate has trivial linear part, and it sends `0` to `s(a)`. -/
lemma conj {s : Equiv.Perm Plane} (hs : s ∈ orth) (a : Plane) : s * tp a * s⁻¹ = tp (s a) := by
  let S : euclid := ⟨s, orth_le hs⟩
  let A : euclid := ⟨tp a, t_mem_E2 a⟩
  have hA : L A = 1 := by
    rw [← MonoidHom.mem_ker, L_ker]; exact tp_mem a
  have h : L (S * A * S⁻¹) = 1 := by
    rw [map_mul, map_mul, hA, mul_one, ← map_mul, mul_inv_cancel, map_one]
  have e := (mem_ker_iff _).1 h
  have v : (S * A * S⁻¹).1 0 = s a := by
    change s (s⁻¹ 0 + a) = s a
    rw [(inv_mem_O2 hs).2, zero_add]
  rw [v] at e
  exact e

/-- grp.linear.translations-normal-in-euclidean-group.proof-kernel-of-the-linear-part -/
theorem kernelOfLinearPart : TranslationsNormal :=
  ⟨fun _ hs a => conj hs a, normal, ⟨normal, T_inf_O, T_mul_O⟩,
    ⟨L, L_eq, L_surjective, L_ker⟩, quotient L L_surjective L_ker, translEquiv, fun _ => rfl⟩

end Arche.Lessons.CertFour.LinEuclidean.LinearPart
