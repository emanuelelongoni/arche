import Arche.Lessons.CertFour.LinEuclidean.Decomposition

namespace Arche.Lessons.CertFour.LinEuclidean.Conjugation
open Shared FollowBasis Decomposition

/-- An element of `O₂` is linear, so it carries a shift by `a` to a shift by `s(a)`. -/
lemma conj {s : Equiv.Perm Plane} (hs : s ∈ orth) (a : Plane) : s * tp a * s⁻¹ = tp (s a) := by
  have lin : IsLinearMap ℝ s := (followBasis.2.2.2.1.1 s hs).1
  ext1 x
  change s (s⁻¹ x + a) = x + s a
  rw [lin.map_add, show s (s⁻¹ x) = x from s.apply_symm_apply x]

lemma past {s : Equiv.Perm Plane} (hs : s ∈ orth) (b : Plane) : s * tp b = tp (s b) * s := by
  rw [← conj hs, inv_mul_cancel_right]

/-- Every conjugate of a translation is a translation: write `g = t_b s`. -/
lemma normal : T.Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨a, ha⟩ := mem_transl.1 (show n.1 ∈ transl from hn)
  obtain ⟨s, hs, hg⟩ := product g.2
  set b := g.1 0
  have : g.1 * n.1 * g.1⁻¹ = tp (s a) := by
    calc g.1 * n.1 * g.1⁻¹ = tp b * (s * tp a * s⁻¹) * (tp b)⁻¹ := by rw [ha, hg]; group
      _ = tp (s a) := by rw [conj hs, tp_inv, tp_mul, tp_mul]; congr 1; abel
  change g.1 * n.1 * g.1⁻¹ ∈ transl
  rw [this]; exact tp_mem _

lemma exists_part (f : euclid) : ∃ s : orth, ∃ a, f.1 = tp a * s.1 :=
  let ⟨s, hs, h⟩ := product f.2; ⟨⟨s, hs⟩, _, h⟩

lemma part_unique {a b : Plane} {s r : orth} (h : tp a * s.1 = tp b * r.1) : s = r :=
  RulesMatrices.orth_ext (unique s.2.2 r.2.2 (congrArg DFunLike.coe h)).2

/-- `L(t_a s) = s`, a homomorphism by `t_a s t_b r = t_{a + s(b)} s r`. -/
noncomputable def L : euclid →* orth := MonoidHom.mk' (fun f => (exists_part f).choose) fun f g => by
  obtain ⟨a, ha⟩ := (exists_part f).choose_spec
  obtain ⟨b, hb⟩ := (exists_part g).choose_spec
  obtain ⟨c, hc⟩ := (exists_part (f * g)).choose_spec
  set s := (exists_part f).choose
  set r := (exists_part g).choose
  refine part_unique (a := c) (b := a + s.1 b) ?_
  calc _ = f.1 * g.1 := hc.symm
    _ = tp a * (s.1 * tp b) * r.1 := by rw [ha, hb]; simp only [mul_assoc]
    _ = tp (a + s.1 b) * (s.1 * r.1) := by rw [past s.2, ← tp_mul]; simp only [mul_assoc]

lemma L_eq (f : euclid) (a : Plane) (s : orth) (h : f.1 = tp a * s.1) : L f = s := by
  obtain ⟨b, hb⟩ := (exists_part f).choose_spec
  exact part_unique (hb.symm.trans h)

lemma L_surjective : Function.Surjective L := fun s =>
  ⟨⟨s.1, orth_le s.2⟩, L_eq _ 0 s (by rw [tp_zero, one_mul])⟩

lemma L_ker : L.ker = T := by
  ext f
  obtain ⟨s, a, h⟩ := exists_part f
  rw [MonoidHom.mem_ker, L_eq f a s h]
  change s = 1 ↔ f.1 ∈ transl
  constructor
  · rintro rfl
    rw [h]; exact mem_transl.2 ⟨a, mul_one _⟩
  · intro hf
    obtain ⟨b, hb⟩ := mem_transl.1 hf
    exact part_unique (a := a) (b := b) (h.symm.trans (hb.trans (mul_one _).symm))

/-- grp.linear.translations-normal-in-euclidean-group.proof-conjugation-formula -/
theorem conjugationFormula : TranslationsNormal :=
  ⟨fun _ hs a => conj hs a, normal, ⟨normal, T_inf_O, T_mul_O⟩,
    ⟨L, L_eq, L_surjective, L_ker⟩, quotient L L_surjective L_ker, translEquiv, fun _ => rfl⟩

end Arche.Lessons.CertFour.LinEuclidean.Conjugation
