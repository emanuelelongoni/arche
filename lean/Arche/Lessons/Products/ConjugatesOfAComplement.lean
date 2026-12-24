import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group

namespace Arche.Lessons.Products.ConjugatesOfAComplement
set_option maxHeartbeats 4000000
variable {G : Type*} [Group G] (N H : Subgroup G)
def orbitPt (g : G) := MulAut.conj g '' (H : Set G)
def C := N ⊓ Subgroup.centralizer (H : Set G)
def coset (n : N) := {x : G | (n : G)⁻¹ * x ∈ C N H}

lemma translate (m n : G) :
    orbitPt H n = orbitPt H m ↔ m⁻¹ * n ∈ (Subgroup.normalizer (H : Set G)) := by
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro eq x
    constructor
    · intro hx
      have a : MulAut.conj n x ∈ orbitPt H m := eq ▸ Set.mem_image_of_mem _ hx
      obtain ⟨y,hy,e⟩ := a
      rw [show m⁻¹*n*x*(m⁻¹*n)⁻¹ = y from by
        simpa [MulAut.conj_apply,mul_assoc] using congrArg (fun z => m⁻¹*z*m) e.symm]
      exact hy
    · intro hx
      have a : MulAut.conj n x ∈ orbitPt H m :=
        ⟨_,hx, by simp [MulAut.conj_apply,mul_assoc]⟩
      rw [← eq] at a
      obtain ⟨y,hy,e⟩ := a
      exact (MulAut.conj n).injective e ▸ hy
  · intro h
    ext x
    simp only [orbitPt, Set.mem_image]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨_, (h y).mp hy, by simp [MulAut.conj_apply, mul_assoc]⟩
    · rintro ⟨y,hy,rfl⟩
      refine ⟨n⁻¹*m*y*(n⁻¹*m)⁻¹, (h _).mpr ?_, by simp [MulAut.conj_apply, mul_assoc]⟩
      simpa [mul_assoc] using hy

lemma step1 [N.Normal] (meet : ∀ x ∈ N, x ∈ H → x = (1:G)) :
    N ⊓ (Subgroup.normalizer (H : Set G)) = C N H := by
  ext n
  simp only [C, Subgroup.mem_inf, Subgroup.mem_centralizer_iff, SetLike.mem_coe]
  refine ⟨fun ⟨hn,h⟩ => ⟨hn, fun x hx => ?_⟩,
    fun ⟨hn,h⟩ => ⟨hn, Subgroup.mem_normalizer_iff.mpr fun x => ?_⟩⟩
  · have a := N.mul_mem hn (Subgroup.Normal.conj_mem _ (N.inv_mem hn) x)
    rw [← mul_assoc, ← mul_assoc] at a
    have b := meet _ a (H.mul_mem ((Subgroup.mem_normalizer_iff.mp h x).mp hx) (H.inv_mem hx))
    exact ((mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp b))).symm
  · constructor
    · intro hx
      rwa [← h x hx, mul_inv_cancel_right]
    · intro hx
      have e := h _ hx
      have : n*x*n⁻¹ = x := by
        calc
          _ = n⁻¹ * (n*x*n⁻¹*n) := by rw [e]; simp
          _ = x := by simp [mul_assoc]
      rwa [this] at hx

lemma step2 (n h : G) (hh : h ∈ H) : orbitPt H (n*h) = orbitPt H n :=
  (translate H _ _).mpr (by simpa using H.le_normalizer hh)

theorem certificate [N.Normal] (meet : ∀ x ∈ N, x ∈ H → x = (1:G))
    (cover : ∀ g : G, ∃ n ∈ N, ∃ h ∈ H, n*h = g) :
    N ⊓ (Subgroup.normalizer (H : Set G)) = C N H ∧
    (∀ g : G, g ∈ (Subgroup.normalizer (H : Set G)) ↔ ∃ n ∈ C N H, ∃ h ∈ H, n*h = g) ∧
    (∀ n m : N, orbitPt H n = orbitPt H m ↔ coset N H n = coset N H m) ∧
    ∃ F : Set.range (coset N H) ≃ Set.range (orbitPt H),
      ∀ n : N, (F ⟨coset N H n,n,rfl⟩).val = orbitPt H n := by
  have s1 := step1 N H meet
  have s3 : ∀ g : G, g ∈ (Subgroup.normalizer (H : Set G)) ↔ ∃ n ∈ C N H, ∃ h ∈ H, n*h = g := by
    have reduce (n h : G) (hh : h ∈ H) :
        n*h ∈ Subgroup.normalizer (H : Set G) ↔ n ∈ Subgroup.normalizer (H : Set G) := by
      have a := translate H 1 (n*h)
      have b := translate H 1 n
      rw [step2 H n h hh, inv_one,one_mul] at a
      rw [inv_one,one_mul] at b
      exact a.symm.trans b
    rw [← s1]
    intro g
    constructor
    · obtain ⟨n,hn,h,hh,rfl⟩ := cover g
      exact fun hg => ⟨n,⟨hn,(reduce n h hh).mp hg⟩,h,hh,rfl⟩
    · rintro ⟨n,hn,h,hh,rfl⟩
      exact (reduce n h hh).mpr hn.2
  have s4 : ∀ n m : N, orbitPt H n = orbitPt H m ↔ coset N H n = coset N H m := by
    intro n m
    rw [translate]
    have hn := N.mul_mem (N.inv_mem m.property) n.property
    constructor
    · intro h
      have a : (m:G)⁻¹ * n ∈ C N H := s1 ▸ (show _ ∈ N ⊓ (Subgroup.normalizer (H : Set G)) from ⟨hn,h⟩)
      ext x
      exact ⟨fun b => by simpa [coset,mul_assoc] using (C N H).mul_mem a b,
        fun b => by simpa [coset,mul_assoc] using (C N H).mul_mem ((C N H).inv_mem a) b⟩
    · intro e
      have a : (n:G) ∈ coset N H m := e ▸ (show (n:G) ∈ coset N H n by simp [coset])
      change (m:G)⁻¹ * n ∈ C N H at a
      rw [← s1] at a
      exact a.2
  let f : Set.range (coset N H) → Set.range (orbitPt H) :=
    fun x => ⟨orbitPt H x.property.choose,_,rfl⟩

  have he (n : N) : (f ⟨coset N H n,n,rfl⟩).val = orbitPt H n :=
    (s4 _ _).mpr (Exists.choose_spec (show coset N H n ∈ Set.range (coset N H) from ⟨n,rfl⟩))
  refine ⟨s1,s3,s4,Equiv.ofBijective f ⟨?_,?_⟩,he⟩
  · intro x y e
    exact Subtype.ext (x.property.choose_spec.symm.trans
      (((s4 _ _).mp (congrArg Subtype.val e)).trans y.property.choose_spec))
  · rintro ⟨_,g,rfl⟩
    obtain ⟨n,hn,h,hh,rfl⟩ := cover g
    exact ⟨_,Subtype.ext ((he ⟨n,hn⟩).trans (step2 H n h hh).symm)⟩
#print axioms certificate
end Arche.Lessons.Products.ConjugatesOfAComplement
