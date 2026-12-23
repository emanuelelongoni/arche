import Mathlib
namespace Arche.Lessons.ModulesPid.SolveIntegers
open Matrix Module
variable {m n : ℕ}
abbrev Vec (m : ℕ) := Fin m → ℤ
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℤ

def LocalSol (A : Mat m n) (b : Vec m) :=
  ∀ N : ℕ, 0 < N → ∃ x z, b = A *ᵥ x + (N : ℤ) • z

lemma reduce (A : Mat m n) (b : Vec m) (h : ∃ x, A *ᵥ x = b) : LocalSol A b := by
  obtain ⟨x,rfl⟩ := h
  exact fun _ _ => ⟨x,0,by simp⟩

lemma scalar (d c : ℤ)
    (h : ∀ N : ℕ, 0 < N → ∃ y z : ℤ, c = d*y + N*z) : d ∣ c := by
  by_cases hd : d = 0
  · subst d
    obtain ⟨y,z,e⟩ := h (c.natAbs+1) (by omega)
    have dz : ((c.natAbs+1 : ℕ) : ℤ) ∣ c := ⟨z,by simpa using e⟩
    exact zero_dvd_iff.mpr (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dz (by omega))
  obtain ⟨y,z,e⟩ := h d.natAbs (by omega)
  rw [e]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (Int.dvd_natCast.mpr dvd_rfl) _)

lemma diagonal {S : Submodule ℤ (Vec m)} {r : ℕ}
    (D : Basis.SmithNormalForm S (Fin m) r) (b : Vec m)
    (h : ∀ N : ℕ, 0 < N → ∃ (v : S) (z : Vec m), b = v.val + (N : ℤ) • z) :
    b ∈ S := by
  have div (i : Fin r) : D.a i ∣ D.bM.repr b (D.f i) := by
    apply scalar
    intro N hn
    obtain ⟨v,z,e⟩ := h N hn
    refine ⟨D.bN.repr v i,D.bM.repr z (D.f i),?_⟩
    rw [e, map_add, map_smul]
    simp
  choose y hy using div
  let v := D.bN.equivFun.symm y
  suffices b = v.val by rw [this]; exact v.property
  apply D.bM.ext_elem
  intro j
  by_cases hj : j ∈ Set.range D.f
  · obtain ⟨i,rfl⟩ := hj
    rw [hy, D.repr_apply_embedding_eq_repr_smul]
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact congrArg (D.a i * ·) (congrFun (D.bN.equivFun.apply_symm_apply y) i).symm
  rw [D.repr_eq_zero_of_notMem_range v hj]
  apply zero_dvd_iff.mp
  apply scalar
  intro N hn
  obtain ⟨w,z,e⟩ := h N hn
  refine ⟨0,D.bM.repr z j,?_⟩
  rw [e, map_add, map_smul]
  simp [D.repr_eq_zero_of_notMem_range w hj]

/-- mod.pid.solve-integers.proof-by-smith -/
theorem smith (A : Mat m n) (b : Vec m) : (∃ x, A *ᵥ x = b) ↔ LocalSol A b := by
  refine ⟨reduce A b, fun h => ?_⟩
  let S := LinearMap.range A.mulVecLin
  obtain ⟨r,D⟩ := S.smithNormalForm (Pi.basisFun ℤ _)
  apply diagonal D b
  intro N hn
  obtain ⟨x,z,e⟩ := h N hn
  exact ⟨⟨_,⟨x,rfl⟩⟩,z,e⟩

abbrev Circle := AddCircle (1 : ℚ)

lemma separate {G : Type} [AddCommGroup G] {a : G} (ha : a ≠ 0) :
    ∃ χ : G →+ Circle, χ a ≠ 0 := by
  let S := Submodule.span ℤ {a}
  let g : S →+ Circle := CharacterModule.ofSpanSingleton a
  obtain ⟨χ,hχ⟩ := (Module.Baer.of_divisible Circle).extension_property_addMonoidHom
    S.subtype.toAddMonoidHom S.subtype_injective g
  refine ⟨χ, fun e => ha (CharacterModule.eq_zero_of_ofSpanSingleton_apply_self a ?_)⟩
  change g ⟨a,Submodule.mem_span_singleton_self a⟩ = 0
  rw [← hχ]
  exact e

lemma denominator (χ : Vec m →+ Circle) :
    ∃ N : ℕ, 0 < N ∧ ∃ u : Vec m, ∀ v, χ v = (u ⬝ᵥ v) • (((N : ℚ)⁻¹ : ℚ) : Circle) := by
  let B := Pi.basisFun ℤ (Fin m)
  have reps (i : Fin m) : ∃ q : ℚ, (q : Circle) = χ (B i) :=
    QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) _
  choose q hq using reps
  let N := ∏ i, (q i).den
  have pos : 0 < N := Finset.prod_pos fun i _ => (q i).den_pos
  have common (i : Fin m) : (q i).den ∣ N :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose k hk using common
  let u : Vec m := fun i => k i * (q i).num
  have frac (i : Fin m) : χ (B i) = u i • (((N : ℚ)⁻¹ : ℚ) : Circle) := by
    rw [← hq, ← AddCircle.coe_zsmul]
    congr 1
    rw [zsmul_eq_mul, ← div_eq_mul_inv, eq_div_iff (by positivity)]
    simp only [u,Int.cast_mul,Int.cast_natCast,← Rat.den_mul_eq_num]
    rw [hk i, Nat.cast_mul]
    ring
  refine ⟨N,pos,u,fun v => ?_⟩
  conv_lhs => rw [← B.sum_repr v]
  rw [map_sum, dotProduct, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, frac, smul_smul, mul_comm]
  rfl

/-- mod.pid.solve-integers.proof-by-characters -/
theorem characters (A : Mat m n) (b : Vec m) : (∃ x, A *ᵥ x = b) ↔ LocalSol A b := by
  refine ⟨reduce A b, fun h => ?_⟩
  by_contra hb
  let S := LinearMap.range A.mulVecLin
  obtain ⟨χ,hχ⟩ := separate (a := S.mkQ b)
    (fun e => hb ((Submodule.Quotient.mk_eq_zero S).mp e))
  let ψ := χ.comp S.mkQ.toAddMonoidHom
  obtain ⟨N,pos,u,row⟩ := denominator ψ
  have kill : (N : ℤ) • (((N : ℚ)⁻¹ : ℚ) : Circle) = 0 := by
    rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff]
    exact ⟨1,by simp [zsmul_eq_mul, pos.ne']⟩
  have van (x : Vec n) : ψ (A *ᵥ x) = 0 := by
    change χ (S.mkQ _) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr
      (show A *ᵥ x ∈ S from ⟨x,rfl⟩), map_zero]
  obtain ⟨x,z,e⟩ := h N pos
  apply hχ
  change ψ b = 0
  rw [e,map_add,van,zero_add,map_zsmul,row,smul_comm,kill,smul_zero]
end Arche.Lessons.ModulesPid.SolveIntegers
