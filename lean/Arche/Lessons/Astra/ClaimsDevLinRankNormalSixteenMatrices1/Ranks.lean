import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinRankNormalSixteenMatrices1.Ranks
open Matrix
abbrev Mat := Matrix (Fin 3) (Fin 3) (ZMod 2)
noncomputable def count (r : ℕ) := Nat.card {A : Mat // A.rank = r}

theorem total : Nat.card Mat = 512 := by
  change Nat.card (Fin 3 → Fin 3 → ZMod 2) = 512
  simp [Nat.card_eq_fintype_card, ZMod.card]

theorem zero : count 0 = 1 := by
  have h0 (A : Mat) (ha : A.rank = 0) : A = 0 := by
    rw [← finrank_range_mulVecLin, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at ha
    ext i j
    simpa using congrFun (LinearMap.congr_fun ha (Pi.single j 1)) i
  let _ : Nonempty {A : Mat // A.rank = 0} := ⟨⟨0,rank_zero⟩⟩
  let _ : Subsingleton {A : Mat // A.rank = 0} :=
    ⟨fun A B => Subtype.ext ((h0 _ A.2).trans (h0 _ B.2).symm)⟩
  exact Nat.card_unique

theorem partition : count 0 + count 1 + count 2 + count 3 = 512 := by
  let r : Mat → Fin 4 := fun A => ⟨A.rank,Nat.lt_succ_of_le A.rank_le_width⟩
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv r)
  rw [Nat.card_sigma, total] at h
  have f (i : Fin 4) : Nat.card {A : Mat // r A = i} = count i.val :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ => Fin.ext_iff)
  simp_rw [f] at h
  simpa [Fin.sum_univ_succ, add_assoc] using h

theorem full : Nat.card {A : Matrix (Fin 3) (Fin 3) (ZMod 2) // A.rank = 3} = 168 := by
  have unit (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) : A.rank = 3 ↔ IsUnit A := by
    rw [← Matrix.mulVec_surjective_iff_isUnit, Matrix.mulVec_surjective_iff_rank_eq_card,
      Fintype.card_fin]
  let e : {A : Matrix (Fin 3) (Fin 3) (ZMod 2) // A.rank = 3} ≃
      Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) :=
    { toFun := fun A => ((unit A.val).mp A.property).unit
      invFun := fun A => ⟨A.val, (unit _).mpr A.isUnit⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Units.ext rfl }
  rw [Nat.card_congr e, Matrix.card_GL_field]
  simp [Fin.prod_univ_three]


open Matrix

private abbrev V := Fin 3 → ZMod 2
private abbrev NZ := {v : V // v ≠ 0}

private lemma entry (v : NZ) : ∃ i, v.val i = 1 := by
  by_contra! h
  apply v.property
  funext i
  exact (show ∀ a : ZMod 2, a ≠ 1 → a = 0 by decide) _ (h i)

private lemma rank (x y : NZ) : (vecMulVec x.val y.val).rank = 1 := by
  have hle := rank_vecMulVec_le x.val y.val
  suffices (vecMulVec x.val y.val).rank ≠ 0 by omega
  intro h
  rw [← finrank_span_range_col, Submodule.finrank_eq_zero] at h
  obtain ⟨j, hj⟩ := entry y
  have hx : (vecMulVec x.val y.val).col j ∈ Submodule.span (ZMod 2)
      (Set.range (vecMulVec x.val y.val).col) := Submodule.subset_span ⟨j, rfl⟩
  rw [h, Submodule.mem_bot] at hx
  apply x.property
  funext i
  simpa [col, hj, vecMulVec_apply] using congrFun hx i

private def pair (p : NZ × NZ) :
    {A : Matrix (Fin 3) (Fin 3) (ZMod 2) // A.rank = 1} :=
  ⟨_, rank p.1 p.2⟩

private lemma inj : Function.Injective pair := by
  rintro ⟨x,y⟩ ⟨z,w⟩ h
  have e : ∀ i j, x.val i * y.val j = z.val i * w.val j :=
    fun i j => congrFun (congrFun (congrArg Subtype.val h) i) j
  obtain ⟨i, hi⟩ := entry x
  obtain ⟨j, hj⟩ := entry y
  have h' : z.val i * w.val j = 1 := by rw [← e, hi, hj, one_mul]
  obtain ⟨hi', hj'⟩ := (show ∀ a b : ZMod 2, a*b = 1 → a = 1 ∧ b = 1 by decide) _ _ h'
  exact Prod.ext (Subtype.ext (funext fun k => by simpa [hj,hj'] using e k j))
    (Subtype.ext (funext fun k => by simpa [hi,hi'] using e i k))

private lemma surj : Function.Surjective pair := by
  rintro ⟨A,h⟩
  have h0 : A ≠ 0 := by rintro rfl; simp at h
  rw [← finrank_span_range_col, finrank_eq_one_iff'] at h
  obtain ⟨v,hv,h⟩ := h
  choose c hc using fun j => h ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  have he : vecMulVec v.val c = A := by
    ext i j
    change v.val i * c j = A i j
    rw [mul_comm]
    exact congrFun (congrArg Subtype.val (hc j)) i
  have hne : c ≠ 0 := by
    intro h
    apply h0
    rw [← he, h]
    ext
    simp
  exact ⟨(⟨v.val, fun h => hv (Subtype.ext h)⟩, ⟨c,hne⟩), Subtype.ext he⟩

theorem outer : Nat.card {A : Matrix (Fin 3) (Fin 3) (ZMod 2) // A.rank = 1} = 49 := by
  rw [← Nat.card_congr (Equiv.ofBijective pair ⟨inj,surj⟩), Nat.card_prod]
  have h : Nat.card NZ = 7 := by
    simp [NZ, V, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ZMod.card]
  rw [h]


theorem certificate :
    Nat.card Mat = 512 ∧ count 0 = 1 ∧ count 1 = 49 ∧ count 2 = 294 ∧ count 3 = 168 := by
  have ho : count 1 = 49 := outer
  have hf : count 3 = 168 := full
  refine ⟨total, zero, ho, ?_, hf⟩
  have h := partition
  rw [zero, ho, hf] at h
  omega

end Arche.Lessons.Astra.ClaimsDevLinRankNormalSixteenMatrices1.Ranks
