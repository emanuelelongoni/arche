import Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Point
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

variable {Γ : Group2} {n : ℕ} {σ A : Orth}

lemma rotation_half : A ∈ pointGroup (half Γ) ↔ A ∈ pointGroup Γ ∧ dt A = 1 := by
  constructor
  · rintro ⟨g,⟨hg,l⟩,rfl⟩; exact ⟨⟨g,hg,rfl⟩,l⟩
  · rintro ⟨⟨g,hg,rfl⟩,l⟩; exact ⟨g,⟨hg,l⟩,rfl⟩

lemma all_rot (Γ : Group2) : ∀ A ∈ pointGroup (half Γ), dt A = 1 :=
  fun _ e => (rotation_half.mp e).2

lemma size (p : n ≠ 0) : Nat.card (C n) = n := by
  rw [C,Nat.card_zpowers]; exact ζ_order p

lemma as_pow (p : 0 < n) (e : A ∈ C n) : ∃ k : ℕ, R n ^ k = A := by
  have fin : IsOfFinOrder (R n) := orderOf_pos_iff.mp (by rw [R,ζ_order p.ne']; exact p)
  exact fin.mem_powers_iff_mem_zpowers.mpr e

lemma pos_sign (p : 0 < n) (e : A ∈ C n) : dt A = 1 := by
  obtain ⟨k,rfl⟩ := as_pow p e
  clear e
  induction k with
  | zero => rw [pow_zero,dt_one]
  | succ k ih => rw [pow_succ,dt_mul,ih,R_sign,one_mul]

lemma in_point (e : pointGroup (half Γ) = C n) (v : A ∈ C n) : A ∈ pointGroup Γ :=
  (rotation_half.mp (e.symm ▸ v)).1

lemma neg_case (u : σ ∈ pointGroup Γ) (s : dt σ = -1)
    (e : pointGroup (half Γ) = C n) (h : A ∈ pointGroup Γ) (a : dt A = -1) :
    A * σ ∈ C n := by
  rw [← e,rotation_half]
  exact ⟨mul_mem h u,by rw [dt_mul,a,s]; norm_num⟩

lemma two_halves (u : σ ∈ pointGroup Γ) (s : dt σ = -1)
    (e : pointGroup (half Γ) = C n) (h : A ∈ pointGroup Γ) :
    A ∈ C n ∨ ∃ B ∈ C n, A = B * σ := by
  rcases rot_or_refl A with l|r
  · exact Or.inl (e ▸ (rotation_half.mpr ⟨h,l.1⟩))
  · exact Or.inr ⟨A*σ,neg_case u s e h r.1,by rw [mul_assoc,refl_sq s,mul_one]⟩

lemma describe (p : 0 < n) (u : σ ∈ pointGroup Γ) (s : dt σ = -1)
    (e : pointGroup (half Γ) = C n) : PointData Γ n := by
  refine ⟨e,⟨σ,s,?_⟩,?_⟩
  · have sub : C n ≤ Subgroup.closure ({R n,σ} : Set Orth) :=
      Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
    apply le_antisymm
    · intro A a
      rcases two_halves u s e a with inC|⟨B,hB,rfl⟩
      · exact sub inC
      · exact mul_mem (sub hB) (Subgroup.subset_closure (by simp))
    · rw [Subgroup.closure_le]
      intro A a
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at a
      rcases a with rfl|rfl
      · exact in_point e (Subgroup.mem_zpowers _)
      · exact u
  · let f : C n ⊕ C n → pointGroup Γ := Sum.elim
      (fun a => ⟨a.val,in_point e a.property⟩)
      (fun a => ⟨a.val*σ,mul_mem (in_point e a.property) u⟩)
    have ne (a b : C n) : a.val ≠ b.val * σ := by
      intro q
      have r := congrArg dt q
      rw [pos_sign p a.property,dt_mul,pos_sign p b.property,s] at r
      norm_num at r
    have bij : Function.Bijective f := by
      constructor
      · rintro (a|a) (b|b) h
        all_goals have v := congrArg Subtype.val h
        · exact congrArg Sum.inl (Subtype.ext v)
        · exact (ne a b v).elim
        · exact (ne b a v.symm).elim
        · exact congrArg Sum.inr (Subtype.ext (mul_right_cancel (show a.val*σ=b.val*σ from v)))
      · rintro ⟨A,a⟩
        rcases two_halves u s e a with h|⟨B,h,rfl⟩
        · exact ⟨.inl ⟨A,h⟩,rfl⟩
        · exact ⟨.inr ⟨B,h⟩,rfl⟩
    have : Finite (C n) := Nat.finite_of_card_ne_zero (by rw [size p.ne']; exact p.ne')
    rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_sum,size p.ne',two_mul]

theorem mixed (g : IsCrystallographic Γ) (h : Mixed Γ) :
    ∃ n, (n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6) ∧ PointData Γ n := by
  obtain ⟨n,ok,e⟩ := Rotations.step1 (half_crystallographic g) (all_rot Γ)
  obtain ⟨⟨σ,u,s⟩,A,hA,hD,ne⟩ := h
  have hn : n ≠ 1 := by
    rintro rfl
    have a := rotation_half.mpr ⟨hA,hD⟩
    change pointGroup (half Γ) = C 1 at e
    rw [e,C,R_one,Subgroup.zpowers_one_eq_bot,Subgroup.mem_bot] at a
    exact ne a
  unfold allowed at ok
  exact ⟨n,by omega,describe (by omega) u s e⟩

end Arche.Lessons.Astra.GrpCrystalPatterns1.Point
