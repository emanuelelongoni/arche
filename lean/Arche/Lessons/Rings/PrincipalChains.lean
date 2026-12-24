import Arche.Lessons.Rings.ExtremalIdeals

namespace Arche.PrincipalChains
open IdealChains TwoSidedIdeal
variable {R : Type*} [CommRing R] [IsDomain R]

def line (a : R) : TwoSidedIdeal R := (Ideal.span {a}).toTwoSided

omit [IsDomain R] in
theorem mem (a x : R) : x ∈ line a ↔ a ∣ x := by
  rw [line,Ideal.mem_toTwoSided,Ideal.mem_span_singleton]

theorem strict (a : R) (ne : a ≠ 0) (nu : ¬ IsUnit a) :
    StrictAnti (fun n : ℕ => line (a^n)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  apply lt_of_le_not_ge
  · intro x hx
    exact (mem _ _).mpr ((pow_dvd_pow _ n.le_succ).trans ((mem _ _).mp hx))
  intro back
  have d := (mem _ _).mp (back ((mem _ _).mpr (dvd_refl _)))
  obtain ⟨b,hb⟩ := d
  rw [pow_succ,mul_assoc] at hb
  exact nu (isUnit_iff_exists_inv.mpr ⟨b, (mul_left_cancel₀ (pow_ne_zero n ne)
    (hb.symm.trans (mul_one _).symm))⟩)

theorem notDCC (a : R) (ne : a ≠ 0) (nu : ¬ IsUnit a) : ¬ DCC R := by
  intro h
  have s := strict a ne nu
  obtain ⟨n,stop⟩ := h _ s.antitone
  exact (s n.lt_succ_self).ne (stop _ n.le_succ)

theorem powerTest (a : R) (ne : a ≠ 0) (nu : ¬ IsUnit a) :
    StrictAnti (fun n : ℕ => line (a^n)) ∧ ¬ DCC R :=
  ⟨strict a ne nu,notDCC a ne nu⟩

theorem pid [IsPrincipalIdealRing R] : ACC R ∧ (DCC R ↔ IsField R) := by
  refine ⟨?_,?_,?_⟩
  · apply reverseChain
    intro I
    let a := Submodule.IsPrincipal.generator I.asIdeal
    have e : Ideal.span {a} = I.asIdeal := I.asIdeal.span_singleton_generator
    refine ⟨{a},?_⟩
    rw [Finset.coe_singleton]
    apply le_antisymm
    · rw [span_le,Set.singleton_subset_iff,SetLike.mem_coe,← mem_asIdeal,← e]
      exact Ideal.mem_span_singleton_self a
    intro x hx
    have d : x ∈ Ideal.span {a} := e.symm ▸ (show x ∈ I.asIdeal from hx)
    obtain ⟨k,rfl⟩ := Ideal.mem_span_singleton.mp d
    exact (span ({a} : Set R)).mul_mem_right a k (subset_span (Set.mem_singleton a))
  · intro h
    refine ⟨exists_pair_ne R,mul_comm,?_⟩
    intro a ne
    have u : IsUnit a := Classical.byContradiction fun nu => notDCC a ne nu h
    exact u.exists_right_inv
  · intro h
    let _ := h.toField
    exact (ExtremalIdeals.field R).2

private theorem positive (I : TwoSidedIdeal ℤ) (ne : ∃ x ∈ I, x ≠ (0:ℤ)) :
    ∃ n : ℕ, 0 < n ∧ I = line (n:ℤ) := by
  let a := Submodule.IsPrincipal.generator I.asIdeal
  have e : Ideal.span {a} = I.asIdeal := I.asIdeal.span_singleton_generator
  have he : I = line a := by
    ext x
    rw [mem,← Ideal.mem_span_singleton,e,mem_asIdeal]
  have nz : a ≠ 0 := by
    obtain ⟨x,hx,h⟩ := ne
    rw [he,mem] at hx
    rintro eq
    exact h (by simpa [eq] using hx)
  refine ⟨a.natAbs,Int.natAbs_pos.mpr nz,?_⟩
  ext x
  rw [he,mem,mem,Int.natCast_natAbs,abs_dvd]

theorem integer : ACC ℤ ∧ ¬ DCC ℤ := by
  refine ⟨?_,?_⟩
  · intro c hc
    classical
    let S (d : ℕ) := 0 < d ∧ ∃ n, c n = line (d:ℤ)
    by_cases some : ∃ d, S d
    · obtain ⟨dpos,i,e⟩ := Nat.find_spec some
      refine ⟨i,fun j ij => ?_⟩
      have m : (Nat.find some : ℤ) ∈ c j := hc ij (by rw [e,mem])
      have pos : 0 < (Nat.find some : ℤ) := by exact_mod_cast dpos
      obtain ⟨b,bp,t⟩ := positive (c j) ⟨_,m,pos.ne'⟩
      have small := Nat.find_min' some (show S b from ⟨bp,j,t⟩)
      rw [t,mem] at m
      have big : b ≤ Nat.find some := by exact_mod_cast (Int.le_of_dvd pos m)
      rw [t,e,le_antisymm big small]
    · refine ⟨0,fun j hj => le_antisymm ?_ (hc hj)⟩
      intro x hx
      by_cases z : x = 0
      · rw [z]; exact (c 0).zero_mem
      obtain ⟨d,h,t⟩ := positive (c j) ⟨x,hx,z⟩
      exact False.elim (some ⟨d,h,j,t⟩)
  · intro h
    have s : StrictAnti (fun n : ℕ => span ({(2:ℤ)^n} : Set ℤ)) := fun _ _ hij => powers hij
    obtain ⟨n,stop⟩ := h _ s.antitone
    exact (s n.lt_succ_self).ne (stop _ n.le_succ)

open Polynomial
theorem polynomial (K : Type*) [Field K] :
    ACC K[X] ∧ StrictAnti (fun n : ℕ => line ((X : K[X])^n)) ∧ ¬ DCC K[X] := by
  have nu := not_isUnit_of_natDegree_pos (X:K[X]) (by simp)
  refine ⟨?_,strict X X_ne_zero nu,notDCC X X_ne_zero nu⟩
  intro c hc
  by_cases some : ∃ i, ∃ f ∈ c i, f ≠ (0:K[X])
  · obtain ⟨i,f,hf,ne⟩ := some
    let D := {d : Associates K[X] // d ∣ Associates.mk f}
    let _ : Fintype D := UniqueFactorizationMonoid.fintypeSubtypeDvd _
      (Associates.mk_ne_zero.mpr ne)
    let T := {I : TwoSidedIdeal K[X] | f ∈ I}
    let gen (I : T) := Submodule.IsPrincipal.generator I.val.asIdeal
    have e (I : T) : Ideal.span {gen I} = I.val.asIdeal := I.val.asIdeal.span_singleton_generator
    let u : T → D := fun I => ⟨Associates.mk (gen I),Associates.mk_dvd_mk.mpr
      (Ideal.mem_span_singleton.mp (show f ∈ Ideal.span {gen I} by rw [e]; exact I.property))⟩
    have inj : Function.Injective u := by
      intro I J eq
      have same := Ideal.span_singleton_eq_span_singleton.mpr
        (Associates.mk_eq_mk_iff_associated.mp
          (show Associates.mk (gen I) = Associates.mk (gen J) from congrArg Subtype.val eq))
      rw [e,e] at same
      apply Subtype.ext
      ext x
      rw [← mem_asIdeal,← mem_asIdeal (I:=J.val),same]
    have ft : T.Finite := Set.finite_coe_iff.mp (Finite.of_injective u inj)
    let S := c '' Set.Ici i
    have fs : S.Finite := ft.subset (by rintro _ ⟨j,hj,rfl⟩; exact hc hj hf)
    obtain ⟨_,⟨j,hj,rfl⟩,maxi⟩ := fs.exists_maximal ⟨c i,i,by simp,rfl⟩
    exact ⟨j,fun m hm => le_antisymm
      (maxi (show c m ∈ S from ⟨m,le_trans hj hm,rfl⟩) (hc hm)) (hc hm)⟩
  refine ⟨0,fun j hj => le_antisymm ?_ (hc hj)⟩
  intro x hx
  have h : x = 0 := Classical.byContradiction fun ne => some ⟨j,x,hx,ne⟩
  rw [h]; exact (c 0).zero_mem

end Arche.PrincipalChains
