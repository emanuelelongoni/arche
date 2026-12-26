import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevRingNearFewestHundredColumns2.LeastNumber

open Submodule
noncomputable section

/-- Invert exactly the integers prime to three. -/
def S : Submonoid ℤ where
  carrier := {z | ¬ (3 : ℤ) ∣ z}
  one_mem' := by change ¬ (3 : ℤ) ∣ 1; decide
  mul_mem' := by
    intro a b ha hb h
    exact (show Prime (3 : ℤ) by norm_num).dvd_or_dvd h |>.elim ha hb

abbrev R := Localization S

def reduce (d : ℕ) (hd : 0 < d) : R →+* ZMod (3^d) :=
  IsLocalization.lift (M := S) (g := Int.castRingHom _) (by
    rintro ⟨z,hz⟩
    change ¬ (3 : ℤ) ∣ z at hz
    have hu : IsUnit (z.natAbs : ZMod (3^d)) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_three hd).mpr
        (fun h => hz (Int.natAbs_dvd_natAbs.mp h))
    change IsUnit (z : ZMod (3^d))
    rcases Int.natAbs_eq z with e | e
    · exact (congrArg (fun y : ℤ => IsUnit (y : ZMod (3^d))) e).mpr (by simpa using hu)
    · exact (congrArg (fun y : ℤ => IsUnit (y : ZMod (3^d))) e).mpr (by simpa using hu))

def red : R →+* ZMod 3 := reduce 1 (by decide)

def Least (M : Type) [AddCommGroup M] [Module R M] (n : ℕ) : Prop :=
  (∃ x : Fin n → M, span R (Set.range x) = ⊤) ∧
  ∀ k (x : Fin k → M), span R (Set.range x) = ⊤ → n ≤ k

/-- When all relations vanish modulo three, a generating list must already
span the full space of reduced coordinates. -/
private theorem count {M : Type} [AddCommGroup M] [Module R M] {n : ℕ}
    (f : (Fin n → R) →ₗ[R] M) (onto : Function.Surjective f)
    (ker : ∀ x, f x = 0 → ∀ i, red (x i) = 0) : Least M n := by
  constructor
  · refine ⟨f ∘ Pi.basisFun R (Fin n), ?_⟩
    rw [Set.range_comp, ← map_span, Module.Basis.span_eq, Submodule.map_top,
      LinearMap.range_eq_top.mpr onto]
  intro k x hx
  choose v hv using fun i => onto (x i)
  let A := fun c : Fin k → ZMod 3 => fun j => ∑ i, c i * red (v i j)
  have sur : Function.Surjective A := by
    intro y
    choose z hz using fun j => ZMod.ringHom_surjective red (y j)
    obtain ⟨a, ha⟩ := (mem_span_range_iff_exists_fun R).mp
      (show f z ∈ span R (Set.range x) by rw [hx]; trivial)
    have h : f ((∑ i, a i • v i) - z) = 0 := by
      simp only [map_sub, map_sum, map_smul, hv, ha, sub_self]
    refine ⟨fun i => red (a i), ?_⟩
    funext j
    have eq := ker _ h j
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub,
      map_sum, map_mul, hz, sub_eq_zero] at eq
    exact eq
  have h := Fintype.card_le_of_surjective A sur
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at h
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (3 : ℕ))).mp h

def first : Submodule R (Fin 3 → R) := R ∙ ![3,6,0]
def second : Submodule R (Fin 2 → R) := R ∙ ![1,2]

private theorem row1 : Least ((Fin 3 → R) ⧸ first) 3 := by
  apply count first.mkQ first.mkQ_surjective
  intro x hx i
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp ((Quotient.mk_eq_zero first).mp hx)
  rw [Pi.smul_apply, smul_eq_mul, map_mul]
  have h : red (![3,6,0] i) = 0 := by
    fin_cases i
    · change red 3 = 0; rw [map_ofNat]; decide
    · change red 6 = 0; rw [map_ofNat]; decide
    · exact map_zero red
  rw [h, mul_zero]

private theorem row2 : Least ((Fin 2 → R) ⧸ second) 1 := by
  let L : (Fin 1 → R) →ₗ[R] (Fin 2 → R) :=
    { toFun := fun x => ![0,x 0]
      map_add' := by intro x y; ext i; fin_cases i <;> simp
      map_smul' := by intro r x; ext i; fin_cases i <;> simp }
  apply count (second.mkQ.comp L)
  · intro y
    obtain ⟨v,rfl⟩ := second.mkQ_surjective y
    refine ⟨![v 1 - 2 * v 0], (Submodule.Quotient.eq second).mpr (mem_span_singleton.mpr ⟨-v 0,?_⟩)⟩
    ext i
    fin_cases i <;> simp [L]; ring
  · intro x hx i
    obtain ⟨a,ha⟩ := mem_span_singleton.mp ((Quotient.mk_eq_zero second).mp hx)
    have hz : a = 0 := by simpa [L] using congrFun ha 0
    have he : x 0 = 0 := by simpa [L,hz] using (congrFun ha 1).symm
    rw [Subsingleton.elim i 0, he, map_zero]

local instance mod9 : Module R (ZMod 9) := Module.compHom (ZMod 9) (reduce 2 (by decide))
local instance mod3 : Module R (ZMod 3) := Module.compHom (ZMod 3) red
local instance mod27 : Module R (ZMod 27) := Module.compHom (ZMod 27) (reduce 3 (by decide))

private theorem toThree {n : ℕ} (h : 3 ∣ n) (f : R →+* ZMod n) (x : R) (hx : f x = 0) :
    red x = 0 := by
  have e : red = (ZMod.castHom h (ZMod 3)).comp f :=
    IsLocalization.ringHom_ext S (RingHom.ext_int _ _)
  rw [e, RingHom.comp_apply, hx, map_zero]

private theorem row3 : Least (ZMod 9 × ZMod 3 × ZMod 27) 3 := by
  let a : R →+* ZMod 9 := reduce 2 (by decide)
  let b : R →+* ZMod 27 := reduce 3 (by decide)
  let L : (Fin 3 → R) →ₗ[R] ZMod 9 × ZMod 3 × ZMod 27 :=
    { toFun := fun x => (a (x 0), red (x 1), b (x 2))
      map_add' := by intro x y; simp
      map_smul' := by
        intro r x
        change (a (r * x 0), red (r * x 1), b (r * x 2)) =
          (a r * a (x 0), red r * red (x 1), b r * b (x 2))
        simp only [map_mul] }
  apply count L
  · rintro ⟨x,y,z⟩
    obtain ⟨s,rfl⟩ := ZMod.ringHom_surjective a x
    obtain ⟨t,rfl⟩ := ZMod.ringHom_surjective red y
    obtain ⟨u,rfl⟩ := ZMod.ringHom_surjective b z
    exact ⟨![s,t,u], rfl⟩
  · intro x hx i
    change (a (x 0), red (x 1), b (x 2)) = (0,0,0) at hx
    simp only [Prod.mk.injEq] at hx
    fin_cases i
    · exact toThree (by decide) a _ hx.1
    · exact hx.2.1
    · exact toThree (by decide) b _ hx.2.2

private theorem row4 : Least (R ⧸ (R ∙ (5 : R))) 0 := by
  have unit : IsUnit (5 : R) := by
    have h := IsLocalization.map_units R (⟨5, by change ¬ (3 : ℤ) ∣ 5; decide⟩ : S)
    simpa using h
  refine ⟨⟨Fin.elim0,eq_top_iff.mpr ?_⟩, fun k _ _ => k.zero_le⟩
  intro x _
  obtain ⟨r,rfl⟩ := (R ∙ (5 : R)).mkQ_surjective x
  have h : (R ∙ (5 : R)).mkQ r = 0 := by
    apply (Quotient.mk_eq_zero _).mpr
    obtain ⟨s,hs⟩ := (unit.dvd : (5 : R) ∣ r)
    exact mem_span_singleton.mpr ⟨s, by rw [smul_eq_mul, mul_comm, ← hs]⟩
  rw [h]
  exact zero_mem _

theorem certificate :
    Least ((Fin 3 → R) ⧸ (R ∙ (![3,6,0] : Fin 3 → R))) 3 ∧
    Least ((Fin 2 → R) ⧸ (R ∙ (![1,2] : Fin 2 → R))) 1 ∧
    Least (ZMod 9 × ZMod 3 × ZMod 27) 3 ∧
    Least (R ⧸ (R ∙ (5 : R))) 0 :=
  ⟨row1, row2, row3, row4⟩

end
end Arche.Lessons.Astra.ClaimsDevRingNearFewestHundredColumns2.LeastNumber
