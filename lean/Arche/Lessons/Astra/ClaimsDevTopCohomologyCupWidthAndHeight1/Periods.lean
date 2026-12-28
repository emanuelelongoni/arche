import Arche.Lessons.SimplicialCohomology.TorusHomology
import Mathlib.RingTheory.Noetherian.Orzech

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyCupWidthAndHeight1.Periods
open Arche.Lessons.SimplicialCohomology
open Shared TorusProducts TorusHomology Universal CupFormula

abbrev D := chains ℤ torus
abbrev H1 := D.HC 1
abbrev H2 := D.HC 2

def F : H1 := Cx.ccl (f ℤ)
def G : H1 := Cx.ccl (g ℤ)
def mul : H1 →ₗ[ℤ] H1 →ₗ[ℤ] H2 := prod cyclic (show 1 + 1 = 2 from rfl)
def total : H2 →ₗ[ℤ] ℤ :=
  (pairing D 2).flip (Cx.hcl (D := D) (n := 2) ⟨z ℤ, z_cycle⟩)

lemma seven : total (mul F G) = 7 := cup_z

/-- An edge that wraps past the cut between 6 and 0 contributes one.
The coboundary of the vertex number accounts for all other displacement. -/
def wrap : D.Co 1 := values cyclic 1 fun l => match l with
  | [a,b] => if b < a then 1 else 0
  | _ => 0
def number : D.Co 0 := values cyclic 0 fun l => match l with
  | [a] => a.val
  | _ => 0

lemma number_at (a : Fin 7) (h : [a].toFinset ∈ torus.faces) :
    number (sx ℤ [a] rfl h) = a.val :=
  values_sx cyclic _ _ _ _ (by simp)

lemma wrap_relation : (7 : ℤ) • wrap + D.δ 0 number = (f ℤ).val + (2 : ℤ) • (g ℤ).val := by
  refine cyclic.ext fun l hl hK hs => ?_
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hl
  have hab : step a b := by simpa using hs
  have hw : wrap (sx ℤ [a,b] rfl hK) = if b < a then 1 else 0 :=
    values_sx cyclic _ _ _ _ hs
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hw,
    Cx.δ_apply, bd_edge, map_sub, number_at, f, g, constant_edge _ _ _ _ hab]
  exact (by decide +kernel : ∀ a b : Fin 7, step a b →
    7 * (if b < a then (1:ℤ) else 0) + (↑b.val - ↑a.val) =
      (![0,1,0,1,0,0,0] : Fin 7 → ℤ) (b - a) +
        2 * (![0,0,1,1,0,0,0] : Fin 7 → ℤ) (b - a)) a b hab

lemma wrap_closed : wrap ∈ D.ZC 1 := by
  apply Cx.mem_ZC.mpr
  intro t
  have h := LinearMap.congr_fun wrap_relation (D.bd 1 t)
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    Cx.δ_apply, D.sq, map_zero, Cx.mem_ZC.mp (f ℤ).property, Cx.mem_ZC.mp (g ℤ).property,
    smul_eq_mul, smul_eq_mul] at h
  linarith

def Y : H1 := Cx.ccl (D := D) (n := 1) ⟨wrap, wrap_closed⟩
def X : H1 := (3 : ℤ) • Y - G

lemma relation : F + (2 : ℤ) • G = (7 : ℤ) • Y := by
  change Cx.ccl (D := D) (n := 1) (f ℤ + (2 : ℤ) • g ℤ) =
    Cx.ccl (D := D) (n := 1) ((7 : ℤ) • (⟨wrap, wrap_closed⟩ : D.ZC 1))
  apply (Cx.ccl_eq _ _).mpr
  refine ⟨number, ?_⟩
  change D.δ 0 number = (f ℤ).val + (2 : ℤ) • (g ℤ).val - (7 : ℤ) • wrap
  rw [← wrap_relation]
  abel

lemma decompose : F = (2 : ℤ) • X + Y ∧ G = -X + (3 : ℤ) • Y := by
  have e : F = (7 : ℤ) • Y - (2 : ℤ) • G := eq_sub_of_add_eq relation
  rw [e, X]
  constructor <;> module


/-- The two components are the sums of horizontal and vertical steps. -/
def steps (c : D.Z 1) : ℤ × ℤ := ((f ℤ).val c.val, (g ℤ).val c.val)
def period (c : D.Z 1) : H1 →ₗ[ℤ] ℤ := (pairing D 1).flip (Cx.hcl c)

/-- A pair of periods for every cycle, in particular for every closed walk. -/
lemma periods (c : D.Z 1) :
    (steps c = (2,-1) → period c X = 1 ∧ period c Y = 0) ∧
    (steps c = (1,3) → period c X = 0 ∧ period c Y = 1) := by
  have a : (steps c).1 = period c F := rfl
  have b : (steps c).2 = period c G := rfl
  rw [decompose.1, map_add, map_smul, smul_eq_mul] at a
  rw [decompose.2, map_add, map_neg, map_smul, smul_eq_mul] at b
  constructor <;> intro h <;> rw [h] at a b <;> simp only at a b <;>
    constructor <;> omega

def hor (i : Fin 7) : D.X 1 := sx ℤ [i,i+1] rfl (edge₁ i)
def ver (i : Fin 7) : D.X 1 := sx ℤ [i,i+2] rfl (edge₂ i)
def pt (i : Fin 7) : D.X 0 := sx ℤ [i] rfl (point_face i)

lemma hor_bd (i : Fin 7) : D.bd 0 (hor i) = pt (i+1) - pt i := bd_edge _ _ _
lemma ver_bd (i : Fin 7) : D.bd 0 (ver i) = pt (i+2) - pt i := bd_edge _ _ _

/-- 0 → 1 → 2 → 0, with the last edge traversed backwards. -/
def A : D.Z 1 := ⟨hor 0 + hor 1 - ver 0, by
  apply LinearMap.mem_ker.mpr
  rw [map_sub, map_add, hor_bd, hor_bd, ver_bd]
  change pt 1 - pt 0 + (pt 2 - pt 1) - (pt 2 - pt 0) = 0
  abel⟩

/-- 0 → 1 → 3 → 5 → 0. -/
def B : D.Z 1 := ⟨hor 0 + ver 1 + ver 3 + ver 5, by
  apply LinearMap.mem_ker.mpr
  rw [map_add, map_add, map_add, hor_bd, ver_bd, ver_bd, ver_bd]
  change pt 1 - pt 0 + (pt 3 - pt 1) + (pt 5 - pt 3) + (pt 0 - pt 5) = 0
  abel⟩

lemma trip_steps : steps A = (2,-1) ∧ steps B = (1,3) := by
  have h (u : Fin 7 → ℤ) (i : Fin 7) : constant ℤ u (hor i) = u 1 := by
    rw [hor, constant_edge u _ _ _ (.inl rfl), (kinds i).1]
  have v (u : Fin 7 → ℤ) (i : Fin 7) : constant ℤ u (ver i) = u 2 := by
    rw [ver, constant_edge u _ _ _ (.inr (.inl rfl)), (kinds i).2.1]
  simp only [steps, A, B, map_sub, map_add, f, g, h, v]
  decide

def coords : H1 →ₗ[ℤ] ℤ × ℤ := (period A).prod (period B)

lemma basis_values : coords X = (1,0) ∧ coords Y = (0,1) := by
  obtain ⟨a,b⟩ := (periods A).1 trip_steps.1
  obtain ⟨c,d⟩ := (periods B).2 trip_steps.2
  exact ⟨Prod.ext a c, Prod.ext b d⟩

lemma onto : Function.Surjective coords := by
  rintro ⟨p,q⟩
  refine ⟨p • X + q • Y, ?_⟩
  rw [map_add, map_smul, map_smul, basis_values.1, basis_values.2]
  simp


/-- Torsion in degree n+1 of cohomology would come from degree n of
homology. When the latter is torsion-free, the cohomology in question
therefore embeds in the homology in the same degree. -/
lemma embed (n : ℕ)
    (ht : ∀ m : ℕ, m ≠ 0 → ∀ u : D.H n, m • u = 0 → u = 0) :
    ∃ i : D.HC (n+1) →ₗ[ℤ] D.H (n+1), Function.Injective i := by
  obtain ⟨S⟩ := SmallPieces.split D
  obtain ⟨e⟩ := S.homology n
  obtain ⟨a⟩ := S.cohomology (n+1)
  obtain ⟨b⟩ := S.homology (n+1)
  have zero (u : S.Tor (n+1)) : u = 0 := by
    have hu := ht (Nat.card (S.Tor (n+1))) Nat.card_pos.ne' (e.symm (0,u)) (by
      rw [← map_nsmul, Prod.smul_mk, smul_zero, card_nsmul_eq_zero', Prod.mk_zero_zero, map_zero])
    exact congrArg Prod.snd (e.symm.map_eq_zero_iff.mp hu)
  let i := b.symm.toLinearMap.comp ((LinearMap.inl ℤ _ _).comp
    ((LinearMap.fst ℤ _ _).comp a.toLinearMap))
  refine ⟨i, fun u v h => a.injective (Prod.ext ?_ ((zero _).trans (zero _).symm))⟩
  have k := congrArg Prod.fst (b.symm.injective h)
  exact k

lemma coords_injective : Function.Injective coords := by
  obtain ⟨e⟩ := torus_groups.zero
  obtain ⟨i, hi⟩ := embed 0 (by
    intro m hm u hu
    apply e.map_eq_zero_iff.mp
    have h := congrArg e hu
    simpa [hm] using h)
  obtain ⟨b⟩ := torus_groups.one
  exact IsNoetherian.injective_of_surjective_of_injective (b.toLinearMap.comp i)
    coords (b.injective.comp hi) onto


lemma two_torsion_free (u : H2) (hu : u = -u) : u = 0 := by
  obtain ⟨e⟩ := torus_groups.one
  obtain ⟨i, hi⟩ := embed 1 (by
    intro m hm v hv
    apply e.map_eq_zero_iff.mp
    have h := congrArg e hv
    rw [map_nsmul, map_zero] at h
    apply Prod.ext
    · simpa [hm] using congrArg Prod.fst h
    · simpa [hm] using congrArg Prod.snd h)
  obtain ⟨b⟩ := torus_groups.two
  apply hi
  apply b.injective
  have h := congrArg (fun v => b (i v)) hu
  simp only [map_neg] at h
  rw [map_zero, map_zero]
  omega

lemma skew (x y : H1) : mul y x = -mul x y := by
  simpa [mul] using Cup.exchange cyclic (show 1+1=2 from rfl) rfl x y

lemma square (x : H1) : mul x x = 0 := two_torsion_free _ (skew x x)

lemma det (x y : H1) (p q r s : ℤ) :
    mul (p • x + q • y) (r • x + s • y) = (p*s-q*r) • mul x y := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, square,
    skew x y, smul_zero]
  module

lemma cup_relation : mul F G = (7 : ℤ) • mul X Y := by
  have h := det X Y 2 1 (-1) 3
  rw [one_smul, neg_one_smul, ← decompose.1, ← decompose.2] at h
  exact h

lemma unit_total : total (mul X Y) = 1 := by
  have h := seven
  rw [cup_relation, map_smul, smul_eq_mul] at h
  omega

lemma formula (p q r s : ℤ) :
    total (mul (p • X + q • Y) (r • X + s • Y)) = p*s - q*r := by
  rw [det, map_smul, unit_total, smul_eq_mul, mul_one]


lemma expand (v : H1) : v = (coords v).1 • X + (coords v).2 • Y := by
  apply coords_injective
  rw [map_add, map_smul, map_smul, basis_values.1, basis_values.2]
  simp

/-- Changing the walks without changing the step sums has no effect. -/
lemma invariant {a b : D.Z 1} (ha : steps a = (2,-1)) (hb : steps b = (1,3))
    (v : H1) : coords v = (period a v, period b v) := by
  obtain ⟨ax,ay⟩ := (periods a).1 ha
  obtain ⟨bx,byy⟩ := (periods b).2 hb
  rw [expand v]
  simp only [map_add, map_smul, ax, ay, bx, byy, basis_values.1, basis_values.2]
  simp

/-- The periods uniquely specify integral classes, and the total of their cup
product is 1 on the cycle z. All integers occur as totals. -/
theorem certificate :
    steps A = (2,-1) ∧ steps B = (1,3) ∧
    Function.Bijective coords ∧
    (∀ a b : D.Z 1, steps a = (2,-1) → steps b = (1,3) →
      ∀ v : H1, coords v = (period a v, period b v)) ∧
    coords X = (1,0) ∧ coords Y = (0,1) ∧
    F = (2 : ℤ) • X + Y ∧ G = -X + (3 : ℤ) • Y ∧
    mul F G = (7 : ℤ) • mul X Y ∧ total (mul X Y) = 1 ∧
    (∀ p q r s : ℤ, total (mul (p • X + q • Y) (r • X + s • Y)) = p*s - q*r) ∧
    (∀ n : ℤ, ∃ u v : H1, total (mul u v) = n) := by
  refine ⟨trip_steps.1, trip_steps.2, ⟨coords_injective, onto⟩,
    fun _ _ ha hb => invariant ha hb, basis_values.1, basis_values.2,
    decompose.1, decompose.2, cup_relation, unit_total, formula, ?_⟩
  intro n
  exact ⟨n • X, Y, by rw [map_smul, LinearMap.smul_apply, map_smul, unit_total,
    smul_eq_mul, mul_one]⟩

end Arche.Lessons.Astra.ClaimsDevTopCohomologyCupWidthAndHeight1.Periods

