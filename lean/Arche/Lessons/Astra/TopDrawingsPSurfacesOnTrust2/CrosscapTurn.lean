import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.CircleTurns
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Smooth

/-! A circle model for the pinching map in top.cells.homology. On the boundary of the polygon for k crosscaps exactly the first two sides make a positive turn around the first edge. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.CrosscapTurn

open Set Metric Filter Topology
open scoped Classical ContinuousMap
open Arche.Lessons.Singular Arche.Lessons.Singular.Pairs Arche.Lessons.Singular.Chains
open Arche.Lessons.VectorFields.Rotation
open Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
open scoped unitInterval
open Arche.Lessons.SurfaceWords Words Words.Gluing Discs Points WordGroup NormalForm SurfaceList
open Arche.Lessons.Cells.Complex (D D_le)
open Arche.Lessons.Cells.Cylinder (θ)
open Arche.Lessons.Singular.Excision (Sph)
open CellPairs CellDegree CellChains Function
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000


/-- Use the same linear isometry as the characteristic disc. -/
def view (p : Sph 2) : ℂ := Smooth.iso p.val
@[fun_prop] lemma view_cont : Continuous view := Smooth.iso.continuous.comp continuous_subtypeVal
lemma sphere_norm (p : Sph 2) : ‖view p‖ = 1 :=
  (Smooth.iso.norm_map _).trans (mem_sphere_zero_iff_norm.mp p.property)
lemma nz (p : Sph 2) : view p ≠ 0 := norm_ne_zero_iff.mp (by rw [sphere_norm]; norm_num)
lemma inj : Injective view := fun _ _ h => Subtype.ext (Smooth.iso.injective h)

def round (k : ℕ) (t : ℝ) : Sph 2 :=
  ⟨Smooth.iso.symm (circ k t),mem_sphere_zero_iff_norm.mpr
    ((Smooth.iso.symm.norm_map _).trans (norm_circ k t))⟩

lemma ray (k : ℕ) (t : ℝ) : view (round k t) = (circ k t : ℂ) := Smooth.iso.apply_symm_apply _
@[fun_prop] lemma round_cont (k : ℕ) : Continuous (round k) := by
  apply Continuous.subtype_mk
  exact Smooth.iso.symm.continuous.comp (continuous_subtypeVal.comp (continuous_circ k))

lemma closed {k : ℕ} (hk : 0 < k) : round k k = round k 0 :=
  inj (by rw [ray,ray,circ_zero k hk])

lemma one_turn : rot (view ∘ round 1) 0 1 = 1 := by
  have eq : view ∘ round 1 = fun t : ℝ => Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
    funext t
    simp [ray,circ_val]
  rw [eq,rot_exp zero_le_one]
  have := Real.pi_pos
  field_simp
  simp

def arc (t : I) := round 1 t

lemma arc_inj : InjOn arc {t | t ≠ 1} := by
  intro t ht u hu e
  have ti {x : I} (hx : x ≠ 1) : (x : ℝ) ∈ Ico (0:ℝ) (↑(1:ℕ)) :=
    ⟨x.2.1,by simpa using lt_of_le_of_ne x.2.2 (fun h => hx (Subtype.ext h))⟩
  apply Subtype.ext
  apply circ_inj (k := 1) (by decide) (ti ht) (ti hu)
  exact Subtype.ext ((ray 1 t).symm.trans ((congrArg view e).trans (ray 1 u)))

lemma end_arc (t : I) : arc t = round 1 0 ↔ IsEnd t := by
  have h : arc 1 = round 1 0 := by
    simpa [arc] using (closed (k := 1) (by decide))
  constructor
  · intro e
    by_cases ht : t = 1
    · exact .inr ht
    · exact .inl (arc_inj ht (show (0:I) ≠ 1 from zero_ne_one) e)
  · rintro (rfl|rfl)
    · rfl
    · exact h

def segment (t : I) := θ 0 (Smooth.origin,t)
lemma param (t : I) : Smooth.param (segment t) = t := by simp [segment,Smooth.param]

def shrink : Shrink 1 where
  κ := ⟨arc ∘ Smooth.param, (round_cont 1).comp (continuous_subtypeVal.comp Smooth.param.continuous)⟩
  p := round 1 0
  onto := by
    intro p
    obtain ⟨t,ht,eq⟩ := circ_surj (k := 1) (by decide) (sphere_norm p)
    let u : I := ⟨t,by simpa using ht⟩
    refine ⟨segment u,?_⟩
    change arc (Smooth.param (segment u)) = p
    rw [param]
    exact inj ((ray 1 t).trans eq)
  border := by
    intro z
    change arc (Smooth.param z) = round 1 0 ↔ _
    rw [end_arc]
    have b := D_le z
    have e := Smooth.param_lt z
    exact not_iff_not.mp (by rw [← e]; exact lt_iff_le_and_ne.trans (and_iff_right b))
  inj := by
    intro z w hz hw h
    exact Smooth.param_inj (arc_inj
      (fun e => (Smooth.param_lt z).mp hz (Or.inr e))
      (fun e => (Smooth.param_lt w).mp hw (Or.inr e)) h)

def once : C(Δ 2,Sph 2) := ⟨fun z => round 1 (z.val 1),(round_cont 1).comp ((continuous_apply _).comp continuous_subtypeVal)⟩

lemma loop : once (corner 0) = once (corner 1) := by
  simpa [once,Chains.corner] using (closed (k := 1) (by decide)).symm

lemma read_once : CircleTurns.turn view once = 1 := by
  refine Eq.trans (rot_congr ?_) one_turn
  intro t ht
  change view (round 1 ((CircleTurns.point t).val 1)) = view (round 1 t)
  rw [CircleTurns.through ht]

lemma read_path (f : C(Sph 2,Sph 2)) {k : ℕ} (hk : 0 < k) :
    CircleTurns.turn view (f.comp once) = rot (view ∘ f ∘ round k) 0 k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let ψ := fun t : ℝ => t*k
  have m : MapsTo ψ (Icc 0 1) (Icc 0 (k:ℝ)) := fun t ht =>
    ⟨mul_nonneg ht.1 hk'.le,mul_le_of_le_one_left hk'.le ht.2⟩
  have cc := view_cont.comp (f.continuous.comp (round_cont k))
  refine Eq.trans (rot_congr ?_) (rot_comp hk'.le zero_le_one cc.continuousOn
    (fun _ _ => nz _) (φ := ψ) (by unfold ψ; fun_prop) m (zero_mul _) (one_mul _))
  intro t ht
  change view (f (round 1 ((CircleTurns.point t).val 1))) = view (f (round k (t * k)))
  rw [CircleTurns.through ht]
  apply congrArg (view ∘ f)
  apply inj
  rw [ray,ray,circ_val,circ_val]
  congr 3
  push_cast
  field_simp

lemma pieces (g : ℝ → ℂ) (c : Continuous g) (n : ∀ t, g t ≠ 0) (k : ℕ) :
    rot g 0 k = ∑ i : Fin k, rot (fun t => g (i.val+t)) 0 1 := by
  obtain ⟨a,ca,ea⟩ := lineAngle c n
  have angle : Angle g univ a := ⟨ca.continuousOn,fun t _ => ea t⟩
  have eq (i : ℕ) : rot (fun t => g (i+t)) 0 1 =
      (a ↑(i+1) - a i) / (2 * Real.pi) := by
    simpa using rot_along (fun x _ => n x) angle zero_le_one (φ := fun t => (i:ℝ) + t)
      (by fun_prop) (mapsTo_univ _ _)
  simp_rw [eq]
  rw [← Finset.sum_div,rot_eq (by positivity) (fun _ _ => n _) ⟨ca.continuousOn,fun t _ => ea t⟩]
  have h := Finset.sum_range_sub (fun i => a i) k
  rw [← Fin.sum_univ_eq_sum_range] at h
  simpa using congrArg (fun x => x / (2 * Real.pi)) h.symm

section Crosscap
variable {k : ℕ} (hk : 1 ≤ k)
local notation "W" => crosscaps k

abbrev net := (Smooth.polygonNet (isWord_crosscaps hk).1).cw

def first : Letters W :=
  letter W ⟨0,by rw [crosscaps_length]; omega⟩

lemma digit (i : Fin (crosscaps k).length) :
    W[i] = (i.val / 2,true) := by
  have b := i.isLt.trans_eq (crosscaps_length k)
  have eq := get_crosscaps (k := k) (i := i.val / 2) (r := i.val % 2) (by omega) (by omega)
  rw [show 2 * (i.val / 2) + i.val % 2 = i.val by omega,List.getElem?_eq_getElem i.isLt] at eq
  exact Option.some.inj eq

lemma first_iff (i : Fin (crosscaps k).length) : letter W i = first hk ↔ i.val < 2 := by
  refine Iff.trans Subtype.ext_iff ?_
  let j : Fin (crosscaps k).length := ⟨0,by rw [crosscaps_length]; omega⟩
  change W[i].1 = W[j].1 ↔ _
  rw [digit (k := k) i,digit (k := k) j]
  simp [j]

def test : C(Sph 2,Sph 2) :=
  (pin (net hk) shrink (first hk)).comp (att (net hk) (m := 1) ())

lemma on_side (i : Fin (crosscaps k).length) (t : I) :
    att (net hk) (m := 1) () (round (crosscaps k).length (i.val + t)) =
      ch (net hk) 1 (letter W i) (segment t) := by
  apply Subtype.ext
  change (poly W).pt (Smooth.disc (rim 1 (round (crosscaps k).length (i.val + t)))) =
    (sides W (letter W i,Smooth.param (segment t))).val
  have e : Smooth.disc (rim 1 (round (crosscaps k).length (i.val + t))) = Discs.circ (crosscaps k).length (i.val + t) :=
    Subtype.ext (ray _ _)
  rw [e,param,sides_eq]
  have yes : W[i].2 = true := congrArg Prod.snd (digit i)
  simp only [yes,dir,ite_true]
  rfl

lemma side_turn (i : Fin (crosscaps k).length) :
    rot (fun t => (view ∘ test hk ∘ round (crosscaps k).length) (i.val+t)) 0 1 =
      if i.val < 2 then 1 else 0 := by
  by_cases a : i.val < 2
  · rw [ite_eq_left a]
    refine Eq.trans (rot_congr ?_) one_turn
    intro t ht
    change view (pinch (net hk) shrink (first hk) (att (net hk) (m := 1) () (round (crosscaps k).length (i.val+t)))) = _
    rw [on_side hk i ⟨t,ht⟩,(first_iff hk i).mpr a]
    erw [pinch_in (net hk) shrink (first hk) (segment ⟨t,ht⟩)]
    change view (arc (Smooth.param (segment ⟨t,ht⟩))) = _
    rw [param]; rfl
  · rw [ite_eq_right a]
    refine Eq.trans (rot_congr ?_) (rot_const zero_le_one (nz shrink.p))
    intro t ht
    change view (pinch (net hk) shrink (first hk) (att (net hk) (m := 1) () (round (crosscaps k).length (i.val+t)))) = _
    rw [on_side hk i ⟨t,ht⟩,pinch_other (net hk) shrink (β := first hk) (γ := letter W i)
      (fun e => a ((first_iff hk i).mp e))]

lemma first_two (n : ℕ) (h : 2 ≤ n) :
    ∑ i : Fin n, (if i.val < 2 then (1:ℝ) else 0) = 2 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm,Fin.sum_univ_succ,Fin.sum_univ_succ]
  norm_num

theorem twice : CircleTurns.turn view ((test hk).comp once) = 2 := by
  rw [read_path _ (WordGroup.pos (isWord_crosscaps hk).1),
    pieces _ (view_cont.comp ((test hk).continuous.comp (round_cont _))) (fun _ => nz _)]
  simp_rw [side_turn hk]
  exact first_two _ (by rw [crosscaps_length]; omega)

theorem integer (c : ℤ) (hc : ∀ x, mapRed ℤ (test hk) 2 x = c • x) : c = 2 := by
  have h := CircleTurns.degree view view_cont nz (test hk) c hc once loop
  rw [twice hk,read_once,mul_one] at h
  exact_mod_cast h.symm

lemma one_generator {M : Type} [AddCommGroup M] (a : Module.Basis Unit ℤ M)
    (v : M) : v = a.repr v () • a () := by
  simpa only [Fintype.sum_unique] using (a.sum_repr v).symm

include hk in
/-- The nonzero coefficient at the first one-cell makes the boundary
injective, since there is just one two-cell. -/
theorem vanishes : Subsingleton (HAbs ℤ (Surface W) 2) := by
  let G := (CellChains.ball (R := ℤ) 1).1.some.symm
  let H := (CellChains.ball (R := ℤ) 2).1.some.symm
  obtain ⟨b,hb⟩ := cell_basis (net hk) 1 G
  obtain ⟨a,ha⟩ := cell_basis (net hk) 2 H
  obtain ⟨ε,e,all⟩ := CellDegree.partC le_rfl shrink G H
  obtain ⟨c,hc,coef⟩ := all _ (net hk) b hb () (first hk)
  rw [integer hk c hc] at coef
  erw [← ha ()] at coef
  have ker (v : Cel ℤ (net hk) 2) (hv : dc ℤ (net hk) 1 v = 0) : v = 0 := by
    let r := a.repr v ()
    have eq : v = r • a () := one_generator a v
    rw [eq,map_smul] at hv
    have value := congrArg (b.coord (first hk)) hv
    rw [map_smul,map_zero,smul_eq_mul] at value
    have eqc : b.coord (first hk) (dc ℤ (net hk) 1 (a ())) = ε * 2 := coef
    rw [eqc] at value
    have rz : r = 0 := by rcases e with rfl|rfl <;> norm_num at value <;> omega
    rw [eq,rz,zero_smul]
  have sub : Subsingleton (Zc ℤ (net hk) 2) := by
    refine ⟨fun x y => Subtype.ext ((ker x.val x.property).trans (ker y.val y.property).symm)⟩
  let eq := (CellChains.homology (R := ℤ) (net hk) 2).some
  exact eq.surjective.subsingleton
end Crosscap

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.CrosscapTurn
