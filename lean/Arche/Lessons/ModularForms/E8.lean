import Mathlib
import Arche.Lessons.ModularForms.ThetaLattices
import Arche.Lessons.ModularForms.Structure
import Arche.Lessons.ModularForms.Eisenstein

namespace Arche.Lessons.ModularForms.E8
noncomputable section
abbrev V := Fin 8 → ℝ
def h : V := fun _ => 1/2
def grid (x : V) := ∀ i, ∃ a : ℤ, x i = a
def evenSum (x : V) := ∃ a : ℤ, ∑ i, x i = 2 * (a : ℝ)
def D (x : V) := grid x ∧ evenSum x
def E (x : V) := (grid x ∨ ∀ i, ∃ a : ℤ, x i = 1/2 + a) ∧ evenSum x

lemma sum_h : ∑ i, h i = 4 := by norm_num [h]

lemma cosets (x : V) : E x ↔ D x ∨ D (x - h) := by
  constructor
  · rintro ⟨g|g,a,ha⟩
    · exact Or.inl ⟨g,a,ha⟩
    right
    refine ⟨fun i => ?_,a-2,?_⟩
    · obtain ⟨b,hb⟩ := g i
      exact ⟨b, by simp [hb,h]⟩
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_h, ha]
      push_cast
      ring
  · rintro (⟨g,s⟩|⟨g,a,ha⟩)
    · exact ⟨Or.inl g,s⟩
    refine ⟨Or.inr (fun i => ?_),a+2,?_⟩
    · obtain ⟨b,hb⟩ := g i
      simp only [Pi.sub_apply,h] at hb
      exact ⟨b, by linarith⟩
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_h] at ha
      push_cast
      linarith

lemma twice : D (h+h) := by
  refine ⟨fun i => ⟨1,by norm_num [h]⟩,4,?_⟩
  norm_num [Pi.add_apply, Finset.sum_add_distrib, sum_h]

lemma subD {x y : V} (hx : D x) (hy : D y) : D (x-y) := by
  obtain ⟨g,a,ha⟩ := hx
  obtain ⟨f,b,hb⟩ := hy
  refine ⟨fun i => ?_,a-b,?_⟩
  · obtain ⟨c,hc⟩ := g i
    obtain ⟨d,hd⟩ := f i
    exact ⟨c-d,by simp [hc,hd]⟩
  · simp [Finset.sum_sub_distrib,ha,hb,mul_sub]

def latticeGroup : AddSubgroup V where
  carrier := {x | E x}
  zero_mem' := ⟨Or.inl (fun _ => ⟨0,by simp⟩),0,by simp⟩
  add_mem' := by
    have zero : D 0 := ⟨fun _ => ⟨0,by simp⟩,0,by simp⟩
    have add {x y} (a : D x) (b : D y) : D (x+y) := by
      simpa using subD a (subD zero b)
    intro x y hx hy
    apply (cosets _).mpr
    rcases (cosets x).mp hx with a|a <;> rcases (cosets y).mp hy with b|b
    · exact Or.inl (add a b)
    · right
      rw [add_sub_assoc]
      exact add a b
    · right
      rw [add_comm,add_sub_assoc]
      exact add b a
    · left
      convert add (add a b) twice using 1
      abel
  neg_mem' := by
    intro x hx
    have zero : D 0 := ⟨fun _ => ⟨0,by simp⟩,0,by simp⟩
    apply (cosets _).mpr
    rcases (cosets x).mp hx with a|a
    · left
      simpa using subD zero a
    · right
      convert subD (subD zero a) twice using 1
      abel

def e : V := Pi.single 0 1

/-- nt.modforms.e8.proof, step 1. Each ambient group consists of
two distinct cosets of D, represented by 0 and e or by 0 and h. -/
theorem indices :
    (∀ x, grid x ↔ D x ∨ D (x-e)) ∧ ¬ D e ∧
    (∀ x, E x ↔ D x ∨ D (x-h)) ∧ ¬ D h := by
  have ge : grid e := by
    intro i
    exact ⟨if i = 0 then 1 else 0, by simp [e,Pi.single_apply]⟩
  have se : ∑ i, e i = 1 := by simp [e,Pi.single_apply]
  refine ⟨?_,?_,cosets,?_⟩
  · intro x
    constructor
    · intro gx
      choose v hv using gx
      have total : ∑ i, x i = ((∑ i, v i : ℤ) : ℝ) := by simp [hv]
      rcases Int.even_or_odd (∑ i, v i) with ⟨a,ha⟩|⟨a,ha⟩
      · left
        refine ⟨fun i => ⟨v i,hv i⟩,a,?_⟩
        rw [total,ha]
        push_cast
        ring
      · right
        refine ⟨fun i => ?_,a,?_⟩
        · obtain ⟨b,hb⟩ := ge i
          exact ⟨v i-b,by simp [hv,hb]⟩
        · simp only [Pi.sub_apply,Finset.sum_sub_distrib,se,total,ha]
          push_cast
          ring
    · rintro (d|d)
      · exact d.1
      intro i
      obtain ⟨a,ha⟩ := d.1 i
      obtain ⟨b,hb⟩ := ge i
      simp only [Pi.sub_apply] at ha
      exact ⟨a+b,by push_cast; linarith⟩
  · rintro ⟨_,a,ha⟩
    rw [se] at ha
    have : (1 : ℤ) = 2*a := by exact_mod_cast ha
    omega
  · intro d
    obtain ⟨a,ha⟩ := d.1 0
    have : (1 : ℝ) = 2*a := by unfold h at ha; linarith
    have : (1 : ℤ) = 2*a := by exact_mod_cast this
    omega

lemma evenD {x : V} (hx : D x) : ∃ k : ℤ, x ⬝ᵥ x = 2 * (k : ℝ) := by
  obtain ⟨g,a,ha⟩ := hx
  choose v hv using g
  choose b hb using fun i => Int.even_mul_pred_self (v i)
  refine ⟨a + ∑ i, b i, ?_⟩
  have term (i) : x i * x i = x i + 2 * (b i : ℝ) := by
    have e : (v i : ℝ) * (v i - 1) = b i + (b i : ℝ) := by exact_mod_cast hb i
    rw [hv]
    linarith
  simp only [dotProduct,term,Finset.sum_add_distrib,← Finset.mul_sum,ha]
  push_cast
  ring

lemma evenE {x : V} (hx : E x) : ∃ k : ℤ, x ⬝ᵥ x = 2 * (k : ℝ) := by
  rcases (cosets x).mp hx with d|d
  · exact evenD d
  let y := x-h
  obtain ⟨a,ha⟩ := d.2
  obtain ⟨b,hb⟩ := evenD d
  have yh : y ⬝ᵥ h = (a : ℝ) := by
    change ∑ i, y i = _ at ha
    simp [dotProduct,h,← Finset.sum_mul,ha]
    ring
  have hh : h ⬝ᵥ h = 2 := by norm_num [dotProduct,h]
  change y ⬝ᵥ y = _ at hb
  refine ⟨b+a+1,?_⟩
  rw [show x = y+h by simp [y],add_dotProduct,dotProduct_add,dotProduct_add,
    dotProduct_comm h y,hh,yh,hb]
  push_cast
  ring

/-- nt.modforms.e8.proof, step 1. Even norms and integral pairings by polarization. -/
theorem integral (x y : V) (hx : E x) (hy : E y) :
    (∃ k : ℤ, x ⬝ᵥ x = 2 * (k : ℝ)) ∧ ∃ k : ℤ, x ⬝ᵥ y = k := by
  refine ⟨evenE hx,?_⟩
  have hxy : E (x+y) := latticeGroup.add_mem hx hy
  obtain ⟨a,ha⟩ := evenE hx
  obtain ⟨b,hb⟩ := evenE hy
  obtain ⟨c,hc⟩ := evenE hxy
  rw [add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm y x] at hc
  refine ⟨c-a-b,?_⟩
  push_cast
  linarith

/-! The determinant, by the two indices. -/

/-- The sublattice `D` of the integral vectors with an even sum. -/
def groupD : AddSubgroup V where
  carrier := {x | D x}
  zero_mem' := ⟨fun _ => ⟨0,by simp⟩,0,by simp⟩
  add_mem' := by
    have zero : D 0 := ⟨fun _ => ⟨0,by simp⟩,0,by simp⟩
    intro x y a b
    have := subD a (subD zero b)
    simpa using this
  neg_mem' := by
    have zero : D 0 := ⟨fun _ => ⟨0,by simp⟩,0,by simp⟩
    intro x a
    have := subD zero a
    simpa using this

abbrev LE : Submodule ℤ V := latticeGroup.toIntSubmodule
abbrev LD : Submodule ℤ V := groupD.toIntSubmodule
abbrev LZ : Submodule ℤ V := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 8)))

lemma mem_LZ (x : V) : x ∈ LZ ↔ grid x := by
  rw [Module.Basis.mem_span_iff_repr_mem]
  simp [grid, eq_comm]

lemma mem_LE (x : V) : x ∈ LE ↔ E x := Iff.rfl
lemma mem_LD (x : V) : x ∈ LD ↔ D x := Iff.rfl

instance : DiscreteTopology LE := by
  refine discreteTopology_of_isOpen_singleton_zero ?_
  have o : IsOpen {x : LE | ‖(x : V)‖ < 1/2} :=
    isOpen_lt (continuous_subtypeVal.norm) continuous_const
  convert o using 1
  ext x
  constructor
  · rintro rfl
    simp
  · intro hx
    apply Subtype.ext
    funext i
    have b : |x.val i| < 1/2 := (norm_le_pi_norm x.val i).trans_lt hx
    have hE : E x.val := x.property
    rcases hE.1 with g|g
    · obtain ⟨a,ha⟩ := g i
      rw [ha] at b
      have : |a| < 1 := by exact_mod_cast b.trans (by norm_num : (1:ℝ)/2 < 1)
      change x.val i = 0
      rw [ha, Int.abs_lt_one_iff.mp this, Int.cast_zero]
    · obtain ⟨a,ha⟩ := g i
      rw [ha, abs_lt] at b
      have h1 : (-1 : ℝ) < a := by linarith
      have h2 : (a : ℝ) < 0 := by linarith
      have h1' : -1 < a := by exact_mod_cast h1
      have h2' : a < 0 := by exact_mod_cast h2
      omega

lemma D_le_E : LD ≤ LE := fun x hx => (cosets x).mpr (Or.inl hx)
lemma D_le_Z : LD ≤ LZ := fun x hx => (mem_LZ x).mpr hx.1

instance : DiscreteTopology LD := DiscreteTopology.of_subset (s := (LE : Set V)) (inferInstanceAs (DiscreteTopology LE)) D_le_E

lemma span_D : Submodule.span ℝ (LD : Set V) = ⊤ := by
  rw [← top_le_iff, ← (Pi.basisFun ℝ (Fin 8)).span_eq, Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  have m : (2:ℝ) • Pi.basisFun ℝ (Fin 8) i ∈ (LD : Set V) := by
    refine ⟨fun j => ⟨if i = j then 2 else 0, ?_⟩, 1, ?_⟩
    · by_cases q : i = j <;> simp [q, eq_comm]
    · simp [Pi.single_apply]
  have := Submodule.smul_mem (Submodule.span ℝ (LD : Set V)) (1/2:ℝ) (Submodule.subset_span m)
  simpa [smul_smul] using this

instance : IsZLattice ℝ LD := ⟨span_D⟩
instance : IsZLattice ℝ LE := ⟨top_le_iff.mp (span_D.symm.le.trans (Submodule.span_mono D_le_E))⟩

/-- `D` has the index `2` in the group of the integral vectors. -/
lemma index_Z : LD.toAddSubgroup.relIndex LZ.toAddSubgroup = 2 := by
  obtain ⟨a,b,-,-⟩ := indices
  refine AddSubgroup.relIndex_eq_two_iff_exists_notMem_and.mpr ⟨-e, ?_, ?_, fun x hx => ?_⟩
  · exact LZ.neg_mem ((mem_LZ e).mpr ((a e).mpr (Or.inr (by rw [sub_self]; exact groupD.zero_mem))))
  · intro q
    exact b (neg_mem_iff.mp q)
  · rcases (a x).mp ((mem_LZ x).mp hx) with d|d
    · exact Or.inr d
    · exact Or.inl (by rw [← sub_eq_add_neg]; exact d)

/-- `D` has the index `2` in `E₈`. -/
lemma index_E : LD.toAddSubgroup.relIndex LE.toAddSubgroup = 2 := by
  obtain ⟨-,-,a,b⟩ := indices
  refine AddSubgroup.relIndex_eq_two_iff_exists_notMem_and.mpr ⟨-h, ?_, ?_, fun x hx => ?_⟩
  · exact LE.neg_mem ((a h).mpr (Or.inr (by rw [sub_self]; exact groupD.zero_mem)))
  · intro q
    exact b (neg_mem_iff.mp q)
  · rcases (a x).mp hx with d|d
    · exact Or.inr d
    · exact Or.inl (by rw [← sub_eq_add_neg]; exact d)

lemma covol_Z : ZLattice.covolume LZ = 1 := by
  rw [ZLattice.covolume_eq_det _ ((Pi.basisFun ℝ (Fin 8)).restrictScalars ℤ)]
  have : (Matrix.of (((↑) : LZ → V) ∘ ((Pi.basisFun ℝ (Fin 8)).restrictScalars ℤ))) = 1 := by
    ext i j
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [this, Matrix.det_one, abs_one]

/-- nt.modforms.e8.proof, step 1. A basis of `E₈` has the determinant `±1`, because
`D` has the same index in `E₈` and in the integral vectors. -/
lemma covol_E : ZLattice.covolume LE = 1 := by
  have a := ZLattice.covolume_div_covolume_eq_relIndex LD LZ D_le_Z
  have b := ZLattice.covolume_div_covolume_eq_relIndex LD LE D_le_E
  rw [index_Z, covol_Z, div_one] at a
  rw [index_E, a] at b
  have p : ZLattice.covolume LE ≠ 0 := (ZLattice.covolume_pos LE).ne'
  push_cast at b
  rw [div_eq_iff p] at b
  linarith

open ThetaInversion ThetaLattices in
/-- nt.modforms.e8.proof, step 1. The set `E₈` is an even unimodular lattice. -/
theorem isLattice : ∃ A : Matrix (Fin 8) (Fin 8) ℝ, lattice A = {x | E x} ∧ EvenUnimodular A := by
  let b := IsZLattice.basis LE
  let A : Matrix (Fin 8) (Fin 8) ℝ := (Matrix.of (((↑) : LE → V) ∘ b)).transpose
  have eq : lattice A = {x | E x} := by
    have val (v : Fin 8 → ℤ) : A.mulVec (castZ ∘ v) = ((∑ i, v i • b i : LE) : V) := by
      funext j
      simp [A, Matrix.mulVec, dotProduct, mul_comm]
      rfl
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      dsimp only
      rw [val]
      exact (∑ i, v i • b i : LE).property
    · intro hx
      refine ⟨b.repr ⟨x,hx⟩, ?_⟩
      dsimp only
      rw [val, b.sum_repr]
  refine ⟨A, eq, ?_, fun x hx y hy => ?_, fun x hx => ?_⟩
  · rw [Matrix.det_transpose, ← ZLattice.covolume_eq_det LE b, covol_E]
  · rw [eq] at hx hy
    obtain ⟨k,hk⟩ := (integral x y hx hy).2
    exact ⟨k,hk.symm⟩
  · rw [eq] at hx
    exact (integral x x hx hx).1

/-! The numbers of vectors. -/

open UpperHalfPlane hiding I
open ModularForm EisensteinSeries Filter ThetaInversion ThetaLattices
open scoped MatrixGroups ArithmeticFunction.sigma Topology Real

/-- In a space of dimension one a form is determined by its value at infinity. -/
lemma determined {k : ℕ} (hk : Even k) (one : Structure.count k = 1)
    (F G : ModularForm 𝒮ℒ k) (hF : Tendsto (⇑F) atImInfty (𝓝 1))
    (hG : Tendsto (⇑G) atImInfty (𝓝 1)) : F = G := by
  have d := (Structure.basis k hk).2
  rw [one] at d
  have nz : G ≠ 0 := by
    rintro rfl
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hG)
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' G nz).mp d F
  have : Tendsto (⇑F) atImInfty (𝓝 (c*1)) := by
    rw [← hc]
    exact hG.const_mul c
  have := tendsto_nhds_unique this hF
  rw [mul_one] at this
  rw [← hc, this, one_smul]

/-- The divisor sums as the coefficients of a normalized Eisenstein series. -/
lemma expand {k : ℕ} (hk : 0 < k) (a : ℂ) (z : ℍ) :
    HasSum (fun m : ℕ => (if m = 0 then 1 else a * (σ (k-1) m : ℂ)) •
      Function.Periodic.qParam 1 z ^ m) (1 + a * Eisenstein.series k z) := by
  have hh := summable_sigma_mul_cexp_pow (k := k) hk z
  have s : HasSum (fun n : ℕ => (σ (k-1) n : ℂ) * Function.Periodic.qParam 1 z ^ n)
      (Eisenstein.series k z) := by
    have ht := hh.hasSum
    rw [← tsum_zero_pnat_eq_tsum_nat hh] at ht
    simpa [Function.Periodic.qParam, Eisenstein.series] using ht
  suffices e : (fun m : ℕ => (if m = 0 then 1 else a * (σ (k-1) m : ℂ)) •
      Function.Periodic.qParam 1 z ^ m) = _ by
    rw [e]; exact (hasSum_ite_eq (0:ℕ) (1:ℂ)).add (s.mul_left a)
  funext m
  by_cases q : m = 0
  · simp [q]
  · simp [q, mul_assoc]

/-- nt.modforms.e8.proof, step 2. The coefficients of a theta series that begins with `1`
in a space of dimension one are those of the Eisenstein series. -/
lemma compare {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : EvenUnimodular A) (hn : n/2 = k)
    (hk : Even k) (h0 : 0 < k) (one : Structure.count k = 1) (a : ℂ) (G : ModularForm 𝒮ℒ k)
    (hG : ∀ z, G z = 1 + a * Eisenstein.series k z) (m : ℕ) (hm : 1 ≤ m) :
    (number (lattice A) m : ℂ) = a * σ (k-1) m := by
  subst hn
  obtain ⟨-,-,F,hF⟩ := thetaLattices A hA
  have qF (z : ℍ) : HasSum (fun m : ℕ => (number (lattice A) m : ℂ) •
      Function.Periodic.qParam 1 z ^ m) (F z) := by
    simpa [Function.Periodic.qParam] using (hF z).2
  have qG (z : ℍ) := expand h0 a z
  simp only [← hG] at qG
  have lF := tendsto_atImInfty_of_hasSum_qExpansion one_pos qF
  have lG := tendsto_atImInfty_of_hasSum_qExpansion one_pos qG
  rw [number_zero _ zero_mem, Nat.cast_one] at lF
  rw [ite_eq_left rfl] at lG
  have e := determined hk one F G lF lG
  subst e
  have an := ModularFormClass.analyticAt_cuspFunction_zero F one_pos one_mem_strictPeriods_SL
  have u := (qExpansion_coeff_unique one_pos an qF m).trans
    (qExpansion_coeff_unique one_pos an qG m).symm
  rwa [ite_eq_right (by omega)] at u

/-- nt.modforms.e8.proof. The set `E₈` is an even unimodular lattice; every such lattice in
dimension `8` has `240 σ₃(m)` vectors with `|x|² = 2m`, and every such lattice in
dimension `16` has `480 σ₇(m)` of them. -/
theorem e8 :
    (∃ A : Matrix (Fin 8) (Fin 8) ℝ, lattice A = {x | E x} ∧ EvenUnimodular A) ∧
    (∀ m : ℕ, 1 ≤ m → number {x | E x} m = 240 * σ 3 m) ∧
    (∀ A : Matrix (Fin 8) (Fin 8) ℝ, EvenUnimodular A →
      ∀ m : ℕ, 1 ≤ m → number (lattice A) m = 240 * σ 3 m) ∧
    (∀ A : Matrix (Fin 16) (Fin 16) ℝ, EvenUnimodular A →
      ∀ m : ℕ, 1 ≤ m → number (lattice A) m = 480 * σ 7 m) := by
  have eight (A : Matrix (Fin 8) (Fin 8) ℝ) (hA : EvenUnimodular A) (m : ℕ) (hm : 1 ≤ m) :
      number (lattice A) m = 240 * σ 3 m := by
    have := compare (k := 4) A hA rfl (by decide) (by decide) rfl 240 E₄
      (fun z => (Eisenstein.examples z).1) m hm
    exact_mod_cast this
  refine ⟨isLattice, ?_, eight, fun A hA m hm => ?_⟩
  · obtain ⟨A,eq,hA⟩ := isLattice
    rw [← eq]
    exact eight A hA
  · have := compare (k := 8) A hA rfl (by decide) (by decide) rfl 480
      (ModularForm.E (k := 8) (by decide)) (fun z => (Eisenstein.examples z).2.2) m hm
    exact_mod_cast this

end
end Arche.Lessons.ModularForms.E8
