import Mathlib

open MeasureTheory Set Function
open scoped ENNReal
namespace Arche.Lessons.LebesgueMeasure.Unique

open MeasurableSpace
variable {ι : Type} [Fintype ι]
abbrev Q (ι : Type) := Set.univ.pi fun _ : ι => Ico (0 : ℝ) 1
private def tile (d : ℕ) (m : ι → ℤ) : Set (ι → ℝ) :=
  {x | ∀ i, (m i : ℝ) ≤ d * x i ∧ d * x i < m i + 1}

omit [Fintype ι] in
private lemma index {d : ℕ} {m : ι → ℤ} {x : ι → ℝ} :
    x ∈ tile d m ↔ (fun i => ⌊(d : ℝ) * x i⌋) = m := by
  simp [tile, funext_iff, Int.floor_eq_iff]

private lemma measurableTile (d : ℕ) (m : ι → ℤ) : MeasurableSet (tile d m) := by
  have e : tile d m = ⋂ i, (fun x : ι → ℝ => d * x i) ⁻¹' Ico (m i : ℝ) (m i + 1) := by
    ext; simp [tile]
  rw [e]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (by fun_prop)

variable (μ : Measure (ι → ℝ)) [μ.IsAddLeftInvariant]

omit [Fintype ι] in
private lemma shift {d : ℕ} (hd : 0 < d) (m : ι → ℤ) :
    μ (tile d m) = μ (tile d 0) := by
  let v : ι → ℝ := fun i => -(m i : ℝ) / d
  have e : tile d m = (fun x => v + x) ⁻¹' tile d 0 := by
    ext x
    change (∀ i, _) ↔ ∀ i, _
    apply forall_congr'
    intro i
    have eq : (d : ℝ) * v i = -(m i : ℝ) := by
      unfold v
      field_simp
    simp only [Pi.add_apply, Pi.zero_apply, Int.cast_zero, mul_add, eq]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  rw [e, measure_preimage_add]

private lemma tiling {d : ℕ} (hd : 0 < d) :
    μ (Q ι) = (d : ℝ≥0∞) ^ Fintype.card ι * μ (tile d 0) := by
  let addr (a : ι → Fin d) : ι → ℤ := fun i => (a i).val
  have dis : Pairwise (Disjoint on fun a => tile d (addr a)) := by
    intro a b hab
    apply Set.disjoint_left.2
    intro x hx hy
    have e := (index.mp hx).symm.trans (index.mp hy)
    exact hab (funext fun i => Fin.ext (Int.ofNat_inj.mp (congrFun e i)))
  have pos : (0 : ℝ) < d := by exact_mod_cast hd
  have cover : Q ι = ⋃ a, tile d (addr a) := by
    ext x
    simp only [Q, mem_pi, mem_univ, forall_const, mem_Ico, mem_iUnion]
    constructor
    · intro hx
      have lo (i : ι) : 0 ≤ ⌊(d : ℝ) * x i⌋ := Int.floor_nonneg.mpr (mul_nonneg pos.le (hx i).1)
      have hi (i : ι) : ⌊(d : ℝ) * x i⌋ < (d : ℤ) := by
        rw [Int.floor_lt, Int.cast_natCast]
        exact mul_lt_of_lt_one_right pos (hx i).2
      refine ⟨fun i => ⟨(⌊(d : ℝ) * x i⌋).toNat, by specialize hi i; omega⟩, index.mpr ?_⟩
      funext i
      exact (Int.toNat_of_nonneg (lo i)).symm
    · rintro ⟨a,ha⟩ i
      have ⟨l,u⟩ := ha i
      have low : (0 : ℝ) ≤ addr a i := by simp [addr]
      have high : (addr a i : ℝ) + 1 ≤ d := by
        unfold addr
        exact_mod_cast (a i).isLt
      exact ⟨nonneg_of_mul_nonneg_right (low.trans l) pos,
        lt_of_mul_lt_mul_left (by simpa using u.trans_le high : (d : ℝ) * x i < d * 1) pos.le⟩
  rw [cover, measure_iUnion dis (fun a => measurableTile _ _)]
  simp [shift μ hd]

private def cubes (ι : Type) := Set.range fun p : ℕ × (ι → ℤ) => tile (2^p.1) p.2

omit [Fintype ι] in
private lemma nested {k l : ℕ} (kl : k ≤ l) {a b : ι → ℤ} {x : ι → ℝ}
    (hx : x ∈ tile (2^k) a) (hy : x ∈ tile (2^l) b) :
    tile (2^l) b ⊆ tile (2^k) a := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le kl
  intro y h i
  have ⟨u,v⟩ := hx i
  have ⟨w,z⟩ := hy i
  have ⟨s,t⟩ := h i
  push_cast at *
  have pos : (0 : ℝ) < 2^r := by positivity
  have lower : (2:ℤ)^r * a i < b i + 1 := by
    apply Int.cast_lt (R := ℝ) |>.mp
    push_cast
    rw [pow_add] at z
    nlinarith [mul_le_mul_of_nonneg_left u pos.le]
  have upper : b i < (2:ℤ)^r * (a i + 1) := by
    apply Int.cast_lt (R := ℝ) |>.mp
    push_cast
    rw [pow_add] at w
    nlinarith [mul_lt_mul_of_pos_left v pos]
  have L : (2:ℝ)^r * a i ≤ b i := by exact_mod_cast (show (2:ℤ)^r * a i ≤ b i by omega)
  have U : (b i : ℝ) + 1 ≤ 2^r * (a i + 1) := by
    exact_mod_cast (show b i + 1 ≤ (2:ℤ)^r * (a i + 1) by omega)
  rw [pow_add] at s t
  constructor
  · apply le_of_mul_le_mul_left _ pos
    nlinarith
  · apply lt_of_mul_lt_mul_left _ pos.le
    nlinarith

private lemma generate : (inferInstance : MeasurableSpace (ι → ℝ)) = generateFrom (cubes ι) := by
  apply le_antisymm
  · rw [show (inferInstance : MeasurableSpace (ι → ℝ)) = borel _ from BorelSpace.measurable_eq]
    apply generateFrom_le
    intro s hs
    let C := {t ∈ cubes ι | t ⊆ s}
    have cover : s = ⋃₀ C := by
      refine Subset.antisymm ?_ (sUnion_subset fun _ ht => ht.2)
      intro x hx
      obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hs x hx
      obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/ε) (by norm_num : (1:ℝ) < 2)
      let d := 2^k
      let m := fun i => ⌊(d : ℝ) * x i⌋
      have xm : x ∈ tile d m := index.mpr rfl
      refine mem_sUnion.mpr ⟨tile d m, ⟨⟨(k,m),rfl⟩, ?_⟩, xm⟩
      intro y hy
      apply he
      apply (dist_pi_lt_iff hε).2
      intro i
      have big : 1 < (d : ℝ) * ε := by simpa [d] using (div_lt_iff₀ hε).mp hk
      have pos : (0 : ℝ) < d := by unfold d; positivity
      have ⟨a,b⟩ := xm i
      have ⟨c,e⟩ := hy i
      rw [Real.dist_eq, abs_lt]
      constructor <;> apply lt_of_mul_lt_mul_left _ pos.le <;> linarith
    rw [cover]
    exact MeasurableSet.sUnion ((countable_range _).mono (show C ⊆ cubes ι from fun _ h => h.1))
      fun _ h => measurableSet_generateFrom h.1
  · apply generateFrom_le
    rintro _ ⟨⟨k,m⟩,rfl⟩
    exact measurableTile _ _

/-- ana.lebesgue.unique.proof. Compare dyadic tiles, then restrict to
the countable covering by translates of the unit cube. -/
theorem unique (hc : μ (Q ι) < ∞) : μ = μ (Q ι) • volume := by
  have one : volume (Q ι) = 1 := by simp [Q, Real.volume_pi_Ico]
  have agree (d : ℕ) (hd : 0 < d) (m : ι → ℤ) :
      μ (tile d m) = μ (Q ι) * volume (tile d m) := by
    rw [shift μ hd, shift (ι := ι) volume hd]
    apply (ENNReal.mul_right_inj (a := (d : ℝ≥0∞)^Fintype.card ι)
      (by positivity) (by finiteness)).mp
    rw [← tiling μ hd, mul_left_comm, ← tiling (ι := ι) volume hd, one, mul_one]
  have pi : IsPiSystem (cubes ι) := by
    rintro _ ⟨⟨k,a⟩,rfl⟩ _ ⟨⟨l,b⟩,rfl⟩ ⟨x,hx,hy⟩
    change tile (2^k) a ∩ tile (2^l) b ∈ cubes ι
    rcases le_total k l with h|h
    · rw [inter_eq_self_of_subset_right (nested h hx hy)]
      exact ⟨(l,b),rfl⟩
    · rw [inter_eq_self_of_subset_left (nested h hy hx)]
      exact ⟨(k,a),rfl⟩
  refine Measure.ext_of_generateFrom_of_cover_subset generate pi
    (T := range (tile (ι := ι) 1)) ?_ (countable_range _) ?_ ?_ ?_
  · rintro _ ⟨m,rfl⟩
    exact ⟨(0,m),by simp⟩
  · exact eq_univ_of_forall fun x => mem_sUnion.mpr ⟨_,⟨_,rfl⟩,index.mpr rfl⟩
  · rintro _ ⟨m,rfl⟩
    rw [shift μ (by decide : 0 < 1)]
    have e : tile 1 (0 : ι → ℤ) = Q ι := by ext; simp [tile,Q]
    exact e.symm ▸ hc.ne
  · rintro _ ⟨⟨k,m⟩,rfl⟩
    exact agree _ (by positivity) m

end Arche.Lessons.LebesgueMeasure.Unique
