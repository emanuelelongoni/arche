import Arche.Lessons.LebesgueMeasure.BoxUnions
import Mathlib.Data.Pi.Interval

/-! The closed dyadic cubes that meet a compact set. This is the approximation
in step 3 of ana.lebesgue.brunn-minkowski.proof. -/

open Set Filter Topology MeasureTheory
namespace Arche.Lessons.LebesgueMeasure.DyadicCubes

open BoxUnions
variable {n : ℕ}

/-- The two corners of the cube with side `2⁻ᵏ` and lower corner `2⁻ᵏ m`. -/
noncomputable def corners (k : ℕ) (m : Fin n → ℤ) : Space n × Space n :=
  (fun i => m i / 2^k,fun i => (m i + 1) / 2^k)

noncomputable def cube (k : ℕ) (m : Fin n → ℤ) : Set (Space n) :=
  Icc (corners k m).1 (corners k m).2

private lemma memCube {k : ℕ} {m : Fin n → ℤ} {x : Space n} :
    x ∈ cube k m ↔ ∀ i, (m i : ℝ) ≤ x i * 2^k ∧ x i * 2^k ≤ m i + 1 := by
  have p : (0:ℝ) < 2^k := by positivity
  simp only [cube,corners,mem_Icc,Pi.le_def,div_le_iff₀ p,le_div_iff₀ p,forall_and]

private lemma finiteMeet {A : Set (Space n)} (ca : IsCompact A) (k : ℕ) :
    {m : Fin n → ℤ | (cube k m ∩ A).Nonempty}.Finite := by
  obtain ⟨M,hM⟩ := ca.isBounded.subset_closedBall 0
  refine (finite_Icc (fun _ => ⌊-M*2^k-1⌋) (fun _ : Fin n => ⌈M*2^k⌉)).subset ?_
  rintro m ⟨x,hx,ha⟩
  have bd (i) : |x i| ≤ M := (norm_le_pi_norm x i).trans (by simpa using hM ha)
  have p : (0:ℝ) ≤ 2^k := by positivity
  have h := memCube.mp hx
  constructor
  · intro i
    have := mul_le_mul_of_nonneg_right (abs_le.mp (bd i)).1 p
    exact Int.cast_le.mp ((Int.floor_le _).trans (show _ ≤ (m i:ℝ) by linarith [(h i).2]))
  · intro i
    have := mul_le_mul_of_nonneg_right (abs_le.mp (bd i)).2 p
    exact Int.cast_le.mp ((show (m i:ℝ) ≤ _ by linarith [(h i).1]).trans (Int.le_ceil _))

/-- The cubes with side `2⁻ᵏ` that meet `A`. -/
noncomputable def grid {A : Set (Space n)} (ca : IsCompact A) (k : ℕ) : Family n :=
  (finiteMeet ca k).toFinset.image (corners k)

private lemma memGrid {A : Set (Space n)} (ca : IsCompact A) {k : ℕ} {x : Space n} :
    x ∈ body (grid ca k) ↔ ∃ m, (cube k m ∩ A).Nonempty ∧ x ∈ cube k m := by
  constructor
  · intro h
    obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp h
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨m,(finiteMeet ca k).mem_toFinset.mp hm,hx⟩
  · rintro ⟨m,hm,hx⟩
    exact mem_iUnion₂.mpr ⟨corners k m,
      Finset.mem_image_of_mem _ ((finiteMeet ca k).mem_toFinset.mpr hm),hx⟩

lemma gridGood {A : Set (Space n)} (ca : IsCompact A) (k : ℕ) : Good (grid ca k) := by
  have p : (0:ℝ) < 2^k := by positivity
  constructor
  · intro q hq i
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hq
    exact div_lt_div_of_pos_right (lt_add_one _) p
  · intro q hq r hr ne
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨i,hi⟩ := Function.ne_iff.mp fun e : m = l => ne (by rw [e])
    -- The open sides in the direction `i` are disjoint.
    have inner (m : Fin n → ℤ) {x} (hx : x ∈ interior (Icc (corners k m).1 (corners k m).2)) :
        (m i:ℝ) < x i * 2^k ∧ x i * 2^k < m i + 1 := by
      rw [← pi_univ_Icc,interior_pi_set finite_univ] at hx
      have h : x i ∈ interior (Icc ((corners k m).1 i) ((corners k m).2 i)) := hx i (mem_univ i)
      rw [interior_Icc] at h
      exact ⟨(div_lt_iff₀ p).mp h.1,(lt_div_iff₀ p).mp h.2⟩
    refine Set.disjoint_left.mpr fun x hx hy => hi ?_
    have a := inner m hx
    have b := inner l hy
    have h1 : m i < l i + 1 := by exact_mod_cast a.1.trans b.2
    have h2 : l i < m i + 1 := by exact_mod_cast b.1.trans a.2
    omega

private lemma covers {A : Set (Space n)} (ca : IsCompact A) (k : ℕ) : A ⊆ body (grid ca k) := by
  intro x hx
  have h : x ∈ cube k fun i => ⌊x i * 2^k⌋ :=
    memCube.mpr fun i => ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩
  exact (memGrid ca).mpr ⟨_,⟨x,h,hx⟩,h⟩

lemma gridNonempty {A : Set (Space n)} (ca : IsCompact A) (na : A.Nonempty) (k : ℕ) :
    (grid ca k).Nonempty := by
  obtain ⟨x,hx⟩ := na
  obtain ⟨p,hp,_⟩ := mem_iUnion₂.mp (covers ca k hx)
  exact ⟨p,hp⟩

/-- A cube of the next size that meets `A` lies in a larger cube that meets `A`. -/
lemma gridAntitone {A : Set (Space n)} (ca : IsCompact A) :
    Antitone fun k => body (grid ca k) := by
  refine antitone_nat_of_succ_le fun k x hx => ?_
  obtain ⟨m,⟨a,ha,hA⟩,hx⟩ := (memGrid ca).mp hx
  have sub : cube (k+1) m ⊆ cube k fun i => m i / 2 := by
    intro y hy
    refine memCube.mpr fun i => ?_
    have h := memCube.mp hy i
    rw [pow_succ] at h
    have h1 : ((m i / 2 : ℤ) : ℝ) * 2 ≤ m i := by
      exact_mod_cast (by omega : m i / 2 * 2 ≤ m i)
    have h2 : (m i : ℝ) + 1 ≤ ((m i / 2 : ℤ) : ℝ) * 2 + 2 := by
      exact_mod_cast (by omega : m i + 1 ≤ m i / 2 * 2 + 2)
    constructor <;> linarith [h.1,h.2]
  exact (memGrid ca).mpr ⟨_,⟨a,sub ha,hA⟩,sub hx⟩

/-- The cubes shrink to `A`, because `A` is closed. -/
lemma gridInter {A : Set (Space n)} (ca : IsCompact A) : ⋂ k, body (grid ca k) = A := by
  refine Subset.antisymm (fun x hx => ?_) (subset_iInter (covers ca))
  have near (k : ℕ) : ∃ a ∈ A, dist a x ≤ (1/2:ℝ)^k := by
    obtain ⟨m,⟨a,ha,hA⟩,hx⟩ := (memGrid ca).mp (mem_iInter.mp hx k)
    refine ⟨a,hA,(dist_pi_le_iff (by positivity)).mpr fun i => ?_⟩
    have h := memCube.mp ha i
    have h' := memCube.mp hx i
    have p : (0:ℝ) < 2^k := by positivity
    rw [Real.dist_eq,one_div,inv_pow,← one_div,le_div_iff₀ p,← abs_of_pos p,← abs_mul,
      sub_mul]
    exact abs_le.mpr ⟨by linarith [h.1,h'.2],by linarith [h.2,h'.1]⟩
  choose a ha hd using near
  have t : Tendsto a atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) hd
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
  exact ca.isClosed.mem_of_tendsto t (Eventually.of_forall ha)

end Arche.Lessons.LebesgueMeasure.DyadicCubes
