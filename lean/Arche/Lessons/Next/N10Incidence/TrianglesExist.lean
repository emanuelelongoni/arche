import Arche.Lessons.Next.N10Incidence.TrianglesBoundary

/-! Step 1 of `geo.incidence.triangles.proof`: a division exists. The fan of triangles from one
boundary point over the segments of the boundary, and the refinement of a triangle at a
further point. -/

namespace Arche.Lessons.Next.N10Incidence.TrianglesExist

open Set Filter Topology SharedA TrianglesBoundary

open scoped Classical in
/-- `D` is a set of triangles with corners in `S` and disjoint interiors that fill `X`. -/
structure Cut (S : Finset ℂ) (D : Finset (Finset ℂ)) (X : Set ℂ) : Prop where
  corners : ∀ T ∈ D, T ⊆ S ∧ IsTri T
  disj : ∀ T ∈ D, ∀ T' ∈ D, T ≠ T' → Disjoint (interior (hull T)) (interior (hull T'))
  fill : ⋃ T ∈ D, hull T = X

/-- No triangle of `D` contains a further point of `S`. -/
def Emp (S : Finset ℂ) (D : Finset (Finset ℂ)) : Prop := ∀ T ∈ D, ∀ x ∈ S, x ∈ hull T → x ∈ T

/-- Divide each triangle of a collection. -/
lemma glue {S : Finset ℂ} {F : Finset (Finset ℂ)} {X : Set ℂ} (hF : Cut S F X)
    (h : ∀ T ∈ F, ∃ D, Cut S D (hull T) ∧ Emp S D) : ∃ D, Cut S D X ∧ Emp S D := by
  classical
  choose! g hg he using h
  have hsub : ∀ T ∈ F, ∀ T1 ∈ g T, hull T1 ⊆ hull T := by
    intro T hT T1 h1
    rw [← (hg T hT).fill]
    exact subset_biUnion_of_mem (u := fun T => hull T) h1
  refine ⟨F.biUnion g, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro T1 h1
    obtain ⟨T, hT, h1⟩ := Finset.mem_biUnion.1 h1
    exact (hg T hT).corners T1 h1
  · intro T1 h1 T2 h2 hne
    obtain ⟨T, hT, h1⟩ := Finset.mem_biUnion.1 h1
    obtain ⟨T', hT', h2⟩ := Finset.mem_biUnion.1 h2
    by_cases hTT : T = T'
    · subst hTT; exact (hg T hT).disj T1 h1 T2 h2 hne
    · exact (hF.disj T hT T' hT' hTT).mono (interior_mono (hsub T hT T1 h1))
        (interior_mono (hsub T' hT' T2 h2))
  · rw [Finset.set_biUnion_biUnion, ← hF.fill]
    exact iUnion₂_congr fun T hT => (hg T hT).fill
  · intro T1 h1
    obtain ⟨T, hT, h1⟩ := Finset.mem_biUnion.1 h1
    exact he T hT T1 h1

/-- Two triangles on different sides of a common side `qy`. -/
lemma disj_share {q x y z : ℂ} (h1 : 0 < ori q x y) (h2 : 0 < ori q y z) :
    Disjoint (interior (hull {q, x, y})) (interior (hull {q, y, z})) := by
  rw [Set.disjoint_left]
  intro p hp hp'
  simp only [hull, coe3] at hp hp'
  have a1 := (int_tri h1 hp).2.2
  have a2 := (int_tri h2 hp').1
  rw [ori_swap] at a2
  linarith

/-- A part `qxy` of `xyz` lies in it and does not contain `z`. -/
lemma part_smaller {q x y z : ℂ} (h : 0 < ori x y z) (hq : q ∈ hull {x, y, z}) (hqz : q ≠ z)
    (h1 : 0 < ori q x y) : hull {q, x, y} ⊆ hull {x, y, z} ∧ z ∉ hull {q, x, y} := by
  constructor
  · refine convexHull_min ?_ (convex_convexHull _ _)
    intro w hw
    simp only [coe3, mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact hq
    · exact mem_hull (by simp)
    · exact mem_hull (by simp)
  · intro hz
    simp only [hull, coe3] at hq hz
    obtain ⟨-, b2, b3⟩ := (mem_tri h q).1 hq
    obtain ⟨c1, -, c3⟩ := (mem_tri h1 z).1 hz
    have e1 : ori q x z = - ori z x q := by coords; ring
    have e2 : ori y q z = - ori y z q := by coords; ring
    have z1 : ori z x q = 0 := by linarith
    have z2 : ori y z q = 0 := by linarith
    have hs := ori_sum x y z q
    have := weights h.ne' q
    rw [z1, z2, show ori x y q = ori x y z by linarith, div_self h.ne'] at this
    exact hqz (by simpa using this)

/-- The part of a triangle in which a point lies: the smallest ratio of the weights. -/
lemma min_ratio (q x : Fin 3 → ℝ) (hq : ∀ i, 0 ≤ q i) (hx : ∀ i, 0 ≤ x i)
    (h : 0 < q 0 + q 1 + q 2) : ∃ i, 0 < q i ∧ ∀ j, x i * q j ≤ x j * q i := by
  have hn : (Finset.univ.filter fun i => 0 < q i).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hc
    have h0 := not_lt.1 (hc (Finset.mem_univ 0))
    have h1 := not_lt.1 (hc (Finset.mem_univ 1))
    have h2 := not_lt.1 (hc (Finset.mem_univ 2))
    linarith
  obtain ⟨i, hi, hm⟩ := Finset.exists_min_image _ (fun i => x i / q i) hn
  have hi := (Finset.mem_filter.1 hi).2
  refine ⟨i, hi, fun j => ?_⟩
  rcases (hq j).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact mul_nonneg (hx j) hi.le
  · exact (div_le_div_iff₀ hi h0).1 (hm j (by simp [h0]))

lemma part_cover {q x y z p : ℂ} (h : 0 < ori x y z) (h0 : 0 < ori x y q)
    (hp : 0 ≤ ori x y p) (h1 : ori x y p * ori y z q ≤ ori y z p * ori x y q)
    (h2 : ori x y p * ori z x q ≤ ori z x p * ori x y q) : p ∈ hull {q, x, y} := by
  have e1 : ori x y z * ori q x p = ori z x p * ori x y q - ori x y p * ori z x q := by
    coords; ring
  have e2 : ori x y z * ori y q p = ori y z p * ori x y q - ori x y p * ori y z q := by
    coords; ring
  have h3 : 0 < ori q x y := by rwa [ori_cyc']
  simp only [hull, coe3]
  refine (mem_tri h3 p).2 ⟨?_, hp, ?_⟩
  · by_contra hc; nlinarith [mul_neg_of_pos_of_neg h (not_le.1 hc)]
  · by_contra hc; nlinarith [mul_neg_of_pos_of_neg h (not_le.1 hc)]

lemma mem_ite {α : Type*} (P : Prop) [Decidable P] (A B : α) :
    A ∈ (if P then ({B} : Finset α) else ∅) ↔ P ∧ A = B := by split_ifs <;> simp [*]

/-- Replace a triangle by the parts with a further point `q` as a corner. -/
lemma split {S T : Finset ℂ} (hTS : T ⊆ S) (hT : IsTri T) {q : ℂ} (hqS : q ∈ S)
    (hq : q ∈ hull T) (hqT : q ∉ T) :
    ∃ F, Cut S F (hull T) ∧ ∀ T' ∈ F, hull T' ⊆ hull T ∧ ∃ z ∈ T, z ∉ hull T' := by
  classical
  obtain ⟨a, b, c, rfl, h⟩ := hT.orient
  have hbc : 0 < ori b c a := by rwa [ori_cyc]
  have hca : 0 < ori c a b := by rwa [ori_cyc']
  have ha : a ∈ S := hTS (by simp)
  have hb : b ∈ S := hTS (by simp)
  have hc : c ∈ S := hTS (by simp)
  have hqa : q ≠ a := by rintro rfl; simp at hqT
  have hqb : q ≠ b := by rintro rfl; simp at hqT
  have hqc : q ≠ c := by rintro rfl; simp at hqT
  have r1 : hull {b, c, a} = hull {a, b, c} := by rw [← rot]
  have r2 : hull {c, a, b} = hull {a, b, c} := by rw [rot c a b]
  have hq' := hq
  simp only [hull, coe3] at hq'
  obtain ⟨q1, q2, q3⟩ := (mem_tri h q).1 hq'
  set F : Finset (Finset ℂ) := (if 0 < ori a b q then {{q, a, b}} else ∅) ∪
    ((if 0 < ori b c q then {{q, b, c}} else ∅) ∪
      (if 0 < ori c a q then {{q, c, a}} else ∅)) with hF
  have memF : ∀ T', T' ∈ F ↔ (0 < ori a b q ∧ T' = {q, a, b}) ∨
      (0 < ori b c q ∧ T' = {q, b, c}) ∨ (0 < ori c a q ∧ T' = {q, c, a}) := by
    intro T'
    simp only [hF, Finset.mem_union, mem_ite]
  clear_value F
  have p1 := fun h0 : 0 < ori a b q => part_smaller h hq hqc (by rwa [ori_cyc'])
  have p2 := fun h0 : 0 < ori b c q => part_smaller hbc (by rwa [r1]) hqa (by rwa [ori_cyc'])
  have p3 := fun h0 : 0 < ori c a q => part_smaller hca (by rwa [r2]) hqb (by rwa [ori_cyc'])
  rw [r1] at p2
  rw [r2] at p3
  refine ⟨F, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro T' hT'
    rcases (memF T').1 hT' with ⟨h0, rfl⟩ | ⟨h0, rfl⟩ | ⟨h0, rfl⟩ <;>
      refine ⟨by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption,
        isTri_of (by rwa [ori_cyc'])⟩
  · intro T1 h1 T2 h2 hne
    have s1 := fun (u : 0 < ori a b q) (v : 0 < ori b c q) =>
      disj_share (q := q) (x := a) (y := b) (z := c) (by rwa [ori_cyc']) (by rwa [ori_cyc'])
    have s2 := fun (u : 0 < ori b c q) (v : 0 < ori c a q) =>
      disj_share (q := q) (x := b) (y := c) (z := a) (by rwa [ori_cyc']) (by rwa [ori_cyc'])
    have s3 := fun (u : 0 < ori c a q) (v : 0 < ori a b q) =>
      disj_share (q := q) (x := c) (y := a) (z := b) (by rwa [ori_cyc']) (by rwa [ori_cyc'])
    rcases (memF T1).1 h1 with ⟨h0, e⟩ | ⟨h0, e⟩ | ⟨h0, e⟩ <;>
    rcases (memF T2).1 h2 with ⟨h0', e'⟩ | ⟨h0', e'⟩ | ⟨h0', e'⟩
    · exact absurd (e.trans e'.symm) hne
    · rw [e, e']; exact s1 h0 h0'
    · rw [e, e']; exact (s3 h0' h0).symm
    · rw [e, e']; exact (s1 h0' h0).symm
    · exact absurd (e.trans e'.symm) hne
    · rw [e, e']; exact s2 h0 h0'
    · rw [e, e']; exact s3 h0 h0'
    · rw [e, e']; exact (s2 h0' h0).symm
    · exact absurd (e.trans e'.symm) hne
  · apply Subset.antisymm
    · refine iUnion₂_subset fun T' hT' => ?_
      rcases (memF T').1 hT' with ⟨h0, rfl⟩ | ⟨h0, rfl⟩ | ⟨h0, rfl⟩
      exacts [(p1 h0).1, (p2 h0).1, (p3 h0).1]
    · intro p hp
      simp only [hull, coe3] at hp
      obtain ⟨x1, x2, x3⟩ := (mem_tri h p).1 hp
      obtain ⟨i, hi, hm⟩ := min_ratio ![ori a b q, ori b c q, ori c a q]
        ![ori a b p, ori b c p, ori c a p]
        (by intro i; fin_cases i <;> simpa) (by intro i; fin_cases i <;> simpa)
        (by simpa [ori_sum a b c q] using h)
      have m0 := hm 0
      have m1 := hm 1
      have m2 := hm 2
      simp only [mem_iUnion, exists_prop]
      fin_cases i <;> simp at hi m0 m1 m2
      · exact ⟨_, (memF _).2 (Or.inl ⟨hi, rfl⟩), part_cover h hi x1 m1 m2⟩
      · exact ⟨_, (memF _).2 (Or.inr (Or.inl ⟨hi, rfl⟩)), part_cover hbc hi x2 m2 m0⟩
      · exact ⟨_, (memF _).2 (Or.inr (Or.inr ⟨hi, rfl⟩)), part_cover hca hi x3 m0 m1⟩
  · intro T' hT'
    rcases (memF T').1 hT' with ⟨h0, rfl⟩ | ⟨h0, rfl⟩ | ⟨h0, rfl⟩
    exacts [⟨(p1 h0).1, c, by simp, (p1 h0).2⟩, ⟨(p2 h0).1, a, by simp, (p2 h0).2⟩,
      ⟨(p3 h0).1, b, by simp, (p3 h0).2⟩]

open scoped Classical in
/-- Repeat this: it ends, since each part contains fewer points of `S`. -/
lemma refine_tri {S : Finset ℂ} (n : ℕ) : ∀ T : Finset ℂ, T ⊆ S → IsTri T →
    (S.filter (· ∈ hull T)).card ≤ n → ∃ D, Cut S D (hull T) ∧ Emp S D := by
  induction n with
  | zero =>
    intro T hTS hT hn
    obtain ⟨a, b, c, rfl, -⟩ := hT.orient
    have : a ∈ S.filter (· ∈ hull {a, b, c}) := by
      simp only [Finset.mem_filter]
      exact ⟨hTS (by simp), mem_hull (by simp)⟩
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hn)] at this
    simp at this
  | succ n ih =>
    intro T hTS hT hn
    by_cases he : ∃ q ∈ S, q ∈ hull T ∧ q ∉ T
    · obtain ⟨q, hqS, hq, hqT⟩ := he
      obtain ⟨F, hF, hs⟩ := split hTS hT hqS hq hqT
      refine glue hF fun T' hT' => ih T' (hF.corners T' hT').1 (hF.corners T' hT').2 ?_
      obtain ⟨hsub, z, hz, hz'⟩ := hs T' hT'
      have : S.filter (· ∈ hull T') ⊂ S.filter (· ∈ hull T) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨z, by simp only [Finset.mem_filter]; exact ⟨hTS hz, mem_hull hz⟩,
            by simp only [Finset.mem_filter, not_and]; exact fun _ => hz'⟩
        · intro x hx
          simp only [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hsub hx.2⟩
      have := Finset.card_lt_card this
      omega
    · push Not at he
      refine ⟨{T}, ⟨?_, ?_, by simp⟩, ?_⟩
      · intro T' h; rw [Finset.mem_singleton.1 h]; exact ⟨hTS, hT⟩
      · intro T1 h1 T2 h2 hne
        exact absurd ((Finset.mem_singleton.1 h1).trans (Finset.mem_singleton.1 h2).symm) hne
      · intro T' h; rw [Finset.mem_singleton.1 h]; exact he

/-- The ray from `p₀` through an inner point leaves the hull at a boundary point. -/
lemma exit {S : Finset ℂ} {p₀ z : ℂ} (hz : z ∈ hull S) (hne : z ≠ p₀) :
    ∃ t : ℝ, 1 ≤ t ∧ p₀ + t • (z - p₀) ∈ hull S ∧ p₀ + t • (z - p₀) ∉ interior (hull S) := by
  have hv : 0 < ‖z - p₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hcont : Continuous fun t : ℝ => p₀ + t • (z - p₀) := by fun_prop
  let A : Set ℝ := (fun t : ℝ => p₀ + t • (z - p₀)) ⁻¹' hull S
  have hcl : IsClosed A := (hull_closed S).preimage hcont
  obtain ⟨R, hR⟩ := (S.finite_toSet.isCompact_convexHull ℝ).isBounded.exists_norm_le
  have hbd : A ⊆ Metric.closedBall 0 ((R + ‖p₀‖) / ‖z - p₀‖) := by
    intro t ht
    rw [mem_closedBall_zero_iff, le_div_iff₀ hv, ← norm_smul]
    have h1 := hR _ ht
    calc ‖t • (z - p₀)‖ = ‖(p₀ + t • (z - p₀)) - p₀‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
  have h1A : (1 : ℝ) ∈ A := by change p₀ + (1 : ℝ) • (z - p₀) ∈ hull S; simpa using hz
  obtain ⟨t, htA, hmax⟩ := (Metric.isCompact_of_isClosed_isBounded hcl
    (Metric.isBounded_closedBall.subset hbd)).exists_isMaxOn ⟨1, h1A⟩ continuousOn_id
  refine ⟨t, hmax h1A, htA, fun hi => ?_⟩
  obtain ⟨ε, hε, h0⟩ := ((int_step hi (z - p₀)).and self_mem_nhdsWithin).exists
  have : t + ε ∈ A := by
    change p₀ + (t + ε) • (z - p₀) ∈ hull S
    rw [add_smul, ← add_assoc]; exact hε
  have h2 : t + ε ≤ t := hmax this
  have : (0 : ℝ) < ε := h0
  linarith

/-- The fan of a boundary point. -/
lemma fan {S : Finset ℂ} (hS : ¬ Collinear ℝ (S : Set ℂ)) : ∃ F, Cut S F (hull S) := by
  classical
  obtain ⟨p₀, hp₀, hb⟩ := exists_bdry hS
  set F : Finset (Finset ℂ) := ((S ×ˢ S).filter fun e => IsNext S e.1 e.2 ∧
    0 < ori p₀ e.1 e.2).image fun e => {p₀, e.1, e.2} with hF
  have memF : ∀ T, T ∈ F ↔ ∃ p q, IsNext S p q ∧ 0 < ori p₀ p q ∧ T = {p₀, p, q} := by
    intro T
    simp only [hF, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨p, q, ⟨-, h1, h2⟩, rfl⟩; exact ⟨p, q, h1, h2, rfl⟩
    · rintro ⟨p, q, h1, h2, rfl⟩; exact ⟨p, q, ⟨⟨h1.fst, h1.snd⟩, h1, h2⟩, rfl⟩
  have sub : ∀ T ∈ F, T ⊆ S := by
    intro T hT
    obtain ⟨p, q, h1, h2, rfl⟩ := (memF T).1 hT
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [hp₀, h1.fst, h1.snd]
  refine ⟨F, ⟨fun T hT => ⟨sub T hT, ?_⟩, ?_, ?_⟩⟩
  · obtain ⟨p, q, h1, h2, rfl⟩ := (memF T).1 hT
    exact isTri_of h2
  · intro T hT T' hT' hne
    obtain ⟨p, q, h1, h2, rfl⟩ := (memF T).1 hT
    obtain ⟨p', q', h1', h2', rfl⟩ := (memF T').1 hT'
    rw [Set.disjoint_left]
    intro z hz hz'
    simp only [hull, coe3] at hz hz'
    apply hne
    -- the point in which the ray from `p₀` through `z` crosses the segment `pq`
    have cross : ∀ {p q : ℂ}, IsNext S p q → 0 < ori p₀ p q →
        z ∈ interior (convexHull ℝ ({p₀, p, q} : Set ℂ)) →
        ∃ t r : ℝ, 0 < r ∧ r < 1 ∧ p₀ + t • (z - p₀) = p + r • (q - p) ∧
          0 < ori p q p₀ - ori p q z ∧ ori p q p₀ - t * (ori p q p₀ - ori p q z) = 0 := by
      intro p q h1 h2 hz
      obtain ⟨c1, c2, c3⟩ := int_tri h2 hz
      have hs := ori_sum p₀ p q z
      have e0 : ori p q p₀ = ori p₀ p q := ori_cyc _ _ _
      have hd : 0 < ori p q p₀ - ori p q z := by rw [e0]; linarith
      refine ⟨ori p q p₀ / (ori p q p₀ - ori p q z),
        ori p₀ p z / (ori p q p₀ - ori p q z), div_pos c1 hd, ?_, ?_, hd, ?_⟩
      · rw [div_lt_one hd, e0]; linarith
      · apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.smul_re,
          Complex.smul_im, smul_eq_mul, Complex.sub_re, Complex.sub_im] <;> field_simp <;>
          (coords; ring)
      · field_simp; ring
    obtain ⟨t, r, hr, hr1, e, hd, ht⟩ := cross h1 h2 hz
    obtain ⟨t', r', hr', hr1', e', hd', ht'⟩ := cross h1' h2' hz'
    have onS : ∀ {p q : ℂ} {r : ℝ}, IsNext S p q → 0 < r → r < 1 → p + r • (q - p) ∈ hull S := by
      intro p q r h hr hr1
      have := convex_convexHull ℝ (S : Set ℂ) (mem_hull h.fst) (mem_hull h.snd)
        (sub_nonneg.2 hr1.le) hr.le (by ring)
      convert this using 1; module
    have side : ∀ {p q : ℂ} (s : ℝ), ori p q (p₀ + s • (z - p₀)) =
        ori p q p₀ - s * (ori p q p₀ - ori p q z) := by intro p q s; coords; ring
    have i1 := hull_left h1.left _ (e' ▸ onS h1' hr' hr1')
    have i2 := hull_left h1'.left _ (e ▸ onS h1 hr hr1)
    rw [side] at i1 i2
    have htt : t = t' := by
      apply le_antisymm
      · by_contra hc; nlinarith [mul_pos (sub_pos.2 (not_le.1 hc)) hd']
      · by_contra hc; nlinarith [mul_pos (sub_pos.2 (not_le.1 hc)) hd]
    subst htt
    obtain ⟨rfl, rfl⟩ := next_eq hS h1 h1' hr hr1 hr' hr1' (e.symm.trans e')
    rfl
  · apply Subset.antisymm
    · refine iUnion₂_subset fun T hT => convexHull_mono ?_
      exact_mod_cast sub T hT
    · have hcl : IsClosed (⋃ T ∈ F, hull T) :=
        F.finite_toSet.isClosed_biUnion fun T _ => hull_closed T
      rw [← closure_int hS]
      refine closure_minimal (fun z hz => ?_) hcl
      have hne : z ≠ p₀ := by rintro rfl; exact hb hz
      obtain ⟨t, ht, hm, hm'⟩ := exit (interior_subset hz) hne
      obtain ⟨p, q, hn, r, hr, hr1, e⟩ := cover hS hm hm'
      have hzl := int_left hn.ne (hull_left hn.left) hz
      have hon : ori p q (p₀ + t • (z - p₀)) = 0 := by rw [e]; coords; ring
      have hon' : ori p q p₀ = t * (ori p q p₀ - ori p q z) := by
        have : ori p q (p₀ + t • (z - p₀)) = ori p q p₀ - t * (ori p q p₀ - ori p q z) := by
          coords; ring
        linarith
      have h0 : 0 < ori p q p₀ := by
        refine lt_of_le_of_ne (hn.left _ hp₀) fun h0 => ?_
        rw [← h0] at hon'
        nlinarith
      simp only [mem_iUnion, exists_prop]
      refine ⟨_, (memF _).2 ⟨p, q, hn, by rwa [ori_cyc] at h0, rfl⟩, ?_⟩
      have ht0 : 0 < t := by linarith
      have hz' : z = (1 - 1 / t) • p₀ + ((1 / t) * (1 - r)) • p + ((1 / t) * r) • q := by
        have : (1 / t) • ((p₀ + t • (z - p₀)) - (p + r • (q - p))) = 0 := by rw [e]; simp
        have h3 : z = z - (1 / t) • ((p₀ + t • (z - p₀)) - (p + r • (q - p))) := by
          rw [this, sub_zero]
        conv_lhs => rw [h3]
        have h4 : (1 / t) • (t • (z - p₀)) = z - p₀ := by
          rw [smul_smul, one_div_mul_cancel ht0.ne', one_smul]
        rw [smul_sub, smul_add, h4]
        module
      rw [hz']
      refine comb3 (convex_convexHull _ _) (mem_hull (by simp)) (mem_hull (by simp))
        (mem_hull (by simp)) ?_ ?_ ?_ (by ring)
      · rw [sub_nonneg, div_le_one ht0]; exact ht
      · exact mul_nonneg (by positivity) (by linarith)
      · positivity

/-- Part (a): a division exists. -/
theorem exists_division {S : Finset ℂ} (hS : ¬ Collinear ℝ (S : Set ℂ)) :
    ∃ D, IsDivision S D := by
  obtain ⟨F, hF⟩ := fan hS
  obtain ⟨D, hD, he⟩ := glue hF fun T hT =>
    refine_tri _ T (hF.corners T hT).1 (hF.corners T hT).2 le_rfl
  exact ⟨D, hD.corners, he, hD.disj, hD.fill⟩

end Arche.Lessons.Next.N10Incidence.TrianglesExist
