import Arche.Lessons.Quivers.Circle

/-! The degrees of the bars of the triangle, and the certificate of the exercise. The chains of
degree `p` are the combinations of the simplices with `p + 1` vertices. -/

namespace Arche.Lessons.Quivers.CircleDegrees

open Finset Rep Homology Reduction Ranks IntervalOrder Barcode Circle

/-- The simplices of dimension `p` of the stage `k`. -/
def level (p : ℕ) (k : Fin 7) : Finset (Finset (Fin 3)) := (stage σ k).filter (·.card = p + 1)

lemma level_mono (p : ℕ) {i j : Fin 7} (h : i ≤ j) : level p i ⊆ level p j :=
  filter_subset_filter _ (stage_mono σ _ _ h)

/-- The homology of degree `p`: cycles of degree `p` modulo boundaries of chains of degree
`p + 1`. -/
@[reducible] noncomputable def homDeg (p : ℕ) : Rep F (up 7) where
  obj k := Hq (Z F (level p k)) (B F (level (p + 1) k))
  map a := Hqmap (Z_mono (level_mono p (Nat.le_succ a))) (B_mono (level_mono (p + 1) (Nat.le_succ a)))

/-- The chain with given coefficients. -/
noncomputable def ch : (Fin 7 → F) →ₗ[F] (Finset (Fin 3) →₀ F) :=
  Fintype.linearCombination F fun i => Finsupp.single (σ i) 1

lemma ch_apply (c : Fin 7 → F) (i : Fin 7) : ch c (σ i) = c i := by
  rw [ch, Fintype.linearCombination_apply, _root_.sum_apply, sum_eq_single i]
  · simp
  · intro j _ hj
    simp [filtration.inj.eq_iff, hj.symm]
  · simp

lemma ch_inj : Function.Injective ch := fun c c' h => funext fun i => by
  rw [← ch_apply c, h, ch_apply]

/-- The coefficients of the chains of degree `p` of the stage `k`. -/
def Supp (p : ℕ) (k : Fin 7) (c : Fin 7 → F) : Prop := ∀ i, c i = 0 ∨ (i ≤ k ∧ (σ i).card = p + 1)

lemma mem_level {p : ℕ} {k : Fin 7} {z : Finset (Fin 3) →₀ F} :
    z ∈ Ch F (level p k) ↔ ∃ c, Supp p k c ∧ ch c = z := by
  constructor
  · intro hz
    have h0 : ∀ t ∉ level p k, z t = 0 := fun t ht => by
      by_contra h
      exact ht ((Finsupp.mem_supported F z).1 hz (Finsupp.mem_support_iff.2 h))
    refine ⟨fun i => z (σ i), fun i => ?_, Finsupp.ext fun t => ?_⟩
    · by_contra h
      push Not at h
      refine h.1 (h0 _ fun h' => ?_)
      obtain ⟨h1, h2⟩ := mem_filter.1 h'
      obtain ⟨j, hj, e⟩ := mem_stage.1 h1
      exact h.2 (filtration.inj e ▸ hj) h2
    · by_cases ht : ∃ i, σ i = t
      · obtain ⟨i, rfl⟩ := ht
        rw [ch_apply]
      · rw [h0 t fun h' => ht ((mem_stage.1 (mem_filter.1 h').1).imp fun _ h => h.2), ch,
          Fintype.linearCombination_apply, _root_.sum_apply]
        refine sum_eq_zero fun i _ => ?_
        push Not at ht
        simp [(ht i).symm]
  · rintro ⟨c, hc, rfl⟩
    rw [ch, Fintype.linearCombination_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases hc i with h | h
    · rw [h, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Finsupp.single_mem_supported F _
        (mem_filter.2 ⟨mem_stage.2 ⟨i, h.1, rfl⟩, h.2⟩))

/-- The boundary map is given by the matrix. -/
lemma bd_ch (c : Fin 7 → F) : bd F (ch c) = ch (M.mulVec c) := by
  have h (i : Fin 7) : bd F (Finsupp.single (σ i) 1) = ch fun l => M l i := by
    rw [bd_single]
    refine Finsupp.ext fun t => ?_
    rw [bdS_apply, ch, Fintype.linearCombination_apply, _root_.sum_apply]
    simp only [_root_.smul_apply, Finsupp.single_apply]
    unfold sgn
    revert i t
    decide
  conv_lhs => rw [ch, Fintype.linearCombination_apply, map_sum]
  simp only [map_smul, h]
  have e : M.mulVec c = ∑ i, c i • fun l => M l i := by
    funext l
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [e, map_sum]
  exact sum_congr rfl fun i _ => (ch.map_smul _ _).symm

lemma mem_Z {p : ℕ} {k : Fin 7} {z : Finset (Fin 3) →₀ F} :
    z ∈ Z F (level p k) ↔ ∃ c, Supp p k c ∧ M.mulVec c = 0 ∧ ch c = z := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨c, hc, rfl⟩ := mem_level.1 h1
    have h3 : ch (M.mulVec c) = 0 := (bd_ch c).symm.trans (LinearMap.mem_ker.1 h2)
    exact ⟨c, hc, ch_inj (h3.trans (map_zero ch).symm), rfl⟩
  · rintro ⟨c, hc, h, rfl⟩
    exact ⟨mem_level.2 ⟨c, hc, rfl⟩, by
      rw [SetLike.mem_coe, LinearMap.mem_ker, bd_ch, h, map_zero]⟩

lemma mem_B {p : ℕ} {k : Fin 7} {c : Fin 7 → F} :
    ch c ∈ B F (level p k) ↔ ∃ b, Supp p k b ∧ M.mulVec b = c := by
  constructor
  · rintro ⟨y, hy, e⟩
    obtain ⟨b, hb, rfl⟩ := mem_level.1 hy
    exact ⟨b, hb, ch_inj (by rw [← bd_ch]; exact e)⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨ch b, mem_level.2 ⟨b, hb, rfl⟩, bd_ch b⟩

/-- The degree of a bar: the dimension of the simplex with which it begins. -/
def deg : Fin 4 → ℕ := ![0, 0, 0, 1]

/-- The cycles `a`, `a + b`, `b + c`, `ab + bc + ac` that belong to the bars. -/
def cyc : Fin 4 → Fin 7 → F := ![![1, 0, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0, 0],
  ![0, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 1, 1, 0]]

instance (p : ℕ) (k : Fin 7) (c : Fin 7 → F) : Decidable (Supp p k c) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- The bar `x` has the degree `p` and lives at the stage `k`. -/
abbrev On (p : ℕ) (k : Fin 7) (x : Fin 4) : Prop := deg x = p ∧ lo x ≤ k ∧ k ≤ hi x

lemma cyc_mem : ∀ x k, lo x ≤ k → Supp (deg x) k (cyc x) ∧ M.mulVec (cyc x) = 0 := by
  decide +kernel

lemma cyc_dies : ∀ x k, lo x ≤ k → ¬ k ≤ hi x →
    ∃ b, Supp (deg x + 1) k b ∧ M.mulVec b = cyc x := by
  decide +kernel

lemma cyc_indep : ∀ p : Fin 2, ∀ k, ∀ b, Supp (p + 1) k b → ∀ c : Fin 4 → F, (∀ x, ¬ On p k x → c x = 0) →
    M.mulVec b = ∑ x, c x • cyc x → ∀ x, c x = 0 := by
  decide +kernel

lemma cyc_span : ∀ p : Fin 2, ∀ k, ∀ z, Supp p k z → M.mulVec z = 0 → ∃ c : Fin 4 → F,
    (∀ x, ¬ On p k x → c x = 0) ∧ ∃ b, Supp (p + 1) k b ∧ M.mulVec b = z - ∑ x, c x • cyc x := by
  decide +kernel

/-- The bars of degree `0` and `1`. -/
theorem bars_of_degree (p : Fin 2) : (homDeg p).Iso
    (dsum fun x : {x : Fin 4 // deg x = p} => interval (up 7) (lo x) (hi x)) := by
  classical
  have mem {k : Fin 7} (x : {x : Fin 4 // deg x = p}) (h : lo x ≤ k) :
      ch (cyc x) ∈ Z F (level p k) := by
    have := cyc_mem x k h
    rw [x.2] at this
    exact mem_Z.2 ⟨_, this.1, this.2, rfl⟩
  -- a combination of the living classes is the class of the combination
  have comb (k : Fin 7) (c : Fin 4 → F) (hc : ∀ x, ¬ On p k x → c x = 0) :
      ch (∑ x, c x • cyc x) ∈ Z F (level p k) ∧
        cl (Z F (level p k)) (B F (level (p + 1) k)) (ch (∑ x, c x • cyc x)) =
          ∑ x : {x : Fin 4 // deg x = p}, c x • (if lo x ≤ k ∧ k ≤ hi x then
            cl (Z F (level p k)) (B F (level (p + 1) k)) (ch (cyc x)) else 0) := by
    have h1 : ch (∑ x, c x • cyc x) = ∑ x : {x : Fin 4 // deg x = p}, c x • ch (cyc x) := by
      rw [map_sum, ← sum_subtype (univ.filter fun x => deg x = p) (by simp)
        (fun x => c x • ch (cyc x)), sum_filter_of_ne]
      · exact sum_congr rfl fun x _ => map_smul _ _ _
      · intro x _ h
        by_contra h'
        exact h (by rw [hc x fun h => h' h.1, zero_smul])
    rw [h1]
    obtain ⟨h2, h3⟩ := cl_sum (Z := Z F (level p k)) (B := B F (level (p + 1) k)) univ
      (fun x : {x : Fin 4 // deg x = p} => c x) (fun x => ch (cyc x)) fun x _ h => mem x (by
        by_contra h'
        exact h (hc x fun h => h' h.2.1))
    refine ⟨h2, h3.trans (sum_congr rfl fun x _ => ?_)⟩
    split_ifs with h
    · rfl
    · rw [hc x fun h' => h h'.2, zero_smul, zero_smul]
  refine Adapted.iso_dsum (v := fun x k => if lo x ≤ k ∧ k ≤ hi x then
    cl (Z F (level p k)) (B F (level (p + 1) k)) (ch (cyc x)) else 0) ⟨?_, ?_, ?_, ?_⟩
  · intro x k hx
    exact ite_eq_right hx
  · intro k _ c hc x hx
    let c' (x : Fin 4) : F := if h : On p k x then c ⟨x, h.1⟩ else 0
    have hc' x (h : ¬ On p k x) : c' x = 0 := dite_eq_right h
    obtain ⟨h1, h2⟩ := comb k c' hc'
    have h3 : ∑ x : {x : Fin 4 // deg x = p}, c' x • (if lo x ≤ k ∧ k ≤ hi x then
        cl (Z F (level p k)) (B F (level (p + 1) k)) (ch (cyc x)) else 0) = 0 := by
      refine (sum_congr rfl fun x _ => ?_).trans hc
      split_ifs with h
      · have : c' x = c x := dite_eq_left (⟨x.2, h⟩ : On p k x)
        rw [this]
      · rw [smul_zero, smul_zero]
    rw [h3, cl_eq_zero h1, mem_B] at h2
    obtain ⟨b, hb, e⟩ := h2
    have := cyc_indep p k b hb c' hc' e x
    rwa [show c' x = c x from dite_eq_left (⟨x.2, hx⟩ : On p k x)] at this
  · intro k _ y
    obtain ⟨z, hz, rfl⟩ := exists_cl y
    obtain ⟨z, h1, h2, rfl⟩ := mem_Z.1 hz
    obtain ⟨c, hc, b, hb, e⟩ := cyc_span p k z h1 h2
    obtain ⟨h3, h4⟩ := comb k c hc
    refine ⟨fun x => c x, h4.symm.trans (Eq.symm ?_)⟩
    rw [cl_of hz, cl_of h3]
    refine (Submodule.Quotient.eq _).2 ?_
    change ch z - ch _ ∈ B F _
    rw [← map_sub]
    exact mem_B.2 ⟨b, hb, e⟩
  · intro a _ _ x hx
    have hx' : lo x ≤ (up 7).src a ∧ (up 7).src a ≤ hi x := hx
    have hst : (up 7).src a ≤ (up 7).tgt a := Nat.le_succ a
    have hB := B_mono (K := F) (level_mono (p + 1) hst)
    refine (congrArg (Hqmap (Z_mono (level_mono p hst)) hB) (ite_eq_left hx')).trans
      ((Hqmap_cl _ hB (mem x hx'.1)).trans ?_)
    have hle : lo x ≤ (up 7).tgt a := hx'.1.trans (Nat.le_succ a)
    split_ifs with ht
    · rfl
    · rw [cl_eq_zero (mem x hle), mem_B]
      have := cyc_dies x _ hle fun h => ht ⟨hle, h⟩
      rwa [x.2] at this

/-- There is no homology in larger degrees. -/
theorem no_bars (p : ℕ) (hp : 2 ≤ p) : (homDeg p).IsZero := by
  intro k
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨z, hz, rfl⟩ := exists_cl y
  obtain ⟨z, h1, h2, rfl⟩ := mem_Z.1 hz
  have h3 : ∀ z : Fin 7 → F, (∀ i, z i = 0 ∨ 3 ≤ (σ i).card) → M.mulVec z = 0 → ∀ i, z i = 0 := by
    decide +kernel
  have h4 : z = 0 := funext (h3 z (fun i => (h1 i).imp id fun h => by omega) h2)
  subst h4
  rw [cl_eq_zero hz, map_zero]
  exact Submodule.zero_mem _

/-- Certifies `x.ring.quivers.circle.solution`. The stages `1, …, 7` of the text have the numbers
`0, …, 6`, and the bar `[i, j)` is the interval from `i` to `j - 1`.

The boundary matrix is reduced by two column additions; its last entries are in the rows `2, 3, 6`
of the columns `4, 5, 7`. The homology of the stages is the sum of the bars `[1, ∞)`, `[2, 4)`,
`[3, 5)` in degree `0`, of the bar `[6, 7)` in degree `1`, and `0` in larger degrees. -/
theorem circle :
    (Reach (bdMatrix F σ) R ∧ Reduced R ∧
      ∀ i j, IsLow R i j ↔ (i, j) = (1, 3) ∨ (i, j) = (2, 4) ∨ (i, j) = (5, 6)) ∧
    (homRep F (stage σ) (stage_mono σ)).Iso (dsum fun x : Fin 4 =>
      interval (up 7) (![0, 1, 2, 5] x) (![6, 2, 3, 5] x)) ∧
    (homDeg 0).Iso (dsum fun x : Fin 3 =>
      interval (up 7) (![0, 1, 2] x) (![6, 2, 3] x)) ∧
    (homDeg 1).Iso (interval (up 7) 5 5) ∧ ∀ p, 2 ≤ p → (homDeg p).IsZero := by
  refine ⟨⟨reach, reduced, isLow_iff⟩, total_bars, ?_, ?_, no_bars⟩
  · let f : Fin 3 → {x : Fin 4 // deg x = (0 : Fin 2)} := ![⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    have hf : Function.Bijective f := by decide
    refine (bars_of_degree 0).trans ((dsum_reindex (Equiv.ofBijective f hf) _).trans
      (dsum_congr fun x => ?_))
    fin_cases x <;> exact Iso.refl _
  · let f : Unit → {x : Fin 4 // deg x = (1 : Fin 2)} := fun _ => ⟨3, rfl⟩
    have hf : Function.Bijective f := by decide
    refine (bars_of_degree 1).trans ((dsum_reindex (Equiv.ofBijective f hf) _).trans ?_)
    exact Iso.of_bijective (f := fun i => LinearMap.proj ()) (fun a x => rfl) fun i =>
      ⟨fun x y h => funext fun _ => h, fun y => ⟨fun _ => y, rfl⟩⟩

end Arche.Lessons.Quivers.CircleDegrees
