import Arche.Lessons.Adeles.ProductFormula

/-!
# A number field is a discrete subgroup of its adeles with a compact quotient

A number of the field removes the finitely many denominators of an adele, and an integer then
brings the infinite components into a parallelepiped.
-/

open Set Filter Topology IsDedekindDomain NumberField
open scoped RestrictedProduct NumberField.AdeleRing
open Arche.Lessons.Adeles.Shared Arche.Lessons.Adeles.Completions
open Arche.Lessons.Adeles.ProductFormula
set_option linter.dupNamespace false
noncomputable section
namespace Arche.Lessons.Adeles.Adeles

section General
variable {ι : Type*} {R : ι → Type*} [∀ i, TopologicalSpace (R i)] {A : ∀ i, Set (R i)}

/-- Step 1. An operation that is continuous in each component and keeps the given open sets is
continuous on the restricted product, because it is continuous on each of the open sets where
the components outside of a finite set of indices are integral. -/
theorem continuous_op (hA : ∀ i, IsOpen (A i)) (f : ∀ i, R i → R i → R i)
    (hf : ∀ i, Continuous fun p : R i × R i => f i p.1 p.2)
    (hfA : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, f i x y ∈ A i)
    (F : (Πʳ i, [R i, A i]) → (Πʳ i, [R i, A i]) → Πʳ i, [R i, A i])
    (hF : ∀ x y i, F x y i = f i (x i) (y i)) :
    Continuous fun p : (Πʳ i, [R i, A i]) × (Πʳ i, [R i, A i]) => F p.1 p.2 := by
  classical
  refine continuous_iff_continuousAt.2 fun ⟨a, b⟩ U hU => ?_
  have fa : {i | ¬ a i ∈ A i}.Finite := a.2
  have fb : {i | ¬ b i ∈ A i}.Finite := b.2
  obtain ⟨T, hT, V, hV, -, hbox⟩ :=
    exists_box_of_subset hA (F a b) hU (fa.toFinset ∪ fb.toFinset)
  have ia (i) (hi : i ∉ T) : a i ∈ A i := by
    by_contra h
    exact hi (hT (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 h)))
  have ib (i) (hi : i ∉ T) : b i ∈ A i := by
    by_contra h
    exact hi (hT (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 h)))
  have loc (i) : ∃ X ∈ 𝓝 (a i), ∃ Y ∈ 𝓝 (b i), ∀ x ∈ X, ∀ y ∈ Y, f i x y ∈ V i := by
    have h := (hf i).continuousAt (x := (a i, b i))
    have h2 : (fun p : R i × R i => f i p.1 p.2) ⁻¹' V i ∈ 𝓝 (a i, b i) :=
      h (by simpa only [← hF] using hV i)
    obtain ⟨X, hX, Y, hY, h3⟩ := mem_nhds_prod_iff.1 h2
    exact ⟨X, hX, Y, hY, fun x hx y hy => h3 (mk_mem_prod hx hy)⟩
  choose X hX Y hY hXY using loc
  refine mem_nhds_prod_iff.2 ⟨_, box_mem_nhds hA a T X (fun i _ => hX i) ia,
    _, box_mem_nhds hA b T Y (fun i _ => hY i) ib, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  refine hbox _ (fun i hi => ?_) fun i hi => ?_
  · change F x y i ∈ V i
    rw [hF]; exact hXY i _ (hx.1 i hi) _ (hy.1 i hi)
  · change F x y i ∈ A i
    rw [hF]; exact hfA i _ (hx.2 i hi) _ (hy.2 i hi)

end General

variable {K : Type*} [Field K] [NumberField K]

/-- Step 1. The adele ring is a topological ring. -/
theorem topologicalRing : IsTopologicalRing 𝔸[K] := by
  have c1 : Continuous fun p : 𝔸[K] × 𝔸[K] => p.1.2 := continuous_snd.comp continuous_fst
  have c2 : Continuous fun p : 𝔸[K] × 𝔸[K] => p.2.2 := continuous_snd.comp continuous_snd
  have add2 : Continuous fun p : 𝔸ᶠ[K] × 𝔸ᶠ[K] => p.1 + p.2 := continuous_op (R := fun v : FinPlace K => v.adicCompletion K)
    (A := fun v => (v.adicCompletionIntegers K : Set _)) isOpen_integers (fun _ x y => x + y)
    (fun _ => continuous_add) (fun v x hx y hy => add_mem hx hy)
    (fun x y => ((x : 𝔸ᶠ[K]) + (y : 𝔸ᶠ[K]) : 𝔸ᶠ[K]))
    (fun _ _ _ => rfl)
  have mul2 : Continuous fun p : 𝔸ᶠ[K] × 𝔸ᶠ[K] => p.1 * p.2 := continuous_op (R := fun v : FinPlace K => v.adicCompletion K)
    (A := fun v => (v.adicCompletionIntegers K : Set _)) isOpen_integers (fun _ x y => x * y)
    (fun _ => continuous_mul) (fun v x hx y hy => mul_mem hx hy)
    (fun x y => ((x : 𝔸ᶠ[K]) * (y : 𝔸ᶠ[K]) : 𝔸ᶠ[K]))
    (fun _ _ _ => rfl)
  have add1 : Continuous fun p : 𝔸[K] × 𝔸[K] => (p.1.1 + p.2.1 : K∞) := continuous_pi fun v =>
    ((continuous_inf v).comp continuous_fst).add ((continuous_inf v).comp continuous_snd)
  have mul1 : Continuous fun p : 𝔸[K] × 𝔸[K] => (p.1.1 * p.2.1 : K∞) := continuous_pi fun v =>
    ((continuous_inf v).comp continuous_fst).mul ((continuous_inf v).comp continuous_snd)
  have add3 : Continuous fun p : 𝔸[K] × 𝔸[K] => (p.1.2 + p.2.2 : 𝔸ᶠ[K]) :=
    add2.comp (g := fun p : 𝔸ᶠ[K] × 𝔸ᶠ[K] => p.1 + p.2)
      (f := fun p : 𝔸[K] × 𝔸[K] => (p.1.2, p.2.2)) (c1.prodMk c2)
  have mul3 : Continuous fun p : 𝔸[K] × 𝔸[K] => (p.1.2 * p.2.2 : 𝔸ᶠ[K]) :=
    mul2.comp (g := fun p : 𝔸ᶠ[K] × 𝔸ᶠ[K] => p.1 * p.2)
      (f := fun p : 𝔸[K] × 𝔸[K] => (p.1.2, p.2.2)) (c1.prodMk c2)
  have ca : Continuous fun p : 𝔸[K] × 𝔸[K] => p.1 + p.2 := add1.prodMk add3
  have cm : Continuous fun p : 𝔸[K] × 𝔸[K] => p.1 * p.2 := mul1.prodMk mul3
  have : ContinuousAdd 𝔸[K] := ⟨ca⟩
  have : ContinuousMul 𝔸[K] := ⟨cm⟩
  have : IsTopologicalSemiring 𝔸[K] := { }
  refine { continuous_neg := ?_ }
  have h : Continuous fun x : 𝔸[K] => (-1 : 𝔸[K]) * x :=
    cm.comp (g := fun p : 𝔸[K] × 𝔸[K] => p.1 * p.2) (f := fun x : 𝔸[K] => ((-1 : 𝔸[K]), x))
      (continuous_const.prodMk continuous_id)
  exact h.congr fun x => neg_one_mul x

/-- Step 1. Two different adeles differ in one component, so the adele ring is a Hausdorff
space. -/
theorem hausdorff : T2Space 𝔸[K] := by
  refine T2Space.of_injective_continuous
    (f := fun x : 𝔸[K] => ((fun v => x.1 v : ∀ v : InfinitePlace K, v.Completion),
      (fun v => x.2 v : ∀ v : FinPlace K, v.adicCompletion K))) ?_
    ((continuous_pi continuous_inf).prodMk (continuous_pi continuous_fin))
  intro x y h
  simp only [Prod.mk.injEq] at h
  have h1 : (fun v => x.1 v) = fun v => y.1 v := h.1
  have h2 : (fun v => x.2 v) = fun v => y.2 v := h.2
  exact Prod.ext h1 (DFunLike.coe_injective h2)

/-- Compact sets given by compact sides: arbitrary at the infinite places, and equal to `𝒪_v`
or smaller at almost all finite places. -/
theorem compact_adele_box (D : Set K∞) (hD : IsCompact D)
    (C : ∀ v : FinPlace K, Set (v.adicCompletion K)) (hC : ∀ v, IsCompact (C v))
    (hCA : ∀ᶠ v in cofinite, C v ⊆ (v.adicCompletionIntegers K : Set _)) :
    IsCompact {x : 𝔸[K] | x.1 ∈ D ∧ ∀ v, x.2 v ∈ C v} := by
  have h := hD.prod (compact_box (R := fun v : FinPlace K => v.adicCompletion K)
    (A := fun v => (v.adicCompletionIntegers K : Set _)) C hC hCA)
  exact h

/-- Step 1. Every adele has a compact neighbourhood in the open set `𝔸_S`, a product of finitely
many locally compact spaces and of the compact rings `𝒪_v`. -/
theorem locallyCompact : LocallyCompactSpace 𝔸[K] := by
  classical
  have := hausdorff (K := K)
  have (v : FinPlace K) : LocallyCompactSpace (v.adicCompletion K) := (completions v).2.2.2
  have : WeaklyLocallyCompactSpace 𝔸[K] := ⟨fun x => by
    have fin : {v : FinPlace K | ¬ x.2 v ∈ v.adicCompletionIntegers K}.Finite := x.2.2
    let S := fin.toFinset
    have hS (v) (hv : v ∉ S) : x.2 v ∈ v.adicCompletionIntegers K := by
      by_contra h; exact hv ((Set.Finite.mem_toFinset _).2 h)
    choose N hN hN' using fun v : FinPlace K => exists_compact_mem_nhds (x.2 v)
    choose M hM hM' using fun v : InfinitePlace K => exists_compact_mem_nhds (x.1 v)
    let C (v : FinPlace K) : Set (v.adicCompletion K) :=
      if v ∈ S then N v else v.adicCompletionIntegers K
    have C1 (v) (h : v ∈ S) : C v = N v := ite_eq_left h
    have C2 (v) (h : v ∉ S) : C v = v.adicCompletionIntegers K := ite_eq_right h
    refine ⟨_, compact_adele_box (univ.pi M) (isCompact_univ_pi hM) C (fun v => ?_) ?_, ?_⟩
    · by_cases h : v ∈ S
      · rw [C1 v h]; exact hN v
      · rw [C2 v h]; exact (completions v).2.1
    · refine S.finite_toSet.subset fun v hv => ?_
      by_contra h
      exact hv (C2 v h).subset
    · have h1 : univ.pi M ∈ 𝓝 x.1 := set_pi_mem_nhds finite_univ fun v _ => hM' v
      have h2 := box_mem_nhds (R := fun v : FinPlace K => v.adicCompletion K)
        (A := fun v => (v.adicCompletionIntegers K : Set _)) isOpen_integers x.2 S N
        (fun v _ => hN' v) hS
      refine mem_of_superset (prod_mem_nhds h1 h2) fun y hy => ⟨hy.1, fun v => ?_⟩
      by_cases h : v ∈ S
      · rw [C1 v h]; exact hy.2.1 v h
      · rw [C2 v h]; exact hy.2.2 v h⟩
  infer_instance

/-- Step 2. A principal adele that is smaller than one at the infinite places and integral at
the finite ones is zero, by the product formula. -/
theorem small_eq_zero (x : K) (h1 : ∀ v : InfinitePlace K, ‖(x : v.Completion)‖ < 1)
    (h2 : ∀ v : FinPlace K, ‖(x : v.adicCompletion K)‖ ≤ 1) : x = 0 := by
  by_contra hx
  have p1 : ∏ v : InfinitePlace K, absInf v (x : v.Completion) < 1 := by
    rw [← Finset.prod_const_one (s := (Finset.univ : Finset (InfinitePlace K)))]
    refine Finset.prod_lt_prod_of_nonempty₀ (fun v _ => ?_) (fun v _ => ?_)
      Finset.univ_nonempty
    · rw [absInf_coe]
      exact pow_pos (InfinitePlace.pos_iff.2 hx) _
    · exact pow_lt_one₀ (norm_nonneg _) (h1 v) v.mult_ne_zero
  have p2 : 0 ≤ ∏ᶠ v : FinPlace K, ‖(x : v.adicCompletion K)‖ ∧
      ∏ᶠ v : FinPlace K, ‖(x : v.adicCompletion K)‖ ≤ 1 :=
    finprod_induction (fun t : ℝ => 0 ≤ t ∧ t ≤ 1) ⟨zero_le_one, le_rfl⟩
      (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩)
      fun v => ⟨norm_nonneg _, h2 v⟩
  have p0 : 0 ≤ ∏ v : InfinitePlace K, absInf v (x : v.Completion) :=
    Finset.prod_nonneg fun v _ => pow_nonneg (norm_nonneg _) _
  have := (productFormula hx).2
  nlinarith

/-- Step 2. Every adele has a neighbourhood that contains at most one principal adele. -/
theorem exists_nhds_subsingleton (a : 𝔸[K]) :
    ∃ N ∈ 𝓝 a, ∀ x y : K, algebraMap K 𝔸[K] x ∈ N → algebraMap K 𝔸[K] y ∈ N → x = y := by
  have := topologicalRing (K := K)
  let U : Set 𝔸[K] := {x | (∀ v, ‖x.1 v‖ < 1) ∧ ∀ v, x.2 v ∈ v.adicCompletionIntegers K}
  have hU : IsOpen U := by
    change IsOpen ({x : 𝔸[K] | ∀ v, ‖x.1 v‖ < 1} ∩
      {x : 𝔸[K] | ∀ v, x.2 v ∈ v.adicCompletionIntegers K})
    refine IsOpen.inter ?_ ?_
    · have e : {x : 𝔸[K] | ∀ v, ‖x.1 v‖ < 1} = ⋂ v, {x | ‖x.1 v‖ < 1} := by ext; simp
      rw [e]
      exact isOpen_iInter_of_finite fun v =>
        isOpen_lt (continuous_inf v).norm continuous_const
    · simpa using isOpen_integral_off (K := K) ∅
  have h0 : (0 : 𝔸[K]) ∈ U := by
    refine ⟨fun v => ?_, fun v => zero_mem _⟩
    change ‖(0 : v.Completion)‖ < 1
    simp
  have cs : Continuous fun p : 𝔸[K] × 𝔸[K] => (p.1 - a) - (p.2 - a) := by fun_prop
  have hp := cs.continuousAt (x := (a, a)) (by simpa using hU.mem_nhds h0)
  obtain ⟨V, hV, W, hW, h⟩ := mem_nhds_prod_iff.1 (mem_map.1 hp)
  refine ⟨V ∩ W, inter_mem hV hW, fun x y hx hy => ?_⟩
  have h1 : algebraMap K 𝔸[K] (x - y) ∈ U := by
    have := h (mk_mem_prod hx.1 hy.2)
    rw [mem_preimage, sub_sub_sub_cancel_right] at this
    rwa [map_sub]
  refine sub_eq_zero.1 (small_eq_zero (x - y) (fun v => ?_) fun v => ?_)
  · have := h1.1 v
    rwa [coe_inf] at this
  · exact (mem_integers_iff v _).1 (h1.2 v)

/-- Step 2. The field is closed. -/
theorem isClosed_field : IsClosed (range (algebraMap K 𝔸[K])) := by
  have := hausdorff (K := K)
  refine isClosed_iff_frequently.2 fun a ha => ?_
  obtain ⟨N, hN, h⟩ := exists_nhds_subsingleton a
  by_contra hno
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (ha.and_eventually hN).exists
  have hne : a ≠ algebraMap K 𝔸[K] x := fun e => hno ⟨x, e.symm⟩
  obtain ⟨_, ⟨y, rfl⟩, hy, hy'⟩ :=
    (ha.and_eventually (inter_mem hN (isOpen_ne.mem_nhds hne))).exists
  exact hy' (congrArg _ (h y x hy hx))

/-- Step 2. The field is discrete. -/
theorem discrete_field : DiscreteTopology (range (algebraMap K 𝔸[K])) := by
  refine discreteTopology_subtype_iff'.2 ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨N, hN, h⟩ := exists_nhds_subsingleton (algebraMap K 𝔸[K] x)
  obtain ⟨O, hON, hO, hxO⟩ := mem_nhds_iff.1 hN
  refine ⟨O, hO, Set.ext fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨hy, z, rfl⟩
    exact congrArg _ (h z x (hON hy) (hON hxO))
  · rintro rfl
    exact ⟨hxO, x, rfl⟩

/-- Step 2. A compact set is covered by finitely many of the neighbourhoods. -/
theorem finite_of_compact {C : Set 𝔸[K]} (hC : IsCompact C) :
    {x : K | algebraMap K 𝔸[K] x ∈ C}.Finite := by
  choose N hN h using fun a : 𝔸[K] => exists_nhds_subsingleton a
  obtain ⟨t, -, ht⟩ := hC.elim_nhds_subcover N fun a _ => hN a
  refine (t.finite_toSet.biUnion (t := fun a => {x : K | algebraMap K 𝔸[K] x ∈ N a})
    fun a _ => Set.Subsingleton.finite fun x hx y hy => h a x y hx hy).subset fun x hx => ?_
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (ht hx)
  exact mem_iUnion₂.2 ⟨a, ha, hxa⟩

/-- Step 3, the multiplier. A power of the number `N(P)` is small at `P`. -/
theorem exists_local_multiplier (v : FinPlace K) (x : v.adicCompletion K) :
    ∃ m : ℕ, 0 < m ∧ ‖(((m : K)) : v.adicCompletion K) * x‖ ≤ 1 := by
  let N := Ideal.absNorm v.asIdeal
  have hN : 0 < N := zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)
  have small : ‖((N : K) : v.adicCompletion K)‖ < 1 := by
    have := (FinitePlace.norm_lt_one_iff_mem K v (N : 𝓞 K)).2 (Ideal.absNorm_mem _)
    rwa [show algebraMap (𝓞 K) K (N : 𝓞 K) = (N : K) from map_natCast _ N] at this
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < (‖x‖ + 1)⁻¹ by positivity) small
  refine ⟨N ^ k, pow_pos hN k, ?_⟩
  have e : (((N ^ k : ℕ) : K) : v.adicCompletion K) = ((N : K) : v.adicCompletion K) ^ k := by
    rw [Nat.cast_pow]; exact map_pow (FinitePlace.embedding v) _ _
  rw [e, norm_mul, norm_pow]
  have : (‖x‖ + 1)⁻¹ * (‖x‖ + 1) = 1 := inv_mul_cancel₀ (by positivity)
  rw [← this]
  gcongr
  linarith

/-- The absolute value of a natural number at a finite place is at most one. -/
theorem norm_nat_le_one (v : FinPlace K) (n : ℕ) :
    ‖((n : K) : v.adicCompletion K)‖ ≤ 1 := by
  simpa using norm_int_le_one v (n : 𝓞 K)

/-- Step 3, the multiplier. A positive integer brings all finite components of an adele into the
rings of integers. -/
theorem exists_multiplier (x : 𝔸[K]) :
    ∃ m : ℕ, 0 < m ∧ ∀ v : FinPlace K, ‖((m : K) : v.adicCompletion K) * x.2 v‖ ≤ 1 := by
  classical
  have fin : {v : FinPlace K | ¬ x.2 v ∈ v.adicCompletionIntegers K}.Finite := x.2.2
  choose n hn hn' using fun v : FinPlace K => exists_local_multiplier v (x.2 v)
  let m : ℕ := ∏ v ∈ fin.toFinset, n v
  have hm : 0 < m := Finset.prod_pos fun v _ => hn v
  refine ⟨m, hm, fun v => ?_⟩
  by_cases h : v ∈ fin.toFinset
  · obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem n h
    have e : ((m : K) : v.adicCompletion K) =
        ((r : K) : v.adicCompletion K) * ((n v : K) : v.adicCompletion K) := by
      rw [← HeightOneSpectrum.adicCompletion.coe_mul, show m = n v * r from hr]
      push_cast; rw [mul_comm]
    rw [e, mul_assoc, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_nat_le_one v r)).trans (hn' v)
  · have h1 : x.2 v ∈ v.adicCompletionIntegers K := by
      by_contra h'; exact h ((Set.Finite.mem_toFinset _).2 h')
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_nat_le_one v m)).trans
      ((mem_integers_iff v _).1 h1)

/-- Step 3. A number of the field takes away the denominators of an adele. -/
theorem denominators (x : 𝔸[K]) :
    ∃ y : K, ∀ v : FinPlace K, ‖x.2 v - (y : v.adicCompletion K)‖ ≤ 1 := by
  classical
  obtain ⟨m, hm, hmx⟩ := exists_multiplier x
  have hmO : (m : 𝓞 K) ≠ 0 := by exact_mod_cast hm.ne'
  have normm (v : FinPlace K) : ‖((m : K) : v.adicCompletion K)‖ =
      (q v ^ expo v (m : 𝓞 K))⁻¹ := by simpa using norm_int v hmO
  have mne (v : FinPlace K) : ((m : K) : v.adicCompletion K) ≠ 0 := by
    rw [← norm_pos_iff, normm]
    exact inv_pos.2 (pow_pos (zero_lt_one.trans (one_lt_q v)) _)
  -- the prime ideals that contain `m`, and the remainders there
  let P := (finite_int hmO).toFinset
  choose z hz using fun v : FinPlace K => approx v _ (hmx v) (expo v (m : 𝓞 K))
  obtain ⟨c, hc⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := P)
    (fun v : FinPlace K => v.asIdeal) (fun v => expo v (m : 𝓞 K)) (fun v _ => v.prime)
    (fun v _ w _ hvw h => hvw (HeightOneSpectrum.ext h)) (fun v => z v)
  refine ⟨(c : K) / m, fun v => ?_⟩
  have e : x.2 v - (((c : K) / m : K) : v.adicCompletion K) =
      ((m : K) : v.adicCompletion K)⁻¹ *
        (((m : K) : v.adicCompletion K) * x.2 v - ((c : K) : v.adicCompletion K)) := by
    have : (((c : K) / m : K) : v.adicCompletion K) =
        ((c : K) : v.adicCompletion K) / ((m : K) : v.adicCompletion K) :=
      map_div₀ (FinitePlace.embedding v) _ _
    rw [this, mul_sub, inv_mul_cancel_left₀ (mne v), div_eq_inv_mul]
  have key : ‖((m : K) : v.adicCompletion K) * x.2 v - ((c : K) : v.adicCompletion K)‖ ≤
      ‖((m : K) : v.adicCompletion K)‖ := by
    by_cases hv : v ∈ P
    · have h1 : ‖(((z v - c : 𝓞 K) : K) : v.adicCompletion K)‖ ≤ _ :=
        (norm_le_iff_mem_pow v _ _).2 (by simpa using neg_mem (hc v hv))
      have h2 := norm_add_le_max' v (((m : K) : v.adicCompletion K) * x.2 v -
        ((z v : K) : v.adicCompletion K)) (((z v - c : 𝓞 K) : K) : v.adicCompletion K)
      push_cast at h2 h1
      rw [coe_sub, sub_add_sub_cancel] at h2
      rw [coe_sub] at h1
      rw [normm]
      exact h2.trans (max_le (hz v) h1)
    · have h1 : ‖((m : K) : v.adicCompletion K)‖ = 1 := by
        by_contra h
        exact hv ((Set.Finite.mem_toFinset _).2 (by simpa using h))
      have h2 := norm_add_le_max' v (((m : K) : v.adicCompletion K) * x.2 v)
        (-((c : K) : v.adicCompletion K))
      rw [norm_neg, ← sub_eq_add_neg] at h2
      rw [h1]
      exact h2.trans (max_le (hmx v) (norm_int_le_one v c))
  rw [e, norm_mul, norm_inv]
  have pos : 0 < ‖((m : K) : v.adicCompletion K)‖ := norm_pos_iff.2 (mne v)
  rw [inv_mul_le_iff₀ pos, mul_one]
  exact key

omit [NumberField K] in
/-- Closed balls in the completions at the infinite places are compact, as in `ℝ` and `ℂ`. -/
theorem isCompact_inf_ball (v : InfinitePlace K) (M : ℝ) :
    IsCompact {x : v.Completion | ‖x‖ ≤ M} := by
  have iso := InfinitePlace.Completion.isometry_extensionEmbedding v
  have h := iso.isClosedEmbedding.isCompact_preimage (isCompact_closedBall (0 : ℂ) M)
  have e : InfinitePlace.Completion.extensionEmbedding v ⁻¹' Metric.closedBall 0 M =
      {x : v.Completion | ‖x‖ ≤ M} := by
    ext x
    rw [mem_preimage, mem_closedBall_zero_iff, iso.norm_map_of_map_zero (map_zero _)]
    rfl
  exact e ▸ h

/-- Step 4, the infinite part. A basis of the ring of integers is a basis of `K∞` over the real
numbers. The closed parallelepiped that it spans is compact, and an integer brings every
element of `K∞` into it. -/
theorem exists_infinite_box : ∃ D : Set K∞, IsCompact D ∧
    ∀ x : K∞, ∃ u : 𝓞 K, x - algebraMap K K∞ (u : K) ∈ D := by
  classical
  let b := mixedEmbedding.latticeBasis K
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
  let P : Set (mixedEmbedding.mixedSpace K) :=
    (fun t : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℝ => ∑ i, t i • b i) '' univ.pi fun _ => Icc 0 1
  have hP : IsCompact P := (isCompact_univ_pi fun _ => isCompact_Icc).image (by fun_prop)
  have he : Continuous e := by
    refine (continuous_pi fun v => ?_).prodMk (continuous_pi fun v => ?_)
    · exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal v.2).continuous.comp
        (continuous_apply v.1)
    · exact (InfinitePlace.Completion.isometry_extensionEmbedding v.1).continuous.comp
        (continuous_apply v.1)
  obtain ⟨M, hM⟩ := hP.isBounded.exists_norm_le
  have box : IsCompact {x : K∞ | ∀ v, ‖x v‖ ≤ M} := by
    have h := isCompact_univ_pi fun v : InfinitePlace K => isCompact_inf_ball v M
    rwa [show univ.pi (fun v : InfinitePlace K => {x : v.Completion | ‖x‖ ≤ M}) =
      {x : K∞ | ∀ v, ‖x v‖ ≤ M} from Set.ext fun x => mem_univ_pi] at h
  refine ⟨e ⁻¹' P, box.of_isClosed_subset (hP.isClosed.preimage he) fun x hx v => ?_, fun x => ?_⟩
  · have hxM := hM _ hx
    by_cases r : v.IsReal
    · have h1 : (e x).1 ⟨v, r⟩ = InfinitePlace.Completion.extensionEmbeddingOfIsReal r (x v) := rfl
      have h2 : ‖x v‖ = ‖(e x).1 ⟨v, r⟩‖ := by
        rw [h1]
        exact ((InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal r).norm_map_of_map_zero
          (map_zero _) _).symm
      rw [h2]
      exact ((norm_le_pi_norm (e x).1 _).trans (norm_fst_le (e x))).trans hxM
    · have r' := InfinitePlace.not_isReal_iff_isComplex.1 r
      have h1 : (e x).2 ⟨v, r'⟩ = InfinitePlace.Completion.extensionEmbedding v (x v) := rfl
      have h2 : ‖x v‖ = ‖(e x).2 ⟨v, r'⟩‖ := by
        rw [h1]
        exact ((InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero
          (map_zero _) _).symm
      rw [h2]
      exact ((norm_le_pi_norm (e x).2 _).trans (norm_snd_le (e x))).trans hxM
  · let s := b.repr (e x)
    let u : 𝓞 K := ∑ i, ⌊s i⌋ • RingOfIntegers.basis K i
    refine ⟨u, fun i => Int.fract (s i), fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ?_⟩
    have hu : e (algebraMap K K∞ (u : K)) = ∑ i, (⌊s i⌋ : ℝ) • b i := by
      rw [← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
      change mixedEmbedding K (algebraMap (𝓞 K) K u) = _
      simp only [u, map_sum, map_zsmul, b, mixedEmbedding.latticeBasis_apply, integralBasis_apply,
        Int.cast_smul_eq_zsmul]
    rw [map_sub, hu]
    conv_rhs => rw [← b.sum_repr (e x)]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul]
    rfl

/-- Step 4. There is a compact set `C`, the product of a compact set at the infinite places and
of the rings `𝒪_v`, with `𝔸 = K + C`. -/
theorem exists_compact : ∃ D : Set K∞, IsCompact D ∧
    IsCompact {x : 𝔸[K] | x.1 ∈ D ∧ ∀ v, x.2 v ∈ v.adicCompletionIntegers K} ∧
    ∀ x : 𝔸[K], ∃ y : K, (x - algebraMap K 𝔸[K] y).1 ∈ D ∧
      ∀ v, (x - algebraMap K 𝔸[K] y).2 v ∈ v.adicCompletionIntegers K := by
  obtain ⟨D, hD, h⟩ := exists_infinite_box (K := K)
  refine ⟨D, hD, compact_adele_box D hD (fun v => v.adicCompletionIntegers K)
    (fun v => (completions v).2.1) (Eventually.of_forall fun v => Subset.rfl), fun x => ?_⟩
  obtain ⟨y, hy⟩ := denominators x
  obtain ⟨u, hu⟩ := h (x - algebraMap K 𝔸[K] y).1
  refine ⟨y + u, ?_, fun v => ?_⟩
  · rw [map_add, ← sub_sub]
    exact hu
  · rw [map_add, ← sub_sub]
    exact sub_mem ((mem_integers_iff v _).2 (hy v)) ((mem_integers_iff v _).2 (norm_int_le_one v u))

/-- nt.adeles.adeles.proof. (a) The adele ring is a locally compact topological ring and a
Hausdorff space. (b) The field is discrete and closed in it, and a compact set contains only
finitely many elements of the field. (c) There is a compact set `C` with `𝔸 = K + C`, and the
quotient is compact. -/
theorem adeles :
    (IsTopologicalRing 𝔸[K] ∧ LocallyCompactSpace 𝔸[K] ∧ T2Space 𝔸[K]) ∧
    (DiscreteTopology (AdeleRing.principalSubgroup (𝓞 K) K) ∧
      IsClosed (AdeleRing.principalSubgroup (𝓞 K) K : Set 𝔸[K]) ∧
      ∀ C : Set 𝔸[K], IsCompact C → {x : K | algebraMap K 𝔸[K] x ∈ C}.Finite) ∧
    (∃ C : Set 𝔸[K], IsCompact C ∧ ∀ x, ∃ y : K, ∃ c ∈ C, x = algebraMap K 𝔸[K] y + c) ∧
    CompactSpace (𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) := by
  obtain ⟨D, -, hC, h⟩ := exists_compact (K := K)
  have h' (x : 𝔸[K]) : ∃ y : K, ∃ c ∈ {x : 𝔸[K] | x.1 ∈ D ∧
      ∀ v, x.2 v ∈ v.adicCompletionIntegers K}, x = algebraMap K 𝔸[K] y + c := by
    obtain ⟨y, hy⟩ := h x
    exact ⟨y, _, hy, (add_sub_cancel _ _).symm⟩
  refine ⟨⟨topologicalRing, locallyCompact, hausdorff⟩, ⟨discrete_field, isClosed_field,
    fun C hC => finite_of_compact hC⟩, ⟨_, hC, h'⟩, ⟨?_⟩⟩
  -- The quotient is the image of `C`.
  have im := hC.image (continuous_quotient_mk' (s :=
    QuotientAddGroup.leftRel (AdeleRing.principalSubgroup (𝓞 K) K)))
  convert im
  refine (eq_univ_of_forall fun t => ?_).symm
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  obtain ⟨y, c, hc, rfl⟩ := h' x
  refine ⟨c, hc, ?_⟩
  exact (QuotientAddGroup.eq.2 ⟨y, by rw [neg_add_eq_sub, add_sub_cancel_right]⟩)

end Arche.Lessons.Adeles.Adeles
