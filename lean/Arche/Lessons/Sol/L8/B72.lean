import Mathlib

/-!
Solutions of exercises 09 to 16 on doing linear algebra over `F_p`.
-/

namespace Arche.Lessons.Sol.L8.B72

open Matrix
open scoped MatrixGroups commutatorElement

/-! ### Maximal subgroups and the Frattini subgroup of a finite `p`-group -/

/-- In an abelian group of exponent `p`, a non-trivial element is seen by a character. -/
lemma comm_dual {p : ℕ} [Fact p.Prime] {Q : Type*} [CommGroup Q] (h : ∀ y : Q, y ^ p = 1)
    {x : Q} (hx : x ≠ 1) :
    ∃ χ : Q →* Multiplicative (ZMod p), χ x ≠ 1 ∧ Function.Surjective χ := by
  have hp : ∀ y : Additive Q, p • y = 0 := fun y =>
    Additive.toMul.injective (by rw [toMul_nsmul, h, toMul_zero])
  have : Module (ZMod p) (Additive Q) := AddCommGroup.zmodModule hp
  have hx0 : Additive.ofMul x ≠ 0 := fun e => hx (Additive.ofMul.injective e)
  obtain ⟨f, hf⟩ : ∃ f : Additive Q →ₗ[ZMod p] ZMod p, f (Additive.ofMul x) ≠ 0 := by
    let b := Module.Basis.ofVectorSpace (ZMod p) (Additive Q)
    have : b.repr (Additive.ofMul x) ≠ 0 := fun e => hx0 (b.repr.map_eq_zero_iff.mp e)
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp this
    exact ⟨b.coord i, hi⟩
  refine ⟨AddMonoidHom.toMultiplicativeRight f.toAddMonoidHom,
    fun e => hf (Multiplicative.ofAdd.injective e), fun z => ?_⟩
  have hfs : ∀ c : ZMod p, ∃ y : Additive Q, f y = c := fun c =>
    ⟨(c / f (Additive.ofMul x)) • Additive.ofMul x, by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hf]⟩
  obtain ⟨y, hy⟩ := hfs z.toAdd
  exact ⟨y.toMul, Multiplicative.toAdd.injective hy⟩

/-- An irredundant generating family of a finite abelian group of exponent `p` is a basis. -/
lemma comm_basis {p : ℕ} [Fact p.Prime] {Q : Type*} [CommGroup Q] [Finite Q]
    (h : ∀ y : Q, y ^ p = 1) {ι : Type*} [Finite ι] (v : ι → Q)
    (hgen : Subgroup.closure (Set.range v) = ⊤)
    (hirr : ∀ i, Subgroup.closure (v '' (Set.univ \ {i})) ≠ ⊤) :
    Nat.card Q = p ^ Nat.card ι ∧
      ∀ T : Finset Q, Subgroup.closure (T : Set Q) = ⊤ → Nat.card ι ≤ T.card := by
  have hp : ∀ y : Additive Q, p • y = 0 := fun y =>
    Additive.toMul.injective (by rw [toMul_nsmul, h, toMul_zero])
  have : Module (ZMod p) (Additive Q) := AddCommGroup.zmodModule hp
  have : Finite (Additive Q) := inferInstanceAs (Finite Q)
  have span_top : ∀ T : Set Q, Subgroup.closure T = ⊤ →
      Submodule.span (ZMod p) (Additive.ofMul '' T) = ⊤ := by
    intro T hT
    rw [eq_top_iff]
    intro y _
    have hy : y.toMul ∈ Subgroup.closure T := by rw [hT]; trivial
    have key : ∀ g ∈ Subgroup.closure T,
        Additive.ofMul g ∈ Submodule.span (ZMod p) (Additive.ofMul '' T) := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
      | one => rw [ofMul_one]; exact zero_mem _
      | mul a b _ _ ha hb => rw [ofMul_mul]; exact add_mem ha hb
      | inv a _ ha => rw [ofMul_inv]; exact neg_mem ha
    exact key _ hy
  have hv : Submodule.span (ZMod p) (Set.range fun i => Additive.ofMul (v i)) = ⊤ := by
    have := span_top _ hgen
    rwa [← Set.range_comp] at this
  have hli : LinearIndependent (ZMod p) (fun i => Additive.ofMul (v i)) := by
    rw [linearIndependent_iff_notMem_span]
    intro i hi
    apply hirr i
    have htop : Submodule.span (ZMod p)
        ((fun i => Additive.ofMul (v i)) '' (Set.univ \ {i})) = ⊤ := by
      rw [eq_top_iff, ← hv, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases e : j = i
      · exact e ▸ hi
      · exact Submodule.subset_span ⟨j, ⟨trivial, e⟩, rfl⟩
    rw [eq_top_iff]
    intro g _
    let W : AddSubgroup (Additive Q) :=
      (Subgroup.closure (v '' (Set.univ \ {i}))).toAddSubgroup
    have hle : Submodule.span (ZMod p) ((fun i => Additive.ofMul (v i)) '' (Set.univ \ {i})) ≤
        AddSubgroup.toZModSubmodule p W := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      exact (Subgroup.subset_closure ⟨j, hj, rfl⟩ : v j ∈ Subgroup.closure (v '' (Set.univ \ {i})))
    exact hle (htop ▸ Submodule.mem_top (x := Additive.ofMul g))
  have : Fintype ι := Fintype.ofFinite ι
  let b := Module.Basis.mk hli hv.ge
  have hfr : Module.finrank (ZMod p) (Additive Q) = Nat.card ι := by
    rw [Module.finrank_eq_card_basis b, Nat.card_eq_fintype_card]
  constructor
  · have e := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive Q)
    rw [Nat.card_zmod, hfr] at e
    exact e
  · intro T hT
    classical
    rw [← hfr]
    have hsp : Submodule.span (ZMod p) ((T.image Additive.ofMul : Finset (Additive Q)) :
        Set (Additive Q)) = ⊤ := by
      rw [Finset.coe_image]
      exact span_top (T : Set Q) hT
    have e := finrank_span_finset_le_card (R := ZMod p) (T.image Additive.ofMul)
    rw [Set.finrank, hsp, finrank_top] at e
    exact e.trans Finset.card_image_le

section PGroup

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

lemma coatom_normal_index (hG : IsPGroup p G) {M : Subgroup G} (hM : IsCoatom M) :
    M.Normal ∧ M.index = p := by
  have : Group.IsNilpotent G := hG.isNilpotent
  have hn : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hM
  refine ⟨hn, ?_⟩
  have hQ : IsPGroup p (G ⧸ M) := hG.to_quotient M
  have : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.mpr hM.1
  obtain ⟨n, hn0, hc⟩ := hQ.nontrivial_iff_card.mp this
  have hd : p ∣ Nat.card (G ⧸ M) := hc ▸ dvd_pow_self p hn0.ne'
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
  have hlt : M < (Subgroup.zpowers x).comap (QuotientGroup.mk' M) := by
    refine lt_of_le_of_ne ?_ ?_
    · intro m hm
      have : (QuotientGroup.mk' M) m = 1 := (QuotientGroup.eq_one_iff m).mpr hm
      rw [Subgroup.mem_comap, this]
      exact one_mem _
    · intro h
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M x
      have : g ∈ M := by
        rw [h, Subgroup.mem_comap]
        exact Subgroup.mem_zpowers _
      have h1 : (QuotientGroup.mk' M) g = 1 := (QuotientGroup.eq_one_iff g).mpr this
      rw [h1, orderOf_one] at hx
      exact (Fact.out : p.Prime).one_lt.ne hx
  have htop := hM.2 _ hlt
  have hz : Subgroup.zpowers x = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M y
    have : g ∈ (Subgroup.zpowers x).comap (QuotientGroup.mk' M) := by
      rw [htop]; trivial
    exact this
  rw [Subgroup.index_eq_card, ← Subgroup.card_top (G := G ⧸ M), ← hz, Nat.card_zpowers, hx]

variable (p) in
/-- `G' G^p`. -/
def powComm (G : Type*) [Group G] : Subgroup G :=
  commutator G ⊔ Subgroup.closure (Set.range fun x : G => x ^ p)

lemma frattini_eq_powComm (hG : IsPGroup p G) : frattini G = powComm p G := by
  apply le_antisymm
  · have hcomm : commutator G ≤ powComm p G := le_sup_left
    have : (powComm p G).Normal := by
      refine ⟨fun n hn g => ?_⟩
      have h1 : ⁅g, n⁆ ∈ powComm p G :=
        hcomm (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top n))
      have h2 : g * n * g⁻¹ = ⁅g, n⁆ * n := by rw [commutatorElement_def]; group
      rw [h2]; exact mul_mem h1 hn
    intro x hx
    by_contra hxN
    letI : CommGroup (G ⧸ powComm p G) :=
      { (inferInstance : Group (G ⧸ powComm p G)) with
        mul_comm := (Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hcomm).is_comm.comm }
    have hp : ∀ y : G ⧸ powComm p G, y ^ p = 1 := by
      intro y
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (powComm p G) y
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr
        (Subgroup.mem_sup_right (Subgroup.subset_closure ⟨g, rfl⟩))
    have hx0 : QuotientGroup.mk' (powComm p G) x ≠ 1 :=
      fun e => hxN ((QuotientGroup.eq_one_iff x).mp e)
    obtain ⟨f, hf, hfs⟩ := comm_dual hp hx0
    let χ : G →* Multiplicative (ZMod p) := f.comp (QuotientGroup.mk' (powComm p G))
    have hsurj : Function.Surjective χ := hfs.comp (QuotientGroup.mk'_surjective _)
    have hidx : χ.ker.index = p := by
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top]
      exact Nat.card_zmod p
    have hco : IsCoatom χ.ker :=
      Subgroup.isCoatom_of_index_prime (by rw [hidx]; exact Fact.out)
    exact hf (frattini_le_coatom hco hx)
  · refine le_iInf₂ fun M hM => ?_
    obtain ⟨hn, hi⟩ := coatom_normal_index hG hM
    have hc : Nat.card (G ⧸ M) = p := by rw [← Subgroup.index_eq_card, hi]
    have : IsCyclic (G ⧸ M) := isCyclic_of_prime_card hc
    refine sup_le ?_ ?_
    · letI := IsCyclic.commGroup (α := G ⧸ M)
      exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mp ⟨⟨mul_comm⟩⟩
    · rw [Subgroup.closure_le]
      rintro _ ⟨g, rfl⟩
      apply (QuotientGroup.eq_one_iff _).mp
      rw [QuotientGroup.mk_pow, ← hc]
      exact pow_card_eq_one'

/-- An irredundant generating set of a finite `p`-group maps to a basis of `G/Φ(G)`. -/
lemma irredundant_card (hG : IsPGroup p G) {S : Set G} (hS : Subgroup.closure S = ⊤)
    (hirr : ∀ s ∈ S, Subgroup.closure (S \ {s}) ≠ ⊤) :
    Nat.card (G ⧸ frattini G) = p ^ S.ncard ∧ Group.rank G = S.ncard := by
  have hΦ := frattini_eq_powComm (p := p) hG
  have hcomm : commutator G ≤ frattini G := hΦ ▸ le_sup_left
  letI : CommGroup (G ⧸ frattini G) :=
    { (inferInstance : Group (G ⧸ frattini G)) with
      mul_comm := (Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hcomm).is_comm.comm }
  set q := QuotientGroup.mk' (frattini G) with hq
  have hp : ∀ y : G ⧸ frattini G, y ^ p = 1 := by
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (frattini G) y
    rw [← map_pow]
    refine (QuotientGroup.eq_one_iff _).mpr ?_
    rw [hΦ]
    exact Subgroup.mem_sup_right (Subgroup.subset_closure ⟨g, rfl⟩)
  have hqs : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hgen : Subgroup.closure (Set.range fun s : S => q s) = ⊤ := by
    have : (Set.range fun s : S => q s) = q '' S := by
      rw [Set.image_eq_range]
    rw [this, ← MonoidHom.map_closure, hS]
    exact Subgroup.map_top_of_surjective q hqs
  have hind : ∀ i : S, Subgroup.closure ((fun s : S => q s) '' (Set.univ \ {i})) ≠ ⊤ := by
    intro i htop
    apply hirr i.1 i.2
    apply frattini_nongenerating
    have h1 : (Subgroup.closure (S \ {i.1})).map q = ⊤ := by
      rw [eq_top_iff, ← htop, MonoidHom.map_closure]
      apply Subgroup.closure_mono
      rintro _ ⟨j, ⟨_, hj⟩, rfl⟩
      exact ⟨j.1, ⟨j.2, fun e => hj (Subtype.ext e)⟩, rfl⟩
    have h2 := congrArg (Subgroup.comap q) h1
    rwa [Subgroup.comap_map_eq, Subgroup.comap_top, hq, QuotientGroup.ker_mk'] at h2
  obtain ⟨hcard, hmin⟩ := comm_basis hp _ hgen hind
  rw [Nat.card_coe_set_eq] at hcard hmin
  refine ⟨hcard, ?_⟩
  have : Fintype G := Fintype.ofFinite G
  classical
  apply le_antisymm
  · have h1 : Subgroup.closure (S.toFinite.toFinset : Set G) = ⊤ := by simpa using hS
    rw [Set.ncard_eq_toFinset_card S]
    exact Group.rank_le h1
  · obtain ⟨T, hT, hTc⟩ := Group.rank_spec G
    rw [← hT]
    refine (hmin (T.image q) ?_).trans Finset.card_image_le
    rw [Finset.coe_image, ← MonoidHom.map_closure, hTc]
    exact Subgroup.map_top_of_surjective q hqs

end PGroup

/-! ### 09: the automorphisms of `(F_4, +)` -/

/-- `x.tech.do-linear-algebra-over-fp.09.solution` -/
theorem f4_automorphisms :
    Nat.card (GaloisField 2 2) = 4 ∧
    ∀ (K : Type) [Field K] [Finite K], Nat.card K = 4 →
      -- steps 1 and 2
      (∀ x : K, x + x = (1 + 1) * x ∧ x + x = 0) ∧ (∀ x y : K, x + y = y + x) ∧
      -- step 3
      Module.finrank K K = 1 ∧
      -- step 5
      (∀ f : K →ₗ[K] K, ∃! c : K, ∀ x, f x = c * x) ∧
      (∀ c : K, Function.Bijective (fun x => c * x) ↔ c ≠ 0) ∧ Nat.card {c : K // c ≠ 0} = 3 ∧
      -- additive maps are linear over the prime field
      (∀ (f : K →+ K) (x : K), f (0 * x) = 0 * f x ∧ f (1 * x) = 1 * f x) ∧
      -- step 4 is false
      (∃ ω : K, ω ^ 2 = ω + 1 ∧ (∀ x : K, x = 0 ∨ x = 1 ∨ x = ω ∨ x = ω + 1) ∧
        (∃ f : K ≃+ K, (∀ x, f x = x ^ 2) ∧ f 0 = 0 ∧ f 1 = 1 ∧ f ω = ω ^ 2 ∧ f (ω ^ 2) = ω ∧
          f ω ≠ ω ∧ ¬ ∃ c : K, ∀ x, f x = c * x) ∧
        (∀ [Algebra (ZMod 2) K], Module.finrank (ZMod 2) K = 2 ∧
          Function.Bijective (fun c : ZMod 2 × ZMod 2 => c.1 • (1 : K) + c.2 • ω))) ∧
      -- the right number
      Nat.card (K ≃+ K) = 6 ∧ Nat.card (GL (Fin 2) (ZMod 2)) = 6 ∧ (4 - 1) * (4 - 2) = 6 ∧
      (∀ σ : Equiv.Perm K, σ 0 = 0 → ∃ f : K ≃+ K, ∀ x, f x = σ x) ∧
      (∀ c : K, c ≠ 0 → ∃ f : K ≃+ K, ∀ x, f x = c * x) := by
  refine ⟨by rw [GaloisField.card 2 2 (by norm_num)]; norm_num, ?_⟩
  intro K _ _ hK
  have : Fintype K := Fintype.ofFinite K
  have h2 : (2 : K) = 0 := by
    have h4 : ((Nat.card K : ℕ) : K) = 0 := by
      rw [Nat.card_eq_fintype_card]; exact Nat.cast_card_eq_zero K
    rw [hK] at h4
    have : (2 : K) * 2 = 0 := by
      rw [← h4]; norm_num
    exact mul_self_eq_zero.mp this
  have hxx : ∀ x : K, x + x = 0 := fun x => by rw [← two_mul, h2, zero_mul]
  have hnz : Nat.card {c : K // c ≠ 0} = 3 := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, hK]
  have third : ∀ x y z : K, x ≠ 0 → y ≠ 0 → x ≠ y → z ≠ 0 → z ≠ x → z ≠ y → z = x + y := by
    intro x y z hx hy hxy hz hzx hzy
    classical
    have hs0 : x + y ≠ 0 := fun h => hxy (by
      have := congrArg (· + y) h
      simpa [add_assoc, hxx] using this)
    have hsx : x + y ≠ x := fun h => hy (add_left_cancel (a := x) (by simpa using h))
    have hsy : x + y ≠ y := fun h => hx (add_right_cancel (b := y) (by simpa using h))
    have hU : ({0, x, y, x + y} : Finset K) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [← Nat.card_eq_fintype_card, hK, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_pair hsy.symm]
      · simp [hxy, hsx.symm]
      · simp [hx.symm, hy.symm, hs0.symm]
    have : z ∈ ({0, x, y, x + y} : Finset K) := hU ▸ Finset.mem_univ z
    simpa [hz, hzx, hzy] using this
  have perm : ∀ σ : Equiv.Perm K, σ 0 = 0 → ∃ f : K ≃+ K, ∀ x, f x = σ x := by
    intro σ h0
    have hne : ∀ x : K, x ≠ 0 → σ x ≠ 0 := fun x hx h => hx (σ.injective (h.trans h0.symm))
    refine ⟨{ σ with map_add' := fun x y => ?_ }, fun _ => rfl⟩
    show σ (x + y) = σ x + σ y
    by_cases hx : x = 0
    · simp [hx, h0]
    by_cases hy : y = 0
    · simp [hy, h0]
    by_cases hxy : x = y
    · rw [hxy, hxx, h0, hxx]
    have hs0 : x + y ≠ 0 := fun h => hxy (by
      have := congrArg (· + y) h
      simpa [add_assoc, hxx] using this)
    have hsx : x + y ≠ x := fun h => hy (add_left_cancel (a := x) (by simpa using h))
    have hsy : x + y ≠ y := fun h => hx (add_right_cancel (b := y) (by simpa using h))
    exact third _ _ _ (hne x hx) (hne y hy) (fun h => hxy (σ.injective h)) (hne _ hs0)
      (fun h => hsx (σ.injective h)) (fun h => hsy (σ.injective h))
  have hcard : Nat.card (K ≃+ K) = 6 := by
    classical
    let e1 : (K ≃+ K) ≃ {σ : Equiv.Perm K // ∀ a, ¬ a ≠ 0 → σ a = a} :=
      Equiv.ofBijective (fun f => ⟨f.toEquiv, fun a ha => by
        rw [not_not] at ha; subst ha; exact map_zero f⟩) (by
        constructor
        · intro f g h
          exact AddEquiv.ext fun x => Equiv.congr_fun (congrArg Subtype.val h) x
        · rintro ⟨σ, hσ⟩
          obtain ⟨f, hf⟩ := perm σ (hσ 0 (by simp))
          exact ⟨f, Subtype.ext (Equiv.ext hf)⟩)
    rw [Nat.card_congr (e1.trans (Equiv.Perm.subtypeEquivSubtypePerm (fun a : K => a ≠ 0)).symm),
      Nat.card_perm, hnz]
    rfl
  -- ω
  have hex : ∃ ω : K, ω ≠ 0 ∧ ω ≠ 1 := by
    by_contra h
    push Not at h
    have : Nat.card K ≤ Nat.card Bool :=
      Nat.card_le_card_of_injective (fun x : K => open Classical in decide (x = 0)) (by
        intro a b hab
        by_cases ha : a = 0
        · by_cases hb : b = 0
          · rw [ha, hb]
          · simp [ha, hb] at hab
        · by_cases hb : b = 0
          · simp [ha, hb] at hab
          · rw [h a ha, h b hb])
    rw [hK] at this
    simp at this
  obtain ⟨ω, hω0, hω1⟩ := hex
  have h3 : ω ^ 3 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one ω hω0
    rwa [← Nat.card_eq_fintype_card, hK] at this
  have hω : ω ^ 2 = ω + 1 := by
    have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination h3
    have h := (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hω1)
    linear_combination h - (ω + 1) * h2
  have h10 : (1 : K) ≠ ω := Ne.symm hω1
  have hall : ∀ x : K, x = 0 ∨ x = 1 ∨ x = ω ∨ x = ω + 1 := by
    intro x
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    by_cases hx1 : x = 1
    · exact Or.inr (Or.inl hx1)
    by_cases hxw : x = ω
    · exact Or.inr (Or.inr (Or.inl hxw))
    refine Or.inr (Or.inr (Or.inr ?_))
    rw [add_comm]
    exact third 1 ω x one_ne_zero hω0 h10 hx0 hx1 hxw
  have hsq : ω ^ 2 ≠ ω := by
    intro h
    rw [hω] at h
    exact one_ne_zero (α := K) (by linear_combination h)
  refine ⟨fun x => ⟨by ring, hxx x⟩, fun x y => add_comm x y, Module.finrank_self K, ?_, ?_, hnz,
    fun f x => by simp, ⟨ω, hω, hall, ?_, ?_⟩, hcard, ?_, rfl, perm, ?_⟩
  · intro f
    refine ⟨f 1, fun x => ?_, fun c hc => by rw [hc 1, mul_one]⟩
    have := f.map_smul x 1
    rw [smul_eq_mul, mul_one, smul_eq_mul] at this
    rw [this, mul_comm]
  · intro c
    constructor
    · rintro h rfl
      obtain ⟨x, hx⟩ := h.2 1
      simp at hx
    · intro hc
      exact (Equiv.mulLeft₀ c hc).bijective
  · have hadd : ∀ x y : K, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
      linear_combination (x * y) * h2
    have hinj : Function.Injective (fun x : K => x ^ 2) := by
      intro a b hab
      have : (a - b) * (a - b) = 0 := by
        have hab' : a ^ 2 = b ^ 2 := hab
        linear_combination hab' + (b ^ 2 - a * b) * h2
      exact sub_eq_zero.mp (mul_self_eq_zero.mp this)
    let f : K ≃+ K :=
      { Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj) with map_add' := hadd }
    have hf : ∀ x, f x = x ^ 2 := fun _ => rfl
    refine ⟨f, hf, by rw [hf]; ring, by rw [hf]; ring, hf ω, ?_, by rw [hf]; exact hsq, ?_⟩
    · rw [hf, ← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, h3, one_mul]
    · rintro ⟨c, hc⟩
      have h1 : c = 1 := by
        have := hc 1
        rw [hf, mul_one, one_pow] at this
        exact this.symm
      have := hc ω
      rw [hf, h1, one_mul] at this
      exact hsq this
  · intro _
    have hinj : Function.Injective (fun c : ZMod 2 × ZMod 2 => c.1 • (1 : K) + c.2 • ω) := by
      have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rintro ⟨a, b⟩ ⟨c, d⟩ h
      have hw1 : ω + 1 ≠ 0 := fun h => hω1 (by linear_combination h - h2)
      have hw2 : ω + 1 ≠ 1 := fun h => hω0 (by linear_combination h)
      have hw3 : ω + 1 ≠ ω := fun h => one_ne_zero (α := K) (by linear_combination h)
      rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;>
        rcases h01 c with rfl | rfl <;> rcases h01 d with rfl | rfl <;>
        simp only [zero_smul, one_smul, add_zero, zero_add] at h <;>
        first
          | rfl
          | exact absurd h (by
              first
                | exact hω0 | exact hω0.symm | exact hω1 | exact hω1.symm
                | exact one_ne_zero | exact zero_ne_one | exact hw1 | exact hw1.symm
                | exact hw2 | exact hw2.symm | exact hw3 | exact hw3.symm
                | (rw [add_comm]; first | exact hw1 | exact hw2 | exact hw3)
                | (rw [add_comm 1 ω]; first | exact hw1.symm | exact hw2.symm | exact hw3.symm))
    have hbij : Function.Bijective (fun c : ZMod 2 × ZMod 2 => c.1 • (1 : K) + c.2 • ω) := by
      refine (Nat.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
      rw [Nat.card_prod, Nat.card_zmod, hK]
    refine ⟨?_, hbij⟩
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K)
    rw [Nat.card_zmod, hK] at h
    exact Nat.pow_right_injective (le_refl 2) (show 2 ^ Module.finrank (ZMod 2) K = 2 ^ 2 by
      rw [← h])
  · rw [Matrix.card_GL_field]
    simp [Fin.prod_univ_two]
  · intro c hc
    exact ⟨{ Equiv.mulLeft₀ c hc with map_add' := mul_add c }, fun _ => rfl⟩

/-! ### 11: surjections `C_3^3 → C_3^2` -/

lemma surj_iff_rows {n : ℕ} (M : Matrix (Fin 2) (Fin n) (ZMod 3)) :
    Function.Surjective M.mulVecLin ↔ LinearIndependent (ZMod 3) M.row := by
  have hr : Function.Surjective M.mulVecLin ↔ M.rank = 2 := by
    rw [← LinearMap.range_eq_top, ← Matrix.finrank_range_mulVecLin]
    constructor
    · intro h; rw [h, finrank_top, Module.finrank_fin_fun]
    · intro h
      exact Submodule.eq_top_of_finrank_eq (by rw [h, Module.finrank_fin_fun])
  rw [hr, linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
    Matrix.finrank_span_range_row]
  exact eq_comm

abbrev Surj (n : ℕ) := {f : (Fin n → ZMod 3) →+ (Fin 2 → ZMod 3) // Function.Surjective f}

lemma card_surj (n : ℕ) (hn : 2 ≤ n) : Nat.card (Surj n) = (3 ^ n - 1) * (3 ^ n - 3) := by
  let e : ((Fin n → ZMod 3) →+ (Fin 2 → ZMod 3)) ≃ Matrix (Fin 2) (Fin n) (ZMod 3) :=
    { toFun := fun f => LinearMap.toMatrix' (f.toZModLinearMap 3)
      invFun := fun M => M.mulVecLin.toAddMonoidHom
      left_inv := fun f => by
        refine DFunLike.ext _ _ fun x => ?_
        show (LinearMap.toMatrix' (f.toZModLinearMap 3)) *ᵥ x = f x
        rw [LinearMap.toMatrix'_mulVec]; rfl
      right_inv := fun M => by
        have : (M.mulVecLin.toAddMonoidHom).toZModLinearMap 3 = Matrix.toLin' M :=
          LinearMap.ext fun x => rfl
        show LinearMap.toMatrix' _ = M
        rw [this]; exact LinearMap.toMatrix'.apply_symm_apply M }
  have h1 : Surj n ≃ {M : Matrix (Fin 2) (Fin n) (ZMod 3) // LinearIndependent (ZMod 3) M.row} :=
    e.subtypeEquiv fun f => by
      rw [← surj_iff_rows]
      have : ∀ x, (e f).mulVecLin x = f x := fun x => by
        show (LinearMap.toMatrix' (f.toZModLinearMap 3)) *ᵥ x = f x
        rw [LinearMap.toMatrix'_mulVec]; rfl
      rw [show ⇑(e f).mulVecLin = ⇑f from funext this]
  have h2 : Nat.card {M : Matrix (Fin 2) (Fin n) (ZMod 3) // LinearIndependent (ZMod 3) M.row} =
      Nat.card {s : Fin 2 → (Fin n → ZMod 3) // LinearIndependent (ZMod 3) s} :=
    Nat.card_congr (Equiv.refl _)
  rw [Nat.card_congr h1, h2, card_linearIndependent (by rwa [Module.finrank_fin_fun])]
  simp [Fin.prod_univ_two]

lemma ker_card (f : Surj 3) : Nat.card f.1.ker = 3 := by
  have h := f.1.ker.card_mul_index
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr f.2, AddSubgroup.card_top] at h
  simp only [Nat.card_fun, Nat.card_zmod, Nat.card_fin] at h
  omega

lemma fibre_card (W : AddSubgroup (Fin 3 → ZMod 3)) (hW : Nat.card W = 3) :
    Nat.card {f : Surj 3 // f.1.ker = W} = 48 := by
  let S := AddSubgroup.toZModSubmodule 3 W
  have hS : Module.finrank (ZMod 3) S = 1 := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := S)
    rw [Nat.card_zmod, show Nat.card S = 3 from hW] at h
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) (show 3 ^ Module.finrank (ZMod 3) S = 3 ^ 1 by
      rw [← h])
  have hQ : Module.finrank (ZMod 3) ((Fin 3 → ZMod 3) ⧸ S) =
      Module.finrank (ZMod 3) (Fin 2 → ZMod 3) := by
    have h := S.finrank_quotient_add_finrank
    rw [Module.finrank_fin_fun, hS] at h
    rw [Module.finrank_fin_fun]; omega
  let j := LinearEquiv.ofFinrankEq _ _ hQ
  let f0 : (Fin 3 → ZMod 3) →+ (Fin 2 → ZMod 3) := (j.toLinearMap.comp S.mkQ).toAddMonoidHom
  have hf0 : Function.Surjective f0 := j.surjective.comp S.mkQ_surjective
  have hk0 : f0.ker = W := by
    ext x
    show j (S.mkQ x) = 0 ↔ x ∈ W
    rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  -- composing with `f0`
  have key : ∀ g : Surj 2, (g.1.comp f0).ker = W := by
    intro g
    have hg : Function.Injective g.1 := Finite.injective_iff_surjective.mpr g.2
    ext x
    rw [← hk0, AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply,
      map_eq_zero_iff g.1 hg]
  let Φ : Surj 2 → {f : Surj 3 // f.1.ker = W} :=
    fun g => ⟨⟨g.1.comp f0, g.2.comp hf0⟩, key g⟩
  have hΦ : Function.Bijective Φ := by
    constructor
    · intro g h e
      have e' : g.1.comp f0 = h.1.comp f0 := congrArg (fun z => z.1.1) e
      exact Subtype.ext ((AddMonoidHom.cancel_right hf0).mp e')
    · rintro ⟨f, hf⟩
      let g : (Fin 2 → ZMod 3) →+ (Fin 2 → ZMod 3) :=
        f0.liftOfSurjective hf0 ⟨f.1, by rw [hk0, hf]⟩
      have hg : g.comp f0 = f.1 := f0.liftOfRightInverse_comp _ _ _
      have hs : Function.Surjective g := by
        intro y
        obtain ⟨x, hx⟩ := f.2 y
        exact ⟨f0 x, by rw [← AddMonoidHom.comp_apply, hg, hx]⟩
      exact ⟨⟨g, hs⟩, Subtype.ext (Subtype.ext hg)⟩
  rw [← Nat.card_congr (Equiv.ofBijective Φ hΦ), card_surj 2 le_rfl]
  norm_num

/-- `x.tech.do-linear-algebra-over-fp.11.solution` -/
theorem surjections_count :
    Nat.card (Surj 3) = 624 ∧ (26 : ℕ) * 24 = 624 ∧
    Nat.card (Set.range fun f : Surj 3 => f.1.ker) = 13 ∧
    (∀ f : Surj 3, Nat.card f.1.ker = 3) ∧
    (∀ f f' : Surj 3, f.1.ker = f'.1.ker →
      ∃! g : (Fin 2 → ZMod 3) ≃+ (Fin 2 → ZMod 3), ∀ x, f'.1 x = g (f.1 x)) ∧
    Nat.card (GL (Fin 2) (ZMod 3)) = 48 ∧
    (∀ W : AddSubgroup (Fin 3 → ZMod 3), Nat.card W = 3 → Nat.card {f : Surj 3 // f.1.ker = W} = 48) ∧
    Set.range (fun f : Surj 3 => f.1.ker) = {W : AddSubgroup (Fin 3 → ZMod 3) | Nat.card W = 3} := by
  have h624 : Nat.card (Surj 3) = 624 := by rw [card_surj 3 (by norm_num)]; norm_num
  have hrange : Set.range (fun f : Surj 3 => f.1.ker) = {W : AddSubgroup (Fin 3 → ZMod 3) | Nat.card W = 3} := by
    ext W
    constructor
    · rintro ⟨f, rfl⟩; exact ker_card f
    · intro hW
      have h := fibre_card W hW
      have : Nonempty {f : Surj 3 // f.1.ker = W} :=
        (Nat.card_pos_iff.mp (by rw [h]; norm_num)).1
      obtain ⟨f, hf⟩ := this
      exact ⟨f, hf⟩
  have h13 : Nat.card (Set.range fun f : Surj 3 => f.1.ker) = 13 := by
    let T := Set.range fun f : Surj 3 => f.1.ker
    have : Fintype T := Fintype.ofFinite T
    let k : Surj 3 → T := fun f => ⟨f.1.ker, f, rfl⟩
    have : Finite ((Fin 3 → ZMod 3) →+ (Fin 2 → ZMod 3)) :=
      Finite.of_injective (fun f => (f : (Fin 3 → ZMod 3) → (Fin 2 → ZMod 3))) DFunLike.coe_injective
    have h := Nat.card_congr (Equiv.sigmaFiberEquiv k)
    rw [Nat.card_sigma, h624] at h
    have h48 : ∀ t : T, Nat.card {f // k f = t} = 48 := by
      intro t
      have ht : Nat.card t.1 = 3 := hrange.subset t.2
      rw [← fibre_card t.1 ht]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun f => Subtype.ext_iff)
    rw [Finset.sum_congr rfl (fun t _ => h48 t), Finset.sum_const, Finset.card_univ,
      smul_eq_mul, ← Nat.card_eq_fintype_card] at h
    show Nat.card T = 13
    omega
  refine ⟨h624, rfl, h13, ker_card, ?_, ?_, fibre_card, hrange⟩
  · intro f f' h
    let g : (Fin 2 → ZMod 3) →+ (Fin 2 → ZMod 3) := f.1.liftOfSurjective f.2 ⟨f'.1, h.le⟩
    have hg : g.comp f.1 = f'.1 := f.1.liftOfRightInverse_comp _ _ _
    have hs : Function.Surjective g := by
      intro y
      obtain ⟨x, hx⟩ := f'.2 y
      exact ⟨f.1 x, by rw [← AddMonoidHom.comp_apply, hg, hx]⟩
    refine ⟨AddEquiv.ofBijective g (Finite.surjective_iff_bijective.mp hs), fun x => ?_, ?_⟩
    · rw [← hg]; rfl
    · intro g' hg'
      ext1 y
      obtain ⟨x, rfl⟩ := f.2 y
      rw [← hg' x, ← hg]; rfl
  · rw [Matrix.card_GL_field]
    simp [Fin.prod_univ_two]

/-! ### 12: a cyclic quotient by a subgroup of the Frattini subgroup -/

/-- `x.tech.do-linear-algebra-over-fp.12.solution` -/
theorem cyclic_mod_frattini :
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal], N ≤ frattini G →
      IsCyclic (G ⧸ N) → IsCyclic G) ∧
    -- the remark on `S_3`
    (∀ H : Subgroup (Equiv.Perm (Fin 3)), Nat.card H = 2 ∨ Nat.card H = 3 → IsCoatom H) ∧
    (∃ H K : Subgroup (Equiv.Perm (Fin 3)), Nat.card H = 2 ∧ Nat.card K = 3 ∧ H ⊓ K = ⊥) ∧
    frattini (Equiv.Perm (Fin 3)) = ⊥ ∧
    (¬ ∀ a b : Equiv.Perm (Fin 3), a * b = b * a) ∧
    (commutator (Equiv.Perm (Fin 3)) ⊔
      Subgroup.closure (Set.range fun x : Equiv.Perm (Fin 3) => x ^ 2)).index = 2 ∧
    commutator (Equiv.Perm (Fin 3)) ⊔
      Subgroup.closure (Set.range fun x : Equiv.Perm (Fin 3) => x ^ 3) = ⊤ ∧
    ¬ IsCyclic (Equiv.Perm (Fin 3)) := by
  have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have nc : ¬ ∀ a b : Equiv.Perm (Fin 3), a * b = b * a := by decide
  have co : ∀ H : Subgroup (Equiv.Perm (Fin 3)), Nat.card H = 2 ∨ Nat.card H = 3 → IsCoatom H := by
    intro H hH
    constructor
    · intro h
      rw [h, Subgroup.card_top, h6] at hH
      omega
    · intro K hK
      have h1 : Nat.card H ∣ Nat.card K := Subgroup.card_dvd_of_le hK.le
      have h2 : Nat.card K ∣ 6 := h6 ▸ Subgroup.card_subgroup_dvd_card K
      have h3 : Nat.card H ≠ Nat.card K := fun h =>
        hK.ne (Subgroup.eq_of_le_of_card_ge hK.le h.ge)
      have h4 : Nat.card K ≤ 6 := Nat.le_of_dvd (by norm_num) h2
      have h5 : Nat.card K = 6 := by
        have h0 : 0 < Nat.card K := Nat.card_pos
        interval_cases hk : Nat.card K <;> rcases hH with hH | hH <;> rw [hH] at h1 h3 <;> omega
      exact Subgroup.eq_top_of_card_eq K (by rw [h5, h6])
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hs : Nat.card (Subgroup.zpowers s) = 2 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)
  have hc : Nat.card (Subgroup.zpowers c) = 3 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)
  have hinf : Subgroup.zpowers s ⊓ Subgroup.zpowers c = ⊥ := by
    apply Subgroup.eq_bot_of_card_eq
    have h1 := Subgroup.card_dvd_of_le
      (inf_le_left : Subgroup.zpowers s ⊓ Subgroup.zpowers c ≤ Subgroup.zpowers s)
    have h2 := Subgroup.card_dvd_of_le
      (inf_le_right : Subgroup.zpowers s ⊓ Subgroup.zpowers c ≤ Subgroup.zpowers c)
    rw [hs] at h1
    rw [hc] at h2
    exact Nat.dvd_one.mp (Nat.dvd_gcd h1 h2)
  have hfr : frattini (Equiv.Perm (Fin 3)) = ⊥ := by
    rw [← le_bot_iff, ← hinf]
    exact le_inf (frattini_le_coatom (co _ (Or.inl hs))) (frattini_le_coatom (co _ (Or.inr hc)))
  have ncyc : ¬ IsCyclic (Equiv.Perm (Fin 3)) := by
    intro h
    letI := IsCyclic.commGroup (α := Equiv.Perm (Fin 3))
    obtain ⟨g, hg⟩ := h.exists_generator
    apply nc
    intro a b
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg a)
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg b)
    rw [← _root_.zpow_add, ← _root_.zpow_add, add_comm]
  refine ⟨?_, co, ⟨_, _, hs, hc, hinf⟩, hfr, nc, ?_, ?_, ncyc⟩
  · intro G _ _ N _ hN hcyc
    obtain ⟨y, hy⟩ := hcyc.exists_generator
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    have h1 : Subgroup.zpowers x ⊔ N = ⊤ := by
      rw [eq_top_iff]
      intro g _
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hy (QuotientGroup.mk' N g))
      rw [← map_zpow] at hk
      have h2 : (x ^ k)⁻¹ * g ∈ N := QuotientGroup.eq.mp hk
      have h3 : g = x ^ k * ((x ^ k)⁻¹ * g) := by group
      rw [h3]
      exact mul_mem (Subgroup.mem_sup_left (zpow_mem (Subgroup.mem_zpowers x) k))
        (Subgroup.mem_sup_right h2)
    have h4 : Subgroup.zpowers x = ⊤ := by
      apply frattini_nongenerating
      rw [eq_top_iff, ← h1]
      exact sup_le_sup_left hN _
    refine ⟨⟨x, fun g => ?_⟩⟩
    have : g ∈ Subgroup.zpowers x := h4 ▸ Subgroup.mem_top g
    exact this
  · -- squares
    let A := MonoidHom.ker (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ)
    have hA : A.index = 2 := alternatingGroup.index_eq_two
    have h : commutator (Equiv.Perm (Fin 3)) ⊔
        Subgroup.closure (Set.range fun x : Equiv.Perm (Fin 3) => x ^ 2) = A := by
      apply le_antisymm
      · refine sup_le (Abelianization.commutator_subset_ker _) ?_
        rw [Subgroup.closure_le]
        rintro _ ⟨x, rfl⟩
        show Equiv.Perm.sign (x ^ 2) = 1
        rw [map_pow, Int.units_sq]
      · have : ∀ a : Equiv.Perm (Fin 3), Equiv.Perm.sign a = 1 → ∃ x, x ^ 2 = a := by decide
        intro a ha
        exact Subgroup.mem_sup_right (Subgroup.subset_closure (this a ha))
    rw [h, hA]
  · rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
    rintro f ⟨x, y, hxy, rfl⟩
    refine Subgroup.mem_sup_right (Subgroup.subset_closure ⟨Equiv.swap x y, ?_⟩)
    show Equiv.swap x y ^ 3 = Equiv.swap x y
    rw [pow_succ, sq, Equiv.swap_mul_self, one_mul]

/-! ### 13: the rank of a free group -/

lemma free_mod_squares (n : ℕ) :
    ∀ N : Subgroup (FreeGroup (Fin n)),
      N = Subgroup.closure (Set.range fun x : FreeGroup (Fin n) => x * x) →
      ∀ [N.Normal], Nonempty (FreeGroup (Fin n) ⧸ N ≃* Multiplicative (Fin n → ZMod 2)) := by
  intro N hN _
  set q := QuotientGroup.mk' N with hq
  have hsq : ∀ y : FreeGroup (Fin n) ⧸ N, y * y = 1 := by
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y
    rw [← map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr (hN ▸ Subgroup.subset_closure ⟨g, rfl⟩)
  have hinv : ∀ y : FreeGroup (Fin n) ⧸ N, y⁻¹ = y := fun y => inv_eq_of_mul_eq_one_left (hsq y)
  letI : CommGroup (FreeGroup (Fin n) ⧸ N) :=
    { (inferInstance : Group (FreeGroup (Fin n) ⧸ N)) with
      mul_comm := fun a b => by rw [← hinv (a * b), _root_.mul_inv_rev, hinv, hinv] }
  have h2 : ∀ y : Additive (FreeGroup (Fin n) ⧸ N), 2 • y = 0 := by
    intro y
    apply Additive.toMul.injective
    rw [toMul_nsmul, sq, toMul_zero, hsq]
  letI : Module (ZMod 2) (Additive (FreeGroup (Fin n) ⧸ N)) := AddCommGroup.zmodModule h2
  let φ : FreeGroup (Fin n) →* Multiplicative (Fin n → ZMod 2) :=
    FreeGroup.lift fun i => Multiplicative.ofAdd (Pi.single i 1)
  have hφN : N ≤ φ.ker := by
    rw [hN, Subgroup.closure_le]
    rintro _ ⟨g, rfl⟩
    show φ (g * g) = 1
    rw [map_mul]
    apply Multiplicative.toAdd.injective
    funext i
    have : ∀ a : ZMod 2, a + a = 0 := by decide
    exact this _
  let ψ := QuotientGroup.lift N φ hφN
  let χ : (Fin n → ZMod 2) →ₗ[ZMod 2] Additive (FreeGroup (Fin n) ⧸ N) :=
    Fintype.linearCombination (ZMod 2) fun i => Additive.ofMul (q (FreeGroup.of i))
  have hχψ : (AddMonoidHom.toMultiplicativeLeft χ.toAddMonoidHom).comp ψ = MonoidHom.id _ := by
    apply QuotientGroup.monoidHom_ext
    apply FreeGroup.ext_hom
    intro i
    show (χ (φ (FreeGroup.of i)).toAdd).toMul = q (FreeGroup.of i)
    simp only [φ, FreeGroup.lift_apply_of, toAdd_ofAdd, χ,
      Fintype.linearCombination_apply_single, one_smul, toMul_ofMul]
  have hinj : Function.Injective ψ :=
    Function.LeftInverse.injective (g := (AddMonoidHom.toMultiplicativeLeft χ.toAddMonoidHom))
      fun x => DFunLike.congr_fun hχψ x
  have hsurj : Function.Surjective ψ := by
    intro v
    refine ⟨(χ v.toAdd).toMul, ?_⟩
    let α : (Fin n → ZMod 2) →+ (Fin n → ZMod 2) :=
      { toFun := fun w => (ψ (χ w).toMul).toAdd
        map_zero' := by rw [map_zero, toMul_zero, map_one, toAdd_one]
        map_add' := fun x y => by rw [map_add, toMul_add, map_mul, toAdd_mul] }
    have hα : α.toZModLinearMap 2 = LinearMap.id := by
      apply LinearMap.pi_ext'
      intro i
      apply LinearMap.ext_ring
      show (ψ (χ (Pi.single i 1)).toMul).toAdd = Pi.single i 1
      simp only [χ, Fintype.linearCombination_apply_single, one_smul, toMul_ofMul]
      show (φ (FreeGroup.of i)).toAdd = Pi.single i 1
      simp only [φ, FreeGroup.lift_apply_of, toAdd_ofAdd]
    exact Multiplicative.toAdd.injective (LinearMap.congr_fun hα v.toAdd)
  exact ⟨MulEquiv.ofBijective ψ ⟨hinj, hsurj⟩⟩

lemma squares_normal (G : Type*) [Group G] :
    (Subgroup.closure (Set.range fun x : G => x * x)).Normal := by
  refine ⟨fun x hx g => ?_⟩
  have h : (Subgroup.closure (Set.range fun x : G => x * x)).map (MulAut.conj g).toMonoidHom ≤
      Subgroup.closure (Set.range fun x : G => x * x) := by
    rw [MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    refine Subgroup.subset_closure ⟨g * y * g⁻¹, ?_⟩
    show g * y * g⁻¹ * (g * y * g⁻¹) = g * (y * y) * g⁻¹
    group
  exact h ⟨x, hx, rfl⟩

lemma free_rank_eq (m n : ℕ) (e : FreeGroup (Fin m) ≃* FreeGroup (Fin n)) : m = n := by
  have := squares_normal (FreeGroup (Fin m))
  have := squares_normal (FreeGroup (Fin n))
  obtain ⟨a⟩ := free_mod_squares m _ rfl
  obtain ⟨b⟩ := free_mod_squares n _ rfl
  have hmap : (Subgroup.closure (Set.range fun x : FreeGroup (Fin m) => x * x)).map (e : _ →* _) =
      Subgroup.closure (Set.range fun x : FreeGroup (Fin n) => x * x) := by
    rw [MonoidHom.map_closure]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, (map_mul e x x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨e.symm x, rfl⟩, by simp⟩
  have c := QuotientGroup.congr _ _ e hmap
  have h := Nat.card_congr ((a.symm.trans c).trans b).toEquiv
  have hc : ∀ k, Nat.card (Multiplicative (Fin k → ZMod 2)) = 2 ^ k := fun k => by
    show Nat.card (Fin k → ZMod 2) = 2 ^ k
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  rw [hc, hc] at h
  exact Nat.pow_right_injective le_rfl h

/-- `x.tech.do-linear-algebra-over-fp.13.solution` -/
theorem free_rank :
    (∀ m n : ℕ, Nonempty (FreeGroup (Fin m) ≃* FreeGroup (Fin n)) → m = n) ∧
    -- lines E, C, H, A, G, D
    (∀ n : ℕ, (Subgroup.closure (Set.range fun x : FreeGroup (Fin n) => x * x)).Normal) ∧
    (∀ (m n : ℕ) (φ : FreeGroup (Fin m) ≃* FreeGroup (Fin n)),
      (Subgroup.closure (Set.range fun x : FreeGroup (Fin m) => x * x)).map (φ : _ →* _) =
        Subgroup.closure (Set.range fun x : FreeGroup (Fin n) => x * x)) ∧
    (∀ (n : ℕ) (N : Subgroup (FreeGroup (Fin n))),
      N = Subgroup.closure (Set.range fun x : FreeGroup (Fin n) => x * x) → ∀ [N.Normal],
        Nonempty (FreeGroup (Fin n) ⧸ N ≃* Multiplicative (Fin n → ZMod 2))) ∧
    -- why line F is false reasoning
    (Countable (FreeGroup (Fin 1)) ∧ Infinite (FreeGroup (Fin 1)) ∧
      Countable (FreeGroup (Fin 2)) ∧ Infinite (FreeGroup (Fin 2)) ∧
      Nonempty (FreeGroup (Fin 1) ≃ FreeGroup (Fin 2)) ∧
      Nonempty (FreeGroup (Fin 1) ≃* Multiplicative ℤ) ∧
      ¬ Nonempty (FreeGroup (Fin 1) ≃* FreeGroup (Fin 2))) := by
  have main : ∀ m n : ℕ, Nonempty (FreeGroup (Fin m) ≃* FreeGroup (Fin n)) → m = n :=
    fun m n ⟨e⟩ => free_rank_eq m n e
  refine ⟨main, fun n => squares_normal _, ?_, free_mod_squares, ?_⟩
  · intro m n e
    rw [MonoidHom.map_closure]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, (map_mul e x x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨e.symm x, rfl⟩, by simp⟩
  · have hc : ∀ n : ℕ, Countable (FreeGroup (Fin n)) := fun n =>
      (Quot.mk_surjective (r := FreeGroup.Red.Step)).countable
    have hi : ∀ n : ℕ, 0 < n → Infinite (FreeGroup (Fin n)) := fun n hn => by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      infer_instance
    have := hc 1
    have := hc 2
    have := hi 1 one_pos
    have := hi 2 two_pos
    refine ⟨hc 1, hi 1 one_pos, hc 2, hi 2 two_pos, nonempty_equiv_of_countable, ?_,
      fun h => by simpa using main 1 2 h⟩
    let e1 : FreeGroup (Fin 1) ≃* FreeGroup Unit :=
      FreeGroup.freeGroupCongr (Equiv.ofUnique (Fin 1) Unit)
    let f : FreeGroup Unit →* Multiplicative ℤ := FreeGroup.lift fun _ => Multiplicative.ofAdd 1
    let g : Multiplicative ℤ →* FreeGroup Unit := zpowersHom _ (FreeGroup.of ())
    have h1 : g.comp f = MonoidHom.id _ := by
      apply FreeGroup.ext_hom
      intro u
      simp [f, g, zpowersHom_apply]
    have h2 : f.comp g = MonoidHom.id _ := by
      apply MonoidHom.ext_mint
      simp [f, g, zpowersHom_apply]
    exact ⟨e1.trans (MonoidHom.toMulEquiv f g h1 h2)⟩

/-! ### 14: irredundant generating sets of `p`-groups -/

/-- `x.tech.do-linear-algebra-over-fp.14.solution` -/
theorem irredundant_generating_sets :
    (∀ (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G], IsPGroup p G →
      ∀ S : Set G, Subgroup.closure S = ⊤ → (∀ s ∈ S, Subgroup.closure (S \ {s}) ≠ ⊤) →
        S.ncard = Group.rank G ∧ Nat.card (G ⧸ frattini G) = p ^ S.ncard) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G = 16 → ∀ S T : Set G,
      Subgroup.closure S = ⊤ → (∀ s ∈ S, Subgroup.closure (S \ {s}) ≠ ⊤) →
      Subgroup.closure T = ⊤ → (∀ t ∈ T, Subgroup.closure (T \ {t}) ≠ ⊤) → S.ncard = T.ncard) := by
  refine ⟨?_, ?_⟩
  · intro p _ G _ _ hG S hS hi
    have h := irredundant_card hG hS hi
    exact ⟨h.2.symm, h.1⟩
  · intro G _ _ h16 S T hS hSi hT hTi
    have hG : IsPGroup 2 G := IsPGroup.of_card (n := 4) (by rw [h16]; norm_num)
    rw [← (irredundant_card hG hS hSi).2, ← (irredundant_card hG hT hTi).2]

/-! ### Unitriangular groups -/

/-- The upper unitriangular matrices. -/
def UT (n p : ℕ) [Fact p.Prime] : Subgroup (GL (Fin n) (ZMod p)) where
  carrier := {g | (g : Matrix (Fin n) (Fin n) (ZMod p)).BlockTriangular id ∧
    ∀ i, (g : Matrix (Fin n) (Fin n) (ZMod p)) i i = 1}
  one_mem' := ⟨blockTriangular_one, fun i => by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, ha1⟩ ⟨hb, hb1⟩
    refine ⟨by rw [Units.val_mul]; exact ha.mul hb, fun i => ?_⟩
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i, ha1, hb1, one_mul]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [ha h, zero_mul]
      · rw [hb h, mul_zero]
    · simp
  inv_mem' := by
    intro a ha
    have hmul : ∀ x y : GL (Fin n) (ZMod p),
        ((x : Matrix (Fin n) (Fin n) (ZMod p)).BlockTriangular id ∧
          ∀ i, (x : Matrix (Fin n) (Fin n) (ZMod p)) i i = 1) →
        ((y : Matrix (Fin n) (Fin n) (ZMod p)).BlockTriangular id ∧
          ∀ i, (y : Matrix (Fin n) (Fin n) (ZMod p)) i i = 1) →
        (((x * y : GL (Fin n) (ZMod p)) : Matrix (Fin n) (Fin n) (ZMod p)).BlockTriangular id ∧
          ∀ i, ((x * y : GL (Fin n) (ZMod p)) : Matrix (Fin n) (Fin n) (ZMod p)) i i = 1) := by
      rintro x y ⟨hx, hx1⟩ ⟨hy, hy1⟩
      refine ⟨by rw [Units.val_mul]; exact hx.mul hy, fun i => ?_⟩
      rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i, hx1, hy1, one_mul]
      · intro k _ hk
        rcases lt_or_gt_of_ne hk with h | h
        · rw [hx h, zero_mul]
        · rw [hy h, mul_zero]
      · simp
    have hpow : ∀ k : ℕ, (((a ^ k : GL (Fin n) (ZMod p)) :
          Matrix (Fin n) (Fin n) (ZMod p)).BlockTriangular id ∧
          ∀ i, ((a ^ k : GL (Fin n) (ZMod p)) : Matrix (Fin n) (Fin n) (ZMod p)) i i = 1) := by
      intro k
      induction k with
      | zero => exact ⟨by rw [pow_zero]; exact blockTriangular_one, fun i => by simp⟩
      | succ k ih => rw [pow_succ]; exact hmul _ _ ih ha
    have : a⁻¹ = a ^ (orderOf a - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one]
    rw [this]; exact hpow _

def M4 (v : Fin 6 → ZMod 2) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![1, v 0, v 3, v 5; 0, 1, v 1, v 4; 0, 0, 1, v 2; 0, 0, 0, 1]

lemma M4_tri (v) : (M4 v).BlockTriangular id := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

lemma M4_diag (v) (i) : M4 v i i = 1 := by fin_cases i <;> rfl

lemma M4_det (v) : (M4 v).det ≠ 0 := by
  rw [det_of_upperTriangular (M4_tri v)]
  simp [M4_diag]

def mk4 (v : Fin 6 → ZMod 2) : UT 4 2 :=
  ⟨GeneralLinearGroup.mkOfDetNeZero (M4 v) (M4_det v), M4_tri v, M4_diag v⟩

lemma mk4_val (v) : ((mk4 v : GL (Fin 4) (ZMod 2)) : Matrix (Fin 4) (Fin 4) (ZMod 2)) = M4 v := rfl

def pos4 : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (1, 2), (2, 3), (0, 2), (1, 3), (0, 3)]

lemma mk4_bij : Function.Bijective mk4 := by
  constructor
  · intro a b h
    have h' : M4 a = M4 b := by rw [← mk4_val, ← mk4_val, h]
    funext k
    have := congrFun (congrFun h' (pos4 k).1) (pos4 k).2
    fin_cases k <;> exact this
  · rintro ⟨g, ht, hd⟩
    refine ⟨fun k => (g : Matrix (Fin 4) (Fin 4) (ZMod 2)) (pos4 k).1 (pos4 k).2, ?_⟩
    apply Subtype.ext
    apply Units.ext
    rw [mk4_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | exact (hd _).symm
        | exact (ht (by decide)).symm

def law4 (a b : Fin 6 → ZMod 2) : Fin 6 → ZMod 2 :=
  ![a 0 + b 0, a 1 + b 1, a 2 + b 2, a 3 + b 3 + a 0 * b 1, a 4 + b 4 + a 1 * b 2,
    a 5 + b 5 + a 0 * b 4 + a 3 * b 2]

lemma mk4_mul (a b) : mk4 a * mk4 b = mk4 (law4 a b) := by
  apply Subtype.ext
  apply Units.ext
  show M4 a * M4 b = M4 (law4 a b)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M4, law4, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

lemma mk4_one : mk4 0 = 1 := by
  apply Subtype.ext
  apply Units.ext
  show M4 0 = 1
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

def σ : UT 4 2 →* Multiplicative (Fin 3 → ZMod 2) :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd
    ![(g.1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) 0 1, (g.1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) 1 2,
      (g.1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) 2 3]) (by
    intro a b
    obtain ⟨x, rfl⟩ := mk4_bij.2 a
    obtain ⟨y, rfl⟩ := mk4_bij.2 b
    rw [mk4_mul]
    apply Multiplicative.toAdd.injective
    funext i
    fin_cases i <;> rfl)

lemma σ_mk4 (v) : σ (mk4 v) = Multiplicative.ofAdd ![v 0, v 1, v 2] := rfl

/-- `X12`, `X23`, `X34`. -/
def X1 : UT 4 2 := mk4 ![1, 0, 0, 0, 0, 0]
def X2 : UT 4 2 := mk4 ![0, 1, 0, 0, 0, 0]
def X3 : UT 4 2 := mk4 ![0, 0, 1, 0, 0, 0]
def X13 : UT 4 2 := mk4 ![0, 0, 0, 1, 0, 0]
def X24 : UT 4 2 := mk4 ![0, 0, 0, 0, 1, 0]
def X14 : UT 4 2 := mk4 ![0, 0, 0, 0, 0, 1]

lemma X_identities :
    X1 * X1 = 1 ∧ X2 * X2 = 1 ∧ X3 * X3 = 1 ∧ X24 * X24 = 1 ∧
    X1 * X2 * X1 * X2 = X13 ∧ X2 * X3 * X2 * X3 = X24 ∧ X1 * X24 * X1 * X24 = X14 := by
  simp only [X1, X2, X3, X13, X24, X14, mk4_mul, ← mk4_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact congrArg mk4 (by decide)

lemma U_card : Nat.card (UT 4 2) = 64 := by
  rw [← Nat.card_congr (Equiv.ofBijective mk4 mk4_bij), Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  rfl

lemma U_pgroup : IsPGroup 2 (UT 4 2) := IsPGroup.of_card (n := 6) (by rw [U_card]; rfl)

lemma σ_surj : Function.Surjective σ := by
  intro w
  refine ⟨mk4 ![w.toAdd 0, w.toAdd 1, w.toAdd 2, 0, 0, 0], ?_⟩
  rw [σ_mk4]
  apply Multiplicative.toAdd.injective
  funext i
  fin_cases i <;> rfl

lemma σ_X : σ X1 = Multiplicative.ofAdd (Pi.single 0 1) ∧
    σ X2 = Multiplicative.ofAdd (Pi.single 1 1) ∧ σ X3 = Multiplicative.ofAdd (Pi.single 2 1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply Multiplicative.toAdd.injective
    funext i
    fin_cases i <;> rfl

lemma σ_ker_sq : σ.ker ≤ Subgroup.closure (Set.range fun x : UT 4 2 => x ^ 2) := by
  intro g hg
  obtain ⟨v, rfl⟩ := mk4_bij.2 g
  rw [MonoidHom.mem_ker, σ_mk4] at hg
  have h := Multiplicative.ofAdd.injective (hg.trans ofAdd_zero.symm)
  have h0 : v 0 = 0 := congrFun h 0
  have h1 : v 1 = 0 := congrFun h 1
  have h2 : v 2 = 0 := congrFun h 2
  have sq : ∀ x : UT 4 2, x * x ∈ Subgroup.closure (Set.range fun x : UT 4 2 => x ^ 2) := fun x =>
    Subgroup.subset_closure ⟨x, pow_two x⟩
  obtain ⟨_, _, _, _, e13, e24, e14⟩ := X_identities
  have m13 : X13 ∈ Subgroup.closure (Set.range fun x : UT 4 2 => x ^ 2) := by
    rw [← e13, show X1 * X2 * X1 * X2 = (X1 * X2) * (X1 * X2) by group]; exact sq _
  have m24 : X24 ∈ Subgroup.closure (Set.range fun x : UT 4 2 => x ^ 2) := by
    rw [← e24, show X2 * X3 * X2 * X3 = (X2 * X3) * (X2 * X3) by group]; exact sq _
  have m14 : X14 ∈ Subgroup.closure (Set.range fun x : UT 4 2 => x ^ 2) := by
    rw [← e14, show X1 * X24 * X1 * X24 = (X1 * X24) * (X1 * X24) by group]; exact sq _
  have key : ∀ a b c : ZMod 2, ∃ i j k : ℕ,
      mk4 ![0, 0, 0, a, b, c] = X13 ^ i * X24 ^ j * X14 ^ k := by
    have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    intro a b c
    refine ⟨a.val, b.val, c.val, ?_⟩
    rcases two a with rfl | rfl <;> rcases two b with rfl | rfl <;> rcases two c with rfl | rfl <;>
      simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, X13, X24, X14, one_mul, mul_one,
        mk4_mul, ← mk4_one] <;> exact congrArg mk4 (by decide)
  have hv : v = ![0, 0, 0, v 3, v 4, v 5] := by
    funext i
    fin_cases i <;> first | exact h0 | exact h1 | exact h2 | rfl
  rw [hv]
  obtain ⟨i, j, k, e⟩ := key (v 3) (v 4) (v 5)
  rw [e]
  exact mul_mem (mul_mem (pow_mem m13 i) (pow_mem m24 j)) (pow_mem m14 k)

lemma powComm_U : powComm 2 (UT 4 2) = σ.ker := by
  apply le_antisymm
  · refine sup_le (Abelianization.commutator_subset_ker σ) ?_
    rw [Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    show σ (x ^ 2) = 1
    rw [map_pow]
    apply Multiplicative.toAdd.injective
    funext i
    have : ∀ a : ZMod 2, 2 • a = 0 := by decide
    exact this _
  · exact σ_ker_sq.trans le_sup_right

lemma U_gen : Subgroup.closure ({X1, X2, X3} : Set (UT 4 2)) = ⊤ := by
  apply frattini_nongenerating
  rw [frattini_eq_powComm U_pgroup, powComm_U, ← Subgroup.comap_map_eq, eq_top_iff]
  intro g _
  rw [Subgroup.mem_comap, MonoidHom.map_closure]
  obtain ⟨s1, s2, s3⟩ := σ_X
  have hg : σ g = σ X1 ^ ((σ g).toAdd 0).val * σ X2 ^ ((σ g).toAdd 1).val *
      σ X3 ^ ((σ g).toAdd 2).val := by
    rw [s1, s2, s3]
    generalize σ g = w
    revert w
    decide
  rw [hg]
  refine mul_mem (mul_mem (pow_mem ?_ _) (pow_mem ?_ _)) (pow_mem ?_ _) <;>
    exact Subgroup.subset_closure ⟨_, by simp, rfl⟩

/-- `x.tech.do-linear-algebra-over-fp.15.solution` -/
theorem unitriangular_four :
    Nat.card (UT 4 2) = 64 ∧
    (∃ s : UT 4 2 →* Multiplicative (Fin 3 → ZMod 2), Function.Surjective s ∧
      (∀ g, s g = Multiplicative.ofAdd ![(g.1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) 0 1,
        (g.1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) 1 2, (g.1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) 2 3]) ∧
      Nat.card s.ker = 8 ∧
      s.ker = commutator (UT 4 2) ⊔ Subgroup.closure (Set.range fun x : UT 4 2 => x ^ 2) ∧
      s.ker = frattini (UT 4 2) ∧ s.ker = commutator (UT 4 2) ∧
      s.ker = Subgroup.closure ({X13, X24, X14} : Set (UT 4 2))) ∧
    -- the matrix identities
    (X1 * X1 = 1 ∧ X2 * X2 = 1 ∧ X3 * X3 = 1 ∧ X24 * X24 = 1 ∧ X1 * X2 * X1 * X2 = X13 ∧
      X2 * X3 * X2 * X3 = X24 ∧ X1 * X24 * X1 * X24 = X14) ∧
    (Commute X13 X24 ∧ Commute X13 X14 ∧ Commute X24 X14) ∧
    (∀ M : Subgroup (UT 4 2), IsCoatom M → frattini (UT 4 2) ≤ M) ∧
    Nonempty (UT 4 2 ⧸ frattini (UT 4 2) ≃* Multiplicative (Fin 3 → ZMod 2)) ∧
    -- (a)
    Group.rank (UT 4 2) = 3 ∧ Subgroup.closure ({X1, X2, X3} : Set (UT 4 2)) = ⊤ ∧
    -- (b)
    Nat.card {M : Subgroup (UT 4 2) // IsCoatom M} = 7 ∧
    -- the order of `GL_4(F_2)`
    Nat.card (GL (Fin 4) (ZMod 2)) = 20160 ∧ 15 * 14 * 12 * 8 = 20160 ∧ 20160 = 2 ^ 6 * 315 ∧
    (∃ P : Sylow 2 (GL (Fin 4) (ZMod 2)), (P : Subgroup (GL (Fin 4) (ZMod 2))) = UT 4 2) := by
  have hΦ : σ.ker = frattini (UT 4 2) := by rw [frattini_eq_powComm U_pgroup, powComm_U]
  have h8 : Nat.card σ.ker = 8 := by
    have h := σ.ker.card_mul_index
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr σ_surj, Subgroup.card_top, U_card,
      show Nat.card (Multiplicative (Fin 3 → ZMod 2)) = 8 by
        show Nat.card (Fin 3 → ZMod 2) = 8
        rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]; rfl] at h
    omega
  have e3 : UT 4 2 ⧸ frattini (UT 4 2) ≃* Multiplicative (Fin 3 → ZMod 2) :=
    (QuotientGroup.quotientMulEquivOfEq hΦ.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective σ σ_surj)
  have hrank : Group.rank (UT 4 2) = 3 := by
    classical
    apply le_antisymm
    · have h1 : Subgroup.closure (({X1, X2, X3} : Finset (UT 4 2)) : Set (UT 4 2)) = ⊤ := by
        simpa using U_gen
      exact (Group.rank_le h1).trans Finset.card_le_three
    · obtain ⟨T, hT, hTc⟩ := Group.rank_spec (UT 4 2)
      rw [← hT]
      let t : Finset (Fin 3 → ZMod 2) := T.image fun g => (σ g).toAdd
      have hsp : Submodule.span (ZMod 2) (t : Set (Fin 3 → ZMod 2)) = ⊤ := by
        rw [eq_top_iff]
        intro w _
        obtain ⟨g, hg⟩ := σ_surj (Multiplicative.ofAdd w)
        have hw : w = (σ g).toAdd := by rw [hg]; rfl
        have hgT : g ∈ Subgroup.closure (T : Set (UT 4 2)) := by rw [hTc]; trivial
        rw [hw]
        clear hg hw
        induction hgT using Subgroup.closure_induction with
        | mem x hx => exact Submodule.subset_span (Finset.mem_image_of_mem _ hx)
        | one => rw [map_one]; exact zero_mem _
        | mul a b _ _ ha hb => rw [map_mul]; exact add_mem ha hb
        | inv a _ ha => rw [map_inv]; exact neg_mem ha
      have h2 := finrank_span_finset_le_card (R := ZMod 2) t
      rw [Set.finrank, hsp, finrank_top, Module.finrank_fin_fun] at h2
      exact h2.trans Finset.card_image_le
  have h7 : Nat.card {M : Subgroup (UT 4 2) // IsCoatom M} = 7 := by
    let χ : (Fin 3 → ZMod 2) → (Multiplicative (Fin 3 → ZMod 2) →* Multiplicative (ZMod 2)) :=
      fun c => MonoidHom.mk' (fun w => Multiplicative.ofAdd (∑ i, c i * w.toAdd i)) (by
        intro a b
        rw [← ofAdd_add, ← Finset.sum_add_distrib]
        simp [mul_add])
    have hval : ∀ (c) (i : Fin 3), χ c (Multiplicative.ofAdd (Pi.single i 1)) =
        Multiplicative.ofAdd (c i) := by
      intro c i
      apply Multiplicative.toAdd.injective
      show ∑ j, c j * (Pi.single i 1 : Fin 3 → ZMod 2) j = c i
      simp [Pi.single_apply]
    have hco : ∀ c : Fin 3 → ZMod 2, c ≠ 0 → IsCoatom ((χ c).comp σ).ker := by
      intro c hc
      apply Subgroup.isCoatom_of_index_prime
      have hs : Function.Surjective ((χ c).comp σ) := by
        intro z
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
        have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        have h1 : c i = 1 := (two (c i)).resolve_left hi
        rcases two z.toAdd with h | h
        · exact ⟨1, by rw [map_one]; exact Multiplicative.toAdd.injective h.symm⟩
        · obtain ⟨g, hg⟩ := σ_surj (Multiplicative.ofAdd (Pi.single i 1))
          refine ⟨g, ?_⟩
          rw [MonoidHom.comp_apply, hg, hval, h1]
          exact Multiplicative.toAdd.injective h.symm
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hs, Subgroup.card_top,
        show Nat.card (Multiplicative (ZMod 2)) = 2 by
          show Nat.card (ZMod 2) = 2
          rw [Nat.card_zmod]]
      exact Nat.prime_two
    let Φ : {c : Fin 3 → ZMod 2 // c ≠ 0} → {M : Subgroup (UT 4 2) // IsCoatom M} :=
      fun c => ⟨((χ c.1).comp σ).ker, hco c.1 c.2⟩
    have hΦb : Function.Bijective Φ := by
      constructor
      · rintro ⟨c, hc⟩ ⟨d, hd⟩ h
        have h' : ((χ c).comp σ).ker = ((χ d).comp σ).ker := congrArg Subtype.val h
        apply Subtype.ext
        funext i
        obtain ⟨g, hg⟩ := σ_surj (Multiplicative.ofAdd (Pi.single i 1))
        have : g ∈ ((χ c).comp σ).ker ↔ g ∈ ((χ d).comp σ).ker := by rw [h']
        rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.comp_apply, hg,
          hval, hval] at this
        have two : ∀ a b : ZMod 2, (Multiplicative.ofAdd a = 1 ↔ Multiplicative.ofAdd b = 1) →
            a = b := by decide
        exact two _ _ this
      · rintro ⟨M, hM⟩
        obtain ⟨hn, hi⟩ := coatom_normal_index U_pgroup hM
        have hc2 : Nat.card (UT 4 2 ⧸ M) = 2 := by rw [← Subgroup.index_eq_card, hi]
        have : IsCyclic (UT 4 2 ⧸ M) := isCyclic_of_prime_card hc2
        have e : UT 4 2 ⧸ M ≃* Multiplicative (ZMod 2) :=
          mulEquivOfPrimeCardEq (p := 2) hc2 (by
            show Nat.card (ZMod 2) = 2
            rw [Nat.card_zmod])
        let f : UT 4 2 →* Multiplicative (ZMod 2) := e.toMonoidHom.comp (QuotientGroup.mk' M)
        have hf : f.ker = M := by
          ext g
          show e (QuotientGroup.mk' M g) = 1 ↔ g ∈ M
          rw [MulEquiv.map_eq_one_iff]
          exact QuotientGroup.eq_one_iff g
        let c : Fin 3 → ZMod 2 := ![(f X1).toAdd, (f X2).toAdd, (f X3).toAdd]
        obtain ⟨s1, s2, s3⟩ := σ_X
        have heq : (χ c).comp σ = f := by
          apply MonoidHom.eq_of_eqOn_dense U_gen
          intro x hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl
          · rw [MonoidHom.comp_apply, s1, hval]; rfl
          · rw [MonoidHom.comp_apply, s2, hval]; rfl
          · rw [MonoidHom.comp_apply, s3, hval]; rfl
        have hc0 : c ≠ 0 := by
          intro h
          apply hM.1
          rw [← hf, ← heq, h, eq_top_iff]
          intro g _
          rw [MonoidHom.mem_ker]
          apply Multiplicative.toAdd.injective
          show ∑ i : Fin 3, (0 : ZMod 2) * (σ g).toAdd i = 0
          simp
        refine ⟨⟨c, hc0⟩, Subtype.ext ?_⟩
        show ((χ c).comp σ).ker = M
        rw [heq, hf]
    rw [← Nat.card_congr (Equiv.ofBijective Φ hΦb), Nat.card_eq_fintype_card]
    rfl
  have hGL : Nat.card (GL (Fin 4) (ZMod 2)) = 20160 := by
    rw [Matrix.card_GL_field]
    simp [Fin.prod_univ_four]
  obtain ⟨i1, i2, i3, i24, e13, e24, e14⟩ := X_identities
  have comm_of : ∀ a b : UT 4 2, a * a = 1 → b * b = 1 → a * b * a * b ∈ commutator (UT 4 2) := by
    intro a b ha hb
    have : a * b * a * b = ⁅a, b⁆ := by
      rw [commutatorElement_def, inv_eq_of_mul_eq_one_right ha, inv_eq_of_mul_eq_one_right hb]
    rw [this]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  have m13 : X13 ∈ commutator (UT 4 2) := e13 ▸ comm_of _ _ i1 i2
  have m24 : X24 ∈ commutator (UT 4 2) := e24 ▸ comm_of _ _ i2 i3
  have m14 : X14 ∈ commutator (UT 4 2) := e14 ▸ comm_of _ _ i1 i24
  have hle : Subgroup.closure ({X13, X24, X14} : Set (UT 4 2)) ≤ commutator (UT 4 2) := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    exacts [m13, m24, m14]
  have hker : σ.ker ≤ Subgroup.closure ({X13, X24, X14} : Set (UT 4 2)) := by
    intro g hg
    obtain ⟨v, rfl⟩ := mk4_bij.2 g
    rw [MonoidHom.mem_ker, σ_mk4] at hg
    have h := Multiplicative.ofAdd.injective (hg.trans ofAdd_zero.symm)
    have h0 : v 0 = 0 := congrFun h 0
    have h1 : v 1 = 0 := congrFun h 1
    have h2 : v 2 = 0 := congrFun h 2
    have key : ∀ a b c : ZMod 2, mk4 ![0, 0, 0, a, b, c] =
        X13 ^ a.val * X24 ^ b.val * X14 ^ c.val := by
      have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      intro a b c
      rcases two a with rfl | rfl <;> rcases two b with rfl | rfl <;> rcases two c with rfl | rfl <;>
        simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, X13, X24, X14, one_mul, mul_one,
          mk4_mul, ← mk4_one] <;> exact congrArg mk4 (by decide)
    have hv : v = ![0, 0, 0, v 3, v 4, v 5] := by
      funext i
      fin_cases i <;> first | exact h0 | exact h1 | exact h2 | rfl
    rw [hv, key]
    exact mul_mem (mul_mem (pow_mem (Subgroup.subset_closure (Or.inl rfl)) _)
      (pow_mem (Subgroup.subset_closure (Or.inr (Or.inl rfl))) _))
      (pow_mem (Subgroup.subset_closure (Or.inr (Or.inr rfl))) _)
  have hcm : σ.ker = commutator (UT 4 2) :=
    le_antisymm (hker.trans hle) (Abelianization.commutator_subset_ker σ)
  have hcl : σ.ker = Subgroup.closure ({X13, X24, X14} : Set (UT 4 2)) :=
    le_antisymm hker (hle.trans (Abelianization.commutator_subset_ker σ))
  have hcomm : Commute X13 X24 ∧ Commute X13 X14 ∧ Commute X24 X14 := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · show _ * _ = _ * _
      simp only [X13, X24, X14, mk4_mul]
      exact congrArg mk4 (by decide)
  refine ⟨U_card, ⟨σ, σ_surj, fun _ => rfl, h8, powComm_U.symm, hΦ, hcm, hcl⟩, X_identities, hcomm,
    fun M hM => frattini_le_coatom hM, ⟨e3⟩, hrank, U_gen, h7, hGL,
    by norm_num, by norm_num, ?_⟩
  have hf : (20160 : ℕ).factorization 2 = 6 := by
    rw [show (20160 : ℕ) = 2 ^ 6 * 315 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 315)]
  exact ⟨Sylow.ofCard (UT 4 2) (by rw [U_card, hGL, hf]; rfl), rfl⟩

/-! ### 10: the centre of a non-abelian group of order `p^3` -/

def M3 (v : Fin 3 → ZMod 3) : Matrix (Fin 3) (Fin 3) (ZMod 3) := !![1, v 0, v 2; 0, 1, v 1; 0, 0, 1]

lemma M3_tri (v) : (M3 v).BlockTriangular id := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

lemma M3_diag (v) (i) : M3 v i i = 1 := by fin_cases i <;> rfl

def mk3 (v : Fin 3 → ZMod 3) : UT 3 3 :=
  ⟨GeneralLinearGroup.mkOfDetNeZero (M3 v) (by
    rw [det_of_upperTriangular (M3_tri v)]; simp [M3_diag]), M3_tri v, M3_diag v⟩

def pos3 : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (1, 2), (0, 2)]

lemma mk3_bij : Function.Bijective mk3 := by
  constructor
  · intro a b h
    have h' : M3 a = M3 b := congrArg (fun g : UT 3 3 => ((g.1 : GL (Fin 3) (ZMod 3)) :
      Matrix (Fin 3) (Fin 3) (ZMod 3))) h
    funext k
    have := congrFun (congrFun h' (pos3 k).1) (pos3 k).2
    fin_cases k <;> exact this
  · rintro ⟨g, ht, hd⟩
    refine ⟨fun k => (g : Matrix (Fin 3) (Fin 3) (ZMod 3)) (pos3 k).1 (pos3 k).2, ?_⟩
    apply Subtype.ext
    apply Units.ext
    show M3 (fun k => (g : Matrix (Fin 3) (Fin 3) (ZMod 3)) (pos3 k).1 (pos3 k).2) =
      (g : Matrix (Fin 3) (Fin 3) (ZMod 3))
    ext i j
    fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | exact (hd _).symm
        | exact (ht (by decide)).symm

lemma heis_facts : Nat.card (UT 3 3) = 3 ^ 3 ∧ ¬ ∀ a b : UT 3 3, a * b = b * a := by
  constructor
  · rw [← Nat.card_congr (Equiv.ofBijective mk3 mk3_bij), Nat.card_fun, Nat.card_zmod,
      Nat.card_fin]
  · intro h
    have h' := congrArg (fun g : UT 3 3 => ((g.1 : GL (Fin 3) (ZMod 3)) :
      Matrix (Fin 3) (Fin 3) (ZMod 3)) 0 2) (h (mk3 ![1, 0, 0]) (mk3 ![0, 1, 0]))
    change (M3 ![1, 0, 0] * M3 ![0, 1, 0]) 0 2 = (M3 ![0, 1, 0] * M3 ![1, 0, 0]) 0 2 at h'
    revert h'
    simp [M3, Matrix.mul_apply, Fin.sum_univ_three]

/-- Multiplication by `4` on `ℤ/9`. -/
def four : MulAut (Multiplicative (ZMod 9)) :=
  AddEquiv.toMultiplicative
    { toFun := fun x => 4 * x
      invFun := fun x => 7 * x
      left_inv := by intro x; revert x; decide
      right_inv := by intro x; revert x; decide
      map_add' := fun a b => mul_add _ _ _ }

lemma four_cube : four ^ 3 = 1 := by
  apply MulEquiv.ext
  intro x
  revert x
  show ∀ x : Multiplicative (ZMod 9), four (four (four x)) = x
  decide

def act9 : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 9)) :=
  MonoidHom.mk' (fun c => four ^ c.toAdd.val) (by
    intro a b
    rw [← pow_add, toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ four_cube])

abbrev C9C3 := Multiplicative (ZMod 9) ⋊[act9] Multiplicative (ZMod 3)

lemma c9c3_facts : Nat.card C9C3 = 3 ^ 3 ∧ (¬ ∀ a b : C9C3, a * b = b * a) ∧
    ∃ g : C9C3, orderOf g = 9 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [SemidirectProduct.card]
    show Nat.card (ZMod 9) * Nat.card (ZMod 3) = 3 ^ 3
    rw [Nat.card_zmod, Nat.card_zmod]; rfl
  · intro h
    have h' := congrArg (fun g : C9C3 => g.left)
      (h (SemidirectProduct.inl (Multiplicative.ofAdd 1))
        (SemidirectProduct.inr (Multiplicative.ofAdd 1)))
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      SemidirectProduct.left_inr, SemidirectProduct.right_inr, map_one, mul_one, one_mul,
      MulAut.one_apply] at h'
    revert h'
    decide
  · refine ⟨SemidirectProduct.inl (Multiplicative.ofAdd 1), ?_⟩
    rw [orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective,
      orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

lemma centre_p_cubed (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G]
    (hc : Nat.card G = p ^ 3) (hna : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card (Subgroup.center G) = p := by
  have hp : p.Prime := Fact.out
  have hG : IsPGroup p G := IsPGroup.of_card hc
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [hc]; exact Nat.one_lt_pow (by norm_num) hp.one_lt)
  have hnt := hG.center_nontrivial
  have hd : Nat.card (Subgroup.center G) ∣ p ^ 3 := hc ▸ Subgroup.card_subgroup_dvd_card _
  obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow hp).mp hd
  have h1 : 1 < Nat.card (Subgroup.center G) := Finite.one_lt_card_iff_nontrivial.mpr hnt
  have hk3 : k ≠ 3 := by
    intro h
    have htop : Subgroup.center G = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [he, h, hc])
    apply hna
    intro a b
    have : b ∈ Subgroup.center G := htop ▸ Subgroup.mem_top b
    exact Subgroup.mem_center_iff.mp this a
  have hk2 : k ≠ 2 := by
    intro h
    have hq : Nat.card (G ⧸ Subgroup.center G) = p := by
      have := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
      rw [hc, he, h, pow_succ' p 2] at this
      exact (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) this).symm
    have : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_prime_card hq
    apply hna
    exact (MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center (QuotientGroup.mk' (Subgroup.center G))
      (by rw [QuotientGroup.ker_mk'])).is_comm.comm
  have hk0 : k ≠ 0 := by
    intro h
    rw [he, h, pow_zero] at h1
    exact lt_irrefl _ h1
  have : k = 1 := by omega
  rw [he, this, pow_one]

/-- `x.tech.do-linear-algebra-over-fp.10.solution` -/
theorem centre_of_order_p_cubed :
    (∀ (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G], Nat.card G = p ^ 3 →
      (¬ ∀ a b : G, a * b = b * a) →
      Nat.card (Subgroup.center G) = p ∧
      -- line F is false for every such group
      frattini G ≠ ⊥ ∧ (frattini G).index ≠ p ^ 3) ∧
    -- line C is false
    (orderOf (QuaternionGroup.a 1 : QuaternionGroup 2) = 4 ∧ ∃ g : C9C3, orderOf g = 9) ∧
    -- the examples
    (frattini (DihedralGroup 4) = Subgroup.zpowers (DihedralGroup.r 2) ∧
      (frattini (DihedralGroup 4)).index = 2 ^ 2) ∧
    Nat.card (Subgroup.center (DihedralGroup 4)) = 2 ∧
    Nat.card (Subgroup.center (QuaternionGroup 2)) = 2 ∧
    Nat.card (Subgroup.center (UT 3 3)) = 3 ∧ Nat.card (Subgroup.center C9C3) = 3 := by
  have hD : Nat.card (DihedralGroup 4) = 2 ^ 3 := by rw [DihedralGroup.nat_card]; rfl
  have hQ : Nat.card (QuaternionGroup 2) = 2 ^ 3 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; rfl
  have : Finite C9C3 := Nat.finite_of_card_ne_zero (by rw [c9c3_facts.1]; norm_num)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨?_, ⟨by rw [QuaternionGroup.orderOf_a_one], c9c3_facts.2.2⟩, ?_,
    centre_p_cubed 2 _ hD (by decide), centre_p_cubed 2 _ hQ (by decide),
    centre_p_cubed 3 _ heis_facts.1 heis_facts.2, centre_p_cubed 3 _ c9c3_facts.1 c9c3_facts.2.1⟩
  · intro p _ G _ _ hc hna
    have hG : IsPGroup p G := IsPGroup.of_card hc
    have hbot : frattini G ≠ ⊥ := by
      intro h
      rw [frattini_eq_powComm hG] at h
      have h1 : commutator G = ⊥ := le_bot_iff.mp (h ▸ le_sup_left)
      apply hna
      intro a b
      have : ⁅a, b⁆ ∈ commutator G :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      rw [h1, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
      exact this
    refine ⟨centre_p_cubed p G hc hna, hbot, fun h => hbot ?_⟩
    have := (frattini G).card_mul_index
    rw [h, hc] at this
    have hp : 0 < p ^ 3 := pow_pos (Fact.out : p.Prime).pos 3
    exact Subgroup.eq_bot_of_card_eq _ (Nat.eq_of_mul_eq_mul_right hp (by rw [this, one_mul]))
  · have hG : IsPGroup 2 (DihedralGroup 4) := IsPGroup.of_card hD
    have hz : ∀ x : DihedralGroup 4, x ∈ Subgroup.zpowers (DihedralGroup.r 2) ↔
        x = 1 ∨ x = DihedralGroup.r 2 := by
      have h2 : orderOf (DihedralGroup.r 2 : DihedralGroup 4) = 2 :=
        orderOf_eq_prime (by decide) (by decide)
      intro x
      constructor
      · intro hx
        obtain ⟨k, rfl⟩ := (isOfFinOrder_of_finite _).mem_powers_iff_mem_zpowers.mpr hx
        show (DihedralGroup.r 2 : DihedralGroup 4) ^ k = 1 ∨
          (DihedralGroup.r 2 : DihedralGroup 4) ^ k = DihedralGroup.r 2
        rw [← pow_mod_orderOf, h2]
        rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h]
        · exact Or.inl (pow_zero _)
        · exact Or.inr (pow_one _)
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact Subgroup.mem_zpowers _
    have hfr : frattini (DihedralGroup 4) = Subgroup.zpowers (DihedralGroup.r 2) := by
      rw [frattini_eq_powComm hG]
      apply le_antisymm
      · refine sup_le ?_ ?_
        · have : ∀ a b : DihedralGroup 4, ⁅a, b⁆ = 1 ∨ ⁅a, b⁆ = DihedralGroup.r 2 := by
            unfold Bracket.bracket commutatorElement
            decide
          rw [commutator_def, Subgroup.commutator_le]
          intro a _ b _
          exact (hz _).mpr (this a b)
        · rw [Subgroup.closure_le]
          rintro _ ⟨x, rfl⟩
          have : ∀ a : DihedralGroup 4, a ^ 2 = 1 ∨ a ^ 2 = DihedralGroup.r 2 := by decide
          exact (hz _).mpr (this x)
      · rw [Subgroup.zpowers_le]
        refine Subgroup.mem_sup_right (Subgroup.subset_closure ⟨DihedralGroup.r 1, ?_⟩)
        show (DihedralGroup.r 1 : DihedralGroup 4) ^ 2 = DihedralGroup.r 2
        decide
    refine ⟨hfr, ?_⟩
    have := (frattini (DihedralGroup 4)).card_mul_index
    rw [hD] at this
    rw [hfr] at this ⊢
    rw [Nat.card_zpowers, orderOf_eq_prime (p := 2)
      (x := (DihedralGroup.r 2 : DihedralGroup 4)) (by decide) (by decide)] at this
    omega

/-! ### 16: translations in an affine group -/

noncomputable section Affine

variable {p n : ℕ} [Fact p.Prime] (A : GL (Fin n) (ZMod p))

local notation "V" => (Fin n → ZMod p)

def mat (k : ℕ) : Matrix (Fin n) (Fin n) (ZMod p) := ((A ^ k : GL (Fin n) (ZMod p)) : Matrix _ _ _)

/-- The group of the maps `x ↦ A^k x + v`. -/
def Aff : Subgroup (Equiv.Perm V) where
  carrier := {f | ∃ k : ℕ, ∃ v : V, ∀ x, f x = mat A k *ᵥ x + v}
  one_mem' := ⟨0, 0, fun x => by simp [mat]⟩
  mul_mem' := by
    rintro f g ⟨k, v, hf⟩ ⟨l, w, hg⟩
    refine ⟨k + l, mat A k *ᵥ w + v, fun x => ?_⟩
    rw [Equiv.Perm.mul_apply, hg, hf, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]
    simp [mat, pow_add]
  inv_mem' := by
    intro f hf
    have hpow : ∀ m : ℕ, ∃ k : ℕ, ∃ v : V, ∀ x, (f ^ m) x = mat A k *ᵥ x + v := by
      intro m
      induction m with
      | zero => exact ⟨0, 0, fun x => by simp [mat]⟩
      | succ m ih =>
        obtain ⟨k, v, hk⟩ := ih
        obtain ⟨l, w, hl⟩ := hf
        refine ⟨k + l, mat A k *ᵥ w + v, fun x => ?_⟩
        rw [pow_succ, Equiv.Perm.mul_apply, hl, hk, Matrix.mulVec_add, Matrix.mulVec_mulVec,
          add_assoc]
        simp [mat, pow_add]
    have : f⁻¹ = f ^ (orderOf f - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos f), pow_orderOf_eq_one]
    rw [this]; exact hpow _

def tr (v : V) : Aff A := ⟨Equiv.addRight v, 0, v, fun x => by simp [mat]⟩

lemma tr_apply (v x : V) : (tr A v).1 x = x + v := rfl

def lin : Aff A :=
  ⟨Equiv.ofBijective (fun x => mat A 1 *ᵥ x) (Finite.injective_iff_bijective.mp (by
    intro x y h
    have := congrArg (fun z => ((A⁻¹).val) *ᵥ z) h
    simpa [mat, Matrix.mulVec_mulVec] using this)), 1, 0, fun x => by simp⟩

lemma lin_apply (x : V) : (lin A).1 x = mat A 1 *ᵥ x := rfl

/-- The translations. -/
def Tr : Subgroup (Aff A) where
  carrier := {g | ∃ v : V, g = tr A v}
  one_mem' := ⟨0, Subtype.ext (Equiv.ext fun x => (add_zero x).symm)⟩
  mul_mem' := by
    rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
    refine ⟨v + w, Subtype.ext (Equiv.ext fun x => ?_)⟩
    show x + w + v = x + (v + w)
    rw [add_assoc, add_comm w v]
  inv_mem' := by
    rintro _ ⟨v, rfl⟩
    refine ⟨-v, inv_eq_of_mul_eq_one_right (Subtype.ext (Equiv.ext fun x => ?_))⟩
    show x + -v + v = x
    abel

lemma tr_mul (v w : V) : tr A v * tr A w = tr A (v + w) := by
  refine Subtype.ext (Equiv.ext fun x => ?_)
  show x + w + v = x + (v + w)
  rw [add_assoc, add_comm w v]

lemma tr_inj : Function.Injective (tr A) := by
  intro v w h
  have := congrArg (fun g : Aff A => g.1 0) h
  simpa [tr_apply] using this

lemma conj_tr (g : Aff A) {k : ℕ} {u : V} (hg : ∀ x, g.1 x = mat A k *ᵥ x + u) (v : V) :
    g * tr A v * g⁻¹ = tr A (mat A k *ᵥ v) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine Subtype.ext (Equiv.ext fun x => ?_)
  show g.1 (x + v) = g.1 x + mat A k *ᵥ v
  rw [hg, hg, Matrix.mulVec_add]
  abel

def Inv (W : Submodule (ZMod p) V) : Prop := ∀ w ∈ W, mat A 1 *ᵥ w ∈ W

lemma inv_pow {W : Submodule (ZMod p) V} (hW : Inv A W) (k : ℕ) : ∀ w ∈ W, mat A k *ᵥ w ∈ W := by
  induction k with
  | zero => intro w hw; simpa [mat] using hw
  | succ k ih =>
    intro w hw
    have : mat A (k + 1) *ᵥ w = mat A k *ᵥ (mat A 1 *ᵥ w) := by
      rw [Matrix.mulVec_mulVec]; simp [mat, pow_succ]
    rw [this]
    exact ih _ (hW w hw)

/-- The translations by the elements of `W`. -/
def sub (W : Submodule (ZMod p) V) : Subgroup (Aff A) where
  carrier := {g | ∃ v ∈ W, g = tr A v}
  one_mem' := ⟨0, zero_mem _, Subtype.ext (Equiv.ext fun x => (add_zero x).symm)⟩
  mul_mem' := by
    rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨v + w, add_mem hv hw, tr_mul A v w⟩
  inv_mem' := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨-v, neg_mem hv, inv_eq_of_mul_eq_one_right ?_⟩
    rw [tr_mul, add_neg_cancel]
    exact Subtype.ext (Equiv.ext fun x => add_zero x)

lemma mem_sub_tr (W : Submodule (ZMod p) V) (v : V) : tr A v ∈ sub A W ↔ v ∈ W := by
  constructor
  · rintro ⟨w, hw, h⟩; exact tr_inj A h ▸ hw
  · exact fun h => ⟨v, h, rfl⟩

lemma sub_top : sub A ⊤ = Tr A := by
  ext g
  constructor
  · rintro ⟨v, _, rfl⟩; exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩; exact ⟨v, trivial, rfl⟩

lemma sub_bot : sub A ⊥ = ⊥ := by
  rw [eq_bot_iff]
  rintro g ⟨v, hv, rfl⟩
  rw [Submodule.mem_bot] at hv
  subst hv
  rw [Subgroup.mem_bot]
  exact Subtype.ext (Equiv.ext fun x => add_zero x)

lemma sub_inj : Function.Injective (sub A) := by
  intro W W' h
  ext v
  rw [← mem_sub_tr A, ← mem_sub_tr A, h]

lemma sub_normal_iff (W : Submodule (ZMod p) V) : (sub A W).Normal ↔ Inv A W := by
  constructor
  · intro h w hw
    have := h.conj_mem _ ((mem_sub_tr A W w).mpr hw) (lin A)
    rw [conj_tr A (lin A) (k := 1) (u := 0) (fun x => by rw [add_zero]; rfl)] at this
    exact (mem_sub_tr A W _).mp this
  · intro h
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨k, u, hg⟩ := g.2
    rw [conj_tr A g hg]
    exact (mem_sub_tr A W _).mpr (inv_pow A h k v hv)

lemma le_Tr_eq_sub (M : Subgroup (Aff A)) (hM : M ≤ Tr A) : ∃ W, M = sub A W := by
  let S : AddSubgroup V :=
    { carrier := {v | tr A v ∈ M}
      zero_mem' := by
        have : tr A 0 = 1 := Subtype.ext (Equiv.ext fun x => add_zero x)
        show tr A 0 ∈ M
        rw [this]; exact one_mem _
      add_mem' := fun {a b} ha hb => by
        show tr A (a + b) ∈ M
        rw [← tr_mul]; exact mul_mem ha hb
      neg_mem' := fun {a} ha => by
        have : tr A (-a) = (tr A a)⁻¹ := by
          refine (inv_eq_of_mul_eq_one_right ?_).symm
          rw [tr_mul, add_neg_cancel]
          exact Subtype.ext (Equiv.ext fun x => add_zero x)
        show tr A (-a) ∈ M
        rw [this]; exact inv_mem ha }
  refine ⟨AddSubgroup.toZModSubmodule p S, ?_⟩
  ext g
  constructor
  · intro hg
    obtain ⟨v, rfl⟩ := hM hg
    exact ⟨v, hg, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact hv

def MinNormal {G : Type*} [Group G] (N : Subgroup G) : Prop :=
  N.Normal ∧ N ≠ ⊥ ∧ ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N

lemma Tr_normal : (Tr A).Normal := by
  rw [← sub_top, sub_normal_iff]
  exact fun _ _ => trivial

lemma minimal_iff (hn : n ≠ 0) :
    MinNormal (Tr A) ↔ ∀ W : Submodule (ZMod p) V, Inv A W → W = ⊥ ∨ W = ⊤ := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  constructor
  · rintro ⟨_, _, h⟩ W hW
    have hle : sub A W ≤ Tr A := by
      rintro g ⟨v, _, rfl⟩; exact ⟨v, rfl⟩
    rcases h _ ((sub_normal_iff A W).mpr hW) hle with h | h
    · exact Or.inl (sub_inj A (by rw [h, sub_bot]))
    · exact Or.inr (sub_inj A (by rw [h, sub_top]))
  · intro h
    refine ⟨Tr_normal A, ?_, fun M hM hle => ?_⟩
    · rw [← sub_top, ← sub_bot A]
      exact fun e => top_ne_bot (sub_inj A e)
    · obtain ⟨W, rfl⟩ := le_Tr_eq_sub A M hle
      rcases h W ((sub_normal_iff A W).mp hM) with rfl | rfl
      · exact Or.inl (sub_bot A)
      · exact Or.inr (sub_top A)

def Eig : Prop := ∃ v : V, v ≠ 0 ∧ ∃ l : ZMod p, mat A 1 *ᵥ v = l • v

lemma line_inv {v : V} {l : ZMod p} (h : mat A 1 *ᵥ v = l • v) :
    Inv A (Submodule.span (ZMod p) {v}) := by
  intro w hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [Matrix.mulVec_smul, h]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))

lemma no_inv_has_no_eig (hn : 2 ≤ n)
    (h : ∀ W : Submodule (ZMod p) V, Inv A W → W = ⊥ ∨ W = ⊤) : ¬ Eig A := by
  rintro ⟨v, hv, l, hl⟩
  rcases h _ (line_inv A hl) with h | h
  · exact hv (Submodule.span_singleton_eq_bot.mp h)
  · have := finrank_span_singleton (K := ZMod p) hv
    rw [h, finrank_top, Module.finrank_fin_fun] at this
    omega

lemma eig_of_line {W : Submodule (ZMod p) V} (hW : Inv A W)
    (h1 : Module.finrank (ZMod p) W = 1) : Eig A := by
  obtain ⟨⟨v, hv⟩, hv0, hall⟩ := finrank_eq_one_iff'.mp h1
  refine ⟨v, fun h => hv0 (Subtype.ext h), ?_⟩
  obtain ⟨c, hc⟩ := hall ⟨_, hW v hv⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

lemma finrank_proper {W : Submodule (ZMod p) V} (h0 : W ≠ ⊥) (h1 : W ≠ ⊤) :
    0 < Module.finrank (ZMod p) W ∧ Module.finrank (ZMod p) W < n := by
  refine ⟨Nat.pos_of_ne_zero fun h => h0 (Submodule.finrank_eq_zero.mp h), ?_⟩
  have := Submodule.finrank_lt h1
  rwa [Module.finrank_fin_fun] at this

lemma inv_iff_no_eig_two (A : GL (Fin 2) (ZMod p)) :
    (∀ W : Submodule (ZMod p) (Fin 2 → ZMod p), Inv A W → W = ⊥ ∨ W = ⊤) ↔ ¬ Eig A := by
  refine ⟨no_inv_has_no_eig A le_rfl, fun h W hW => ?_⟩
  by_contra hc
  rw [not_or] at hc
  have := finrank_proper hc.1 hc.2
  exact h (eig_of_line A hW (by omega))

lemma inv_of_no_eig_three (A : GL (Fin 3) (ZMod p)) (h : ¬ Eig A) :
    ∀ W : Submodule (ZMod p) (Fin 3 → ZMod p), Inv A W → W = ⊥ ∨ W = ⊤ := by
  intro W hW
  by_contra hc
  rw [not_or] at hc
  have hr := finrank_proper hc.1 hc.2
  rcases (show Module.finrank (ZMod p) W = 1 ∨ Module.finrank (ZMod p) W = 2 by omega) with h1 | h2
  · exact h (eig_of_line A hW h1)
  obtain ⟨u, hu⟩ : ∃ u, u ∉ W := by
    by_contra hh
    push Not at hh
    exact hc.2 (Submodule.eq_top_iff'.mpr hh)
  have htop : W ⊔ Submodule.span (ZMod p) {u} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hlt : W < W ⊔ Submodule.span (ZMod p) {u} :=
      lt_of_le_of_ne le_sup_left fun e =>
        hu (e ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self u))
    have h3 := Submodule.finrank_lt_finrank_of_lt hlt
    have h4 := Submodule.finrank_le (W ⊔ Submodule.span (ZMod p) {u})
    rw [Module.finrank_fin_fun] at h4 ⊢
    omega
  have hsplit : ∀ x : Fin 3 → ZMod p, ∃ w ∈ W, ∃ c : ZMod p, x = w + c • u := by
    intro x
    have : x ∈ W ⊔ Submodule.span (ZMod p) {u} := htop ▸ Submodule.mem_top
    obtain ⟨w, hw, z, hz, e⟩ := Submodule.mem_sup.mp this
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨w, hw, c, e.symm⟩
  obtain ⟨w0, hw0, l, hl⟩ := hsplit (mat A 1 *ᵥ u)
  let T : (Fin 3 → ZMod p) →ₗ[ZMod p] (Fin 3 → ZMod p) := (mat A 1).mulVecLin - l • LinearMap.id
  have hT : ∀ x, T x = mat A 1 *ᵥ x - l • x := fun x => rfl
  have hrange : ∀ x, T x ∈ W := by
    intro x
    obtain ⟨w, hw, c, rfl⟩ := hsplit x
    have : T (w + c • u) = (mat A 1 *ᵥ w - l • w) + c • w0 := by
      rw [hT, Matrix.mulVec_add, Matrix.mulVec_smul, hl]
      module
    rw [this]
    exact add_mem (sub_mem (hW w hw) (Submodule.smul_mem _ _ hw)) (Submodule.smul_mem _ _ hw0)
  have hni : ¬ Function.Injective T := by
    intro hi
    obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp hi) u
    exact hu (hx ▸ hrange x)
  rw [← LinearMap.ker_eq_bot] at hni
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hni
  exact h ⟨v, hv0, l, sub_eq_zero.mp ((hT v).symm.trans hv)⟩

lemma eig_iff_root (A : GL (Fin 2) (ZMod p)) :
    Eig A ↔ ∃ l : ZMod p, l ^ 2 - (mat A 1).trace * l + (mat A 1).det = 0 := by
  have key : ∀ l : ZMod p, (mat A 1 - l • 1).det = l ^ 2 - (mat A 1).trace * l + (mat A 1).det := by
    intro l
    simp [det_fin_two, trace_fin_two]
    ring
  have hv : ∀ (l : ZMod p) (v : Fin 2 → ZMod p),
      (mat A 1 - l • 1) *ᵥ v = 0 ↔ mat A 1 *ᵥ v = l • v := by
    intro l v
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  constructor
  · rintro ⟨v, hv0, l, hl⟩
    refine ⟨l, ?_⟩
    rw [← key]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, (hv l v).mpr hl⟩
  · rintro ⟨l, hl⟩
    rw [← key] at hl
    obtain ⟨v, hv0, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hl
    exact ⟨v, hv0, l, (hv l v).mp h⟩

lemma card_Aff : Nat.card (Aff A) = p ^ n * orderOf A := by
  let f : Fin (orderOf A) × V → Aff A := fun z =>
    ⟨Equiv.ofBijective (fun x => mat A z.1 *ᵥ x + z.2) (Finite.injective_iff_bijective.mp (by
      intro x y h
      have := congrArg (fun w => (((A ^ (z.1 : ℕ))⁻¹).val) *ᵥ w)
        (add_right_cancel h)
      simpa [mat, Matrix.mulVec_mulVec] using this)), z.1, z.2, fun x => rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨k, v⟩ ⟨l, w⟩ h
      have h' : ∀ x, mat A k *ᵥ x + v = mat A l *ᵥ x + w := fun x =>
        congrArg (fun g : Aff A => g.1 x) h
      have hvw : v = w := by simpa using h' 0
      have hm : mat A k = mat A l := by
        apply Matrix.ext_of_mulVec_single
        intro i
        have := h' (Pi.single i 1)
        rw [hvw] at this
        exact add_right_cancel this
      have hu : A ^ (k : ℕ) = A ^ (l : ℕ) := Units.ext hm
      have : k = l := Fin.ext (pow_injOn_Iio_orderOf k.2 l.2 hu)
      rw [this, hvw]
    · rintro ⟨g, k, v, hg⟩
      refine ⟨(⟨k % orderOf A, Nat.mod_lt _ (orderOf_pos A)⟩, v), ?_⟩
      refine Subtype.ext (Equiv.ext fun x => ?_)
      show mat A (k % orderOf A) *ᵥ x + v = g x
      rw [hg]
      simp only [mat, pow_mod_orderOf]
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, Nat.card_fin, Nat.card_fun,
    Nat.card_zmod, Nat.card_fin, mul_comm]

lemma generated : Subgroup.closure ((Tr A : Set (Aff A)) ∪ {lin A}) = ⊤ := by
  rw [eq_top_iff]
  rintro g -
  obtain ⟨k, v, hg⟩ := g.2
  have hpow : ∀ (m : ℕ) (x : V), ((lin A) ^ m).1 x = mat A m *ᵥ x := by
    intro m
    induction m with
    | zero => intro x; simp [mat]
    | succ m ih =>
      intro x
      rw [pow_succ]
      show ((lin A) ^ m).1 ((lin A).1 x) = _
      rw [ih, lin_apply, Matrix.mulVec_mulVec]
      simp [mat, pow_succ]
  have : g = tr A v * (lin A) ^ k := by
    refine Subtype.ext (Equiv.ext fun x => ?_)
    show g.1 x = ((lin A) ^ k).1 x + v
    rw [hpow, hg]
  rw [this]
  exact mul_mem (Subgroup.subset_closure (Or.inl ⟨v, rfl⟩))
    (pow_mem (Subgroup.subset_closure (Or.inr rfl)) k)

lemma kernel_form : ∃ π : Aff A →* GL (Fin n) (ZMod p), π.ker = Tr A ∧
    ∀ (g : Aff A) (k : ℕ) (v : V), (∀ x, g.1 x = mat A k *ᵥ x + v) → π g = A ^ k := by
  have uniq : ∀ (g : Aff A) (k l : ℕ) (v w : V), (∀ x, g.1 x = mat A k *ᵥ x + v) →
      (∀ x, g.1 x = mat A l *ᵥ x + w) → A ^ k = A ^ l := by
    intro g k l v w h1 h2
    have hvw : v = w := by simpa using (h1 0).symm.trans (h2 0)
    refine Units.ext (Matrix.ext_of_mulVec_single fun i => ?_)
    have := (h1 (Pi.single i 1)).symm.trans (h2 (Pi.single i 1))
    rw [hvw] at this
    exact add_right_cancel this
  choose k v h using fun g : Aff A => g.2
  have mul : ∀ a b : Aff A, A ^ k (a * b) = A ^ k a * A ^ k b := by
    intro a b
    rw [← pow_add]
    refine uniq (a * b) _ _ _ (mat A (k a) *ᵥ v b + v a) (h (a * b)) (fun x => ?_)
    show a.1 (b.1 x) = _
    rw [h b, h a, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]
    simp [mat, pow_add]
  let π : Aff A →* GL (Fin n) (ZMod p) := MonoidHom.mk' (fun g => A ^ k g) mul
  have hπ : ∀ (g : Aff A) (l : ℕ) (w : V), (∀ x, g.1 x = mat A l *ᵥ x + w) → π g = A ^ l :=
    fun g l w hg => uniq g _ _ _ _ (h g) hg
  refine ⟨π, ?_, hπ⟩
  ext g
  constructor
  · intro hg
    have h1 : A ^ k g = 1 := hg
    refine ⟨v g, Subtype.ext (Equiv.ext fun x => ?_)⟩
    rw [h g x]
    show mat A (k g) *ᵥ x + v g = x + v g
    rw [mat, h1, Units.val_one, Matrix.one_mulVec]
  · rintro ⟨w, rfl⟩
    rw [MonoidHom.mem_ker, hπ (tr A w) 0 w (fun x => by simp [mat, tr_apply]), pow_zero]

lemma zpowers_tr (v : V) (W : Submodule (ZMod p) V) (hW : W = Submodule.span (ZMod p) {v}) :
    Subgroup.zpowers (tr A v) = sub A W := by
  subst hW
  apply le_antisymm
  · rw [Subgroup.zpowers_le, mem_sub_tr]
    exact Submodule.mem_span_singleton_self v
  · rintro g ⟨w, hw, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hpow : ∀ m : ℕ, tr A v ^ m = tr A (m • v) := by
      intro m
      induction m with
      | zero => rw [pow_zero, zero_smul]; exact Subtype.ext (Equiv.ext fun x => (add_zero x).symm)
      | succ m ih => rw [pow_succ, ih, tr_mul, succ_nsmul]
    have : c • v = c.val • v := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    rw [this, ← hpow]
    exact pow_mem (Subgroup.mem_zpowers _) _

lemma card_line_group (v : V) (hv : v ≠ 0) : Nat.card (Subgroup.zpowers (tr A v)) = p := by
  have hpow : ∀ m : ℕ, tr A v ^ m = tr A (m • v) := by
    intro m
    induction m with
    | zero => rw [pow_zero, zero_smul]; exact Subtype.ext (Equiv.ext fun x => (add_zero x).symm)
    | succ m ih => rw [pow_succ, ih, tr_mul, succ_nsmul]
  have h0 : tr A 0 = 1 := Subtype.ext (Equiv.ext fun x => add_zero x)
  rw [Nat.card_zpowers]
  apply orderOf_eq_prime
  · rw [hpow, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul, h0]
  · intro h
    exact hv (tr_inj A (h.trans h0.symm))

end Affine

def Aswap : GL (Fin 2) (ZMod 2) := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide, by decide⟩
def Ac : GL (Fin 2) (ZMod 2) := ⟨!![0, 1; 1, 1], !![1, 1; 1, 0], by decide, by decide⟩
def A3 : GL (Fin 2) (ZMod 3) := ⟨!![0, -1; 1, 0], !![0, 1; -1, 0], by decide, by decide⟩
instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
def A5 : GL (Fin 2) (ZMod 5) := ⟨!![0, -1; 1, 0], !![0, 1; -1, 0], by decide, by decide⟩
def Ablock : GL (Fin 4) (ZMod 2) :=
  ⟨!![0, 1, 0, 0; 1, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 1],
    !![1, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 1; 0, 0, 1, 0], by decide, by decide⟩
def A7 : GL (Fin 3) (ZMod 2) :=
  ⟨!![0, 0, 1; 1, 0, 1; 0, 1, 0], !![1, 1, 0; 0, 0, 1; 1, 0, 0], by decide, by decide⟩

lemma mat_one {p n : ℕ} [Fact p.Prime] (A : GL (Fin n) (ZMod p)) :
    mat A 1 = (A : Matrix (Fin n) (Fin n) (ZMod p)) := by simp [mat]

/-- `x.tech.do-linear-algebra-over-fp.16.solution` -/
theorem affine_translations :
    -- set-up
    (∀ (p n : ℕ) [Fact p.Prime] (A : GL (Fin n) (ZMod p)),
      (∃ π : Aff A →* GL (Fin n) (ZMod p), π.ker = Tr A ∧
        ∀ (g : Aff A) (k : ℕ) (v : Fin n → ZMod p), (∀ x, g.1 x = mat A k *ᵥ x + v) → π g = A ^ k) ∧
      (Tr A).Normal ∧
      (∀ v, lin A * tr A v * (lin A)⁻¹ = tr A (mat A 1 *ᵥ v)) ∧
      (∀ v w, tr A v * tr A w = tr A w * tr A v) ∧
      Subgroup.closure ((Tr A : Set (Aff A)) ∪ {lin A}) = ⊤ ∧
      (∀ W : Submodule (ZMod p) (Fin n → ZMod p),
        (sub A W).Normal ↔ W.map (mat A 1).mulVecLin = W) ∧
      (∀ M : Subgroup (Aff A), M ≤ Tr A → ∃ W, M = sub A W) ∧
      Nat.card (Aff A) = p ^ n * orderOf A ∧
      (n ≠ 0 → (MinNormal (Tr A) ↔ ∀ W : Submodule (ZMod p) (Fin n → ZMod p),
        Inv A W → W = ⊥ ∨ W = ⊤))) ∧
    -- (b)
    (∀ (p : ℕ) [Fact p.Prime] (A : GL (Fin 2) (ZMod p)),
      (MinNormal (Tr A) ↔ ¬ Eig A) ∧
      (MinNormal (Tr A) ↔ ¬ ∃ l : ZMod p, l ^ 2 - (mat A 1).trace * l + (mat A 1).det = 0)) ∧
    -- (a)
    (¬ MinNormal (Tr Aswap) ∧ Nat.card (Aff Aswap) = 8 ∧
      (Subgroup.zpowers (tr Aswap ![1, 1])).Normal) ∧
    (MinNormal (Tr Ac) ∧ Nat.card (Aff Ac) = 12) ∧
    (MinNormal (Tr A3) ∧ Nat.card (Aff A3) = 36) ∧
    (¬ MinNormal (Tr A5) ∧ (mat A5 1 *ᵥ ![1, 2] = (3 : ZMod 5) • ![1, 2]) ∧
      (Subgroup.zpowers (tr A5 ![1, 2])).Normal ∧
      Nat.card (Subgroup.zpowers (tr A5 ![1, 2])) = 5) ∧
    -- (c)
    (¬ Eig Ablock ∧ ¬ MinNormal (Tr Ablock) ∧
      ∃ W : Submodule (ZMod 2) (Fin 4 → ZMod 2), Inv Ablock W ∧ W ≠ ⊥ ∧ W ≠ ⊤ ∧
        Pi.single 0 1 ∈ W ∧ Pi.single 1 1 ∈ W ∧ (sub Ablock W).Normal ∧
        sub Ablock W ≤ Tr Ablock ∧ Nat.card (sub Ablock W) = 4) ∧
    -- dimension three
    (∀ (p : ℕ) [Fact p.Prime] (A : GL (Fin 3) (ZMod p)), MinNormal (Tr A) ↔ ¬ Eig A) ∧
    (MinNormal (Tr A7) ∧ Nat.card (Aff A7) = 56 ∧ mat A7 1 ^ 3 + mat A7 1 + 1 = 0) := by
  have two : ∀ (p : ℕ) [Fact p.Prime] (A : GL (Fin 2) (ZMod p)), MinNormal (Tr A) ↔ ¬ Eig A :=
    fun p _ A => (minimal_iff A two_ne_zero).trans (inv_iff_no_eig_two A)
  have three : ∀ (p : ℕ) [Fact p.Prime] (A : GL (Fin 3) (ZMod p)), MinNormal (Tr A) ↔ ¬ Eig A :=
    fun p _ A => (minimal_iff A three_ne_zero).trans
      ⟨no_inv_has_no_eig A (by norm_num), inv_of_no_eig_three A⟩
  have line : ∀ (p n : ℕ) [Fact p.Prime] (A : GL (Fin n) (ZMod p)) (v : Fin n → ZMod p)
      (l : ZMod p), mat A 1 *ᵥ v = l • v → (Subgroup.zpowers (tr A v)).Normal := by
    intro p n _ A v l h
    rw [zpowers_tr A v _ rfl, sub_normal_iff]
    exact line_inv A h
  have esw : mat Aswap 1 *ᵥ ![1, 1] = (1 : ZMod 2) • ![1, 1] := by rw [mat_one]; decide
  have e5 : mat A5 1 *ᵥ ![1, 2] = (3 : ZMod 5) • ![1, 2] := by rw [mat_one]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, three, ?_⟩
  · intro p n _ A
    refine ⟨kernel_form A, Tr_normal A, fun v => ?_, fun v w => ?_, generated A, fun W => ?_,
      le_Tr_eq_sub A, card_Aff A, minimal_iff A⟩
    · exact conj_tr A (lin A) (k := 1) (u := 0) (fun x => by rw [add_zero]; rfl) v
    · rw [tr_mul, tr_mul, add_comm]
    · rw [sub_normal_iff]
      constructor
      · intro h
        have hle : W.map (mat A 1).mulVecLin ≤ W := by
          rintro _ ⟨w, hw, rfl⟩; exact h w hw
        refine Submodule.eq_of_le_of_finrank_eq hle ?_
        have hinj : Function.Injective (mat A 1).mulVecLin := by
          intro x y e
          have := congrArg (fun z => ((A⁻¹).val) *ᵥ z) e
          simpa [mat, Matrix.mulVec_mulVec] using this
        exact (Submodule.equivMapOfInjective _ hinj W).finrank_eq.symm
      · intro h w hw
        rw [← h]
        exact ⟨w, hw, rfl⟩
  · intro p _ A
    exact ⟨two p A, (two p A).trans (not_congr (eig_iff_root A))⟩
  · have hv : (![1, 1] : Fin 2 → ZMod 2) ≠ 0 := by decide
    refine ⟨fun h => (two 2 Aswap).mp h ⟨_, hv, _, esw⟩, ?_, line 2 2 Aswap _ _ esw⟩
    have h2 : orderOf Aswap = 2 := orderOf_eq_prime (Units.ext (by decide)) (fun h => by
      have := congrArg (fun u : GL (Fin 2) (ZMod 2) => (u : Matrix (Fin 2) (Fin 2) (ZMod 2))) h
      revert this; decide)
    rw [card_Aff, h2]; rfl
  · refine ⟨(two 2 Ac).mpr ?_, ?_⟩
    · rintro ⟨v, hv, l, hl⟩
      rw [mat_one] at hl
      revert v l
      decide
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have h3 : orderOf Ac = 3 := orderOf_eq_prime (Units.ext (by decide)) (fun h => by
        have := congrArg (fun u : GL (Fin 2) (ZMod 2) => (u : Matrix (Fin 2) (Fin 2) (ZMod 2))) h
        revert this; decide)
      rw [card_Aff, h3]; rfl
  · refine ⟨(two 3 A3).mpr ?_, ?_⟩
    · rintro ⟨v, hv, l, hl⟩
      rw [mat_one] at hl
      revert v l
      decide
    · have h4 : orderOf A3 = 4 := by
        have h := orderOf_eq_prime_pow (p := 2) (n := 1) (x := A3)
          (fun h => by
            have := congrArg (fun u : GL (Fin 2) (ZMod 3) => (u : Matrix (Fin 2) (Fin 2) (ZMod 3))) h
            revert this; decide)
          (Units.ext (by decide))
        exact h
      rw [card_Aff, h4]; rfl
  · have hv : (![1, 2] : Fin 2 → ZMod 5) ≠ 0 := by decide
    exact ⟨fun h => (two 5 A5).mp h ⟨_, hv, _, e5⟩, e5, line 5 2 A5 _ _ e5,
      card_line_group A5 _ hv⟩
  · have hne : ¬ Eig Ablock := by
      rintro ⟨v, hv, l, hl⟩
      rw [mat_one] at hl
      revert v l
      decide
    let W : Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
      Submodule.span (ZMod 2) {Pi.single 0 1, Pi.single 1 1}
    have m0 : (Pi.single 0 1 : Fin 4 → ZMod 2) ∈ W := Submodule.subset_span (Or.inl rfl)
    have m1 : (Pi.single 1 1 : Fin 4 → ZMod 2) ∈ W := Submodule.subset_span (Or.inr rfl)
    have hW : Inv Ablock W := by
      intro w hw
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hw
      have h0 : mat Ablock 1 *ᵥ Pi.single 0 1 = Pi.single 1 1 := by rw [mat_one]; decide
      have h1 : mat Ablock 1 *ᵥ Pi.single 1 1 = Pi.single 0 1 + Pi.single 1 1 := by
        rw [mat_one]; decide
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h0, h1]
      exact add_mem (W.smul_mem _ m1) (W.smul_mem _ (add_mem m0 m1))
    have hb : W ≠ ⊥ := fun h => by
      rw [h, Submodule.mem_bot] at m0
      exact absurd (congrFun m0 0) (by decide)
    have ht : W ≠ ⊤ := fun h => by
      have : (Pi.single 2 1 : Fin 4 → ZMod 2) ∈ W := h ▸ Submodule.mem_top
      obtain ⟨a, b, e⟩ := Submodule.mem_span_pair.mp this
      have := congrFun e 2
      simp at this
    refine ⟨hne, fun h => ?_, W, hW, hb, ht, m0, m1, (sub_normal_iff _ _).mpr hW, ?_, ?_⟩
    · rcases (minimal_iff Ablock four_ne_zero).mp h W hW with h | h
      exacts [hb h, ht h]
    · rintro g ⟨v, _, rfl⟩; exact ⟨v, rfl⟩
    · have hli : LinearIndependent (ZMod 2)
          ![(Pi.single 0 1 : Fin 4 → ZMod 2), Pi.single 1 1] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        rw [Fin.sum_univ_two] at hg
        fin_cases i
        · simpa using congrFun hg 0
        · simpa using congrFun hg 1
      have hfr : Module.finrank (ZMod 2) W = 2 := by
        have h := finrank_span_eq_card hli
        rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
          Set.singleton_union, Fintype.card_fin] at h
        exact h
      have e : W ≃ sub Ablock W := Equiv.ofBijective
        (fun w => ⟨tr Ablock w.1, w.1, w.2, rfl⟩) ⟨fun a b h => Subtype.ext
          (tr_inj _ (congrArg Subtype.val h)), fun ⟨g, v, hv, hg⟩ => ⟨⟨v, hv⟩, Subtype.ext hg.symm⟩⟩
      rw [← Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod 2), hfr, Nat.card_zmod]
      rfl
  · refine ⟨(three 2 A7).mpr ?_, ?_, by rw [mat_one]; decide⟩
    · rintro ⟨v, hv, l, hl⟩
      rw [mat_one] at hl
      revert v l
      decide
    · have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
      have h7 : orderOf A7 = 7 := orderOf_eq_prime (Units.ext (by decide)) (fun h => by
        have := congrArg (fun u : GL (Fin 3) (ZMod 2) => (u : Matrix (Fin 3) (Fin 3) (ZMod 2))) h
        revert this; decide)
      rw [card_Aff, h7]; rfl

end Arche.Lessons.Sol.L8.B72
