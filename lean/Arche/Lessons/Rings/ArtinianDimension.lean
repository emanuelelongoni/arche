import Arche.Lessons.Rings.ArtinianTests

namespace Arche.ArtinianDimension
noncomputable section

open Module

section Vector
variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V]

theorem finiteChains (h : FiniteDimensional K V) : IsNoetherian K V ∧ IsArtinian K V := by
  let d : Submodule K V → Fin (finrank K V + 1) :=
    fun S => ⟨finrank K S, Nat.lt_succ_of_le S.finrank_le⟩
  have strictly : StrictMono d := fun _ _ hst => Submodule.finrank_lt_finrank_of_lt hst
  exact ⟨isNoetherian_iff.mpr strictly.wellFoundedGT, strictly.wellFoundedLT⟩

theorem infiniteChains (h : ¬ FiniteDimensional K V) :
    ∃ v : ℕ → V, LinearIndependent K v ∧
      StrictMono (fun n : ℕ => Submodule.span K (v '' Set.Iio n)) ∧
      StrictAnti (fun n : ℕ => Submodule.span K (v '' Set.Ici n)) := by
  let B := Module.Free.chooseBasis K V
  have : Infinite (Module.Free.ChooseBasisIndex K V) :=
    ⟨fun hfin => h B.finiteDimensional_of_finite⟩
  let e := Infinite.natEmbedding (Module.Free.ChooseBasisIndex K V)
  let v : ℕ → V := B ∘ e
  have ind : LinearIndependent K v := B.linearIndependent.comp e e.injective
  refine ⟨v,ind,?_,?_⟩
  · intro i j hij
    refine lt_of_le_not_ge (Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hij.le))) ?_
    intro hle
    exact ind.notMem_span_image (s := Set.Iio i) (x := i) (lt_irrefl i)
      (hle (Submodule.subset_span (Set.mem_image_of_mem v (show i ∈ Set.Iio j from hij))))
  · intro i j hij
    refine lt_of_le_not_ge (Submodule.span_mono (Set.image_mono (Set.Ici_subset_Ici.mpr hij.le))) ?_
    intro hle
    exact ind.notMem_span_image (s := Set.Ici j) (x := i) hij.not_ge
      (hle (Submodule.subset_span (Set.mem_image_of_mem v Set.self_mem_Ici)))

theorem dimension :
    (FiniteDimensional K V ↔ IsNoetherian K V) ∧
    (FiniteDimensional K V ↔ IsArtinian K V) ∧ (IsNoetherian K V ↔ IsArtinian K V) := by
  have acc : FiniteDimensional K V ↔ IsNoetherian K V := by
    refine ⟨fun h => (finiteChains K V h).1, fun h => ?_⟩
    by_contra hf
    obtain ⟨_,_,strict,_⟩ := infiniteChains K V hf
    have := isNoetherian_iff.mp h
    exact not_strictMono_of_wellFoundedGT _ strict
  have dcc : FiniteDimensional K V ↔ IsArtinian K V := by
    refine ⟨fun h => (finiteChains K V h).2, fun h => ?_⟩
    by_contra hf
    obtain ⟨_,_,_,strict⟩ := infiniteChains K V hf
    have : WellFoundedLT (Submodule K V) := h
    exact not_strictAnti_of_wellFoundedLT _ strict
  exact ⟨acc,dcc,acc.symm.trans dcc⟩

end Vector

variable {R : Type*} [CommRing R] (M I : Ideal R)

def Compatible : Prop :=
  ∀ r s : R, Ideal.Quotient.mk M r = Ideal.Quotient.mk M s → ∀ x : I, r • x = s • x

theorem wellDefined :
    (Compatible M I ↔ M ≤ Module.annihilator R I) ∧
    (M ≤ Module.annihilator R I ↔ M * I = ⊥) ∧
    (Compatible M I ↔ M * I = ⊥) := by
  have h : Compatible M I ↔ M ≤ Module.annihilator R I := by
    constructor
    · intro compat r hr
      apply Module.mem_annihilator.mpr
      intro x
      have eq := compat r 0 (by rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact hr) x
      simpa using eq
    · intro ann r s hrs x
      have e := Module.mem_annihilator.mp (ann (Ideal.Quotient.eq.mp hrs)) x
      rwa [sub_smul, sub_eq_zero] at e
  have h' : M ≤ Module.annihilator R I ↔ M * I = ⊥ := by
    constructor
    · intro ann
      refine le_bot_iff.mp (Ideal.mul_le.mpr ?_)
      intro m hm x hx
      exact congrArg Subtype.val (Module.mem_annihilator.mp (ann hm) ⟨x,hx⟩)
    · intro eq m hm
      apply Module.mem_annihilator.mpr
      intro x
      apply Subtype.ext
      have hx := Ideal.mul_mem_mul hm x.property
      rw [eq] at hx
      exact hx
  exact ⟨h,h',h.trans h'⟩

def act (q : R ⧸ M) (x : I) : I :=
  (Ideal.Quotient.mk_surjective (I := M) q).choose • x

theorem act_mk (h : M * I = ⊥) (r : R) (x : I) :
    act M I (Ideal.Quotient.mk M r) x = r • x :=
  (wellDefined M I).2.2.mpr h _ _
    (Ideal.Quotient.mk_surjective (I := M) (Ideal.Quotient.mk M r)).choose_spec x

theorem actionLaws (h : M * I = ⊥) :
    (∀ r : R, ∀ x : I, act M I (Ideal.Quotient.mk M r) x = r • x) ∧
    (∀ x : I, act M I 1 x = x) ∧
    (∀ q t x, act M I (q*t) x = act M I q (act M I t x)) ∧
    (∀ q t x, act M I (q+t) x = act M I q x + act M I t x) ∧
    (∀ q x y, act M I q (x+y) = act M I q x + act M I q y) ∧
    (∀ x, act M I 0 x = 0) ∧ (∀ q, act M I q 0 = 0) := by
  have a := act_mk M I h
  have surj := Ideal.Quotient.mk_surjective (I := M)
  refine ⟨a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [← map_one (Ideal.Quotient.mk M), a, one_smul]
  · intro q t x
    obtain ⟨r,rfl⟩ := surj q
    obtain ⟨s,rfl⟩ := surj t
    rw [← map_mul, a, a, a, mul_smul]
  · intro q t x
    obtain ⟨r,rfl⟩ := surj q
    obtain ⟨s,rfl⟩ := surj t
    rw [← map_add, a, a, a, add_smul]
  · intro q x y
    obtain ⟨r,rfl⟩ := surj q
    rw [a,a,a,smul_add]
  · intro x
    rw [← map_zero (Ideal.Quotient.mk M), a, zero_smul]
  · intro q
    obtain ⟨r,rfl⟩ := surj q
    rw [a,smul_zero]

abbrev residueModule (h : M * I = ⊥) : Module (R ⧸ M) I where
  smul := act M I
  one_smul := (actionLaws M I h).2.1
  mul_smul := (actionLaws M I h).2.2.1
  add_smul := (actionLaws M I h).2.2.2.1
  smul_add := (actionLaws M I h).2.2.2.2.1
  zero_smul := (actionLaws M I h).2.2.2.2.2.1
  smul_zero := (actionLaws M I h).2.2.2.2.2.2

theorem laws (hm : M.IsMaximal) (h : M * I = ⊥) :
    IsField (R ⧸ M) ∧
    (∃ mod : Module (R ⧸ M) I, ∀ q x, @SMul.smul (R ⧸ M) I mod.toSMul q x = act M I q x) ∧
    (∀ r : R, ∀ x : I, act M I (Ideal.Quotient.mk M r) x = r • x) ∧
    (∀ x : I, act M I 1 x = x) ∧
    (∀ q t x, act M I (q*t) x = act M I q (act M I t x)) ∧
    (∀ q t x, act M I (q+t) x = act M I q x + act M I t x) ∧
    (∀ q x y, act M I q (x+y) = act M I q x + act M I q y) ∧
    (∀ x, act M I 0 x = 0) ∧ (∀ q, act M I q 0 = 0) :=
  ⟨(Ideal.Quotient.field M).toIsField, ⟨residueModule M I h, fun _ _ => rfl⟩,
    actionLaws M I h⟩

theorem annihilator {A : Type*} [Ring A] (J : Ideal A) (a : A) :
    a ∈ Module.annihilator A J ↔ ∀ b ∈ J, a * b = 0 := by
  rw [Module.mem_annihilator]
  exact ⟨fun h b hb => congrArg Subtype.val (h ⟨b,hb⟩),
    fun h b => Subtype.ext (h b b.property)⟩

def sameSubsets (h : M * I = ⊥) :
    letI := residueModule M I h
    Submodule (R ⧸ M) I ≃o Submodule R I := by
  letI := residueModule M I h
  have sm (r : R) (x : I) : Ideal.Quotient.mk M r • x = r • x := act_mk M I h r x
  exact
    { toFun := fun S =>
        { S.toAddSubmonoid with
          smul_mem' := fun r x hx => sm r x ▸ S.smul_mem (Ideal.Quotient.mk M r) hx }
      invFun := fun J =>
        { J.toAddSubmonoid with
          smul_mem' := by
            intro q x hx
            obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective q
            rw [sm]
            exact J.smul_mem r hx }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

theorem correspondence (hm : M.IsMaximal) (h : M * I = ⊥) :
    IsField (R ⧸ M) ∧
    letI := residueModule M I h
    (∀ r : R, ∀ x : I, Ideal.Quotient.mk M r • x = r • x) ∧
    ∃ e : Submodule (R ⧸ M) I ≃o {J : Ideal R // J ≤ I},
      ∀ S (x : I), x ∈ S ↔ x.val ∈ (e S).val := by
  let := residueModule M I h
  refine ⟨(Ideal.Quotient.field M).toIsField, act_mk M I h,
    (sameSubsets M I h).trans (Submodule.MapSubtype.orderIso I), ?_⟩
  intro S x
  change x ∈ S ↔ x.val ∈ ((sameSubsets M I h) S).map I.subtype
  constructor
  · intro hx
    exact ⟨x,hx,rfl⟩
  · rintro ⟨y,hy,eq⟩
    have e : y = x := Subtype.ext eq
    rwa [← e]

def ACC : Prop :=
  ∀ c : ℕ → Ideal R, Monotone c → (∀ n, c n ≤ I) → ∃ n, ∀ m ≥ n, c m = c n

theorem single [IsArtinianRing R] (hm : M.IsMaximal) (h : M * I = ⊥) : ACC I := by
  let := Ideal.Quotient.field M
  let := residueModule M I h
  obtain ⟨_,_,e,_⟩ := correspondence M I hm h
  have mono : StrictMono (fun S => (e S).val) := fun _ _ hst => e.strictMono hst
  have dcc : IsArtinian (R ⧸ M) I := mono.wellFoundedLT
  have fd := (dimension (R ⧸ M) I).2.1.mpr dcc
  have acc := (dimension (R ⧸ M) I).1.mp fd
  intro c hc hI
  let seq : ℕ →o Submodule (R ⧸ M) I :=
    ⟨fun n => e.symm ⟨c n,hI n⟩, fun _ _ hij => e.symm.monotone (hc hij)⟩
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr acc seq
  refine ⟨n, fun m hm => ?_⟩
  exact congrArg Subtype.val (e.symm.injective (hn m hm).symm)

theorem extensionStep (B : Ideal R) (below : ACC B)
    (above : ACC (I.map (Ideal.Quotient.mk B))) : ACC I := by
  let f := Ideal.Quotient.mk B
  intro c hc hI
  obtain ⟨p,hp⟩ := below (fun i => c i ⊓ B)
    (fun _ _ hij => inf_le_inf (hc hij) le_rfl) (fun _ => inf_le_right)
  obtain ⟨q,hq⟩ := above (fun i => (c i).map f)
    (fun _ _ hij => Ideal.map_mono (hc hij)) (fun i => Ideal.map_mono (hI i))
  let n := max p q
  refine ⟨n,fun m hm => le_antisymm ?_ (hc hm)⟩
  have np : p ≤ n := le_max_left _ _
  have nq : q ≤ n := le_max_right _ _
  have inter : c m ⊓ B = c n ⊓ B := (hp m (np.trans hm)).trans (hp n np).symm
  have image : (c m).map f = (c n).map f := (hq m (nq.trans hm)).trans (hq n nq).symm
  intro x hx
  have fx := Ideal.mem_map_of_mem f hx
  rw [image] at fx
  obtain ⟨y,hy,he⟩ := (Ideal.mem_map_iff_of_surjective f Ideal.Quotient.mk_surjective).mp fx
  have dif : x-y ∈ c m ⊓ B := ⟨(c m).sub_mem hx (hc hm hy),Ideal.Quotient.eq.mp he.symm⟩
  rw [inter] at dif
  simpa using (c n).add_mem (Ideal.mem_inf.mp dif).1 hy

theorem topLayer [IsArtinianRing R] (N : Ideal R) (hn : N.IsMaximal) :
    let f := Ideal.Quotient.mk (N*I)
    (N.map f).IsMaximal ∧ N.map f * I.map f = ⊥ ∧ ACC (I.map f) := by
  let f := Ideal.Quotient.mk (N*I)
  have surj : Function.Surjective f := Ideal.Quotient.mk_surjective
  have art : IsArtinianRing (R ⧸ (N*I)) := surj.isArtinianRing
  have mx : (N.map f).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le surj (by
      change RingHom.ker (Ideal.Quotient.mk (N*I)) ≤ N
      rw [Ideal.mk_ker]
      exact Ideal.mul_le_left)
  have kills : N.map f * I.map f = ⊥ := by
    rw [← Ideal.map_mul]
    exact Ideal.map_quotient_self _
  exact ⟨mx,kills,single _ _ mx kills⟩

theorem two [IsArtinianRing R] (N : Ideal R) (hm : M.IsMaximal) (hn : N.IsMaximal)
    (h : M * N * I = ⊥) :
    let f := Ideal.Quotient.mk (N*I)
    N*I ≤ N ∧ N*I ≤ I ∧ M * (N*I) = ⊥ ∧ ACC (N*I) ∧
    IsArtinianRing (R ⧸ (N*I)) ∧ (N.map f).IsMaximal ∧ N.map f * I.map f = ⊥ ∧
    ACC (I.map f) ∧ ACC I := by
  have lower := single M (N*I) hm (by rwa [← mul_assoc])
  obtain ⟨mx,kills,upper⟩ := topLayer I N hn
  exact ⟨Ideal.mul_le_left, Ideal.mul_le_right, by rwa [← mul_assoc], lower,
    (Ideal.Quotient.mk_surjective (I := N*I)).isArtinianRing, mx, kills, upper,
    extensionStep I (N*I) lower upper⟩

theorem product [IsArtinianRing R] (L : List (Ideal R))
    (maximal : ∀ M ∈ L, M.IsMaximal) (h : L.prod * I = ⊥) : ACC I := by
  induction L generalizing I with
  | nil =>
    have zero : I = ⊥ := by simpa using h
    intro c _ hI
    have eq (n) : c n = ⊥ := le_bot_iff.mp (zero ▸ hI n)
    exact ⟨0,fun m _ => (eq m).trans (eq 0).symm⟩
  | cons N L ih =>
    have hn := maximal N List.mem_cons_self
    by_cases empty : L = []
    · subst L
      exact single N I hn (by simpa using h)
    have kills : L.prod * (N * I) = ⊥ := by
      rw [← mul_assoc, mul_comm L.prod N]
      exact h
    have lower := ih (N*I) (fun M hm => maximal M (List.mem_cons_of_mem _ hm)) kills
    exact extensionStep I (N*I) lower (topLayer I N hn).2.2

/-- The three inputs concern the maximal ideals and their common intersection.
The singleton ring has only one ideal. -/
theorem noetherian (R : Type*) [CommRing R] [IsArtinianRing R]
    (finite : {M : Ideal R | M.IsMaximal}.Finite)
    (nilpotent : ∃ n : ℕ, 0 < n ∧ Ring.jacobson R ^ n = ⊥)
    (maximalPowers : ∀ s : Finset (Ideal R), (∀ M, M ∈ s ↔ M.IsMaximal) →
      ∀ n : ℕ, Ring.jacobson R ^ n = ⊥ → ∏ M ∈ s, M ^ n = ⊥) : IsNoetherianRing R := by
  classical
  rcases subsingleton_or_nontrivial R with trivialRing | nonzero
  · apply monotone_stabilizes_iff_noetherian.mp
    intro c
    exact ⟨0,fun _ _ => Subsingleton.elim _ _⟩
  let s := finite.toFinset
  have hs (M : Ideal R) : M ∈ s ↔ M.IsMaximal := finite.mem_toFinset
  obtain ⟨n,_,hn⟩ := nilpotent
  have vanish := maximalPowers s hs n hn
  let L := (s.toList.map (fun M => List.replicate n M)).flatten
  have mx : ∀ M ∈ L, M.IsMaximal := by
    intro M hM
    obtain ⟨l,hl,h⟩ := List.mem_flatten.mp hM
    obtain ⟨N,hN,rfl⟩ := List.mem_map.mp hl
    have eq := (List.mem_replicate.mp h).2
    exact eq.symm ▸ (hs N).mp (Finset.mem_toList.mp hN)
  have kills : L.prod * (⊤ : Ideal R) = ⊥ := by
    have eq : L.prod = ∏ M ∈ s, M ^ n := by
      unfold L
      rw [List.prod_flatten, List.map_map]
      simpa only [Function.comp_def, List.prod_replicate, Finset.toList_toFinset] using
        (List.prod_toFinset (fun M : Ideal R => M ^ n) s.nodup_toList).symm
    rw [eq, vanish, ← Ideal.zero_eq_bot, zero_mul]
  have acc := product (⊤ : Ideal R) L mx kills
  apply monotone_stabilizes_iff_noetherian.mp
  intro c
  obtain ⟨k,hk⟩ := acc c c.monotone (fun _ => le_top)
  exact ⟨k,fun m hm => (hk m hm).symm⟩

/-- Annihilators of the generators and the two successive layers modulo twelve. -/
theorem twelve :
    (∀ a : ZMod 12, a * 4 = 0 ↔ a.val % 3 = 0) ∧
    (∀ a : ZMod 12, a * 2 = 0 ↔ a.val % 6 = 0) ∧
    (∀ a : ZMod 12, a * 4 = 0 ∨ a * 4 = 4 ∨ a * 4 = 8) ∧
    (1 : ZMod 12) * 4 = 4 ∧ (2 : ZMod 12) * 4 = 8 ∧
    (2 : ZMod 12) * 2 ≠ 0 ∧ (3 : ZMod 12) * 2 = 6 ∧
    (6 : ZMod 12) ≠ 0 ∧ (2 : ZMod 12) * 6 = 0 := by
  decide

end
end Arche.ArtinianDimension

theorem Arche.ArtinianDimension.full (R : Type*) [CommRing R] [IsArtinianRing R] :
    IsNoetherianRing R :=
  Arche.ArtinianDimension.noetherian R
    (Arche.ArtinianTests.finitelyMany R)
    (Arche.ArtinianTests.nilpotent R)
    Arche.ArtinianTests.maximalPowers
