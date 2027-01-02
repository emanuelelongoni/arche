import Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Orbit

namespace Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Characteristic
open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.SimplePowers
open Arche.Lessons.GroupSeries.NormalSubgroupsOfSimpleProducts

variable {G : Type*} [Group G] {k : ℕ}

def CharSimple (G : Type*) [Group G] : Prop :=
  Nontrivial G ∧ ∀ C : Subgroup G, C.Characteristic → C ≠ ⊥ → C = ⊤

lemma move {V : Type*} [AddCommGroup V] (K : Type*) [Field K] [Module K V]
    (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) : ∃ e : V ≃ₗ[K] V, e x = y := by
  classical
  have h : LinearIndepOn K id {x} := (linearIndepOn_singleton_iff K).mpr hx
  have h' : LinearIndepOn K id {y} := (linearIndepOn_singleton_iff K).mpr hy
  let b := Module.Basis.extend h
  let c := Module.Basis.extend h'
  let i : h.extend (Set.subset_univ _) := ⟨x,h.subset_extend _ (Set.mem_singleton _)⟩
  let j : h'.extend (Set.subset_univ _) := ⟨y,h'.subset_extend _ (Set.mem_singleton _)⟩
  let f := b.indexEquiv c
  let σ := f.trans (Equiv.swap (f i) j)
  refine ⟨b.equiv c σ, ?_⟩
  calc
    _ = b.equiv c σ (b i) := congrArg (b.equiv c σ) (Module.Basis.extend_apply_self h i).symm
    _ = c j := by rw [Module.Basis.equiv_apply, show σ i = j from Equiv.swap_apply_left _ _]
    _ = y := Module.Basis.extend_apply_self h' j

lemma abelian {S : Type*} [CommGroup S] [IsSimpleGroup S]
    (e : G ≃* (Fin (k+1) → S)) {C : Subgroup G} (hc : C.Characteristic) (ne : C ≠ ⊥) :
    C = ⊤ := by
  let p := Nat.card S
  let : Fact p.Prime := ⟨IsSimpleGroup.prime_card⟩
  let : CommGroup G := { (inferInstance : Group G) with
    mul_comm := fun x y => e.injective (by rw [map_mul, map_mul, mul_comm]) }
  have pow (x : G) : x ^ p = 1 := by
    apply e.injective
    rw [map_pow, map_one]
    funext i
    exact pow_card_eq_one' (x := e x i)
  let : Module (ZMod p) (Additive G) :=
    AddCommGroup.zmodModule fun x => congrArg Additive.ofMul (pow x.toMul)
  obtain ⟨x,hx⟩ := C.ne_bot_iff_exists_ne_one.mp ne
  apply eq_top_iff.mpr
  intro y _
  by_cases hy : y = 1
  · exact hy.symm ▸ C.one_mem
  obtain ⟨f,hf⟩ := move (ZMod p) (Additive.ofMul x.val) (Additive.ofMul y)
    (fun h => hx (Subtype.ext h)) hy
  let a : G ≃* G := AddEquiv.toMultiplicative f.toAddEquiv
  exact (Subgroup.characteristic_iff_map_le.mp hc a) ⟨x,x.property,congrArg Additive.toMul hf⟩


lemma nonabelian {T : Fin (k+1) → Subgroup G} (ht : IsInternalProduct T)
    (ns : NonabelianSimple T) (φ : ∀ i, T i ≃* T 0)
    {C : Subgroup G} (hc : C.Characteristic) (ne : C ≠ ⊥) : C = ⊤ := by
  let E := (multiply ht).symm.trans (MulEquiv.piCongrRight φ)
  have act (x : G) (i : Fin (k+1)) : E x i = φ i (coord ht i x) := rfl
  have decomp := eq_part_by_commutators ht ns (show C.Normal by infer_instance)
  obtain ⟨x,hx⟩ := C.ne_bot_iff_exists_ne_one.mp ne
  obtain ⟨i,hi⟩ : ∃ i, coord ht i x ≠ 1 := by
    by_contra! h
    exact hx (Subtype.ext (ext_coord ht fun j => (h j).trans (map_one _).symm))
  rw [decomp, ← part_univ ht]
  apply congrArg (part T)
  apply Set.eq_univ_of_forall
  intro j
  let swap : (Fin (k+1) → T 0) ≃* (Fin (k+1) → T 0) :=
    { toFun := fun y l => y (Equiv.swap i j l)
      invFun := fun y l => y (Equiv.swap i j l)
      left_inv := fun y => funext fun l => by simp
      right_inv := fun y => funext fun l => by simp
      map_mul' := fun _ _ => rfl }
  let θ := (E.trans swap).trans E.symm
  have step : E (θ x) j = E x i := by
    change E (E.symm (swap (E x))) j = _
    rw [E.apply_symm_apply]
    exact congrArg (E x) (Equiv.swap_apply_right i j)
  refine ⟨θ x, Subgroup.characteristic_iff_le_comap.mp hc θ x.property, fun z => hi ?_⟩
  rw [act, act, z, map_one] at step
  exact (φ i).injective (step.symm.trans (map_one _).symm)

lemma converse {T : Fin (k+1) → Subgroup G} (ht : IsInternalProduct T)
    (simple : ∀ i, IsSimpleGroup (T i)) (same : ∀ i j, Nonempty (T i ≃* T j)) :
    CharSimple G := by
  classical
  let φ (i) := (same i 0).some
  let E := (multiply ht).symm.trans (MulEquiv.piCongrRight φ)
  let : IsSimpleGroup (T 0) := simple 0
  refine ⟨E.toEquiv.nontrivial, fun C hc ne => ?_⟩
  by_cases comm : ∀ x y : T 0, x * y = y * x
  · let : CommGroup (T 0) := { (inferInstance : Group (T 0)) with mul_comm := comm }
    exact abelian E hc ne
  · apply nonabelian ht _ φ hc ne
    intro i
    refine ⟨simple i, ?_⟩
    push Not at comm
    obtain ⟨x,y,hxy⟩ := comm
    let f := (φ i).symm
    refine ⟨f x, (f x).property, f y, (f y).property, fun eq => hxy (f.injective ?_)⟩
    rw [map_mul,map_mul]
    exact Subtype.ext eq

lemma kinds {T : Fin (k+1) → Subgroup G} (ht : IsInternalProduct T)
    (simple : ∀ i, IsSimpleGroup (T i)) (same : ∀ i j, Nonempty (T i ≃* T j)) :
    (IsCyclic (T 0) ∧ (Nat.card (T 0)).Prime ∧ Nat.card G = Nat.card (T 0) ^ (k+1) ∧
      (∀ x y : G, x*y = y*x) ∧ ∀ x : G, x ^ Nat.card (T 0) = 1) ∨
    (NonabelianSimple T ∧ ∀ m (U : Fin m → Subgroup G), IsInternalProduct U →
      NonabelianSimple U → m = k+1 ∧ ∃ σ : Fin m ≃ Fin (k+1), ∀ i, U i = T (σ i)) := by
  classical
  let φ (i) := (same i 0).some
  let E := (multiply ht).symm.trans (MulEquiv.piCongrRight φ)
  let : IsSimpleGroup (T 0) := simple 0
  by_cases comm : ∀ x y : T 0, x * y = y * x
  · let : CommGroup (T 0) := { (inferInstance : Group (T 0)) with mul_comm := comm }
    left
    refine ⟨IsSimpleGroup.isCyclic, IsSimpleGroup.prime_card, ?_, ?_, ?_⟩
    · rw [Nat.card_congr E.toEquiv, Nat.card_fun, Nat.card_fin]
    · intro x y
      apply E.injective
      rw [map_mul,map_mul,mul_comm]
    · intro x
      apply E.injective
      rw [map_pow,map_one]
      funext i
      exact pow_card_eq_one' (x := E x i)
  · right
    have ns : NonabelianSimple T := by
      intro i
      refine ⟨simple i, ?_⟩
      push Not at comm
      obtain ⟨x,y,hxy⟩ := comm
      let f := (φ i).symm
      refine ⟨f x, (f x).property, f y, (f y).property, fun eq => hxy (f.injective ?_)⟩
      rw [map_mul,map_mul]
      exact Subtype.ext eq
    exact ⟨ns, fun _ _ => factors_unique ht ns⟩

universe u
def Internal (G : Type u) [Group G] : Prop :=
  ∃ k : ℕ, ∃ T : Fin (k+1) → Subgroup G, IsInternalProduct T ∧
    (∀ i, IsSimpleGroup (T i)) ∧ (∀ i j, Nonempty (T i ≃* T j))

def External (G : Type u) [Group G] : Prop :=
  ∃ S : Type u, ∃ _ : Group S, IsSimpleGroup S ∧
    ∃ k : ℕ, Nonempty (G ≃* (Fin (k+1) → S))

theorem forward [Finite G] (h : CharSimple G) : Internal G := by
  let : Nontrivial G := h.1
  obtain ⟨S,hs⟩ := Find.exists_minimal (G := G)
  let ρ := MonoidHom.id (MulAut G)
  have irr (P : Subgroup G) (ne : P ≠ ⊥) (hP : ∀ a x, x ∈ P → ρ a x ∈ P) : P = ⊤ :=
    h.2 P (Subgroup.characteristic_iff_le_comap.mpr hP) ne
  obtain ⟨simple,k,a,_,ht,_⟩ := Orbit.largest ρ S hs irr
  let e i := Orbit.iso ρ S (a i)
  exact ⟨k,_,ht,fun i => (e i).symm.isSimpleGroup, fun i j => ⟨(e i).symm.trans (e j)⟩⟩

theorem characteristically_simple (G : Type u) [Group G] [Finite G] :
    List.TFAE [CharSimple G, Internal G, External G] ∧
    ∀ k (T : Fin (k+1) → Subgroup G), IsInternalProduct T →
      (∀ i, IsSimpleGroup (T i)) → (∀ i j, Nonempty (T i ≃* T j)) →
      (IsCyclic (T 0) ∧ (Nat.card (T 0)).Prime ∧ Nat.card G = Nat.card (T 0) ^ (k+1) ∧
        (∀ x y : G, x*y = y*x) ∧ ∀ x : G, x ^ Nat.card (T 0) = 1) ∨
      (NonabelianSimple T ∧ ∀ m (U : Fin m → Subgroup G), IsInternalProduct U →
        NonabelianSimple U → m = k+1 ∧ ∃ σ : Fin m ≃ Fin (k+1), ∀ i, U i = T (σ i)) := by
  refine ⟨?_, fun _ _ => kinds⟩
  tfae_have fwd : 1 → 2 := forward
  tfae_have back : 2 → 1 := by
    rintro ⟨_,_,ht,hs,eq⟩
    exact converse ht hs eq
  tfae_have out : 2 → 3 := by
    rintro ⟨k,T,ht,hs,eq⟩
    exact ⟨T 0, inferInstance, hs 0, k,
      ⟨(multiply ht).symm.trans (MulEquiv.piCongrRight fun i => (eq i 0).some)⟩⟩
  tfae_have inside : 3 → 2 := by
    rintro ⟨S,_,hs,k,⟨e⟩⟩
    obtain ⟨T,ht,eq⟩ := exists_internal e
    exact ⟨k,T,ht,fun i => (eq i).some.isSimpleGroup,
      fun i j => ⟨(eq i).some.trans (eq j).some.symm⟩⟩
  tfae_finish

end Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Characteristic
