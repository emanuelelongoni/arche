import Arche.Lessons.SimplicialCohomology.SmallPieces

/-! Cohomology from homology, over fields and over the integers. -/
noncomputable section
namespace Arche.Lessons.SimplicialCohomology.Universal
open Arche.Lessons.Simplicial.Chains Arche.Lessons.Simplicial.Boundary Shared SmallPieces Module

section field
variable {R : Type} [CommRing R] (D : Cx.{0} R)

/-- The value of a cocycle on a cycle depends only on the classes. -/
def pairing (n : ℕ) : D.HC n →ₗ[R] D.H n →ₗ[R] R :=
  Submodule.liftQ _
    { toFun := fun f => Submodule.liftQ _ (f.val.comp (D.Z n).subtype) (by
        rintro z ⟨x, hx⟩
        change f.val z.val = 0
        rw [show z.val = D.bd n x from hx.symm]
        exact Cx.mem_ZC.mp f.property x)
      map_add' := fun f g => by ext z; rfl
      map_smul' := fun r f => by ext z; rfl } (by
    intro f hf
    apply LinearMap.mem_ker.mpr
    ext z
    change f.val z.val = 0
    match n, f, hf, z with
    | 0, f, hf, z => rw [show f.val = 0 from hf]; rfl
    | n+1, f, ⟨g, hg⟩, z =>
      rw [show f.val = D.δ n g from hg.symm, Cx.δ_apply, show D.bd n z.val = 0 from z.property,
        map_zero])

lemma pairing_cl (n : ℕ) (f : D.ZC n) (z : D.Z n) :
    pairing D n (Cx.ccl f) (Cx.hcl z) = f.val z.val := rfl
end field

section field
variable {R : Type} [Field R] (D : Cx.{0} R)

/-- Each linear function on the homology comes from a cocycle. -/
lemma pairing_onto (n : ℕ) : Function.Surjective (pairing D n) := by
  intro l
  obtain ⟨f, hf⟩ := LinearMap.exists_extend
    (l.comp ((D.B n).comap (D.Z n).subtype).mkQ : D.Z n →ₗ[R] R)
  have val : ∀ z : D.Z n, f z.val = l (Cx.hcl z) := fun z => LinearMap.congr_fun hf z
  have sub : ∀ x, D.bd n x ∈ D.Z n := fun x => by
    cases n with
    | zero => trivial
    | succ n => exact D.sq n x
  have cl : f ∈ D.ZC n := Cx.mem_ZC.mpr fun x => by
    rw [val ⟨_, sub x⟩, (Cx.hcl_zero _).mpr ⟨x, rfl⟩, map_zero]
  refine ⟨Cx.ccl ⟨f, cl⟩, ?_⟩
  ext z
  exact val z

/-- A cocycle that vanishes on the cycles is `g ∘ ∂` with `g` on the boundaries, and `g` extends. -/
lemma pairing_inj (n : ℕ) : Function.Injective (pairing D n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨f, rfl⟩ := Cx.ccl_onto x
  have van : ∀ z ∈ D.Z n, f.val z = 0 := fun z hz =>
    LinearMap.congr_fun hx (Cx.hcl ⟨z, hz⟩)
  apply (Cx.ccl_zero f).mpr
  cases n with
  | zero => exact (Submodule.mem_bot R).mpr (LinearMap.ext fun z => van z trivial)
  | succ n =>
    let g : LinearMap.range (D.bd n) →ₗ[R] R :=
      ((LinearMap.ker (D.bd n)).liftQ f.val van).comp
        (D.bd n).quotKerEquivRange.symm.toLinearMap
    obtain ⟨h, hh⟩ := LinearMap.exists_extend g
    refine ⟨h, LinearMap.ext fun x => ?_⟩
    have e := LinearMap.congr_fun hh ⟨D.bd n x, x, rfl⟩
    refine e.trans ?_
    change (LinearMap.ker (D.bd n)).liftQ f.val van
      ((D.bd n).quotKerEquivRange.symm ⟨D.bd n x, x, rfl⟩) = f.val x
    rw [show (D.bd n).quotKerEquivRange.symm ⟨D.bd n x, x, rfl⟩ = Submodule.Quotient.mk x from
      (LinearEquiv.symm_apply_eq _).mpr rfl]
    rfl

/-- Step 1 for every complex. -/
def dual (n : ℕ) : D.HC n ≃ₗ[R] (D.H n →ₗ[R] R) :=
  LinearEquiv.ofBijective _ ⟨pairing_inj D n, pairing_onto D n⟩
end field

/-- An isomorphism maps the finite part into the finite part. -/
lemma finite_part {A B F T : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup F]
    [AddCommGroup T] [Finite F] (hB : ∀ (n : ℕ) (b : B), n ≠ 0 → n • b = 0 → b = 0)
    (e : A × F ≃+ B × T) (y : F) : (e (0, y)).1 = 0 := by
  refine hB (Nat.card F) _ Nat.card_pos.ne' ?_
  have h : Nat.card F • ((0 : A), y) = 0 := Prod.ext (by simp) (card_nsmul_eq_zero' (x := y))
  have := congrArg Prod.fst (congrArg e h)
  rwa [map_nsmul, map_zero] at this

/-- In a sum of a group without elements of finite order and a finite group both parts are
determined. -/
lemma parts {A B F T : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup F] [AddCommGroup T]
    [Finite F] [Finite T] (hA : ∀ (n : ℕ) (a : A), n ≠ 0 → n • a = 0 → a = 0)
    (hB : ∀ (n : ℕ) (b : B), n ≠ 0 → n • b = 0 → b = 0) (e : A × F ≃+ B × T) :
    Nonempty (A ≃+ B) ∧ Nonempty (F ≃+ T) := by
  have k1 := finite_part hB e
  have k2 := finite_part hA e.symm
  have s1 : ∀ x : B × T, x = (x.1, 0) + (0, x.2) := fun x => by simp
  have s2 : ∀ x : A × F, x = (x.1, 0) + (0, x.2) := fun x => by simp
  refine ⟨⟨{ toFun := fun a => (e (a, 0)).1
             invFun := fun b => (e.symm (b, 0)).1
             left_inv := fun a => ?_
             right_inv := fun b => ?_
             map_add' := fun a b => ?_ }⟩,
    ⟨{ toFun := fun y => (e (0, y)).2
       invFun := fun y => (e.symm (0, y)).2
       left_inv := fun y => ?_
       right_inv := fun y => ?_
       map_add' := fun a b => ?_ }⟩⟩
  · have h := congrArg e.symm (s1 (e (a, 0)))
    rw [e.symm_apply_apply, map_add] at h
    have h := congrArg Prod.fst h
    rw [Prod.fst_add, k2, add_zero] at h
    exact h.symm
  · have h := congrArg e (s2 (e.symm (b, 0)))
    rw [e.apply_symm_apply, map_add] at h
    have h := congrArg Prod.fst h
    rw [Prod.fst_add, k1, add_zero] at h
    exact h.symm
  · rw [← Prod.fst_add, ← map_add]; simp
  · beta_reduce
    rw [show ((0 : B), (e (0, y)).2) = e (0, y) from Prod.ext (k1 y).symm rfl]; simp
  · beta_reduce
    rw [show ((0 : A), (e.symm (0, y)).2) = e.symm (0, y) from Prod.ext (k2 y).symm rfl]; simp
  · rw [← Prod.snd_add, ← map_add]; simp

lemma free_int {J : Type*} (n : ℕ) (a : J → ℤ) (hn : n ≠ 0) (h : n • a = 0) : a = 0 := by
  funext j
  have := congrFun h j
  simpa [hn] using this

instance torFinite {D : Cx.{0} ℤ} (S : Split D) (n : ℕ) : Finite (S.Tor (n+1)) := by
  have : ∀ i, Finite (ℤ ⧸ Ideal.span {S.d (n+1) i}) := fun i => by
    have : NeZero (S.d (n+1) i).natAbs := ⟨Int.natAbs_ne_zero.mpr (S.pos n i)⟩
    exact Finite.of_equiv _ (Int.quotientSpanEquivZMod _).symm.toEquiv
  exact Pi.finite

section complexes
variable {V : Type} [Finite V] [DecidableEq V]

instance chainsFree (R : Type) [CommRing R] (K : Complex V) (n : ℕ) :
    Module.Free R ((chains R K).X n) := by
  obtain ⟨b, _⟩ := someBasis R K n
  exact Module.Free.of_basis b
instance chainsFinite (R : Type) [CommRing R] (K : Complex V) (n : ℕ) :
    Module.Finite R ((chains R K).X n) := by
  obtain ⟨b, _⟩ := someBasis R K n
  exact Module.Finite.of_basis b

/-- Part (a). -/
theorem overField (R : Type) [Field R] (K : Complex V) (n : ℕ) :
    ∃ e : (chains R K).HC n ≃ₗ[R] (H R K false (n+1) →ₗ[R] R),
      ∀ (f : (chains R K).ZC n) (z : Z R K false (n+1)),
        e (Cx.ccl f) (Submodule.Quotient.mk z) = f.val ⟨z.val, z.property.1⟩ :=
  ⟨(dual (chains R K) n).trans ((bridge R K n).symm.congrLeft R R), fun _ _ => rfl⟩

/-- Over a field a degree without homology has no cohomology. -/
lemma trivial_cohomology (R : Type) [Field R] (K : Complex V) (n : ℕ)
    (h : Subsingleton (H R K false (n+1))) (x : (chains R K).HC n) : x = 0 := by
  obtain ⟨e, _⟩ := overField R K n
  exact e.injective (LinearMap.ext fun t => by rw [h.elim t 0, map_zero, map_zero])

/-- Part (b), one degree after the other. The groups `T n` are determined by the homology. -/
theorem overIntegers (K : Complex V) (b : ℕ → ℕ) (T : ℕ → Type) [∀ n, AddCommGroup (T n)]
    [∀ n, Finite (T n)]
    (h : ∀ n, Nonempty (H ℤ K false (n+1) ≃+ (Fin (b n) → ℤ) × T n)) :
    Nonempty ((chains ℤ K).HC 0 ≃+ (Fin (b 0) → ℤ)) ∧
    ∀ n, Nonempty ((chains ℤ K).HC (n+1) ≃+ (Fin (b (n+1)) → ℤ) × T n) := by
  obtain ⟨S⟩ := split (chains ℤ K)
  have both : ∀ n, Nonempty ((S.Free n → ℤ) ≃+ (Fin (b n) → ℤ)) ∧
      Nonempty (S.Tor (n+1) ≃+ T n) := by
    intro n
    obtain ⟨e⟩ := h n
    obtain ⟨g⟩ := S.homology n
    exact parts free_int free_int
      ((g.symm.toAddEquiv.trans (bridge ℤ K n).symm.toAddEquiv).trans e)
  constructor
  · obtain ⟨g⟩ := S.cohomology 0
    obtain ⟨⟨u⟩, _⟩ := both 0
    have none : IsEmpty (Fin (S.q 0)) := by rw [S.bottom]; infer_instance
    have : Unique (S.Tor 0) := Pi.uniqueOfIsEmpty _
    exact ⟨g.toAddEquiv.trans (AddEquiv.prodUnique.trans u)⟩
  · intro n
    obtain ⟨g⟩ := S.cohomology (n+1)
    obtain ⟨⟨u⟩, _⟩ := both (n+1)
    obtain ⟨_, ⟨t⟩⟩ := both n
    exact ⟨g.toAddEquiv.trans (u.prodCongr t)⟩

/-- top.cohomology.universal.proof. (a) Over a field the cohomology is the dual space of the
homology, by the values of cocycles on cycles. (b) If `H_n(K;ℤ) ≅ ℤ^{b_n} ⊕ T_n` with finite
`T_n` for all `n`, then `H^0(K;ℤ) ≅ ℤ^{b_0}` and `H^{n+1}(K;ℤ) ≅ ℤ^{b_{n+1}} ⊕ T_n`. -/
theorem universal (K : Complex V) :
    (∀ (R : Type) [Field R] (n : ℕ),
      ∃ e : (chains R K).HC n ≃ₗ[R] (H R K false (n+1) →ₗ[R] R),
        ∀ (f : (chains R K).ZC n) (z : Z R K false (n+1)),
          e (Cx.ccl f) (Submodule.Quotient.mk z) = f.val ⟨z.val, z.property.1⟩) ∧
    ∀ (b : ℕ → ℕ) (T : ℕ → Type) [∀ n, AddCommGroup (T n)] [∀ n, Finite (T n)],
      (∀ n, Nonempty (H ℤ K false (n+1) ≃+ (Fin (b n) → ℤ) × T n)) →
      Nonempty ((chains ℤ K).HC 0 ≃+ (Fin (b 0) → ℤ)) ∧
      ∀ n, Nonempty ((chains ℤ K).HC (n+1) ≃+ (Fin (b (n+1)) → ℤ) × T n) :=
  ⟨fun R _ n => overField R K n, fun b T _ _ h => overIntegers K b T h⟩
end complexes
end Arche.Lessons.SimplicialCohomology.Universal
