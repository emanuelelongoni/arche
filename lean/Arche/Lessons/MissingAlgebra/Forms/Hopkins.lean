import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Order.OrderIsoNat
import Mathlib.Tactic
import Arche.Lessons.NoncommutativeRings.Radical
import Arche.Lessons.NoncommutativeRings.Semisimple

namespace Arche.Lessons.MissingAlgebra.Forms.Hopkins
open Submodule

/-- ACC: every ascending sequence stabilises. -/
def ACC (P : Type*) [Preorder P] := ∀ f : ℕ → P, Monotone f → ∃ n, ∀ m ≥ n, f m = f n

/-- DCC: every descending sequence stabilises. -/
def DCC (P : Type*) [Preorder P] := ∀ f : ℕ → P, Antitone f → ∃ n, ∀ m ≥ n, f m = f n

/-- DCC gives a minimal member to each nonempty family. -/
lemma minimal {P : Type*} [PartialOrder P] (h : DCC P) (S : Set P) (hS : S.Nonempty) :
    ∃ a ∈ S, ∀ b ∈ S, b ≤ a → b = a := by
  by_contra! no
  choose! next mem le ne using no
  obtain ⟨a, ha⟩ := hS
  let f : ℕ → P := fun n => next^[n] a
  have inS (n) : f n ∈ S := by
    induction n with
    | zero => exact ha
    | succ n ih => simpa only [f, Function.iterate_succ_apply'] using mem _ ih
  obtain ⟨n, hn⟩ := h f (antitone_nat_of_succ_le fun n => by
    simpa only [f, Function.iterate_succ_apply'] using le _ (inS n))
  have := hn (n + 1) (by omega)
  simp only [f, Function.iterate_succ_apply'] at this
  exact ne _ (inS n) this

section Left
variable {R : Type*} [Ring R]

local notation "J" => Ring.jacobson R

/-- Step 1. A power of the radical is zero. -/
lemma nilpotent (h : DCC (Ideal R)) : ∃ m, 1 ≤ m ∧ J ^ m = ⊥ := by
  obtain ⟨n, hn⟩ := h (fun n => J ^ n) fun _ _ le => Ideal.pow_le_pow_right le
  let I := J ^ (n + 1)
  refine ⟨n + 1, by omega, ?_⟩
  have idem : I * I = I := by
    change J ^ (n + 1) * J ^ (n + 1) = J ^ (n + 1)
    rw [← Ideal.IsTwoSided.pow_add]
    exact (hn _ (by omega)).trans (hn (n + 1) (by omega)).symm
  have inJ : I ≤ J := Ideal.pow_le_self (by omega)
  by_contra ne
  -- A minimal left ideal `L` with `I L ≠ 0`.
  obtain ⟨L, hL, small⟩ := minimal h {L | I * L ≠ ⊥} ⟨⊤, by
    intro z
    refine ne (eq_bot_iff.mpr fun x hx => ?_)
    have := Ideal.mul_mem_mul hx (mem_top (R := R) (M := R) (x := 1))
    rwa [z, mul_one] at this⟩
  obtain ⟨x, hx, a₀, ha₀, nz⟩ : ∃ x ∈ L, ∃ a ∈ I, a * x ≠ 0 := by
    by_contra! z
    exact hL (eq_bot_iff.mpr (Ideal.mul_le.mpr fun a ha x hx => z x hx a ha))
  -- The left ideal `I x`.
  let Ix : Ideal R := Submodule.map (LinearMap.toSpanSingleton R R x) I
  have le : Ix ≤ L := by
    rintro _ ⟨a, _, rfl⟩
    exact L.mul_mem_left a hx
  have again : I * Ix = Ix := by
    apply le_antisymm (Ideal.mul_le.mpr fun r _ s hs => Ix.mul_mem_left r hs)
    rintro _ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, ← idem] at ha
    refine Submodule.smul_induction_on (p := fun a => LinearMap.toSpanSingleton R R x a ∈ I * Ix) ha ?_ ?_
    · intro r hr s hs
      simpa [mul_assoc] using Ideal.mul_mem_mul hr (Submodule.mem_map_of_mem
        (f := LinearMap.toSpanSingleton R R x) hs)
    · intro r s hr hs
      simpa only [map_add] using add_mem hr hs
  have eq : Ix = L := small Ix (by
    change I * Ix ≠ ⊥
    rw [again]
    intro z
    apply nz
    have : a₀ * x ∈ Ix := ⟨a₀, ha₀, rfl⟩
    rwa [z] at this) le
  -- So `x = a x` with `a` in the radical, and `1 - a` has a left inverse.
  obtain ⟨a, ha, hax⟩ : ∃ a ∈ I, a * x = x := by
    have := hx
    rw [← eq] at this
    exact this
  obtain ⟨u, hu⟩ := (NoncommutativeRings.Radical.descriptions a).1.mp (inJ ha) 1
  rw [one_mul] at hu
  have : x = 0 := by
    calc x = (u * (1 - a)) * x := by rw [hu, one_mul]
      _ = 0 := by rw [mul_assoc, sub_mul, one_mul, hax, sub_self, mul_zero]
  exact nz (by rw [this, mul_zero])

/-- Step 2. The radical is a finite intersection of maximal left ideals, and `R/J` embeds into a
finite sum of simple modules. -/
lemma quotient (h : DCC (Ideal R)) : IsSemisimpleModule R (R ⧸ J) := by
  obtain ⟨_, ⟨s, hs, rfl⟩, small⟩ := minimal h
    {I | ∃ s : Finset (Ideal R), (∀ M ∈ s, M.IsMaximal) ∧ I = s.inf id} ⟨_, ∅, by simp, rfl⟩
  have eq : J = s.inf id := by
    apply le_antisymm
    · exact Finset.le_inf fun M hM => have := hs M hM; Ring.jacobson_le_of_isMaximal M
    · rw [Ring.jacobson_eq_sInf_isMaximal]
      refine le_sInf fun M (hM : M.IsMaximal) => ?_
      classical
      have := small ((insert M s).inf id) ⟨_, by
        intro N hN
        rcases Finset.mem_insert.mp hN with rfl | hN
        exacts [hM, hs N hN], rfl⟩ (Finset.inf_mono (Finset.subset_insert _ _))
      rw [← this]
      exact Finset.inf_le (Finset.mem_insert_self _ _)
  have (M : s) : IsSimpleModule R (R ⧸ M.val) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp (hs M M.2))
  let f : R →ₗ[R] ∀ M : s, R ⧸ M.val := LinearMap.pi fun M => M.val.mkQ
  have ker : J = LinearMap.ker f := by
    ext x
    rw [eq, LinearMap.mem_ker, Submodule.mem_finsetInf]
    simp [f, funext_iff, Submodule.Quotient.mk_eq_zero]
  let g : (R ⧸ J) →ₗ[R] ∀ M : s, R ⧸ M.val := (J).liftQ f ker.le
  have inj : Function.Injective g :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ ker.ge)
  -- Submodules of semisimple modules are semisimple.
  have := ((NoncommutativeRings.Semisimple.equivalences R (∀ M : s, R ⧸ M.val)).2.2
    inferInstance (LinearMap.range g)).1
  exact (LinearEquiv.isSemisimpleModule_iff (LinearEquiv.ofInjective g inj)).mpr this

/-- The layer `J^i / J^(i+1)`. -/
abbrev Layer (R : Type*) [Ring R] (i : ℕ) :=
  ↥(Ring.jacobson R ^ i) ⧸ (Ring.jacobson R ^ (i + 1)).submoduleOf (Ring.jacobson R ^ i)

/-- Submodules of a layer are the left ideals between `J^(i+1)` and `J^i`. -/
def lift (i : ℕ) : Submodule R (Layer R i) ↪o Ideal R :=
  OrderEmbedding.ofMapLEIff (fun N => (N.comap (mkQ _)).map (J ^ i).subtype) fun _ _ => by
    rw [Submodule.map_le_map_iff_of_injective (J ^ i).subtype_injective]
    exact Submodule.comap_le_comap_iff_of_surjective (mkQ_surjective _)

lemma lift_top (i : ℕ) : lift i (⊤ : Submodule R (Layer R i)) = J ^ i := by
  change ((⊤ : Submodule R (Layer R i)).comap (mkQ _)).map (J ^ i).subtype = _
  simp

lemma lift_bot (i : ℕ) : lift i (⊥ : Submodule R (Layer R i)) = J ^ (i + 1) := by
  change ((⊥ : Submodule R (Layer R i)).comap (mkQ _)).map (J ^ i).subtype = _
  rw [Submodule.comap_bot, ker_mkQ, Submodule.map_subtype_submoduleOf]
  exact inf_eq_left.mpr (Ideal.pow_le_pow_right (by omega))

/-- Step 3, first part. A layer is a sum of quotients of `R/J`, hence semisimple. -/
lemma layer_semisimple (h : DCC (Ideal R)) (i : ℕ) : IsSemisimpleModule R (Layer R i) := by
  have base := quotient h
  let f (x : ↥(J ^ i)) : R →ₗ[R] Layer R i := LinearMap.toSpanSingleton R _
    (((J ^ (i + 1)).submoduleOf (J ^ i)).mkQ x)
  have kills (x : ↥(J ^ i)) : J ≤ LinearMap.ker (f x) := by
    intro r hr
    change r • ((J ^ (i + 1)).submoduleOf (J ^ i)).mkQ x = 0
    rw [← map_smul, mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change r * x.val ∈ J ^ (i + 1)
    rw [Ideal.IsTwoSided.pow_succ]
    exact Ideal.mul_mem_mul hr x.2
  let g (x : ↥(J ^ i)) : (R ⧸ J) →ₗ[R] Layer R i := (J).liftQ (f x) (kills x)
  have (x : ↥(J ^ i)) : IsSemisimpleModule R (LinearMap.range (g x)) := by
    have := ((NoncommutativeRings.Semisimple.equivalences R (R ⧸ J)).2.2 base
      (LinearMap.ker (g x))).2
    exact (LinearEquiv.isSemisimpleModule_iff (g x).quotKerEquivRange).mp this
  refine isSemisimpleModule_of_isSemisimpleModule_submodule' (p := fun x => LinearMap.range (g x))
    this (eq_top_iff.mpr fun y _ => ?_)
  obtain ⟨x, rfl⟩ := mkQ_surjective _ y
  refine le_iSup (fun x => LinearMap.range (g x)) x ⟨mkQ _ 1, ?_⟩
  change (1 : R) • ((J ^ (i + 1)).submoduleOf (J ^ i)).mkQ x = _
  rw [one_smul]

/-- Step 3. Each layer is a direct sum of finitely many simple modules. -/
lemma layer_finite (h : DCC (Ideal R)) (i : ℕ) : ∃ s : Set (Submodule R (Layer R i)),
    s.Finite ∧ sSupIndep s ∧ sSup s = ⊤ ∧ ∀ S ∈ s, IsAtom S := by
  have eqv := NoncommutativeRings.Semisimple.equivalences R (Layer R i)
  obtain ⟨s, ind, top, atoms⟩ := eqv.1.mp (eqv.2.1.mpr (layer_semisimple h i))
  refine ⟨s, ?_, ind, top, atoms⟩
  by_contra inf
  have : Infinite s := Set.infinite_coe_iff.mpr inf
  let e := Infinite.natEmbedding s
  have ind' : iSupIndep fun k => (e k).val := ((sSupIndep_iff s).mp ind).comp e.injective
  -- Leave out one summand after another.
  let D (n : ℕ) : Submodule R (Layer R i) := ⨆ k, ⨆ _ : n ≤ k, (e k).val
  have down : Antitone D := fun a b le => iSup_mono fun k => iSup_mono' fun hk => ⟨le.trans hk, le_rfl⟩
  obtain ⟨n, hn⟩ := h (fun n => lift i (D n)) fun _ _ le => (lift i).monotone (down le)
  have same : D (n + 1) = D n := (lift i).injective (hn (n + 1) (by omega))
  have le : (e n).val ≤ D (n + 1) := by
    rw [same]
    exact le_iSup₂_of_le n le_rfl le_rfl
  have away : D (n + 1) ≤ ⨆ j, ⨆ _ : j ≠ n, (e j).val :=
    iSup_mono fun k => iSup_mono' fun hk => ⟨by omega, le_rfl⟩
  exact (atoms _ (e n).2).1 (disjoint_self.mp ((ind' n).mono_right (le.trans away)))

/-- `Steps A B`: a finite descending sequence of left ideals from `A` to `B`, in which each member
is a maximal proper left subideal of the one before, that is, the quotient is simple. -/
abbrev Steps (A B : Ideal R) := Relation.ReflTransGen (fun A B : Ideal R => B ⋖ A) A B

/-- Such a step has a simple quotient. -/
lemma simple_steps {A B : Ideal R} (h : B ⋖ A) : IsSimpleModule R (A ⧸ B.submoduleOf A) :=
  (covBy_iff_quot_is_simple h.le).mp h

/-- One layer is refined. -/
lemma refine_layer (h : DCC (Ideal R)) (i : ℕ) : Steps (J ^ i) (J ^ (i + 1)) := by
  classical
  obtain ⟨s, fin, ind, top, atoms⟩ := layer_finite h i
  have conn : (Set.range (lift (R := R) i)).OrdConnected := by
    refine ⟨?_⟩
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ C ⟨hA, hB⟩
    have low : J ^ (i + 1) ≤ C := (lift_bot (R := R) i).symm.le.trans (((lift i).monotone bot_le).trans hA)
    have high : C ≤ J ^ i := hB.trans (((lift i).monotone le_top).trans (lift_top i).le)
    refine ⟨(C.submoduleOf (J ^ i)).map (mkQ _), ?_⟩
    change (((C.submoduleOf (J ^ i)).map (mkQ _)).comap (mkQ _)).map (J ^ i).subtype = C
    rw [Submodule.comap_map_mkQ, sup_eq_right.mpr (Submodule.comap_mono low),
      Submodule.map_subtype_submoduleOf]
    exact inf_eq_left.mpr high
  have build (t : Finset (Submodule R (Layer R i))) (ht : (t : Set _) ⊆ s) :
      Steps (lift i (t.sup id)) (lift i ⊥) := by
    induction t using Finset.induction_on with
    | empty => exact .refl
    | insert a t na ih =>
      rw [Finset.coe_insert, Set.insert_subset_iff] at ht
      refine .head ?_ (ih ht.2)
      rw [Finset.sup_insert]
      have dis : Disjoint a (t.sup id) := by
        rw [Finset.sup_id_eq_sSup]
        have sub : (t : Set _) ⊆ s \ {a} := fun b hb => ⟨ht.2 hb, fun e : b = a => na (e ▸ hb)⟩
        exact (ind ht.1).mono_right (sSup_le_sSup sub)
      have cov : t.sup id ⋖ id a ⊔ t.sup id := by
        apply covBy_sup_of_inf_covBy_left
        rw [id, dis.eq_bot]
        exact (atoms a ht.1).bot_covBy
      exact cov.image (lift i) conn
  have := build fin.toFinset (by simp)
  rwa [Finset.sup_id_eq_sSup, fin.coe_toFinset, top, lift_top, lift_bot] at this

/-- Step 4. With finitely many simple steps ascending sequences stop. -/
lemma stops (N : ℕ → Ideal R) (up : Monotone N) (A : Ideal R) (st : Steps A ⊥) :
    ∃ n₀, ∀ n ≥ n₀, N n ⊓ A ≤ N n₀ := by
  induction st using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ _ => by simp⟩
  | @head A C cov _ ih =>
    obtain ⟨a, ha⟩ := ih
    -- The image of `N n ∩ A` in the simple module `A/C` is `0` or everything, and grows.
    have two (n) : N n ⊓ A ⊔ C = C ∨ N n ⊓ A ⊔ C = A :=
      cov.eq_or_eq le_sup_right (sup_le inf_le_right cov.le)
    obtain ⟨b, hb⟩ : ∃ b, ∀ n ≥ b, N n ⊓ A ⊔ C ≤ N b ⊓ A ⊔ C := by
      by_cases some : ∃ b, N b ⊓ A ⊔ C = A
      · obtain ⟨b, hb⟩ := some
        exact ⟨b, fun n _ => (sup_le inf_le_right cov.le).trans hb.ge⟩
      · push Not at some
        exact ⟨0, fun n _ => ((two n).resolve_right (some n)).le.trans le_sup_right⟩
    refine ⟨max a b, fun n hn x hx => ?_⟩
    obtain ⟨y, hy, c, hc, rfl⟩ := Submodule.mem_sup.mp (hb n (by omega) (Submodule.mem_sup_left hx))
    have hy' : y ∈ N (max a b) := up (le_max_right a b) hy.1
    refine add_mem hy' (up (le_max_left a b) (ha n (by omega) ⟨?_, hc⟩))
    simpa using sub_mem hx.1 (up hn hy')

/-- Steps 1 to 4 together. -/
theorem left (h : DCC (Ideal R)) : ACC (Ideal R) := by
  obtain ⟨m, _, hm⟩ := nilpotent h
  have all (i : ℕ) : Steps (⊤ : Ideal R) (J ^ i) := by
    induction i with
    | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]
    | succ i ih => exact ih.trans (refine_layer h i)
  intro N up
  obtain ⟨n₀, hn⟩ := stops N up ⊤ (hm ▸ all m)
  exact ⟨n₀, fun n le => le_antisymm (by simpa using hn n le) (up le)⟩

end Left

/-- Right ideals of `R` are left ideals of the opposite ring. -/
def opposite (R : Type*) [Ring R] : Submodule Rᵐᵒᵖ R ≃o Ideal Rᵐᵒᵖ :=
  Submodule.orderIsoMapComap (MulOpposite.opLinearEquiv Rᵐᵒᵖ : R ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ)

/-- ring.chains.hopkins.proof. In a ring with identity DCC on left ideals implies ACC on left
ideals, and DCC on right ideals implies ACC on right ideals. Right ideals are the submodules of `R`
over the opposite ring, which acts by multiplication on the right. -/
theorem hopkins (R : Type*) [Ring R] :
    (DCC (Ideal R) → ACC (Ideal R)) ∧
    (DCC (Submodule Rᵐᵒᵖ R) → ACC (Submodule Rᵐᵒᵖ R)) := by
  refine ⟨left, fun h N up => ?_⟩
  -- Step 5.
  let e := opposite R
  have h' : DCC (Ideal Rᵐᵒᵖ) := fun f hf => by
    obtain ⟨n, hn⟩ := h (fun k => e.symm (f k)) fun _ _ le => e.symm.monotone (hf le)
    exact ⟨n, fun m hm => e.symm.injective (hn m hm)⟩
  obtain ⟨n, hn⟩ := left h' (fun k => e (N k)) fun _ _ le => e.monotone (up le)
  exact ⟨n, fun m hm => e.injective (hn m hm)⟩

end Arche.Lessons.MissingAlgebra.Forms.Hopkins
