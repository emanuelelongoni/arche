import Arche.Lessons.LieAlgebras.Engel
import Arche.Lessons.LieStructure.Jordan

/-! Steps 1 and 2 of `ring.lie-structure.roots.proof`: a largest toral subalgebra `H` is
commutative, not zero and its own centraliser, and the algebra is the direct sum of `H` and the
root spaces. -/
namespace Arche.Lessons.LieStructure.Toral
open Module LieAlgebra LieAlgebras.Semisimple Shared
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]

/-- A toral subalgebra: all elements are semisimple. -/
def IsToral (H : LieSubalgebra ℂ L) : Prop := ∀ x ∈ H, Semi x
/-- A toral subalgebra that is not contained in a larger one. -/
def IsMaxToral (H : LieSubalgebra ℂ L) : Prop := IsToral H ∧ ∀ H', IsToral H' → H ≤ H' → H' = H

/-- The space `L_α`. -/
def rootSpace (H : LieSubalgebra ℂ L) (α : Dual ℂ H) : Submodule ℂ L where
  carrier := {x | ∀ h : H, ⁅(h : L), x⁆ = α h • x}
  add_mem' hx hy h := by rw [lie_add, hx h, hy h, smul_add]
  zero_mem' h := by simp
  smul_mem' c x hx h := by rw [lie_smul, hx h, smul_comm]

/-- The set `Φ` of the roots. -/
def roots (H : LieSubalgebra ℂ L) : Set (Dual ℂ H) := {α | α ≠ 0 ∧ rootSpace H α ≠ ⊥}

variable {H : LieSubalgebra ℂ L}

lemma mem_rootSpace {α : Dual ℂ H} {x : L} :
    x ∈ rootSpace H α ↔ ∀ h : H, ⁅(h : L), x⁆ = α h • x := Iff.rfl

/-- `[L_α, L_β] ⊆ L_(α+β)`. -/
lemma lie_mem {α β : Dual ℂ H} {x y : L} (hx : x ∈ rootSpace H α) (hy : y ∈ rootSpace H β) :
    ⁅x, y⁆ ∈ rootSpace H (α + β) := fun h => by
  rw [leibniz_lie, hx h, hy h, smul_lie, lie_smul, LinearMap.add_apply, add_smul]

variable [FiniteDimensional ℂ L]

lemma ker_sq {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T : End ℂ V}
    (hT : Diag T) {v : V} (h : T (T v) = 0) : T v = 0 := by
  have m : v ∈ T.maxGenEigenspace 0 := by
    rw [End.mem_maxGenEigenspace]
    exact ⟨2, by rw [zero_smul, sub_zero, sq, mul_apply_eq_comp, h]⟩
  rw [((diag_iff T).mp hT).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
    End.mem_eigenspace_iff, zero_smul] at m
  exact m

/-- Step 1: a toral subalgebra is commutative. -/
theorem commutative (hH : IsToral H) (y x : L) (hy : y ∈ H) (hx : x ∈ H) : ⁅y, x⁆ = 0 := by
  -- ad y is diagonalisable on H
  have inv : H.toSubmodule ∈ (ad ℂ L y).invtSubmodule := by
    rw [End.mem_invtSubmodule]; exact fun z hz => H.lie_mem hy hz
  have dg : Diag ((ad ℂ L y).restrict inv) :=
    (diag_iff _).mpr (((diag_iff _).mp (hH y hy)).restrict inv)
  have all : (⟨x, hx⟩ : H.toSubmodule) ∈ ⨆ a : ℂ, End.eigenspace ((ad ℂ L y).restrict inv) a := by
    rw [dg]; trivial
  suffices ∀ z : H.toSubmodule, z ∈ ⨆ a : ℂ, End.eigenspace ((ad ℂ L y).restrict inv) a →
      ⁅y, (z : L)⁆ = 0 from this _ all
  intro z hz
  induction hz using Submodule.iSup_induction' with
  | mem a z hz =>
    have e : ⁅y, (z : L)⁆ = a • (z : L) := congrArg Subtype.val (End.mem_eigenspace_iff.mp hz)
    -- [z, y] is an eigenvector of ad z for the eigenvalue 0
    have t : ⁅(z : L), y⁆ = 0 := by
      apply ker_sq (T := ad ℂ L (z : L)) (hH z z.property)
      change ⁅(z : L), ⁅(z : L), y⁆⁆ = 0
      rw [← lie_skew (z : L) y, e, lie_neg, lie_smul, lie_self, smul_zero, neg_zero]
    rw [← lie_skew, t, neg_zero]
  | zero => simp
  | add u v _ _ hu hv => rw [Submodule.coe_add, lie_add, hu, hv, add_zero]

/-- Step 2, part 2: a semisimple element that commutes with `H` lies in `H`. -/
theorem absorb (hH : IsMaxToral H) {s : L} (hs : Semi s) (c : ∀ h ∈ H, ⁅h, s⁆ = 0) : s ∈ H := by
  let H' : LieSubalgebra ℂ L :=
    { H.toSubmodule ⊔ Submodule.span ℂ {s} with
      lie_mem' := by
        intro x y hx hy
        obtain ⟨h, hh, _, hr, rfl⟩ := Submodule.mem_sup.mp hx
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hr
        obtain ⟨k, hk, _, hr, rfl⟩ := Submodule.mem_sup.mp hy
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hr
        have : ⁅h + a • s, k + b • s⁆ = 0 := by
          have c' : ⁅s, k⁆ = 0 := by rw [← lie_skew, c k hk, neg_zero]
          simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, c h hh, c',
            commutative hH.1 h k hh hk, smul_zero, add_zero]
        change ⁅h + a • s, k + b • s⁆ ∈ H.toSubmodule ⊔ Submodule.span ℂ {s}
        rw [this]; exact Submodule.zero_mem _ }
  have tor : IsToral H' := by
    intro x hx
    obtain ⟨h, hh, _, hr, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hr
    have cm : Commute (ad ℂ L h) (ad ℂ L (a • s)) := by
      rw [commute_iff_lie_eq, ← LieHom.map_lie, lie_smul, c h hh, smul_zero, map_zero]
    apply (diag_iff _).mpr
    rw [map_add]
    refine End.IsSemisimple.add_of_commute cm ((diag_iff _).mp (hH.1 h hh)) ?_
    rw [map_smul]
    exact End.IsSemisimple_smul a ((diag_iff _).mp hs)
  have le : H ≤ H' := fun x hx => Submodule.mem_sup_left hx
  rw [← hH.2 H' tor le]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self s)

/-- Step 1: a largest toral subalgebra is not zero. -/
theorem ne_zero [Nontrivial L] (hL : NoSolvable L) (hH : IsMaxToral H) : H ≠ ⊥ := by
  rintro rfl
  have nil (x : L) : IsNilpotent (ad ℂ L x) := by
    obtain ⟨s, n, ⟨hs, hn, e, -⟩, -⟩ := (Jordan.jordan hL).2 x
    have : s ∈ (⊥ : LieSubalgebra ℂ L) := absorb hH hs fun h hh => by
      rw [(LieSubalgebra.mem_bot h).mp hh, zero_lie]
    rw [(LieSubalgebra.mem_bot s).mp this, zero_add] at e
    rw [e]; exact hn
  have := LieAlgebras.Engel.nilpotent ℂ L nil
  have solv : IsSolvable (⊤ : LieIdeal ℂ L) := inferInstance
  have h := hL ⊤ solv
  exact bot_ne_top h.symm

/-- Step 2: a common basis of eigenvectors gives the direct sum. -/
theorem decomposition (hH : IsToral H) :
    iSupIndep (rootSpace H) ∧ ⨆ α, rootSpace H α = ⊤ := by
  let f : H → End ℂ L := fun h => ad ℂ L (h : L)
  have cm (h k : H) : Commute (f h) (f k) := by
    rw [commute_iff_lie_eq, ← LieHom.map_lie, commutative hH h k h.2 k.2, map_zero]
  have eq (h : H) (a : ℂ) : (f h).maxGenEigenspace a = (f h).eigenspace a :=
    ((diag_iff _).mp (hH h h.2)).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace a
  have maps := fun i j φ => End.mapsTo_maxGenEigenspace_of_comm (cm j i) φ
  let W := fun χ : H → ℂ => ⨅ i, (f i).maxGenEigenspace (χ i)
  have mem (χ : H → ℂ) (x : L) : x ∈ W χ ↔ ∀ h : H, ⁅(h : L), x⁆ = χ h • x := by
    simp only [W, Submodule.mem_iInf, eq, End.mem_eigenspace_iff]; rfl
  have same (α : Dual ℂ H) : rootSpace H α = W α := by
    ext x; rw [mem]; rfl
  constructor
  · have ind := End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f maps
    rw [show rootSpace H = W ∘ fun α : Dual ℂ H => (α : H → ℂ) from funext same]
    exact ind.comp DFunLike.coe_injective
  · have top := End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo f maps
      fun h => by simp only [eq]; exact hH h h.2
    rw [eq_top_iff, ← top, iSup_le_iff]
    intro χ x hx
    have hx := (mem χ x).mp hx
    by_cases z : x = 0
    · rw [z]; exact Submodule.zero_mem _
    -- a function with an eigenvector is linear
    let α : Dual ℂ H :=
      { toFun := χ
        map_add' := fun h k => smul_left_injective ℂ z (by
          simp only; rw [add_smul, ← hx, ← hx, ← hx, ← add_lie]; rfl)
        map_smul' := fun c h => smul_left_injective ℂ z (by
          simp only [RingHom.id_apply, smul_eq_mul]
          rw [mul_smul, ← hx, ← hx, ← smul_lie]; rfl) }
    exact Submodule.mem_iSup_of_mem α hx

lemma roots_finite (hH : IsToral H) : (roots H).Finite :=
  (WellFoundedGT.finite_ne_bot_of_iSupIndep (decomposition hH).1).subset fun _ h => h.2

/-- Step 2: `κ(L_α, L_β) = 0` for `α + β ≠ 0`, as `ad x ad y` moves each `L_γ`. -/
theorem killing_zero (hH : IsToral H) {α β : Dual ℂ H} (ne : α + β ≠ 0) {x y : L}
    (hx : x ∈ rootSpace H α) (hy : y ∈ rootSpace H β) : killingForm ℂ L x y = 0 := by
  rw [killingForm_apply_apply]
  let T : End ℂ L := ad ℂ L x * ad ℂ L y
  have fin : {γ | rootSpace H γ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep (decomposition hH).1
  have move (γ : Dual ℂ H) (v : L) (hv : v ∈ rootSpace H γ) (k : ℕ) :
      (T ^ k) v ∈ rootSpace H (γ + k • (α + β)) := by
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      have := lie_mem hx (lie_mem hy ih)
      rw [show γ + (k + 1) • (α + β) = α + (β + (γ + k • (α + β))) by rw [succ_nsmul]; abel]
      exact this
  have nil : IsNilpotent T := by
    rw [End.isNilpotent_iff_of_finite]
    intro v
    have all : v ∈ ⨆ γ, rootSpace H γ := by rw [(decomposition hH).2]; trivial
    induction all using Submodule.iSup_induction' with
    | mem γ v hv =>
      have inj : Function.Injective fun k : ℕ => γ + k • (α + β) := fun a b h => by
        have : (a : ℂ) • (α + β) = (b : ℂ) • (α + β) := by
          simpa only [Nat.cast_smul_eq_nsmul] using add_left_cancel h
        exact_mod_cast smul_left_injective ℂ ne this
      obtain ⟨k, hk⟩ : ∃ k : ℕ, γ + k • (α + β) ∉ {γ | rootSpace H γ ≠ ⊥} := by
        by_contra! h
        exact Set.infinite_range_of_injective inj (fin.subset (Set.range_subset_iff.mpr h))
      have hk : rootSpace H (γ + k • (α + β)) = ⊥ := not_not.mp hk
      have m := move γ v hv k
      rw [hk] at m
      exact ⟨k, (Submodule.mem_bot ℂ).mp m⟩
    | zero => exact ⟨0, map_zero _⟩
    | add u v _ _ hu hv =>
      obtain ⟨a, ha⟩ := hu
      obtain ⟨b, hb⟩ := hv
      refine ⟨a + b, ?_⟩
      have h1 : (T ^ (a + b)) u = 0 := by rw [add_comm, pow_add, mul_apply_eq_comp, ha, map_zero]
      have h2 : (T ^ (a + b)) v = 0 := by rw [pow_add, mul_apply_eq_comp, hb, map_zero]
      rw [map_add, h1, h2, add_zero]
  exact (LinearMap.isNilpotent_trace_of_isNilpotent nil).eq_zero

/-- Step 2: `κ` pairs `L_α` with `L_(-α)` without degeneration. -/
theorem pairing (hL : NoSolvable L) (hH : IsToral H) {α : Dual ℂ H} {x : L}
    (hx : x ∈ rootSpace H α) (nx : x ≠ 0) :
    ∃ y ∈ rootSpace H (-α), killingForm ℂ L x y ≠ 0 := by
  by_contra! no
  apply nx
  apply (nondeg hL).1
  intro y
  have all : y ∈ ⨆ γ, rootSpace H γ := by rw [(decomposition hH).2]; trivial
  induction all using Submodule.iSup_induction' with
  | mem γ v hv =>
    by_cases e : γ = -α
    · exact no v (e ▸ hv)
    · exact killing_zero hH (fun h => e (eq_neg_of_add_eq_zero_right h)) hx hv
  | zero => exact map_zero _
  | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]

omit [FiniteDimensional ℂ L] in
lemma mem_zero {x : L} : x ∈ rootSpace H 0 ↔ ∀ h ∈ H, ⁅h, x⁆ = 0 :=
  ⟨fun hx h hh => by simpa using hx ⟨h, hh⟩, fun hx h => by simpa using hx h h.2⟩

/-- The centraliser `C = L_0` as a subalgebra. -/
def centraliser (H : LieSubalgebra ℂ L) : LieSubalgebra ℂ L :=
  { rootSpace H 0 with
    lie_mem' := fun {x y} hx hy => by
      have := lie_mem (H := H) hx hy
      rwa [add_zero] at this }

omit [FiniteDimensional ℂ L] in
/-- If `n` is nilpotent and commutes with `x`, then `κ(x, n) = 0`. -/
lemma killing_nil {x n : L} (hn : Nil n) (c : ⁅x, n⁆ = 0) : killingForm ℂ L x n = 0 := by
  have cm : Commute (ad ℂ L x) (ad ℂ L n) := by
    rw [commute_iff_lie_eq, ← LieHom.map_lie, c, map_zero]
  exact (LinearMap.isNilpotent_trace_of_isNilpotent (cm.isNilpotent_mul_left hn)).eq_zero

section Six
variable (hL : NoSolvable L) (hH : IsMaxToral H)
include hL hH

/-- Parts 1 and 2: `C` is the sum of `H` and nilpotent elements of `C`. -/
lemma split {x : L} (hx : x ∈ rootSpace H 0) :
    ∃ s n : L, s ∈ H ∧ n ∈ rootSpace H 0 ∧ Nil n ∧ x = s + n ∧
      ∀ y : L, ⁅x, y⁆ = 0 → ⁅n, y⁆ = 0 := by
  obtain ⟨s, n, ⟨hs, hn, e, -⟩, -, -, k⟩ := (Jordan.jordan hL).2 x
  have part (h : L) (hh : h ∈ H) : ⁅h, s⁆ = 0 ∧ ⁅h, n⁆ = 0 := by
    have := k h (by rw [← lie_skew, mem_zero.mp hx h hh, neg_zero])
    constructor
    · rw [← lie_skew, this.1, neg_zero]
    · rw [← lie_skew, this.2, neg_zero]
  exact ⟨s, n, absorb hH hs fun h hh => (part h hh).1, mem_zero.mpr fun h hh => (part h hh).2, hn, e,
    fun y hy => (k y hy).2⟩

/-- Part 3: `κ` is nondegenerate on `H`. -/
theorem nondeg_H {h : L} (hh : h ∈ H) (z : ∀ k ∈ H, killingForm ℂ L h k = 0) : h = 0 := by
  by_contra ne
  have h0 : h ∈ rootSpace H 0 := mem_zero.mpr fun k hk => commutative hH.1 k h hk hh
  obtain ⟨y, hy, no⟩ := pairing hL hH.1 h0 ne
  rw [neg_zero] at hy
  obtain ⟨s, n, hs, hn, nil, e, -⟩ := split hL hH hy
  apply no
  rw [e, map_add, z s hs, killing_nil nil (mem_zero.mp hn h hh), add_zero]

/-- Part 4: `ad x` is nilpotent on `C`, and `C` is nilpotent. -/
theorem nilpotent_C : (∀ x : centraliser H, IsNilpotent (ad ℂ (centraliser H) x)) ∧
    LieRing.IsNilpotent (centraliser H) := by
  have pt (x : centraliser H) : IsNilpotent (ad ℂ (centraliser H) x) := by
    obtain ⟨s, n, hs, hn, ⟨k, hk⟩, e, -⟩ := split hL hH x.2
    refine ⟨k, LinearMap.ext fun y => Subtype.ext ?_⟩
    have (j : ℕ) : (((ad ℂ (centraliser H) x) ^ j) y : L) = ((ad ℂ L n) ^ j) (y : L) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]
        change ⁅(x : L), _⁆ = ⁅n, _⁆
        rw [e, add_lie, mem_zero.mp (((ad ℂ (centraliser H) x) ^ j) y).2 s hs, zero_add]
    rw [this, hk]; rfl
  exact ⟨pt, LieAlgebras.Engel.nilpotent ℂ _ pt⟩

/-- Part 5: `C` is commutative. -/
theorem commutative_C {x y : L} (hx : x ∈ rootSpace H 0) (hy : y ∈ rootSpace H 0) : ⁅x, y⁆ = 0 := by
  let C := centraliser H
  let D : LieIdeal ℂ C := ⁅(⊤ : LieIdeal ℂ C), (⊤ : LieIdeal ℂ C)⁆
  -- H is orthogonal to [C, C]
  have orth (h : L) (hh : h ∈ H) (d : C) (hd : d ∈ D) : killingForm ℂ L h d = 0 := by
    replace hd : d ∈ D.toSubmodule := hd
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span'] at hd
    induction hd using Submodule.span_induction with
    | mem d hd =>
      obtain ⟨a, -, b, -, rfl⟩ := hd
      change killingForm ℂ L h ⁅(a : L), (b : L)⁆ = 0
      rw [← LieModule.traceForm_apply_lie_apply ℂ L L h a b, mem_zero.mp a.2 h hh, map_zero]
      rfl
    | zero => exact map_zero _
    | add u v _ _ hu hv => rw [show ((u + v : C) : L) = u + v from rfl, map_add, hu, hv, add_zero]
    | smul c u _ hu => rw [show ((c • u : C) : L) = c • (u : L) from rfl, map_smul, hu, smul_zero]
  have bot : D = ⊥ := by
    by_contra ne
    have : Nontrivial D := (LieSubmodule.nontrivial_iff_ne_bot ℂ C C).mpr ne
    -- Engel: some z ≠ 0 in [C, C] is killed by C
    obtain ⟨z, nz, hz⟩ := LieAlgebras.Engel.common ℂ C (nilpotent_C hL hH).1 D fun x => by
      obtain ⟨k, hk⟩ := (nilpotent_C hL hH).1 x
      refine ⟨k, LinearMap.ext fun y => Subtype.ext ?_⟩
      have (j : ℕ) : (((LieModule.toEnd ℂ C D x) ^ j) y : C) = ((ad ℂ C x) ^ j) (y : C) := by
        induction j with
        | zero => rfl
        | succ j ih => rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]; rfl
      rw [this, hk]; rfl
    have hz' (c : L) (hc : c ∈ rootSpace H 0) : ⁅c, (z : L)⁆ = 0 :=
      congrArg (fun w : D => ((w : C) : L)) (hz ⟨c, hc⟩)
    obtain ⟨s, n, hs, hn, nil, e, k⟩ := split hL hH (z : C).2
    have nn : n ≠ 0 := by
      rintro rfl
      rw [add_zero] at e
      apply nz
      apply Subtype.ext
      apply Subtype.ext
      refine nondeg_H hL hH (h := (z : L)) (by rw [e]; exact hs) fun h hh => ?_
      rw [killingForm_apply_apply, LinearMap.trace_comp_comm']
      exact orth h hh z z.2
    obtain ⟨c, hc, no⟩ := pairing hL hH.1 hn nn
    rw [neg_zero] at hc
    apply no
    rw [killingForm_apply_apply, LinearMap.trace_comp_comm']
    refine killing_nil nil ?_
    rw [← lie_skew, k c (by rw [← lie_skew, hz' c hc, neg_zero]), neg_zero]
  have m : ⁅(⟨x, hx⟩ : C), (⟨y, hy⟩ : C)⁆ ∈ D := LieSubmodule.lie_mem_lie trivial trivial
  rw [bot] at m
  exact congrArg Subtype.val ((LieSubmodule.mem_bot _).mp m)

/-- Part 6: `L_0 = H`. -/
theorem zero_space : rootSpace H 0 = H.toSubmodule := by
  apply le_antisymm
  · intro x hx
    obtain ⟨s, n, hs, hn, nil, e, -⟩ := split hL hH hx
    have : n = 0 := by
      by_contra nn
      obtain ⟨c, hc, no⟩ := pairing hL hH.1 hn nn
      rw [neg_zero] at hc
      apply no
      rw [killingForm_apply_apply, LinearMap.trace_comp_comm']
      exact killing_nil nil (commutative_C hL hH hc hn)
    rw [e, this, add_zero]; exact hs
  · exact fun x hx => mem_zero.mpr fun k hk => commutative hH.1 k x hk hx

/-- The direct sum of `H` and the root spaces. -/
theorem sum_top : H.toSubmodule ⊔ ⨆ α ∈ roots H, rootSpace H α = ⊤ := by
  rw [eq_top_iff, ← (decomposition hH.1).2, iSup_le_iff]
  intro α
  by_cases z : α = 0
  · rw [z, zero_space hL hH]; exact le_sup_left
  by_cases b : rootSpace H α = ⊥
  · rw [b]; exact bot_le
  · exact le_sup_of_le_right (le_biSup (rootSpace H) (show α ∈ roots H from ⟨z, b⟩))
end Six

end Arche.Lessons.LieStructure.Toral
