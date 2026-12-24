import Arche.Lessons.LieRepresentations.Casimir

namespace Arche.Lessons.LieRepresentations.Weyl

open LieAlgebra LieModule Module
open Arche.Lessons.LieAlgebras.Semisimple (NoSolvable Split)
attribute [local instance 100] LieRing.ofAssociativeRing

section Images
variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- Elements of a sum of simple ideals that commute with the whole sum are zero. -/
lemma centerless {B : LieIdeal ℂ L} (sp : Split B) (x : L) (hx : x ∈ B)
    (h : ∀ y ∈ B, ⁅y, x⁆ = 0) : x = 0 :=
  Arche.Lessons.LieAlgebras.Semisimple.components ⊥ inferInstance sp x hx
    fun y hy => (LieSubmodule.mem_bot _).mpr (h y hy)

/-- Two disjoint ideals commute. -/
lemma cross {I J : LieIdeal ℂ L} (h : I ⊓ J = ⊥) {u v : L} (hu : u ∈ I) (hv : v ∈ J) :
    ⁅u, v⁆ = 0 := by
  rw [← LieSubmodule.mem_bot (R := ℂ) (L := L), ← h]
  exact ⟨lie_mem_left ℂ L I u v hu, lie_mem_right ℂ L J u v hv⟩

/-- A simple ideal that is not in `I` meets `I` in zero. -/
lemma simple_meet (I J : LieIdeal ℂ L) (hJ : IsSimple ℂ J) (h : ¬ J ≤ I) : I ⊓ J = ⊥ := by
  have e := (IsSimple.eq_bot_or_eq_top (LieIdeal.comap J.incl I)).resolve_right fun e => h
    fun a ha => by
      have m : (⟨a, ha⟩ : J) ∈ LieIdeal.comap J.incl I := by rw [e]; trivial
      exact m
  apply eq_bot_iff.mpr
  rintro x ⟨hx, hxJ⟩
  have m : (⟨x, hxJ⟩ : J) ∈ LieIdeal.comap J.incl I := hx
  rw [e] at m
  exact congrArg Subtype.val (show (⟨x, hxJ⟩ : J) = 0 from m)

/-- Sort the simple ideals into those inside `I` and those not inside `I`. The second sum
meets `I` in zero, because a component of an element of `I` commutes with its ideal. -/
lemma sort (I : LieIdeal ℂ L) {J : LieIdeal ℂ L} (sp : Split J) :
    ∃ A B : LieIdeal ℂ L, Split A ∧ Split B ∧ A ≤ I ∧ I ⊓ B = ⊥ ∧ A ⊔ B = J := by
  induction sp with
  | empty => exact ⟨⊥, ⊥, .empty, .empty, bot_le, inf_bot_eq _, sup_bot_eq _⟩
  | single J hJ =>
    by_cases h : J ≤ I
    · exact ⟨J, ⊥, .single J hJ, .empty, h, inf_bot_eq _, sup_bot_eq _⟩
    · exact ⟨⊥, J, .empty, .single J hJ, bot_le, simple_meet I J hJ h, bot_sup_eq _⟩
  | join J₁ J₂ dis _ _ h₁ h₂ =>
    obtain ⟨A₁, B₁, sa₁, sb₁, a₁, b₁, rfl⟩ := h₁
    obtain ⟨A₂, B₂, sa₂, sb₂, a₂, b₂, rfl⟩ := h₂
    have db : Disjoint B₁ B₂ := dis.mono le_sup_right le_sup_right
    refine ⟨A₁ ⊔ A₂, B₁ ⊔ B₂, .join _ _ (dis.mono le_sup_left le_sup_left) sa₁ sa₂,
      .join _ _ db sb₁ sb₂, sup_le a₁ a₂, ?_, sup_sup_sup_comm _ _ _ _⟩
    apply eq_bot_iff.mpr
    rintro x ⟨hx, hxB⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := (LieSubmodule.mem_sup _ _ _).mp hxB
    have hu0 : u = 0 := centerless sb₁ u hu fun y hy => by
      have c := cross b₁ hx hy
      rw [add_lie, ← lie_skew v y, cross db.eq_bot hy hv, neg_zero, add_zero] at c
      rw [← lie_skew, c, neg_zero]
    have hv0 : v = 0 := centerless sb₂ v hv fun y hy => by
      have c := cross b₂ hx hy
      rw [add_lie, cross db.eq_bot hu hy, zero_add] at c
      rw [← lie_skew, c, neg_zero]
    rw [hu0, hv0, add_zero]
    exact zero_mem _

/-- A sum of simple ideals is spanned by its brackets. -/
lemma split_perfect {J : LieIdeal ℂ L} (sp : Split J) : J ≤ ⁅J, J⁆ := by
  induction sp with
  | empty => exact bot_le
  | single J hJ =>
    by_contra h
    have e := (IsSimple.eq_bot_or_eq_top (LieIdeal.comap J.incl ⁅J, J⁆)).resolve_right fun e => h
      fun a ha => by
        have m : (⟨a, ha⟩ : J) ∈ LieIdeal.comap J.incl ⁅J, J⁆ := by rw [e]; trivial
        exact m
    apply IsSimple.non_abelian (R := ℂ) (L := J)
    constructor
    intro x y
    have m : ⁅x, y⁆ ∈ LieIdeal.comap J.incl ⁅J, J⁆ :=
      LieSubmodule.lie_mem_lie x.property y.property
    rw [e] at m
    exact m
  | join J₁ J₂ _ _ _ h₁ h₂ =>
    exact sup_le (h₁.trans (LieSubmodule.mono_lie le_sup_left le_sup_left))
      (h₂.trans (LieSubmodule.mono_lie le_sup_right le_sup_right))

variable [FiniteDimensional ℂ L]

lemma split_top (hL : NoSolvable L) : Split (⊤ : LieIdeal ℂ L) :=
  (Arche.Lessons.LieAlgebras.Semisimple.equivalence.out 1 3).mp hL

/-- Step 1. Every quotient has no solvable ideal except zero. -/
lemma quotient (hL : NoSolvable L) (I : LieIdeal ℂ L) : NoSolvable (L ⧸ I) := by
  obtain ⟨A, B, -, -, hA, hB, top⟩ := sort I (split_top hL)
  intro S hS
  let S' : LieIdeal ℂ L := LieIdeal.comap I.mkQ S ⊓ B
  let f : S' →ₗ⁅ℂ⁆ S :=
    { toFun := fun x => ⟨I.mkQ x, x.property.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := rfl }
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    have m : (x : L) ∈ I := I.mkQ_eq_zero.mp (congrArg Subtype.val hx)
    apply Subtype.ext
    have t : (x : L) ∈ I ⊓ B := ⟨m, x.property.2⟩
    rwa [hB] at t
  have zero : S' = ⊥ := hL S' inj.lieAlgebra_isSolvable
  apply eq_bot_iff.mpr
  intro s hs
  obtain ⟨z, rfl⟩ := I.surjective_mkQ s
  have hz : z ∈ A ⊔ B := by rw [top]; trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := (LieSubmodule.mem_sup _ _ _).mp hz
  have ea : I.mkQ a = 0 := I.mkQ_eq_zero.mpr (hA ha)
  rw [map_add, ea, zero_add] at hs ⊢
  have m : b ∈ S' := ⟨hs, hb⟩
  rw [zero] at m
  rw [show b = 0 from m, map_zero]
  exact zero_mem _

/-- Step 1. A representation of dimension one is zero. -/
lemma line (hL : NoSolvable L) {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V]
    [LieModule ℂ L V] (h : finrank ℂ V = 1) (x : L) (v : V) : ⁅x, v⁆ = 0 := by
  obtain ⟨e, -, he⟩ := finrank_eq_one_iff'.mp h
  have top : (⊤ : LieIdeal ℂ L) ≤ LieModule.ker ℂ L V := by
    refine (split_perfect (split_top hL)).trans ((LieSubmodule.lie_le_iff _ _ _).mpr ?_)
    intro x _ y _
    apply (LieModule.mem_ker ℂ L V _).mpr
    have comm (a b : L) (w : V) : ⁅a, ⁅b, w⁆⁆ = ⁅b, ⁅a, w⁆⁆ := by
      obtain ⟨c, rfl⟩ := he w
      obtain ⟨α, hα⟩ := he ⁅a, e⁆
      obtain ⟨β, hβ⟩ := he ⁅b, e⁆
      simp only [lie_smul, ← hα, ← hβ]
      rw [smul_comm α β]
    intro v
    rw [lie_lie, comm, sub_self]
  exact (LieModule.mem_ker ℂ L V x).mp (top trivial) v

/-- The image of the Lie algebra in the operators has no solvable ideal except zero. -/
lemma image (hL : NoSolvable L) (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule L V]
    [LieModule ℂ L V] : NoSolvable (toEnd ℂ L V).range := by
  let e := (toEnd ℂ L V).quotKerEquivRange
  intro S hS
  let S' : LieIdeal ℂ (L ⧸ (toEnd ℂ L V).ker) := LieIdeal.comap e.toLieHom S
  let f : S' →ₗ⁅ℂ⁆ S :=
    { toFun := fun x => ⟨e x, x.property⟩
      map_add' := fun _ _ => Subtype.ext (map_add e _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul e _ _)
      map_lie' := Subtype.ext (LieEquiv.map_lie e _ _) }
  have inj : Function.Injective f := fun x y h =>
    Subtype.ext (e.injective (congrArg Subtype.val h))
  have zero : S' = ⊥ := quotient hL _ S' inj.lieAlgebra_isSolvable
  apply eq_bot_iff.mpr
  intro s hs
  obtain ⟨z, rfl⟩ := e.surjective s
  have m : z ∈ S' := hs
  rw [zero] at m
  rw [show z = 0 from m, map_zero]
  exact zero_mem _

end Images

section CodimensionOne
variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [FiniteDimensional ℂ V]

/-- If the quotient is a line, then the Lie algebra maps the whole space into `U`. -/
lemma into (hL : NoSolvable L) (U : LieSubmodule ℂ L V) (hd : finrank ℂ V = finrank ℂ U + 1)
    (x : L) (v : V) : ⁅x, v⁆ ∈ U := by
  have one : finrank ℂ (V ⧸ U) = 1 := by
    have t := U.toSubmodule.finrank_quotient_add_finrank
    change finrank ℂ (V ⧸ U) + finrank ℂ U = _ at t
    omega
  have t := line hL one x (LieSubmodule.Quotient.mk' U v)
  rw [← LieModuleHom.map_lie] at t
  exact (LieSubmodule.Quotient.mk_eq_zero U).mp t

/-- An operator into `U` that is the number `γ ≠ 0` on `U` splits off its kernel. -/
lemma kernel_compl (U : Submodule ℂ V) (hd : finrank ℂ V = finrank ℂ U + 1) (C : End ℂ V)
    (hC : ∀ v, C v ∈ U) {γ : ℂ} (hγ : γ ≠ 0) (hU : ∀ u ∈ U, C u = γ • u) :
    IsCompl U (LinearMap.ker C) := by
  have dis : Disjoint U (LinearMap.ker C) := by
    rw [Submodule.disjoint_def]
    intro u hu hk
    have t := hU u hu
    rw [LinearMap.mem_ker.mp hk] at t
    exact (smul_eq_zero.mp t.symm).resolve_left hγ
  have le : LinearMap.range C ≤ U := by
    rintro _ ⟨v, rfl⟩
    exact hC v
  have r := C.finrank_range_add_finrank_ker
  have r' := Submodule.finrank_mono le
  exact ⟨dis, codisjoint_iff.mpr (Submodule.eq_top_of_disjoint _ _ (by omega) dis)⟩

/-- Step 2. The invariant subspace is irreducible and has codimension one. -/
lemma irreducible_case (hL : NoSolvable L) (U : LieSubmodule ℂ L V)
    (hd : finrank ℂ V = finrank ℂ U + 1) (hU : IsAtom U) : ∃ W, IsCompl U W := by
  by_cases triv : ∀ (x : L) (v : V), ⁅x, v⁆ = 0
  · obtain ⟨W, hW⟩ := U.toSubmodule.exists_isCompl
    refine ⟨{ W with lie_mem := fun {x v} _ => ?_ }, LieSubmodule.isCompl_toSubmodule.mp hW⟩
    rw [triv]
    exact W.zero_mem
  let R := (toEnd ℂ L V).range
  have faithful : ∀ r : R, (∀ v : V, ⁅r, v⁆ = 0) → r = 0 := fun r h =>
    Subtype.ext (LinearMap.ext h)
  obtain ⟨y, hy, -⟩ := Casimir.dual_basis Casimir.trace_symm
    (Casimir.trace_nondegenerate (image hL V) faithful) (finBasis ℂ R)
  let C := Casimir.operator V (finBasis ℂ R) y
  have comm (z : L) : toEnd ℂ L V z * C = C * toEnd ℂ L V z :=
    Casimir.commutes Casimir.trace_invariant hy (⟨_, z, rfl⟩ : R)
  have tr : LinearMap.trace ℂ V C = finrank ℂ R := Casimir.trace_operator hy
  have pos : (finrank ℂ R : ℂ) ≠ 0 := by
    push Not at triv
    obtain ⟨x, v, hxv⟩ := triv
    have : Nontrivial R := ⟨⟨⟨_, x, rfl⟩, 0, fun e =>
      hxv (LinearMap.congr_fun (congrArg Subtype.val e) v)⟩⟩
    exact Nat.cast_ne_zero.mpr finrank_pos.ne'
  have hC (v : V) : C v ∈ U := by
    change (Casimir.operator V (finBasis ℂ R) y) v ∈ U
    rw [Casimir.operator, LinearMap.sum_apply]
    refine sum_mem fun i _ => ?_
    obtain ⟨z, hz⟩ := (finBasis ℂ R i).property
    have t := into hL U hd z ((y i : End ℂ V) v)
    exact (LinearMap.congr_fun hz ((y i : End ℂ V) v)) ▸ t
  -- The operator is a number on the irreducible space.
  have ntU : Nontrivial U := (LieSubmodule.nontrivial_iff_ne_bot ℂ L V).mpr hU.1
  let D : End ℂ U := C.restrict (p := U.toSubmodule) (q := U.toSubmodule) fun v _ => hC v
  obtain ⟨γ, hγ⟩ := End.exists_eigenvalue D
  obtain ⟨u, hu⟩ := hγ.exists_hasEigenvector
  have eu : C u = γ • (u : V) := congrArg Subtype.val hu.apply_eq_smul
  have le : U ≤ Casimir.eigen C comm γ := by
    apply inf_eq_left.mp
    refine (hU.le_iff.mp inf_le_left).resolve_left fun e => hu.2 ?_
    have m : (u : V) ∈ U ⊓ Casimir.eigen C comm γ :=
      ⟨u.property, End.mem_eigenspace_iff.mpr eu⟩
    rw [e] at m
    exact Subtype.ext m
  have scal (w : V) (hw : w ∈ U) : C w = γ • w := End.mem_eigenspace_iff.mp (le hw)
  have ne : γ ≠ 0 := by
    rintro rfl
    apply pos
    have t := C.trace_restrict_eq_of_forall_mem U.toSubmodule hC
    rw [← tr, ← t]
    convert LinearMap.map_zero (LinearMap.trace ℂ U.toSubmodule)
    ext w
    simpa using scal w w.property
  refine ⟨{ LinearMap.ker C with lie_mem := fun {x v} hv => ?_ },
    LieSubmodule.isCompl_toSubmodule.mp (kernel_compl U.toSubmodule hd C hC ne scal)⟩
  have hv' : C v = 0 := hv
  change C ⁅x, v⁆ = 0
  have t : ⁅x, C v⁆ = C ⁅x, v⁆ := LinearMap.congr_fun (comm x) v
  rw [← t, hv', lie_zero]

omit [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieModule ℂ L V] in
lemma dimension (A B : LieSubmodule ℂ L V) :
    finrank ℂ (A ⊔ B : LieSubmodule ℂ L V) + finrank ℂ (A ⊓ B : LieSubmodule ℂ L V) =
      finrank ℂ A + finrank ℂ B := by
  have t := Submodule.finrank_sup_add_finrank_inf_eq A.toSubmodule B.toSubmodule
  rwa [← LieSubmodule.sup_toSubmodule, ← LieSubmodule.inf_toSubmodule] at t

end CodimensionOne

section General
universe u v
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

/-- Step 3. The invariant subspace has codimension one. -/
lemma codimension_one (hL : NoSolvable L) (n : ℕ) :
    ∀ (V : Type v) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
      [FiniteDimensional ℂ V] (U : LieSubmodule ℂ L V), finrank ℂ U = n →
      finrank ℂ V = finrank ℂ U + 1 → ∃ W, IsCompl U W := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ _ _ U hn hd
    by_cases h0 : U = ⊥
    · exact ⟨⊤, h0 ▸ isCompl_bot_top⟩
    by_cases atom : IsAtom U
    · exact irreducible_case hL U hd atom
    obtain ⟨U', lt, ne⟩ : ∃ U' < U, U' ≠ ⊥ := by
      by_contra h
      push Not at h
      exact atom ⟨h0, h⟩
    have ltd : finrank ℂ U' < finrank ℂ U :=
      Submodule.finrank_lt_finrank_of_lt (s := U'.toSubmodule) (t := U.toSubmodule) lt
    have pos : 0 < finrank ℂ U' := by
      have : Nontrivial U' := (LieSubmodule.nontrivial_iff_ne_bot ℂ L V).mpr ne
      exact finrank_pos
    -- The quotient by the smaller subspace.
    let q := LieSubmodule.Quotient.mk' U'
    let P : LieSubmodule ℂ L (V ⧸ U') := U.map q
    have dV : finrank ℂ (V ⧸ U') + finrank ℂ U' = finrank ℂ V :=
      U'.toSubmodule.finrank_quotient_add_finrank
    have dP : finrank ℂ P + finrank ℂ U' = finrank ℂ U := by
      let f := U'.toSubmodule.mkQ.domRestrict U.toSubmodule
      have r : LinearMap.range f = U.toSubmodule.map U'.toSubmodule.mkQ :=
        LinearMap.range_domRestrict _ _
      have k : LinearMap.ker f = U'.toSubmodule.comap U.toSubmodule.subtype := by
        ext u
        exact Submodule.Quotient.mk_eq_zero _
      have t := f.finrank_range_add_finrank_ker
      rw [r, k, (Submodule.comapSubtypeEquivOfLe (p := U'.toSubmodule) (q := U.toSubmodule)
        lt.le).finrank_eq] at t
      exact t
    obtain ⟨Q, hQ⟩ := ih (finrank ℂ P) (by omega) (V ⧸ U') P rfl (by omega)
    let W' := Q.comap q
    have le' : U' ≤ W' := fun x hx => by
      change q x ∈ Q
      rw [show q x = 0 from (LieSubmodule.Quotient.mk_eq_zero U').mpr hx]
      exact zero_mem _
    have meet : U ⊓ W' = U' := by
      refine le_antisymm (fun x hx => ?_) (le_inf lt.le le')
      have m : q x ∈ P ⊓ Q := ⟨LieSubmodule.mem_map_of_mem hx.1, hx.2⟩
      rw [hQ.inf_eq_bot] at m
      exact (LieSubmodule.Quotient.mk_eq_zero U').mp m
    have join : U ⊔ W' = ⊤ := by
      apply eq_top_iff.mpr
      intro x _
      have m : q x ∈ P ⊔ Q := by rw [hQ.sup_eq_top]; trivial
      obtain ⟨p, hp, w, hw, e⟩ := (LieSubmodule.mem_sup _ _ _).mp m
      obtain ⟨y, hy, rfl⟩ := (LieSubmodule.mem_map _).mp hp
      refine (LieSubmodule.mem_sup _ _ _).mpr ⟨y, hy, x - y, ?_, add_sub_cancel _ _⟩
      change q (x - y) ∈ Q
      rwa [map_sub, ← e, add_sub_cancel_left]
    have dW : finrank ℂ W' = finrank ℂ U' + 1 := by
      have t := dimension U W'
      rw [meet, join, show finrank ℂ (⊤ : LieSubmodule ℂ L V) = finrank ℂ V from finrank_top ℂ V] at t
      omega
    -- The smaller subspace inside the preimage of the complement.
    let N : LieSubmodule ℂ L W' := U'.comap W'.incl
    have dN : finrank ℂ N = finrank ℂ U' :=
      (Submodule.comapSubtypeEquivOfLe (p := U'.toSubmodule) (q := W'.toSubmodule) le').finrank_eq
    obtain ⟨M, hM⟩ := ih (finrank ℂ N) (by omega) W' N rfl (by omega)
    refine ⟨M.map W'.incl, ?_, ?_⟩
    · rw [disjoint_iff_inf_le]
      rintro x ⟨hx, hxM⟩
      obtain ⟨w, hw, rfl⟩ := (LieSubmodule.mem_map _).mp hxM
      have m : (w : V) ∈ U ⊓ W' := ⟨hx, w.property⟩
      rw [meet] at m
      have m' : w ∈ N ⊓ M := ⟨m, hw⟩
      rw [hM.inf_eq_bot] at m'
      exact congrArg Subtype.val (show w = 0 from m')
    · rw [codisjoint_iff_le_sup, ← join]
      refine sup_le le_sup_left fun w hw => ?_
      have m : (⟨w, hw⟩ : W') ∈ N ⊔ M := by rw [hM.sup_eq_top]; trivial
      obtain ⟨a, ha, b, hb, e⟩ := (LieSubmodule.mem_sup _ _ _).mp m
      exact (LieSubmodule.mem_sup _ _ _).mpr
        ⟨a, lt.le ha, b, LieSubmodule.mem_map_of_mem hb, congrArg Subtype.val e⟩

variable {V : Type v} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]

omit [FiniteDimensional ℂ L] in
/-- If `g` is a number on `U`, then `xg` is zero on `U`. -/
lemma bracket_zero (U : LieSubmodule ℂ L V) (g : V →ₗ[ℂ] U) (α : ℂ) (h : ∀ u : U, g u = α • u)
    (x : L) (u : U) : ⁅x, g⁆ (u : V) = 0 := by
  rw [LieHom.lie_apply, h, ← LieSubmodule.coe_bracket, h, lie_smul, sub_self]

/-- The maps `V → U` that are a number on `U`. -/
def scalars (U : LieSubmodule ℂ L V) : LieSubmodule ℂ L (V →ₗ[ℂ] U) where
  carrier := {g | ∃ α : ℂ, ∀ u : U, g u = α • u}
  zero_mem' := ⟨0, fun u => by simp⟩
  add_mem' := by
    rintro f g ⟨α, hα⟩ ⟨β, hβ⟩
    exact ⟨α + β, fun u => by rw [LinearMap.add_apply, hα, hβ, add_smul]⟩
  smul_mem' := by
    rintro c g ⟨α, hα⟩
    exact ⟨c * α, fun u => by rw [LinearMap.smul_apply, hα, mul_smul]⟩
  lie_mem := by
    rintro x g ⟨α, hα⟩
    exact ⟨0, fun u => by rw [bracket_zero U g α hα, zero_smul]⟩

/-- The maps `V → U` that are zero on `U`, inside the maps that are a number on `U`. -/
def zeros (U : LieSubmodule ℂ L V) : LieSubmodule ℂ L (scalars U) where
  carrier := {g | ∀ u : U, g.val u = 0}
  zero_mem' := fun _ => rfl
  add_mem' := fun {f g} hf hg u => by
    change f.val u + g.val u = 0
    rw [hf, hg, add_zero]
  smul_mem' := fun c g hg u => by
    change c • g.val u = 0
    rw [hg, smul_zero]
  lie_mem := by
    rintro x ⟨g, α, hα⟩ -
    exact fun u => bracket_zero U g α hα x u

variable [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ L] in
/-- The second space has codimension one in the first one. -/
lemma scalars_dimension (U : LieSubmodule ℂ L V) (hU : U ≠ ⊥) :
    finrank ℂ (scalars U) = finrank ℂ (zeros U) + 1 := by
  obtain ⟨p, hp⟩ := U.toSubmodule.subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  have hp' (u : U) : p u = u := LinearMap.congr_fun hp u
  let a : scalars U := ⟨p, 1, fun u => by rw [hp', one_smul]⟩
  have one : finrank ℂ (scalars U ⧸ zeros U) = 1 := by
    refine finrank_eq_one (LieSubmodule.Quotient.mk' (zeros U) a) (fun h => hU ?_) fun w => ?_
    · have m := (LieSubmodule.Quotient.mk_eq_zero (zeros U)).mp h
      apply eq_bot_iff.mpr
      intro u hu
      have t := (hp' ⟨u, hu⟩).symm.trans (m ⟨u, hu⟩)
      exact congrArg Subtype.val t
    · obtain ⟨g, rfl⟩ := LieSubmodule.Quotient.surjective_mk' (zeros U) w
      obtain ⟨α, hα⟩ := g.property
      refine ⟨α, ?_⟩
      rw [← map_smul, ← sub_eq_zero, ← map_sub]
      refine (LieSubmodule.Quotient.mk_eq_zero (zeros U)).mpr fun u => ?_
      change α • p u - g.val u = 0
      rw [hp', hα, sub_self]
  have t := (zeros U).toSubmodule.finrank_quotient_add_finrank
  change finrank ℂ (scalars U ⧸ zeros U) + finrank ℂ (zeros U) = _ at t
  omega

/-- Step 4. Every invariant subspace has an invariant complement. -/
theorem complement (hL : NoSolvable L) (U : LieSubmodule ℂ L V) :
    ∃ W : LieSubmodule ℂ L V, IsCompl U W := by
  by_cases h0 : U = ⊥
  · exact ⟨⊤, h0 ▸ isCompl_bot_top⟩
  obtain ⟨M, hM⟩ := codimension_one hL _ (scalars U) (zeros U) rfl (scalars_dimension U h0)
  have dM : finrank ℂ M = 1 := by
    have t := dimension (zeros U) M
    rw [hM.sup_eq_top, hM.inf_eq_bot, show finrank ℂ (⊤ : LieSubmodule ℂ L (scalars U)) =
      finrank ℂ (scalars U) from finrank_top ℂ _, scalars_dimension U h0,
      show finrank ℂ (⊥ : LieSubmodule ℂ L (scalars U)) = 0 from finrank_bot ℂ _] at t
    omega
  obtain ⟨g, gne, -⟩ := finrank_eq_one_iff'.mp dM
  obtain ⟨α, hα⟩ := g.val.property
  have inv (x : L) : ⁅x, g.val.val⁆ = 0 :=
    congrArg (fun k : M => k.val.val) (line hL dM x g)
  have αne : α ≠ 0 := by
    rintro rfl
    apply gne
    have m : g.val ∈ zeros U ⊓ M := ⟨fun u => by rw [hα, zero_smul], g.property⟩
    rw [hM.inf_eq_bot] at m
    exact Subtype.ext m
  let f : V →ₗ[ℂ] U := α⁻¹ • g.val.val
  have hf (u : U) : f u = u := by
    rw [LinearMap.smul_apply, hα, inv_smul_smul₀ αne]
  have comm (x : L) (v : V) : f ⁅x, v⁆ = ⁅x, f v⁆ := by
    have t := LinearMap.congr_fun (inv x) v
    rw [LieHom.lie_apply, LinearMap.zero_apply] at t
    rw [LinearMap.smul_apply, LinearMap.smul_apply, lie_smul, sub_eq_zero.mp t]
  refine ⟨{ LinearMap.ker f with lie_mem := fun {x v} hv => ?_ },
    LieSubmodule.isCompl_toSubmodule.mp (LinearMap.isCompl_of_proj hf)⟩
  have hv' : f v = 0 := hv
  change f ⁅x, v⁆ = 0
  rw [comm, hv', lie_zero]

omit [FiniteDimensional ℂ L] [LieModule ℂ L V] [FiniteDimensional ℂ V] in
/-- A minimal nonzero invariant subspace is an irreducible representation. -/
lemma atom_irreducible [LieModule ℂ L V] {N : LieSubmodule ℂ L V} (h : IsAtom N) :
    LieModule.IsIrreducible ℂ L N := by
  have : Nontrivial N := (LieSubmodule.nontrivial_iff_ne_bot ℂ L V).mpr h.1
  refine LieModule.IsIrreducible.mk fun X hX => ?_
  have e : X.map N.incl = N := by
    refine (h.le_iff.mp LieSubmodule.map_incl_le).resolve_left fun e => hX ?_
    apply eq_bot_iff.mpr
    intro x hx
    have m : (x : V) ∈ X.map N.incl := LieSubmodule.mem_map_of_mem hx
    rw [e] at m
    exact Subtype.ext m
  by_contra ne
  exact (LieSubmodule.map_incl_lt_iff_lt_top.mpr (lt_top_iff_ne_top.mpr ne)).ne e

/-- Every vector of `N` is a sum of vectors of the irreducible parts, in exactly one way. -/
def Splits (N : LieSubmodule ℂ L V) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (S : ι → LieSubmodule ℂ L V),
    (∀ i, LieModule.IsIrreducible ℂ L (S i)) ∧
    (∀ v ∈ N, ∃ s : ι → V, (∀ i, s i ∈ S i) ∧ ∑ i, s i = v) ∧
    (∀ s : ι → V, (∀ i, s i ∈ S i) → ∑ i, s i ∈ N) ∧
    ∀ s : ι → V, (∀ i, s i ∈ S i) → ∑ i, s i = 0 → ∀ i, s i = 0

omit [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieModule ℂ L V] [FiniteDimensional ℂ V] in
lemma splits_join {A B : LieSubmodule ℂ L V} (d : A ⊓ B = ⊥) (hA : Splits A) (hB : Splits B) :
    Splits (A ⊔ B) := by
  obtain ⟨ι, _, S, irrS, spanS, memS, indS⟩ := hA
  obtain ⟨κ, _, T, irrT, spanT, memT, indT⟩ := hB
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim S T, ?_, ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact irrS i
    · exact irrT i
  · intro v hv
    obtain ⟨a, ha, b, hb, rfl⟩ := (LieSubmodule.mem_sup _ _ _).mp hv
    obtain ⟨s, hs, rfl⟩ := spanS a ha
    obtain ⟨t, ht, rfl⟩ := spanT b hb
    refine ⟨Sum.elim s t, ?_, by simp [Fintype.sum_sum_type]⟩
    rintro (i | i)
    · exact hs i
    · exact ht i
  · intro s hs
    rw [Fintype.sum_sum_type]
    exact (LieSubmodule.mem_sup _ _ _).mpr ⟨_, memS _ fun i => hs (.inl i), _,
      memT _ fun i => hs (.inr i), rfl⟩
  · intro s hs h
    rw [Fintype.sum_sum_type] at h
    have mA := memS _ fun i => hs (.inl i)
    have mB := memT _ fun i => hs (.inr i)
    have zA : ∑ i, s (.inl i) = 0 := by
      have m : ∑ i, s (.inl i) ∈ A ⊓ B := ⟨mA, by
        rw [eq_neg_of_add_eq_zero_left h]
        exact neg_mem mB⟩
      rwa [d] at m
    rw [zA, zero_add] at h
    rintro (i | i)
    · exact indS _ (fun i => hs (.inl i)) zA i
    · exact indT _ (fun i => hs (.inr i)) h i

/-- Step 5. Induction on the dimension of an invariant subspace. -/
lemma splits (hL : NoSolvable L) (n : ℕ) :
    ∀ N : LieSubmodule ℂ L V, finrank ℂ N = n → Splits N := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N hn
    by_cases h0 : N = ⊥
    · subst h0
      refine ⟨Empty, inferInstance, Empty.elim, nofun, fun v hv => ⟨Empty.elim, nofun, ?_⟩,
        fun s _ => by simp, fun s _ _ => nofun⟩
      simpa using (show v = 0 from hv).symm
    by_cases atom : IsAtom N
    · exact ⟨Unit, inferInstance, fun _ => N, fun _ => atom_irreducible atom,
        fun v hv => ⟨fun _ => v, fun _ => hv, by simp⟩, fun s hs => by simpa using hs (),
        fun s _ h i => by simpa using h⟩
    obtain ⟨U, lt, ne⟩ : ∃ U < N, U ≠ ⊥ := by
      by_contra h
      push Not at h
      exact atom ⟨h0, h⟩
    obtain ⟨W, hW⟩ := complement hL U
    have meet : U ⊓ (W ⊓ N) = ⊥ := by rw [← inf_assoc, hW.inf_eq_bot, bot_inf_eq]
    have join : U ⊔ W ⊓ N = N := by
      rw [← sup_inf_assoc_of_le _ lt.le, hW.sup_eq_top, top_inf_eq]
    have d := dimension U (W ⊓ N)
    rw [meet, join, show finrank ℂ (⊥ : LieSubmodule ℂ L V) = 0 from finrank_bot ℂ _] at d
    have ltd : finrank ℂ U < finrank ℂ N :=
      Submodule.finrank_lt_finrank_of_lt (s := U.toSubmodule) (t := N.toSubmodule) lt
    have pos : 0 < finrank ℂ U := by
      have : Nontrivial U := (LieSubmodule.nontrivial_iff_ne_bot ℂ L V).mpr ne
      exact finrank_pos
    exact join ▸ splits_join meet (ih _ (by omega) U rfl) (ih _ (by omega) (W ⊓ N) rfl)

/-- ring.lie-representations.weyl.proof. Every invariant subspace has an invariant complement,
and `V` is an internal direct sum of finitely many irreducible representations. -/
theorem weyl (hL : NoSolvable L) :
    (∀ U : LieSubmodule ℂ L V, ∃ W : LieSubmodule ℂ L V, IsCompl U W) ∧
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (S : ι → LieSubmodule ℂ L V),
      (∀ i, LieModule.IsIrreducible ℂ L (S i)) ∧
      DirectSum.IsInternal fun i => (S i).toSubmodule := by
  classical
  refine ⟨complement hL, ?_⟩
  obtain ⟨ι, _, S, irr, span, -, ind⟩ := splits hL _ (⊤ : LieSubmodule ℂ L V) rfl
  refine ⟨ι, inferInstance, inferInstance, S, irr, ?_⟩
  have val (x : DirectSum ι fun i => (S i).toSubmodule) :
      DirectSum.coeAddMonoidHom (fun i => (S i).toSubmodule) x = ∑ i, (x i : V) := by
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
    exact DFinsupp.sum_eq_sum_fintype _ fun _ => rfl
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    rw [val] at hx
    exact DFinsupp.ext fun i => Subtype.ext (ind (fun i => x i) (fun i => (x i).property) hx i)
  · intro v
    obtain ⟨s, hs, rfl⟩ := span v trivial
    refine ⟨DFinsupp.equivFunOnFintype.symm fun i => ⟨s i, hs i⟩, ?_⟩
    rw [val]
    rfl

end General

end Arche.Lessons.LieRepresentations.Weyl
