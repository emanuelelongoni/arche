import Arche.Lessons.LieStructure.Verma
import Arche.Lessons.LieStructure.Weights
import Arche.Lessons.LieStructure.Opposite

/-! Steps 1 to 3 of `ring.lie-structure.highest-weight.proof`: vectors of highest weight in
representations of finite dimension, part (a), and the irreducible quotient of `M(λ)`. -/
namespace Arche.Lessons.LieStructure.Irreducible
open Module LieAlgebra LieModule LieAlgebras.Semisimple LieAlgebras.Sl2 LieRepresentations Shared
  Toral RootSpaces Base Weights
attribute [local instance 100] LieRing.ofAssociativeRing
universe u w
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
variable {ι : Type} [Fintype ι]
variable (hL : NoSolvable L) (hH : IsMaxToral H) {a : ι → Dual ℂ H} {P : Set (Dual ℂ H)}
  (hb : IsBase a P) {e f : ι → L} (g : IsGen a (fun i => cow hL hH (a i)) e f)
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]

/-! ### Step 1 -/
section Finite
variable [FiniteDimensional ℂ V]

include hL hH hb g in
variable (V) in
/-- Step 1: all elements of `H` are diagonalisable on `V`. -/
lemma diag (h : H) : Diag (toEnd ℂ L V (h : L)) := by
  rw [diag_iff]
  have cm (h k : H) : Commute (toEnd ℂ L V (h : L)) (toEnd ℂ L V (k : L)) := by
    rw [commute_iff_lie_eq, ← LieHom.map_lie, commutative hH.1 h k h.2 k.2, map_zero]
  have m : h ∈ Submodule.span ℂ (Set.range fun i => cow hL hH (a i)) := by
    rw [span_cow hL hH hb]; trivial
  induction m using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact (diag_iff _).mp (Opposite.diagonalisable (E := toEnd ℂ L V (e i)) (F := toEnd ℂ L V (f i))
      (r1 hL hH hb g i) (r2 hL hH hb g i) (relEF hL hH g i))
  | zero => rw [ZeroMemClass.coe_zero, map_zero]; exact End.isSemisimple_zero
  | add u v _ _ hu hv =>
    rw [AddMemClass.coe_add, map_add]; exact End.IsSemisimple.add_of_commute (cm u v) hu hv
  | smul c u _ hu =>
    have : toEnd ℂ L V ((c • u : H) : L) = c • toEnd ℂ L V (u : L) := map_smul _ c (u : L)
    rw [this]
    have p := End.IsSemisimple.aeval hu (Polynomial.C c * Polynomial.X)
    rwa [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, ← Algebra.smul_def] at p

include hL hH hb g in
variable (V) in
/-- Step 1: `V` is the sum of its weight spaces. -/
theorem sum_weights : ⨆ μ, wt H V μ = ⊤ := by
  let F : H → End ℂ V := fun h => toEnd ℂ L V (h : L)
  have cm (h k : H) : Commute (F h) (F k) := by
    rw [commute_iff_lie_eq, ← LieHom.map_lie, commutative hH.1 h k h.2 k.2, map_zero]
  have eq (h : H) (c : ℂ) : (F h).maxGenEigenspace c = (F h).eigenspace c :=
    ((diag_iff _).mp (diag hL hH hb g V h)).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace c
  have top := End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo F
    (fun i j φ => End.mapsTo_maxGenEigenspace_of_comm (cm j i) φ)
    fun h => by simp only [eq]; exact diag hL hH hb g V h
  rw [eq_top_iff, ← top, iSup_le_iff]
  intro χ x hx
  have hx (h : H) : ⁅(h : L), x⁆ = χ h • x := by
    have := (Submodule.mem_iInf _).mp hx h
    rw [eq, End.mem_eigenspace_iff] at this
    exact this
  by_cases z : x = 0
  · rw [z]; exact Submodule.zero_mem _
  let α : Dual ℂ H :=
    { toFun := χ
      map_add' := fun h k => smul_left_injective ℂ z (by
        simp only; rw [add_smul, ← hx, ← hx, ← hx, ← add_lie]; rfl)
      map_smul' := fun c h => smul_left_injective ℂ z (by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [mul_smul, ← hx, ← hx, ← smul_lie]; rfl) }
  exact Submodule.mem_iSup_of_mem α hx

include hL hH hb g in
variable (V) in
/-- Step 1: there is a vector of highest weight. -/
theorem exists_highest [Nontrivial V] : ∃ (v : V) (l : Dual ℂ H), IsHighest P v l := by
  have ind := indep V hH.1
  have fin : {μ | wt H V μ ≠ ⊥}.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep ind
  have ne : {μ | wt H V μ ≠ ⊥}.Nonempty := by
    by_contra em
    have all (μ) : wt H V μ = ⊥ := by
      by_contra h
      exact em ⟨μ, h⟩
    have := sum_weights hL hH hb g V
    simp only [all, iSup_bot] at this
    exact bot_ne_top this
  obtain ⟨h0, hh0⟩ := hb.level
  obtain ⟨l, hl, max⟩ := fin.exists_maximalFor (fun μ : Dual ℂ H => (μ h0).re) _ ne
  obtain ⟨v, hv, nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hl
  refine ⟨v, l, nv, hv, fun α hα x hx => ?_⟩
  by_contra nz
  have m := lie_wt hx hv
  have nb : wt H V (α + l) ≠ ⊥ := fun b => nz (by rw [b] at m; exact (Submodule.mem_bot ℂ).mp m)
  obtain ⟨k, hk⟩ := hb.coord α hα
  have pos : 0 < ∑ i, k i := by
    refine Nat.pos_of_ne_zero fun z => (hb.sub hα).1 ?_
    rw [hk]
    exact Finset.sum_eq_zero fun i hi => by rw [Finset.sum_eq_zero_iff.mp z i hi, zero_smul]
  have val : α h0 = ((∑ i, k i : ℕ) : ℂ) := by
    rw [hk]; simp [LinearMap.sum_apply, hh0]
  have r : ((α + l) h0).re = (∑ i, k i : ℕ) + (l h0).re := by
    rw [LinearMap.add_apply, val, Complex.add_re, Complex.natCast_re]
  have pos' : (0 : ℝ) < (∑ i, k i : ℕ) := by exact_mod_cast pos
  have := max nb (by simp only [r]; linarith)
  simp only [r] at this
  linarith

include hL hH hb g in
/-- Step 1: the weight of a vector of highest weight is dominant. -/
theorem dominant {v : V} {l : Dual ℂ H} (hv : IsHighest P v l) (i : ι) :
    ∃ m : ℕ, l (cow hL hH (a i)) = m := by
  obtain ⟨m, hm, -⟩ := ladder (toEnd ℂ L V (cow hL hH (a i) : L)) (toEnd ℂ L V (e i))
    (toEnd ℂ L V (f i)) (r2 hL hH hb g i) (relEF hL hH g i) (hv.2.1 _)
    (hv.2.2 _ (hb.mem i) _ (g.he i)) hv.1
  exact ⟨m, hm⟩
end Finite

/-! ### Step 2 for irreducible representations -/
section Irr
variable [DecidableEq ι] [IsIrreducible ℂ L V]

include hL hH hb g in
/-- Step 2: an irreducible representation is the span of the words. -/
theorem layers_top {v : V} {l : Dual ℂ H} (hv : IsHighest P v l) : ⨆ k, layer f v k = ⊤ := by
  have : gen hL hH hb g hv = ⊤ := (eq_bot_or_eq_top _).resolve_left fun b => hv.1 (by
    have := mem_gen hL hH hb g hv
    rw [b] at this
    exact (LieSubmodule.mem_bot _).mp this)
  exact congrArg LieSubmodule.toSubmodule this

include hL hH hb g in
/-- Step 2: the weights are `λ - ∑ kᵢ αᵢ`. -/
theorem weight_form {v : V} {l μ : Dual ℂ H} (hv : IsHighest P v l) {x : V} (nx : x ≠ 0)
    (hx : x ∈ wt H V μ) : ∃ k : ι → ℕ, μ = l - ∑ i, k i • a i ∧ x ∈ layer f v k :=
  weights hL hH g hv.2.1 (by rw [layers_top hL hH hb g hv]; trivial) nx hx hb

include hL hH hb g in
/-- Step 2: the vector of highest weight is unique up to a factor. -/
theorem unique_highest {v v' : V} {l l' : Dual ℂ H} (hv : IsHighest P v l) (hv' : IsHighest P v' l') :
    l' = l ∧ ∃ c : ℂ, v' = c • v := by
  obtain ⟨k, hk, mk⟩ := weight_form hL hH hb g hv hv'.1 hv'.2.1
  obtain ⟨m, hm, -⟩ := weight_form hL hH hb g hv' hv.1 hv.2.1
  have z : k = 0 := by
    have s : ∑ i, (k + m) i • a i = ∑ i, (0 : ι → ℕ) i • a i := by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.zero_apply, zero_smul,
        Finset.sum_const_zero]
      have := hm
      rw [hk] at this
      rw [sub_sub, eq_comm, sub_eq_self] at this
      exact this
    funext i
    have := congrFun (hb.injective s) i
    simp only [Pi.add_apply, Pi.zero_apply] at this ⊢; omega
  subst z
  refine ⟨by rw [hk]; simp, ?_⟩
  rw [layer_zero, Submodule.mem_span_singleton] at mk
  obtain ⟨c, hc⟩ := mk
  exact ⟨c, hc.symm⟩
end Irr

/-! ### Step 3 -/
/-- A subspace that is stable under `T` contains with a sum of eigenvectors for different
eigenvalues its terms. -/
lemma terms {T : End ℂ V} {κ : Type*} {c : κ → ℂ} (hc : Function.Injective c) {N : Submodule ℂ V}
    (hN : ∀ x ∈ N, T x ∈ N) (s : Finset κ) : ∀ u : κ → V, (∀ i, T (u i) = c i • u i) →
      ∑ i ∈ s, u i ∈ N → ∀ i ∈ s, u i ∈ N := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _ _ _ i hi; simp at hi
  | insert j s hj ih =>
    intro u hu m
    have rest : ∀ i ∈ s, u i ∈ N := by
      intro i hi
      have := ih (fun i => (c i - c j) • u i) (fun i => by rw [map_smul, hu, smul_comm]) (by
        have m' := N.sub_mem (hN _ m) (N.smul_mem (c j) m)
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hj, hu, sub_self,
          zero_add] at m'
        simpa only [hu, sub_smul] using m') i hi
      exact (N.smul_mem_iff (sub_ne_zero.mpr (hc.ne (fun h : i = j => hj (h ▸ hi))))).mp this
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [Finset.sum_insert hj] at m
      exact (N.add_mem_iff_left (N.sum_mem rest)).mp m
    · exact rest i hi

section Quotient
variable [DecidableEq ι]

include hL hH hb g in
/-- Step 3: the sum of all subrepresentations without the generating vector `v` is one of them. -/
theorem sum_proper {v : V} {l : Dual ℂ H} (hv : IsHighest P v l) (gen_v : ∀ N : LieSubmodule ℂ L V, v ∈ N → N = ⊤) :
    v ∉ sSup {N : LieSubmodule ℂ L V | v ∉ N} := by
  obtain ⟨h0, hh0⟩ := hb.level
  let T := toEnd ℂ L V (h0 : L)
  let W : ℕ → Submodule ℂ V := fun n => ⨆ k : ι → ℕ, ⨆ _ : ∑ i, k i = n, layer f v k
  let c : ℕ → ℂ := fun n => l h0 - n
  have hc : Function.Injective c := fun m n h => by
    have := sub_right_injective h
    exact_mod_cast this
  have eig (n : ℕ) : ∀ x ∈ W n, T x = c n • x := by
    intro x hx
    have le : W n ≤ T.eigenspace (c n) := iSup₂_le fun k hk y hy => by
      rw [End.mem_eigenspace_iff]
      have := layer_weight hL hH g hv.2.1 k hy h0
      change ⁅(h0 : L), y⁆ = _
      rw [this]
      congr 1
      rw [LinearMap.sub_apply, ← hk]
      simp [c, LinearMap.sum_apply, hh0]
    exact End.mem_eigenspace_iff.mp (le hx)
  have top : ⨆ n, W n = ⊤ := by
    have : gen hL hH hb g hv = ⊤ := gen_v _ (mem_gen hL hH hb g hv)
    have : ⨆ k, layer f v k = ⊤ := congrArg LieSubmodule.toSubmodule this
    rw [eq_top_iff, ← this]
    exact iSup_le fun k => le_iSup_of_le (∑ i, k i) (le_iSup₂_of_le k rfl le_rfl)
  have w0 : W 0 ≤ Submodule.span ℂ {v} := iSup₂_le fun k hk => by
    have : k = 0 := funext fun i => (Finset.sum_eq_zero_iff.mp hk) i (Finset.mem_univ i)
    rw [this, layer_zero]
  have v0 : T v = c 0 • v := by
    simp only [c, Nat.cast_zero, sub_zero]; exact hv.2.1 h0
  -- the sum of the spaces for the other weights
  let K : Submodule ℂ V := ⨆ n : ℕ, W (n + 1)
  have vK : v ∉ K := fun m => by
    obtain ⟨n, hn, -⟩ := Ladders.pick (T := T) (g := fun n : ℕ => c (n + 1))
      (fun m n h => by have := hc h; omega) (fun n => eig (n + 1)) m hv.1 v0
    have := hc hn
    omega
  have le (N : LieSubmodule ℂ L V) (hN : v ∉ N) : N.toSubmodule ≤ K := by
    intro x hx
    have m : x ∈ ⨆ n, W n := by rw [top]; trivial
    obtain ⟨u, hu, hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp W x).mp m
    have t := terms (T := T) hc (N := N.toSubmodule) (fun x hx => N.lie_mem hx) u.support u
      (fun i => eig i _ (hu i)) (by rw [show ∑ i ∈ u.support, u i = x from hs]; exact hx)
    rw [← hs]
    refine Submodule.sum_mem _ fun i hi => ?_
    cases i with
    | succ n => exact Submodule.mem_iSup_of_mem n (hu _)
    | zero =>
      exfalso
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (w0 (hu 0))
      have := t 0 hi
      rw [← hd] at this
      refine hN ((N.toSubmodule.smul_mem_iff fun z => ?_).mp this)
      rw [z, zero_smul] at hd
      exact (Finsupp.mem_support_iff.mp hi) hd.symm
  intro m
  refine vK ?_
  rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sSup_toSubmodule] at m
  refine (sSup_le ?_ : _ ≤ K) m
  rintro _ ⟨N, hN, rfl⟩
  exact le N hN

omit [FiniteDimensional ℂ L] in
lemma highest_map {W : Type*} [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]
    {v : V} {l : Dual ℂ H} (hv : IsHighest P v l) (T : V →ₗ⁅ℂ,L⁆ W) (h : T v ≠ 0) :
    IsHighest P (T v) l :=
  ⟨h, fun x => by rw [← LieModuleHom.map_lie, hv.2.1 x, map_smul], fun α hα x hx => by
    rw [← LieModuleHom.map_lie, hv.2.2 α hα x hx, map_zero]⟩

include hL hH hb g in
/-- Step 3: the quotient by the sum of all subrepresentations without `v` is irreducible. -/
theorem irreducible_quotient {v : V} {l : Dual ℂ H} (hv : IsHighest P v l)
    (gv : ∀ N : LieSubmodule ℂ L V, v ∈ N → N = ⊤) :
    IsIrreducible ℂ L (V ⧸ sSup {N : LieSubmodule ℂ L V | v ∉ N}) ∧
      IsHighest P (LieSubmodule.Quotient.mk' (sSup {N : LieSubmodule ℂ L V | v ∉ N}) v) l := by
  let N := sSup {N : LieSubmodule ℂ L V | v ∉ N}
  have vN : v ∉ N := sum_proper hL hH hb g hv gv
  let q := LieSubmodule.Quotient.mk' N
  have qv : q v ≠ 0 := fun z => vN ((LieSubmodule.Quotient.mk_eq_zero N).mp z)
  have : Nontrivial (V ⧸ N) := ⟨q v, 0, qv⟩
  refine ⟨IsIrreducible.mk fun S hS => ?_, highest_map hv q qv⟩
  by_cases m : v ∈ S.comap q
  · have t := gv _ m
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, rfl⟩ := LieSubmodule.Quotient.surjective_mk' N x
    have : y ∈ S.comap q := by rw [t]; trivial
    exact this
  · have le : S.comap q ≤ N := le_sSup m
    refine absurd ((LieSubmodule.eq_bot_iff S).mpr fun x hx => ?_) hS
    obtain ⟨y, rfl⟩ := LieSubmodule.Quotient.surjective_mk' N x
    exact (LieSubmodule.Quotient.mk_eq_zero N).mpr (le hx)

include hL hH hb in
/-- Step 3: existence, for every `λ`. -/
theorem exists_irreducible (l : Dual ℂ H) : ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V)
    (_ : LieRingModule L V) (_ : LieModule ℂ L V) (_ : IsIrreducible ℂ L V) (v : V),
    IsHighest P v l := by
  obtain ⟨e, f, g⟩ := exists_gen hL hH hb
  obtain ⟨M, _, _, _, _, v, hv, gv, -⟩ := Verma.exists_verma.{u, u} hL hH hb l
  obtain ⟨irr, h⟩ := irreducible_quotient hL hH hb g hv gv
  exact ⟨_, _, _, _, _, irr, _, h⟩

include hL hH hb g in
/-- Step 3: every irreducible quotient of a representation generated by a vector of highest weight
is the quotient by the sum of the subrepresentations without this vector. -/
lemma quotient_unique {X : Type*} [AddCommGroup X] [Module ℂ X] [LieRingModule L X]
    [LieModule ℂ L X] [IsIrreducible ℂ L X] {m : V} {l : Dual ℂ H} (hm : IsHighest P m l)
    (gm : ∀ N : LieSubmodule ℂ L V, m ∈ N → N = ⊤) (T : V →ₗ⁅ℂ,L⁆ X) (nz : T m ≠ 0) :
    Nonempty ((V ⧸ sSup {N : LieSubmodule ℂ L V | m ∉ N}) ≃ₗ⁅ℂ,L⁆ X) := by
  refine Maps.quotient T _ (Maps.surjective_of_ne T nz) fun y => ?_
  have kl : T.ker ≤ sSup {N : LieSubmodule ℂ L V | m ∉ N} := le_sSup nz
  refine ⟨fun h => kl h, fun h => ?_⟩
  have b : (sSup {N : LieSubmodule ℂ L V | m ∉ N}).map T = ⊥ := by
    refine (eq_bot_or_eq_top _).resolve_right fun t => sum_proper hL hH hb g hm gm ?_
    have : T m ∈ (sSup {N : LieSubmodule ℂ L V | m ∉ N}).map T := by rw [t]; trivial
    obtain ⟨z, hz, e⟩ := (LieSubmodule.mem_map _).mp this
    have : m - z ∈ T.ker := by rw [LieModuleHom.mem_ker, map_sub, e, sub_self]
    have := add_mem (kl this) hz
    rwa [sub_add_cancel] at this
  have : T y ∈ (sSup {N : LieSubmodule ℂ L V | m ∉ N}).map T := LieSubmodule.mem_map_of_mem h
  rw [b] at this
  exact (LieSubmodule.mem_bot _).mp this

include hL hH hb in
/-- Step 3: uniqueness: `M(λ)` has one irreducible quotient. -/
theorem unique_irreducible {l : Dual ℂ H} {V W : Type w} [AddCommGroup V] [Module ℂ V]
    [LieRingModule L V] [LieModule ℂ L V] [IsIrreducible ℂ L V] [AddCommGroup W]
    [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W] [IsIrreducible ℂ L W] {v : V} {w : W}
    (hv : IsHighest P v l) (hw : IsHighest P w l) : Nonempty (V ≃ₗ⁅ℂ,L⁆ W) := by
  obtain ⟨e, f, g⟩ := exists_gen hL hH hb
  obtain ⟨M, _, _, _, _, m, hm, gm, all⟩ := Verma.exists_verma.{u, w} hL hH hb l
  obtain ⟨S, hS⟩ := all V v hv
  obtain ⟨T, hT⟩ := all W w hw
  obtain ⟨A⟩ := quotient_unique hL hH hb g hm gm S (by rw [hS]; exact hv.1)
  obtain ⟨B⟩ := quotient_unique hL hH hb g hm gm T (by rw [hT]; exact hw.1)
  exact ⟨A.symm.trans B⟩
end Quotient

end Arche.Lessons.LieStructure.Irreducible
