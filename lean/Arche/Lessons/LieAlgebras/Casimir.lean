import Arche.Lessons.LieAlgebras.Shared

/-! Steps 1 and 2 of ring.lie.sl2-reducible.proof: the operator `C = ef + fe + h²/2`, chains of invariant
subspaces whose quotients are the `V_l`, and what they say about the eigenvalues of `h`. -/
noncomputable section
namespace Arche.Lessons.LieAlgebras.Casimir
open Module Module.End
open Sl2 (Space up down wt unitVec)
open Shared

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {H E F : Module.End ℂ V}

/-- The operator `C = ef + fe + h²/2`. -/
def casimir (H E F : Module.End ℂ V) : Module.End ℂ V := E * F + F * E + (1/2:ℂ) • (H * H)

/-- Step 1: `C` commutes with `e`, `f` and `h`. -/
lemma commutes (t : Triple H E F) : Commute (casimir H E F) H ∧ Commute (casimir H E F) E ∧
    Commute (casimir H E F) F := by
  refine ⟨?_,?_,?_⟩ <;> ext x <;>
    simp only [casimir,mul_apply_eq_comp,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
      t.he,t.hf,t.ef] <;> module

/-- Step 1: `C = 2fe + h + h²/2` is `m(m+2)/2` at the top `v₀` of `V_m`, and it has the same value at
each `f^k v₀`. -/
lemma onModel (m : ℕ) (x : Space m) :
    casimir (wt m) (up m) (down m) x = ((m:ℂ) * (m + 2) / 2) • x := by
  have t := triple m
  obtain ⟨h,e,_,r⟩ := Sl2.model m
  have key (k : ℕ) (hk : k < m + 1) : casimir (wt m) (up m) (down m) (unitVec m ⟨k,hk⟩) =
      ((m:ℂ) * (m + 2) / 2) • unitVec m ⟨k,hk⟩ := by
    induction k with
    | zero =>
      have h0 := h 0
      change casimir (wt m) (up m) (down m) (unitVec m 0) = _ • unitVec m 0
      simp only [casimir,mul_apply_eq_comp,LinearMap.add_apply,LinearMap.smul_apply,t.ef,e,h0,
        map_zero,map_smul]
      simp only [Fin.val_zero,Nat.cast_zero]
      module
    | succ k ih =>
      rw [← (r k (by omega)).2,← mul_apply_eq_comp,(commutes t).2.2.eq,mul_apply_eq_comp,
        ih (by omega),map_smul]
  have : casimir (wt m) (up m) (down m) = ((m:ℂ) * (m + 2) / 2) • 1 := by
    refine (Pi.basisFun ℂ (Fin (m+1))).ext fun k => ?_
    rw [Pi.basisFun_apply]
    exact key k.val k.isLt
  rw [this]
  rfl

/-- `U ≤ U'` are invariant subspaces with `U'/U ≅ V_l`: the map `T`, restricted to `U'`, respects `h`,
`e`, `f`, is onto `V_l` and has the kernel `U`. -/
structure Layer (H E F : Module.End ℂ V) (U U' : Submodule ℂ V) (l : ℕ) (T : V →ₗ[ℂ] Space l) :
    Prop where
  le : U ≤ U'
  sh : ∀ x ∈ U', H x ∈ U'
  se : ∀ x ∈ U', E x ∈ U'
  sf : ∀ x ∈ U', F x ∈ U'
  onto : ∀ y, ∃ x ∈ U', T x = y
  ker : ∀ x ∈ U', T x = 0 ↔ x ∈ U
  th : ∀ x ∈ U', T (H x) = wt l (T x)
  te : ∀ x ∈ U', T (E x) = up l (T x)
  tf : ∀ x ∈ U', T (F x) = down l (T x)

/-- `0 = U₀ ⊂ U₁ ⊂ ⋯ ⊂ U_r`, where the quotients are isomorphic to the `V_l` for the `l` in the list
(the last quotient comes first). -/
inductive Chain (H E F : Module.End ℂ V) : List ℕ → Submodule ℂ V → Prop
  | nil : Chain H E F [] ⊥
  | cons {ls : List ℕ} {U U' : Submodule ℂ V} {l : ℕ} (c : Chain H E F ls U) (T : V →ₗ[ℂ] Space l)
      (h : Layer H E F U U' l T) : Chain H E F (l :: ls) U'

lemma Chain.stable {ls : List ℕ} {U : Submodule ℂ V} (c : Chain H E F ls U) :
    (∀ x ∈ U, H x ∈ U) ∧ (∀ x ∈ U, E x ∈ U) ∧ ∀ x ∈ U, F x ∈ U := by
  cases c with
  | nil => simp
  | cons c T h => exact ⟨h.sh,h.se,h.sf⟩

variable [FiniteDimensional ℂ V]

/-- Above an invariant subspace `U ≠ V` there is a next one: `V/U` contains some `V_l`, since it contains
a vector with `ev = 0` and `hv = μv`. -/
lemma next (t : Triple H E F) {U : Submodule ℂ V} (sh : ∀ x ∈ U, H x ∈ U) (se : ∀ x ∈ U, E x ∈ U)
    (sf : ∀ x ∈ U, F x ∈ U) (ne : U ≠ ⊤) :
    ∃ (U' : Submodule ℂ V) (l : ℕ) (T : V →ₗ[ℂ] Space l), Layer H E F U U' l T := by
  let H' := U.mapQ U H sh
  let E' := U.mapQ U E se
  let F' := U.mapQ U F sf
  have : Nontrivial (V ⧸ U) := Submodule.Quotient.nontrivial_iff.mpr ne
  have t' : Triple H' E' F' := by
    refine ⟨fun x => ?_,fun x => ?_,fun x => ?_⟩ <;> obtain ⟨x,rfl⟩ := U.mkQ_surjective x
    · exact congrArg U.mkQ (t.he x)
    · exact congrArg U.mkQ (t.hf x)
    · exact congrArg U.mkQ (t.ef x)
  obtain ⟨a,v,hn,hv,hh⟩ := Sl2.highest H' E' t'.he
  obtain ⟨l,S,_,inj,_,th,te,tf⟩ := Sl2.embedding H' E' F' hh hv hn t'.hf t'.ef
  obtain ⟨P,hP⟩ := S.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have PS (y) : P (S y) = y := LinearMap.congr_fun hP y
  have moves {A : Module.End ℂ V} {A' : Module.End ℂ (V ⧸ U)} {B : Module.End ℂ (Space l)}
      (h : ∀ x, U.mkQ (A x) = A' (U.mkQ x)) (g : S.comp B = A'.comp S) {x : V}
      (hx : x ∈ (LinearMap.range S).comap U.mkQ) : A x ∈ (LinearMap.range S).comap U.mkQ ∧
        P (U.mkQ (A x)) = B (P (U.mkQ x)) := by
    obtain ⟨y,hy⟩ := hx
    have : U.mkQ (A x) = S (B y) := by rw [h,← hy]; exact (LinearMap.congr_fun g y).symm
    exact ⟨⟨_,this.symm⟩,by rw [this,PS,← hy,PS]⟩
  refine ⟨(LinearMap.range S).comap U.mkQ,l,P.comp U.mkQ,?_,fun x hx => (moves (fun _ => rfl) th hx).1,
    fun x hx => (moves (fun _ => rfl) te hx).1,fun x hx => (moves (fun _ => rfl) tf hx).1,
    fun y => ?_,fun x hx => ?_,fun x hx => (moves (fun _ => rfl) th hx).2,
    fun x hx => (moves (fun _ => rfl) te hx).2,fun x hx => (moves (fun _ => rfl) tf hx).2⟩
  · intro x hx
    refine ⟨0,?_⟩
    rw [map_zero]
    exact ((Submodule.Quotient.mk_eq_zero U).mpr hx).symm
  · obtain ⟨x,hx⟩ := U.mkQ_surjective (S y)
    exact ⟨x,⟨y,hx.symm⟩,by rw [LinearMap.comp_apply,hx,PS]⟩
  · obtain ⟨y,hy⟩ := hx
    rw [LinearMap.comp_apply,← hy,PS]
    refine Iff.trans ?_ (Submodule.Quotient.mk_eq_zero U)
    change _ ↔ U.mkQ x = 0
    rw [← hy,map_eq_zero_iff S inj]

/-- A chain of invariant subspaces from `0` to `V` exists. -/
lemma chainExists (t : Triple H E F) : ∃ ls, Chain H E F ls ⊤ := by
  suffices ∀ n ls U, Chain H E F ls U → finrank ℂ V - finrank ℂ U ≤ n → ∃ ls, Chain H E F ls ⊤ from
    this _ _ _ .nil le_rfl
  intro n
  induction n with
  | zero =>
    intro ls U c h
    have : U = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm U.finrank_le (by omega))
    exact ⟨ls,this ▸ c⟩
  | succ n ih =>
    intro ls U c h
    by_cases ne : U = ⊤
    · exact ⟨ls,ne ▸ c⟩
    obtain ⟨U',l,T,g⟩ := next t c.stable.1 c.stable.2.1 c.stable.2.2 ne
    refine ih _ _ (.cons c T g) ?_
    have lt : U < U' := by
      refine lt_of_le_of_ne g.le fun e => ?_
      obtain ⟨x,hx,hy⟩ := g.onto (unitVec l 0)
      rw [(g.ker x hx).mpr (e ▸ hx)] at hy
      simpa [unitVec] using congrFun hy 0
    have := Submodule.finrank_lt_finrank_of_lt lt
    omega

/-- In a decomposition the parts cannot be made smaller. -/
lemma tight {ι : Type*} {M : Type*} [AddCommGroup M] [Module ℂ M] {A B : ι → Submodule ℂ M}
    (le : ∀ i, A i ≤ B i) (ind : iSupIndep B) (top : ⨆ i, A i = ⊤) (i : ι) : A i = B i := by
  refine le_antisymm (le i) fun x hx => ?_
  have : x ∈ A i ⊔ ⨆ (j) (_ : j ≠ i), A j := by
    rw [← iSup_split_single A i,top]
    trivial
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp this
  have : b ∈ B i := (Submodule.add_mem_iff_right _ (le i ha)).mp hx
  have z := Submodule.disjoint_def.mp (ind i) b this
    ((iSup_mono fun j => iSup_mono fun _ => le j) hb)
  rw [z,add_zero]
  exact ha

/-- The eigenvalues of `h`, with multiplicities, on `U'` are those on `U` and on `U'/U ≅ V_l`. -/
lemma layerCount {U U' : Submodule ℂ V} {l : ℕ} {T : V →ₗ[ℂ] Space l} (g : Layer H E F U U' l T)
    (μ : ℂ) : finrank ℂ ↥(U' ⊓ maxGenEigenspace H μ) =
      finrank ℂ (maxGenEigenspace (wt l) μ) + finrank ℂ ↥(U ⊓ maxGenEigenspace H μ) := by
  have pow (μ : ℂ) (k : ℕ) {x : V} (hx : x ∈ U') : ((H - μ • 1) ^ k) x ∈ U' ∧
      T (((H - μ • 1) ^ k) x) = ((wt l - μ • 1) ^ k) (T x) := by
    induction k with
    | zero => exact ⟨hx,rfl⟩
    | succ k ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,← ih.2]
      refine ⟨U'.sub_mem (g.sh _ ih.1) (U'.smul_mem _ ih.1),?_⟩
      simp [g.th _ ih.1]
  have image : (U' ⊓ maxGenEigenspace H μ).map T = maxGenEigenspace (wt l) μ := by
    refine tight (A := fun μ => (U' ⊓ maxGenEigenspace H μ).map T) (fun μ => ?_)
      (independent_maxGenEigenspace (wt l)) ?_ μ
    · rintro _ ⟨x,⟨hx,h⟩,rfl⟩
      obtain ⟨k,hk⟩ := (mem_maxGenEigenspace _ _ _).mp h
      exact (mem_maxGenEigenspace _ _ _).mpr ⟨k,by rw [← (pow μ k hx).2,hk,map_zero]⟩
    · rw [← Submodule.map_iSup]
      have : ⨆ μ, U' ⊓ maxGenEigenspace H μ = U' := by
        have := Submodule.inf_iSup_genEigenspace (p := U') (f := H) g.sh ⊤
        rw [← this]
        exact inf_eq_left.mpr (by rw [show ⨆ μ, H.genEigenspace μ ⊤ = ⊤ from
          iSup_maxGenEigenspace_eq_top H]; exact le_top)
      rw [this,eq_top_iff]
      intro y _
      obtain ⟨x,hx,hy⟩ := g.onto y
      exact ⟨x,hx,hy⟩
  have rn := LinearMap.finrank_range_add_finrank_ker (T.domRestrict (U' ⊓ maxGenEigenspace H μ))
  rw [LinearMap.range_domRestrict,image] at rn
  rw [← rn,LinearMap.ker_domRestrict]
  congr 1
  rw [← (Submodule.comapSubtypeEquivOfLe (inf_le_inf_right (maxGenEigenspace H μ) g.le)).finrank_eq]
  refine congrArg (fun S : Submodule ℂ ↥(U' ⊓ maxGenEigenspace H μ) => finrank ℂ S) ?_
  ext ⟨x,hx⟩
  simp only [Submodule.mem_comap,LinearMap.mem_ker,Submodule.subtype_apply,Submodule.mem_inf]
  rw [g.ker x hx.1]
  exact ⟨fun h => ⟨h,hx.2⟩,fun h => h.1⟩

end Arche.Lessons.LieAlgebras.Casimir
