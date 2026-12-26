import Arche.Lessons.Astra.LinearProjectiveSpace1.Extend
namespace Arche.Lessons.Astra.LinearProjectiveSpace1.Frames
open scoped LinearAlgebra.Projectivization MatrixGroups Matrix
open Matrix MulAction Projectivization
variable {F : Type*} [Field F] {n : ℕ}
local notation "V" => (Fin n → F)
local notation "P" => ℙ F V

open Module Submodule
open scoped Classical
noncomputable section

local notation "Tup" => ((Fin n → P) × P)
local notation "B" => Basis (Fin n) F V

def spans (x : Fin n → P) : Prop := (⨆ i, (x i).submodule) = ⊤

/-- Omit the last point, or omit point j and put the last one there. -/
def frame (x : Tup) : Prop := spans x.1 ∧ ∀ j, spans (Function.update x.1 j x.2)

lemma span_rep (x : Fin n → P) : spans x ↔ span F (Set.range fun i => (x i).rep) = ⊤ := by
  rw [span_range_eq_iSup]
  have h (p : P) : F ∙ p.rep = p.submodule := by
    rw [← submodule_mk p.rep p.rep_ne_zero,mk_rep]
  simp_rw [h]
  rfl

lemma coord (b : B) (i : Fin n) : b.coord i (∑ j, b j) = 1 := by
  simp [Basis.coord_apply]

variable [Nonempty (Fin n)]

lemma nz (b : B) : ∑ j, b j ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty (Fin n)›
  intro h
  have := coord b i
  rw [h,map_zero] at this
  exact zero_ne_one this

def tuple (b : B) : Tup := (fun i => Projectivization.mk F (b i) (b.ne_zero i),
    Projectivization.mk F _ (nz b))

lemma standard (b : B) : frame (tuple b) := by
  constructor
  · simp only [spans,tuple,submodule_mk,← span_range_eq_iSup,b.span_eq]
  · intro j
    let W := ⨆ i, (Function.update (tuple b).1 j (tuple b).2 i).submodule
    change W = ⊤
    have other (i : Fin n) (hi : i ≠ j) : b i ∈ W := by
      apply mem_iSup_of_mem i
      simp [Function.update_of_ne hi,tuple,submodule_mk]
    have total : ∑ i, b i ∈ W := by
      apply mem_iSup_of_mem j
      simp [tuple,submodule_mk]
    apply top_unique
    rw [← b.span_eq,span_le]
    rintro _ ⟨i,rfl⟩
    by_cases hi : i = j
    · subst i
      have rest : ∑ i ∈ Finset.univ.erase j, b i ∈ W := W.sum_mem
        (fun i h => other i (Finset.mem_erase.mp h).1)
      have h := W.sub_mem total rest
      rwa [← Finset.add_sum_erase _ b (Finset.mem_univ j),add_sub_cancel_right] at h
    exact other i hi

lemma adapt (x : Tup) (h : frame x) : ∃ b : B, tuple b = x := by
  let b : B := basisOfTopLeSpanOfCardEqFinrank (fun i => (x.1 i).rep)
    ((span_rep x.1).mp h.1).ge (by simp)
  have hb (i : Fin n) : b i = (x.1 i).rep := by simp [b]
  have ne (j : Fin n) : b.repr x.2.rep j ≠ 0 := by
    intro e
    have zero : ⊤ ≤ LinearMap.ker (b.coord j) := by
      rw [← (span_rep _).mp (h.2 j),span_le]
      rintro _ ⟨i,rfl⟩
      rw [SetLike.mem_coe,LinearMap.mem_ker]
      by_cases hi : i = j
      · subst i
        simpa using e
      · dsimp only
        rw [Function.update_of_ne hi,← hb,Basis.coord_apply,Basis.repr_self,
          Finsupp.single_eq_of_ne (Ne.symm hi)]
    have hh := LinearMap.mem_ker.mp (zero (show b j ∈ (⊤ : Submodule F V) from trivial))
    simp at hh
  let a (i : Fin n) := Units.mk0 _ (ne i)
  refine ⟨b.unitsSMul a,Prod.ext ?_ ?_⟩
  · funext i
    change Projectivization.mk F _ _ = x.1 i
    rw [← mk_rep (x.1 i),mk_eq_mk_iff]
    exact ⟨a i,by rw [Basis.unitsSMul_apply,hb]⟩
  · change Projectivization.mk F _ _ = x.2
    rw [← mk_rep x.2,mk_eq_mk_iff']
    exact ⟨1,by rw [one_smul]; simp_rw [Basis.unitsSMul_apply]; exact (b.sum_repr x.2.rep).symm⟩

lemma unique (b c : B) (h : tuple b = tuple c) : ∃ a : Fˣ, ∀ i, b i = a • c i := by
  have hi (i : Fin n) := congrFun (congrArg Prod.fst h) i
  simp only [tuple,mk_eq_mk_iff] at hi
  choose u hu using hi
  obtain ⟨a,ha⟩ := (mk_eq_mk_iff F _ _ (nz b) (nz c)).mp (congrArg Prod.snd h)
  refine ⟨a,fun i => ?_⟩
  have e := congrArg (c.coord i) ha
  simp_rw [← hu] at e
  change c.coord i (a.val • ∑ j, c j) = c.coord i (∑ j, (u j).val • c j) at e
  rw [map_smul,coord,smul_eq_mul,mul_one,Basis.coord_apply,c.repr_sum_self] at e
  rw [← hu,Units.smul_def,Units.smul_def,e]


local notation "G" => GL (Fin n) F
local notation "Q" => PGL(Fin n,F)
open Matrix.GeneralLinearGroup

lemma image (b : B) (g : G) :
    ProjGenLinGroup.mk g • tuple b = tuple (b.map (toLin g).toLinearEquiv) := by
  apply Prod.ext
  · funext i
    rfl
  · change g • Projectivization.mk F _ (nz b) = Projectivization.mk F _ _
    rw [smul_mk,mk_eq_mk_iff']
    refine ⟨1,?_⟩
    simp only [one_smul,Basis.map_apply,← map_sum]
    rfl

lemma closed (x : Tup) (hx : frame x) (q : Q) : frame (q • x) := by
  obtain ⟨b,rfl⟩ := adapt x hx
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective q
  rw [image]
  exact standard _

lemma sharp (x y : Tup) (hx : frame x) (hy : frame y) :
    ∃! q : Q, q • x = y := by
  obtain ⟨b,rfl⟩ := adapt x hx
  obtain ⟨c,rfl⟩ := adapt y hy
  let e := b.equiv c (Equiv.refl (Fin n))
  let g : G := toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  have hb : b.map (toLin g).toLinearEquiv = c := by
    ext i
    simp [g,e]
  refine ⟨ProjGenLinGroup.mk g,by dsimp only; rw [image,hb],?_⟩
  intro q hq
  obtain ⟨t,rfl⟩ := ProjGenLinGroup.mk_surjective q
  rw [image] at hq
  obtain ⟨a,ha⟩ := unique _ _ hq
  symm
  apply ProjGenLinGroup.mk_eq_mk_iff.mpr
  refine ⟨a,toLin.injective (Units.ext (b.ext fun i => ?_))⟩
  change (g * GeneralLinearGroup.scalar (Fin n) a) • b i = t • b i
  have hgi : g • b i = c i := congrArg (fun z : B => z i) hb
  have ht : t • b i = a • c i := ha i
  rw [mul_smul,ht]
  have sc : GeneralLinearGroup.scalar (Fin n) a • b i = a.val • b i := by
    change (Matrix.scalar (Fin n) a.val) *ᵥ b i = _
    simp
  rw [sc]
  change (toLin g).toLinearEquiv (a.val • b i) = a.val • c i
  rw [map_smul,show (toLin g).toLinearEquiv (b i) = c i from hgi]

lemma stabilizer (x : Tup) (hx : frame x) (g : G) :
    g • x = x ↔ ∃ a : Fˣ, GeneralLinearGroup.scalar (Fin n) a = g := by
  rw [← MonoidHom.mem_range,← GeneralLinearGroup.center_eq_range_scalar,
    ← ProjGenLinGroup.mk_eq_one]
  change ProjGenLinGroup.mk g • x = x ↔ _
  exact ⟨fun h => (sharp x x hx hx).unique h (one_smul _ _),fun h => by rw [h,one_smul]⟩

lemma count [Finite F] : Nat.card {x : Tup // frame x} = Nat.card Q ∧
    Nat.card Q = Nat.card G / (Nat.card F - 1) := by
  let b : B := Pi.basisFun F _
  let f : Q → {x : Tup // frame x} := fun q => ⟨q • tuple b,closed _ (standard b) q⟩
  have bij : Function.Bijective f := by
    constructor
    · intro q t he
      exact (sharp _ _ (standard b) (f t).2).unique (congrArg Subtype.val he) rfl
    · intro y
      obtain ⟨q,hq,_⟩ := sharp _ _ (standard b) y.property
      exact ⟨q,Subtype.ext hq⟩
  refine ⟨(Nat.card_congr (Equiv.ofBijective f bij)).symm,?_⟩
  have inj : Function.Injective (GeneralLinearGroup.scalar (Fin n) (R := F)) := by
    intro a b h
    obtain ⟨i⟩ := ‹Nonempty (Fin n)›
    apply Units.ext
    simpa using congrArg (fun g : G => g.val i i) h
  have card : Nat.card (Subgroup.center G) = Nat.card F - 1 := by
    rw [GeneralLinearGroup.center_eq_range_scalar,
        ← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv,Nat.card_units]
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
  rw [card] at h
  rw [h,Nat.mul_div_cancel _ (by rw [← Nat.card_units]; exact Nat.card_pos)]
  rfl


omit [Nonempty (Fin n)] in
/-- The first n representatives are a basis however they are chosen. -/
lemma basis (x : Tup) (hx : frame x) (v : Fin n → V) (hv : ∀ i, v i ≠ 0)
    (he : ∀ i, Projectivization.mk F (v i) (hv i) = x.1 i) :
    ∃ b : B, ∀ i, b i = v i := by
  have h : span F (Set.range v) = ⊤ := by
    rw [span_range_eq_iSup]
    have hi (i : Fin n) : F ∙ v i = (x.1 i).submodule := by
      rw [← he i,submodule_mk]
    simp_rw [hi]
    exact hx.1
  exact ⟨basisOfTopLeSpanOfCardEqFinrank v h.ge (by simp),by simp⟩

theorem certificate (_hn : 2 ≤ n) :
    frame (tuple (Pi.basisFun F (Fin n))) ∧
    (∀ x : Tup, frame x → ∀ (v : Fin n → V) (hv : ∀ i, v i ≠ 0),
      (∀ i, Projectivization.mk F (v i) (hv i) = x.1 i) → ∃ b : B, ∀ i, b i = v i) ∧
    (∀ x : Tup, frame x → ∃ b : B, tuple b = x) ∧
    (∀ b c : B, tuple b = tuple c → ∃ a : Fˣ, ∀ i, b i = a • c i) ∧
    (∀ x : Tup, frame x → ∀ q : Q, frame (q • x)) ∧
    (∀ x y : Tup, frame x → frame y → ∃! q : Q, q • x = y) ∧
    (∀ x : Tup, frame x → ∀ g : G, g • x = x ↔ ∃ a : Fˣ, GeneralLinearGroup.scalar (Fin n) a = g) ∧
    (Finite F → Nat.card {x : Tup // frame x} = Nat.card Q ∧
      Nat.card Q = Nat.card G / (Nat.card F - 1)) :=
  ⟨standard _,basis,adapt,unique,closed,sharp,stabilizer,fun _ => count⟩

end
end Arche.Lessons.Astra.LinearProjectiveSpace1.Frames
