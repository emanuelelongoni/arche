import Arche.Lessons.Astra.LinearUnitriangularAndHeisenberg1.Series
import Arche.Lessons.Astra.LinearGlAndSl1.Split
import Arche.Lessons.Astra.LinearTransvections1.Relations
namespace Arche.Lessons.Astra.LinearUnitriangularAndHeisenberg1.Solvable
open Shared Series
open Matrix Subgroup
open scoped MatrixGroups commutatorElement
open Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Shared
open Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Powers
variable {F : Type*} [Field F] {n k m i j : ℕ}


abbrev B (F : Type*) [Field F] (n : ℕ) := Arche.Lessons.Astra.LinearGlAndSl1.Shared.B n F
def emb (F : Type*) [Field F] (n : ℕ) : U F n →* B F n := inclusion (fun _ h => h.1)
lemma inj : Function.Injective (emb F n) := inclusion_injective _

lemma unipotent (F : Type*) [Field F] (n d : ℕ) :
    Subgroup.derivedSeries (U F n) d = level F n (2^d) := by
  induction d with
  | zero => rw [Subgroup.derivedSeries_zero,pow_zero,first]
  | succ d ih =>
    rw [Subgroup.derivedSeries_succ,ih,comm_eq F n _ _ (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by decide)),pow_succ,
      mul_two]

lemma vanish (F : Type*) [Field F] (n d : ℕ) :
    Subgroup.derivedSeries (U F n) d = ⊥ ↔ n ≤ 2^d := by
  rw [unipotent,top_test F n _ (Nat.one_le_pow _ _ (by decide))]

noncomputable abbrev diagMap (F : Type*) [Field F] (n : ℕ) :=
  Arche.Lessons.Astra.LinearGlAndSl1.Split.delta (B F n) (fun _ => Iff.rfl)

lemma range : (emb F n).range = (diagMap F n).ker := by
  ext g
  rw [show g ∈ (diagMap F n).ker ↔ ∀ i, g.val.val i i = 1 from
    Arche.Lessons.Astra.LinearGlAndSl1.Split.unitriangular (B F n) (fun _ => Iff.rfl) g]
  constructor
  · rintro ⟨x,rfl⟩
    exact x.property.2
  · intro h
    exact ⟨⟨g.val,g.property,h⟩,rfl⟩

lemma before : _root_.commutator (B F n) ≤ (emb F n).range := by
  rw [range]
  exact Group.Abelianization.commutator_le_ker (diagMap F n)

lemma after (a : F) (ha : a ≠ 0) (h1 : a ≠ 1) :
    (emb F n).range ≤ _root_.commutator (B F n) := by
  rw [MonoidHom.range_eq_map,← first F n,generators F n 1 le_rfl,map_le_iff_le_comap,closure_le]
  rintro _ ⟨i,j,h,_,c,rfl⟩
  let t : Fin n → Fˣ := fun k => if k = i then Units.mk0 a ha else 1
  let D := Arche.Lessons.Astra.LinearGlAndSl1.Split.tau (B F n) (fun _ => Iff.rfl) t
  let d := fun k => (t k).val
  have hd : D.val.val = diagonal d := rfl
  have hi : d i = a := by simp [d,t]
  have hj : d j = 1 := by simp [d,t,h.ne']
  let b := c / (a-1)
  have e := Arche.Lessons.Astra.LinearTransvections1.Relations.diagComm D.val d hd h.ne b
  rw [hi,hj,inv_one,mul_one,show (a-1)*b = c from mul_div_cancel₀ _ (sub_ne_zero.mpr h1)] at e
  have eq : ⁅D,emb F n (X h b)⁆ = emb F n (X h c) := by
    have lift (x : F) : SpecialLinearGroup.toGL
        (Arche.Lessons.Astra.LinearTransvections1.Relations.E h.ne x) = (emb F n (X h x)).val :=
      Units.ext rfl
    rw [lift,lift] at e
    exact Subtype.ext e
  change emb F n (X h c) ∈ _root_.commutator (B F n)
  rw [← eq]
  exact commutator_mem_commutator (mem_top _) (mem_top _)

lemma series_le (d : ℕ) : Subgroup.derivedSeries (B F n) (d+1) ≤
    (Subgroup.derivedSeries (U F n) d).map (emb F n) := by
  induction d with
  | zero => rw [Subgroup.derivedSeries_one,Subgroup.derivedSeries_zero,← MonoidHom.range_eq_map]; exact before
  | succ d ih =>
    rw [Subgroup.derivedSeries_succ,Subgroup.derivedSeries_succ (U F n),map_commutator]
    exact commutator_mono ih ih

lemma series_eq (a : F) (ha : a ≠ 0) (h1 : a ≠ 1) (d : ℕ) :
    Subgroup.derivedSeries (B F n) (d+1) =
    (Subgroup.derivedSeries (U F n) d).map (emb F n) := by
  induction d with
  | zero =>
    rw [Subgroup.derivedSeries_one,Subgroup.derivedSeries_zero,← MonoidHom.range_eq_map]
    exact le_antisymm before (after a ha h1)
  | succ d ih =>
    rw [Subgroup.derivedSeries_succ,Subgroup.derivedSeries_succ (U F n),map_commutator,ih]

lemma nontrivialB (hn : 1 ≤ n) (a : F) (ha : a ≠ 0) (h1 : a ≠ 1) :
    (⊤ : Subgroup (B F n)) ≠ ⊥ := by
  let t := fun _ : Fin n => Units.mk0 a ha
  let D := Arche.Lessons.Astra.LinearGlAndSl1.Split.tau (B F n) (fun _ => Iff.rfl) t
  intro e
  have h := mem_top D
  rw [e,mem_bot] at h
  let i : Fin n := ⟨0,by omega⟩
  have hd := congrArg (fun g : B F n => g.val.val i i) h
  change (if i = i then a else 0) = (1 : M F n) i i at hd
  exact h1 (by simpa using hd)

lemma binary (n : ℕ) :
    (emb (ZMod 2) n).range = ⊤ ∧
    (2 ≤ n → _root_.commutator (B (ZMod 2) n) ≠ (emb (ZMod 2) n).range) ∧
    (n = 1 → _root_.commutator (B (ZMod 2) n) = (emb (ZMod 2) n).range ∧
      Subgroup.derivedSeries (B (ZMod 2) n) 0 = ⊥) := by
  have all : (emb (ZMod 2) n).range = ⊤ := by
    rw [range,eq_top_iff]
    intro x _
    exact MonoidHom.mem_ker.mpr (funext fun i =>
      (show ∀ u : (ZMod 2)ˣ, u = 1 by decide) _)
  have step (d : ℕ) : Subgroup.derivedSeries (B (ZMod 2) n) d =
      (level (ZMod 2) n (2^d)).map (emb (ZMod 2) n) := by
    rw [← unipotent,Subgroup.map_derivedSeries_eq (MonoidHom.range_eq_top.mp all)]
  refine ⟨all,?_,?_⟩
  · intro hn e
    rw [← Subgroup.derivedSeries_one,step,MonoidHom.range_eq_map,(Subgroup.map_injective inj).eq_iff,pow_one] at e
    let a : Fin n := ⟨0,by omega⟩
    let b : Fin n := ⟨1,by omega⟩
    have h : a < b := (show 0 < 1 by decide)
    have t : X h (1 : ZMod 2) ∈ level (ZMod 2) n 2 := by rw [e]; exact mem_top _
    have f := level_mem.mp t a b (by change 1 < 0+2;decide)
    rw [V,Xval,add_sub_cancel_left,single_apply_same] at f
    exact one_ne_zero f
  · intro hn
    rw [← Subgroup.derivedSeries_one,step,step,all,last _ (by omega : n ≤ 2^1),
      last _ (by omega : n ≤ 2^0),Subgroup.map_bot]
    have h := step 0
    rw [Subgroup.derivedSeries_zero,last _ (by omega : n ≤ 2^0),Subgroup.map_bot] at h
    exact ⟨h.symm,rfl⟩

def Length (G : Type*) [Group G] (d : ℕ) : Prop :=
  IsLeast {k : ℕ | Subgroup.derivedSeries G k = ⊥} d

theorem certificate (n : ℕ) (F : Type*) [Field F] (hn : 1 ≤ n) :
    (∀ d : ℕ, Subgroup.derivedSeries (U F n) d = level F n (2^d)) ∧
    Group.IsSolvable (U F n) ∧ Length (U F n) (Nat.clog 2 n) ∧
    IsLeast {d : ℕ | n ≤ 2^d} (Nat.clog 2 n) ∧
    _root_.commutator (B F n) ≤ (emb F n).range ∧
    Group.IsSolvable (B F n) ∧ (∃ d ≤ 1 + Nat.clog 2 n, Length (B F n) d) ∧
    ((∃ a : F, a ≠ 0 ∧ a ≠ 1) → _root_.commutator (B F n) = (emb F n).range ∧
      Length (B F n) (1 + Nat.clog 2 n)) ∧
    ((emb (ZMod 2) n).range = ⊤ ∧
      (2 ≤ n → _root_.commutator (B (ZMod 2) n) ≠ (emb (ZMod 2) n).range) ∧
      (n = 1 → _root_.commutator (B (ZMod 2) n) = (emb (ZMod 2) n).range ∧
        Length (B (ZMod 2) n) 0)) := by
  classical
  have h := Nat.le_pow_clog (by decide : 1 < 2) n
  have hu := (vanish F n _).mpr h
  have hb : Subgroup.derivedSeries (B F n) (Nat.clog 2 n + 1) = ⊥ := by
    have hle := series_le (F := F) (n := n) (Nat.clog 2 n)
    rw [hu,Subgroup.map_bot] at hle
    exact eq_bot_iff.mpr hle
  have sol : ∃ d, Subgroup.derivedSeries (B F n) d = ⊥ := ⟨_,hb⟩
  have min (d : ℕ) (l : n ≤ 2^d) : Nat.clog 2 n ≤ d :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr l
  refine ⟨unipotent F n,⟨_,hu⟩,⟨hu,fun d hd => min d ((vanish F n _).mp hd)⟩,
    ⟨h,fun d hd => min d hd⟩,before,⟨sol⟩,
    ⟨Nat.find sol,by rw [add_comm];exact Nat.find_min' sol hb,
      Nat.find_spec sol,fun _ hd => Nat.find_min' sol hd⟩,?_,
    (binary n).1,(binary n).2.1,fun he => ⟨((binary n).2.2 he).1,
      ((binary n).2.2 he).2,fun _ _ => Nat.zero_le _⟩⟩
  rintro ⟨a,ha,h1⟩
  refine ⟨le_antisymm before (after a ha h1),by rw [add_comm];exact hb,?_⟩
  rintro (_|d) hd
  · exact (nontrivialB hn a ha h1 hd).elim
  · change Subgroup.derivedSeries (B F n) (d+1) = ⊥ at hd
    rw [series_eq a ha h1,map_eq_bot_iff_of_injective _ inj,vanish] at hd
    have := min d hd
    omega

end Arche.Lessons.Astra.LinearUnitriangularAndHeisenberg1.Solvable
