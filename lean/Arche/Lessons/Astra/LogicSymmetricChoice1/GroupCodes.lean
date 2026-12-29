import Arche.Lessons.Astra.LogicSymmetricChoice1.Turns
import Arche.Lessons.Astra.LogicSymmetricChoice1.Bijections

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.GroupCodes
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Extension CohenOrder
open Arche.Lessons.ModelsOfSetTheory.Cardinals hiding nm
open Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
open Indices Collection Turns Bijections

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}
variable {r : ℕ} [NeZero r] {a b c p q : M} {G : ZFSet.{u}}


def pluses (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (r : ℕ) [NeZero r] : Set M :=
  Set.range fun u : ZMod r × ZMod r => pr (color u.1) (pr (color u.2) (color (u.1+u.2)))

lemma plus_code {i k : ZMod r} {z : M} :
    pr (color i) (pr z (color k)) ∈ pluses M r ↔ ∃ j : ZMod r, color j = z ∧ i+j = k := by
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    obtain ⟨t,u⟩ := pr_inj.mp h
    obtain ⟨v,w⟩ := pr_inj.mp u
    obtain rfl : a = i := color_inj t
    exact ⟨b,v,color_inj w⟩
  · rintro ⟨j,rfl,rfl⟩
    exact ⟨(i,j),rfl⟩

def Rules (r : ℕ) [NeZero r] (t n z : M) :=
  ∀ i j m k l : M, (pr (pr n (pr i j)) (pr m (pr k l))).1 ∈ t.1 →
    m = n ∧ pr i (pr z k) ∈ pluses M r

lemma dfRules (r : ℕ) [NeZero r] {f g h : (α → M) → M} (i : DfbF Set.univ f)
    (j : DfbF Set.univ g) (k : DfbF Set.univ h) :
    Dfb Set.univ fun w => Rules r (f w) (g w) (h w) := by
  have v : SmallIn (pluses M r) := of_finite (Set.finite_range _)
  refine Dfb.comp₃ (p := Rules r) ?_ i j k
  unfold Rules; dfb [dfb_mem v ?_]

lemma rules_of {π : Perm r} {t : M} {z : ℕ → ZMod r}
    (e : ∀ x : M, x.1 ∈ t.1 ↔ x ∈ edges M π) (s : Shifts π z) {n : M} {x : M}
    (f : ∀ k, num k = n → color (z k) = x) : Rules r t n x := by
  intro i j m k l a
  obtain ⟨b,v⟩ := (e _).mp a
  obtain ⟨v₁,v₂⟩ := pr_inj.mp v
  obtain ⟨w₁,w₂⟩ := pr_inj.mp v₁
  obtain ⟨y₁,y₂⟩ := pr_inj.mp v₂
  obtain ⟨u,_⟩ := pr_inj.mp w₂
  obtain ⟨o,_⟩ := pr_inj.mp y₂
  change num b.1 = n at w₁
  change num (π b).1 = m at y₁
  rw [← y₁,(s b).1,w₁,← u,← o]
  exact ⟨rfl,plus_code.mpr ⟨z b.1,f _ w₁,(s b).2.symm⟩⟩

lemma of_rules {π : Perm r} {t x : M} {i : Ball r}
    (e : ∀ a : M, a.1 ∈ t.1 ↔ a ∈ edges M π) (s : Rules r t (num i.1) x) :
    (π i).1 = i.1 ∧ ∃ c : ZMod r, color c = x ∧ i.2.1 + c = (π i).2.1 := by
  obtain ⟨v,w⟩ := s (color i.2.1) (num i.2.2) (num (π i).1) (color (π i).2.1)
    (num (π i).2.2) ((e _).mpr ⟨i,rfl⟩)
  exact ⟨num_inj v,plus_code.mp w⟩

lemma all_rules {π : Perm r} {t : M} (e : ∀ a : M, a.1 ∈ t.1 ↔ a ∈ edges M π) :
    (∀ n : M, ∃ x : M, Rules r t n x) ↔ ∃ z, Shifts π z := by
  constructor
  · intro j
    choose x d using j
    let z (n : ℕ) := (π (n,0,0)).2.1
    have q (n : ℕ) : color (z n) = x (num n) := by
      obtain ⟨c,u,v⟩ := (of_rules (i := (n,0,0)) e (d _)).2
      have l : c = z n := (zero_add c).symm.trans v
      rwa [← l]
    refine ⟨z,fun i => ?_⟩
    obtain ⟨h,c,u,v⟩ := of_rules (i := i) e (d _)
    exact ⟨h,by rw [← color_inj (u.trans (q _).symm),v]⟩
  · rintro ⟨z,s⟩ n
    by_cases h : ∃ k, num k = n
    · obtain ⟨k,rfl⟩ := h
      exact ⟨_,rules_of e s (x := color (z k)) (by intro l m; rw [num_inj m])⟩
    · exact ⟨zero,rules_of e s (fun k a => (h ⟨k,a⟩).elim)⟩

lemma small_group (M : ZFSet.{u}) [Fact M.IsTransitive] [M ⊨ Theory.zf] (r : ℕ) [NeZero r] :
    SmallIn (Set.range (tag (M := M) (r := r))) := by
  have v := (small_bij M r).filter (p := fun t => ∀ n : M, ∃ x : M, Rules r t n x)
    (by dfb [dfRules r ?_ ?_ ?_])
  refine Eq.mp (congrArg SmallIn ?_) v
  ext t
  constructor
  · rintro ⟨i,j⟩
    obtain ⟨π,k⟩ := graph_of_bij i
    let g : Gr M r := ⟨π,⟨⟨t,k⟩,(all_rules k).mp j⟩⟩
    exact ⟨g,ext_iff'.mpr (fun x => (tag_mem g).trans (k x).symm)⟩
  · rintro ⟨g,rfl⟩
    have e : ∀ x : M, x.1 ∈ (tag g).1 ↔ x ∈ edges M (act g) := fun x => tag_mem g
    exact ⟨bij_of_graph _ e,(all_rules e).mpr ⟨_,shift g⟩⟩

def PureD (r : ℕ) [NeZero r] (t : M) := ∀ n : M, Rules r t n (color (0 : ZMod r))

lemma dfPure (r : ℕ) [NeZero r] {f : (α → M) → M} (h : DfbF Set.univ f) :
    Dfb Set.univ fun w => PureD r (f w) := by
  refine Dfb.comp₁ (p := PureD r) ?_ h
  unfold PureD; dfb [dfRules r ?_ ?_ ?_,DfbF.const (Set.mem_univ _)]

lemma pureD {g : Gr M r} : PureD r (tag g) ↔ Pure g := by
  have e : ∀ x : M, x.1 ∈ (tag g).1 ↔ x ∈ edges M (act g) := fun x => tag_mem g
  constructor
  · intro v
    apply pure_iff.mpr
    intro i
    obtain ⟨c,u,h⟩ := (of_rules (i := i) e (v _)).2
    rw [← h,color_inj u,add_zero]
  · intro v n; exact rules_of e (shift g) (by intro k _; rw [show turn g = 0 from v]; rfl)

end Arche.Lessons.Astra.LogicSymmetricChoice1.GroupCodes
