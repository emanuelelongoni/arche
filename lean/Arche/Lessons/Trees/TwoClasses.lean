import Arche.Lessons.Trees.TorsionFree
namespace Arche.Lessons.Trees.TwoClasses
open Function HNNExtension
noncomputable section
universe u
structure Good where
  T : Type u
  [grp : Group T]
  [cnt : Countable T]
  tf : ∀ x : T, IsOfFinOrder x → x = 1
attribute [instance] Good.grp Good.cnt

structure Inc (A B : Good.{u}) where
  f : A.T →* B.T
  inj : Injective f

def refl (A : Good) : Inc A A := ⟨MonoidHom.id _,injective_id⟩
def Inc.thenInc {A B C : Good} (j : Inc A B) (k : Inc B C) : Inc A C :=
  ⟨k.f.comp j.f,k.inj.comp j.inj⟩

-- A chain of embeddings, with the two-element form of the union property.
section Chain
variable (X : ℕ → Good.{u}) (j : ∀ i, Inc (X i) (X (i+1)))
def link (i k : ℕ) (h : i ≤ k) : Inc (X i) (X k) :=
  Nat.leRec (motive := fun n _ => Inc (X i) (X n)) (refl _)
    (fun {n} _ e => e.thenInc (j n)) h
def maps (i k : ℕ) (h : i ≤ k) := (link X j i k h).f
lemma succ_map (i n : ℕ) (h : i ≤ n) (x : (X i).T) :
    maps X j i (n+1) (Nat.le_succ_of_le h) x = (j n).f (maps X j i n h x) := by
  unfold maps link
  rw [Nat.leRec_succ _ _ h]
  rfl
lemma self_map (i : ℕ) (x : (X i).T) : maps X j i i le_rfl x = x := by
  unfold maps link
  rw [Nat.leRec_self]
  rfl
local instance system : DirectedSystem (fun i => (X i).T) (fun i k h => ⇑(maps X j i k h)) where
  map_self := fun {i} => self_map X j i
  map_map := by
    intro k n i hi hn x
    induction k, hn using Nat.le_induction with
    | base => exact self_map X j n _
    | succ k h ih => rw [succ_map X j n k h, succ_map X j i k (hi.trans h),ih]

abbrev Lim := DirectLimit (fun i => (X i).T) (maps X j)
def incl (i : ℕ) : (X i).T →* Lim X j where
  toFun x := ⟦⟨i,x⟩⟧
  map_one' := (DirectLimit.one_def i).symm
  map_mul' x y := (DirectLimit.mul_def (G := fun i => (X i).T) (f := maps X j) i x y).symm
lemma inclInj (i : ℕ) : Injective (incl X j i) :=
  DirectLimit.mk_injective (maps X j) (fun a b h => (link X j a b h).inj) i

def union : Good.{u} where
  T := Lim X j
  cnt := by
    let f : (Σ i, (X i).T) → Lim X j := fun z => incl X j z.1 z.2
    have sur : Surjective f := fun x => DirectLimit.induction (maps X j)
      (C := fun y => ∃ a, f a = y) (fun i z => ⟨⟨i,z⟩,rfl⟩) x
    exact sur.countable
  tf := by
    refine DirectLimit.induction (maps X j) ?_
    intro i x h
    obtain ⟨n,hn,he⟩ := h.exists_pow_eq_one
    have e : x^n = 1 := inclInj X j i (by rw [map_pow,map_one]; exact he)
    exact (show incl X j i x = 1 by rw [(X i).tf x (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,e⟩),map_one])

def into (i : ℕ) : Inc (X i) (union X j) := ⟨incl X j i,inclInj X j i⟩
lemma compat (i : ℕ) (x : (X i).T) :
    (into X j (i+1)).f ((j i).f x) = (into X j i).f x := by
  have e := DirectLimit.eq_of_le (F := fun i => (X i).T) (f := maps X j) ⟨i,x⟩ (i+1) (Nat.le_succ i)
  change incl X j i x = incl X j (i+1) (maps X j i (i+1) (Nat.le_succ i) x) at e
  rw [succ_map X j i i le_rfl,self_map] at e
  exact e.symm
lemma together (x y : (union X j).T) :
    ∃ i a b, (into X j i).f a = x ∧ (into X j i).f b = y := by
  refine DirectLimit.induction₂ (maps X j)
    (C := fun x y => ∃ i a b, (into X j i).f a = x ∧ (into X j i).f b = y)
    (fun i a b => ⟨i,a,b,rfl,rfl⟩) x y
end Chain
def conjugate {G : Type*} [Group G] (x y : G) := ∃ t, t*x*t⁻¹ = y
lemma transport {A B : Good} (j : Inc A B) {x y : A.T} (h : conjugate x y) :
    conjugate (j.f x) (j.f y) := by
  obtain ⟨t,ht⟩ := h
  exact ⟨j.f t,by rw [← map_inv,← map_mul,← map_mul,ht]⟩

lemma Inc.ne {A B : Good} (j : Inc A B) {x : A.T} (h : x ≠ 1) : j.f x ≠ 1 :=
  fun e => h (j.inj (e.trans (map_one j.f).symm))

lemma reflect {A B : Good} (j : Inc A B) (a : A.T) (h : j.f a ≠ 1) : a ≠ 1 :=
  fun e => h (by rw [e,map_one])

lemma cyclic (A : Good) (x : A.T) (hx : x ≠ 1) : Injective (zpowersHom A.T x) := by
  intro m n e
  exact Multiplicative.toAdd.injective
    ((injective_zpow_iff_not_isOfFinOrder.mpr (mt (A.tf x) hx)) e)

-- Step 1. The HNN extension is countable by its normal forms.
lemma pair (A : Good.{u}) (x y : A.T) :
    ∃ (B : Good.{u}) (i : Inc A B), x ≠ 1 → y ≠ 1 → conjugate (i.f x) (i.f y) := by
  by_cases hx : x = 1
  · exact ⟨A,refl A,fun h => (h hx).elim⟩
  by_cases hy : y = 1
  · exact ⟨A,refl A,fun _ h => (h hy).elim⟩
  let φ := (MonoidHom.ofInjective (cyclic A x hx)).symm.trans
    (MonoidHom.ofInjective (cyclic A y hy))
  let E := HNNExtension A.T _ _ φ
  have ct : Countable E := by
    obtain ⟨d⟩ := NormalWord.TransversalPair.nonempty A.T
      (zpowersHom A.T x).range (zpowersHom A.T y).range
    let enc := fun w : NormalWord d => (w.head,w.toList)
    have h : Injective enc := fun _ _ e => NormalWord.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
    exact (h.comp (NormalWord.equiv φ d).injective).countable
  let B : Good := { T := E, cnt := ct, tf := TorsionFree.torsionFree φ A.tf }
  refine ⟨B,⟨of,of_injective φ⟩,fun _ _ => ⟨t,?_⟩⟩
  have e := equiv_eq_conj (φ := φ)
    (MonoidHom.ofInjective (cyclic A x hx) (Multiplicative.ofAdd 1))
  simpa [φ,MonoidHom.ofInjective_apply,zpowersHom_apply] using e.symm

structure Under (A : Good.{u}) where
  B : Good.{u}
  i : Inc A B

-- Step 2. Carry the original embedding through the enumeration.
lemma plus (A : Good.{u}) : ∃ (B : Good.{u}) (i : Inc A B),
    ∀ x y, x ≠ 1 → y ≠ 1 → conjugate (i.f x) (i.f y) := by
  obtain ⟨p,hp⟩ := exists_surjective_nat (A.T × A.T)
  choose Y k hk using fun (n : ℕ) (U : Under A) =>
    pair U.B (U.i.f (p n).1) (U.i.f (p n).2)
  let stage : ℕ → Under A := Nat.rec ⟨A,refl A⟩
    (fun n U => ⟨Y n U,U.i.thenInc (k n U)⟩)
  let X := fun n => (stage n).B
  let j : ∀ n, Inc (X n) (X (n+1)) := fun n => k n (stage n)
  let i := (stage 0).i.thenInc (into X j 0)
  have eq (n : ℕ) (x : A.T) : (into X j n).f ((stage n).i.f x) = i.f x := by
    induction n with
    | zero => rfl
    | succ n ih => exact (compat X j n ((stage n).i.f x)).trans ih
  refine ⟨union X j,i,?_⟩
  intro x y hx hy
  obtain ⟨n,e⟩ := hp (x,y)
  have h := hk n (stage n)
  rw [e] at h
  rw [← eq (n+1) x,← eq (n+1) y]
  exact transport (into X j (n+1)) (h ((stage n).i.ne hx) ((stage n).i.ne hy))

/-- x.grp.trees.two-classes.solution. The two classes are the identity
and its nonempty complement in the second countable union. -/
theorem twoClasses (G : Type u) [Group G] [Countable G] [Nontrivial G]
    (tf : ∀ x : G, IsOfFinOrder x → x = 1) :
    ∃ (B : Good.{u}) (i : G →* B.T), Injective i ∧ (∃ b : B.T, b ≠ 1) ∧
      ∀ x y : B.T, conjugate x y ↔ (x = 1 ↔ y = 1) := by
  let A : Good.{u} := { T := G, tf := tf }
  choose Y k hk using plus.{u}
  let X : ℕ → Good.{u} := Nat.rec A (fun _ B => Y B)
  let j : ∀ n, Inc (X n) (X (n+1)) := fun n => k (X n)
  let i : Inc A (union X j) := into X j 0
  obtain ⟨g,hg⟩ := exists_ne (1:G)
  refine ⟨union X j,i.f,i.inj,⟨i.f g,i.ne hg⟩,?_⟩
  intro x y
  constructor
  · rintro ⟨t,rfl⟩
    constructor
    · intro e; rw [e]; group
    · intro e
      calc
        _ = t⁻¹*(t*x*t⁻¹)*t := by group
        _ = 1 := by rw [e]; group
  intro he
  by_cases hx : x = 1
  · exact ⟨1,by rw [hx,he.mp hx]; group⟩
  have hy := mt he.mpr hx
  obtain ⟨n,a,b,rfl,rfl⟩ := together X j x y
  have ha := reflect (into X j n) a hx
  have hb := reflect (into X j n) b hy
  rw [← compat X j n a,← compat X j n b]
  exact transport (into X j (n+1)) (hk (X n) a b ha hb)
end
end Arche.Lessons.Trees.TwoClasses
