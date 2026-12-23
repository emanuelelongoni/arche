import Mathlib
namespace Arche.Lessons.Trees.TwoClasses
-- Standalone copy of the preceding exercise, used in Step 1.
namespace Local
open HNNExtension NormalWord
variable {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)
local notation "E" => HNNExtension G A B φ
local notation "L" => ℤˣ × G

def val (l : List (L)) : E := (l.map fun x => t ^ (x.1 : ℤ) * of x.2).prod
lemma app (l r : List (L)) : val φ (l ++ r) = val φ l * val φ r := by simp [val]

def orbit {H : Type*} [Group H] (w v : H) := ∃ r, v = r*w*r⁻¹
lemma rotate {H : Type*} [Group H] {w x y : H} (h : orbit w (x*y)) : orbit w (y*x) := by
  obtain ⟨r,hr⟩ := h
  exact ⟨x⁻¹*r, by calc
    _ = x⁻¹*(x*y)*x := by group
    _ = _ := by rw [hr]; group⟩

def good (a b : L) := a.2 ∈ toSubgroup A B a.1 → a.1 = b.1
include φ in
lemma shorten (a b : L) (h : ¬good (A := A) (B := B) a b) :
    ∃ g : G, val φ [a,b] = of g := by
  unfold good at h
  obtain ⟨hm,ne⟩ := not_imp.mp h
  have hb := Int.units_ne_iff_eq_neg.mp (Ne.symm ne)
  refine ⟨(toSubgroupEquiv φ a.1 ⟨a.2,hm⟩ : G) * b.2, ?_⟩
  rcases a with ⟨u,x⟩
  rcases Int.units_eq_one_or u with rfl|rfl
  · simp [val,hb, mul_assoc]
    erw [equiv_eq_conj (φ := φ),mul_assoc,mul_assoc]
  · simp [val,hb, mul_assoc]
    erw [equiv_symm_eq_conj (φ := φ),mul_assoc,mul_assoc]

def copies (l : List (L)) : ℕ → List (L)
  | 0 => []
  | k+1 => l ++ copies l k

lemma repeatChain (l : List (L)) (h : l.IsChain (good (A := A) (B := B)))
    (join : ∀ a ∈ l.getLast?, ∀ b ∈ l.head?, good (A := A) (B := B) a b)
    (k : ℕ) : (copies l k).IsChain (good (A := A) (B := B)) := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    rw [copies, List.isChain_append]
    refine ⟨h,ih,?_⟩
    cases l with
    | nil => simp
    | cons a l => cases k <;> simp [copies] at join ⊢; exact join

/-- x.grp.trees.torsion-free.solution. Minimise over conjugates, including the cyclic seam. -/
theorem torsionFree (tf : ∀ g : G, IsOfFinOrder g → g = 1)
    (w : E) (hw : IsOfFinOrder w) : w = 1 := by
  classical
  by_contra nw
  obtain ⟨k,hk,hpow⟩ := hw.exists_pow_eq_one
  let P := fun n => ∃ (g : G) (l : List (L)), l.length = n ∧ orbit w (of g * val φ l)
  have ex : ∃ n, P n := by
    obtain ⟨d⟩ := TransversalPair.nonempty G A B
    let v := w • (empty : NormalWord d)
    refine ⟨_,v.head,v.toList,rfl,1,?_⟩
    change v.prod φ = _
    simp [v,prod_smul,prod_empty]
  obtain ⟨g,l,hl,ho⟩ := Nat.find_spec ex
  have nonempty : l ≠ [] := by
    rintro rfl
    obtain ⟨r,hr⟩ := ho
    simp [val] at hr
    have hg : g^k = 1 := of_injective φ (by
      rw [map_pow,hr,conj_pow,hpow,map_one]; simp)
    rw [tf g (isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,hg⟩),map_one] at hr
    have : w = 1 := by calc
      _ = r⁻¹*(r*w*r⁻¹)*r := by group
      _ = 1 := by rw [← hr]; group
    exact nw this
  obtain ⟨p,a,rfl⟩ : ∃ p a, l = p ++ [a] := ⟨l.dropLast,_,(List.dropLast_append_getLast nonempty).symm⟩
  let v := p ++ [(a.1,a.2*g)]
  have len : v.length = Nat.find ex := by simpa [v] using hl
  have hv : orbit w (val φ v) := by
    have h := rotate ho
    simpa [v,app,val,mul_assoc] using h
  have front (x y : L) (r : List (L)) (he : (x::y::r).length = Nat.find ex)
      (hh : orbit w (val φ (x::y::r))) : good (A := A) (B := B) x y := by
    by_contra hb
    obtain ⟨b,hb⟩ := shorten φ x y hb
    change orbit w (val φ ([x,y] ++ r)) at hh
    rw [app,hb] at hh
    have := Nat.find_min' ex (m := r.length) ⟨b,r,rfl,hh⟩
    simp at he
    omega
  have chain : v.IsChain (good (A := A) (B := B)) := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro x y s r e
    rw [e,app] at hv
    apply front x y (r ++ s) (by rw [e] at len; simp at len ⊢; omega)
    rw [← List.cons_append, ← List.cons_append, app]
    exact rotate hv
  have seam : ∀ x ∈ v.getLast?, ∀ y ∈ v.head?, good (A := A) (B := B) x y := by
    intro x hx y hy
    obtain ⟨s,e⟩ := List.getLast?_eq_some_iff.mp hx
    rw [e] at hy hv len
    cases s with
    | nil =>
      simp at hy
      subst y
      exact fun _ => rfl
    | cons z s =>
      simp at hy
      subst y
      rw [app] at hv
      apply front x z s (by simpa using len)
      rw [show x::z::s = [x] ++ z::s from rfl, app]
      exact rotate hv
  have ev (n : ℕ) : val φ (copies v n) = val φ v ^ n := by
    induction n with
    | zero => simp [copies,val]
    | succ n ih => rw [copies,app,ih,pow_succ']
  obtain ⟨r,hr⟩ := hv
  let u : ReducedWord G A B := ⟨1,copies v k,repeatChain v chain seam k⟩
  have hu : u.prod φ = 1 := by
    change of (1:G) * val φ (copies v k) = _
    rw [ev,hr,conj_pow,hpow,map_one]; simp
  have hn := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range φ u
    (hu.symm ▸ of.range.one_mem)
  cases k with
  | zero => omega
  | succ k => simp [u,copies,v] at hn
end Local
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
  let B : Good := { T := E, cnt := ct, tf := Local.torsionFree φ A.tf }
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
