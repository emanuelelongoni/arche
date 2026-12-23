import Mathlib
namespace Arche.Lessons.ProjectivePlanes.Order
open scoped LinearAlgebra.Projectivization
variable {P L : Type*} {I : P → L → Prop}
def Join (I : P → L → Prop) := ∀ p q, p ≠ q → ∃! l, I p l ∧ I q l
def Frame (I : P → L → Prop) (a b c d : P) :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  ∀ l, ¬(I a l ∧ I b l ∧ I c l) ∧ ¬(I a l ∧ I b l ∧ I d l) ∧
    ¬(I a l ∧ I c l ∧ I d l) ∧ ¬(I b l ∧ I c l ∧ I d l)

variable (j : Join I) (m : Join (Function.swap I))
include j m in
lemma project (p : P) (l : L) (off : ¬ I p l) :
    Nat.card {r // I p r} = Nat.card {x // I x l} := by
  classical
  have meet (r : {r // I p r}) := m r l (fun e => off (e ▸ r.property))
  have line (x : {x // I x l}) := j p x (fun e => off (e.symm ▸ x.property))
  let f (r : {r // I p r}) : {x // I x l} :=
    ⟨(meet r).exists.choose,(meet r).exists.choose_spec.2⟩
  let g (x : {x // I x l}) : {r // I p r} :=
    ⟨(line x).exists.choose,(line x).exists.choose_spec.1⟩
  have hf (r) : I (f r) r := (meet r).exists.choose_spec.1
  have hg (x : {x // I x l}) : I x (g x) := (line x).exists.choose_spec.2
  exact Nat.card_congr ⟨f,g,fun r => Subtype.ext ((line (f r)).unique
    ⟨(g (f r)).property,hg _⟩ ⟨r.property,hf r⟩),fun x => Subtype.ext
    ((meet (g x)).unique ⟨hf _,(f (g x)).property⟩ ⟨hg x,x.property⟩)⟩

include j m in
lemma splitPair {a b c d : P} (F : Frame I a b c d) (l k : L)
    (al : I a l) (bl : I b l) (ck : I c k) (dk : I d k) :
    ∃ p, ¬ I p l ∧ ¬ I p k := by
  obtain ⟨_,ac,_,_,bd,_,t⟩ := F
  obtain ⟨r,⟨ar,cr⟩,_⟩ := j a c ac
  obtain ⟨s,⟨bs,ds⟩,_⟩ := j b d bd
  have rs : r ≠ s := by intro e; subst s; exact (t r).1 ⟨ar,bs,cr⟩
  obtain ⟨p,⟨pr,ps⟩,_⟩ := m r s rs
  have rl : r ≠ l := fun e => (t l).1 ⟨al,bl,e ▸ cr⟩
  have rk : r ≠ k := fun e => (t k).2.2.1 ⟨e ▸ ar,ck,dk⟩
  refine ⟨p,fun pl => ?_,fun pk => ?_⟩
  · have pa : p = a := (m r l rl).unique ⟨pr,pl⟩ ⟨ar,al⟩
    subst p
    exact (t s).2.1 ⟨ps,bs,ds⟩
  · have pc : p = c := (m r k rk).unique ⟨pr,pk⟩ ⟨cr,ck⟩
    subst p
    exact (t s).2.2.2 ⟨bs,ps,ds⟩

include j m in
lemma outside {a b c d : P} (F : Frame I a b c d) (l k : L) :
    ∃ p, ¬ I p l ∧ ¬ I p k := by
  by_contra! h
  have cover (x : P) : I x l ∨ I x k := or_iff_not_imp_left.mpr (h x)
  have cases' :
      (I a l ∧ I b l ∧ I c k ∧ I d k) ∨ (I a l ∧ I c l ∧ I b k ∧ I d k) ∨
      (I a l ∧ I d l ∧ I b k ∧ I c k) ∨ (I b l ∧ I c l ∧ I a k ∧ I d k) ∨
      (I b l ∧ I d l ∧ I a k ∧ I c k) ∨ (I c l ∧ I d l ∧ I a k ∧ I b k) := by
    have := F.2.2.2.2.2.2
    grind
  have bad {w x y z : P} (f : Frame I w x y z)
      (u : I w l ∧ I x l ∧ I y k ∧ I z k) : False := by
    obtain ⟨p,pl,pk⟩ := splitPair j m f l k u.1 u.2.1 u.2.2.1 u.2.2.2
    exact pk (h p pl)
  rcases cases' with u|u|u|u|u|u <;> exact bad (by unfold Frame at *; grind) u

include j in
lemma count [Finite P] [Finite L] (p : P) (n : ℕ)
    (hp : Nat.card {l // I p l} = n+1)
    (hl : ∀ l, Nat.card {q // I q l} = n+1) : Nat.card P = n^2+n+1 := by
  classical
  let S := {l // I p l}
  let T (l : S) := {q : {q // I q l.val} // q.val ≠ p}
  let f (x : Σ l : S, T l) : {q // q ≠ p} := ⟨x.2.val.val,x.2.property⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨l,⟨⟨q,hq⟩,ne⟩⟩ ⟨r,⟨⟨y,hy⟩,_⟩⟩ e
      have eq : q = y := congrArg Subtype.val e
      subst y
      have lr : l = r := Subtype.ext ((j q p ne).unique ⟨hq,l.property⟩ ⟨hy,r.property⟩)
      subst r
      rfl
    · rintro ⟨q,ne⟩
      obtain ⟨l,⟨hq,hp'⟩,_⟩ := j q p ne
      exact ⟨⟨⟨l,hp'⟩,⟨⟨q,hq⟩,ne⟩⟩,rfl⟩
  let _ := Fintype.ofFinite P
  let _ := Fintype.ofFinite L
  have each (l : S) : Nat.card (T l) = n := by
    let a : {q // I q l.val} := ⟨p,l.property⟩
    have e : T l = {q : {q // I q l.val} // q ≠ a} := by simp [T,a,Subtype.ext_iff]
    rw [e,Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card,hl]
    omega
  have t := Nat.card_congr (Equiv.ofBijective f bij)
  rw [Nat.card_sigma] at t
  simp only [each,Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card] at t
  change Nat.card S = _ at hp
  rw [hp,Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_subtype_eq,
    ← Nat.card_eq_fintype_card] at t
  have : Nonempty P := ⟨p⟩
  have := Nat.card_pos (α := P)
  have e : Nat.card P = (n+1)*n+1 := by omega
  rw [e]; ring

include j m in
/-- geo.projective.order.proof. Lines are extensional sets of points. -/
theorem certificate [Finite P] (ext : Function.Injective (fun l => {p | I p l}))
    (frame : ∃ a b c d, Frame I a b c d) :
    ∃ n : ℕ, 2 ≤ n ∧ (∀ l, Nat.card {p // I p l} = n+1) ∧
      (∀ p, Nat.card {l // I p l} = n+1) ∧ Nat.card P = n^2+n+1 ∧ Nat.card L = n^2+n+1 := by
  classical
  have : Finite L := Finite.of_injective _ ext
  obtain ⟨a,b,c,d,F⟩ := frame
  obtain ⟨r,⟨ar,br⟩,_⟩ := j a b F.1
  obtain ⟨s,⟨as',cs⟩,_⟩ := j a c F.2.1
  obtain ⟨t,⟨at',dt⟩,_⟩ := j a d F.2.2.1
  obtain ⟨u,⟨bu,cu⟩,_⟩ := j b c F.2.2.2.1
  have tri := F.2.2.2.2.2.2
  have rs : r ≠ s := fun e => (tri r).1 ⟨ar,br,e.symm ▸ cs⟩
  have rt : r ≠ t := fun e => (tri r).2.1 ⟨ar,br,e.symm ▸ dt⟩
  have st : s ≠ t := fun e => (tri s).2.2.1 ⟨as',cs,e.symm ▸ dt⟩
  let k := Nat.card {p // I p r}
  have lines (l : L) : Nat.card {p // I p l} = k := by
    obtain ⟨p,x,y⟩ := outside j m F l r
    exact (project j m p l x).symm.trans (project j m p r y)
  have pencils (p : P) : Nat.card {l // I p l} = k := by
    have off : ∃ l, ¬ I p l := by
      by_contra! on
      have pa : p = a := (m r s rs).unique ⟨on r,on s⟩ ⟨ar,as'⟩
      exact (tri u).1 ⟨pa ▸ on u,bu,cu⟩
    obtain ⟨l,x⟩ := off
    exact (project j m p l x).trans (lines l)
  have low : 3 ≤ k := by
    let f : Fin 3 → {l // I a l} := ![⟨r,ar⟩,⟨s,as'⟩,⟨t,at'⟩]
    have inj : Function.Injective f := by
      intro i j' e
      fin_cases i <;> fin_cases j' <;> simp [f,Subtype.ext_iff] at * <;> grind
    simpa [pencils] using Nat.card_le_card_of_injective f inj
  let n := k-1
  have eq : k = n+1 := by omega
  have hL := fun l => (lines l).trans eq
  have hP := fun p => (pencils p).trans eq
  exact ⟨n,by omega,hL,hP,count j a n (hP a) hL,count m r n (hL r) hP⟩

/-- geo.projective.order.proof. A field line is the projectivization of a two-space. -/
theorem fieldLine (K V : Type*) [Field K] [Finite K] [AddCommGroup V] [Module K V]
    (dim : Module.finrank K V = 2) : Nat.card (ℙ K V) = Nat.card K + 1 := by
  rw [Projectivization.card_of_finrank K V dim]
  simp

/-- geo.projective.order.proof. Apply the two-space calculation to every line equation. -/
theorem fieldOrder (K : Type*) [Field K] [Finite K]
    (l : Module.Dual K (Fin 3 → K)) (ne : l ≠ 0) :
    Nat.card (ℙ K l.ker) = Nat.card K + 1 := by
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero ne
  simp at dim
  exact fieldLine K _ (by omega)
end Arche.Lessons.ProjectivePlanes.Order
