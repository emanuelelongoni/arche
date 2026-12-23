import Mathlib

namespace Arche.Lessons.Designs.Latin
open Function Fintype
variable {S I C P : Type}

/-- On finite sets of equal cardinality, injectivity gives every symbol or pair. -/
structure MOLS (S I : Type) where
  entry : I → S → S → S
  row : ∀ i x, Injective (entry i x)
  col : ∀ i y, Injective (fun x => entry i x y)
  orth : ∀ i j, i ≠ j → ∀ x y u v, entry i x y = entry i u v →
    entry j x y = entry j u v → x = u ∧ y = v

def ExistsFamily (n m : ℕ) := ∃ S I : Type, ∃ _ : Fintype S, ∃ _ : Fintype I,
  card S = n ∧ card I = m ∧ Nonempty (MOLS S I)

lemma puncture [Fintype S] [DecidableEq S] (a : S) :
    card {x : S // x ≠ a} = card S - 1 := by
  simp [Ne]

/-- comb.designs.latin.proof (a), by normalising the first row. -/
theorem bound [Fintype S] [Fintype I] (L : MOLS S I) (hn : 2 ≤ card S) :
    card I ≤ card S - 1 := by
  classical
  obtain ⟨a,b,h⟩ := Fintype.one_lt_card_iff.mp hn
  let e (i : I) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (L.row i a))
  have norm (i : I) : L.entry i a ((e i).symm (L.entry i b a)) = L.entry i b a :=
    (e i).apply_symm_apply _
  let f : I → {x : S // x ≠ a} := fun i =>
    ⟨(e i).symm (L.entry i b a),fun he => h (L.col i a (by simpa [he] using norm i))⟩
  have inj : Injective f := by
    intro i j he
    by_contra hij
    have g : (e i).symm (L.entry i b a) = (e j).symm (L.entry j b a) := congrArg Subtype.val he
    exact h (L.orth i j hij a _ b a (norm i) (by rw [g]; exact norm j)).1
  simpa [puncture] using Fintype.card_le_of_injective f inj

def slopes (F : Type) [Field F] : MOLS F Fˣ where
  entry m x y := (m : F)*x+y
  row _ _ := fun _ _ h => add_left_cancel h
  col m _ := fun _ _ h => mul_left_cancel₀ m.ne_zero (add_right_cancel h)
  orth m n h x y u v a b := by
    have mn : (m : F) - n ≠ 0 := sub_ne_zero.mpr (fun e => h (Units.ext e))
    have c : ((m : F)-n)*(x-u) = 0 := by linear_combination a - b
    have d := sub_eq_zero.mp ((mul_eq_zero.mp c).resolve_left mn)
    subst u
    exact ⟨rfl,add_left_cancel a⟩

/-- comb.designs.latin.proof (c), all nonzero slopes over a field of prime-power size. -/
theorem fieldFamily {n : ℕ} (h : IsPrimePow n) : ExistsFamily n (n-1) := by
  classical
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp h
  let : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  let : Fintype F := Fintype.ofFinite F
  have c : card F = p^k := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p k hk.ne'
  exact ⟨F,Fˣ,inferInstance,inferInstance,c,by rw [Fintype.card_units,c],⟨slopes F⟩⟩

/-- Parallel classes indexed by C. A point p lies on line (c,s) iff label c p = s.
Each class is numbered by the points on any transversal. -/
structure Net (P C S : Type) where
  label : C → P → S
  cross : ∀ i j, i ≠ j → Bijective (fun p => (label i p,label j p))

def Joined (N : Net P C S) := ∀ p q, p ≠ q → ∃ i, N.label i p = N.label i q

def Plane (n : ℕ) := ∃ P C S : Type, ∃ _ : Fintype P, ∃ _ : Fintype C, ∃ _ : Fintype S,
  Nontrivial C ∧ card S = n ∧ ∃ N : Net P C S, Joined N

def lines (L : MOLS S I) : Option (Option I) → S × S → S
  | none, p => p.1
  | some none, p => p.2
  | some (some i), p => L.entry i p.1 p.2

def grid [Fintype S] (L : MOLS S I) : Net (S × S) (Option (Option I)) S where
  label := lines L
  cross i j h := by
    apply Finite.injective_iff_bijective.mp
    rintro ⟨x,y⟩ ⟨u,v⟩ he
    rcases i with _|(_|i) <;> rcases j with _|(_|j) <;>
      simp [lines] at h he ⊢
    · exact he
    · exact ⟨he.1,L.row j x (by simpa only [he.1] using he.2)⟩
    · exact he.symm
    · exact ⟨L.col j y (by simpa only [he.1] using he.2),he.1⟩
    · exact ⟨he.2,L.row i x (by simpa only [he.2] using he.1)⟩
    · exact ⟨L.col i y (by simpa only [he.2] using he.1),he.2⟩
    · exact L.orth i j h x y u v he.1 he.2


section Coordinates
variable [Fintype P] [Fintype C] [Fintype S] [Nontrivial C]

lemma fill (N : Net P C S) (hc : card C = card S + 1) (hs : 2 ≤ card S) :
    Joined N := by
  classical
  intro p q hpq
  let A (i : C) := {u : P // u ≠ p ∧ N.label i p = N.label i u}
  have size (i : C) : card (A i) = card S - 1 := by
    obtain ⟨j,hj⟩ := exists_ne i
    have e := N.cross i j hj.symm
    let f : A i → {s : S // s ≠ N.label j p} := fun a =>
      ⟨N.label j a,fun h => a.property.1 (e.1 (Prod.ext a.property.2.symm h))⟩
    have bij : Bijective f := by
      constructor
      · intro a b h
        exact Subtype.ext (e.1 (Prod.ext (a.property.2.symm.trans b.property.2)
          (congrArg Subtype.val h)))
      · intro s
        obtain ⟨u,hu⟩ := e.2 (N.label i p,s.val)
        obtain ⟨a,b⟩ := Prod.mk.inj hu
        exact ⟨⟨u,fun h => s.property (b.symm.trans (congrArg _ h)),a.symm⟩,Subtype.ext b⟩
    exact (card_congr (Equiv.ofBijective f bij)).trans (puncture _)
  let f : (Σ i, A i) → {u : P // u ≠ p} := fun a => ⟨a.2.val,a.2.property.1⟩
  have inj : Injective f := by
    rintro ⟨i,⟨u,hu,hi⟩⟩ ⟨j,⟨v,hv,hj⟩⟩ he
    have : u = v := congrArg Subtype.val he
    subst v
    have : i = j := by
      by_contra h
      exact hu ((N.cross i j h).1 (Prod.ext hi.symm hj.symm))
    subst j
    rfl
  obtain ⟨i,j,h⟩ := exists_pair_ne C
  have cp := card_congr (Equiv.ofBijective _ (N.cross i j h))
  rw [card_prod] at cp
  have bij : Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,?_⟩
    rw [card_sigma,puncture,cp]
    simp only [size,Finset.sum_const,Finset.card_univ,smul_eq_mul,hc]
    obtain ⟨n,hn⟩ : ∃ n, card S = n+1 := ⟨card S-1,by omega⟩
    rw [hn,Nat.add_sub_cancel]
    rw [show (n+1)*(n+1) = (n+1+1)*n+1 by ring,Nat.add_sub_cancel]
  obtain ⟨⟨c,u⟩,he⟩ := bij.2 ⟨q,hpq.symm⟩
  have : u.val = q := congrArg Subtype.val he
  exact ⟨c,this ▸ u.property.2⟩

omit [Fintype P] in
lemma directions (N : Net P C S) (h : Joined N) (hs : 2 ≤ card S) (i : C) :
    card C = card S + 1 := by
  classical
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨a,b,hab⟩ := Fintype.one_lt_card_iff.mp hs
  obtain ⟨p,hp⟩ := (N.cross i j hj.symm).2 (a,a)
  have pa := (Prod.mk.inj hp).1
  let meet (c : {c : C // c ≠ i}) := (Equiv.ofBijective _ (N.cross i c.val c.property.symm)).symm
    (b,N.label c.val p)
  have eq (c : {c : C // c ≠ i}) :
      N.label i (meet c) = b ∧ N.label c (meet c) = N.label c p :=
    Prod.mk.inj ((Equiv.ofBijective _ (N.cross i c.val c.property.symm)).apply_symm_apply _)
  let f (c : {c : C // c ≠ i}) := N.label j (meet c)
  have bij : Bijective f := by
    constructor
    · intro c d he
      have g : meet c = meet d := (N.cross i j hj.symm).1
        (Prod.ext ((eq c).1.trans (eq d).1.symm) he)
      by_contra ne
      have u : meet c = p := (N.cross c.val d.val (fun e => ne (Subtype.ext e))).1
        (Prod.ext (eq c).2 (g.symm ▸ (eq d).2))
      exact hab (pa.symm.trans ((congrArg _ u.symm).trans (eq c).1))
    · intro s
      obtain ⟨q,hq⟩ := (N.cross i j hj.symm).2 (b,s)
      obtain ⟨qb,qs⟩ := Prod.mk.inj hq
      have diff : N.label i p ≠ N.label i q := by rw [pa,qb]; exact hab
      obtain ⟨c,hc⟩ := h p q (fun e => diff (congrArg _ e))
      let d : {c : C // c ≠ i} := ⟨c,fun e => diff (e ▸ hc)⟩
      have u : meet d = q := (N.cross i c d.property.symm).1
        (Prod.ext ((eq d).1.trans qb.symm) ((eq d).2.trans hc))
      exact ⟨d,(congrArg (N.label j) u).trans qs⟩
  have a' := card_congr (Equiv.ofBijective f bij)
  rw [puncture] at a'
  omega


noncomputable def tables (N : Net P C S) (i j : C) (h : i ≠ j) :
    MOLS S {c : C // c ≠ i ∧ c ≠ j} := by
  let e := Equiv.ofBijective _ (N.cross i j h)
  let p (x y : S) := e.symm (x,y)
  have coord (x y : S) : N.label i (p x y) = x ∧ N.label j (p x y) = y :=
    Prod.mk.inj (e.apply_symm_apply _)
  have inj {x y u v : S} (g : p x y = p u v) : x = u ∧ y = v :=
    Prod.mk.inj (e.symm.injective g)
  refine ⟨fun c x y => N.label c (p x y),?_,?_,?_⟩
  · intro c x y v g
    exact (inj ((N.cross i c.val c.property.1.symm).1
      (Prod.ext ((coord x y).1.trans (coord x v).1.symm) g))).2
  · intro c y x u g
    exact (inj ((N.cross j c.val c.property.2.symm).1
      (Prod.ext ((coord x y).2.trans (coord u y).2.symm) g))).1
  · intro c d ne x y u v a b
    exact inj ((N.cross c.val d.val (fun h => ne (Subtype.ext h))).1 (Prod.ext a b))

/-- comb.designs.latin.proof (b), in parallel-class coordinates. -/
theorem affine {n : ℕ} (hn : 2 ≤ n) : ExistsFamily n (n-1) ↔ Plane n := by
  classical
  constructor
  · rintro ⟨S,I,fs,fi,rfl,h,⟨L⟩⟩
    let A := Option (Option I)
    have nt : Nontrivial A := ⟨none,some none,by simp⟩
    refine ⟨S × S,A,S,inferInstance,inferInstance,fs,nt,rfl,grid L,fill _ ?_ hn⟩
    simp only [A, card_option]
    omega
  · rintro ⟨P,C,S,fp,fc,fs,nt,rfl,N,h⟩
    obtain ⟨i,j,hij⟩ := exists_pair_ne C
    have hc := directions N h hn i
    refine ⟨S,_,fs,inferInstance,rfl,?_,⟨tables N i j hij⟩⟩
    have eq : {c : C // c ≠ i ∧ c ≠ j} ≃ {c : {c : C // c ≠ i} // c ≠ ⟨j,hij.symm⟩} :=
      ⟨fun c => ⟨⟨c,c.property.1⟩,fun e => c.property.2 (congrArg Subtype.val e)⟩,
       fun c => ⟨c.val,c.val.property,fun e => c.property (Subtype.ext e)⟩,
       fun _ => rfl,fun _ => rfl⟩
    rw [card_congr eq,puncture,puncture,hc]
    omega


end Coordinates
section Incidence
open scoped Classical
variable {L : Type} {n : ℕ}

def Parallel (R : L → P → Prop) (a b : L) :=
  a = b ∨ ∀ p, R a p → ¬ R b p

/-- Incidence form. For a point already on the line the unique parallel is the line itself. -/
structure Affine (R : L → P → Prop) (n : ℕ) : Prop where
  size : ∀ l, Nonempty ({p // R l p} ≃ Fin n)
  join : ∀ p q, p ≠ q → ∃! l, R l p ∧ R l q
  parallel : ∀ l p, ∃! m, R m p ∧ Parallel R m l
  triangle : ∃ p q r, p ≠ q ∧ ∀ l, R l p → R l q → ¬ R l r

def HasPlane (n : ℕ) := ∃ P L : Type, ∃ R : L → P → Prop, Affine R n

lemma incidence (hn : 2 ≤ n) (h : Plane n) : HasPlane n := by
  obtain ⟨P,C,S,fp,fc,fs,nt,rfl,N,joined⟩ := h
  let R (l : C × S) (p : P) := N.label l.1 p = l.2
  have unique (p q : P) (ne : p ≠ q) (i j : C)
      (a : N.label i p = N.label i q) (b : N.label j p = N.label j q) : i = j := by
    by_contra g
    exact ne ((N.cross i j g).1 (Prod.ext a b))
  refine ⟨P,C × S,R,?_,?_,?_,?_⟩
  · rintro ⟨i,s⟩
    obtain ⟨j,hj⟩ := exists_ne i
    have e := N.cross i j hj.symm
    let f (p : {p // N.label i p = s}) := N.label j p
    have b : Bijective f := by
      constructor
      · intro x y he
        exact Subtype.ext (e.1 (Prod.ext (x.property.trans y.property.symm) he))
      · intro t
        obtain ⟨p,hp⟩ := e.2 (s,t)
        exact ⟨⟨p,(Prod.mk.inj hp).1⟩,(Prod.mk.inj hp).2⟩
    exact ⟨(Equiv.ofBijective f b).trans (Fintype.equivFin S)⟩
  · intro p q ne
    obtain ⟨i,hi⟩ := joined p q ne
    refine ⟨(i,N.label i p),⟨rfl,hi.symm⟩,?_⟩
    rintro ⟨j,s⟩ ⟨a,b⟩
    change N.label j p = s at a
    have e := unique p q ne j i (a.trans (Eq.symm b)) hi
    subst j
    rw [a]
  · rintro ⟨i,s⟩ p
    refine ⟨(i,N.label i p),⟨rfl,?_⟩,?_⟩
    · by_cases e : N.label i p = s
      · exact Or.inl (by rw [e])
      exact Or.inr fun q a b => e (a.symm.trans b)
    · rintro ⟨j,t⟩ ⟨a,b⟩
      change N.label j p = t at a
      have e : j = i := by
        by_contra ne
        obtain ⟨q,hq⟩ := (N.cross j i ne).2 (t,s)
        exact b.elim (fun h => ne (Prod.mk.inj h).1)
          (fun dis => dis q (Prod.mk.inj hq).1 (Prod.mk.inj hq).2)
      subst j
      rw [a]
  · obtain ⟨i,j,hij⟩ := exists_pair_ne C
    obtain ⟨a,b,hab⟩ := Fintype.one_lt_card_iff.mp hn
    have e := (N.cross i j hij).2
    obtain ⟨p,hp⟩ := e (a,a)
    obtain ⟨q,hq⟩ := e (a,b)
    obtain ⟨r,hr⟩ := e (b,a)
    have ne : p ≠ q := by rintro rfl; exact hab (Prod.mk.inj (hp.symm.trans hq)).2
    refine ⟨p,q,r,ne,?_⟩
    rintro ⟨k,s⟩ hk g u
    change N.label k p = s at hk
    have eq := unique p q ne k i (hk.trans (Eq.symm g))
      ((Prod.mk.inj hp).1.trans (Prod.mk.inj hq).1.symm)
    subst k
    exact hab ((Prod.mk.inj hp).1.symm.trans (hk.trans ((Eq.symm u).trans (Prod.mk.inj hr).1)))

variable {R : L → P → Prop}

lemma symmetry {a b : L} (h : Parallel R a b) : Parallel R b a :=
  h.elim (fun e => Or.inl e.symm) (fun d => Or.inr fun p u v => d p v u)

lemma transitivity (H : Affine R n) {a b c} (u : Parallel R a b)
    (v : Parallel R b c) : Parallel R a c := by
  by_cases e : a = c
  · exact Or.inl e
  exact Or.inr fun p x y => e ((H.parallel b p).unique ⟨x,u⟩ ⟨y,symmetry v⟩)

lemma meetOnce (H : Affine R n) {a b} (h : ¬ Parallel R a b) :
    ∃! p, R a p ∧ R b p := by
  unfold Parallel at h
  push Not at h
  obtain ⟨ne,p,x,y⟩ := h
  refine ⟨p,⟨x,y⟩,fun q g => ?_⟩
  by_contra diff
  exact ne ((H.join q p diff).unique ⟨g.1,x⟩ ⟨g.2,y⟩)

lemma coordinates (hn : 2 ≤ n) (h : HasPlane n) : Plane n := by
  obtain ⟨P,L,R,H⟩ := h
  obtain ⟨o,q,r,neq,tri⟩ := H.triangle
  obtain ⟨a,⟨ao,aq⟩,_⟩ := H.join o q neq
  have ner : o ≠ r := fun e => tri a ao aq (e ▸ ao)
  obtain ⟨b,⟨bo,br⟩,_⟩ := H.join o r ner
  let C := {l // R l o}
  have nt : Nontrivial C := ⟨⟨a,ao⟩,⟨b,bo⟩,fun e => tri a ao aq
    ((show a = b from congrArg Subtype.val e).symm ▸ br)⟩
  let line (c : C) (p : P) := (H.parallel c p).choose
  have lies (c : C) (p : P) : R (line c p) p := (H.parallel c p).choose_spec.1.1
  have par (c : C) (p : P) : Parallel R (line c p) c := (H.parallel c p).choose_spec.1.2
  have fix (c : C) (p u : P) (hu : R (line c p) u) : line c u = line c p :=
    (H.parallel c u).unique ⟨lies c u,par c u⟩ ⟨hu,par c p⟩
  have sep (c d : C) (ne : c ≠ d) (p u : P) : ¬ Parallel R (line c p) (line d u) := by
    intro e
    have same := transitivity H (symmetry (par c p)) (transitivity H e (par d u))
    exact same.elim (fun h => ne (Subtype.ext h)) (fun h => h o c.property d.property)
  -- A transversal numbers every parallel class, including when P was not assumed finite.
  choose t diff using (fun c : C => exists_ne c)
  choose hit hits uniq using (fun c p => show ∃ x, (R (line c p) x ∧ R (line (t c) o) x) ∧
      ∀ y, R (line c p) y ∧ R (line (t c) o) y → y = x from
    meetOnce H (sep c (t c) (diff c).symm p o))
  let e (c : C) := (H.size (line (t c) o)).some
  let label (c : C) (p : P) := e c ⟨hit c p,(hits c p).2⟩
  have eq (c : C) (p u : P) : label c p = label c u ↔ line c p = line c u := by
    constructor
    · intro he
      have g : hit c p = hit c u := congrArg Subtype.val ((e c).injective he)
      exact (fix c p _ (hits c p).1).symm.trans (fix c u _ (g.symm ▸ (hits c u).1))
    · intro he
      apply congrArg (e c)
      apply Subtype.ext
      exact uniq c u _ ⟨he ▸ (hits c p).1,(hits c p).2⟩
  have onto (c : C) (s : Fin n) : ∃ p, label c p = s := by
    let x := (e c).symm s
    refine ⟨x.val,?_⟩
    have g : hit c x.val = x.val := (uniq c _ _ ⟨lies c x.val,x.property⟩).symm
    exact (congrArg (e c) (Subtype.ext g : (⟨hit c x.val,(hits c x.val).2⟩ :
      {p // R (line (t c) o) p}) = x)).trans ((e c).apply_symm_apply _)
  have cross (c d : C) (ne : c ≠ d) : Bijective (fun p => (label c p,label d p)) := by
    constructor
    · intro p u he
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      exact (meetOnce H (sep c d ne p p)).unique ⟨lies c p,lies d p⟩
        ⟨((eq c p u).mp h1).symm ▸ lies c u,((eq d p u).mp h2).symm ▸ lies d u⟩
    · rintro ⟨s,w⟩
      obtain ⟨p,hp⟩ := onto c s
      obtain ⟨u,hu⟩ := onto d w
      obtain ⟨z,⟨a1,a2⟩,_⟩ := meetOnce H (sep c d ne p u)
      exact ⟨z,Prod.ext (((eq c z p).mpr (fix c p z a1)).trans hp)
        (((eq d z u).mpr (fix d u z a2)).trans hu)⟩
  obtain ⟨i,j,hij⟩ := exists_pair_ne C
  let _ := Fintype.ofEquiv _ (Equiv.ofBijective _ (cross i j hij)).symm
  have inj : Injective (fun c : C => {p : P | R c.val p}) := by
    intro c d he
    have sz := (H.size c).some
    obtain ⟨x,y,hxy⟩ := Fintype.one_lt_card_iff.mp (show 1 < card (Fin n) by rw [card_fin]; omega)
    let p := sz.symm x
    let u := sz.symm y
    have ne : p.val ≠ u.val := fun h => hxy (sz.symm.injective (Subtype.ext h))
    exact Subtype.ext ((H.join _ _ ne).unique ⟨p.property,u.property⟩
      ⟨(Set.ext_iff.mp he _).mp p.property,(Set.ext_iff.mp he _).mp u.property⟩)
  let _ := Fintype.ofInjective _ inj
  refine ⟨P,C,Fin n,inferInstance,inferInstance,inferInstance,nt,card_fin _,⟨label,cross⟩,?_⟩
  intro p u ne
  obtain ⟨l,⟨lp,lu⟩,_⟩ := H.join p u ne
  obtain ⟨m,⟨mo,ml⟩,_⟩ := H.parallel l o
  let c : C := ⟨m,mo⟩
  exact ⟨c,(eq c p u).mpr (((H.parallel m p).unique ⟨lies c p,par c p⟩
    ⟨lp,symmetry ml⟩).trans ((H.parallel m u).unique ⟨lu,symmetry ml⟩ ⟨lies c u,par c u⟩))⟩
end Incidence


/-- comb.designs.latin.proof, with the point-line axioms and arbitrary finite alphabets. -/
theorem latin {n : ℕ} (hn : 2 ≤ n) :
    (∀ m, ExistsFamily n m → m ≤ n-1) ∧
    (ExistsFamily n (n-1) ↔ HasPlane n) ∧
    (IsPrimePow n → ExistsFamily n (n-1)) := by
  refine ⟨?_,(affine hn).trans ⟨incidence hn,coordinates hn⟩,fieldFamily⟩
  rintro m ⟨S,I,fs,fi,rfl,rfl,⟨L⟩⟩
  exact bound L hn

end Arche.Lessons.Designs.Latin
