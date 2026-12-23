import Mathlib
import Arche.Lessons.OrdinalSets.OmegaOne
namespace Arche.Lessons.OrdinalSets.Aronszajn
open Set OmegaOne

abbrev Map := W → ℕ
def diff (a : W) (t e : Map) := {x | x < a ∧ t x ≠ e x}
def Near (a : W) (t e : Map) := (diff a t e).Finite
def Free (a : W) (t : Map) := (t '' Iio a)ᶜ
def Good (a : W) (t : Map) := InjOn t (Iio a) ∧ (Free a t).Infinite

variable {a b : W} {t e u : Map}

lemma Near.cut (h : Near b t e) (l : a ≤ b) : Near a t e :=
  Set.Finite.subset h fun _ hx => ⟨hx.1.trans_le l,hx.2⟩

lemma Near.symm (h : Near a t e) : Near a e t :=
  Set.Finite.subset h fun _ hx => ⟨hx.1,Ne.symm hx.2⟩

lemma Near.chain (h : Near a t e) (k : Near a e u) : Near a t u := by
  apply Set.Finite.subset (Set.Finite.union h k)
  intro x hx
  by_cases p : t x = e x
  · exact Or.inr ⟨hx.1, fun q => hx.2 (p.trans q)⟩
  exact Or.inl ⟨hx.1,p⟩

lemma Near.same (h : EqOn t e (Iio a)) : Near a t e :=
  (finite_empty).subset fun _ hx => (hx.2 (h hx.1)).elim

lemma Near.spare (h : Near a t e) (k : (Free a e).Infinite) : (Free a t).Infinite := by
  apply (k.sdiff (Set.Finite.image t h)).mono
  rintro n hn ⟨x,hx,rfl⟩
  exact hn.2 ⟨x,⟨hx,fun eq => hn.1 ⟨x,hx,eq.symm⟩⟩,rfl⟩

-- Paste the old map onto the next level. Only new coordinates can be repaired.
lemma repair (ab : a < b) (ht : InjOn t (Iio a)) (he : Good b e) (d : Near a t e)
    {K : Set ℕ} (kf : K.Finite) (kt : K ⊆ Free a t) :
    ∃ v, Good b v ∧ Near b v e ∧ EqOn v t (Iio a) ∧ K ⊆ Free b v := by
  classical
  let s : Map := fun x => if x < a then t x else e x
  have old : EqOn s t (Iio a) := fun x hx => ite_eq_left hx
  have ds : Near b s e := by
    apply Set.Finite.subset d
    rintro x ⟨_,ne⟩
    by_cases h : x < a
    · exact ⟨h,by simpa [s,h] using ne⟩
    exact (ne (ite_eq_right h)).elim
  let B := {x | x < b ∧ ¬ x < a ∧ (e x ∈ t '' Iio a ∨ e x ∈ K)}
  have bf : B.Finite := by
    apply (finite_image_iff (he.1.mono (show B ⊆ Iio b from fun _ h => h.1))).mp
    apply ((Set.Finite.image t d).union kf).subset
    rintro _ ⟨x,⟨xb,xa,h⟩,rfl⟩
    rcases h with ⟨y,hy,eq⟩ | h
    · exact Or.inl ⟨y,⟨hy,fun p => xa ((he.1 xb (lt_trans hy ab) (eq.symm.trans p)).symm ▸ hy)⟩,eq⟩
    exact Or.inr h
  have pool := (ds.spare he.2).sdiff kf
  obtain ⟨r,hr,ir⟩ := bf.exists_injOn_of_encard_le
    (show B.encard ≤ (Free b s \ K).encard by rw [pool.encard_eq]; exact le_top)
  let v : Map := fun x => if x ∈ B then r x else s x
  have dv : Near b v e := Near.chain (e := s)
    (bf.subset fun x h => by by_contra hn; exact h.2 (ite_eq_right hn)) ds
  have cont : EqOn v t (Iio a) := fun x hx =>
    (ite_eq_right (show x ∉ B from fun p => p.2.1 hx)).trans (old hx)
  have noHit {x} (xb : x < b) (xa : ¬ x < a) (xn : x ∉ B) :
      s x ∉ t '' Iio a ∧ s x ∉ K := by
    simp only [s, ite_eq_right xa]
    exact not_or.mp (fun h => xn ⟨xb,xa,h⟩)
  refine ⟨v,⟨?_,dv.spare he.2⟩,dv,cont,?_⟩
  · intro x hx y hy eq
    unfold v at eq
    split_ifs at eq with p q q
    · exact ir p q eq
    · exact ((hr p).1 ⟨y,hy,eq.symm⟩).elim
    · exact ((hr q).1 ⟨x,hx,eq⟩).elim
    by_cases i : x < a <;> by_cases j : y < a
    · exact ht i j ((old i).symm.trans (eq.trans (old j)))
    · exact ((noHit hy j q).1 ⟨x,i,(old i).symm.trans eq⟩).elim
    · exact ((noHit hx i p).1 ⟨y,j,(old j).symm.trans eq.symm⟩).elim
    exact he.1 hx hy (by simpa [s,i,j] using eq)
  · rintro _ hk ⟨x,hx,rfl⟩
    by_cases i : x < a
    · exact kt hk ⟨x,i,(cont i).symm⟩
    by_cases p : x ∈ B
    · exact (hr p).2 (by simpa [v,p] using hk)
    exact (noHit hx i p).2 (by simpa [v,p] using hk)

lemma glue {ι : Type*} (d : ι → W) (f : ι → Map)
    (agree : ∀ i j x, x < d i → x < d j → f i x = f j x) :
    ∃ v : Map, ∀ i, EqOn v (f i) (Iio (d i)) := by
  classical
  let v : Map := fun x => if h : ∃ i, x < d i then f h.choose x else 0
  refine ⟨v,fun i x hx => ?_⟩
  have h : ∃ j, x < d j := ⟨i,hx⟩
  simp only [v,dite_eq_left h]
  exact agree _ _ _ h.choose_spec hx

structure Stage (n : ℕ) (b : W) (e : Map) where
  t : Map
  K : Set ℕ
  good : Good b t
  near : Near b t e
  finite : K.Finite
  spare : K ⊆ Free b t
  fresh : ∃ k ∈ K, n < k

lemma atLimit (l : W) (hl : Limit l) (E : Iio l → Map)
    (good : ∀ i, Good i.val (E i))
    (near : ∀ i j : Iio l, i < j → Near i.val (E j) (E i)) :
    ∃ v, Good l v ∧ ∀ i : Iio l, Near i.val v (E i) := by
  classical
  have := (initial l).to_subtype
  have : Nonempty (Iio l) := by obtain ⟨x,hx⟩ := hl.1; exact ⟨⟨x,hx⟩⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat (Iio l)
  have up (x : Iio l) : ∃ y : Iio l, x < y := by
    obtain ⟨y,h,p⟩ := hl.2 x x.property
    exact ⟨⟨y,h⟩,p⟩
  choose next hn using up
  let β : ℕ → Iio l := Nat.rec (f 0) (fun n x => next (max x (f n)))
  have m : StrictMono β := strictMono_nat_of_lt_succ fun i =>
    (le_max_left (β i) (f i)).trans_lt (hn _)
  have co (x : W) (hx : x < l) : ∃ i, x < (β i).val := by
    obtain ⟨i,hi⟩ := hf ⟨x,hx⟩
    exact ⟨i+1,show (⟨x,hx⟩ : Iio l) < β (i+1) by
      rw [← hi]; exact (le_max_right _ (f i)).trans_lt (hn (max (β i) (f i)))⟩
  let S (i : ℕ) := Stage i (β i).val (E (β i))
  obtain ⟨k,hk,pk⟩ := (good (β 0)).2.exists_gt 0
  let start : S 0 := ⟨_,{k},good _,Near.same (fun _ _ => rfl),finite_singleton _,
    singleton_subset_iff.mpr hk, k,rfl,pk⟩
  have step (i : ℕ) (s : S i) : ∃ z : S (i+1), EqOn z.t s.t (Iio (β i).val) ∧ s.K ⊆ z.K := by
    have d := s.near.chain (near _ _ (m i.lt_succ_self)).symm
    obtain ⟨v,g,p,q,r⟩ := repair (a := (β i).val) (b := (β (i+1)).val) (m i.lt_succ_self) s.good.1 (good (β (i+1))) d s.finite s.spare
    obtain ⟨j,hj,pj⟩ := (g.2.sdiff s.finite).exists_gt (i+1)
    exact ⟨⟨v,insert j s.K,g,p,s.finite.insert _,insert_subset hj.1 r,
      j,mem_insert _ _,pj⟩,q,subset_insert _ _⟩
  choose advance ha using step
  let z : ∀ i, S i := Nat.rec start advance
  let d (i : ℕ) := (β i).val
  have cont (i j : ℕ) (ij : i ≤ j) :
      EqOn (z j).t (z i).t (Iio (d i)) ∧ (z i).K ⊆ (z j).K := by
    induction j,ij using Nat.le_induction with
    | base => exact ⟨fun _ _ => rfl,Subset.rfl⟩
    | succ j ij ih =>
      have q := ha j (z j)
      exact ⟨fun x hx => (q.1 (show x < d j from lt_of_lt_of_le hx (m.monotone ij))).trans
        (ih.1 hx),ih.2.trans q.2⟩
  obtain ⟨v,hv⟩ := glue d (fun i => (z i).t) (by
    intro i j x hi hj
    rcases le_total i j with p|p
    · exact ((cont i j p).1 hi).symm
    exact (cont j i p).1 hj)
  refine ⟨v,⟨?_,?_⟩,?_⟩
  · intro x hx y hy eq
    obtain ⟨i,h⟩ := co _ (max_lt hx hy)
    obtain ⟨p,q⟩ := max_lt_iff.mp h
    exact (z i).good.1 p q ((hv i p).symm.trans (eq.trans (hv i q)))
  · apply infinite_of_forall_exists_gt
    intro n
    obtain ⟨j,hj,p⟩ := (z n).fresh
    refine ⟨j,?_,p⟩
    rintro ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := co x hx
    have h : x < d (max n i) := hi.trans_le (m.monotone (le_max_right n i))
    exact (z _).spare ((cont n (max n i) (le_max_left _ _)).2 hj) ⟨x,h,(hv _ h).symm⟩
  · intro x
    obtain ⟨i,hi⟩ := co x x.property
    exact (((Near.same (hv i)).chain (z i).near).cut hi.le).chain (near x (β i) hi)

def Fits (l : W) (E : Iio l → Map) (v : Map) :=
  Good l v ∧ ∀ i : Iio l, Near i.val v (E i)

lemma extend (l : W) (E : Iio l → Map)
    (good : ∀ i, Good i.val (E i))
    (near : ∀ i j : Iio l, i < j → Near i.val (E j) (E i)) : ∃ v, Fits l E v := by
  by_cases empty : ∃ x, x < l
  · by_cases h : ∀ x < l, ∃ y < l, x < y
    · exact atLimit l ⟨empty,h⟩ E good near
    push Not at h
    obtain ⟨x,hx,last⟩ := h
    let i : Iio l := ⟨x,hx⟩
    obtain ⟨k,hk⟩ := (good i).2.nonempty
    let v : Map := fun y => if y = x then k else E i y
    have old : EqOn v (E i) (Iio x) := fun y hy => ite_eq_right (ne_of_lt hy)
    have dom : Iio l = insert x (Iio x) := by
      ext y
      exact ⟨fun p => (last y p).eq_or_lt, fun p => p.elim (fun e => e.symm ▸ hx)
        (fun q => lt_trans q hx)⟩
    have im : v '' Iio l = insert k (E i '' Iio x) := by
      rw [dom,image_insert_eq,old.image_eq]
      simp [v]
    refine ⟨v,⟨?_,?_⟩,?_⟩
    · rw [dom,injOn_insert (lt_irrefl x),old.image_eq]
      exact ⟨fun y p z q e =>
        (good i).1 p q ((old p).symm.trans (e.trans (old q))),by rw [show v x = k by simp [v]]; exact hk⟩
    · unfold Free
      rw [im]
      apply ((good i).2.sdiff (finite_singleton k)).mono
      intro n p q
      exact q.elim (fun e => p.2 e) (fun r => p.1 r)
    · intro j
      rcases (last _ j.property).eq_or_lt with e|p
      · have : j = i := Subtype.ext e
        subst j
        exact Near.same old
      exact ((Near.same old).cut p.le).chain (near j i p)
  have z : Iio l = ∅ := eq_empty_of_forall_notMem fun x h => empty ⟨x,h⟩
  refine ⟨fun _ => 0,⟨by simp [z],by simp [Free,z,infinite_univ]⟩,fun i => (empty ⟨_,i.property⟩).elim⟩

lemma coherent : ∃ E : W → Map, (∀ a, Good a (E a)) ∧ ∀ a b, a < b → Near a (E b) (E a) := by
  classical
  let F (l : W) (g : ∀ x : W, x < l → Map) :=
    if h : ∃ v, Fits l (fun i => g i i.property) v then h.choose else fun _ => 0
  let E := WellFounded.fix (C := fun _ : W => Map) wellFounded_lt F
  have ok (l : W) : Fits l (fun i => E i) (E l) := by
    refine (wellFounded_lt : WellFounded ((· < ·) : W → W → Prop)).induction (C := fun a => Fits a (fun i => E i) (E a)) l ?_
    intro l ih
    · have ex : ∃ v, Fits l (fun i => E i) v :=
        extend l _ (fun i => (ih _ i.property).1)
          (fun i j p => (ih _ j.property).2 ⟨i.val,p⟩)
      have eq : E l = F l (fun x _ => E x) := WellFounded.fix_eq (C := fun _ : W => Map) wellFounded_lt F l
      rw [eq]
      unfold F
      rw [dite_eq_left ex]
      exact ex.choose_spec
  exact ⟨E,fun a => (ok a).1,fun a b p => (ok b).2 ⟨a,p⟩⟩

-- Zero padding gives each partial map exactly one representation.
abbrev Node := W × Map
noncomputable def restrictTo (a : W) (t : Map) : Map := fun x => if x < a then t x else 0
def Continues (p q : Node) := q.1 ≤ p.1 ∧ EqOn p.2 q.2 (Iio q.1)
def level (T : Set Node) (a : W) := {p ∈ T | p.1 = a}

/-- logic.sets.aronszajn.proof. Finite changes of coherent injections form the tree. -/
theorem tree : ∃ T : Set Node,
    (∀ p ∈ T, InjOn p.2 (Iio p.1) ∧ ∀ x, p.1 ≤ x → p.2 x = 0) ∧
    (∀ p ∈ T, ∀ b < p.1, (b,restrictTo b p.2) ∈ T) ∧
    (∀ a, (level T a).Nonempty ∧ (level T a).Countable) ∧
    ∀ C ⊆ T, (∀ p ∈ C, ∀ q ∈ C, Continues p q ∨ Continues q p) → C.Countable := by
  classical
  obtain ⟨E,g,h⟩ := coherent
  let T := {p : Node | (InjOn p.2 (Iio p.1) ∧ ∀ x, p.1 ≤ x → p.2 x = 0) ∧ Near p.1 p.2 (E p.1)}
  have trim (a : W) (t : Map) (hi : InjOn t (Iio a)) (hn : Near a t (E a)) :
      (a,restrictTo a t) ∈ T := by
    have eq : EqOn (restrictTo a t) t (Iio a) := fun _ p => ite_eq_left p
    exact ⟨⟨fun _ p _ q e => hi p q ((eq p).symm.trans (e.trans (eq q))),
      fun _ p => ite_eq_right (not_lt.mpr p)⟩,(Near.same eq).chain hn⟩
  have narrow (a : W) : (level T a).Countable := by
    let code (p : Node) := (fun x => (x,p.2 x)) '' diff a p.2 (E a)
    apply MapsTo.countable_of_injOn (f := code) (t := {s | s.Finite ∧ s ⊆ Iio a ×ˢ (univ : Set ℕ)})
    · rintro ⟨b,t⟩ ⟨ht,bt⟩
      change b = a at bt
      subst b
      exact ⟨Set.Finite.image _ ht.2,by rintro _ ⟨x,hx,rfl⟩; exact ⟨hx.1,trivial⟩⟩
    · rintro ⟨b,t⟩ ⟨ht,bt⟩ ⟨c,u⟩ ⟨hu,cu⟩ eq
      change b = a at bt
      change c = a at cu
      subst b c
      congr 1
      funext x
      by_cases p : x < a
      · have read (v w : Map) (e : code (a,v) = code (a,w)) (ne : v x ≠ E a x) : v x = w x := by
          have mem : (x,v x) ∈ code (a,w) := e ▸ (show (x,v x) ∈ code (a,v) from ⟨x,⟨p,ne⟩,rfl⟩)
          obtain ⟨y,_,z⟩ := mem
          obtain ⟨rfl,z'⟩ := Prod.mk.inj z
          exact z'.symm
        by_cases i : t x = E a x
        · by_cases j : u x = E a x
          · exact i.trans j.symm
          exact (read u t eq.symm j).symm
        exact read t u eq i
      exact (ht.1.2 x (le_of_not_gt p)).trans (hu.1.2 x (le_of_not_gt p)).symm
    · exact countable_ofPred_finite_subset ((initial a).prod (countable_univ))
  refine ⟨T,fun _ hp => hp.1,fun p hp b hb => trim b p.2
    (hp.1.1.mono (Iio_subset_Iio hb.le)) ((hp.2.cut hb.le).chain (h b p.1 hb)),
    fun a => ⟨⟨_,trim a _ (g a).1 (Near.same fun _ _ => rfl),rfl⟩,narrow a⟩,?_⟩
  intro C sub chain
  by_contra big
  have co (x : W) : ∃ p : C, x < p.val.1 := by
    by_contra! bounded
    apply big
    apply ((through x).biUnion (fun a _ => narrow a)).mono
    exact fun p hp => mem_iUnion₂.mpr ⟨p.1,bounded ⟨p,hp⟩,sub hp,rfl⟩
  obtain ⟨v,hv⟩ := glue (fun p : C => p.val.1) (fun p => p.val.2) (by
    intro p q x i j
    rcases chain _ p.property _ q.property with h'|h'
    · exact h'.2 j
    exact (h'.2 i).symm)
  apply large
  apply Function.Injective.countable (f := v)
  intro x y eq
  obtain ⟨p,hp⟩ := co (max x y)
  obtain ⟨i,j⟩ := max_lt_iff.mp hp
  exact (sub p.property).1.1 i j ((hv p i).symm.trans (eq.trans (hv p j)))
end Arche.Lessons.OrdinalSets.Aronszajn
