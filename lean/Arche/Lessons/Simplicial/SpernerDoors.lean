import Mathlib
import Arche.Lessons.Simplicial.SpernerChains

namespace Arche.Lessons.Simplicial.SpernerDoors
open SpernerChains
variable {A I : Type}


-- Exact incidence, before reducing the count modulo two. A complex is
-- represented by its top faces. B records containment in the old boundary.
noncomputable section
open Classical Finset
def sides (K : Finset A → Prop) (s : Finset A) := {t | K t ∧ s ⊆ t}
def Degree (E : Set A) (b : Prop) :=
  if b then ∃ x, E = {x} else ∃ x y, x ≠ y ∧ E = {x,y}
def Law (n : ℕ) (K B : Finset A → Prop) :=
  ∀ t, K t → t.card = n ∧ ¬ B t ∧
    ∀ s : Finset A, s ⊆ t → s.card + 1 = n → Degree (sides K s) (B s)

lemma initial (t : Finset A) : Law t.card (· = t) (· ⊂ t) := by
  intro u hu
  change u = t at hu
  subst u
  refine ⟨rfl,by simp,fun s hs he => ?_⟩
  have lt : s ⊂ t := Finset.ssubset_iff_subset_ne.mpr ⟨hs,by intro h; rw [h] at he; omega⟩
  simp only [Degree,lt,↓reduceIte]
  exact ⟨t,by ext u; simp [sides]; grind⟩

structure MaxFlag (n : ℕ) (K : Finset A → Prop) (F : Finset (Finset A)) : Prop where
  size : F.card = n
  bounds : ∀ x ∈ F, 0 < x.card ∧ x.card ≤ n
  nested : ∀ x ∈ F, ∀ y ∈ F, x.card ≤ y.card → x ⊆ y
  top : ∀ x ∈ F, x.card = n → K x

lemma MaxFlag.rank {n} {K : Finset A → Prop} {F} (h : MaxFlag n K F)
    (i : ℕ) (hi : 0 < i) (hin : i ≤ n) : ∃ x ∈ F, x.card = i := by
  have eq : F.image Finset.card = Icc 1 n := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      exact mem_Icc.mpr (h.bounds x hx)
    rw [card_image_of_injOn, h.size,Nat.card_Icc]
    · omega
    intro x hx y hy e
    exact eq_of_subset_of_card_le (h.nested x hx y hy (le_of_eq e)) (le_of_eq e.symm)
  exact mem_image.mp (eq.symm ▸ (show i ∈ Icc 1 n from mem_Icc.mpr ⟨hi,hin⟩))

lemma unionTop {F : Finset (Finset A)} {a : Finset A} (ha : a ∈ F)
    (h : ∀ x ∈ F, x ⊆ a) : F.biUnion id = a := by
  ext i
  exact ⟨fun hi => by obtain ⟨x,hx,he⟩ := mem_biUnion.mp hi; exact h x hx he,
    fun hi => mem_biUnion.mpr ⟨a,ha,hi⟩⟩

lemma oneMore [DecidableEq A] {s t : Finset A} (h : s ⊆ t) (he : s.card + 1 = t.card) :
    ∃ a ∉ s, t = insert a s := by
  obtain ⟨a,ha,ht⟩ := ssubset_iff.mp
    (Finset.ssubset_iff_subset_ne.mpr ⟨h,by intro e; rw [e] at he; omega⟩)
  exact ⟨a,ha,(eq_of_subset_of_card_le ht (by rw [card_insert_of_notMem ha,he])).symm⟩

lemma liftDegree [DecidableEq A] {s : Finset A} {E : Set A} {b : Prop}
    (h : Degree E b) (dis : ∀ x ∈ E, x ∉ s) :
    Degree ((fun x => insert x s) '' E) b := by
  unfold Degree at *
  split at h <;> rename_i hb
  · obtain ⟨x,rfl⟩ := h
    simp [hb]
  obtain ⟨x,y,hne,rfl⟩ := h
  rw [ite_eq_right hb,Set.image_insert_eq,Set.image_singleton]
  refine ⟨_,_,?_,rfl⟩
  intro e
  have hx : x ∈ insert y s := e ▸ mem_insert_self x s
  exact (dis x (by simp)) ((mem_insert.mp hx).resolve_left hne)

lemma stepLaw {n : ℕ} (hn : 0 < n) {K B : Finset A → Prop} (old : Law n K B) :
    Law n (MaxFlag n K) (fun s => B (s.biUnion id)) := by
  intro F h
  obtain ⟨T,hT,ct⟩ := h.rank n hn le_rfl
  have kt := h.top T hT ct
  have allT (x) (hx : x ∈ F) := h.nested x hx T hT ((h.bounds x hx).2.trans_eq ct.symm)
  refine ⟨h.size,by dsimp only; rw [unionTop hT allT]; exact (old T kt).2.1,?_⟩
  intro s sub size
  obtain ⟨a,ha,e⟩ := oneMore sub (size.trans h.size.symm)
  have af : a ∈ F := by rw [e]; simp
  obtain ⟨pos,le⟩ := h.bounds a af
  have miss (x) (hx : x ∈ s) : x.card ≠ a.card := by
    intro eq
    exact ha ((eq_of_subset_of_card_le (h.nested x (sub hx) a af eq.le) eq.ge) ▸ hx)
  have pred : ∃ L : Finset A, L.card + 1 = a.card ∧ L ⊆ a ∧
      (L = ∅ ∨ L ∈ s) := by
    by_cases one : a.card = 1
    · exact ⟨∅,by simp [one],empty_subset _,.inl rfl⟩
    obtain ⟨L,hl,cl⟩ := h.rank (a.card-1) (by omega) (by omega)
    refine ⟨L,by omega,h.nested _ hl _ af (by omega),.inr ?_⟩
    rw [e,mem_insert] at hl
    exact hl.resolve_left (by intro eq; subst L; omega)
  obtain ⟨L,cl,la,hl⟩ := pred
  let E := {x : Finset A | x.card = a.card ∧ L ⊆ x ∧
    (∀ y ∈ s, a.card < y.card → x ⊆ y) ∧ (a.card = n → K x)}
  have dis (x) (hx : x ∈ E) : x ∉ s := fun hs => miss x hs hx.1
  have eq : sides (MaxFlag n K) s = (fun x => insert x s) '' E := by
    ext G
    constructor
    · rintro ⟨hg,sg⟩
      obtain ⟨x,hx,rfl⟩ := oneMore sg (size.trans hg.size.symm)
      obtain ⟨y,hy,cy⟩ := hg.rank _ pos le
      have ex := (mem_insert.mp hy).resolve_right (fun hs => miss _ hs cy)
      subst y
      refine ⟨x,⟨cy,?_,fun z hz lt => hg.nested _ hy _ (sg hz) (by omega),
        fun top => hg.top _ hy (cy.trans top)⟩,rfl⟩
      rcases hl with rfl|hl
      · exact empty_subset _
      exact hg.nested _ (sg hl) _ hy (by omega)
    rintro ⟨x,hx,rfl⟩
    obtain ⟨cx,lx,upper,top⟩ := (show x.card = a.card ∧ _ from hx)
    refine ⟨⟨by rw [card_insert_of_notMem (dis _ hx),size],?_,?_,?_⟩,subset_insert _ _⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · omega
      exact h.bounds _ (sub hy)
    · intro y hy z hz yz
      rcases mem_insert.mp hy with rfl|hyS <;> rcases mem_insert.mp hz with rfl|hzS
      · exact Subset.rfl
      · exact upper _ hzS (by have := miss z hzS; omega)
      · have bl : y.card ≤ L.card := by have := miss y hyS; omega
        rcases hl with rfl|hl
        · have := (h.bounds y (sub hyS)).1; rw [card_empty] at bl; omega
        exact (h.nested _ (sub hyS) _ (sub hl) bl).trans lx
      exact h.nested _ (sub hyS) _ (sub hzS) yz
    intro y hy cy
    rcases mem_insert.mp hy with rfl|hy
    · exact top (cx.symm.trans cy)
    exact h.top _ (sub hy) cy
  rw [eq]
  dsimp only
  refine liftDegree ?_ dis
  by_cases top : a.card = n
  · have low (y) (hy : y ∈ s) : y.card ≤ L.card := by
      have := miss y hy
      have := (h.bounds y (sub hy)).2
      omega
    have union : s.biUnion id = L := by
      rcases hl with rfl|hl
      · have nil : s = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy => by
          have := (h.bounds y (sub hy)).1; have := low y hy; simp_all
        simp [nil]
      exact unionTop hl fun y hy => h.nested _ (sub hy) _ (sub hl) (low _ hy)
    have ee : E = sides K L := by
      ext x
      exact ⟨fun hx => ⟨hx.2.2.2 top,hx.2.1⟩, fun hx =>
        ⟨(old _ hx.1).1.trans top.symm,hx.2,fun y hy lt => by have := low y hy; omega,
          fun _ => hx.1⟩⟩
    rw [union,ee]
    exact (old a (h.top _ af top)).2.2 L la (cl.trans top)
  have ts : T ∈ s := by
    rw [e,mem_insert] at hT
    exact hT.resolve_left (by intro he; subst T; contradiction)
  rw [unionTop ts (fun x hx => allT x (sub hx)),Degree,ite_eq_right (old T kt).2.1]
  obtain ⟨U,hu,cu⟩ := h.rank (a.card+1) (by omega) (by omega)
  have us : U ∈ s := by
    rw [e,mem_insert] at hu
    exact hu.resolve_left (by intro he; subst U; omega)
  have lu := la.trans (h.nested _ af _ hu (by omega))
  obtain ⟨i,j,ne,pair⟩ := card_eq_two.mp (show (U \ L).card = 2 by
    rw [card_sdiff_of_subset lu]; omega)
  have iff (x : Finset A) : x ∈ E ↔ ∃ z ∈ U \ L, x = insert z L := by
    constructor
    · intro hx
      obtain ⟨z,hz,rfl⟩ := oneMore hx.2.1 (cl.trans hx.1.symm)
      exact ⟨z,mem_sdiff.mpr ⟨hx.2.2.1 U us (by omega) (mem_insert_self _ _),hz⟩,rfl⟩
    rintro ⟨z,hz,rfl⟩
    obtain ⟨zu,zl⟩ := mem_sdiff.mp hz
    exact ⟨by rw [card_insert_of_notMem zl,cl],subset_insert _ _,fun y hy lt =>
      (insert_subset zu lu).trans (h.nested _ hu _ (sub hy) (by omega)),fun he => (top he).elim⟩
  refine ⟨insert i L,insert j L,?_,?_⟩
  · intro he
    have hi : i ∉ L := (mem_sdiff.mp (show i ∈ U \ L by rw [pair]; simp)).2
    exact hi ((mem_insert.mp (show i ∈ insert j L by rw [← he]; simp)).resolve_left ne)
  ext x
  simp [iff,pair]


structure Stage where
  vertex : Type
  room : Finset vertex → Prop
  boundary : Finset vertex → Prop

def iterate (n : ℕ) (S : Stage) : ℕ → Stage
  | 0 => S
  | r+1 =>
    let T := iterate n S r
    ⟨Finset T.vertex,MaxFlag n T.room,fun s => T.boundary (s.biUnion id)⟩

/-- top.simplicial.sperner.proof-by-counting-doors, step 1. -/
theorem allDegrees (t : Finset A) (ht : t.Nonempty) (r : ℕ) :
    let T := iterate t.card ⟨A,(· = t),(· ⊂ t)⟩ r
    Law t.card T.room T.boundary := by
  induction r with
  | zero => exact initial t
  | succ r ih => exact stepLaw (card_pos.mpr ht) ih

end

-- Count incidences modulo two. The shared deletion recursion implements
-- the two orders of filling an internal gap; signs disappear in Bit2.
open Classical in
noncomputable def hit (s l : List I) : Bit2 := if l.Perm s then 1 else 0

lemma D_perm {l m : List I} (h : l.Perm m) (f : List I → Bit2)
    (hf : ∀ x y, List.Perm x y → f x = f y) : D l f = D m f := by
  induction h generalizing f with
  | nil => rfl
  | cons a h ih =>
    rw [cone,cone,hf _ _ h,ih _ (fun _ _ hp => hf _ _ (hp.cons a))]
  | swap x y l =>
    simp only [cone,sub_eq_add_neg,neg2]
    have e : (fun u => f (y::x::u)) = (fun u => f (x::y::u)) :=
      funext fun _ => hf _ _ (List.Perm.swap _ _ _)
    rw [e,add_left_comm]
  | trans _ _ ih jh => exact (ih f hf).trans (jh f hf)

lemma dup {l : List I} (h : ¬ l.Nodup) (s : List I) (hs : s.Nodup) :
    D l (hit s) = 0 := by
  classical
  have ex : ∃ a t, l.Perm (a::a::t) := by
    induction l with
    | nil => simp at h
    | cons a l ih =>
      by_cases ha : a ∈ l
      · exact ⟨a,_,(List.perm_cons_erase ha).cons a⟩
      obtain ⟨b,t,ht⟩ := ih (by simpa [ha] using h)
      exact ⟨b,a::t,(ht.cons a).trans ((List.Perm.swap _ _ _).trans
        ((List.Perm.swap _ _ _).cons b))⟩
  obtain ⟨a,t,ht⟩ := ex
  rw [D_perm ht _ (by
    intro x y e
    unfold hit
    simp only [show x.Perm s ↔ y.Perm s from ⟨e.symm.trans,e.trans⟩]),cone,cone]
  have z : D t (fun u => hit s (a::a::u)) = 0 := by
    apply D_zero
    intro p _
    unfold hit
    split
    · rename_i hp; have := hp.symm.nodup hs; simp at this
    rfl
  rw [z,sub_zero,sub_self]

lemma door {a : I} {s l : List I} (hs : (a::s).Nodup)
    (hl : l.length = (a::s).length) (sub : l ⊆ a::s) :
    D l (hit s) = hit (a::s) l := by
  classical
  by_cases hn : l.Nodup
  · have eq := Finset.eq_of_subset_of_card_le (fsub sub)
      (by rw [List.toFinset_card_of_nodup hn,List.toFinset_card_of_nodup hs,hl])
    have e := (List.perm_ext_iff_of_nodup hn hs).mpr (fun x => by
      simpa using (show x ∈ l.toFinset ↔ x ∈ (a::s).toFinset by rw [eq]))
    have inv : ∀ x y, List.Perm x y → hit s x = hit s y := by
      intro x y h
      unfold hit
      simp only [show x.Perm s ↔ y.Perm s from ⟨h.symm.trans,h.trans⟩]
    rw [D_perm e _ inv,pick]
    · simp [hit,e]
    intro t ht
    have h : ¬ t.Perm s := fun p => (List.nodup_cons.mp hs).1 (p.subset ht)
    simp [hit,h]
  rw [dup hn s (List.nodup_cons.mp hs).2]
  have h : ¬ l.Perm (a::s) := fun p => hn (p.symm.nodup hs)
  simp [hit,h]

variable (b : List A → A) (r : ℕ) (v : I → A) (lab : A → I)
lemma parity (s : List I) (hs : s.Nodup) (h : Legal b r v lab s) :
    ev (rooms b r (s.map v)) (fun l => hit s (l.map lab)) = 1 := by
  classical
  induction s with
  | nil => simp [empty_room,hit]
  | cons a s ih =>
    let f := fun l : List A => hit s (l.map lab)
    have e : ev (rooms b r ((a::s).map v)) (fun l => D l f) =
        ev (rooms b r ((a::s).map v)) (fun l => hit (a::s) (l.map lab)) := by
      apply localize
      intro p hp
      unfold f
      rw [← D_map]
      exact door hs (by rw [List.length_map,length_room hp,List.length_map]) (h _ (.refl _) _ hp)
    rw [← e,incidence,D_map,cone]
    have z : D s (fun u => ev (rooms b r ((a::u).map v)) f) = 0 := by
      apply D_zero
      intro p hp
      have sub := (facet hp).1
      have ne : ¬ s ⊆ p.2 := fun inc => by
        have he := Finset.card_le_card (fsub inc)
        rw [List.toFinset_card_of_nodup (List.nodup_cons.mp hs).2,
          List.toFinset_card_of_nodup ((List.nodup_cons.mp hs).2.sublist sub)] at he
        have := (facet hp).2
        omega
      rw [localize _ (g := fun _ => 0) (by
        intro q hq
        have bad : ¬ (q.2.map lab).Perm s := by
          intro eq
          apply ne
          intro x hx
          have := h _ (sub.cons_cons a) q hq (eq.symm.subset hx)
          exact (List.mem_cons.mp this).resolve_left (by
            rintro rfl; exact (List.nodup_cons.mp hs).1 hx)
        simp [f,hit,bad])]
      simp [ev]
    rw [z,sub_zero]
    exact ih (List.nodup_cons.mp hs).2 (fun t ht => h t (ht.cons a))

/-- top.simplicial.sperner.proof-by-counting-doors, counting maximal flags. -/
theorem sperner (s : List I) (hs : s.Nodup) (h : Legal b r v lab s) :
    Odd (full s (rooms b r (s.map v)) lab).length ∧
    ∃ p ∈ rooms b r (s.map v), (p.2.map lab).Perm s := by
  classical
  have count (c : Cells A) : ((full s c lab).length : Bit2) =
      ev c (fun l => hit s (l.map lab)) := by
    induction c with
    | nil => simp [full,ev]
    | cons p c ih =>
      unfold full ev at *
      by_cases hp : (p.2.map lab).Perm s <;>
        simp [hp,hit,add_comm] at ih ⊢ <;> exact ih
  have e := count (rooms b r (s.map v))
  rw [parity b r v lab s hs h] at e
  have odd := Nat.odd_iff.mpr (show (full s (rooms b r (s.map v)) lab).length % 2 = 1 by
    rw [← ZMod.val_natCast,e]; rfl)
  refine ⟨odd,?_⟩
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (show full s (rooms b r (s.map v)) lab ≠ [] by
    intro he; simp [he] at odd)
  simpa [full] using (show ∃ p, p ∈ full s (rooms b r (s.map v)) lab from ⟨p,hp⟩)


end Arche.Lessons.Simplicial.SpernerDoors
