import Arche.Lessons.Morse.Blocks
import Arche.Lessons.Simplicial.Collapse

/-! A complex with an acyclic matching is built from critical simplices and pairs
(top.morse.building). Collapses are those of `Simplicial.Collapse`. -/
noncomputable section
namespace Arche.Lessons.Morse.Building
open Relation Matching Blocks
open Arche.Lessons.Simplicial.Chains (Complex)
open Arche.Lessons.Simplicial.Collapse

variable {V : Type} [Finite V] [LinearOrder V] {K : Complex V} (M : SimplexMatching K)

/-- The complex without simplices. -/
def void (V : Type) [Finite V] : Complex V where
  faces := {∅}
  empty := rfl
  down := fun h g => Finset.subset_empty.mp (h ▸ g)

/-- `N` arises from `N'` by adding one critical simplex. -/
def AddCritical (N' N : Complex V) : Prop :=
  ∃ c, M.Critical c ∧ c ∉ N'.faces ∧ N.faces = insert c N'.faces

/-- `N` arises from `N'` by adding a pair `{s,t}`, and `s` is a free face of `t` in `N`, so that `N`
collapses to `N'` by removing `s` and `t`. -/
def AddPair (N' N : Complex V) : Prop :=
  ∃ s t, (s,t) ∈ M.pairs ∧ s ∉ N'.faces ∧ t ∉ N'.faces ∧ N.faces = insert s (insert t N'.faces) ∧
    ∃ a, ∃ h : Free N s a, insert a s = t ∧ N' = remove h

def Add (N' N : Complex V) : Prop := AddCritical M N' N ∨ AddPair M N' N

/-- `L` is a subcomplex that contains with one member of each pair also the other one. -/
def Closed (L : Complex V) : Prop :=
  L.faces ⊆ K.faces ∧ ∀ p ∈ M.pairs, p.1 ∈ L.faces ↔ p.2 ∈ L.faces

variable {M} {L N : Complex V} {A : Set (Finset V)} {s t x y : Finset V}

omit [LinearOrder V] in
lemma equal {D E : Complex V} (h : D.faces = E.faces) : D = E := by
  cases D; cases E; congr

omit [LinearOrder V] in
lemma whole (hL : Closed M L) (hA : IsBlock M A) (hx : x ∈ A) (hy : y ∈ A) (h : x ∈ L.faces) :
    y ∈ L.faces := by
  obtain ⟨t,⟨_,rfl⟩ | ⟨s,p,rfl⟩⟩ := hA
  · rwa [show y = t from hy,← show x = t from hx]
  · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact h
    · exact (hL.2 _ p).mp h
    · exact (hL.2 _ p).mpr h
    · exact h

/-- Step 2. Let the blocks have numbers that decrease along the arrows, and let `A` have the largest
number among the blocks of `N` that are not in `L`. All simplices of `N` with a face in `A` are in `A`. -/
lemma last (g : Set (Finset V) → ℕ) (hg : ∀ B C, BlockArrow M B C → g C < g B)
    (hL : Closed M L)
    (hN : Closed M N) (hA : IsBlock M A) (out : ∀ y ∈ A, y ∉ L.faces)
    (big : ∀ B, IsBlock M B → (∀ y ∈ B, y ∈ N.faces ∧ y ∉ L.faces) → g B ≤ g A)
    (hy : y ∈ A) (hx : x ∈ N.faces) (sub : y ⊆ x) : x ∈ A := by
  induction hn : x.card - y.card generalizing y with
  | zero =>
    rwa [← Finset.eq_of_subset_of_card_le sub (by omega)]
  | succ n ih =>
    obtain ⟨b,hb,hby⟩ : ∃ b ∈ x, b ∉ y := by
      by_contra! c
      have := Finset.card_le_card (show x ⊆ y from c)
      omega
    have sub' : insert b y ⊆ x := Finset.insert_subset hb sub
    have card := Finset.card_insert_of_notMem hby
    suffices h : insert b y ∈ A from ih h sub' (by omega)
    by_contra no
    have mem : insert b y ∈ N.faces := N.down hx sub'
    obtain ⟨B,hB,hbB⟩ := hasBlock M ⟨hN.1 mem,Finset.insert_nonempty _ _⟩
    have notL : insert b y ∉ L.faces := fun h => out y hy (L.down h (Finset.subset_insert _ _))
    have arrow : BlockArrow M B A :=
      ⟨hB,hA,fun e => no (e ▸ hbB),y,hy,_,hbB,Finset.subset_insert _ _,card⟩
    exact (hg _ _ arrow).not_ge (big B hB fun z hz =>
      ⟨whole hN hB hbB hz mem,fun h => notL (whole hL hB hz hbB h)⟩)

/-- Step 2. Such a block `A` can be taken away, and what remains is a subcomplex. If `A` is a pair,
this is a collapse. -/
lemma takeAway (hN : Closed M N) (hA : IsBlock M A) (inN : ∀ y ∈ A, y ∈ N.faces)
    (up : ∀ y ∈ A, ∀ x ∈ N.faces, y ⊆ x → x ∈ A) :
    ∃ N', Closed M N' ∧ N'.faces = N.faces \ A ∧ Add M N' N := by
  have closed (N' : Complex V) (e : N'.faces = N.faces \ A) : Closed M N' := by
    refine ⟨fun x hx => hN.1 (e ▸ hx : x ∈ N.faces \ A).1,fun p hp => ?_⟩
    rw [e]
    have both : p.1 ∈ A ↔ p.2 ∈ A := by
      constructor
      · intro h; rw [blockLower hA hp h]; simp
      · intro h; rw [blockUpper hA hp h]; simp
    exact and_congr (hN.2 p hp) (not_congr both)
  obtain ⟨t,⟨c,rfl⟩ | ⟨s,p,rfl⟩⟩ := hA
  · let N' : Complex V :=
      { faces := N.faces \ {t}
        empty := ⟨N.empty,fun h => c.1.2.ne_empty (Eq.symm h)⟩
        down := fun {x y} hx sub => ⟨N.down hx.1 sub,fun h => hx.2 (up y h x hx.1 sub)⟩ }
    refine ⟨N',closed N' rfl,rfl,.inl ⟨t,c,fun h => h.2 rfl,?_⟩⟩
    change N.faces = insert t (N.faces \ {t})
    rw [Set.insert_sdiff_singleton,Set.insert_eq_of_mem (inN t rfl)]
  · obtain ⟨a,ha,rfl⟩ : ∃ a ∉ s, insert a s = t := Finset.exists_eq_insert_iff.mpr
      ⟨(M.under _ p).1,(M.under _ p).2.symm⟩
    have h : Free N s a :=
      ⟨(M.lower _ p).2,ha,inN _ (by simp),fun x hx sub => up s (by simp) x hx sub⟩
    have e : (remove h).faces = N.faces \ {s,insert a s} := by
      ext x
      rw [pairRemoved h]
      simp
    have hs := inN s (by simp)
    have ht := inN (insert a s) (by simp)
    refine ⟨remove h,closed _ e,e,.inr ⟨s,_,p,?_,?_,?_,a,h,rfl,rfl⟩⟩
    · rw [e]; simp
    · rw [e]; simp
    · rw [e]
      ext x
      simp only [Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff]
      constructor
      · intro hx
        tauto
      · rintro (rfl | rfl | h)
        · exact hs
        · exact ht
        · exact h.1

/-- Steps 2 and 3. The blocks outside `L` can be added to `L` one after the other. -/
lemma chain (hM : M.Acyclic) (hL : Closed M L) (hN : Closed M N) (sub : L.faces ⊆ N.faces) :
    ReflTransGen (Add M) L N := by
  obtain ⟨g,hg⟩ := numbering (BlockArrow M) (noCycle hM)
  induction hn : (N.faces \ L.faces).ncard using Nat.strong_induction_on generalizing N with
  | _ n ih =>
    by_cases all : N.faces ⊆ L.faces
    · rw [equal (all.antisymm sub)]
    obtain ⟨x,xN,xL⟩ := Set.not_subset.mp all
    let S : Set (Set (Finset V)) :=
      {A | IsBlock M A ∧ ∀ y ∈ A, y ∈ N.faces ∧ y ∉ L.faces}
    have ne : S.Nonempty := by
      have hx : Simplex K x := ⟨hN.1 xN,Finset.ne_empty_iff_nonempty.mp
        fun e => xL (e ▸ L.empty)⟩
      obtain ⟨A,hA,hxA⟩ := hasBlock M hx
      exact ⟨A,hA,fun y hy => ⟨whole hN hA hxA hy xN,fun h => xL (whole hL hA hy hxA h)⟩⟩
    obtain ⟨A,⟨hA,out⟩,big⟩ := S.toFinite.exists_maximalFor g S ne
    have big' : ∀ B, IsBlock M B → (∀ y ∈ B, y ∈ N.faces ∧ y ∉ L.faces) → g B ≤ g A :=
      fun B hB h => (le_total (g B) (g A)).elim id (big ⟨hB,h⟩)
    obtain ⟨N',cN,e,step⟩ := takeAway hN hA (fun y hy => (out y hy).1) fun y hy x hx s =>
      last g hg hL hN hA (fun y hy => (out y hy).2) big' hy hx s
    have sub' : L.faces ⊆ N'.faces := by
      rw [e]
      exact fun y hy => ⟨sub hy,fun h => (out y h).2 hy⟩
    refine .tail (ih _ ?_ cN sub' rfl) step
    rw [← hn]
    apply Set.ncard_lt_ncard _ (Set.toFinite _)
    obtain ⟨t,ht⟩ := hA
    refine (Set.ssubset_iff_of_subset fun y hy => ?_).mpr ⟨t,out t (topMem ht),fun h => ?_⟩
    · rw [e] at hy
      exact ⟨hy.1.1,hy.2⟩
    · rw [e] at h
      exact h.1.2 (topMem ht)

omit [LinearOrder V] in
/-- A chain of steps as a sequence. -/
lemma sequence {A : Type} {r : A → A → Prop} {a b : A} (h : ReflTransGen r a b) :
    ∃ (n : ℕ) (F : ℕ → A), F 0 = a ∧ F n = b ∧ ∀ i < n, r (F i) (F (i+1)) := by
  induction h with
  | refl => exact ⟨0,fun _ => a,rfl,rfl,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | @tail b c _ h ih =>
    obtain ⟨n,F,h0,hn,hF⟩ := ih
    refine ⟨n+1,fun i => if i ≤ n then F i else c,by simpa using h0,by simp,fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with g | rfl
    · simpa [g.le,show i + 1 ≤ n from g] using hF i g
    · simpa [hn] using h

lemma grows (h : Add M L N) : L.faces ⊂ N.faces := by
  rcases h with ⟨c,_,hc,e⟩ | ⟨s,t,_,_,ht,e,_⟩
  · rw [e]; exact Set.ssubset_insert hc
  · rw [e]
    exact (Set.ssubset_insert ht).trans_subset (Set.subset_insert s _)

/-- Step 3. If `L` contains all critical simplices, all steps from `L` to `N` add pairs. -/
lemma collapses (crit : ∀ c, M.Critical c → c ∈ L.faces) (h : ReflTransGen (Add M) L N) :
    L.faces ⊆ N.faces ∧ Steps N L := by
  induction h with
  | refl => exact ⟨subset_rfl,.refl⟩
  | tail _ step ih =>
    refine ⟨ih.1.trans (grows step).subset,?_⟩
    rcases step with ⟨c,hc,no,_⟩ | ⟨s,t,_,_,_,_,a,h,_,e⟩
    · exact (no (ih.1 (crit c hc))).elim
    · exact .head ⟨s,a,h,e⟩ ih.2

/-- top.morse.building.proof. (a) `K` arises from the complex without simplices by adding one critical
simplex or one pair at a time, and a step that adds a pair is undone by a collapse. (b) `K` collapses
to each subcomplex that contains all critical simplices and is a union of blocks. -/
theorem building (K : Complex V) (M : SimplexMatching K) (hM : M.Acyclic) :
    (∃ (r : ℕ) (F : ℕ → Complex V), F 0 = void V ∧ F r = K ∧
      ∀ i < r, (F i).faces ⊂ (F (i+1)).faces ∧ (AddCritical M (F i) (F (i+1)) ∨
        AddPair M (F i) (F (i+1)))) ∧
    ∀ L : Complex V, L.faces ⊆ K.faces → (∀ c, M.Critical c → c ∈ L.faces) →
      (∀ p ∈ M.pairs, p.1 ∈ L.faces ↔ p.2 ∈ L.faces) → Steps K L := by
  have hK : Closed M K :=
    ⟨subset_rfl,fun p hp => ⟨fun _ => (M.upper p hp).1,fun _ => (M.lower p hp).1⟩⟩
  constructor
  · have h0 : Closed M (void V) := by
      refine ⟨fun x hx => (show x = ∅ from hx) ▸ K.empty,fun p hp => ?_⟩
      exact ⟨fun h => ((M.lower p hp).2.ne_empty h).elim,
        fun h => ((M.upper p hp).2.ne_empty h).elim⟩
    obtain ⟨r,F,a,b,h⟩ := sequence (chain hM h0 hK h0.1)
    exact ⟨r,F,a,b,fun i hi => ⟨grows (h i hi),h i hi⟩⟩
  · intro L sub crit pairs
    exact (collapses crit (chain hM ⟨sub,pairs⟩ hK sub)).2

end Arche.Lessons.Morse.Building
