import Mathlib
import Arche.Lessons.Graphs.Basic

open SimpleGraph Finset Function
open scoped Classical
noncomputable section
namespace Arche.Lessons.Graphs.Pitman
variable {V : Type} {f : V → V}

-- f sends each child to its parent, fixing precisely the roots.
def Good (f : V → V) : Prop :=
  ∀ P : V → Prop, (∀ v, f v = v → P v) → (∀ v, f v ≠ v → P (f v) → P v) → ∀ v, P v

lemma roots (h : Good f) : ∃ r : V → V, (∀ v, f (r v) = r v) ∧
    (∀ v, f v = v → r v = v) ∧ ∀ v, r (f v) = r v := by
  have ex := h (fun x => ∃ k : ℕ, f (f^[k] x) = f^[k] x)
    (fun x hx => ⟨0,hx⟩) (by
      rintro x _ ⟨k,hk⟩
      exact ⟨k+1,by simpa [iterate_succ_apply] using hk⟩)
  choose k hk using ex
  refine ⟨fun v => f^[k v] v,hk,fun v hv => iterate_fixed hv _,fun v => ?_⟩
  have a := iterate_fixed (hk v) (k (f v)+1)
  have b := iterate_fixed (hk (f v)) (k v)
  rw [← iterate_succ_apply,← iterate_add_apply,add_comm,
    iterate_add_apply] at b
  exact b.symm.trans a

lemma eraseGood (h : Good f) (a : V) : Good (update f a a) := by
  intro P base step
  apply h
  · intro v hv; apply base; by_cases e : v = a <;> simp [e,hv]
  · intro v hv ih
    by_cases e : v = a
    · subst v; exact base a (by simp)
    exact step v (by simp [e,hv]) (by simpa [e])

lemma insertGood (h : Good f) {r : V → V} (fixed : ∀ v, f v = v → r v = v)
    (along : ∀ v, r (f v) = r v) {a x : V} (ha : f a = a) (ne : x ≠ a) :
    Good (update f a x) ↔ r x ≠ a := by
  constructor
  · intro g e
    apply g (fun v => r v ≠ a) _ _ a (fixed a ha)
    · intro v hv
      by_cases b : v = a
      · subst v; simp [ne] at hv
      rw [update_of_ne b] at hv
      rw [fixed v hv]; exact b
    · intro v _ ih
      by_cases b : v = a
      · subst v; simp [e] at ih
      rw [update_of_ne b,along] at ih
      exact ih
  · intro diff P base step
    have away := h (fun v => r v ≠ a → P v) (by
      intro v hv d
      rw [fixed _ hv] at d
      exact base v (by simp [d,hv])) (by
      intro v hv ih d
      have b : v ≠ a := by rintro rfl; exact d (fixed _ ha)
      exact step v (by simp [b,hv]) (by rw [update_of_ne b]; exact ih (by rwa [along])))
    have pa := step a (by simp [ne]) (by simpa using away x diff)
    apply h
    · intro v hv
      by_cases b : v = a
      · exact b.symm ▸ pa
      exact base v (by simp [b,hv])
    · intro v hv ih
      by_cases b : v = a
      · exact b.symm ▸ pa
      exact step v (by simp [b,hv]) (by simpa [b])

variable [Fintype V]
def active (f : V → V) := univ.filter fun a => f a ≠ a
def forests (V : Type) [Fintype V] (k : ℕ) :=
  univ.filter fun f : V → V => Good f ∧ (active f).card = k

lemma incCard (a x : V) (ha : f a = a) (ne : x ≠ a) :
    (active (update f a x)).card = (active f).card + 1 := by
  have e : active (update f a x) = insert a (active f) := by
    ext v
    by_cases b : v = a <;> simp [active,b,ne]
  rw [e,card_insert_of_notMem (by simp [active,ha])]

def choices (f : V → V) (x : V) :=
  univ.filter fun a => f a = a ∧ x ≠ a ∧ Good (update f a x)

lemma choicesCard (h : Good f) (x : V) :
    (choices f x).card = Fintype.card V - (active f).card - 1 := by
  obtain ⟨r,hr,hf,hs⟩ := roots h
  have eq : choices f x = (active f)ᶜ.erase (r x) := by
    ext a
    simp only [choices,active,mem_filter,mem_univ,true_and,mem_erase,mem_compl,not_not]
    by_cases b : f a = a
    · by_cases d : x = a
      · subst x; simp [hf a b]
      simp [b,d,insertGood h hf hs b d,ne_comm]
    simp [b]
  rw [eq,card_erase_of_mem (by simp [active,hr]),card_compl]

lemma recurrence (V : Type) [Fintype V] (k : ℕ) :
    (forests V (k+1)).card * (k+1) =
    (forests V k).card * (Fintype.card V * (Fintype.card V-k-1)) := by
  let L := (forests V (k+1)).sigma active
  let D := (forests V k).sigma fun f => univ.sigma (choices f)
  have eq : L.card = D.card := by
    apply card_nbij' (fun z => ⟨update z.1 z.2 z.2,z.1 z.2,z.2⟩)
      (fun z => ⟨update z.1 z.2.2 z.2.1,z.2.2⟩)
    · rintro ⟨f,a⟩ hz
      simp only [mem_coe,L,D,mem_sigma,forests,mem_filter,mem_univ,true_and,choices] at hz ⊢
      obtain ⟨⟨h,c⟩,b⟩ := hz
      have ne : f a ≠ a := (mem_filter.mp b).2
      have card := incCard (f := update f a a) a (f a) (by simp) ne
      simp at card
      simp [eraseGood h a,ne,h,show (active (update f a a)).card = k by omega]
    · rintro ⟨f,x,a⟩ hz
      simp only [mem_coe,L,D,mem_sigma,forests,mem_filter,mem_univ,true_and,choices] at hz ⊢
      obtain ⟨⟨_,c⟩,ha,ne,g⟩ := hz
      exact ⟨⟨g,by rw [incCard a x ha ne,c]⟩,by simp [active,ne]⟩
    · rintro ⟨f,a⟩ _; simp
    · rintro ⟨f,x,a⟩ hz
      have ha : f a = a := (mem_filter.mp (mem_sigma.mp (mem_sigma.mp hz).2).2).2.1
      have e : update f a a = f := by
        funext v
        by_cases b : v = a <;> simp [b,ha]
      simp [e]
  rw [show L.card = _ from card_sigma _ _,show D.card = _ from card_sigma _ _] at eq
  convert eq using 1
  · rw [← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun f hf => (mem_filter.mp hf).2.2.symm
  · rw [← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro f hf
    obtain ⟨h,c⟩ := (mem_filter.mp hf).2
    simp [card_sigma,choicesCard h,c]

lemma sequences (V : Type) [Fintype V] (k : ℕ) (hk : k < Fintype.card V) :
    (forests V k).card * k.factorial = (Fintype.card V)^k *
      (Fintype.card V - 1).descFactorial k := by
  induction k with
  | zero =>
    have e : forests V 0 = {id} := by
      ext f
      simp only [forests,mem_filter,mem_univ,true_and,card_eq_zero,mem_singleton]
      constructor
      · intro h
        funext x
        by_contra b
        have a : x ∈ active f := mem_filter.mpr ⟨mem_univ _,b⟩
        rw [h.2] at a; simp at a
      · rintro rfl
        exact ⟨fun _ h _ x => h x rfl, by simp [active]⟩
    simp [e]
  | succ k ih =>
    rw [Nat.factorial_succ,← mul_assoc,recurrence,Nat.descFactorial_succ,pow_succ,
      show Fintype.card V - 1 - k = Fintype.card V - k - 1 by omega]
    rw [show ∀ a b c d : ℕ, a * (b*c) * d = a*d*(b*c) from fun _ _ _ _ => by ring,
      ih (by omega)]
    ring

omit [Fintype V] in
lemma noTwo (h : Good f) {v : V} (ne : f v ≠ v) : f (f v) ≠ v := by
  intro b
  have a := h (fun x => x ≠ v ∧ x ≠ f v) (by intro x hx; grind) (by intro x hx ih; grind)
  exact (a v).1 rfl

def underlying (f : V → V) : SimpleGraph V := fromEdgeSet (↑((active f).image fun x => s(x,f x)))

lemma undEdges (f : V → V) :
    (underlying f).edgeFinset = (active f).image fun x => s(x,f x) := by
  ext e
  rw [mem_edgeFinset,underlying,edgeSet_fromEdgeSet,Set.mem_sdiff,mem_coe]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  simp [Sym2.diagSet,Ne.symm (mem_filter.mp hv).2]

lemma undCard (h : Good f) : (underlying f).edgeFinset.card = (active f).card := by
  rw [undEdges,card_image_of_injOn]
  intro u hu v hv e
  rcases Sym2.eq_iff.mp e with b|⟨b,c⟩
  · exact b.1
  exact (noTwo h (mem_filter.mp hu).2 (by rw [c]; exact b.symm)).elim

lemma parentEdge {x : V} (hx : f x ≠ x) : (underlying f).Adj x (f x) := by
  rw [← mem_edgeSet,← mem_edgeFinset,undEdges]
  exact mem_image.mpr ⟨x,by simp [active,hx],rfl⟩

lemma rooted (h : Good f) (o : V) (fix : ∀ x, f x = x ↔ x = o) :
    (underlying f).IsTree := by
  have : Nonempty V := ⟨o⟩
  have reach := h (fun x => (underlying f).Reachable x o)
    (fun x hx => (fix x).mp hx ▸ Reachable.rfl)
    (fun x hx ih => (parentEdge hx).reachable.trans ih)
  refine isTree_iff_connected_and_card.mpr ⟨⟨fun x y => (reach x).trans (reach y).symm⟩,?_⟩
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← edgeFinset_card,undCard h]
  have e : active f = univ.erase o := by ext x; simp [active,fix]
  rw [e,card_erase_add_one (mem_univ _),card_univ]

lemma orient (T : SimpleGraph V) (ht : T.IsTree) (o : V) :
    ∃ f : V → V, Good f ∧ (∀ x, f x = x ↔ x = o) ∧ underlying f = T := by
  have ex (x : V) : ∃ y, (x = o → y = x) ∧
      (x ≠ o → T.Adj x y ∧ T.dist y o < T.dist x o) := by
    obtain ⟨p,hp⟩ := ht.connected.exists_walk_length_eq_dist x o
    cases p with
    | nil => exact ⟨_,fun _ => rfl,fun h => (h rfl).elim⟩
    | cons a p =>
      by_cases b : x = o
      · exact ⟨x,fun _ => rfl,fun h => (h b).elim⟩
      exact ⟨_,fun e => (b e).elim,fun _ => ⟨a,by
        rw [← hp,Walk.length_cons]; exact Nat.lt_succ_of_le (dist_le p)⟩⟩
  choose f hf using ex
  have fix (x) : f x = x ↔ x = o :=
    ⟨fun h => by by_contra b; exact ((hf x).2 b).1.ne h.symm,(hf x).1⟩
  have good : Good f := by
    intro P base step x
    induction x using WellFounded.induction (measure (fun v => T.dist v o)).wf with
    | h x ih =>
      by_cases e : x = o
      · exact base x ((fix x).mpr e)
      exact step x (mt (fix x).mp e) (ih _ ((hf x).2 e).2)
  refine ⟨f,good,fix,?_⟩
  have le : underlying f ≤ T := by
      intro x y a
      rw [← mem_edgeSet,← mem_edgeFinset,undEdges] at a
      obtain ⟨v,hv,e⟩ := mem_image.mp a
      rw [← mem_edgeSet,← e]
      exact ((hf v).2 (mt (fix v).mpr (mem_filter.mp hv).2)).1
  exact le.antisymm ((isTree_iff_minimal_connected.mp ht).2 (rooted good o fix).connected le)

lemma uniqueParent {g : V → V} (h : Good f) (base : ∀ x, f x = x → g x = x)
    (e : underlying f ≤ underlying g) : f = g := by
  funext x
  apply h (fun v => f v = g v) (fun v hv => hv.trans (base v hv).symm) _ x
  intro v hv ih
  have a := e (parentEdge hv)
  rw [← mem_edgeSet,← mem_edgeFinset,undEdges] at a
  obtain ⟨z,_,hz⟩ := mem_image.mp a
  rcases Sym2.eq_iff.mp hz with ⟨rfl,b⟩|⟨b,c⟩
  · exact b.symm
  exact (noTwo h hv (ih.trans (b ▸ c))).elim


abbrev Trees (V : Type) := {G : SimpleGraph V // G.IsTree}

lemma rootedCount {n : ℕ} (hc : Fintype.card V = n+1) :
    (forests V n).card = Nat.card (Trees V) * (n+1) := by
  choose p hp using fun z : Trees V × V => orient z.1.val z.1.property z.2
  rw [← hc,Nat.card_eq_fintype_card,← Fintype.card_prod,← card_univ]
  symm
  apply card_bij (fun z _ => p z)
  · intro z _
    rw [forests,mem_filter]
    refine ⟨mem_univ _,(hp z).1,?_⟩
    rw [← undCard (hp z).1,(hp z).2.2]
    have := z.1.property.card_edgeFinset
    omega
  · intro z _ w _ e
    apply Prod.ext
    · exact Subtype.ext (by rw [← (hp z).2.2,e,(hp w).2.2])
    · exact ((hp w).2.1 _).mp (by rw [← e]; exact ((hp z).2.1 _).mpr rfl)
  · intro f hf
    obtain ⟨h,c⟩ := (mem_filter.mp hf).2
    have card : (active f)ᶜ.card = 1 := by rw [card_compl,c,hc]; omega
    obtain ⟨o,ho⟩ := card_eq_one.mp card
    have fix (x) : f x = x ↔ x = o := by
      simpa [active] using (show x ∈ (active f)ᶜ ↔ x ∈ ({o} : Finset V) by rw [ho])
    let z : Trees V × V := (⟨underlying f,rooted h o fix⟩,o)
    exact ⟨z,mem_univ _,uniqueParent (hp z).1
      (fun x hx => (fix x).mpr (((hp z).2.1 _).mp hx)) (hp z).2.2.le⟩

/-- comb.graphs.cayley.proof-by-counting-twice. Mark the last arrow recursively,
then cancel all orders and the choice of root. -/
theorem cayley {n : ℕ} (hc : Fintype.card V = n+2) :
    Nat.card (Trees V) = (n+2)^n := by
  have count := rootedCount (n := n+1) hc
  have orders := sequences V (n+1) (by omega)
  rw [count,hc,show n+2-1 = n+1 by omega,Nat.descFactorial_self,pow_succ] at orders
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < n+2)
    (Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) orders)

/-- comb.graphs.cayley.proof-by-counting-twice. With one vertex there is one
empty arrow sequence and one possible root. -/
theorem singletonCount (hc : Fintype.card V = 1) : Nat.card (Trees V) = 1 := by
  have h := sequences V 0 (by omega)
  rw [rootedCount (n := 0) hc] at h
  simpa using h

end Arche.Lessons.Graphs.Pitman
