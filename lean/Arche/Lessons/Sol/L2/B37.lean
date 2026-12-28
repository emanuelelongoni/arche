import Mathlib

/-!
Worked solutions on Zorn's lemma and well-orderings (order cluster, batch B37).

In the whole file a chain is non-empty wherever a chain hypothesis asks for a bound, following the
convention of the lesson. The classification of subgroups of the small groups is done by a checked
table: each group is numbered, a subgroup is a bit mask, and a list of masks is verified to be closed
under adjoining one element, hence to contain every subgroup.
-/

namespace Arche.Lessons.Sol.L2.B37

/-! ### Finite groups given by a multiplication table -/

structure Model (G : Type) [Group G] where
  n : ℕ
  pos : 0 < n
  T : ℕ
  f : Fin n → G
  inj : Function.Injective f
  surj : Function.Surjective f
  mul_ok : ∀ i j : Fin n,
    f ⟨(T >>> (5 * (n * i.val + j.val))) % 32 % n, Nat.mod_lt _ pos⟩ = f i * f j

namespace Model

variable {G : Type} [Group G] (M : Model G)

def m (i j : Fin M.n) : Fin M.n :=
  ⟨(M.T >>> (5 * (M.n * i.val + j.val))) % 32 % M.n, Nat.mod_lt _ M.pos⟩

theorem f_m (i j : Fin M.n) : M.f (M.m i j) = M.f i * M.f j := M.mul_ok i j

def bits (K : ℕ) : List (Fin M.n) := (List.finRange M.n).filter (fun i => K.testBit i.val)

/-- The index of the identity, found by search. -/
def isOne (i : Fin M.n) : Bool := M.m i i == i

def start : ℕ := (List.finRange M.n).foldl (fun T i => if M.isOne i then T ||| 1 <<< i.val else T) 0

def pass (gs : List (Fin M.n)) (T : ℕ) : ℕ :=
  gs.foldl (fun T g => (List.finRange M.n).foldl
    (fun T i => if T.testBit i.val then T ||| 1 <<< (M.m i g).val else T) T) T

def gen (gs : List (Fin M.n)) : ℕ := Nat.iterate (M.pass gs) 12 M.start

def closed (K : ℕ) : Bool :=
  (List.finRange M.n).all (fun i => !M.isOne i || K.testBit i.val) &&
  (M.bits K).all (fun i => (M.bits K).all (fun j => K.testBit (M.m i j).val))

def check (S : List (ℕ × List (Fin M.n))) : Bool :=
  (S.map Prod.fst).contains M.start &&
  S.all (fun p => M.closed p.1 && p.2.all (fun g => p.1.testBit g.val) &&
    decide (p.1 < 2 ^ M.n) &&
    (List.finRange M.n).all (fun g =>
      let c := M.gen (g :: p.2)
      (p.1 &&& c == p.1) && c.testBit g.val && (S.map Prod.fst).contains c))

theorem isOne_iff (i : Fin M.n) : M.isOne i = true ↔ M.f i = 1 := by
  unfold isOne
  rw [beq_iff_eq]
  constructor
  · intro h
    have := M.f_m i i
    rw [h] at this
    exact mul_eq_left.mp this.symm
  · intro h
    apply M.inj
    rw [f_m, h, one_mul]

theorem testBit_set (T k i : ℕ) : (T ||| 1 <<< k).testBit i = (T.testBit i || decide (k = i)) := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem gen_le (H : Subgroup G) (gs : List (Fin M.n)) (hgs : ∀ g ∈ gs, M.f g ∈ H) :
    ∀ i : Fin M.n, (M.gen gs).testBit i.val = true → M.f i ∈ H := by
  let P : ℕ → Prop := fun T => ∀ i : Fin M.n, T.testBit i.val = true → M.f i ∈ H
  have add : ∀ T (k : Fin M.n), P T → M.f k ∈ H → P (T ||| 1 <<< k.val) := by
    intro T k hT hk i hi
    rw [testBit_set, Bool.or_eq_true] at hi
    rcases hi with hi | hi
    · exact hT i hi
    · rw [← Fin.ext (of_decide_eq_true hi)]; exact hk
  have hstart : P M.start := by
    unfold start
    refine List.foldlRecOn (motive := P) _ _ ?_ ?_
    · intro i hi; simp at hi
    · intro T hT k _
      split_ifs with h
      · exact add T k hT (by rw [(M.isOne_iff k).1 h]; exact H.one_mem)
      · exact hT
  have hpass : ∀ T, P T → P (M.pass gs T) := by
    intro T hT
    unfold pass
    refine List.foldlRecOn (motive := P) _ _ hT ?_
    intro T hT g hg
    refine List.foldlRecOn (motive := P) _ _ hT ?_
    intro T hT i _
    split_ifs with h
    · exact add T _ hT (by rw [f_m]; exact H.mul_mem (hT i h) (hgs g hg))
    · exact hT
  have hiter : ∀ k T, P T → P (Nat.iterate (M.pass gs) k T) := by
    intro k
    induction k with
    | zero => intro T hT; exact hT
    | succ k ih => intro T hT; exact ih _ (hpass T hT)
  exact hiter 12 _ hstart

def ofMask [Finite G] (K : ℕ) (hK : M.closed K = true) : Subgroup G := by
  unfold closed at hK
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hK
  have one : ∃ i : Fin M.n, K.testBit i.val = true ∧ M.f i = 1 := by
    obtain ⟨i, hi⟩ := M.surj 1
    refine ⟨i, ?_, hi⟩
    have := hK.1 i (List.mem_finRange i)
    rw [(M.isOne_iff i).2 hi] at this
    simpa using this
  have mul : ∀ a b : G, (∃ i : Fin M.n, K.testBit i.val = true ∧ M.f i = a) →
      (∃ i : Fin M.n, K.testBit i.val = true ∧ M.f i = b) →
      ∃ i : Fin M.n, K.testBit i.val = true ∧ M.f i = a * b := by
    rintro _ _ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
    have h := hK.2 i (by simpa [bits] using hi)
    rw [List.all_eq_true] at h
    exact ⟨M.m i j, h j (by simpa [bits] using hj), M.f_m i j⟩
  let N : Submonoid G :=
    { carrier := {x | ∃ i : Fin M.n, K.testBit i.val = true ∧ M.f i = x}
      one_mem' := one
      mul_mem' := fun ha hb => mul _ _ ha hb }
  exact
    { N with
      inv_mem' := by
        intro x hx
        have hx' : x ∈ N := hx
        have : x⁻¹ = x ^ (orderOf x - 1) := by
          apply inv_eq_of_mul_eq_one_right
          rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
        show x⁻¹ ∈ N
        rw [this]
        exact N.pow_mem hx' _ }

theorem mem_ofMask [Finite G] (K : ℕ) (hK : M.closed K = true) (x : G) :
    x ∈ M.ofMask K hK ↔ ∃ i : Fin M.n, K.testBit i.val = true ∧ M.f i = x := Iff.rfl

/-- Every subgroup has its mask in a checked list. -/
theorem exists_mask (S : List (ℕ × List (Fin M.n))) (hS : M.check S = true) (H : Subgroup G) :
    ∃ p ∈ S, ∀ i : Fin M.n, p.1.testBit i.val = true ↔ M.f i ∈ H := by
  classical
  unfold check at hS
  rw [Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨hstart, hall⟩ := hS
  let A := S.toFinset.filter (fun p => ∀ i : Fin M.n, p.1.testBit i.val = true → M.f i ∈ H)
  have hA : A.Nonempty := by
    rw [List.contains_iff_mem, List.mem_map] at hstart
    obtain ⟨p, hp, h⟩ := hstart
    refine ⟨p, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hp, fun i hi => ?_⟩⟩
    rw [h] at hi
    have : M.gen [] = M.start := by
      have h0 : M.pass [] = id := by funext T; rfl
      unfold gen; rw [h0, Function.iterate_id]; rfl
    exact M.gen_le H [] (by simp) i (this ▸ hi)
  obtain ⟨p, hp, hmax⟩ := A.exists_max_image (fun p => (M.bits p.1).toFinset.card) hA
  rw [Finset.mem_filter, List.mem_toFinset] at hp
  obtain ⟨hpS, hpH⟩ := hp
  refine ⟨p, hpS, fun i => ⟨hpH i, fun hi => ?_⟩⟩
  by_contra hni
  have h := hall p hpS
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨_, hgens⟩, _⟩, hstep⟩ := h
  have h := hstep i (List.mem_finRange i)
  rw [beq_iff_eq, List.contains_iff_mem, List.mem_map] at h
  obtain ⟨⟨hsub, hig⟩, q, hq, hqc⟩ := h
  have hqH : ∀ j : Fin M.n, q.1.testBit j.val = true → M.f j ∈ H := by
    rw [hqc]
    refine M.gen_le H _ ?_
    intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact hi
    · exact hpH g (hgens g hg)
  have hqA : q ∈ A := Finset.mem_filter.2 ⟨List.mem_toFinset.2 hq, hqH⟩
  have hle := hmax q hqA
  have hlt : (M.bits p.1).toFinset ⊂ (M.bits q.1).toFinset := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, ?_, ?_⟩
      · simp [bits, hqc, hig]
      · simpa [bits] using hni
    · intro j hj
      simp only [bits, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and] at hj ⊢
      rw [← hsub, Nat.testBit_and, Bool.and_eq_true] at hj
      rw [hqc]; exact hj.2
  exact absurd (Finset.card_lt_card hlt) (not_lt.2 hle)

theorem info (S : List (ℕ × List (Fin M.n))) (hS : M.check S = true) (p) (hp : p ∈ S) :
    M.closed p.1 = true ∧ p.1 < 2 ^ M.n := by
  unfold check at hS
  rw [Bool.and_eq_true, List.all_eq_true] at hS
  have h := hS.2 p hp
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1, of_decide_eq_true h.1.2⟩

theorem card_eq (H : Subgroup G) (K : ℕ) (h : ∀ i : Fin M.n, K.testBit i.val = true ↔ M.f i ∈ H) :
    Nat.card H = (M.bits K).length := by
  have hnd : (M.bits K).Nodup := (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup hnd, ← Nat.card_eq_finsetCard]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun i : (M.bits K).toFinset => (⟨M.f i.1, (h i.1).1 (by
      have := i.2
      simpa [bits] using this)⟩ : H)) ⟨?_, ?_⟩)).symm
  · intro a b hab
    exact Subtype.ext (M.inj (Subtype.ext_iff.1 hab))
  · intro ⟨x, hx⟩
    obtain ⟨i, rfl⟩ := M.surj x
    exact ⟨⟨i, by simpa [bits] using (h i).2 hx⟩, rfl⟩

theorem sub_eq (H K : Subgroup G) (h : ∀ i, M.f i ∈ H ↔ M.f i ∈ K) : H = K := by
  ext x
  obtain ⟨i, rfl⟩ := M.surj x
  exact h i

/-- The mask of a list of generators is the subgroup they generate. -/
def good (gs : List (Fin M.n)) : Bool :=
  M.closed (M.gen gs) && gs.all (fun g => (M.gen gs).testBit g.val) && decide (M.gen gs < 2 ^ M.n)

theorem mem_gen [Finite G] (gs : List (Fin M.n)) (h : M.good gs = true) (i : Fin M.n) :
    (M.gen gs).testBit i.val = true ↔ M.f i ∈ Subgroup.closure {x | ∃ g ∈ gs, M.f g = x} := by
  unfold good at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hc, hg⟩, _⟩ := h
  constructor
  · exact M.gen_le (Subgroup.closure {x | ∃ g ∈ gs, M.f g = x}) gs (fun g hg => Subgroup.subset_closure ⟨g, hg, rfl⟩) i
  · intro hi
    have : Subgroup.closure {x | ∃ g ∈ gs, M.f g = x} ≤ M.ofMask _ hc := by
      rw [Subgroup.closure_le]
      rintro _ ⟨g, hgs, rfl⟩
      exact ⟨g, hg g hgs, rfl⟩
    obtain ⟨j, hj, e⟩ := this hi
    rwa [M.inj e] at hj

theorem eq_closure [Finite G] (N : Subgroup G) [DecidablePred (· ∈ N)] (gs : List (Fin M.n))
    (h : M.good gs = true)
    (h' : (List.finRange M.n).all (fun i => (M.gen gs).testBit i.val == decide (M.f i ∈ N)) = true) :
    N = Subgroup.closure {x | ∃ g ∈ gs, M.f g = x} := by
  refine M.sub_eq _ _ (fun i => ?_)
  rw [← M.mem_gen gs h i]
  rw [List.all_eq_true] at h'
  have := h' i (List.mem_finRange i)
  rw [beq_iff_eq] at this
  rw [this, decide_eq_true_iff]

def full : ℕ := 2 ^ M.n - 1

def coatomCheck (S : List (ℕ × List (Fin M.n))) (L : List (List (Fin M.n))) : Bool :=
  L.all M.good &&
  L.all (fun gs => (S.map Prod.fst).contains (M.gen gs)) &&
  S.all (fun p => (L.map M.gen).contains p.1 ==
    (!(p.1 == M.full) && S.all (fun q => !(p.1 &&& q.1 == p.1) || q.1 == p.1 || q.1 == M.full)))

theorem testBit_full (i : Fin M.n) : M.full.testBit i.val = true := by
  unfold full
  rw [Nat.testBit_two_pow_sub_one]
  simp

theorem mask_ext (a b : ℕ) (ha : a < 2 ^ M.n) (hb : b < 2 ^ M.n)
    (h : ∀ i : Fin M.n, a.testBit i.val = b.testBit i.val) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < M.n
  · exact h ⟨k, hk⟩
  · have : 2 ^ M.n ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hk)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha this),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb this)]

theorem coatom_iff [Finite G] (S : List (ℕ × List (Fin M.n))) (hS : M.check S = true)
    (L : List (List (Fin M.n))) (hL : M.coatomCheck S L = true) (H : Subgroup G) :
    IsCoatom H ↔ ∃ gs ∈ L, H = Subgroup.closure {x | ∃ g ∈ gs, M.f g = x} := by
  unfold coatomCheck at hL
  simp only [Bool.and_eq_true] at hL
  obtain ⟨⟨hgood, _⟩, hmax⟩ := hL
  rw [List.all_eq_true] at hgood hmax
  obtain ⟨p, hp, hpH⟩ := M.exists_mask S hS H
  have hplt := (M.info S hS p hp).2
  have hfull : M.full < 2 ^ M.n := by
    unfold full; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
  have top_iff : ∀ (K : Subgroup G) (a : ℕ), a < 2 ^ M.n →
      (∀ i : Fin M.n, a.testBit i.val = true ↔ M.f i ∈ K) → (a = M.full ↔ K = ⊤) := by
    intro K a ha hK
    constructor
    · intro e
      refine M.sub_eq _ _ (fun i => ?_)
      simp only [Subgroup.mem_top, iff_true]
      exact (hK i).1 (e ▸ M.testBit_full i)
    · intro e
      refine M.mask_ext _ _ ha hfull (fun i => ?_)
      rw [M.testBit_full, (hK i).2 (e ▸ Subgroup.mem_top _)]
  have le_iff : ∀ (K K' : Subgroup G) (a b : ℕ), a < 2 ^ M.n →
      (∀ i : Fin M.n, a.testBit i.val = true ↔ M.f i ∈ K) →
      (∀ i : Fin M.n, b.testBit i.val = true ↔ M.f i ∈ K') → (a &&& b = a ↔ K ≤ K') := by
    intro K K' a b ha hK hK'
    constructor
    · intro e x hx
      obtain ⟨i, rfl⟩ := M.surj x
      have := (hK i).2 hx
      rw [← e, Nat.testBit_and, Bool.and_eq_true] at this
      exact (hK' i).1 this.2
    · intro h
      refine M.mask_ext _ _ (lt_of_le_of_lt Nat.and_le_left ha) ha (fun i => ?_)
      rw [Nat.testBit_and]
      cases hai : a.testBit i.val
      · rfl
      · rw [(hK' i).2 (h ((hK i).1 hai))]; rfl
  have key : (L.map M.gen).contains p.1 = true ↔ IsCoatom H := by
    have h := hmax p hp
    rw [beq_iff_eq] at h
    rw [h, Bool.and_eq_true, List.all_eq_true]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun e => ?_, fun K hK => ?_⟩
      · rw [(top_iff H p.1 hplt hpH).2 e] at h1
        simp at h1
      · obtain ⟨q, hq, hqK⟩ := M.exists_mask S hS K
        have hqlt := (M.info S hS q hq).2
        have := h2 q hq
        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at this
        rcases this with (h | h) | h
        · exact absurd ((le_iff H K p.1 q.1 hplt hpH hqK).2 hK.le) h
        · rw [h] at hqK
          exact absurd (M.sub_eq H K (fun i => (hpH i).symm.trans (hqK i))) hK.ne
        · exact (top_iff K q.1 hqlt hqK).1 h
    · intro hH
      refine ⟨?_, fun q hq => ?_⟩
      · have : p.1 ≠ M.full := fun e => hH.1 ((top_iff H p.1 hplt hpH).1 e)
        simpa using this
      · obtain ⟨_, hcl⟩ := M.info S hS q hq
        have hc := (M.info S hS q hq).1
        let K := M.ofMask q.1 hc
        have hqK : ∀ i : Fin M.n, q.1.testBit i.val = true ↔ M.f i ∈ K := by
          intro i
          constructor
          · intro h; exact ⟨i, h, rfl⟩
          · rintro ⟨j, hj, e⟩; rwa [M.inj e] at hj
        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq]
        by_cases hsub : p.1 &&& q.1 = p.1
        · have hle := (le_iff H K p.1 q.1 hplt hpH hqK).1 hsub
          rcases hle.eq_or_lt with e | lt
          · refine Or.inl (Or.inr ?_)
            refine M.mask_ext _ _ hcl hplt (fun i => ?_)
            rw [Bool.eq_iff_iff, hqK, hpH, e]
          · exact Or.inr ((top_iff K q.1 hcl hqK).2 (hH.2 K lt))
        · exact Or.inl (Or.inl hsub)
  rw [← key, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨gs, hgs, e⟩
    refine ⟨gs, hgs, M.sub_eq _ _ (fun i => ?_)⟩
    rw [← hpH i, ← e, M.mem_gen gs (hgood gs hgs)]
  · rintro ⟨gs, hgs, rfl⟩
    refine ⟨gs, hgs, M.mask_ext _ _ ?_ hplt (fun i => ?_)⟩
    · have := hgood gs hgs
      unfold good at this
      simp only [Bool.and_eq_true] at this
      exact of_decide_eq_true this.2
    · rw [Bool.eq_iff_iff, M.mem_gen gs (hgood gs hgs), hpH]

def normalMask (K : ℕ) : Bool :=
  (List.finRange M.n).all (fun g => (M.bits K).all (fun i =>
    (M.bits K).any (fun j => M.m j g == M.m g i)))

theorem normal_iff [Finite G] (gs : List (Fin M.n)) (h : M.good gs = true) :
    (Subgroup.closure {x | ∃ g ∈ gs, M.f g = x}).Normal ↔ M.normalMask (M.gen gs) = true := by
  set H := Subgroup.closure {x | ∃ g ∈ gs, M.f g = x} with hH
  have mem : ∀ i, (M.gen gs).testBit i.val = true ↔ M.f i ∈ H := M.mem_gen gs h
  unfold normalMask
  simp only [List.all_eq_true, List.any_eq_true, List.mem_finRange, true_implies, beq_iff_eq,
    bits, List.mem_filter, true_and]
  constructor
  · intro hn g i hi
    obtain ⟨j, hj⟩ := M.surj (M.f g * M.f i * (M.f g)⁻¹)
    refine ⟨j, (mem j).2 (hj ▸ hn.conj_mem _ ((mem i).1 hi) _), M.inj ?_⟩
    rw [M.f_m, M.f_m, hj, inv_mul_cancel_right]
  · intro hn
    refine ⟨fun x hx y => ?_⟩
    obtain ⟨i, rfl⟩ := M.surj x
    obtain ⟨g, rfl⟩ := M.surj y
    obtain ⟨j, hj, e⟩ := hn g i ((mem i).2 hx)
    have := congrArg M.f e
    rw [M.f_m, M.f_m] at this
    rw [← this, mul_inv_cancel_right]
    exact (mem j).1 hj

theorem card_closure [Finite G] (gs : List (Fin M.n)) (h : M.good gs = true) :
    Nat.card (Subgroup.closure {x | ∃ g ∈ gs, M.f g = x}) = (M.bits (M.gen gs)).length :=
  M.card_eq _ _ (M.mem_gen gs h)

/-- Every subgroup of order `k` lies in one of the listed subgroups. -/
theorem le_of_card [Finite G] (S : List (ℕ × List (Fin M.n))) (hS : M.check S = true)
    (k : ℕ) (L : List (List (Fin M.n)))
    (h : (L.all M.good && S.all (fun p => !((M.bits p.1).length == k) ||
      L.any (fun gs => p.1 &&& M.gen gs == p.1))) = true)
    (H : Subgroup G) (hk : Nat.card H = k) :
    ∃ gs ∈ L, H ≤ Subgroup.closure {x | ∃ g ∈ gs, M.f g = x} := by
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨p, hp, hpH⟩ := M.exists_mask S hS H
  have := h.2 p hp
  rw [← M.card_eq H p.1 hpH, hk, beq_self_eq_true, Bool.not_true, Bool.false_or,
    List.any_eq_true] at this
  obtain ⟨gs, hgs, e⟩ := this
  refine ⟨gs, hgs, fun x hx => ?_⟩
  obtain ⟨i, rfl⟩ := M.surj x
  have hi := (hpH i).2 hx
  rw [beq_iff_eq] at e
  rw [← e, Nat.testBit_and, Bool.and_eq_true] at hi
  exact (M.mem_gen gs (h.1 gs hgs) i).1 hi.2

/-- No subgroup has order `k` when no listed mask has `k` elements. -/
theorem card_ne (S : List (ℕ × List (Fin M.n))) (hS : M.check S = true) (k : ℕ)
    (h : S.all (fun p => !((M.bits p.1).length == k)) = true) (H : Subgroup G) :
    Nat.card H ≠ k := by
  intro hk
  obtain ⟨p, hp, hpH⟩ := M.exists_mask S hS H
  rw [List.all_eq_true] at h
  have := h p hp
  rw [← M.card_eq H p.1 hpH, hk, beq_self_eq_true] at this
  exact Bool.noConfusion this

theorem nodup_closures [Finite G] (L : List (List (Fin M.n))) (h : L.all M.good = true)
    (hn : (L.map M.gen).Nodup) :
    (L.map (fun gs => Subgroup.closure {x | ∃ g ∈ gs, M.f g = x})).Nodup := by
  rw [List.all_eq_true] at h
  refine List.Nodup.map_on (fun a ha b hb e => ?_) (List.Nodup.of_map _ hn)
  refine List.inj_on_of_nodup_map hn ha hb (M.mask_ext _ _ ?_ ?_ (fun i => ?_))
  · have := h a ha
    unfold good at this
    simp only [Bool.and_eq_true] at this
    exact of_decide_eq_true this.2
  · have := h b hb
    unfold good at this
    simp only [Bool.and_eq_true] at this
    exact of_decide_eq_true this.2
  · rw [Bool.eq_iff_iff, M.mem_gen a (h a ha), M.mem_gen b (h b hb), e]

theorem img1 (a : Fin M.n) : {x | ∃ g ∈ [a], M.f g = x} = {M.f a} := by
  ext x; simp [eq_comm]

theorem img2 (a b : Fin M.n) : {x | ∃ g ∈ [a, b], M.f g = x} = {M.f a, M.f b} := by
  ext x; simp [eq_comm]

end Model

/-! ### The six groups -/

instance (n : ℕ) : DecidablePred (· ∈ alternatingGroup (Fin n)) := fun _ =>
  decidable_of_iff _ Equiv.Perm.mem_alternatingGroup.symm
def c12f : Fin 12 → Multiplicative (ZMod 12) := fun i => Multiplicative.ofAdd (show ZMod 12 from i)
def c12T : ℕ := 0x52507314831040b4a0e6290620816a41cc520c4102d49398a4188205a928314831040b52507290620816a4a0e620c4102d4941cc5188205a928398a41040b52507314830816a4a0e62906202d4941cc520c415a928398a418820
def c12S : List (ℕ × List (Fin 12)) :=
  [(1, []), (4095, [1]), (1365, [2]), (585, [3]), (273, [4]), (65, [6])]

@[reducible] def c12 : Model (Multiplicative (ZMod 12)) where
  n := 12
  pos := by decide
  T := c12T
  f := c12f
  inj := by decide +kernel
  surj := by
    have h : Function.Bijective c12f :=
      (Fintype.bijective_iff_injective_and_card _).2 ⟨by decide +kernel, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_fin]
        rw [Nat.card_eq_fintype_card]; decide⟩
    exact h.2
  mul_ok := by decide +kernel

theorem c12_ok : c12.check c12S = true := by decide +kernel

def s3f : Fin 6 → Equiv.Perm (Fin 3) :=
  ![⟨![0, 1, 2], ![0, 1, 2], by decide, by decide⟩,
    ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩,
    ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩,
    ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩,
    ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩,
    ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩]
def s3T : ℕ := 0x44321443004a40808510c8508062188a4004a418820
def s3S : List (ℕ × List (Fin 6)) :=
  [(1, []), (3, [1]), (5, [2]), (25, [3]), (33, [5]), (63, [1, 2])]

@[reducible] def s3 : Model (Equiv.Perm (Fin 3)) where
  n := 6
  pos := by decide
  T := s3T
  f := s3f
  inj := by decide +kernel
  surj := by
    have h : Function.Bijective s3f :=
      (Fintype.bijective_iff_injective_and_card _).2 ⟨by decide +kernel, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_fin]
        rw [Nat.card_eq_fintype_card]; decide⟩
    exact h.2
  mul_ok := by decide +kernel

theorem s3_ok : s3.check s3S = true := by decide +kernel

def s4f : Fin 24 → Equiv.Perm (Fin 4) :=
  ![⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩,
    ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩,
    ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩,
    ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩,
    ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩,
    ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩,
    ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩,
    ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩,
    ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩,
    ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩,
    ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩,
    ⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩,
    ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩,
    ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩,
    ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩,
    ⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide⟩,
    ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩,
    ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩,
    ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩,
    ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩,
    ⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩,
    ⟨![3, 1, 2, 0], ![3, 1, 2, 0], by decide, by decide⟩,
    ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩,
    ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩]
def s4T : ℕ := 0x443214c74254b635cf84653a56d731d0952c0110c8573d8d8c29594ef610c012918d73e1131d0952e72b5e95635cf84443004a4424c75aad79cab4424c75a9cf6363000443216b4bda5373d8d8c10931d6a10c01292f6ad2720808510ce652d0994e95b5d8d73e113994b4242021443a5653bd9cf636302142018a53a56d73994b425ac845cf94e95b5c850806252ce64a2116b1ee52ce64a29594ef60808510dee8c18da5653bd94b399282142018a307b9ac188a4005ac845cf9cad7a54c74254b6b21173c6229001b5e72ad10931d6a2906208272b5e956b21173ce652d099cad7a54a418820845ac7b94b39928845ac7bad79cab4188a4005285a8c7b5e72ad2116b1ee290620816a4a0e64a16a31dee8c18dad2f694c0110c857ba30635285a8c7bdab49c843004a45a92839ab4bda537ba306342021443ad2f694d6a4a0e68c1ee6b085080628c1ee6b2f6ad2724a16a31c6229001bdab49ca307b9ac5a928398a418820
def s4S : List (ℕ × List (Fin 24)) :=
  [(1, []), (3, [1]), (5, [2]), (25, [3]), (33, [5]), (65, [6]), (129, [7]), (4353, [8]), (328193, [9]), (8397825, [10]), (526337, [11]), (16385, [14]), (1081345, [15]), (65537, [16]), (4325505, [17]), (2097153, [21]), (8388609, [23]), (63, [1, 2]), (195, [1, 6]), (16777215, [1, 8]), (3194883, [1, 14]), (12779715, [1, 16]), (20805, [2, 6]), (10560645, [2, 7]), (10485765, [2, 21]), (10066329, [3, 7]), (2623585, [5, 6]), (8733345, [5, 7]), (81953, [5, 14]), (8454273, [7, 16])]

@[reducible] def s4 : Model (Equiv.Perm (Fin 4)) where
  n := 24
  pos := by decide
  T := s4T
  f := s4f
  inj := by decide +kernel
  surj := by
    have h : Function.Bijective s4f :=
      (Fintype.bijective_iff_injective_and_card _).2 ⟨by decide +kernel, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_fin]
        rw [Nat.card_eq_fintype_card]; decide⟩
    exact h.2
  mul_ok := by decide +kernel

theorem s4_ok : s4.check s4S = true := by decide +kernel

def a4f : Fin 12 → alternatingGroup (Fin 4) :=
  ![⟨s4f 0, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨s4f 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨s4f 4, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨s4f 7, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨s4f 8, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨s4f 11, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨s4f 12, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨s4f 15, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨s4f 16, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨s4f 19, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨s4f 20, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨s4f 23, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩]
def a4T : ℕ := 0x443214c74254b31d01008832ad2a20ca73200112969194801054959cc81002952c652190752565190400a0e60880641d2b50c854ad420810639464418eb4a822010a33a0c428d6a484022906a5a4e8300415a928398a418820
def a4S : List (ℕ × List (Fin 12)) :=
  [(1, []), (7, [1]), (9, [3]), (81, [4]), (545, [5]), (1153, [7]), (257, [8]), (2049, [11]), (4095, [1, 3]), (2313, [3, 8])]

@[reducible] def a4 : Model (alternatingGroup (Fin 4)) where
  n := 12
  pos := by decide
  T := a4T
  f := a4f
  inj := by decide +kernel
  surj := by
    have h : Function.Bijective a4f :=
      (Fintype.bijective_iff_injective_and_card _).2 ⟨by decide +kernel, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_fin]
        rw [Nat.card_eq_fintype_card]; decide⟩
    exact h.2
  mul_ok := by decide +kernel

theorem a4_ok : a4.check a4S = true := by decide +kernel

def q8f : Fin 8 → QuaternionGroup 2 :=
  ![.a 0, .a 1, .a 2, .a 3, .xa 0, .xa 1, .xa 2, .xa 3]
def q8T : ℕ := 0x104033148718820290e600c4121cc508062398a421cc510403290e6080623148700c41398a418820
def q8S : List (ℕ × List (Fin 8)) :=
  [(1, []), (15, [1]), (5, [2]), (85, [4]), (165, [5]), (255, [1, 4])]

@[reducible] def q8 : Model (QuaternionGroup 2) where
  n := 8
  pos := by decide
  T := q8T
  f := q8f
  inj := by decide +kernel
  surj := by
    have h : Function.Bijective q8f :=
      (Fintype.bijective_iff_injective_and_card _).2 ⟨by decide +kernel, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_fin]
        rw [Nat.card_eq_fintype_card]; decide⟩
    exact h.2
  mul_ok := by decide +kernel

theorem q8_ok : q8.check q8S = true := by decide +kernel

def d4f : Fin 8 → DihedralGroup 4 :=
  ![.r 0, .r 1, .r 2, .r 3, .sr 0, .sr 1, .sr 2, .sr 3]
def d4T : ℕ := 0xc413148708062290e61040321cc518820398a421cc510403290e6080623148700c41398a418820
def d4S : List (ℕ × List (Fin 8)) :=
  [(1, []), (15, [1]), (5, [2]), (17, [4]), (33, [5]), (65, [6]), (129, [7]), (255, [1, 4]), (85, [2, 4]), (165, [2, 5])]

@[reducible] def d4 : Model (DihedralGroup 4) where
  n := 8
  pos := by decide
  T := d4T
  f := d4f
  inj := by decide +kernel
  surj := by
    have h : Function.Bijective d4f :=
      (Fintype.bijective_iff_injective_and_card _).2 ⟨by decide +kernel, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_fin]
        rw [Nat.card_eq_fintype_card]; decide⟩
    exact h.2
  mul_ok := by decide +kernel

theorem d4_ok : d4.check d4S = true := by decide +kernel


/-- x.grp.order.zorn.01.solution, the group C12 written as Multiplicative (ZMod 12); a is ofAdd 1. -/
theorem maximal_c12 :
    (∀ H : Subgroup (Multiplicative (ZMod 12)), IsCoatom H ↔
      H = Subgroup.closure {Multiplicative.ofAdd (2 : ZMod 12)} ∨ H = Subgroup.closure {Multiplicative.ofAdd (3 : ZMod 12)})
    ∧ Nat.card (Subgroup.closure {Multiplicative.ofAdd (2 : ZMod 12)} : Subgroup (Multiplicative (ZMod 12))) = 6
    ∧ (Subgroup.closure {Multiplicative.ofAdd (2 : ZMod 12)} : Subgroup (Multiplicative (ZMod 12))).Normal
    ∧ Nat.card (Subgroup.closure {Multiplicative.ofAdd (3 : ZMod 12)} : Subgroup (Multiplicative (ZMod 12))) = 4
    ∧ (Subgroup.closure {Multiplicative.ofAdd (3 : ZMod 12)} : Subgroup (Multiplicative (ZMod 12))).Normal := by
  have e0 : (Subgroup.closure {Multiplicative.ofAdd (2 : ZMod 12)} : Subgroup (Multiplicative (ZMod 12))) = Subgroup.closure {x | ∃ g ∈ ([2] : List (Fin 12)), c12.f g = x} := by
    rw [c12.img1]; rfl
  have e1 : (Subgroup.closure {Multiplicative.ofAdd (3 : ZMod 12)} : Subgroup (Multiplicative (ZMod 12))) = Subgroup.closure {x | ∃ g ∈ ([3] : List (Fin 12)), c12.f g = x} := by
    rw [c12.img1]; rfl
  refine ⟨fun H => ?_, ?_, ?_, ?_, ?_⟩
  · rw [c12.coatom_iff c12S c12_ok [[2], [3]] (by decide +kernel)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at e0 e1 ⊢
    rw [e0, e1]
  · rw [e0, c12.card_closure [2] (by decide +kernel)]; decide +kernel
  · rw [e0, c12.normal_iff [2] (by decide +kernel)]; decide +kernel
  · rw [e1, c12.card_closure [3] (by decide +kernel)]; decide +kernel
  · rw [e1, c12.normal_iff [3] (by decide +kernel)]; decide +kernel

/-- x.grp.order.zorn.01.solution, the group S3. -/
theorem maximal_s3 :
    (∀ H : Subgroup (Equiv.Perm (Fin 3)), IsCoatom H ↔
      H = alternatingGroup (Fin 3) ∨ H = Subgroup.closure {Equiv.swap (0 : Fin 3) 1} ∨ H = Subgroup.closure {Equiv.swap (0 : Fin 3) 2} ∨ H = Subgroup.closure {Equiv.swap (1 : Fin 3) 2})
    ∧ Nat.card (alternatingGroup (Fin 3) : Subgroup (Equiv.Perm (Fin 3))) = 3
    ∧ (alternatingGroup (Fin 3) : Subgroup (Equiv.Perm (Fin 3))).Normal
    ∧ Nat.card (Subgroup.closure {Equiv.swap (0 : Fin 3) 1} : Subgroup (Equiv.Perm (Fin 3))) = 2
    ∧ ¬ (Subgroup.closure {Equiv.swap (0 : Fin 3) 1} : Subgroup (Equiv.Perm (Fin 3))).Normal
    ∧ Nat.card (Subgroup.closure {Equiv.swap (0 : Fin 3) 2} : Subgroup (Equiv.Perm (Fin 3))) = 2
    ∧ ¬ (Subgroup.closure {Equiv.swap (0 : Fin 3) 2} : Subgroup (Equiv.Perm (Fin 3))).Normal
    ∧ Nat.card (Subgroup.closure {Equiv.swap (1 : Fin 3) 2} : Subgroup (Equiv.Perm (Fin 3))) = 2
    ∧ ¬ (Subgroup.closure {Equiv.swap (1 : Fin 3) 2} : Subgroup (Equiv.Perm (Fin 3))).Normal := by
  have e0 : (alternatingGroup (Fin 3) : Subgroup (Equiv.Perm (Fin 3))) = Subgroup.closure {x | ∃ g ∈ ([3] : List (Fin 6)), s3.f g = x} :=
    s3.eq_closure _ _ (by decide +kernel) (by decide +kernel)
  have e1 : (Subgroup.closure {Equiv.swap (0 : Fin 3) 1} : Subgroup (Equiv.Perm (Fin 3))) = Subgroup.closure {x | ∃ g ∈ ([2] : List (Fin 6)), s3.f g = x} := by
    rw [s3.img1] ; congr 2; decide +kernel
  have e2 : (Subgroup.closure {Equiv.swap (0 : Fin 3) 2} : Subgroup (Equiv.Perm (Fin 3))) = Subgroup.closure {x | ∃ g ∈ ([5] : List (Fin 6)), s3.f g = x} := by
    rw [s3.img1] ; congr 2; decide +kernel
  have e3 : (Subgroup.closure {Equiv.swap (1 : Fin 3) 2} : Subgroup (Equiv.Perm (Fin 3))) = Subgroup.closure {x | ∃ g ∈ ([1] : List (Fin 6)), s3.f g = x} := by
    rw [s3.img1] ; congr 2; decide +kernel
  refine ⟨fun H => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s3.coatom_iff s3S s3_ok [[3], [2], [5], [1]] (by decide +kernel)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at e0 e1 e2 e3 ⊢
    rw [e0, e1, e2, e3]
  · rw [e0, s3.card_closure [3] (by decide +kernel)]; decide +kernel
  · rw [e0, s3.normal_iff [3] (by decide +kernel)]; decide +kernel
  · rw [e1, s3.card_closure [2] (by decide +kernel)]; decide +kernel
  · rw [e1, s3.normal_iff [2] (by decide +kernel)]; decide +kernel
  · rw [e2, s3.card_closure [5] (by decide +kernel)]; decide +kernel
  · rw [e2, s3.normal_iff [5] (by decide +kernel)]; decide +kernel
  · rw [e3, s3.card_closure [1] (by decide +kernel)]; decide +kernel
  · rw [e3, s3.normal_iff [1] (by decide +kernel)]; decide +kernel

/-- x.grp.order.zorn.01.solution, the group Q8; i, j, k are a 1, xa 0, xa 1. -/
theorem maximal_q8 :
    (∀ H : Subgroup (QuaternionGroup 2), IsCoatom H ↔
      H = Subgroup.closure {(QuaternionGroup.a 1 : QuaternionGroup 2)} ∨ H = Subgroup.closure {(QuaternionGroup.xa 0 : QuaternionGroup 2)} ∨ H = Subgroup.closure {(QuaternionGroup.xa 1 : QuaternionGroup 2)})
    ∧ Nat.card (Subgroup.closure {(QuaternionGroup.a 1 : QuaternionGroup 2)} : Subgroup (QuaternionGroup 2)) = 4
    ∧ (Subgroup.closure {(QuaternionGroup.a 1 : QuaternionGroup 2)} : Subgroup (QuaternionGroup 2)).Normal
    ∧ Nat.card (Subgroup.closure {(QuaternionGroup.xa 0 : QuaternionGroup 2)} : Subgroup (QuaternionGroup 2)) = 4
    ∧ (Subgroup.closure {(QuaternionGroup.xa 0 : QuaternionGroup 2)} : Subgroup (QuaternionGroup 2)).Normal
    ∧ Nat.card (Subgroup.closure {(QuaternionGroup.xa 1 : QuaternionGroup 2)} : Subgroup (QuaternionGroup 2)) = 4
    ∧ (Subgroup.closure {(QuaternionGroup.xa 1 : QuaternionGroup 2)} : Subgroup (QuaternionGroup 2)).Normal := by
  have e0 : (Subgroup.closure {(QuaternionGroup.a 1 : QuaternionGroup 2)} : Subgroup (QuaternionGroup 2)) = Subgroup.closure {x | ∃ g ∈ ([1] : List (Fin 8)), q8.f g = x} := by
    rw [q8.img1]; rfl
  have e1 : (Subgroup.closure {(QuaternionGroup.xa 0 : QuaternionGroup 2)} : Subgroup (QuaternionGroup 2)) = Subgroup.closure {x | ∃ g ∈ ([4] : List (Fin 8)), q8.f g = x} := by
    rw [q8.img1]; rfl
  have e2 : (Subgroup.closure {(QuaternionGroup.xa 1 : QuaternionGroup 2)} : Subgroup (QuaternionGroup 2)) = Subgroup.closure {x | ∃ g ∈ ([5] : List (Fin 8)), q8.f g = x} := by
    rw [q8.img1]; rfl
  refine ⟨fun H => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [q8.coatom_iff q8S q8_ok [[1], [4], [5]] (by decide +kernel)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at e0 e1 e2 ⊢
    rw [e0, e1, e2]
  · rw [e0, q8.card_closure [1] (by decide +kernel)]; decide +kernel
  · rw [e0, q8.normal_iff [1] (by decide +kernel)]; decide +kernel
  · rw [e1, q8.card_closure [4] (by decide +kernel)]; decide +kernel
  · rw [e1, q8.normal_iff [4] (by decide +kernel)]; decide +kernel
  · rw [e2, q8.card_closure [5] (by decide +kernel)]; decide +kernel
  · rw [e2, q8.normal_iff [5] (by decide +kernel)]; decide +kernel

/-- x.grp.order.zorn.01.solution, the dihedral group of order 8. -/
theorem maximal_d4 :
    (∀ H : Subgroup (DihedralGroup 4), IsCoatom H ↔
      H = Subgroup.closure {(DihedralGroup.r 1 : DihedralGroup 4)} ∨ H = Subgroup.closure {(DihedralGroup.r 2 : DihedralGroup 4), DihedralGroup.sr 0} ∨ H = Subgroup.closure {(DihedralGroup.r 2 : DihedralGroup 4), DihedralGroup.sr 1})
    ∧ Nat.card (Subgroup.closure {(DihedralGroup.r 1 : DihedralGroup 4)} : Subgroup (DihedralGroup 4)) = 4
    ∧ (Subgroup.closure {(DihedralGroup.r 1 : DihedralGroup 4)} : Subgroup (DihedralGroup 4)).Normal
    ∧ Nat.card (Subgroup.closure {(DihedralGroup.r 2 : DihedralGroup 4), DihedralGroup.sr 0} : Subgroup (DihedralGroup 4)) = 4
    ∧ (Subgroup.closure {(DihedralGroup.r 2 : DihedralGroup 4), DihedralGroup.sr 0} : Subgroup (DihedralGroup 4)).Normal
    ∧ Nat.card (Subgroup.closure {(DihedralGroup.r 2 : DihedralGroup 4), DihedralGroup.sr 1} : Subgroup (DihedralGroup 4)) = 4
    ∧ (Subgroup.closure {(DihedralGroup.r 2 : DihedralGroup 4), DihedralGroup.sr 1} : Subgroup (DihedralGroup 4)).Normal := by
  have e0 : (Subgroup.closure {(DihedralGroup.r 1 : DihedralGroup 4)} : Subgroup (DihedralGroup 4)) = Subgroup.closure {x | ∃ g ∈ ([1] : List (Fin 8)), d4.f g = x} := by
    rw [d4.img1]; rfl
  have e1 : (Subgroup.closure {(DihedralGroup.r 2 : DihedralGroup 4), DihedralGroup.sr 0} : Subgroup (DihedralGroup 4)) = Subgroup.closure {x | ∃ g ∈ ([2, 4] : List (Fin 8)), d4.f g = x} := by
    rw [d4.img2]; rfl
  have e2 : (Subgroup.closure {(DihedralGroup.r 2 : DihedralGroup 4), DihedralGroup.sr 1} : Subgroup (DihedralGroup 4)) = Subgroup.closure {x | ∃ g ∈ ([2, 5] : List (Fin 8)), d4.f g = x} := by
    rw [d4.img2]; rfl
  refine ⟨fun H => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [d4.coatom_iff d4S d4_ok [[1], [2, 4], [2, 5]] (by decide +kernel)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at e0 e1 e2 ⊢
    rw [e0, e1, e2]
  · rw [e0, d4.card_closure [1] (by decide +kernel)]; decide +kernel
  · rw [e0, d4.normal_iff [1] (by decide +kernel)]; decide +kernel
  · rw [e1, d4.card_closure [2, 4] (by decide +kernel)]; decide +kernel
  · rw [e1, d4.normal_iff [2, 4] (by decide +kernel)]; decide +kernel
  · rw [e2, d4.card_closure [2, 5] (by decide +kernel)]; decide +kernel
  · rw [e2, d4.normal_iff [2, 5] (by decide +kernel)]; decide +kernel

/-- x.grp.order.zorn.01.solution, the group A4: the Klein group and the four subgroups of order 3. The elements a4f 1, 4, 5, 7 are 3-cycles fixing 0, 3, 2, 1. -/
theorem maximal_a4 :
    (∀ H : Subgroup (alternatingGroup (Fin 4)), IsCoatom H ↔
      H = Subgroup.closure {a4f 3, a4f 8} ∨ H = Subgroup.closure {a4f 1} ∨ H = Subgroup.closure {a4f 4} ∨ H = Subgroup.closure {a4f 5} ∨ H = Subgroup.closure {a4f 7})
    ∧ Nat.card (Subgroup.closure {a4f 3, a4f 8} : Subgroup (alternatingGroup (Fin 4))) = 4
    ∧ (Subgroup.closure {a4f 3, a4f 8} : Subgroup (alternatingGroup (Fin 4))).Normal
    ∧ Nat.card (Subgroup.closure {a4f 1} : Subgroup (alternatingGroup (Fin 4))) = 3
    ∧ ¬ (Subgroup.closure {a4f 1} : Subgroup (alternatingGroup (Fin 4))).Normal
    ∧ Nat.card (Subgroup.closure {a4f 4} : Subgroup (alternatingGroup (Fin 4))) = 3
    ∧ ¬ (Subgroup.closure {a4f 4} : Subgroup (alternatingGroup (Fin 4))).Normal
    ∧ Nat.card (Subgroup.closure {a4f 5} : Subgroup (alternatingGroup (Fin 4))) = 3
    ∧ ¬ (Subgroup.closure {a4f 5} : Subgroup (alternatingGroup (Fin 4))).Normal
    ∧ Nat.card (Subgroup.closure {a4f 7} : Subgroup (alternatingGroup (Fin 4))) = 3
    ∧ ¬ (Subgroup.closure {a4f 7} : Subgroup (alternatingGroup (Fin 4))).Normal := by
  have e0 : (Subgroup.closure {a4f 3, a4f 8} : Subgroup (alternatingGroup (Fin 4))) = Subgroup.closure {x | ∃ g ∈ ([3, 8] : List (Fin 12)), a4.f g = x} := by
    rw [a4.img2]
  have e1 : (Subgroup.closure {a4f 1} : Subgroup (alternatingGroup (Fin 4))) = Subgroup.closure {x | ∃ g ∈ ([1] : List (Fin 12)), a4.f g = x} := by
    rw [a4.img1]
  have e2 : (Subgroup.closure {a4f 4} : Subgroup (alternatingGroup (Fin 4))) = Subgroup.closure {x | ∃ g ∈ ([4] : List (Fin 12)), a4.f g = x} := by
    rw [a4.img1]
  have e3 : (Subgroup.closure {a4f 5} : Subgroup (alternatingGroup (Fin 4))) = Subgroup.closure {x | ∃ g ∈ ([5] : List (Fin 12)), a4.f g = x} := by
    rw [a4.img1]
  have e4 : (Subgroup.closure {a4f 7} : Subgroup (alternatingGroup (Fin 4))) = Subgroup.closure {x | ∃ g ∈ ([7] : List (Fin 12)), a4.f g = x} := by
    rw [a4.img1]
  refine ⟨fun H => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a4.coatom_iff a4S a4_ok [[3, 8], [1], [4], [5], [7]] (by decide +kernel)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at e0 e1 e2 e3 e4 ⊢
    rw [e0, e1, e2, e3, e4]
  · rw [e0, a4.card_closure [3, 8] (by decide +kernel)]; decide +kernel
  · rw [e0, a4.normal_iff [3, 8] (by decide +kernel)]; decide +kernel
  · rw [e1, a4.card_closure [1] (by decide +kernel)]; decide +kernel
  · rw [e1, a4.normal_iff [1] (by decide +kernel)]; decide +kernel
  · rw [e2, a4.card_closure [4] (by decide +kernel)]; decide +kernel
  · rw [e2, a4.normal_iff [4] (by decide +kernel)]; decide +kernel
  · rw [e3, a4.card_closure [5] (by decide +kernel)]; decide +kernel
  · rw [e3, a4.normal_iff [5] (by decide +kernel)]; decide +kernel
  · rw [e4, a4.card_closure [7] (by decide +kernel)]; decide +kernel
  · rw [e4, a4.normal_iff [7] (by decide +kernel)]; decide +kernel

/-- x.grp.order.zorn.01.solution, the group S4: A4, three subgroups of order 8 and four point stabilisers. -/
theorem maximal_s4 :
    (∀ H : Subgroup (Equiv.Perm (Fin 4)), IsCoatom H ↔
      H = alternatingGroup (Fin 4) ∨ H = Subgroup.closure {s4f 9, s4f 14} ∨ H = Subgroup.closure {s4f 17, s4f 6} ∨ H = Subgroup.closure {s4f 10, s4f 21} ∨ H = MulAction.stabilizer (Equiv.Perm (Fin 4)) (0 : Fin 4) ∨ H = MulAction.stabilizer (Equiv.Perm (Fin 4)) (1 : Fin 4) ∨ H = MulAction.stabilizer (Equiv.Perm (Fin 4)) (2 : Fin 4) ∨ H = MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4))
    ∧ Nat.card (alternatingGroup (Fin 4) : Subgroup (Equiv.Perm (Fin 4))) = 12
    ∧ (alternatingGroup (Fin 4) : Subgroup (Equiv.Perm (Fin 4))).Normal
    ∧ Nat.card (Subgroup.closure {s4f 9, s4f 14} : Subgroup (Equiv.Perm (Fin 4))) = 8
    ∧ ¬ (Subgroup.closure {s4f 9, s4f 14} : Subgroup (Equiv.Perm (Fin 4))).Normal
    ∧ Nat.card (Subgroup.closure {s4f 17, s4f 6} : Subgroup (Equiv.Perm (Fin 4))) = 8
    ∧ ¬ (Subgroup.closure {s4f 17, s4f 6} : Subgroup (Equiv.Perm (Fin 4))).Normal
    ∧ Nat.card (Subgroup.closure {s4f 10, s4f 21} : Subgroup (Equiv.Perm (Fin 4))) = 8
    ∧ ¬ (Subgroup.closure {s4f 10, s4f 21} : Subgroup (Equiv.Perm (Fin 4))).Normal
    ∧ Nat.card (MulAction.stabilizer (Equiv.Perm (Fin 4)) (0 : Fin 4) : Subgroup (Equiv.Perm (Fin 4))) = 6
    ∧ ¬ (MulAction.stabilizer (Equiv.Perm (Fin 4)) (0 : Fin 4) : Subgroup (Equiv.Perm (Fin 4))).Normal
    ∧ Nat.card (MulAction.stabilizer (Equiv.Perm (Fin 4)) (1 : Fin 4) : Subgroup (Equiv.Perm (Fin 4))) = 6
    ∧ ¬ (MulAction.stabilizer (Equiv.Perm (Fin 4)) (1 : Fin 4) : Subgroup (Equiv.Perm (Fin 4))).Normal
    ∧ Nat.card (MulAction.stabilizer (Equiv.Perm (Fin 4)) (2 : Fin 4) : Subgroup (Equiv.Perm (Fin 4))) = 6
    ∧ ¬ (MulAction.stabilizer (Equiv.Perm (Fin 4)) (2 : Fin 4) : Subgroup (Equiv.Perm (Fin 4))).Normal
    ∧ Nat.card (MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4) : Subgroup (Equiv.Perm (Fin 4))) = 6
    ∧ ¬ (MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4) : Subgroup (Equiv.Perm (Fin 4))).Normal := by
  have e0 : (alternatingGroup (Fin 4) : Subgroup (Equiv.Perm (Fin 4))) = Subgroup.closure {x | ∃ g ∈ ([3, 7] : List (Fin 24)), s4.f g = x} :=
    s4.eq_closure _ _ (by decide +kernel) (by decide +kernel)
  have e1 : (Subgroup.closure {s4f 9, s4f 14} : Subgroup (Equiv.Perm (Fin 4))) = Subgroup.closure {x | ∃ g ∈ ([9, 14] : List (Fin 24)), s4.f g = x} := by
    rw [s4.img2]
  have e2 : (Subgroup.closure {s4f 17, s4f 6} : Subgroup (Equiv.Perm (Fin 4))) = Subgroup.closure {x | ∃ g ∈ ([17, 6] : List (Fin 24)), s4.f g = x} := by
    rw [s4.img2]
  have e3 : (Subgroup.closure {s4f 10, s4f 21} : Subgroup (Equiv.Perm (Fin 4))) = Subgroup.closure {x | ∃ g ∈ ([10, 21] : List (Fin 24)), s4.f g = x} := by
    rw [s4.img2]
  have e4 : (MulAction.stabilizer (Equiv.Perm (Fin 4)) (0 : Fin 4) : Subgroup (Equiv.Perm (Fin 4))) = Subgroup.closure {x | ∃ g ∈ ([2, 3] : List (Fin 24)), s4.f g = x} :=
    s4.eq_closure _ _ (by decide +kernel) (by decide +kernel)
  have e5 : (MulAction.stabilizer (Equiv.Perm (Fin 4)) (1 : Fin 4) : Subgroup (Equiv.Perm (Fin 4))) = Subgroup.closure {x | ∃ g ∈ ([14, 15] : List (Fin 24)), s4.f g = x} :=
    s4.eq_closure _ _ (by decide +kernel) (by decide +kernel)
  have e6 : (MulAction.stabilizer (Equiv.Perm (Fin 4)) (2 : Fin 4) : Subgroup (Equiv.Perm (Fin 4))) = Subgroup.closure {x | ∃ g ∈ ([6, 11] : List (Fin 24)), s4.f g = x} :=
    s4.eq_closure _ _ (by decide +kernel) (by decide +kernel)
  have e7 : (MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4) : Subgroup (Equiv.Perm (Fin 4))) = Subgroup.closure {x | ∃ g ∈ ([6, 8] : List (Fin 24)), s4.f g = x} :=
    s4.eq_closure _ _ (by decide +kernel) (by decide +kernel)
  refine ⟨fun H => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s4.coatom_iff s4S s4_ok [[3, 7], [9, 14], [17, 6], [10, 21], [2, 3], [14, 15], [6, 11], [6, 8]] (by decide +kernel)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at e0 e1 e2 e3 e4 e5 e6 e7 ⊢
    rw [e0, e1, e2, e3, e4, e5, e6, e7]
  · rw [e0, s4.card_closure [3, 7] (by decide +kernel)]; decide +kernel
  · rw [e0, s4.normal_iff [3, 7] (by decide +kernel)]; decide +kernel
  · rw [e1, s4.card_closure [9, 14] (by decide +kernel)]; decide +kernel
  · rw [e1, s4.normal_iff [9, 14] (by decide +kernel)]; decide +kernel
  · rw [e2, s4.card_closure [17, 6] (by decide +kernel)]; decide +kernel
  · rw [e2, s4.normal_iff [17, 6] (by decide +kernel)]; decide +kernel
  · rw [e3, s4.card_closure [10, 21] (by decide +kernel)]; decide +kernel
  · rw [e3, s4.normal_iff [10, 21] (by decide +kernel)]; decide +kernel
  · rw [e4, s4.card_closure [2, 3] (by decide +kernel)]; decide +kernel
  · rw [e4, s4.normal_iff [2, 3] (by decide +kernel)]; decide +kernel
  · rw [e5, s4.card_closure [14, 15] (by decide +kernel)]; decide +kernel
  · rw [e5, s4.normal_iff [14, 15] (by decide +kernel)]; decide +kernel
  · rw [e6, s4.card_closure [6, 11] (by decide +kernel)]; decide +kernel
  · rw [e6, s4.normal_iff [6, 11] (by decide +kernel)]; decide +kernel
  · rw [e7, s4.card_closure [6, 8] (by decide +kernel)]; decide +kernel
  · rw [e7, s4.normal_iff [6, 8] (by decide +kernel)]; decide +kernel

/-- The named subgroups of x.grp.order.zorn.01.solution: the subgroups of C12. -/
theorem subgroups_c12 :
    (∀ H : Subgroup (Multiplicative (ZMod 12)), ∃ d ∈ [1, 2, 3, 4, 6, 12],
      H = Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 12) ^ (12 / d)) ∧ Nat.card H = d) ∧
    (∀ d ∈ [1, 2, 3, 4, 6, 12], ∀ e ∈ [1, 2, 3, 4, 6, 12],
      (Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 12) ^ (12 / d)) ≤
        Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 12) ^ (12 / e)) ↔ d ∣ e)) := by
  have card : ∀ d ∈ [1, 2, 3, 4, 6, 12],
      Nat.card (Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 12) ^ (12 / d))) = d := by
    intro d hd
    rw [Nat.card_zpowers, orderOf_pow, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    fin_cases hd <;> decide
  have le : ∀ d ∈ [1, 2, 3, 4, 6, 12], ∀ e ∈ [1, 2, 3, 4, 6, 12],
      (Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 12) ^ (12 / d)) ≤
        Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 12) ^ (12 / e)) ↔ d ∣ e) := by
    intro d hd e he
    constructor
    · intro h
      have := Subgroup.card_dvd_of_le h
      rwa [card d hd, card e he] at this
    · intro h
      rw [Subgroup.zpowers_le]
      have key : ∀ d ∈ [1, 2, 3, 4, 6, 12], ∀ e ∈ [1, 2, 3, 4, 6, 12], d ∣ e →
          12 / d = 12 / e * (e / d) := by decide
      rw [key d hd e he h, pow_mul]
      exact Subgroup.npow_mem_zpowers _ _
  refine ⟨fun H => ?_, le⟩
  have hd : Nat.card H ∣ 12 := by
    have := Subgroup.card_subgroup_dvd_card H
    have h12 : Nat.card (Multiplicative (ZMod 12)) = 12 := by
      rw [Nat.card_eq_fintype_card]; rfl
    rwa [h12] at this
  have hmem : Nat.card H ∈ [1, 2, 3, 4, 6, 12] := by
    have h1 := Nat.le_of_dvd (by norm_num) hd
    have key : ∀ n < 13, n ∣ 12 → n ∈ [1, 2, 3, 4, 6, 12] := by decide
    exact key _ (by omega) hd
  refine ⟨_, hmem, ?_, rfl⟩
  have gens : ∀ x : Multiplicative (ZMod 12), x ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 12)) := by
    intro x
    refine ⟨(x.toAdd.val : ℤ), ?_⟩
    simp only [zpow_natCast, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  have : IsCyclic (Multiplicative (ZMod 12)) := ⟨⟨_, gens⟩⟩
  have uniq : ∀ K : Subgroup (Multiplicative (ZMod 12)), Nat.card H = Nat.card K → H ≤ K := by
    intro K hK x hx
    have hx1 : x ^ Nat.card H = 1 := by
      have := pow_card_eq_one' (G := H) (x := ⟨x, hx⟩)
      exact congrArg Subtype.val this
    have hall : ∀ n ∈ [1, 2, 3, 4, 6, 12], ∀ y : ZMod 12, n • y = 0 →
        ∃ k : ℕ, y = k • ((12 / n : ℕ) : ZMod 12) := by
      intro n hn
      have key : ∀ n ∈ [1, 2, 3, 4, 6, 12], ∀ y : ZMod 12, n • y = 0 →
          ∃ k : Fin 12, y = k.val • ((12 / n : ℕ) : ZMod 12) := by decide
      intro y hy
      obtain ⟨k, hk⟩ := key n hn y hy
      exact ⟨k.val, hk⟩
    have hKz : K = Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 12) ^ (12 / Nat.card H)) := by
      obtain ⟨g, hg⟩ := K.isCyclic_iff_exists_zpowers_eq.1 inferInstance
      have hg1 : g ^ Nat.card H = 1 := by
        rw [hK, ← hg, Nat.card_zpowers]; exact pow_orderOf_eq_one g
      obtain ⟨k, hk⟩ := hall _ hmem g.toAdd (by
        have := congrArg Multiplicative.toAdd hg1
        simpa using this)
      have hle : K ≤ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 12) ^ (12 / Nat.card H)) := by
        rw [← hg, Subgroup.zpowers_le]
        have : g = (Multiplicative.ofAdd (1 : ZMod 12) ^ (12 / Nat.card H)) ^ k := by
          apply Multiplicative.toAdd.injective
          simp only [toAdd_pow, toAdd_ofAdd]
          rw [hk, nsmul_one (12 / Nat.card H)]
        rw [this]
        exact Subgroup.npow_mem_zpowers _ _
      exact Subgroup.eq_of_le_of_card_ge hle (by rw [card _ hmem, hK])
    have hxz : x ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 12) ^ (12 / Nat.card H)) := by
      obtain ⟨k, hk⟩ := hall _ hmem x.toAdd (by
        have := congrArg Multiplicative.toAdd hx1
        simpa using this)
      have : x = (Multiplicative.ofAdd (1 : ZMod 12) ^ (12 / Nat.card H)) ^ k := by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_pow, toAdd_ofAdd]
        rw [hk, nsmul_one (12 / Nat.card H)]
      rw [this]
      exact Subgroup.npow_mem_zpowers _ _
    rwa [hKz]
  exact Subgroup.eq_of_le_of_card_ge (uniq _ (card _ hmem).symm) (by rw [card _ hmem])

/-- Further claims of x.grp.order.zorn.01.solution: small subgroups of Q8 and D4 lie in the listed
maximal ones as the answer says, and the Klein group of A4. -/
theorem q8_d4_a4_details :
    (∀ N ∈ [Subgroup.closure {(QuaternionGroup.a 1 : QuaternionGroup 2)},
        Subgroup.closure {QuaternionGroup.xa 0}, Subgroup.closure {QuaternionGroup.xa 1}],
      (QuaternionGroup.a 2 : QuaternionGroup 2) ∈ N) ∧
    (∀ N ∈ [Subgroup.closure {(DihedralGroup.r 1 : DihedralGroup 4)},
        Subgroup.closure {DihedralGroup.r 2, DihedralGroup.sr 0},
        Subgroup.closure {DihedralGroup.r 2, DihedralGroup.sr 1}], (DihedralGroup.r 2 : DihedralGroup 4) ∈ N) ∧
    (∀ x ∈ [(DihedralGroup.sr 0 : DihedralGroup 4), DihedralGroup.sr 2],
      x ∈ Subgroup.closure {(DihedralGroup.r 2 : DihedralGroup 4), DihedralGroup.sr 0}) ∧
    (∀ x ∈ [(DihedralGroup.sr 3 : DihedralGroup 4), DihedralGroup.sr 1],
      x ∈ Subgroup.closure {(DihedralGroup.r 2 : DihedralGroup 4), DihedralGroup.sr 1}) ∧
    (∀ x : alternatingGroup (Fin 4), x ∈ Subgroup.closure {a4f 3, a4f 8} ↔
      x = 1 ∨ (x : Equiv.Perm (Fin 4)).cycleType = {2, 2}) ∧
    (∀ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H = 2 → H ≤ Subgroup.closure {a4f 3, a4f 8}) ∧
    (∀ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H ≠ 6) := by
  have q : ∀ (i : Fin 8) (g : Fin 8), (q8.gen [g]).testBit i.val = true → q8.good [g] = true →
      q8f i ∈ Subgroup.closure {q8f g} := by
    intro i g h hg
    have := (q8.mem_gen [g] hg i).1 h
    rwa [q8.img1] at this
  have d : ∀ (i : Fin 8) (g h : Fin 8), (d4.gen [g, h]).testBit i.val = true → d4.good [g, h] = true →
      d4f i ∈ Subgroup.closure {d4f g, d4f h} := by
    intro i g h hi hg
    have := (d4.mem_gen [g, h] hg i).1 hi
    rwa [d4.img2] at this
  have d1 : d4f 2 ∈ Subgroup.closure {d4f 1} := by
    have := (d4.mem_gen [1] (by decide +kernel) (2 : Fin 8)).1 (by decide +kernel)
    rwa [d4.img1] at this
  have hV : ∀ x : alternatingGroup (Fin 4), x ∈ Subgroup.closure {a4f 3, a4f 8} ↔
      x = 1 ∨ (x : Equiv.Perm (Fin 4)).cycleType = {2, 2} := by
    intro x
    obtain ⟨i, rfl⟩ := a4.surj x
    have e : a4.f i ∈ Subgroup.closure {a4f 3, a4f 8} ↔ (a4.gen [3, 8]).testBit i.val = true := by
      rw [a4.mem_gen [3, 8] (by decide +kernel), a4.img2]
    rw [e]
    have key : ∀ i : Fin a4.n, (a4.gen [3, 8]).testBit i.val = true ↔
        a4.f i = 1 ∨ (a4.f i : Equiv.Perm (Fin 4)).cycleType = {2, 2} := by decide +kernel
    exact key i
  refine ⟨?_, ?_, ?_, ?_, hV, ?_, ?_⟩
  · intro N hN
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
    rcases hN with rfl | rfl | rfl
    · exact q 2 1 (by decide +kernel) (by decide +kernel)
    · exact q 2 4 (by decide +kernel) (by decide +kernel)
    · exact q 2 5 (by decide +kernel) (by decide +kernel)
  · intro N hN
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
    rcases hN with rfl | rfl | rfl
    · exact d1
    · exact d 2 2 4 (by decide +kernel) (by decide +kernel)
    · exact d 2 2 5 (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact d 4 2 4 (by decide +kernel) (by decide +kernel)
    · exact d 6 2 4 (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact d 7 2 5 (by decide +kernel) (by decide +kernel)
    · exact d 5 2 5 (by decide +kernel) (by decide +kernel)
  · intro H hH
    obtain ⟨gs, hgs, hle⟩ := a4.le_of_card a4S a4_ok 2 [[3, 8]] (by decide +kernel) H hH
    rw [List.mem_singleton] at hgs
    subst hgs
    rwa [a4.img2] at hle
  · exact a4.card_ne a4S a4_ok 6 (by decide +kernel)

/-- Further claims of x.grp.order.zorn.01.solution about S4: where the other subgroups lie, the
subgroups of order 6, elements of order 6, and the conjugacy of the three subgroups of order 8. -/
theorem s4_details :
    (∀ H : Subgroup (Equiv.Perm (Fin 4)), Nat.card H ∈ [1, 2, 4] →
      H ≤ Subgroup.closure {s4f 9, s4f 14} ∨ H ≤ Subgroup.closure {s4f 17, s4f 6} ∨
        H ≤ Subgroup.closure {s4f 10, s4f 21}) ∧
    (∀ H : Subgroup (Equiv.Perm (Fin 4)), Nat.card H = 3 →
      ∃ i : Fin 4, H ≤ MulAction.stabilizer (Equiv.Perm (Fin 4)) i) ∧
    (∀ H : Subgroup (Equiv.Perm (Fin 4)), Nat.card H = 6 →
      ∃ i : Fin 4, H = MulAction.stabilizer (Equiv.Perm (Fin 4)) i) ∧
    (∀ x : Equiv.Perm (Fin 4), orderOf x ≠ 6) ∧
    (Subgroup.closure {s4f 9, s4f 14}).map (MulAut.conj (Equiv.swap (1 : Fin 4) 2)).toMonoidHom =
      Subgroup.closure {s4f 17, s4f 6} ∧
    (Subgroup.closure {s4f 9, s4f 14}).map (MulAut.conj (Equiv.swap (2 : Fin 4) 3)).toMonoidHom =
      Subgroup.closure {s4f 10, s4f 21} := by
  have st : ∀ (i : Fin 4), ∀ gs ∈ [([2, 3] : List (Fin 24)), [14, 15], [6, 11], [6, 8]],
      gs = [[2, 3], [14, 15], [6, 11], [6, 8]][i] →
      MulAction.stabilizer (Equiv.Perm (Fin 4)) i = Subgroup.closure {x | ∃ g ∈ gs, s4.f g = x} := by
    intro i gs _ h
    subst h
    fin_cases i <;> exact s4.eq_closure _ _ (by decide +kernel) (by decide +kernel)
  have which : ∀ gs ∈ [([2, 3] : List (Fin 24)), [14, 15], [6, 11], [6, 8]],
      ∃ i : Fin 4, Subgroup.closure {x | ∃ g ∈ gs, s4.f g = x} =
        MulAction.stabilizer (Equiv.Perm (Fin 4)) i := by
    intro gs hgs
    have : ∃ i : Fin 4, gs = [[2, 3], [14, 15], [6, 11], [6, 8]][i] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hgs
      rcases hgs with rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
    obtain ⟨i, h⟩ := this
    exact ⟨i, (st i gs hgs h).symm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro H hH
    have : ∃ gs ∈ [([9, 14] : List (Fin 24)), [17, 6], [10, 21]],
        H ≤ Subgroup.closure {x | ∃ g ∈ gs, s4.f g = x} := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
      rcases hH with h | h | h
      · exact s4.le_of_card s4S s4_ok 1 _ (by decide +kernel) H h
      · exact s4.le_of_card s4S s4_ok 2 _ (by decide +kernel) H h
      · exact s4.le_of_card s4S s4_ok 4 _ (by decide +kernel) H h
    obtain ⟨gs, hgs, hle⟩ := this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hgs
    rcases hgs with rfl | rfl | rfl <;> rw [s4.img2] at hle
    · exact Or.inl hle
    · exact Or.inr (Or.inl hle)
    · exact Or.inr (Or.inr hle)
  · intro H hH
    obtain ⟨gs, hgs, hle⟩ := s4.le_of_card s4S s4_ok 3 [[2, 3], [14, 15], [6, 11], [6, 8]]
      (by decide +kernel) H hH
    obtain ⟨i, hi⟩ := which gs hgs
    exact ⟨i, hi ▸ hle⟩
  · intro H hH
    obtain ⟨gs, hgs, hle⟩ := s4.le_of_card s4S s4_ok 6 [[2, 3], [14, 15], [6, 11], [6, 8]]
      (by decide +kernel) H hH
    obtain ⟨i, hi⟩ := which gs hgs
    refine ⟨i, hi ▸ Subgroup.eq_of_le_of_card_ge hle ?_⟩
    have c : ∀ gs ∈ [([2, 3] : List (Fin 24)), [14, 15], [6, 11], [6, 8]],
        s4.good gs = true ∧ (s4.bits (s4.gen gs)).length = 6 := by decide +kernel
    rw [hH, s4.card_closure gs (c gs hgs).1, (c gs hgs).2]
  · intro x h
    have key : ∀ x : Equiv.Perm (Fin 4), x ^ 6 = 1 → x ^ 2 = 1 ∨ x ^ 3 = 1 := by decide +kernel
    rcases key x (h ▸ pow_orderOf_eq_one x) with h2 | h3
    · have := orderOf_dvd_of_pow_eq_one h2
      rw [h] at this; omega
    · have := orderOf_dvd_of_pow_eq_one h3
      rw [h] at this; omega
  · rw [MonoidHom.map_closure, Set.image_pair]
    congr 2
    · decide +kernel
    · congr 1; decide +kernel
  · rw [MonoidHom.map_closure, Set.image_pair]
    congr 2
    · decide +kernel
    · congr 1; decide +kernel

/-- x.grp.order.zorn.01.solution: in each group the listed maximal subgroups are pairwise distinct,
so the counts in the answer are correct. -/
theorem maximal_distinct :
    ([Subgroup.closure {Multiplicative.ofAdd (2 : ZMod 12)},
      Subgroup.closure {Multiplicative.ofAdd (3 : ZMod 12)}] : List (Subgroup (Multiplicative (ZMod 12)))).Nodup ∧
    ([alternatingGroup (Fin 3),
      Subgroup.closure {Equiv.swap (0 : Fin 3) 1},
      Subgroup.closure {Equiv.swap (0 : Fin 3) 2},
      Subgroup.closure {Equiv.swap (1 : Fin 3) 2}] : List (Subgroup (Equiv.Perm (Fin 3)))).Nodup ∧
    ([Subgroup.closure {(QuaternionGroup.a 1 : QuaternionGroup 2)},
      Subgroup.closure {(QuaternionGroup.xa 0 : QuaternionGroup 2)},
      Subgroup.closure {(QuaternionGroup.xa 1 : QuaternionGroup 2)}] : List (Subgroup (QuaternionGroup 2))).Nodup ∧
    ([Subgroup.closure {(DihedralGroup.r 1 : DihedralGroup 4)},
      Subgroup.closure {(DihedralGroup.r 2 : DihedralGroup 4), DihedralGroup.sr 0},
      Subgroup.closure {(DihedralGroup.r 2 : DihedralGroup 4), DihedralGroup.sr 1}] : List (Subgroup (DihedralGroup 4))).Nodup ∧
    ([Subgroup.closure {a4f 3, a4f 8},
      Subgroup.closure {a4f 1},
      Subgroup.closure {a4f 4},
      Subgroup.closure {a4f 5},
      Subgroup.closure {a4f 7}] : List (Subgroup (alternatingGroup (Fin 4)))).Nodup ∧
    ([alternatingGroup (Fin 4),
      Subgroup.closure {s4f 9, s4f 14},
      Subgroup.closure {s4f 17, s4f 6},
      Subgroup.closure {s4f 10, s4f 21},
      MulAction.stabilizer (Equiv.Perm (Fin 4)) (0 : Fin 4),
      MulAction.stabilizer (Equiv.Perm (Fin 4)) (1 : Fin 4),
      MulAction.stabilizer (Equiv.Perm (Fin 4)) (2 : Fin 4),
      MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4)] : List (Subgroup (Equiv.Perm (Fin 4)))).Nodup := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have key := c12.nodup_closures ([[2], [3]] : List (List (Fin 12)))
      (by decide +kernel) (by decide +kernel)
    simp only [List.map_cons, List.map_nil, c12.img1] at key
    exact key
  · have key := s3.nodup_closures ([[3], [2], [5], [1]] : List (List (Fin 6)))
      (by decide +kernel) (by decide +kernel)
    simp only [List.map_cons, List.map_nil, s3.img1] at key
    have u0 : (alternatingGroup (Fin 3) : Subgroup (Equiv.Perm (Fin 3))) = Subgroup.closure {x | ∃ g ∈ ([3] : List (Fin 6)), s3.f g = x} :=
      s3.eq_closure _ _ (by decide +kernel) (by decide +kernel)
    rw [s3.img1] at u0
    rw [u0]
    have t1 : (Subgroup.closure {Equiv.swap (0 : Fin 3) 1} : Subgroup (Equiv.Perm (Fin 3))) = Subgroup.closure {s3.f 2} := by
      congr 2; decide +kernel
    rw [t1]
    have t2 : (Subgroup.closure {Equiv.swap (0 : Fin 3) 2} : Subgroup (Equiv.Perm (Fin 3))) = Subgroup.closure {s3.f 5} := by
      congr 2; decide +kernel
    rw [t2]
    have t3 : (Subgroup.closure {Equiv.swap (1 : Fin 3) 2} : Subgroup (Equiv.Perm (Fin 3))) = Subgroup.closure {s3.f 1} := by
      congr 2; decide +kernel
    rw [t3]
    exact key
  · have key := q8.nodup_closures ([[1], [4], [5]] : List (List (Fin 8)))
      (by decide +kernel) (by decide +kernel)
    simp only [List.map_cons, List.map_nil, q8.img1] at key
    exact key
  · have key := d4.nodup_closures ([[1], [2, 4], [2, 5]] : List (List (Fin 8)))
      (by decide +kernel) (by decide +kernel)
    simp only [List.map_cons, List.map_nil, d4.img1, d4.img2] at key
    exact key
  · have key := a4.nodup_closures ([[3, 8], [1], [4], [5], [7]] : List (List (Fin 12)))
      (by decide +kernel) (by decide +kernel)
    simp only [List.map_cons, List.map_nil, a4.img1, a4.img2] at key
    exact key
  · have key := s4.nodup_closures ([[3, 7], [9, 14], [17, 6], [10, 21], [2, 3], [14, 15], [6, 11], [6, 8]] : List (List (Fin 24)))
      (by decide +kernel) (by decide +kernel)
    simp only [List.map_cons, List.map_nil, s4.img2] at key
    have u0 : (alternatingGroup (Fin 4) : Subgroup (Equiv.Perm (Fin 4))) = Subgroup.closure {x | ∃ g ∈ ([3, 7] : List (Fin 24)), s4.f g = x} :=
      s4.eq_closure _ _ (by decide +kernel) (by decide +kernel)
    rw [s4.img2] at u0
    rw [u0]
    have u1 : (MulAction.stabilizer (Equiv.Perm (Fin 4)) (0 : Fin 4) : Subgroup (Equiv.Perm (Fin 4))) = Subgroup.closure {x | ∃ g ∈ ([2, 3] : List (Fin 24)), s4.f g = x} :=
      s4.eq_closure _ _ (by decide +kernel) (by decide +kernel)
    rw [s4.img2] at u1
    rw [u1]
    have u2 : (MulAction.stabilizer (Equiv.Perm (Fin 4)) (1 : Fin 4) : Subgroup (Equiv.Perm (Fin 4))) = Subgroup.closure {x | ∃ g ∈ ([14, 15] : List (Fin 24)), s4.f g = x} :=
      s4.eq_closure _ _ (by decide +kernel) (by decide +kernel)
    rw [s4.img2] at u2
    rw [u2]
    have u3 : (MulAction.stabilizer (Equiv.Perm (Fin 4)) (2 : Fin 4) : Subgroup (Equiv.Perm (Fin 4))) = Subgroup.closure {x | ∃ g ∈ ([6, 11] : List (Fin 24)), s4.f g = x} :=
      s4.eq_closure _ _ (by decide +kernel) (by decide +kernel)
    rw [s4.img2] at u3
    rw [u3]
    have u4 : (MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4) : Subgroup (Equiv.Perm (Fin 4))) = Subgroup.closure {x | ∃ g ∈ ([6, 8] : List (Fin 24)), s4.f g = x} :=
      s4.eq_closure _ _ (by decide +kernel) (by decide +kernel)
    rw [s4.img2] at u4
    rw [u4]
    exact key

/-- x.grp.order.zorn.01.solution: all the parts above together. -/
theorem maximal_subgroups_of_six_groups :
    type_of% subgroups_c12 ∧
    type_of% maximal_c12 ∧
    type_of% maximal_s3 ∧
    type_of% maximal_q8 ∧
    type_of% maximal_d4 ∧
    type_of% maximal_a4 ∧
    type_of% maximal_s4 ∧
    type_of% maximal_distinct ∧
    type_of% q8_d4_a4_details ∧
    type_of% s4_details :=
  ⟨subgroups_c12, maximal_c12, maximal_s3, maximal_q8, maximal_d4, maximal_a4, maximal_s4, maximal_distinct, q8_d4_a4_details, s4_details⟩

/-! ### Zorn's lemma and well-orderings -/

/-- Two incomparable points. -/
structure Two where
  b : Bool
deriving DecidableEq

instance : PartialOrder Two where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

instance : Nonempty Two := ⟨⟨true⟩⟩

theorem two_chain_sup (C : Set Two) (hC : IsChain (· ≤ ·) C) (hne : C.Nonempty) : ∃ s, IsLUB C s := by
  obtain ⟨c, hc⟩ := hne
  refine ⟨c, fun d hd => ?_, fun u hu => hu hc⟩
  by_cases h : d = c
  · exact h
  · rcases hC hd hc h with h' | h'
    · exact h'
    · exact (Eq.symm h' : d = c)

theorem two_no_top : ¬ ∃ g : Two, IsTop g := by
  rintro ⟨g, hg⟩
  have h1 : (⟨true⟩ : Two) = g := hg _
  have h2 : (⟨false⟩ : Two) = g := hg _
  exact Bool.noConfusion (congrArg Two.b (h1.trans h2.symm))

theorem withTop_no_embedding (s : Set ℕ) : IsEmpty (WithTop ℕ ≃o s) := by
  refine ⟨fun e => ?_⟩
  have hfin : (Set.Iio ((e ⊤ : s) : ℕ)).Finite := Set.finite_Iio _
  have hinj : Function.Injective (fun k : ℕ => ((e (k : WithTop ℕ) : s) : ℕ)) := by
    intro a b h
    exact WithTop.coe_injective (e.injective (Subtype.ext h))
  refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
  rintro _ ⟨k, rfl⟩
  exact e.strictMono (WithTop.coe_lt_top k)

/-- x.grp.order.zorn-equivalents.16.solution. A well-ordered set is a linear order with
`WellFoundedLT`; chains are non-empty. -/
theorem wellOrder_true_false.{u, v} :
    (∀ (α : Type u) [LinearOrder α] [WellFoundedLT α] (s : Set α), WellFoundedLT s) ∧
    (∀ (V : Type u) (W : Type v) [LinearOrder V] [WellFoundedLT V] [LinearOrder W] [WellFoundedLT W],
      WellFoundedLT (V ×ₗ W) ∧ ∀ (v v' : V) (w w' : W),
        toLex (v, w) < toLex (v', w') ↔ v < v' ∨ v = v' ∧ w < w') ∧
    ¬ (∀ (α : Type) [LinearOrder α] [WellFoundedLT α], ∃ s : Set ℕ, Nonempty (α ≃o s)) ∧
    ¬ (∀ (P : Type) [PartialOrder P] [Nonempty P],
      (∀ C : Set P, IsChain (· ≤ ·) C → C.Nonempty → ∃ s, IsLUB C s) → ∃ g : P, IsTop g) ∧
    (∀ (P : Type u) [PartialOrder P] [Nonempty P],
      (∀ C : Set P, IsChain (· ≤ ·) C → C.Nonempty → ∃ s, IsLUB C s) → ∃ m : P, IsMax m) ∧
    (∀ (α : Type u) [LinearOrder α] [WellFoundedLT α] (x : α), ¬ IsTop x → ∃ y, x ⋖ y) ∧
    ¬ (∀ (α : Type) [LinearOrder α] [WellFoundedLT α] (x : α), ¬ IsBot x → ∃ y, y ⋖ x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α _ _ s; infer_instance
  · intro V W _ _ _ _
    exact ⟨inferInstance, fun v v' w w' => Prod.Lex.toLex_lt_toLex⟩
  · intro h
    obtain ⟨s, ⟨e⟩⟩ := h (WithTop ℕ)
    exact (withTop_no_embedding s).false e
  · intro h
    exact two_no_top (h Two two_chain_sup)
  · intro P _ _ h
    exact zorn_le_nonempty (fun C hC hne => (h C hC hne).imp fun s hs => hs.1)
  · intro α _ _ x hx
    have hne : {y | x < y}.Nonempty := by
      simp only [IsTop, not_forall, not_le] at hx
      exact hx
    refine ⟨wellFounded_lt.min _ hne, wellFounded_lt.min_mem _ hne, fun z hxz hzy => ?_⟩
    exact wellFounded_lt.not_lt_min {y | x < y} hxz hzy
  · intro h
    have hbot : ¬ IsBot (⊤ : WithTop ℕ) := by
      intro hb
      exact absurd (hb ((0 : ℕ) : WithTop ℕ)) (not_le.2 (WithTop.coe_lt_top 0))
    obtain ⟨y, hy⟩ := h (WithTop ℕ) ⊤ hbot
    obtain ⟨k, rfl⟩ := WithTop.ne_top_iff_exists.1 hy.lt.ne
    exact hy.2 (c := ((k + 1 : ℕ) : WithTop ℕ)) (WithTop.coe_lt_coe.2 (Nat.lt_succ_self k))
      (WithTop.coe_lt_top _)

/-- x.grp.order.zorn-equivalents.17.solution: (a) for every poset whose non-empty chains have suprema,
(b), and the swap on two incomparable points. -/
theorem monotone_fixed_point.{u} :
    (∀ (P : Type u) [PartialOrder P],
      (∀ C : Set P, IsChain (· ≤ ·) C → C.Nonempty → ∃ s, IsLUB C s) →
      ∀ (f : P → P), Monotone f → ∀ a : P, a ≤ f a → ∃ m, a ≤ m ∧ f m = m) ∧
    (∀ (P : Type u) [PartialOrder P] [OrderBot P],
      (∀ C : Set P, IsChain (· ≤ ·) C → C.Nonempty → ∃ s, IsLUB C s) →
      ∀ (f : P → P), Monotone f → ∃ m, f m = m) ∧
    (∃ f : Two → Two, Monotone f ∧ (∀ C : Set Two, IsChain (· ≤ ·) C → C.Nonempty → ∃ s, IsLUB C s) ∧
      (∀ a : Two, ¬ a ≤ f a) ∧ ∀ x, f x ≠ x) := by
  have A : ∀ (P : Type u) [PartialOrder P],
      (∀ C : Set P, IsChain (· ≤ ·) C → C.Nonempty → ∃ s, IsLUB C s) →
      ∀ (f : P → P), Monotone f → ∀ a : P, a ≤ f a → ∃ m, a ≤ m ∧ f m = m := by
    intro P _ hP f hf a ha
    let Q : Set P := {x | a ≤ x ∧ x ≤ f x}
    have hQf : ∀ x ∈ Q, f x ∈ Q := fun x hx => ⟨hx.1.trans hx.2, hf hx.2⟩
    have hch : ∀ C ⊆ Q, IsChain (· ≤ ·) C → ∀ y ∈ C, ∃ ub ∈ Q, ∀ z ∈ C, z ≤ ub := by
      intro C hCQ hC y hy
      obtain ⟨s, hs⟩ := hP C hC ⟨y, hy⟩
      refine ⟨s, ⟨(hCQ hy).1.trans (hs.1 hy), hs.2 fun c hc => ?_⟩, fun z hz => hs.1 hz⟩
      exact (hCQ hc).2.trans (hf (hs.1 hc))
    obtain ⟨m, ham, hm⟩ := zorn_le_nonempty₀ Q hch a ⟨le_rfl, ha⟩
    exact ⟨m, ham, le_antisymm (hm.2 (hQf m hm.1) hm.1.2) hm.1.2⟩
  refine ⟨A, ?_, fun x => ⟨!x.b⟩, ?_, two_chain_sup, ?_, ?_⟩
  · intro P _ _ hP f hf
    obtain ⟨m, _, hm⟩ := A P hP f hf ⊥ bot_le
    exact ⟨m, hm⟩
  · intro x y h
    change x = y at h
    subst h
    exact le_refl _
  · intro a h
    change a = ⟨!a.b⟩ at h
    exact (Bool.eq_not_self a.b).1 (congrArg Two.b h)
  · intro x h
    exact Bool.not_ne_self x.b (congrArg Two.b h)

/-- x.grp.order.zorn-equivalents.18.solution. -/
theorem right_invariant_orders.{u} :
    (∀ (G : Type u) [Group G] [LinearOrder G], (∀ a b c : G, a < b → a * c < b * c) →
      ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) ∧
    (∀ (G : Type u) [Group G] [LinearOrder G] [WellFoundedLT G],
      (∀ a b c : G, a < b → a * c < b * c) → Subsingleton G) ∧
    (∀ (G : Type u) [Group G] [Subsingleton G], ∃ _ : LinearOrder G, WellFoundedLT G ∧
      ∀ a b c : G, a < b → a * c < b * c) ∧
    (∀ a b c : ℤ, a < b → a + c < b + c) := by
  have A : ∀ (G : Type u) [Group G] [LinearOrder G], (∀ a b c : G, a < b → a * c < b * c) →
      ∀ g : G, 1 < g → ∀ k : ℕ, 0 < k → 1 < g ^ k := by
    intro G _ _ h g hg k hk
    have step : ∀ k : ℕ, g ^ k < g ^ (k + 1) := by
      intro k
      induction k with
      | zero => simpa using hg
      | succ k ih =>
        have := h _ _ g ih
        rwa [← pow_succ, ← pow_succ] at this
    have mono : StrictMono (fun k : ℕ => g ^ k) := strictMono_nat_of_lt_succ step
    simpa using mono hk
  have inv : ∀ (G : Type u) [Group G] [LinearOrder G], (∀ a b c : G, a < b → a * c < b * c) →
      ∀ g : G, g < 1 → 1 < g⁻¹ := by
    intro G _ _ h g hg
    simpa using h g 1 g⁻¹ hg
  refine ⟨?_, ?_, ?_, fun a b c h => by omega⟩
  · intro G _ _ h g hg hfin
    rcases lt_or_gt_of_ne hg with hlt | hgt
    · obtain ⟨k, hk, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin.inv
      exact absurd e (A G h _ (inv G h g hlt) k hk).ne'
    · obtain ⟨k, hk, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
      exact absurd e (A G h _ hgt k hk).ne'
  · intro G _ _ _ h
    refine ⟨fun x y => ?_⟩
    suffices ∀ g : G, g = 1 by rw [this x, this y]
    intro g
    by_contra hg
    obtain ⟨g, hg⟩ : ∃ g : G, 1 < g := by
      rcases lt_or_gt_of_ne hg with hlt | hgt
      · exact ⟨_, inv G h g hlt⟩
      · exact ⟨g, hgt⟩
    have h1 : g⁻¹ < 1 := by
      simpa using h 1 g g⁻¹ hg
    have step : ∀ k : ℕ, (g⁻¹) ^ (k + 1) < (g⁻¹) ^ k := by
      intro k
      have := h _ _ ((g⁻¹) ^ k) h1
      rwa [one_mul, ← pow_succ'] at this
    obtain ⟨m, ⟨k, rfl⟩, hm⟩ := wellFounded_lt.has_min (Set.range fun k : ℕ => (g⁻¹) ^ k)
      (Set.range_nonempty _)
    exact hm _ ⟨k + 1, rfl⟩ (step k)
  · intro G _ _
    let L : LinearOrder G :=
      { le := fun _ _ => True
        lt := fun _ _ => False
        le_refl := fun _ => trivial
        le_trans := fun _ _ _ _ _ => trivial
        le_antisymm := fun a b _ _ => Subsingleton.elim a b
        le_total := fun _ _ => Or.inl trivial
        lt_iff_le_not_ge := fun _ _ => by simp
        toDecidableLE := fun _ _ => isTrue trivial }
    refine ⟨L, ?_, fun a b c h => False.elim h⟩
    exact ⟨fun a => Acc.intro a fun b h => False.elim h⟩

/-- x.grp.order.zorn-equivalents.19.solution: there is no such example. -/
theorem inflationary_has_fixed_point.{u} :
    ∀ (P : Type u) [PartialOrder P] [Nonempty P],
      (∀ C : Set P, IsChain (· ≤ ·) C → C.Nonempty → BddAbove C) →
      ∀ f : P → P, (∀ x, x ≤ f x) → ∃ m, f m = m := by
  intro P _ _ h f hf
  obtain ⟨m, hm⟩ := zorn_le_nonempty h
  exact ⟨m, le_antisymm (hm (hf m)) (hf m)⟩

/-- x.grp.order.zorn-equivalents.21.solution, with the converse the answer cites from Exercise 18. -/
theorem torsion_free_abelian_orderable.{u} :
    (∀ (G : Type u) [AddCommGroup G], (∀ g : G, g ≠ 0 → ¬ IsOfFinAddOrder g) →
      ∃ _ : LinearOrder G, ∀ x y z : G, x < y → x + z < y + z) ∧
    (∀ (G : Type u) [AddCommGroup G] [LinearOrder G], (∀ x y z : G, x < y → x + z < y + z) →
      ∀ g : G, g ≠ 0 → ¬ IsOfFinAddOrder g) := by
  constructor
  swap
  · intro G _ _ h g hg hfin
    have pos : ∀ g : G, 0 < g → ∀ k : ℕ, 0 < k → 0 < k • g := by
      intro g hg k hk
      have step : ∀ k : ℕ, k • g < (k + 1) • g := by
        intro k
        have := h 0 g (k • g) hg
        rwa [zero_add, add_comm g, ← succ_nsmul] at this
      have mono : StrictMono (fun k : ℕ => k • g) := strictMono_nat_of_lt_succ step
      simpa using mono hk
    rcases lt_or_gt_of_ne hg with hlt | hgt
    · have : 0 < -g := by simpa using h g 0 (-g) hlt
      obtain ⟨k, hk, e⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hfin.neg
      exact absurd e (pos _ this k hk).ne'
    · obtain ⟨k, hk, e⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hfin
      exact absurd e (pos _ hgt k hk).ne'
  intro G _ htf
  classical
  let F : Set (Set G) := {P | (∀ a ∈ P, ∀ b ∈ P, a + b ∈ P) ∧ (0 : G) ∉ P ∧
    ∀ (g : G) (n : ℕ), 0 < n → n • g ∈ P → g ∈ P}
  have hchain : ∀ c ⊆ F, IsChain (· ⊆ ·) c → ∃ ub ∈ F, ∀ s ∈ c, s ⊆ ub := by
    intro c hcF hc
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro a ⟨s, hs, ha⟩ b ⟨t, ht, hb⟩
      rcases hc.total hs ht with hst | hts
      · exact ⟨t, ht, (hcF ht).1 a (hst ha) b hb⟩
      · exact ⟨s, hs, (hcF hs).1 a ha b (hts hb)⟩
    · rintro ⟨s, hs, h0⟩
      exact (hcF hs).2.1 h0
    · rintro g n hn ⟨s, hs, hg⟩
      exact ⟨s, hs, (hcF hs).2.2 g n hn hg⟩
  obtain ⟨P, hP⟩ := zorn_subset F hchain
  obtain ⟨hadd, h0, hpure⟩ := hP.prop
  have total : ∀ g : G, g ≠ 0 → g ∈ P ∨ -g ∈ P := by
    intro g hg
    by_cases hng : -g ∈ P
    · exact Or.inr hng
    left
    let P' : Set G := {y | ∃ p : G, (p ∈ P ∨ p = 0) ∧ ∃ n : ℕ, ¬ (p = 0 ∧ n = 0) ∧ y = p + n • g}
    have h0' : (0 : G) ∉ P' := by
      rintro ⟨p, hp, n, hne, e⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [zero_nsmul, add_zero] at e
        exact hne ⟨e.symm, rfl⟩
      rcases hp with hp | rfl
      · have : n • (-g) = p := by
          rw [neg_nsmul]; exact neg_eq_of_add_eq_zero_left e.symm
        exact hng (hpure (-g) n hn (this ▸ hp))
      · rw [zero_add] at e
        exact htf g hg (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, e.symm⟩)
    have hadd' : ∀ a ∈ P', ∀ b ∈ P', a + b ∈ P' := by
      rintro a ⟨p, hp, n, hne, rfl⟩ b ⟨q, hq, k, hne', rfl⟩
      refine ⟨p + q, ?_, n + k, ?_, by rw [add_nsmul]; abel⟩
      · rcases hp with hp | rfl
        · rcases hq with hq | rfl
          · exact Or.inl (hadd _ hp _ hq)
          · rw [add_zero]; exact Or.inl hp
        · rw [zero_add]; exact hq
      · rintro ⟨e, hnk⟩
        have hn : n = 0 := by omega
        have hk : k = 0 := by omega
        have hp' : p ∈ P := hp.resolve_right fun h => hne ⟨h, hn⟩
        have hq' : q ∈ P := hq.resolve_right fun h => hne' ⟨h, hk⟩
        exact h0 (e ▸ hadd _ hp' _ hq')
    have hsmul : ∀ a ∈ P', ∀ k : ℕ, 0 < k → k • a ∈ P' := by
      intro a ha k hk
      induction k, hk using Nat.le_induction with
      | base => simpa using ha
      | succ k _ ih => rw [succ_nsmul]; exact hadd' _ ih _ ha
    let P'' : Set G := {x | ∃ m : ℕ, 0 < m ∧ m • x ∈ P'}
    have hF : P'' ∈ F := by
      refine ⟨?_, ?_, ?_⟩
      · rintro x ⟨m, hm, hx⟩ y ⟨k, hk, hy⟩
        refine ⟨m * k, Nat.mul_pos hm hk, ?_⟩
        have : (m * k) • (x + y) = k • (m • x) + m • (k • y) := by
          rw [nsmul_add]
          conv_lhs => arg 1; rw [mul_nsmul]
          rw [mul_comm m k, mul_nsmul]
        rw [this]
        exact hadd' _ (hsmul _ hx k hk) _ (hsmul _ hy m hm)
      · rintro ⟨m, _, h⟩
        rw [nsmul_zero] at h
        exact h0' h
      · rintro x n hn ⟨m, hm, h⟩
        refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
        rwa [mul_nsmul]
    have hPP : P ⊆ P'' := by
      intro p hp
      refine ⟨1, one_pos, p, Or.inl hp, 0, ?_, by simp⟩
      rintro ⟨e, -⟩
      exact h0 (e ▸ hp)
    have hgP : g ∈ P'' :=
      ⟨1, one_pos, 0, Or.inr rfl, 1, fun h => one_ne_zero h.2, by simp⟩
    exact hP.le_of_ge hF hPP hgP
  have asymm : ∀ a b : G, b - a ∈ P → a - b ∈ P → False := by
    intro a b h1 h2
    have := hadd _ h1 _ h2
    rw [sub_add_sub_cancel, sub_self] at this
    exact h0 this
  have trans : ∀ a b c : G, b - a ∈ P → c - b ∈ P → c - a ∈ P := by
    intro a b c h1 h2
    have := hadd _ h2 _ h1
    rwa [sub_add_sub_cancel] at this
  let L : LinearOrder G :=
    { le := fun x y => x = y ∨ y - x ∈ P
      lt := fun x y => y - x ∈ P
      le_refl := fun _ => Or.inl rfl
      le_trans := by
        rintro a b c (rfl | h1) (rfl | h2)
        · exact Or.inl rfl
        · exact Or.inr h2
        · exact Or.inr h1
        · exact Or.inr (trans _ _ _ h1 h2)
      lt_iff_le_not_ge := by
        intro a b
        constructor
        · intro h
          refine ⟨Or.inr h, ?_⟩
          rintro (rfl | h')
          · rw [sub_self] at h; exact h0 h
          · exact asymm _ _ h h'
        · rintro ⟨rfl | h, hn⟩
          · exact absurd (Or.inl rfl) hn
          · exact h
      le_antisymm := by
        rintro a b (rfl | h1) (h2 | h2)
        · rfl
        · rfl
        · exact h2.symm
        · exact (asymm _ _ h1 h2).elim
      le_total := by
        intro a b
        by_cases h : a = b
        · exact Or.inl (Or.inl h)
        · rcases total (b - a) (sub_ne_zero.2 (Ne.symm h)) with h' | h'
          · exact Or.inl (Or.inr h')
          · rw [neg_sub] at h'; exact Or.inr (Or.inr h')
      toDecidableLE := fun _ _ => Classical.propDecidable _ }
  refine ⟨L, fun x y z h => ?_⟩
  change (y + z) - (x + z) ∈ P
  rw [add_sub_add_right_eq_sub]
  exact h

/-! ### Chains of subgroups -/

/-- Every non-empty chain in the family has an upper bound in the family. -/
def ChainsBounded {α : Type*} [LE α] (F : Set α) : Prop :=
  ∀ C ⊆ F, IsChain (· ≤ ·) C → C.Nonempty → ∃ u ∈ F, ∀ c ∈ C, c ≤ u

/-- A chain of subgroups whose union contains everything has no proper upper bound. -/
theorem not_bounded {A : Type*} [AddGroup A] (F : Set (AddSubgroup A)) (H : ℕ → AddSubgroup A)
    (hm : Monotone H) (hF : ∀ n, H n ∈ F) (hU : ∀ x, ∃ n, x ∈ H n) (htop : ⊤ ∉ F) :
    ¬ ChainsBounded F := by
  intro h
  obtain ⟨u, hu, hle⟩ := h (Set.range H) (by rintro _ ⟨n, rfl⟩; exact hF n)
    hm.isChain_range (Set.range_nonempty _)
  refine htop ?_
  have : u = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨n, hn⟩ := hU x
    exact hle _ ⟨n, rfl⟩ hn
  exact this ▸ hu

def Q (n : ℕ) : AddSubgroup ℚ := AddSubgroup.zmultiples (1 / (n.factorial : ℚ))

theorem mem_Q_of_den (n : ℕ) (x : ℚ) (h : x.den ∣ n.factorial) : x ∈ Q n := by
  obtain ⟨k, hk⟩ := h
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨x.num * k, ?_⟩
  have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hk' : (n.factorial : ℚ) = x.den * k := by exact_mod_cast hk
  have hk0 : (k : ℚ) ≠ 0 := fun h => hf (by rw [hk', h, mul_zero])
  rw [zsmul_eq_mul, hk']
  conv_rhs => rw [← Rat.num_div_den x]
  push_cast
  field_simp

theorem Q_mono : Monotone Q := by
  intro a b hab
  unfold Q
  rw [AddSubgroup.zmultiples_le]
  refine mem_Q_of_den b _ ?_
  have : (1 / (a.factorial : ℚ)).den = a.factorial := by
    rw [one_div, Rat.inv_natCast_den_of_pos a.factorial_pos]
  rw [this]
  exact Nat.factorial_dvd_factorial hab

theorem Q_union (x : ℚ) : ∃ n, x ∈ Q n :=
  ⟨x.den, mem_Q_of_den _ _ (Nat.dvd_factorial x.den_pos le_rfl)⟩

theorem rat_not_fg : ¬ AddSubgroup.FG (⊤ : AddSubgroup ℚ) := by
  intro hfg
  obtain ⟨T, hT, hTf⟩ := (AddSubgroup.fg_iff _).1 hfg
  obtain ⟨S, rfl⟩ := hTf.exists_finset_coe
  have hS := hT
  have : ∃ n, (S : Set ℚ) ⊆ Q n := by
    clear hS hT hTf
    induction S using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | insert a S _ ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hm⟩ := Q_union a
      refine ⟨max n m, ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨Q_mono (le_max_right _ _) hm, hn.trans (Q_mono (le_max_left _ _))⟩
  obtain ⟨n, hn⟩ := this
  have htop : (⊤ : AddSubgroup ℚ) ≤ Q n := hS ▸ (AddSubgroup.closure_le _).2 hn
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
    (htop (AddSubgroup.mem_top (1 / (2 * (n.factorial : ℚ)))))
  have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [zsmul_eq_mul] at hk
  field_simp at hk
  have : k * 2 = 1 := by exact_mod_cast hk
  omega

theorem half_not_top (n : ℕ) : Q n ≠ ⊤ := by
  intro h
  refine rat_not_fg ((AddSubgroup.fg_iff _).2 ⟨{1 / (n.factorial : ℚ)}, ?_, Set.finite_singleton _⟩)
  rw [← AddSubgroup.zmultiples_eq_closure]
  exact h

theorem rat_not_cyclic : ¬ IsAddCyclic (⊤ : AddSubgroup ℚ) := by
  intro h
  obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq _).1 h
  refine rat_not_fg ((AddSubgroup.fg_iff _).2 ⟨{g}, ?_, Set.finite_singleton _⟩)
  rw [← AddSubgroup.zmultiples_eq_closure]
  exact hg

/-- The Prüfer 2-group, as the elements of 2-power order in ℚ/ℤ. -/
abbrev Prufer : Type := AddCommGroup.primaryComponent (AddCircle (1 : ℚ)) 2

def Pn (n : ℕ) : AddSubgroup Prufer := (nsmulAddMonoidHom (2 ^ n) : Prufer →+ Prufer).ker

theorem prufer_not_bounded : ¬ ChainsBounded {H : AddSubgroup Prufer | (H : Set Prufer).Finite} := by
  have mem : ∀ (n : ℕ) (x : Prufer), x ∈ Pn n ↔ 2 ^ n • x = 0 := fun n x => Iff.rfl
  have mono : Monotone Pn := by
    intro a b hab x hx
    rw [mem] at hx ⊢
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, mul_nsmul, hx, nsmul_zero]
  have fin : ∀ n, (Pn n : Set Prufer).Finite := by
    intro n
    have h := AddCircle.finite_torsion (1 : ℚ) (n := 2 ^ n) (Nat.two_pow_pos n)
    refine (h.preimage (f := fun x : Prufer => (x : AddCircle (1 : ℚ))) Subtype.val_injective.injOn).subset ?_
    intro x hx
    have := congrArg Subtype.val ((mem n x).1 hx)
    simpa using this
  have union : ∀ x : Prufer, ∃ n, x ∈ Pn n := by
    intro x
    obtain ⟨n, hn⟩ := x.2
    refine ⟨n, (mem n x).2 (Subtype.ext ?_)⟩
    rw [AddSubmonoidClass.coe_nsmul, ZeroMemClass.coe_zero]
    exact hn
  have inf : Infinite Prufer := by
    let y : ℕ → AddCircle (1 : ℚ) := fun n => ((1 / 2 ^ n : ℚ) : AddCircle (1 : ℚ))
    have ord : ∀ n, addOrderOf (y n) = 2 ^ n := by
      intro n
      have := AddCircle.addOrderOf_period_div (p := (1 : ℚ)) (n := 2 ^ n) (Nat.two_pow_pos n)
      simpa [y] using this
    let z : ℕ → Prufer := fun n => ⟨y n, n, (ord n) ▸ addOrderOf_nsmul_eq_zero (y n)⟩
    refine Infinite.of_injective z (fun a b h => ?_)
    have e : y a = y b := congrArg Subtype.val h
    exact Nat.pow_right_injective le_rfl ((ord a).symm.trans (e ▸ ord b))
  refine not_bounded _ Pn mono fin union (fun h => ?_)
  exact Set.infinite_univ (α := Prufer) h

/-- x.grp.order.zorn.02.solution, parts (a) to (h). -/
theorem chains_of_subgroups.{u, v} :
    ChainsBounded {H : AddSubgroup (ℤ × ℤ) | H ≠ ⊤} ∧
    ¬ ChainsBounded {H : AddSubgroup ℚ | H ≠ ⊤} ∧
    ¬ ChainsBounded {H : AddSubgroup Prufer | (H : Set Prufer).Finite} ∧
    (∀ (G : Type u) [Group G], ChainsBounded {H : Subgroup G | IsMulCommutative H}) ∧
    ¬ ChainsBounded {H : AddSubgroup ℚ | IsAddCyclic H} ∧
    (∀ (G : Type u) [Group G] (x : G), ChainsBounded {H : Subgroup G | x ∉ H}) ∧
    ¬ ChainsBounded {H : AddSubgroup ℚ | AddSubgroup.FG H} ∧
    (∀ (K : Type u) (V : Type v) [DivisionRing K] [AddCommGroup V] [Module K V],
      ChainsBounded {s : Set V | LinearIndepOn K id s}) := by
  have mem_sup : ∀ (G : Type u) [Group G] (C : Set (Subgroup G)), IsChain (· ≤ ·) C → C.Nonempty →
      ∀ x, x ∈ sSup C ↔ ∃ H ∈ C, x ∈ H := by
    intro G _ C hC hne x
    exact Subgroup.mem_sSup_of_directedOn hne hC.directedOn
  refine ⟨?_, ?_, prufer_not_bounded, ?_, ?_, ?_, ?_, ?_⟩
  · intro C hCF hC hne
    refine ⟨sSup C, fun htop => ?_, fun c hc => le_sSup hc⟩
    have mem : ∀ x : ℤ × ℤ, ∃ H ∈ C, x ∈ H := fun x =>
      (AddSubgroup.mem_sSup_of_directedOn hne hC.directedOn).1 (htop ▸ AddSubgroup.mem_top x)
    obtain ⟨H1, h1, m1⟩ := mem (1, 0)
    obtain ⟨H2, h2, m2⟩ := mem (0, 1)
    obtain ⟨K, hK, l1, l2⟩ := hC.directedOn H1 h1 H2 h2
    refine hCF hK (eq_top_iff.2 fun x _ => ?_)
    have : x = x.1 • (1, 0) + x.2 • (0, 1) := by ext <;> simp
    rw [this]
    exact K.add_mem (K.zsmul_mem (l1 m1) _) (K.zsmul_mem (l2 m2) _)
  · exact not_bounded _ Q Q_mono half_not_top Q_union (fun h => h rfl)
  · intro G _ C hCF hC hne
    refine ⟨sSup C, ?_, fun c hc => le_sSup hc⟩
    refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
    obtain ⟨H1, h1, m1⟩ := (mem_sup G C hC hne a).1 a.2
    obtain ⟨H2, h2, m2⟩ := (mem_sup G C hC hne b).1 b.2
    obtain ⟨K, hK, l1, l2⟩ := hC.directedOn H1 h1 H2 h2
    have : IsMulCommutative K := hCF hK
    have e := congrArg Subtype.val (mul_comm' (⟨a, l1 m1⟩ : K) ⟨b, l2 m2⟩)
    exact e
  · refine not_bounded _ Q Q_mono (fun n => ?_) Q_union rat_not_cyclic
    exact (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq _).2 ⟨_, rfl⟩
  · intro G _ x C hCF hC hne
    refine ⟨sSup C, fun h => ?_, fun c hc => le_sSup hc⟩
    obtain ⟨H, hH, hx⟩ := (mem_sup G C hC hne x).1 h
    exact hCF hH hx
  · refine not_bounded _ Q Q_mono (fun n => ?_) Q_union rat_not_fg
    exact (AddSubgroup.fg_iff _).2 ⟨{1 / (n.factorial : ℚ)},
      (AddSubgroup.zmultiples_eq_closure _).symm, Set.finite_singleton _⟩
  · intro K V _ _ _ C hCF hC _
    exact ⟨⋃₀ C, linearIndepOn_sUnion_of_directed hC.directedOn hCF,
      fun c hc => Set.subset_sUnion_of_mem hc⟩


end Arche.Lessons.Sol.L2.B37
