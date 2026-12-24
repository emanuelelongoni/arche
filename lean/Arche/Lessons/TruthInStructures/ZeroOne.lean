import Mathlib
namespace Arche.Lessons.TruthInStructures.ZeroOne
open FirstOrder FirstOrder.Language Filter Finset
open scoped Classical Topology
noncomputable section

abbrev Edge (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}
abbrev Space (n : ℕ) := Edge n → Bool
variable {n l k : ℕ}

def graph (g : Space n) : SimpleGraph (Fin n) where
  Adj x y := ∃ h : x ≠ y, g ⟨s(x,y), mt Sym2.mk_isDiag_iff.mp h⟩ = true
  symm := by
    constructor
    intro x y
    rintro ⟨h, hg⟩
    refine ⟨h.symm, ?_⟩
    convert hg using 2
    exact Subtype.ext Sym2.eq_swap
  loopless := ⟨fun x ⟨h,_⟩ => h rfl⟩

lemma spaceCard (n : ℕ) : Fintype.card (Space n) = 2 ^ n.choose 2 := by
  unfold Space Edge
  rw [Fintype.card_fun, Fintype.card_bool, Sym2.card_subtype_not_diag, Fintype.card_fin]

def share {Ω : Type} [Fintype Ω] (p : Ω → Prop) : ℝ :=
  (↑(univ.filter p).card : ℝ) / Fintype.card Ω

lemma unionBound {Ω ι : Type} [Fintype Ω] [Fintype ι] (p : Ω → Prop) (q : ι → Ω → Prop)
    (cover : ∀ a, p a → ∃ i, q i a) :
    share p ≤ ∑ i, share (q i) := by
  unfold share
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have sub : univ.filter p ⊆ univ.biUnion (fun i => univ.filter (q i)) := by
    intro a ha
    obtain ⟨i,hi⟩ := cover a (mem_filter.mp ha).2
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  exact_mod_cast (card_le_card sub).trans card_biUnion_le

-- Split off the independent rows of bits belonging to the candidate vertices.
lemma miss {X : Type} [Fintype X] (e : X × Fin l ↪ Edge n) (b : Fin l → Bool) :
    share (fun g : Space n => ∀ x, (fun i => g (e (x,i))) ≠ b) ≤
      (1 - 1 / (2:ℝ)^l) ^ Fintype.card X := by
  let C := ↥((Set.range e)ᶜ : Set (Edge n))
  let split : (X × Fin l) ⊕ C ≃ Edge n :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl C)).trans
      (Equiv.Set.sumCompl (Set.range e))
  let E : Space n ≃ (X → Fin l → Bool) × (C → Bool) :=
    (Equiv.arrowCongr split.symm (Equiv.refl Bool)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.refl _)))
  let D := {v : Fin l → Bool // ¬ v = b}
  let p := fun g : Space n => ∀ x, (fun i => g (e (x,i))) ≠ b
  let : DecidablePred p := Classical.decPred p
  let S := univ.filter p
  let pack : ↥S → (X → D) × (C → Bool) :=
    fun g => (fun x => ⟨(E g.val).1 x, (mem_filter.mp g.property).2 x⟩, (E g.val).2)
  have inj : Function.Injective pack := by
    intro g h eq
    apply Subtype.ext
    apply E.injective
    exact Prod.ext (funext fun x => congrArg (fun z => (z.1 x).val) eq)
      (congrArg (fun z : (X → D) × (C → Bool) => z.2) eq)
  have cd : Fintype.card D = 2^l - 1 := by
    unfold D
    rw [Fintype.card_subtype_compl (· = b)]
    simp
  have num := Fintype.card_le_of_injective pack inj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, cd] at num
  have den := Fintype.card_congr E
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at den
  change (S.card : ℝ) / Fintype.card (Space n) ≤ _
  rw [Fintype.card_fun, Fintype.card_bool, den]
  apply (div_le_iff₀ (by positivity)).mpr
  push_cast
  have bound : (S.card : ℝ) ≤ ((2:ℝ)^l - 1)^Fintype.card X * 2^Fintype.card C := by
    rw [Fintype.card_fun, Fintype.card_bool] at num
    have := Nat.cast_le (α := ℝ) |>.mpr num
    push_cast [Nat.cast_sub (show 1 ≤ 2^l by exact Nat.one_le_pow _ _ (by decide))] at this
    exact this
  refine bound.trans_eq ?_
  rw [← mul_assoc, ← mul_pow, sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)]

abbrev Pattern (n k : ℕ) := Σ l : Fin (k+1), (Fin l.val ↪ Fin n) × (Fin l.val → Bool)
lemma number (n k : ℕ) : Fintype.card (Pattern n k) ≤ (n+1)^k * 2^k := by
  rw [Fintype.card_sigma]
  have sum : ∑ i ∈ range (k+1), n^i ≤ (n+1)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ', pow_succ]
      simp only [pow_succ, ← sum_mul, pow_zero]
      nlinarith [Nat.one_le_pow k (n+1) (by omega), Nat.mul_le_mul_right n ih]
  refine le_trans ?_ (Nat.mul_le_mul_right _ sum)
  rw [← Fin.sum_univ_eq_sum_range, sum_mul]
  apply sum_le_sum
  intro i _
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ i.isLt)) 
  simpa using Fintype.card_le_of_injective (fun f : Fin i.val ↪ Fin n => (f : Fin i.val → Fin n))
    (fun _ _ h => DFunLike.coe_injective h)

abbrev Sent := Language.graph.Sentence
abbrev Vars (l : ℕ) := Empty ⊕ Fin l
def distinct (l : ℕ) : Language.graph.Formula (Vars l) :=
  Formula.iInf fun i : Fin l => Formula.iInf fun j : Fin l =>
    if i = j then ⊤ else
      (Term.equal (.var (Sum.inr i)) (.var (Sum.inr j))).not

def wanted (b : Fin l → Bool) (i : Fin l) :
    Language.graph.Formula (Vars l ⊕ Unit) :=
  let x : Language.graph.Term (Vars l ⊕ Unit) := .var (Sum.inr ())
  let y : Language.graph.Term (Vars l ⊕ Unit) := .var (Sum.inl (Sum.inr i))
  let edge := adj.formula₂ x y
  (x.equal y).not ⊓ (if b i then edge else edge.not)

def request (b : Fin l → Bool) : Sent :=
  Formula.iAlls (Fin l) ((distinct l).imp (Formula.iExs Unit (Formula.iInf (wanted b))))

def TrueIn {V : Type} (G : SimpleGraph V) (φ : Sent) : Prop :=
  let _ := G.structure
  V ⊨ φ

lemma meaning {V : Type} (G : SimpleGraph V) (b : Fin l → Bool) :
    TrueIn G (request b) ↔ ∀ a : Fin l ↪ V,
      ∃ x : V, ∀ i, x ≠ a i ∧ (G.Adj x (a i) ↔ b i = true) := by
  let _ := G.structure
  have inj (v : Vars l → V) : (distinct l).Realize v ↔ Function.Injective (v ∘ Sum.inr) := by
    simp only [distinct, Formula.realize_iInf]
    constructor
    · intro h i j eq
      by_contra ne
      have hh := h i j
      simp [ne, Formula.Realize] at hh
      exact hh eq
    · intro h i j
      split
      · simp [Formula.Realize]
      · rename_i ne
        exact fun e => ne (h e)
  have single (v : Vars l ⊕ Unit → V) (i : Fin l) :
      (wanted b i).Realize v ↔ v (.inr ()) ≠ v (.inl (.inr i)) ∧
        (G.Adj (v (.inr ())) (v (.inl (.inr i))) ↔ b i = true) := by
    cases hb : b i <;> simp [wanted, hb, Formula.Realize] <;> rfl
  change (request b).Realize V ↔ _
  unfold request
  change Formula.Realize _ (default : Empty → V) ↔ _
  simp only [Formula.realize_iAlls, Formula.realize_imp, inj, Formula.realize_iExs,
    Formula.realize_iInf, single]
  constructor
  · intro h a
    obtain ⟨x,hx⟩ := h a a.injective
    exact ⟨x (),hx⟩
  · intro h v hv
    obtain ⟨x,hx⟩ := h ⟨v,hv⟩
    exact ⟨fun _ => x,hx⟩
def cross (a : Fin l ↪ Fin n) : ↥((Set.range a)ᶜ : Set (Fin n)) × Fin l ↪ Edge n where
  toFun p := ⟨s(p.1.val,a p.2), mt Sym2.mk_isDiag_iff.mp
    (fun h => p.1.property ⟨p.2,h.symm⟩)⟩
  inj' := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with h | h
    · exact Prod.ext (Subtype.ext h.1) (a.injective h.2)
    · exact False.elim (x.property ⟨j,h.1.symm⟩)

def fail (a : Fin l ↪ Fin n) (b : Fin l → Bool) (g : Space n) :=
  ∀ x, (fun i => g (cross a (x,i))) ≠ b

lemma cover (g : Space n) (b : Fin l → Bool) (h : ¬ TrueIn (graph g) (request b)) :
    ∃ a : Fin l ↪ Fin n, fail a b g := by
  rw [meaning] at h
  by_contra! no
  apply h
  intro a
  have hn := no a
  unfold fail at hn
  push Not at hn
  obtain ⟨x,hx⟩ := hn
  refine ⟨x.val, fun i => ?_⟩
  have ne : x.val ≠ a i := fun e => x.property ⟨i,e.symm⟩
  refine ⟨ne, ?_⟩
  rw [← hx]
  exact ⟨fun ⟨_,hg⟩ => hg, fun hg => ⟨ne,hg⟩⟩

def q (k : ℕ) := 1 - 1 / (2:ℝ)^k
lemma qpos (k : ℕ) : 0 ≤ q k :=
  sub_nonneg.mpr (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
lemma qlt (k : ℕ) : q k < 1 := sub_lt_self _ (by positivity)

lemma fixed (a : Fin l ↪ Fin n) (b : Fin l → Bool) (hl : l ≤ k) :
    share (fail a b) ≤ q k ^ (n-k) := by
  have u := miss (cross a) b
  rw [Fintype.card_compl_set, Fintype.card_range, Fintype.card_fin, Fintype.card_fin] at u
  have mono : q l ≤ q k := by
    apply sub_le_sub_left
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hl)
  exact u.trans ((pow_le_pow_left₀ (qpos _) mono _).trans
    (pow_le_pow_of_le_one (qpos k) (qlt k).le (by omega)))

def eps (k : ℕ) : Sent :=
  BoundedFormula.iInf fun j : Fin (k+1) =>
    BoundedFormula.iInf fun b : Fin j.val → Bool => request b

lemma eps_iff {V : Type} (G : SimpleGraph V) :
    TrueIn G (eps k) ↔ ∀ l ≤ k, ∀ b : Fin l → Bool, TrueIn G (request b) := by
  let _ := G.structure
  simp only [TrueIn, eps, Sentence.Realize, Formula.Realize, BoundedFormula.realize_iInf]
  exact ⟨fun h l hl => h ⟨l,by omega⟩, fun h j => h j.val (by omega)⟩

def bound (k n : ℕ) : ℝ := ((n:ℝ)+1)^k * 2^k * q k ^ (n-k)

lemma rare (k n : ℕ) :
    share (fun g : Space n => ¬ TrueIn (graph g) (eps k)) ≤ bound k n := by
  let bad := fun p : Pattern n k => fail p.2.1 p.2.2
  refine (unionBound _ bad ?_).trans ?_
  · intro g h
    rw [eps_iff] at h
    push Not at h
    obtain ⟨l,hl,b,hb⟩ := h
    obtain ⟨a,ha⟩ := cover g b hb
    exact ⟨⟨⟨l,by omega⟩,a,b⟩,ha⟩
  · refine (sum_le_sum (g := fun _ => q k ^ (n-k))
      (fun p _ => fixed p.2.1 p.2.2 (by omega))).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast number n k)
      (pow_nonneg (qpos k) _)
lemma decay (k : ℕ) : Tendsto (bound k) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat k]
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one k (qpos k) (qlt k)).const_mul
    (((k:ℝ)+2)^k * 2^k)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards with n
    unfold bound
    have := qpos k
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [bound, Nat.add_sub_cancel, Nat.cast_add]
    have a : (n:ℝ) + k + 1 ≤ (k+2 : ℝ) * n := by
      have u : (1:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    rw [← mul_assoc, mul_right_comm (((k:ℝ)+2)^k) (2^k) ((n:ℝ)^k), ← mul_pow ((k:ℝ)+2) (n:ℝ)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) a k) (by positivity))
      (pow_nonneg (qpos k) _)

def T : Language.graph.Theory := Theory.simpleGraph ∪ Set.range eps

lemma finiteUse (φ : Sent) (h : T ⊨ᵇ φ) :
    ∃ k, ∀ n : ℕ, 0 < n → ∀ g : Space n, TrueIn (graph g) (eps k) → TrueIn (graph g) φ := by
  obtain ⟨s,sub,ent⟩ := Theory.models_iff_finset_models.mp h
  have chooseK (ψ : ↥s) : ∃ i, ψ.val ∈ Theory.simpleGraph ∨ ψ.val = eps i := by
    rcases sub ψ.property with h | ⟨i,hi⟩
    · exact ⟨0,Or.inl h⟩
    · exact ⟨i,Or.inr hi.symm⟩
  choose j hj using chooseK
  refine ⟨univ.sup j, ?_⟩
  intro n hn g hg
  have : NeZero n := ⟨hn.ne'⟩
  let _ := (graph g).structure
  have : Fin n ⊨ (s : Language.graph.Theory) := by
    rw [Theory.model_iff]
    intro ψ hp
    rcases hj ⟨ψ,hp⟩ with u | u
    · exact Theory.realize_sentence_of_mem Theory.simpleGraph u
    · change ψ = _ at u
      rw [u]
      exact (eps_iff _).mpr fun l hl => (eps_iff _).mp hg l
        (hl.trans (le_sup (mem_univ _)))
  exact ent.realize_sentence (Fin n)

def prob (φ : Sent) (n : ℕ) := share (fun g : Space n => TrueIn (graph g) φ)

lemma complement {Ω : Type} [Fintype Ω] [Nonempty Ω] (p : Ω → Prop) :
    share (fun x => ¬ p x) = 1 - share p := by
  unfold share
  let : ∀ x, Decidable (¬ p x) := Classical.decPred _
  have h := card_filter_add_card_filter_not (s := univ) p
  rw [card_univ] at h
  rw [eq_sub_iff_add_eq, ← add_div, add_comm, ← Nat.cast_add, h, div_self (by positivity)]

lemma shareMono {Ω : Type} [Fintype Ω] {p q : Ω → Prop} (h : ∀ x, p x → q x) :
    share p ≤ share q := by
  unfold share
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, h x (mem_filter.mp hx).2⟩

lemma likely {φ : Sent} (h : T ⊨ᵇ φ) : Tendsto (prob φ) atTop (𝓝 1) := by
  obtain ⟨k,hk⟩ := finiteUse φ h
  have lim : Tendsto (fun n => 1 - prob φ n) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (decay k)
    · filter_upwards with n
      unfold prob
      rw [← complement]
      unfold share
      positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      unfold prob
      rw [← complement]
      exact le_trans (shareMono (fun g => mt (hk n hn g))) (rare k n)
  simpa using lim.const_sub 1

lemma dichotomy (complete : T.IsComplete) (R : T.ModelType.{0,0,0}) (φ : Sent) :
    (Tendsto (prob φ) atTop (𝓝 1) ∨ Tendsto (prob φ) atTop (𝓝 0)) ∧
    (Tendsto (prob φ) atTop (𝓝 1) ↔ R ⊨ φ) := by
  rw [complete.realize_sentence_iff φ R]
  by_cases h : T ⊨ᵇ φ
  · exact ⟨Or.inl (likely h), iff_of_true (likely h) h⟩
  have neg := likely ((complete.models_not_iff φ).mpr h)
  have comp : prob φ.not = fun n => 1 - prob φ n :=
    funext fun _ => complement _
  rw [comp] at neg
  have zero : Tendsto (prob φ) atTop (𝓝 0) := by simpa using neg.const_sub 1
  exact ⟨Or.inr zero, iff_of_false (fun u => one_ne_zero (tendsto_nhds_unique u zero)) h⟩

-- Standalone proof of the cited Vaught application. The same extension sentences
-- and countable back-and-forth are used in Vaught.lean.
open Cardinal
-- The extension property in the equivalent form of a prescribed neighbourhood on s.
def Extend {A : Type} (G : SimpleGraph A) :=
  ∀ s : Finset A, ∀ b : A → Prop, ∃ x ∉ s, ∀ y ∈ s, G.Adj x y ↔ b y

lemma model {A : Type} (G : SimpleGraph A) :
    (let _ := G.structure; A ⊨ T) ↔ Extend G := by
  let _ := G.structure
  rw [show T = Theory.simpleGraph ∪ Set.range eps from rfl, Theory.model_union_iff]
  constructor
  · intro h s b
    let e := (Fintype.equivFin ↥s).symm
    let a := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))
    let l := Fintype.card ↥s
    have h2 := h.2
    have hh := Theory.realize_sentence_of_mem (Set.range eps) (M := A) (Set.mem_range_self l)
    obtain ⟨x,hx⟩ := (meaning G _).mp ((eps_iff G).mp hh l le_rfl
      (fun i => decide (b (a i)))) a
    refine ⟨x, fun m => ?_, fun y m => ?_⟩
    · obtain ⟨i,hi⟩ := e.surjective ⟨x,m⟩
      exact (hx i).1 (congrArg Subtype.val hi).symm
    · obtain ⟨i,hi⟩ := e.surjective ⟨y,m⟩
      have eq : a i = y := congrArg Subtype.val hi
      simpa [eq] using (hx i).2
  · intro h
    refine ⟨inferInstance, ⟨?_⟩⟩
    rintro _ ⟨k,rfl⟩
    apply (eps_iff G).mpr
    intro l _ b
    apply (meaning G _).mpr
    intro a
    obtain ⟨x,fresh,hx⟩ := h (Finset.univ.image a) (fun y => ∃ i, a i = y ∧ b i = true)
    refine ⟨x, fun i => ?_⟩
    have m := Finset.mem_image_of_mem a (Finset.mem_univ i)
    exact ⟨fun eq => fresh (eq.symm ▸ m), (hx _ m).trans
      ⟨fun ⟨j,hj,hb⟩ => a.injective hj ▸ hb, fun hb => ⟨i,rfl,hb⟩⟩⟩

open Order
variable {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B}
abbrev Part (G : SimpleGraph A) (H : SimpleGraph B) :=
  {s : Finset (A × B) // ∀ p ∈ s, ∀ q ∈ s,
    (p.1 = q.1 ↔ p.2 = q.2) ∧ (G.Adj p.1 q.1 ↔ H.Adj p.2 q.2)}

def forth (h : Extend H) (a : A) : Order.Cofinal (Part G H) where
  carrier := {s | ∃ b, (a,b) ∈ s.val}
  isCofinal s := by
    by_cases m : ∃ b, (a,b) ∈ s.val
    · exact ⟨s,m,le_rfl⟩
    obtain ⟨b,hb,adjacent⟩ := h (s.val.image Prod.snd)
      (fun y => ∃ p ∈ s.val, p.2 = y ∧ G.Adj a p.1)
    have step (p : A × B) (hp : p ∈ s.val) :
        (a = p.1 ↔ b = p.2) ∧ (G.Adj a p.1 ↔ H.Adj b p.2) := by
      have u := Finset.mem_image_of_mem Prod.snd hp
      refine ⟨iff_of_false (fun e => m ⟨p.2, e.symm ▸ hp⟩)
        (fun e => hb (e.symm ▸ u)), ?_⟩
      rw [adjacent _ u]
      exact ⟨fun z => ⟨p,hp,rfl,z⟩,fun ⟨q,hq,e,z⟩ => (s.property q hq p hp).1.mpr e ▸ z⟩
    refine ⟨⟨insert (a,b) s.val, ?_⟩, ⟨b,Finset.mem_insert_self _ _⟩, Finset.subset_insert _ _⟩
    intro p hp q hq
    rw [Finset.mem_insert] at hp hq
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · simp
    · exact step q hq
    · simpa only [eq_comm, SimpleGraph.adj_comm] using step p hp
    · exact s.property p hp q hq

def rev (s : Part G H) : Part H G := by
  refine ⟨s.val.image Prod.swap, ?_⟩
  intro p hp q hq
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
  exact ⟨(s.property _ hu _ hv).1.symm,(s.property _ hu _ hv).2.symm⟩

def back (g : Extend G) (b : B) : Order.Cofinal (Part G H) where
  carrier := {s | ∃ a, (a,b) ∈ s.val}
  isCofinal s := by
    obtain ⟨t,⟨a,ha⟩,le⟩ := (forth g b).isCofinal (rev s)
    refine ⟨rev t, ⟨a, Finset.mem_image.mpr ⟨(b,a),ha,rfl⟩⟩, ?_⟩
    intro p hp
    exact Finset.mem_image.mpr ⟨p.swap, le (Finset.mem_image_of_mem _ hp),rfl⟩

lemma uniqueGraph [Countable A] [Countable B] (g : Extend G) (h : Extend H) :
    ∃ e : A ≃ B, ∀ x y, G.Adj x y ↔ H.Adj (e x) (e y) := by
  let D : A ⊕ B → Order.Cofinal (Part G H) := Sum.elim (forth h) (back g)
  let z : Part G H := ⟨∅,by simp⟩
  let _ := Encodable.ofCountable (A ⊕ B)
  let I := idealOfCofinals z D
  have total (x : A) : ∃ y, ∃ s ∈ I, (x,y) ∈ s.val := by
    obtain ⟨s,⟨y,m⟩,hs⟩ := cofinal_meets_idealOfCofinals z D (.inl x)
    exact ⟨y,s,hs,m⟩
  choose f witness using total
  have agree (x : A) (y : B) (t : Part G H) (ht : t ∈ I) (m : (x,y) ∈ t.val) :
      f x = y := by
    obtain ⟨s,hs,n⟩ := witness x
    obtain ⟨u,_,su,tu⟩ := I.directed _ hs _ ht
    exact (u.property _ (su n) _ (tu m)).1.mp rfl
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨s,⟨x,m⟩,hs⟩ := cofinal_meets_idealOfCofinals z D (.inr y)
    exact ⟨x,agree x y s hs m⟩
  have pair (x y : A) : (x = y ↔ f x = f y) ∧ (G.Adj x y ↔ H.Adj (f x) (f y)) := by
    obtain ⟨s,hs,n⟩ := witness x
    obtain ⟨t,ht,m⟩ := witness y
    obtain ⟨u,_,su,tu⟩ := I.directed _ hs _ ht
    exact u.property _ (su n) _ (tu m)
  exact ⟨_root_.Equiv.ofBijective f ⟨fun x y => (pair x y).1.mpr,onto⟩,fun x y => (pair x y).2⟩

lemma interpreted (M : T.ModelType.{0,0,0}) :
    let _ : M ⊨ Theory.simpleGraph := Theory.Model.mono M.is_model Set.subset_union_left
    Extend (simpleGraphOfStructure M) := by
  let _ : M ⊨ Theory.simpleGraph := Theory.Model.mono M.is_model Set.subset_union_left
  apply (model _).mp
  dsimp only
  rw [structure_simpleGraphOfStructure]
  exact M.is_model

lemma graphComplete (sat : T.IsSatisfiable) : T.IsComplete := by
  refine Cardinal.Categorical.isComplete.{0,0,0} ℵ₀ T ?cat le_rfl ?size sat ?inf
  case size =>
    have : Finite (Σ i, Language.graph.Relations i) := by
      exact Finite.of_surjective (fun _ : Unit => (⟨2, adj⟩ : Σ i, Language.graph.Relations i))
        (by rintro ⟨_, ⟨⟩⟩; exact ⟨(), rfl⟩)
    have : IsEmpty (Σ i, Language.graph.Functions i) := ⟨fun x => nomatch x.2⟩
    simp [Language.card]
    rw [← Cardinal.mk_sigma]
    exact (lt_aleph0_of_finite _).le
  case inf =>
    intro M
    apply Infinite.of_not_fintype
    intro h
    obtain ⟨x,hx,_⟩ := interpreted M Finset.univ (fun _ => False)
    exact hx (Finset.mem_univ _)
  case cat =>
    intro M N hm hn
    obtain ⟨_⟩ := denumerable_iff.mpr hm
    obtain ⟨_⟩ := denumerable_iff.mpr hn
    obtain ⟨e,he⟩ := uniqueGraph (interpreted M) (interpreted N)
    refine ⟨⟨e,(fun f => nomatch f),?_⟩⟩
    rintro _ ⟨⟩ x
    have eq : ![x 0,x 1] = x := by ext i; fin_cases i <;> rfl
    have eq' : ![e (x 0),e (x 1)] = e ∘ x := by ext i; fin_cases i <;> rfl
    have u := (he (x 0) (x 1)).symm
    simp only [simpleGraphOfStructure_adj, eq, eq'] at u
    exact u

/-- logic.models.zero-one.proof. For any graph with the extension property,
in particular the countable random graph, truth selects the limit. -/
theorem law {V : Type} (R : SimpleGraph V) (hr : Extend R) (φ : Sent) :
    (Tendsto (prob φ) atTop (𝓝 1) ∨ Tendsto (prob φ) atTop (𝓝 0)) ∧
    (Tendsto (prob φ) atTop (𝓝 1) ↔ TrueIn R φ) := by
  let _ := R.structure
  have : V ⊨ T := (model R).mpr hr
  obtain ⟨x,_⟩ := hr ∅ (fun _ => False)
  have : Nonempty V := ⟨x⟩
  exact dichotomy (graphComplete (Theory.Model.isSatisfiable V)) (Theory.ModelType.of T V) φ

end
end Arche.Lessons.TruthInStructures.ZeroOne
