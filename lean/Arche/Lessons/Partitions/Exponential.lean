import Mathlib
import Arche.Lessons.Partitions.ExpLog

namespace Arche.Lessons.Partitions.Exponential
open PowerSeries Finset Classical
noncomputable section
variable {n k : ℕ}

abbrev Fiber {α β : Type} (f : α → β) (i : β) := {x // f x = i}
abbrev Slots (l : Fin k →₀ ℕ) := Σ i, Fin (l i)
abbrev Orders (f : Fin n → Fin k) (l : Fin k →₀ ℕ) :=
  ∀ i, Fiber f i ≃ Fin (l i)

def unpack (l : Fin k →₀ ℕ) (i : Fin k) :
    Fiber (Sigma.fst : Slots l → Fin k) i ≃ Fin (l i) where
  toFun x := x.property ▸ x.val.2
  invFun j := ⟨⟨i,j⟩,rfl⟩
  left_inv := by rintro ⟨⟨j,t⟩,rfl⟩; rfl
  right_inv _ := rfl

def pack (l : Fin k →₀ ℕ) (p : Σ f : Fin n → Fin k, Orders f l) :
    Fin n ≃ Slots l := (Equiv.sigmaFiberEquiv p.1).symm.trans (Equiv.sigmaCongrRight p.2)

lemma packBij (l : Fin k →₀ ℕ) : Function.Bijective (pack (n := n) l) := by
  constructor
  · rintro ⟨f,u⟩ ⟨g,v⟩ h
    have e : f = g := funext fun x => congrArg Sigma.fst (Equiv.congr_fun h x)
    subst g
    congr 1
    funext i
    ext ⟨x,hx⟩
    subst i
    exact congrArg Fin.val (Sigma.mk.inj (Equiv.congr_fun h x)).2.eq
  intro e
  let f := fun x => (e x).1
  let t (i : Fin k) : Fiber f i ≃ Fiber (Sigma.fst : Slots l → Fin k) i :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  refine ⟨⟨f,fun i => (t i).trans (unpack l i)⟩, ?_⟩
  ext x
  all_goals rfl

def sizes (f : Fin n → Fin k) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => Fintype.card (Fiber f i))

lemma size_mem (f : Fin n → Fin k) : sizes f ∈ finsuppAntidiag univ n := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma, Fintype.card_fin] at h
  exact mem_finsuppAntidiag.mpr ⟨h,subset_univ _⟩

lemma orderCount (f : Fin n → Fin k) (l : Fin k →₀ ℕ) :
    Fintype.card (Orders f l) = if sizes f = l then ∏ i, (l i).factorial else 0 := by
  split
  · rename_i h
    subst l
    rw [Fintype.card_pi]
    apply prod_congr rfl
    intro i _
    exact Fintype.card_equiv (Fintype.equivFin (Fiber f i))
  rename_i h
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun u => h ?_⟩
  ext i
  exact (Fintype.card_congr (u i)).trans (Fintype.card_fin _)

lemma multinom (l : Fin k →₀ ℕ) (hl : l ∈ finsuppAntidiag univ n) :
    n.factorial = ∑ f : Fin n → Fin k, Fintype.card (Orders f l) := by
  have e : Fin n ≃ Slots l := Classical.choice (Fintype.card_eq.mp (by
    simp [Slots,Fintype.card_sigma,(mem_finsuppAntidiag.mp hl).1]))
  have h := Fintype.card_congr (Equiv.ofBijective _ (packBij (n := n) l))
  rw [Fintype.card_sigma,Fintype.card_equiv e,Fintype.card_fin] at h
  exact h.symm

variable {R : Type*} [CommRing R] [Algebra ℚ R]
def invFact (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) : R :=
  algebraMap ℚ R (1 / n.factorial)
lemma cancelFact (j : ℕ) : (j.factorial:R) * invFact R j = 1 := by
  rw [invFact, ← map_natCast (algebraMap ℚ R), ← map_mul, mul_one_div_cancel (by positivity),map_one]

def egf (c : ℕ → R) : R⟦X⟧ := mk fun j => c j * invFact R j
def weight (c : ℕ → R) (f : Fin n → Fin k) := ∏ i, c (sizes f i)

/-- comb.partitions.exponential.proof step 1. Order the labels inside
each fiber to derive the multinomial factor. Empty fibers carry weight zero. -/
theorem ordered (c : ℕ → R) (n k : ℕ) :
    (n.factorial:R) * coeff n (egf c ^ k) = ∑ f : Fin n → Fin k, weight c f := by
  have e : egf c ^ k = ∏ _ : Fin k, egf c := by simp
  rw [e, coeff_prod, Finset.mul_sum]
  trans ∑ l ∈ finsuppAntidiag (univ : Finset (Fin k)) n,
    ∑ f : Fin n → Fin k, if sizes f = l then weight c f else 0
  · apply sum_congr rfl
    intro l hl
    rw [multinom l hl, Nat.cast_sum, Finset.sum_mul]
    apply sum_congr rfl
    intro f _
    rw [orderCount]
    split
    · rename_i h
      rw [← h, Nat.cast_prod, ← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      rw [egf, coeff_mk, mul_left_comm, cancelFact, mul_one]
    · simp
  rw [sum_comm]
  simp only [sum_ite_eq, size_mem, ↓reduceIte]

local instance partFinite : Finite (Setoid (Fin n)) :=
  Finite.of_injective (@Setoid.r (Fin n)) (by intro a b h; ext x y; exact iff_of_eq (congrFun (congrFun h x) y))
local instance partType : Fintype (Setoid (Fin n)) := Fintype.ofFinite _
abbrev Lab (s : Setoid (Fin n)) (k : ℕ) := Quotient s ≃ Fin k

def label (p : Σ s : Setoid (Fin n), Lab s k) :
    {f : Fin n → Fin k // Function.Surjective f} :=
  ⟨p.2 ∘ Quotient.mk p.1, p.2.surjective.comp Quotient.mk_surjective⟩

lemma labelBij (n k : ℕ) : Function.Bijective (label (n := n) (k := k)) := by
  constructor
  · rintro ⟨s,u⟩ ⟨t,v⟩ h
    have eq (x : Fin n) : u ⟦x⟧ = v ⟦x⟧ := congrFun (congrArg Subtype.val h) x
    have e : s = t := by
      ext x y
      rw [← Quotient.eq, ← Quotient.eq, ← u.injective.eq_iff, eq, eq, v.injective.eq_iff]
    subst t
    congr 1
    ext x
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective x
    exact congrArg Fin.val (eq x)
  rintro ⟨f,h⟩
  exact ⟨⟨Setoid.ker f,Setoid.quotientKerEquivOfSurjective f h⟩,rfl⟩

def blockWeight (c : ℕ → R) (s : Setoid (Fin n)) :=
  ∏ i : Quotient s, c (Fintype.card (Fiber (Quotient.mk s) i))

lemma forget (c : ℕ → R) (hc : c 0 = 0) (n k : ℕ) :
    (n.factorial:R) * coeff n (egf c ^ k) =
      ∑ s : Setoid (Fin n), (Fintype.card (Lab s k):R) * blockWeight c s := by
  rw [ordered, ← Fintype.sum_subtype_add_sum_subtype Function.Surjective,
    ← (Equiv.ofBijective _ (labelBij n k)).sum_comp, Fintype.sum_sigma]
  have zero : ∑ f : {f : Fin n → Fin k // ¬ Function.Surjective f}, weight c f.val = 0 := by
    apply sum_eq_zero
    rintro ⟨f,hf⟩ _
    unfold Function.Surjective at hf
    push Not at hf
    obtain ⟨i,hi⟩ := hf
    apply prod_eq_zero (mem_univ i)
    have z : sizes f i = 0 := by
      change Fintype.card (Fiber f i) = 0
      exact Fintype.card_eq_zero_iff.mpr ⟨fun x => hi x.val x.property⟩
    simp [z,hc]
  rw [zero, add_zero]
  apply sum_congr rfl
  intro s _
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← sum_const]
  apply sum_congr rfl
  intro u _
  symm
  apply Fintype.prod_equiv u
  intro i
  apply congrArg c
  change _ = Fintype.card (Fiber (u ∘ Quotient.mk s) (u i))
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight (fun x => u.injective.eq_iff.symm)

def total (c : ℕ → R) (n : ℕ) := ∑ s : Setoid (Fin n), blockWeight c s

lemma labels (s : Setoid (Fin n)) :
    ∑ k ∈ range (n+1), invFact R k * (Fintype.card (Lab s k):R) = 1 := by
  let j := Fintype.card (Quotient s)
  have hj : j ≤ n := (Fintype.card_quotient_le s).trans (Fintype.card_fin _).le
  rw [sum_eq_single_of_mem j (mem_range_succ_iff.mpr hj)]
  · rw [Fintype.card_equiv (Fintype.equivFin (Quotient s)), mul_comm]
    exact cancelFact j
  intro k _ h
  have z : Fintype.card (Lab s k) = 0 := Fintype.card_eq_zero_iff.mpr
    ⟨fun e => h ((Fintype.card_fin k).symm.trans (Fintype.card_congr e.symm))⟩
  simp [z]

/-- comb.partitions.exponential.proof. Label the classes of a partition
in k! ways and sum over k, including the empty set of blocks. -/
theorem exponential (c : ℕ → R) (hc : c 0 = 0) :
    egf (total c) = (exp R).subst (egf c) := by
  have hz : constantCoeff (egf c) = 0 := by simp [egf,hc]
  ext n
  rw [coeff_subst' (.of_constantCoeff_zero' hz),
    finsum_eq_sum_of_support_subset (s := range (n+1))]
  · have u : IsUnit (n.factorial:R) := IsUnit.of_mul_eq_one _ (cancelFact n)
    apply u.mul_left_cancel
    rw [egf, coeff_mk, mul_left_comm, cancelFact, mul_one, Finset.mul_sum]
    simp only [smul_eq_mul, coeff_exp]
    change total c n = ∑ k ∈ range (n+1), (n.factorial:R) * (invFact R k * coeff n (egf c ^ k))
    simp_rw [mul_left_comm (n.factorial:R) (invFact R _), forget c hc, Finset.mul_sum]
    rw [sum_comm]
    unfold total
    apply sum_congr rfl
    intro s _
    simp_rw [← mul_assoc, ← Finset.sum_mul, labels, one_mul]
  intro k hk
  by_contra hn
  simp only [mem_coe,mem_range] at hn
  exact hk (by simp [X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hz) k) n (by omega)])


section Examples
open SimpleGraph ExpLog
abbrev Block (s : Setoid (Fin n)) (i : Quotient s) := Fiber (Quotient.mk s) i
abbrev Conn (V : Type) := {G : SimpleGraph V // G.Connected}
def connectedCount (n : ℕ) : ℚ := Fintype.card (Conn (Fin n))
def graphs (n : ℕ) : ℚ := 2 ^ (n*(n-1)/2)

lemma graphCount (n : ℕ) : (Fintype.card (SimpleGraph (Fin n)) : ℚ) = graphs n := by
  let T := (⊤ : SimpleGraph (Fin n)).edgeFinset
  let e : SimpleGraph (Fin n) → ↥T.powerset := fun G =>
    ⟨G.edgeFinset,mem_powerset.mpr (edgeFinset_mono le_top)⟩
  have b : Function.Bijective e := by
    refine ⟨fun _ _ h => edgeFinset_inj.mp (congrArg Subtype.val h),?_⟩
    rintro ⟨s,h⟩
    refine ⟨fromEdgeSet s,Subtype.ext ?_⟩
    simp only [e]
    apply Finset.coe_injective
    have d : (s : Set (Sym2 (Fin n))) ⊆ Sym2.diagSetᶜ := by
      rw [← edgeSet_top, ← coe_edgeFinset]
      exact coe_subset.mpr (mem_powerset.mp h)
    rw [coe_edgeFinset,edgeSet_fromEdgeSet,sdiff_eq_left.mpr (Set.subset_compl_iff_disjoint_right.mp d)]
  rw [Fintype.card_congr (Equiv.ofBijective e b),Fintype.card_coe,card_powerset]
  unfold T
  rw [card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin,Nat.choose_two_right]
  simp [graphs]

lemma connCard {V : Type} [Fintype V] [DecidableEq V] :
    (Fintype.card (Conn V) : ℚ) = connectedCount (Fintype.card V) := by
  let e := Fintype.equivFin V
  let f : Conn V → Conn (Fin (Fintype.card V)) := fun G =>
    ⟨G.val.comap e.symm,(Iso.comap e.symm G.val).connected_iff.mpr G.property⟩
  unfold connectedCount
  congr 1
  apply Fintype.card_congr
  refine ⟨f,fun G => ⟨G.val.comap e,(Iso.comap e G.val).connected_iff.mpr G.property⟩,?_,?_⟩
  · intro G
    apply Subtype.ext
    ext x y
    change G.val.Adj (e.symm (e x)) (e.symm (e y)) ↔ _
    simp
  intro G
  apply Subtype.ext
  ext x y
  change G.val.Adj (e (e.symm x)) (e (e.symm y)) ↔ _
  simp

def restrictGraph (s : Setoid (Fin n))
    (G : Fiber (SimpleGraph.reachableSetoid (V := Fin n)) s) (i : Quotient s) :
    Conn (Block s i) := by
  let H := G.val.comap (Subtype.val : Block s i → Fin n)
  have link (x y : Fin n) : G.val.Reachable x y ↔ Quotient.mk s x = Quotient.mk s y := by
    rw [Quotient.eq]
    exact Setoid.ext_iff.mp G.property x y
  refine ⟨H,{ preconnected := ?_, nonempty := ?_ }⟩
  · rintro ⟨x,hx⟩ ⟨y,hy⟩
    have p := (link x y).mpr (hx.trans hy.symm)
    rw [reachable_iff_reflTransGen] at p
    induction p with
    | refl => exact Reachable.rfl
    | @tail y z _ edge ih =>
      have ey := ((link y z).mp edge.reachable).trans hy
      exact (ih ey).trans (Adj.reachable (G := H) (u := ⟨y,ey⟩) (v := ⟨z,hy⟩) edge)
  · obtain ⟨x,hx⟩ := Quotient.mk_surjective i
    exact ⟨⟨x,hx⟩⟩

lemma components (s : Setoid (Fin n)) : Function.Bijective (restrictGraph s) := by
  constructor
  · intro G H eq
    apply Subtype.ext
    ext x y
    by_cases h : Quotient.mk s x = Quotient.mk s y
    · exact iff_of_eq (congrArg (fun t : Conn (Block s (Quotient.mk s y)) =>
        t.val.Adj ⟨x,h⟩ ⟨y,rfl⟩) (congrFun eq _))
    exact iff_of_false (fun e => h (Quotient.sound ((Setoid.ext_iff.mp G.property x y).mp e.reachable)))
      (fun e => h (Quotient.sound ((Setoid.ext_iff.mp H.property x y).mp e.reachable)))
  intro B
  let G : SimpleGraph (Fin n) := {
    Adj := fun x y => ∃ i, ∃ hx : Quotient.mk s x = i, ∃ hy : Quotient.mk s y = i,
      (B i).val.Adj ⟨x,hx⟩ ⟨y,hy⟩
    symm := ⟨by rintro x y ⟨i,hx,hy,e⟩; exact ⟨i,hy,hx,e.symm⟩⟩
    loopless := ⟨by rintro x ⟨i,hx,hy,e⟩; exact e.ne rfl⟩ }
  have eq : G.reachableSetoid = s := by
    apply Setoid.ext
    intro x y
    change G.Reachable x y ↔ s.r x y
    constructor
    · rw [reachable_iff_reflTransGen]
      intro p
      induction p with
      | refl => exact s.refl _
      | tail _ h ih =>
        obtain ⟨i,hx,hy,_⟩ := h
        exact s.trans ih (Quotient.exact (hx.trans hy.symm))
    intro r
    let i := Quotient.mk s y
    let f : (B i).val →g G := ⟨Subtype.val, fun {u v} h => ⟨i,u.property,v.property,h⟩⟩
    exact ((B i).property.preconnected ⟨x,Quotient.sound r⟩ ⟨y,rfl⟩).map f
  refine ⟨⟨G,eq⟩,?_⟩
  funext i
  apply Subtype.ext
  ext x y
  change G.Adj x.val y.val ↔ _
  constructor
  · rintro ⟨j,hx,hy,h⟩
    obtain rfl := hx.symm.trans x.property
    exact h
  exact fun h => ⟨i,x.property,y.property,h⟩

lemma graphTotal : total connectedCount = graphs := by
  funext n
  rw [← graphCount,← Fintype.card_congr (Equiv.sigmaFiberEquiv
    (SimpleGraph.reachableSetoid (V := Fin n))),Fintype.card_sigma,Nat.cast_sum]
  apply sum_congr rfl
  intro s _
  rw [Fintype.card_congr (Equiv.ofBijective _ (components s)),Fintype.card_pi,Nat.cast_prod]
  exact prod_congr rfl (fun i _ => connCard.symm)

/-- comb.partitions.eg-exponential, connected graphs. Restrict a graph to
each component, then apply the logarithm to the exponential formula. -/
theorem graphLog : egf connectedCount = L (egf graphs) := by
  have z : connectedCount 0 = 0 := by
    have h : IsEmpty (Conn (Fin 0)) := ⟨fun G => G.property.nonempty.elim Fin.elim0⟩
    simp [connectedCount]
  rw [← graphTotal,exponential _ z]
  exact (ExpLog.inverse (D := (1:ℚ⟦X⟧)) (A := egf connectedCount)
    (by simp [egf,z]) (by simp)).2.2.1.symm

abbrev Inv (n : ℕ) := {f : Equiv.Perm (Fin n) // Function.Involutive f}
def invCount (n : ℕ) : ℚ := Fintype.card (Inv n)
def Small (s : Setoid (Fin n)) := ∀ i, Fintype.card (Block s i) ≤ 2

def orbit (f : Inv n) : {s : Setoid (Fin n) // Small s} := by
  let s : Setoid (Fin n) := {
    r := fun x y => x = y ∨ f.val x = y
    iseqv := ⟨fun _ => Or.inl rfl,by
      rintro x y (rfl|rfl)
      · exact Or.inl rfl
      · exact Or.inr (f.property x),by
      rintro x y z (rfl|rfl) h
      · exact h
      rcases h with rfl|rfl
      · exact Or.inr rfl
      exact Or.inl (f.property x).symm⟩ }
  refine ⟨s,?_⟩
  intro i
  by_contra! h
  obtain ⟨x,y,z,xy,xz,yz⟩ := Fintype.two_lt_card_iff.mp h
  have other (y : Block s i) (ne : x ≠ y) : f.val x.val = y.val :=
    (show x.val = y.val ∨ f.val x.val = y.val from
      Quotient.exact (x.property.trans y.property.symm)).resolve_left (fun e => ne (Subtype.ext e))
  exact yz (Subtype.ext ((other y xy).symm.trans (other z xz)))

lemma orbitBij (n : ℕ) : Function.Bijective (orbit (n := n)) := by
  constructor
  · intro f g h
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have e (y) : (x = y ∨ f.val x = y) ↔ (x = y ∨ g.val x = y) :=
      Setoid.ext_iff.mp (congrArg Subtype.val h) x y
    have u := (e (f.val x)).mp (Or.inr rfl)
    have v := (e (g.val x)).mpr (Or.inr rfl)
    grind
  rintro ⟨s,h⟩
  have pair (x : Fin n) : ∃ y, s.r x y ∧ ∀ z, s.r x z → z ≠ x → y = z := by
    by_cases q : ∃ y, s.r x y ∧ y ≠ x
    · obtain ⟨y,r,ne⟩ := q
      refine ⟨y,r,?_⟩
      intro z t nz
      by_contra yz
      apply (not_lt.mpr (h (Quotient.mk s x)))
      exact Fintype.two_lt_card_iff.mpr ⟨⟨x,rfl⟩,⟨y,(Quotient.sound r).symm⟩,
        ⟨z,(Quotient.sound t).symm⟩,fun e => ne (congrArg Subtype.val e.symm),
        fun e => nz (congrArg Subtype.val e.symm),fun e => yz (congrArg Subtype.val e)⟩
    exact ⟨x,s.refl _,fun z r ne => (q ⟨z,r,ne⟩).elim⟩
  choose f hf using pair
  have inv : Function.Involutive f := by
    intro x
    by_cases e : x = f x
    · exact (congrArg f e).symm.trans e.symm
    exact (hf (f x)).2 x (s.symm (hf x).1) e
  refine ⟨⟨⟨f,f,inv,inv⟩,inv⟩,Subtype.ext (Setoid.ext ?_)⟩
  intro x y
  change (x = y ∨ f x = y) ↔ s.r x y
  exact ⟨by rintro (rfl|rfl); exact s.refl _; exact (hf x).1,
    fun r => or_iff_not_imp_left.mpr fun ne => (hf x).2 y r (Ne.symm ne)⟩

def singlesPairs (i : ℕ) : ℚ := if 1 ≤ i ∧ i ≤ 2 then 1 else 0
def ones (i : ℕ) : ℚ := if i = 0 then 0 else 1
def bell (n : ℕ) : ℚ := Fintype.card (Setoid (Fin n))

lemma blockPos (s : Setoid (Fin n)) (i : Quotient s) : 0 < Fintype.card (Block s i) := by
  obtain ⟨x,h⟩ := Quotient.mk_surjective i
  exact Fintype.card_pos_iff.mpr ⟨⟨x,h⟩⟩

lemma invTotal : total singlesPairs = invCount := by
  funext n
  rw [invCount,Fintype.card_congr (Equiv.ofBijective _ (orbitBij n)),Fintype.card_subtype]
  have e (s : Setoid (Fin n)) : blockWeight singlesPairs s = if Small s then 1 else 0 := by
    split
    · rename_i h
      apply prod_eq_one
      intro i _
      exact ite_eq_left ⟨blockPos s i,h i⟩
    rename_i h
    unfold Small at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    apply prod_eq_zero (mem_univ i)
    exact ite_eq_right (fun q => (not_le.mpr hi) q.2)
  simp [total,e]

lemma bellTotal : total ones = bell := by
  funext n
  have e (s : Setoid (Fin n)) : blockWeight ones s = 1 :=
    prod_eq_one (fun i _ => ite_eq_right (blockPos s i).ne')
  simp [total,e,bell]

/-- comb.partitions.eg-exponential, set partitions and involutions.
Singletons and pairs are exactly the orbits of a self-inverse permutation. -/
theorem examples :
    egf bell = E (exp ℚ - 1) ∧ egf invCount = E (X + C (1/2:ℚ) * X^2) := by
  have e : egf ones = exp ℚ - 1 := by
    ext j
    by_cases h : j = 0 <;> simp [egf,ones,invFact,h,coeff_one]
  have p : egf singlesPairs = X + C (1/2:ℚ) * X^2 := by
    ext j
    by_cases h : j ≤ 2
    · interval_cases j <;> norm_num [egf,singlesPairs,invFact,coeff_X,coeff_X_pow,Nat.factorial]
    simp [egf,singlesPairs,h,coeff_X,coeff_X_pow,show j ≠ 1 by omega,show j ≠ 2 by omega]
  constructor
  · rw [← bellTotal,exponential _ (by rfl),e];rfl
  · rw [← invTotal,exponential _ (by norm_num [singlesPairs]),p];rfl

lemma derivCoeff (a : ℕ → ℚ) (j : ℕ) :
    coeff j (derivative (egf a)) = a (j+1) / j.factorial := by
  rw [coeff_derivative,egf,coeff_mk,invFact,Nat.factorial_succ]
  simp only [Algebra.algebraMap_self,RingHom.id_apply,Nat.cast_mul,Nat.cast_add_one]
  field_simp

lemma initial (a : ℕ → ℚ) (p : ℚ⟦X⟧) (h : egf a = E p) (z : constantCoeff p = 0) :
    a 0 = 1 := by
  have t := congrArg constantCoeff h
  rw [ec z] at t
  simpa [egf,invFact] using t

/-- comb.partitions.eg-exponential. Differentiate the involution series
and compare coefficients, separating the constant term. -/
theorem involutions :
    derivative (egf invCount) = (1 + X) * egf invCount ∧
    (∀ n, invCount (n+2) = invCount (n+1) + (n+1:ℚ)*invCount n) ∧
    [invCount 0,invCount 1,invCount 2,invCount 3,invCount 4,invCount 5] =
      [1,1,2,4,10,26] := by
  have d : derivative (egf invCount) = (1 + X) * egf invCount := by
    rw [examples.2,de (by simp),map_add,derivative_X,derivative_C_mul_X_sq]
    norm_num [mul_comm]
  have r (n : ℕ) : invCount (n+2) = invCount (n+1) + (n+1:ℚ)*invCount n := by
    have t := congrArg (coeff (n+1)) d
    rw [derivCoeff,add_mul,one_mul,map_add,coeff_succ_X_mul] at t
    simp only [egf,coeff_mk,invFact,Algebra.algebraMap_self,RingHom.id_apply,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one] at t
    field_simp at t
    linarith
  have z := initial _ _ examples.2 (by simp)
  have one := congrArg (coeff 0) d
  rw [derivCoeff,add_mul,one_mul,map_add,coeff_zero_X_mul] at one
  norm_num [egf,invFact,z] at one
  refine ⟨d,r,?_⟩
  norm_num [r 3,r 2,r 1,r 0,one,z]

/-- comb.partitions.eg-exponential. The first Bell numbers follow by
coefficient extraction from the exponential of exp X minus one. -/
theorem bellNumbers : [bell 0,bell 1,bell 2,bell 3,bell 4] = [1,1,2,5,15] := by
  have z := initial _ _ examples.1 (by simp)
  have d : derivative (egf bell) = egf bell * exp ℚ := by
    rw [examples.1,de (by simp),map_sub,derivative_exp,derivative_one,sub_zero]
  have step (j : ℕ) := congrArg (coeff j) d
  simp only [derivCoeff,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk] at step
  simp only [egf,coeff_mk,
    coeff_exp,invFact,Algebra.algebraMap_self,RingHom.id_apply] at step
  have a := step 0
  have b := step 1
  have c := step 2
  have f := step 3
  norm_num [sum_range_succ,Nat.factorial,z] at a b c f
  simp only [List.cons.injEq, and_true]
  refine ⟨z,?_ ,?_,?_,?_⟩ <;> linarith

/-- comb.partitions.eg-exponential. The component identity at three
vertices leaves four connected labeled graphs. -/
theorem three :
    graphs 3 = connectedCount 3 + 3*connectedCount 2*connectedCount 1 + connectedCount 1^3 ∧
    connectedCount 3 = 4 := by
  have z : connectedCount 0 = 0 := by
    have h : IsEmpty (Conn (Fin 0)) := ⟨fun G => G.property.nonempty.elim Fin.elim0⟩
    simp [connectedCount]
  have e : egf graphs = E (egf connectedCount) := by
    rw [← graphTotal,exponential _ z]; rfl
  have d : derivative (egf graphs) = egf graphs * derivative (egf connectedCount) := by
    rw [e,de (by simp [egf,z])]
  have step (j : ℕ) := congrArg (coeff j) d
  simp only [derivCoeff,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk] at step
  have a := step 0
  have b := step 1
  have c := step 2
  norm_num [egf,graphs,invFact,sum_range_succ,Nat.factorial] at a b c
  have h : connectedCount 1 = 1 := by linarith
  have t : connectedCount 2 = 1 := by linarith
  norm_num [graphs,h,t]
  constructor <;> linarith


-- None is the triangle. A vertex specifies the middle of a path.
def shape (c : Option (Fin 3)) : Conn (Fin 3) := by
  let G : SimpleGraph (Fin 3) := {
    Adj := fun x y => x ≠ y ∧ (c = none ∨ c = some x ∨ c = some y)
    symm := ⟨by intro x y h; exact ⟨Ne.symm h.1,by tauto⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  let m := c.getD 0
  have path (x) : G.Reachable x m := by
    by_cases h : x = m
    · rw [h]
    apply Adj.reachable
    exact ⟨h,by cases c <;> simp [m]⟩
  exact ⟨G,{ preconnected := fun x y => (path x).trans (path y).symm }⟩

/-- comb.partitions.eg-exponential. The triangle and three paths exhaust
the four connected labeled graphs on three vertices. -/
theorem shapes : Function.Bijective shape := by
  have distinct : ∀ c d : Option (Fin 3),
      (∀ x y : Fin 3, (x ≠ y ∧ (c = none ∨ c = some x ∨ c = some y)) ↔
        (x ≠ y ∧ (d = none ∨ d = some x ∨ d = some y))) → c = d := by decide
  have h : Function.Injective shape := fun c d e =>
    distinct c d (fun x y => iff_of_eq (congrArg (fun G : Conn (Fin 3) => G.val.Adj x y) e))
  have card : Fintype.card (Conn (Fin 3)) = 4 := by
    have := three.2
    unfold connectedCount at this
    exact_mod_cast this
  exact (Fintype.bijective_iff_injective_and_card shape).mpr ⟨h,by simp [card]⟩

/-- comb.partitions.eg-exponential. The three generating functions,
the involution recurrence, the initial values and the three-vertex classification. -/
theorem exampleCertificate :
    egf bell = E (exp ℚ - 1) ∧
    [bell 0,bell 1,bell 2,bell 3,bell 4] = [1,1,2,5,15] ∧
    egf invCount = E (X + C (1/2:ℚ) * X^2) ∧
    derivative (egf invCount) = (1 + X) * egf invCount ∧
    (∀ n, invCount (n+2) = invCount (n+1) + (n+1:ℚ)*invCount n) ∧
    [invCount 0,invCount 1,invCount 2,invCount 3,invCount 4,invCount 5] =
      [1,1,2,4,10,26] ∧
    egf connectedCount = L (egf graphs) ∧
    graphs 3 = connectedCount 3 + 3*connectedCount 2*connectedCount 1 + connectedCount 1^3 ∧
    connectedCount 3 = 4 ∧ Function.Bijective shape :=
  ⟨examples.1,bellNumbers,examples.2,involutions.1,involutions.2.1,involutions.2.2,
    graphLog,three.1,three.2,shapes⟩
end Examples
end
end Arche.Lessons.Partitions.Exponential
