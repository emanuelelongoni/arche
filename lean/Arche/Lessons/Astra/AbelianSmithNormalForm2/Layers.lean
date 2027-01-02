import Arche.Lessons.Astra.AbelianSmithNormalForm2.Shared
import Arche.Lessons.Astra.AbelianInvariantFactors1.Collect
import Arche.Lessons.Astra.AbelianSmithNormalForm1.Structure

namespace Arche.Lessons.Astra.AbelianSmithNormalForm2.Layers

open Shared Arche.Lessons.Astra.AbelianInvariantFactors1.Collect
open AddSubgroup Finset
noncomputable section

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] {s r t u p : ℕ}

abbrev mult (G : Type*) [AddCommGroup G] (n : ℕ) := (nsmulAddMonoidHom (α := G) n).range
def layer (G : Type*) [AddCommGroup G] (p k : ℕ) :=
  (mult G (p^(k+1))).relIndex (mult G (p^k))

lemma invariant (f : G ≃+ H) (p k : ℕ) : layer G p k = layer H p k := by
  unfold layer mult
  rw [← relIndex_map_map_of_injective (f := (f : G →+ H)) _ _ f.injective]
  simp [AddEquiv.map_range_nsmulAddMonoidHom]

lemma cyclic (m n : ℕ) : (mult (ZMod m) n).index = n.gcd m := by
  have gen : zmultiples (1 : ZMod m) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
    exact mem_zmultiples_iff.mpr ⟨z,by simp⟩
  have e : mult (ZMod m) n = zmultiples ((n : ℤ) • (1 : ZMod m)) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨z,rfl⟩ := ZMod.intCast_surjective y
      apply mem_zmultiples_iff.mpr
      refine ⟨z,?_⟩
      change _ = n • (z : ZMod m)
      simp [nsmul_eq_mul,zsmul_eq_mul,mul_comm]
    · intro hx
      obtain ⟨z,rfl⟩ := mem_zmultiples_iff.mp hx
      refine ⟨(z : ZMod m),?_⟩
      change n • (z : ZMod m) = _
      simp [nsmul_eq_mul,zsmul_eq_mul,mul_comm]
  rw [e,index_zmultiples_zsmul gen,ZMod.addOrderOf_one]
  simp [Int.gcd]

lemma total (s : ℕ) (d : Fin r → ℕ) (n : ℕ) :
    (mult (Model s d) n).index = n^s * ∏ i, n.gcd (d i) := by
  have e : mult (Model s d) n =
      (mult (Fin s → ℤ) n).prod (mult ((i : Fin r) → ZMod (d i)) n) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨⟨y.1,rfl⟩,⟨y.2,rfl⟩⟩
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      exact ⟨(a,b),Prod.ext ha hb⟩
  rw [e,index_prod,index_range_nsmul,Module.finrank_pi,Fintype.card_fin,index_eq_card,
    Nat.card_congr (QuotientAddGroup.addEquivPiModRangeNSMulAddMonoidHom
      (fun i => ZMod (d i)) n).toEquiv,Nat.card_pi]
  congr 1
  exact prod_congr rfl fun i _ => cyclic (d i) n

lemma gcdPower (hp : p.Prime) (k d : ℕ) (hd : d ≠ 0) :
    (p^k).gcd d = p^(min (d.factorization p) k) := by
  obtain ⟨a,_,e⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p^k) d)
  have f := congrArg (fun m : ℕ => m.factorization p) e
  simp only [Nat.factorization_gcd (pow_ne_zero k hp.ne_zero) hd,hp.factorization_pow,
    Finsupp.inf_apply,Finsupp.single_eq_same] at f
  rw [e,←f,min_comm]

def acc (d : Fin r → ℕ) (p k : ℕ) := ∑ i, min ((d i).factorization p) k

lemma formula (s : ℕ) (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) (hp : p.Prime) (k : ℕ) :
    layer (Model s d) p k = p ^ (s + layers d p k) := by
  have idx (j : ℕ) : (mult (Model s d) (p^j)).index = p^(j*s + acc d p j) := by
    rw [total,pow_add,pow_mul,acc,←Finset.prod_pow_eq_pow_sum]
    exact congrArg (_ * ·) (prod_congr rfl fun i _ => gcdPower hp j _ (hd i).ne')
  have step : acc d p (k+1) = acc d p k + layers d p k := by
    have e : layers d p k = ∑ i, if k < (d i).factorization p then 1 else 0 := by
      simp [layers,sum_boole]
    rw [e,acc,acc,←sum_add_distrib]
    exact sum_congr rfl fun i _ => by split_ifs <;> omega
  have le : mult (Model s d) (p^(k+1)) ≤ mult (Model s d) (p^k) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨p • x,by change p^k • p • x = p^(k+1) • x; rw [pow_succ,mul_smul]⟩
  apply mul_right_cancel₀ (show (mult (Model s d) (p^k)).index ≠ 0 by rw [idx]; exact pow_ne_zero _ hp.ne_zero)
  rw [layer,relIndex_mul_index le,idx,idx,step,←pow_add]
  congr 1
  ring

def Same (G H : Type*) [AddCommGroup G] [AddCommGroup H] :=
  ∀ p : ℕ, p.Prime → ∀ k, layer G p k = layer H p k

lemma readLayers (d : Fin r → ℕ) (e : Fin u → ℕ)
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i) (h : Same (Model s d) (Model t e)) :
    s = t ∧ ∀ p : ℕ, p.Prime → ∀ k, layers d p k = layers e p k := by
  have eq (p : ℕ) (hp : p.Prime) (k : ℕ) : s + layers d p k = t + layers e p k := by
    have a := h p hp k
    rw [formula s d hd hp,formula t e he hp] at a
    exact Nat.pow_right_injective hp.one_lt a
  let k := (∑ i, (d i).factorization 2) + ∑ j, (e j).factorization 2
  have kill {m : ℕ} (a : Fin m → ℕ) (le : ∑ i, (a i).factorization 2 ≤ k) :
      layers a 2 k = 0 := by
    have hi (i : Fin m) : ¬ k < (a i).factorization 2 := not_lt.mpr
      ((single_le_sum (f := fun i => (a i).factorization 2) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans le)
    simp [layers,hi]
  have st := eq 2 Nat.prime_two k
  rw [kill d (Nat.le_add_right _ _),kill e (Nat.le_add_left _ _),add_zero,add_zero] at st
  subst t
  exact ⟨rfl,fun p hp j => Nat.add_left_cancel (eq p hp j)⟩

lemma sortedEqual (d e : Fin r → ℕ) (hd : ∀ i, 0 < d i)
    (dd : ∀ i j, i ≤ j → d i ∣ d j) (he : ∀ i, 0 < e i) (de : ∀ i j, i ≤ j → e i ∣ e j)
    (h : ∀ p : ℕ, p.Prime → ∀ k, layers d p k = layers e p k) : d = e := by
  have read (a : Fin r → ℕ) (ha : ∀ i, 0 < a i) (chain : ∀ i j, i ≤ j → a i ∣ a j)
      (p k : ℕ) (i : Fin r) : k < (a i).factorization p ↔ i.rev.val < layers a p k := by
    have mono {i j : Fin r} (le : i ≤ j) : (a i).factorization p ≤ (a j).factorization p :=
      (Nat.factorization_le_iff_dvd (ha i).ne' (ha j).ne').mpr (chain _ _ le) p
    unfold layers
    constructor
    · intro hi
      have sub : Ici i ⊆ univ.filter (fun j => k < (a j).factorization p) :=
        fun j hj => mem_filter.mpr ⟨mem_univ _,hi.trans_le (mono (mem_Ici.mp hj))⟩
      have c := card_le_card sub
      rw [Fin.card_Ici] at c
      rw [Fin.val_rev]
      omega
    · contrapose!
      intro hi
      have sub : univ.filter (fun j => k < (a j).factorization p) ⊆ Ioi i := by
        intro j hj
        exact mem_Ioi.mpr (lt_of_not_ge fun l => (mem_filter.mp hj).2.not_ge ((mono l).trans hi))
      have c := card_le_card sub
      rw [Fin.card_Ioi] at c
      rw [Fin.val_rev]
      omega
  funext i
  apply Nat.eq_of_factorization_eq' (hd i).ne' (he i).ne'
  ext p
  by_cases hp : p.Prime
  · have eq (k : ℕ) : k < (d i).factorization p ↔ k < (e i).factorization p := by
      rw [read d hd dd,read e he de,h p hp]
    exact le_antisymm (le_of_not_gt fun l => (lt_irrefl _ ((eq _).mp l)))
      (le_of_not_gt fun l => (lt_irrefl _ ((eq _).mpr l)))
  simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma recover (d : Fin r → ℕ) (e : Fin u → ℕ)
    (hd : ∀ i, 1 < d i) (dd : ∀ i j, i ≤ j → d i ∣ d j)
    (he : ∀ i, 1 < e i) (de : ∀ i j, i ≤ j → e i ∣ e j)
    (h : Same (Model s d) (Model t e)) :
    s = t ∧ (⟨r,d⟩ : Σ r, Fin r → ℕ) = ⟨u,e⟩ := by
  obtain ⟨st,eq⟩ := readLayers _ _ (fun i => Nat.zero_lt_of_lt (hd i))
    (fun i => Nat.zero_lt_of_lt (he i)) h
  obtain ⟨bd,p,hp,hpr⟩ := maxLength d hd dd
  obtain ⟨be,q,hq,hqs⟩ := maxLength e he de
  rw [eq p hp] at hpr
  rw [← eq q hq] at hqs
  have ru := le_antisymm (hpr.ge.trans (be p)) (hqs.ge.trans (bd q))
  cases ru
  have := sortedEqual d e (fun i => Nat.zero_lt_of_lt (hd i)) dd
    (fun i => Nat.zero_lt_of_lt (he i)) de eq
  subst e
  exact ⟨st,rfl⟩

theorem unique : Shared.Unique := by
  intro s t r u d e hd dd he de f
  exact recover _ _ hd dd he de (fun p _ k => invariant f p k)

theorem classify (G H : Type*) [AddCommGroup G] [AddCommGroup H]
    [Module.Finite ℤ G] [Module.Finite ℤ H] : Nonempty (G ≃+ H) ↔ Same G H := by
  constructor
  · rintro ⟨f⟩ p _ k
    exact invariant f p k
  intro h
  obtain ⟨_,_,_,s,r,d,_,_,_,hd,dd,_,⟨f⟩⟩ :=
    Arche.Lessons.Astra.AbelianSmithNormalForm1.Structure.diagonalise G
  obtain ⟨_,_,_,t,u,e,_,_,_,he,de,_,⟨g⟩⟩ :=
    Arche.Lessons.Astra.AbelianSmithNormalForm1.Structure.diagonalise H
  have q : Same (Model s d) (Model t e) := fun p hp k =>
    (invariant f p k).symm.trans ((h p hp k).trans (invariant g p k))
  obtain ⟨st,eq⟩ := recover _ _ hd dd he de q
  cases st
  cases eq
  exact ⟨f.trans g.symm⟩

end
end Arche.Lessons.Astra.AbelianSmithNormalForm2.Layers
