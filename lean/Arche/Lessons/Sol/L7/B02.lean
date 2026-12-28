import Arche.Lessons.GroupSeries.JordanHolder
import Arche.Lessons.GroupSeries.OrderFromFactors
import Mathlib

/-!
Certificates for the solutions of the exercises `x.grp.series.jordan-holder.03` to `.10`.
-/

namespace Arche.Lessons.Sol.L7.B02

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.JordanHolder
open Arche.Lessons.GroupSeries
open scoped ArithmeticFunction.Omega

universe u v

/-! ### Common tools -/

section Common

variable {G : Type u} [Group G] {G' : Type v} [Group G']

theorem card_factor (H K : Subgroup G) [(K.subgroupOf H).Normal] :
    Nat.card (Factor H K) = K.relIndex H := rfl

theorem factorIso_of_prime {H K : Subgroup G} {H' K' : Subgroup G'}
    (n : (K.subgroupOf H).Normal) (n' : (K'.subgroupOf H').Normal) (p : ℕ) [Fact p.Prime]
    (h : K.relIndex H = p) (h' : K'.relIndex H' = p) : FactorIso H K H' K' :=
  ⟨n, n', ⟨mulEquivOfPrimeCardEq (p := p) h h'⟩⟩

theorem relIndex_of_factorIso {H K : Subgroup G} {H' K' : Subgroup G'}
    (h : FactorIso H K H' K') : K.relIndex H = K'.relIndex H' := by
  obtain ⟨_, _, ⟨e⟩⟩ := h
  exact Nat.card_congr e.toEquiv

theorem relIndex_of_card {H K : Subgroup G} (h : K ≤ H) {a p : ℕ} (hK : Nat.card K = a)
    (hH : Nat.card H = a * p) (ha : 0 < a) : K.relIndex H = p := by
  have := Subgroup.relIndex_mul_relIndex ⊥ K H bot_le h
  rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, hK, hH] at this
  exact Nat.eq_of_mul_eq_mul_left ha this

theorem simple_of_relIndex {H K : Subgroup G} (n : (K.subgroupOf H).Normal) {p : ℕ}
    (hp : p.Prime) (h : K.relIndex H = p) :
    FactorHas (fun Q _ => IsSimpleGroup Q) H K := by
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨n, isSimpleGroup_of_prime_card (p := p) h⟩

theorem cyclic_of_relIndex {H K : Subgroup G} (n : (K.subgroupOf H).Normal) {p : ℕ}
    (hp : p.Prime) (h : K.relIndex H = p) : FactorHas (fun Q _ => IsCyclic Q) H K := by
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨n, isCyclic_of_prime_card (p := p) h⟩

theorem normal_of_relIndex_two {H K : Subgroup G} (h : K.relIndex H = 2) :
    (K.subgroupOf H).Normal := Subgroup.normal_of_index_eq_two h

theorem normal_bot (H : Subgroup G) : ((⊥ : Subgroup G).subgroupOf H).Normal := by
  rw [Subgroup.bot_subgroupOf]; infer_instance

theorem normal_top (K : Subgroup G) [K.Normal] : (K.subgroupOf (⊤ : Subgroup G)).Normal :=
  normal_of_normal inferInstance

/-- The series `⊤ ≥ A ≥ ⊥`. -/
def two (A : Subgroup G) : Series G where
  length := 2
  term := ![⊤, A, ⊥]
  first := rfl
  last := rfl
  step i := by fin_cases i <;> simp

/-- The series `⊤ ≥ A ≥ B ≥ ⊥`. -/
def three (A B : Subgroup G) (h : B ≤ A) : Series G where
  length := 3
  term := ![⊤, A, B, ⊥]
  first := rfl
  last := rfl
  step i := by
    fin_cases i
    · exact le_top
    · exact h
    · exact bot_le

theorem cyclicCard {H K : Subgroup G} (n : (K.subgroupOf H).Normal) (p : ℕ) (hp : p.Prime)
    (h : K.relIndex H = p) : FactorHas (fun Q _ => IsCyclic Q ∧ Nat.card Q = p) H K := by
  have := n
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨n, isCyclic_of_prime_card (p := p) h, h⟩

/-- A series whose steps have prime indices and are normal is a composition series. -/
theorem isComposition_of_prime (S : Series G)
    (h : ∀ i : Fin S.length, ((S.term i.succ).subgroupOf (S.term i.castSucc)).Normal ∧
      ((S.term i.succ).relIndex (S.term i.castSucc)).Prime) : S.IsComposition :=
  fun i => simple_of_relIndex (h i).1 (h i).2 rfl

/-- A finite set closed under the operations, as a subgroup. -/
def ofList [DecidableEq G] (L : Finset G) (h1 : (1 : G) ∈ L) (hm : ∀ a ∈ L, ∀ b ∈ L, a * b ∈ L)
    (hi : ∀ a ∈ L, a⁻¹ ∈ L) : Subgroup G where
  carrier := L
  one_mem' := h1
  mul_mem' ha hb := hm _ ha _ hb
  inv_mem' ha := hi _ ha

theorem card_ofList [DecidableEq G] (L : Finset G) (h1 hm hi) :
    Nat.card (ofList L h1 hm hi) = L.card := by
  change Nat.card L = L.card
  simp

theorem normal_of_le_zpowers {H K : Subgroup G} (x : G) (hK : K ≤ H)
    (hH : H ≤ Subgroup.zpowers x) : (K.subgroupOf H).Normal := by
  refine Arche.Lessons.GroupSeries.Tools.normal_iff.2 fun g hg k hk _ => ?_
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.1 (hH hg)
  obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.1 (hH (hK hk))
  have : g * k * g⁻¹ = k := by
    rw [← ha, ← hb, ← zpow_add, add_comm, zpow_add, mul_inv_cancel_right]
  rwa [this]

end Common

/-! ### Exercise 3 -/

section Three

abbrev C30 := Multiplicative (ZMod 30)

def U (k : ZMod 30) : Subgroup C30 := Subgroup.zpowers (Multiplicative.ofAdd k)

theorem card_U (k : ZMod 30) (n : ℕ) (hn : 0 < n)
    (h1 : (Multiplicative.ofAdd k) ^ n = 1)
    (h2 : ∀ m < n, 0 < m → (Multiplicative.ofAdd k) ^ m ≠ 1) : Nat.card (U k) = n := by
  rw [U, Nat.card_zpowers, orderOf_eq_iff hn]
  exact ⟨h1, h2⟩

theorem U2_card : Nat.card (U 2) = 15 := card_U 2 15 (by norm_num) (by decide) (by decide)
theorem U6_card : Nat.card (U 6) = 5 := card_U 6 5 (by norm_num) (by decide) (by decide)
theorem U3_card : Nat.card (U 3) = 10 := card_U 3 10 (by norm_num) (by decide) (by decide)
theorem U15_card : Nat.card (U 15) = 2 := card_U 15 2 (by norm_num) (by decide) (by decide)

theorem C30_card : Nat.card (⊤ : Subgroup C30) = 30 := by
  rw [Subgroup.card_top]
  exact Nat.card_zmod 30

theorem le62 : U 6 ≤ U 2 := Subgroup.zpowers_le.2
  (Subgroup.mem_zpowers_iff.2 ⟨3, by decide⟩)

theorem le153 : U 15 ≤ U 3 := Subgroup.zpowers_le.2
  (Subgroup.mem_zpowers_iff.2 ⟨5, by decide⟩)

def Sa : Series C30 := three (U 2) (U 6) le62
def Ta : Series C30 := three (U 3) (U 15) le153

theorem Sa_index : ∀ i : Fin 3,
    (Sa.term (Fin.succ (n := 3) i)).relIndex (Sa.term (Fin.castSucc (n := 3) i)) = ![2, 3, 5] i := by
  intro i
  fin_cases i
  · exact relIndex_of_card (a := 15) le_top U2_card C30_card (by norm_num)
  · exact relIndex_of_card (a := 5) le62 U6_card U2_card (by norm_num)
  · exact relIndex_of_card (a := 1) bot_le Subgroup.card_bot U6_card (by norm_num)

theorem Ta_index : ∀ i : Fin 3,
    (Ta.term (Fin.succ (n := 3) i)).relIndex (Ta.term (Fin.castSucc (n := 3) i)) = ![3, 5, 2] i := by
  intro i
  fin_cases i
  · exact relIndex_of_card (a := 10) le_top U3_card C30_card (by norm_num)
  · exact relIndex_of_card (a := 2) le153 U15_card U3_card (by norm_num)
  · exact relIndex_of_card (a := 1) bot_le Subgroup.card_bot U15_card (by norm_num)

/-- When all factors have prime order, a bijection shows equivalence exactly when it keeps
the orders. -/
theorem match_iff {G : Type u} [Group G] (S T : Series G) (n : ℕ)
    (hS : S.length = n) (hT : T.length = n) (s t : Fin n → ℕ)
    (nS : ∀ i : Fin S.length, ((S.term i.succ).subgroupOf (S.term i.castSucc)).Normal)
    (nT : ∀ i : Fin T.length, ((T.term i.succ).subgroupOf (T.term i.castSucc)).Normal)
    (iS : ∀ i : Fin S.length, (S.term i.succ).relIndex (S.term i.castSucc) = s (Fin.cast hS i))
    (iT : ∀ i : Fin T.length, (T.term i.succ).relIndex (T.term i.castSucc) = t (Fin.cast hT i))
    (hp : ∀ i, (s i).Prime) (i : Fin S.length) (j : Fin T.length) :
    FactorIso (S.term i.castSucc) (S.term i.succ) (T.term j.castSucc) (T.term j.succ) ↔
      t (Fin.cast hT j) = s (Fin.cast hS i) := by
  constructor
  · intro h
    rw [← iT, ← iS]
    exact (relIndex_of_factorIso h).symm
  · intro h
    have : Fact (s (Fin.cast hS i)).Prime := ⟨hp _⟩
    exact factorIso_of_prime (nS i) (nT j) (s (Fin.cast hS i)) (iS i) ((iT j).trans h)

/-- x.grp.series.jordan-holder.03.solution, part (a). -/
theorem cyclic_pair :
    Nat.card (U 2) = 15 ∧ Nat.card (U 6) = 5 ∧ Nat.card (U 3) = 10 ∧ Nat.card (U 15) = 2 ∧
    Sa.IsComposition ∧ Ta.IsComposition ∧
    (∀ i : Fin 3, FactorHas (fun Q _ => IsCyclic Q ∧ Nat.card Q = ![2, 3, 5] i)
      (Sa.term (Fin.castSucc (n := 3) i)) (Sa.term (Fin.succ (n := 3) i))) ∧
    (∀ i : Fin 3, FactorHas (fun Q _ => IsCyclic Q ∧ Nat.card Q = ![3, 5, 2] i)
      (Ta.term (Fin.castSucc (n := 3) i)) (Ta.term (Fin.succ (n := 3) i))) ∧
    ∀ σ : Fin 3 ≃ Fin 3, (∀ i : Fin 3, FactorIso
      (Sa.term (Fin.castSucc (n := 3) i)) (Sa.term (Fin.succ (n := 3) i))
      (Ta.term (Fin.castSucc (n := 3) (σ i))) (Ta.term (Fin.succ (n := 3) (σ i)))) ↔
        ⇑σ = ![2, 0, 1] := by
  have nS : ∀ i : Fin Sa.length, ((Sa.term i.succ).subgroupOf (Sa.term i.castSucc)).Normal :=
    fun _ => inferInstance
  have nT : ∀ i : Fin Ta.length, ((Ta.term i.succ).subgroupOf (Ta.term i.castSucc)).Normal :=
    fun _ => inferInstance
  have pS : ∀ i : Fin 3, (![2, 3, 5] i : ℕ).Prime := by
    intro i; fin_cases i <;> norm_num
  have pT : ∀ i : Fin 3, (![3, 5, 2] i : ℕ).Prime := by
    intro i; fin_cases i <;> norm_num
  refine ⟨U2_card, U6_card, U3_card, U15_card,
    isComposition_of_prime Sa fun i => ⟨nS i, ?_⟩,
    isComposition_of_prime Ta fun i => ⟨nT i, ?_⟩, fun i => ?_, fun i => ?_, fun σ => ?_⟩
  · exact (congrArg Nat.Prime (Sa_index i)).mpr (pS i)
  · exact (congrArg Nat.Prime (Ta_index i)).mpr (pT i)
  · exact cyclicCard (nS i) _ (pS i) (Sa_index i)
  · exact cyclicCard (nT i) _ (pT i) (Ta_index i)
  · have key := fun i => match_iff Sa Ta 3 rfl rfl ![2, 3, 5] ![3, 5, 2] nS nT Sa_index Ta_index
      pS i (σ i)
    refine (forall_congr' key).trans ?_
    change (∀ i : Fin 3, ![3, 5, 2] (σ i) = ![2, 3, 5] i) ↔ ⇑σ = ![2, 0, 1]
    clear key; revert σ; decide

abbrev D6 := DihedralGroup 6
open DihedralGroup

def Mb : Subgroup D6 := Subgroup.closure {r 2, sr 0}
def Db : Subgroup D6 := Subgroup.zpowers (r 2)
def Nb : Subgroup D6 := Subgroup.zpowers (r 1)
def Eb : Subgroup D6 := Subgroup.zpowers (r 3)

def Mlist : Finset D6 := {r 0, r 2, r 4, sr 0, sr 2, sr 4}

theorem Mb_eq : Mb = ofList Mlist (by decide) (by decide) (by decide) := by
  apply le_antisymm
  · rw [Mb, Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl <;> (change _ ∈ Mlist; decide)
  · intro x hx
    change x ∈ Mlist at hx
    have a : r 2 ∈ Mb := Subgroup.subset_closure (Set.mem_insert _ _)
    have b : sr 0 ∈ Mb := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    have c : (r 4 : D6) ∈ Mb := by
      rw [show (r 4 : D6) = r 2 * r 2 by decide]; exact mul_mem a a
    simp only [Mlist, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact a
    · exact c
    · exact b
    · rw [show (sr 2 : D6) = sr 0 * r 2 by decide]; exact mul_mem b a
    · rw [show (sr 4 : D6) = sr 0 * r 4 by decide]; exact mul_mem b c

theorem Mb_card : Nat.card Mb = 6 := by rw [Mb_eq, card_ofList]; decide

theorem card_zp (x : D6) (n : ℕ) (hn : 0 < n) (h1 : x ^ n = 1)
    (h2 : ∀ m < n, 0 < m → x ^ m ≠ 1) : Nat.card (Subgroup.zpowers x) = n := by
  rw [Nat.card_zpowers, orderOf_eq_iff hn]
  exact ⟨h1, h2⟩

theorem Db_card : Nat.card Db = 3 := card_zp _ 3 (by norm_num) (by decide) (by decide)
theorem Nb_card : Nat.card Nb = 6 := card_zp _ 6 (by norm_num) (by decide) (by decide)
theorem Eb_card : Nat.card Eb = 2 := card_zp _ 2 (by norm_num) (by decide) (by decide)
theorem D6_card : Nat.card (⊤ : Subgroup D6) = 12 := by
  rw [Subgroup.card_top, DihedralGroup.nat_card]

theorem DbMb : Db ≤ Mb :=
  Subgroup.zpowers_le.2 (Subgroup.subset_closure (Set.mem_insert _ _))
theorem DbNb : Db ≤ Nb :=
  Subgroup.zpowers_le.2 (Subgroup.mem_zpowers_iff.2 ⟨2, by decide⟩)
theorem EbNb : Eb ≤ Nb :=
  Subgroup.zpowers_le.2 (Subgroup.mem_zpowers_iff.2 ⟨3, by decide⟩)

def Sb : Series D6 := three Mb Db DbMb
def Tb : Series D6 := three Nb Eb EbNb

theorem MtopI : Mb.relIndex ⊤ = 2 := relIndex_of_card (a := 6) le_top Mb_card D6_card (by norm_num)
theorem NtopI : Nb.relIndex ⊤ = 2 := relIndex_of_card (a := 6) le_top Nb_card D6_card (by norm_num)
theorem DMI : Db.relIndex Mb = 2 := relIndex_of_card (a := 3) DbMb Db_card Mb_card (by norm_num)
theorem DNI : Db.relIndex Nb = 2 := relIndex_of_card (a := 3) DbNb Db_card Nb_card (by norm_num)
theorem ENI : Eb.relIndex Nb = 3 := relIndex_of_card (a := 2) EbNb Eb_card Nb_card (by norm_num)
theorem botDI : (⊥ : Subgroup D6).relIndex Db = 3 :=
  relIndex_of_card (a := 1) bot_le Subgroup.card_bot Db_card (by norm_num)
theorem botEI : (⊥ : Subgroup D6).relIndex Eb = 2 :=
  relIndex_of_card (a := 1) bot_le Subgroup.card_bot Eb_card (by norm_num)

theorem Sb_index : ∀ i : Fin 3,
    (Sb.term (Fin.succ (n := 3) i)).relIndex (Sb.term (Fin.castSucc (n := 3) i)) = ![2, 2, 3] i := by
  intro i
  fin_cases i
  · exact MtopI
  · exact DMI
  · exact botDI

theorem Tb_index : ∀ i : Fin 3,
    (Tb.term (Fin.succ (n := 3) i)).relIndex (Tb.term (Fin.castSucc (n := 3) i)) = ![2, 3, 2] i := by
  intro i
  fin_cases i
  · exact NtopI
  · exact ENI
  · exact botEI

theorem Sb_normal : ∀ i : Fin Sb.length,
    ((Sb.term i.succ).subgroupOf (Sb.term i.castSucc)).Normal := by
  intro i
  change Fin 3 at i
  fin_cases i
  · exact normal_of_relIndex_two MtopI
  · exact normal_of_relIndex_two DMI
  · exact normal_bot _

theorem Tb_normal : ∀ i : Fin Tb.length,
    ((Tb.term i.succ).subgroupOf (Tb.term i.castSucc)).Normal := by
  intro i
  change Fin 3 at i
  fin_cases i
  · exact normal_of_relIndex_two NtopI
  · exact normal_of_le_zpowers (r 1) EbNb le_rfl
  · exact normal_bot _

/-- x.grp.series.jordan-holder.03.solution, part (b), with the remarks on the diamond. -/
theorem dihedral_pair :
    Sb.IsComposition ∧ Tb.IsComposition ∧
    Nat.card Mb = 6 ∧ Nat.card Db = 3 ∧ Nat.card Nb = 6 ∧ Nat.card Eb = 2 ∧
    (∀ i : Fin 3, FactorHas (fun Q _ => IsCyclic Q ∧ Nat.card Q = ![2, 2, 3] i)
      (Sb.term (Fin.castSucc (n := 3) i)) (Sb.term (Fin.succ (n := 3) i))) ∧
    (∀ i : Fin 3, FactorHas (fun Q _ => IsCyclic Q ∧ Nat.card Q = ![2, 3, 2] i)
      (Tb.term (Fin.castSucc (n := 3) i)) (Tb.term (Fin.succ (n := 3) i))) ∧
    (∀ σ : Fin 3 ≃ Fin 3, (∀ i : Fin 3, FactorIso
      (Sb.term (Fin.castSucc (n := 3) i)) (Sb.term (Fin.succ (n := 3) i))
      (Tb.term (Fin.castSucc (n := 3) (σ i))) (Tb.term (Fin.succ (n := 3) (σ i)))) ↔
        (⇑σ = ![0, 2, 1] ∨ ⇑σ = ![2, 0, 1])) ∧
    (∃ σ τ : Fin 3 ≃ Fin 3, σ ≠ τ ∧ ⇑σ = ![0, 2, 1] ∧ ⇑τ = ![2, 0, 1]) ∧
    Mb ⊓ Nb = Db ∧ FactorIso ⊤ Mb Nb Db ∧ FactorIso ⊤ Nb Mb Db ∧
    FactorIso Nb Db Eb ⊥ ∧ FactorIso Db ⊥ Nb Eb := by
  have pS : ∀ i : Fin 3, (![2, 2, 3] i : ℕ).Prime := by
    intro i; fin_cases i <;> norm_num
  have pT : ∀ i : Fin 3, (![2, 3, 2] i : ℕ).Prime := by
    intro i; fin_cases i <;> norm_num
  have f2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have f3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have inf : Mb ⊓ Nb = Db := by
    refine le_antisymm (fun x hx => ?_) (le_inf DbMb DbNb)
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hx
    rw [Mb_eq] at h1
    change x ∈ Mlist at h1
    have a : r 2 ∈ Db := Subgroup.mem_zpowers _
    have nsr : ∀ i : ZMod 6, sr i ∉ Nb := by
      intro i h
      have : ∀ y ∈ Nb, ∃ j : ZMod 6, y = r j := by
        intro y hy
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
        exact ⟨_, DihedralGroup.r_one_zpow k⟩
      obtain ⟨j, hj⟩ := this _ h
      cases hj
    simp only [Mlist, Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact a
    · rw [show (r 4 : D6) = r 2 * r 2 by decide]; exact mul_mem a a
    · exact absurd h2 (nsr _)
    · exact absurd h2 (nsr _)
    · exact absurd h2 (nsr _)
  refine ⟨isComposition_of_prime Sb fun i => ⟨Sb_normal i, ?_⟩,
    isComposition_of_prime Tb fun i => ⟨Tb_normal i, ?_⟩, Mb_card, Db_card, Nb_card, Eb_card,
    fun i => ?_, fun i => ?_, fun σ => ?_, ?_, inf,
    factorIso_of_prime (normal_of_relIndex_two MtopI) (normal_of_relIndex_two DNI) 2 MtopI DNI,
    factorIso_of_prime (normal_of_relIndex_two NtopI) (normal_of_relIndex_two DMI) 2 NtopI DMI,
    factorIso_of_prime (normal_of_relIndex_two DNI) (normal_bot _) 2 DNI botEI,
    factorIso_of_prime (normal_bot _) (normal_of_le_zpowers (r 1) EbNb le_rfl) 3 botDI ENI⟩
  · exact (congrArg Nat.Prime (Sb_index i)).mpr (pS i)
  · exact (congrArg Nat.Prime (Tb_index i)).mpr (pT i)
  · exact cyclicCard (Sb_normal i) _ (pS i) (Sb_index i)
  · exact cyclicCard (Tb_normal i) _ (pT i) (Tb_index i)
  · have key := fun i => match_iff Sb Tb 3 rfl rfl ![2, 2, 3] ![2, 3, 2] Sb_normal Tb_normal
      Sb_index Tb_index pS i (σ i)
    refine (forall_congr' key).trans ?_
    change (∀ i : Fin 3, ![2, 3, 2] (σ i) = ![2, 2, 3] i) ↔ (⇑σ = ![0, 2, 1] ∨ ⇑σ = ![2, 0, 1])
    clear key; revert σ; decide
  · exact ⟨Equiv.ofBijective ![0, 2, 1] (Finite.injective_iff_bijective.1 (by decide)),
      Equiv.ofBijective ![2, 0, 1] (Finite.injective_iff_bijective.1 (by decide)),
      fun h => absurd (DFunLike.congr_fun h 0) (by decide), rfl, rfl⟩

/-- x.grp.series.jordan-holder.03.solution. -/
theorem sol03 : type_of% cyclic_pair ∧ type_of% dihedral_pair := ⟨cyclic_pair, dihedral_pair⟩

end Three

/-! ### Exercise 4 -/

section Four

open Matrix

set_option maxRecDepth 20000

abbrev GL23 := Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)

def SL : Subgroup GL23 := Matrix.GeneralLinearGroup.det.ker

def mk (a b c d a' b' c' d' : ZMod 3)
    (h1 : !![a, b; c, d] * !![a', b'; c', d'] = 1 := by decide)
    (h2 : !![a', b'; c', d'] * !![a, b; c, d] = 1 := by decide) : GL23 :=
  ⟨!![a, b; c, d], !![a', b'; c', d'], h1, h2⟩

def I1 : GL23 := 1
def mI : GL23 := mk 2 0 0 2 2 0 0 2
def J : GL23 := mk 0 2 1 0 0 1 2 0
def K : GL23 := mk 1 1 1 2 2 2 2 1

def Qlist : Finset GL23 :=
  {1, mI, J, mI * J, K, mI * K, J * K, mI * (J * K)}
def Jlist : Finset GL23 := {1, J, mI, mI * J}
def Zlist : Finset GL23 := {1, mI}

def Q : Subgroup GL23 := ofList Qlist (by decide) (by decide) (by decide)
def JJ : Subgroup GL23 := ofList Jlist (by decide) (by decide) (by decide)
def Z : Subgroup GL23 := ofList Zlist (by decide) (by decide) (by decide)

theorem Q_card : Nat.card Q = 8 := by rw [Q, card_ofList]; decide
theorem JJ_card : Nat.card JJ = 4 := by rw [JJ, card_ofList]; decide
theorem Z_card : Nat.card Z = 2 := by rw [Z, card_ofList]; decide

theorem JJ_eq : JJ = Subgroup.zpowers J := by
  apply le_antisymm
  · intro x hx
    change x ∈ Jlist at hx
    have a := Subgroup.mem_zpowers J
    have b : mI ∈ Subgroup.zpowers J := by
      rw [show mI = J * J by decide]; exact mul_mem a a
    simp only [Jlist, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact a
    · exact b
    · exact mul_mem b a
  · exact Subgroup.zpowers_le.2 (show J ∈ Jlist by decide)

theorem gl_card : Nat.card GL23 = 48 := by
  rw [Matrix.card_GL_field]
  simp [Fin.prod_univ_two, ZMod.card]

theorem det_surj : Function.Surjective
    (Matrix.GeneralLinearGroup.det : GL23 →* (ZMod 3)ˣ) := by
  intro u
  have : ∀ u : (ZMod 3)ˣ, u = 1 ∨ u = -1 := by decide
  rcases this u with rfl | rfl
  · exact ⟨1, map_one _⟩
  · refine ⟨mk 2 0 0 1 2 0 0 1, Units.ext ?_⟩
    rw [Matrix.GeneralLinearGroup.val_det_apply]
    change Matrix.det !![(2 : ZMod 3), 0; 0, 1] = -1
    rw [Matrix.det_fin_two_of]; decide

theorem SL_index : SL.relIndex ⊤ = 2 := by
  rw [Subgroup.relIndex_top_right, SL, Subgroup.index_ker,
    MonoidHom.range_eq_top.2 det_surj, Subgroup.card_top, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient]
  decide

theorem SL_card : Nat.card SL = 24 := by
  have := Subgroup.card_mul_index SL
  rw [gl_card, ← Subgroup.relIndex_top_right, SL_index] at this
  omega

theorem mem_SL (g : GL23) : g ∈ SL ↔ Matrix.det (g : Matrix (Fin 2) (Fin 2) (ZMod 3)) = 1 := by
  rw [SL, MonoidHom.mem_ker, Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]

theorem pow_four_entries : ∀ a b c d : ZMod 3, a * d - b * c = 1 → !![a, b; c, d] ^ 4 = 1 →
    !![a, b; c, d] ∈ Qlist.image (fun g : GL23 => (g : Matrix (Fin 2) (Fin 2) (ZMod 3))) := by
  decide +kernel

theorem Q_le : Q ≤ SL := by
  intro x hx
  rw [mem_SL]
  have : ∀ y ∈ Qlist, Matrix.det (y : Matrix (Fin 2) (Fin 2) (ZMod 3)) = 1 := by
    simp only [Matrix.det_fin_two]; decide
  exact this x hx

/-- `Q` is the set of elements of `SL` whose order divides `4`. -/
theorem mem_Q (g : GL23) : g ∈ Q ↔ g ∈ SL ∧ g ^ 4 = 1 := by
  constructor
  · intro h
    have : ∀ y ∈ Qlist, y ^ 4 = 1 := by decide
    exact ⟨Q_le h, this g h⟩
  · rintro ⟨h, h4⟩
    rw [mem_SL, Matrix.det_fin_two] at h
    have hm := Matrix.eta_fin_two (g : Matrix (Fin 2) (Fin 2) (ZMod 3))
    have h4' : (g : Matrix (Fin 2) (Fin 2) (ZMod 3)) ^ 4 = 1 := by
      rw [← Units.val_pow_eq_pow_val, h4, Units.val_one]
    rw [hm] at h4'
    have := pow_four_entries _ _ _ _ h h4'
    rw [← hm] at this
    obtain ⟨y, hy, e⟩ := Finset.mem_image.1 this
    obtain rfl : y = g := Units.ext e
    exact hy

theorem Q_normal_in_SL : (Q.subgroupOf SL).Normal := by
  refine Arche.Lessons.GroupSeries.Tools.normal_iff.2 fun g hg k hk _ => ?_
  rw [mem_Q] at hk ⊢
  refine ⟨mul_mem (mul_mem hg hk.1) (inv_mem hg), ?_⟩
  rw [conj_pow, hk.2, mul_one, mul_inv_cancel]

def quat : QuaternionGroup 2 →* GL23 where
  toFun x := match x with
    | .a i => J ^ (i : ZMod 4).val
    | .xa i => K * J ^ (i : ZMod 4).val
  map_one' := by decide
  map_mul' := by decide +kernel

theorem Q_quaternion : ∃ f : QuaternionGroup 2 →* GL23, Function.Injective f ∧ f.range = Q ∧
    f (.a 1) = J ∧ f (.xa 0) = K := by
  have inj : Function.Injective quat := by
    have : ∀ x y : QuaternionGroup 2, quat x = quat y → x = y := by decide +kernel
    exact fun x y => this x y
  have rng : quat.range = Q := by
    have le : quat.range ≤ Q := by
      rintro _ ⟨x, rfl⟩
      have : ∀ x : QuaternionGroup 2, quat x ∈ Qlist := by decide +kernel
      exact this x
    refine Subgroup.eq_of_le_of_card_ge le ?_
    rw [Q_card, ← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv, Nat.card_eq_fintype_card,
      QuaternionGroup.card]
  exact ⟨quat, inj, rng, by decide, by decide⟩

theorem JJ_le : JJ ≤ Q := by
  intro x hx
  have : ∀ y ∈ Jlist, y ∈ Qlist := by decide
  exact this x hx
theorem Z_le : Z ≤ JJ := by
  intro x hx
  have : ∀ y ∈ Zlist, y ∈ Jlist := by decide
  exact this x hx

def S4 : Series GL23 where
  length := 5
  term := ![⊤, SL, Q, JJ, Z, ⊥]
  first := rfl
  last := rfl
  step i := by
    fin_cases i
    · exact le_top
    · exact Q_le
    · exact JJ_le
    · exact Z_le
    · exact bot_le

theorem S4_index : ∀ i : Fin 5,
    (S4.term (Fin.succ (n := 5) i)).relIndex (S4.term (Fin.castSucc (n := 5) i))
      = ![2, 3, 2, 2, 2] i := by
  intro i
  fin_cases i
  · exact SL_index
  · exact relIndex_of_card (a := 8) Q_le Q_card SL_card (by norm_num)
  · exact relIndex_of_card (a := 4) JJ_le JJ_card Q_card (by norm_num)
  · exact relIndex_of_card (a := 2) Z_le Z_card JJ_card (by norm_num)
  · exact relIndex_of_card (a := 1) bot_le Subgroup.card_bot Z_card (by norm_num)

theorem S4_normal : ∀ i : Fin S4.length,
    ((S4.term i.succ).subgroupOf (S4.term i.castSucc)).Normal := by
  intro i
  change Fin 5 at i
  fin_cases i
  · exact normal_of_relIndex_two SL_index
  · exact Q_normal_in_SL
  · exact normal_of_relIndex_two (S4_index 2)
  · exact normal_of_relIndex_two (S4_index 3)
  · exact normal_bot _

/-- x.grp.series.jordan-holder.04.solution. -/
theorem gl2F3 :
    Nat.card GL23 = 48 ∧
    Function.Surjective (Matrix.GeneralLinearGroup.det : GL23 →* (ZMod 3)ˣ) ∧
    SL.Normal ∧ SL.index = 2 ∧ Nat.card SL = 24 ∧
    (∀ g, g ∈ Q ↔ g ∈ SL ∧ g ^ 4 = 1) ∧
    (Q : Set GL23) = {1, mI, J, mI * J, K, mI * K, J * K, mI * (J * K)} ∧
    (J : Matrix (Fin 2) (Fin 2) (ZMod 3)) = !![0, -1; 1, 0] ∧
    (K : Matrix (Fin 2) (Fin 2) (ZMod 3)) = !![1, 1; 1, -1] ∧
    J ^ 2 = mI ∧ K ^ 2 = mI ∧ K * J = mI * (J * K) ∧
    (∃ f : QuaternionGroup 2 →* GL23, Function.Injective f ∧ f.range = Q ∧
      f (.a 1) = J ∧ f (.xa 0) = K) ∧
    (Q.subgroupOf SL).Normal ∧
    S4.term = ![⊤, SL, Q, Subgroup.zpowers J, Z, ⊥] ∧
    (Z : Set GL23) = {1, mI} ∧ (mI : Matrix (Fin 2) (Fin 2) (ZMod 3)) = -1 ∧
    Nat.card Q = 8 ∧ Nat.card (Subgroup.zpowers J) = 4 ∧ Nat.card Z = 2 ∧
    S4.IsComposition ∧
    (∀ i : Fin 5, FactorHas (fun F _ => IsCyclic F ∧ Nat.card F = ![2, 3, 2, 2, 2] i)
      (S4.term (Fin.castSucc (n := 5) i)) (S4.term (Fin.succ (n := 5) i))) ∧
    ∀ T : Series GL23, T.IsComposition → T.length = 5 ∧
      ∃ σ : Fin 5 ≃ Fin T.length, ∀ i : Fin 5,
        FactorHas (fun F _ => IsCyclic F ∧ Nat.card F = ![2, 3, 2, 2, 2] i)
          (T.term (σ i).castSucc) (T.term (σ i).succ) := by
  have prime : ∀ i : Fin 5, (![2, 3, 2, 2, 2] i : ℕ).Prime := by
    intro i; fin_cases i <;> norm_num
  have comp : S4.IsComposition := isComposition_of_prime S4 fun i =>
    ⟨S4_normal i, (congrArg Nat.Prime (S4_index i)).mpr (prime i)⟩
  refine ⟨gl_card, det_surj, by unfold SL; infer_instance, ?_, SL_card, mem_Q, ?_, by decide,
    by decide, by decide, by decide, by decide, Q_quaternion, Q_normal_in_SL, ?_, ?_, ?_, Q_card, ?_, Z_card, comp, fun i => ?_, fun T hT => ?_⟩
  · rw [← Subgroup.relIndex_top_right]; exact SL_index
  · change (Qlist : Set GL23) = _
    simp [Qlist]
  · rw [← JJ_eq]; rfl
  · change (Zlist : Set GL23) = _
    simp [Zlist]
  · change !![(2 : ZMod 3), 0; 0, 2] = -1
    decide
  · rw [← JJ_eq]; exact JJ_card
  · exact cyclicCard (S4_normal i) _ (prime i) (S4_index i)
  · obtain ⟨σ, hσ⟩ := (by_refinements S4 T comp hT).equivalent
    have len : T.length = 5 := (by_refinements S4 T comp hT).length_eq.symm
    refine ⟨len, σ, fun i => ?_⟩
    obtain ⟨_, n, ⟨e⟩⟩ := hσ i
    have hc : (T.term (σ i).succ).relIndex (T.term (σ i).castSucc) = ![2, 3, 2, 2, 2] i :=
      (relIndex_of_factorIso (hσ i)).symm.trans (S4_index i)
    exact cyclicCard n _ (prime i) hc

end Four

/-! ### Exercise 5 -/

section Five

/-- `G` has a composition series of length two whose factors have the prime orders `p`, `q`. -/
def HasTwo (G : Type u) [Group G] (p q : ℕ) : Prop :=
  ∃ A : Subgroup G, A.Normal ∧ A.relIndex ⊤ = p ∧ (⊥ : Subgroup G).relIndex A = q

theorem composition_two {G : Type u} [Group G] (A : Subgroup G) [A.Normal] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h1 : A.relIndex ⊤ = p) (h2 : (⊥ : Subgroup G).relIndex A = q) :
    (two A).IsComposition := by
  intro i
  change Fin 2 at i
  fin_cases i
  · exact simple_of_relIndex (normal_top A) hp h1
  · exact simple_of_relIndex (normal_bot A) hq h2

theorem hasTwo_card {G : Type u} [Group G] {p q : ℕ} (h : HasTwo G p q) : Nat.card G = p * q := by
  obtain ⟨A, _, h1, h2⟩ := h
  rw [Subgroup.relIndex_top_right] at h1
  rw [Subgroup.relIndex_bot_left] at h2
  rw [← Subgroup.card_mul_index A, h1, h2, mul_comm]

/-- Having a composition series of length two with factors of orders `p`, `q`, stated with series. -/
theorem hasTwo_iff_series {G : Type u} [Group G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    HasTwo G p q ↔ ∃ S : Series G, S.IsComposition ∧ S.length = 2 ∧
      (tm S 1).relIndex (tm S 0) = p ∧ (tm S 2).relIndex (tm S 1) = q := by
  constructor
  · rintro ⟨A, hA, h1, h2⟩
    exact ⟨two A, composition_two A hp hq h1 h2, rfl, h1, h2⟩
  · rintro ⟨S, hS, hl, h1, h2⟩
    have n := (factorsHave_iff.1 hS 0 (by omega)).1
    rw [tm_zero] at n h1
    have h2' : tm S 2 = ⊥ := tm_of_le S hl.le
    rw [h2'] at h2
    exact ⟨tm S 1, ⟨fun k hk g => normalIn_iff.1 n g trivial k hk trivial⟩, h1, h2⟩

theorem hasTwo_of_equiv {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H) {p q : ℕ}
    (h : HasTwo H p q) : HasTwo G p q := by
  obtain ⟨A, hA, h1, h2⟩ := h
  refine ⟨A.comap e.toMonoidHom, hA.comap _, ?_, ?_⟩
  · rw [Subgroup.relIndex_top_right] at h1 ⊢
    rw [Subgroup.index_comap_of_surjective _ e.surjective, h1]
  · rw [Subgroup.relIndex_bot_left] at h2 ⊢
    rw [← h2]
    exact Nat.card_congr (e.toEquiv.subtypeEquiv fun _ => Iff.rfl)

theorem hasTwo_of_orderOf {G : Type u} [Group G] (x : G) {p q : ℕ} (hx : orderOf x = q)
    (hq : 0 < q) (hG : Nat.card G = q * p) (hn : (Subgroup.zpowers x).Normal) : HasTwo G p q := by
  have hc : Nat.card (Subgroup.zpowers x) = q := by rw [Nat.card_zpowers, hx]
  refine ⟨_, hn, relIndex_of_card le_top hc (by rw [Subgroup.card_top, hG]) hq, ?_⟩
  rw [Subgroup.relIndex_bot_left, hc]

abbrev S3 := Equiv.Perm (Fin 3)
abbrev C6 := Multiplicative (ZMod 6)
abbrev C4 := Multiplicative (ZMod 4)
abbrev V4 := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

theorem S3_two : HasTwo S3 2 3 := by
  have hc : Nat.card S3 = 6 := by rw [Nat.card_eq_fintype_card]; decide
  refine ⟨alternatingGroup (Fin 3), inferInstance, ?_, ?_⟩
  · rw [Subgroup.relIndex_top_right]; exact alternatingGroup.index_eq_two
  · rw [Subgroup.relIndex_bot_left, nat_card_alternatingGroup]
    simp [Nat.factorial]

theorem C6_order2 : orderOf (Multiplicative.ofAdd (2 : ZMod 6)) = 3 :=
  (orderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide⟩
theorem C6_order3 : orderOf (Multiplicative.ofAdd (3 : ZMod 6)) = 2 :=
  (orderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide⟩
theorem C4_order2 : orderOf (Multiplicative.ofAdd (2 : ZMod 4)) = 2 :=
  (orderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide⟩

theorem C6_two : HasTwo C6 2 3 ∧ HasTwo C6 3 2 :=
  ⟨hasTwo_of_orderOf _ C6_order2 (by norm_num) (Nat.card_zmod 6) inferInstance,
    hasTwo_of_orderOf _ C6_order3 (by norm_num) (Nat.card_zmod 6) inferInstance⟩

theorem C4_two : HasTwo C4 2 2 :=
  hasTwo_of_orderOf _ C4_order2 (by norm_num) (Nat.card_zmod 4) inferInstance

theorem V4_card : Nat.card V4 = 4 := by
  rw [Nat.card_prod]; change Nat.card (ZMod 2) * Nat.card (ZMod 2) = 4
  rw [Nat.card_zmod]

theorem V4_two : HasTwo V4 2 2 := by
  refine hasTwo_of_orderOf (Multiplicative.ofAdd 1, 1) ?_ (by norm_num) V4_card inferInstance
  exact (orderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide⟩

theorem order_six (G : Type u) [Group G] (h : Nat.card G = 6) :
    Nonempty (G ≃* C6) ∨ Nonempty (G ≃* S3) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by omega)
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by omega)
  by_cases hc : Commute a b
  · left
    have hab : orderOf (a * b) = 6 := by
      rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha, hb]; decide), ha, hb]
    have cyc : IsCyclic G := isCyclic_of_orderOf_eq_card (a * b) (hab.trans h.symm)
    exact ⟨mulEquivOfCyclicCardEq (h.trans (Nat.card_zmod 6).symm)⟩
  · right
    set B := Subgroup.zpowers b with hB
    have cB : Nat.card B = 2 := by rw [hB, Nat.card_zpowers, hb]
    have iB : B.index = 3 := by
      have := Subgroup.card_mul_index B
      rw [cB, h] at this
      omega
    have nB : ¬ B.Normal := by
      intro n
      apply hc
      have m : a * b * a⁻¹ ∈ B := n.conj_mem b (Subgroup.mem_zpowers b) a
      have : a * b * a⁻¹ ≠ 1 := by
        intro e
        rw [conj_eq_one_iff] at e
        rw [e, orderOf_one] at hb
        omega
      have e : a * b * a⁻¹ = b := by
        obtain ⟨k, hk⟩ := (isOfFinOrder_of_finite b).mem_powers_iff_mem_zpowers.2 m
        have hk' : b ^ (k % 2) = a * b * a⁻¹ := by rw [← hb, pow_mod_orderOf]; exact hk
        rcases Nat.mod_two_eq_zero_or_one k with h0 | h0
        · rw [h0, pow_zero] at hk'; exact absurd hk'.symm this
        · rw [h0, pow_one] at hk'; exact hk'.symm
      exact mul_inv_eq_iff_eq_mul.1 e
    let φ := MulAction.toPermHom G (G ⧸ B)
    have inj : Function.Injective φ := by
      rw [← MonoidHom.ker_eq_bot_iff, ← Subgroup.normalCore_eq_ker]
      have hd := Subgroup.card_dvd_of_le B.normalCore_le
      rw [cB] at hd
      rcases (Nat.dvd_prime Nat.prime_two).1 hd with h1 | h2
      · exact Subgroup.card_eq_one.1 h1
      · exfalso
        have e : B.normalCore = B := Subgroup.eq_of_le_of_card_ge B.normalCore_le (by omega)
        exact nB (e ▸ B.normalCore_normal)
    have : Finite (G ⧸ B) := inferInstance
    let ε : (G ⧸ B) ≃ Fin 3 := Finite.equivFinOfCardEq iB
    let ψ : G →* S3 := ε.permCongrHom.toMonoidHom.comp φ
    have inj' : Function.Injective ψ := ε.permCongrHom.injective.comp inj
    have bij : Function.Bijective ψ := (Nat.bijective_iff_injective_and_card ψ).2
      ⟨inj', by rw [h, Nat.card_eq_fintype_card]; decide⟩
    exact ⟨MulEquiv.ofBijective ψ bij⟩

theorem order_four (G : Type u) [Group G] (h : Nat.card G = 4) :
    Nonempty (G ≃* C4) ∨ Nonempty (G ≃* V4) := by
  by_cases cyc : IsCyclic G
  · exact .inl ⟨mulEquivOfCyclicCardEq (h.trans (Nat.card_zmod 4).symm)⟩
  · right
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    have sq : ∀ g : G, g ^ 2 = 1 := by
      intro g
      have hd : orderOf g ∣ 2 ^ 2 := by
        have := orderOf_dvd_natCard g
        rw [h] at this
        exact this
      obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
      have : k ≠ 2 := fun hk2 => cyc (isCyclic_of_orderOf_eq_card g (by rw [e, hk2, h]; rfl))
      refine orderOf_dvd_iff_pow_eq_one.1 (e ▸ ?_)
      exact dvd_trans (pow_dvd_pow 2 (show k ≤ 1 by omega)) (by norm_num)
    have e4 : Monoid.exponent G = 2 := by
      have hd : Monoid.exponent G ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one sq
      rcases (Nat.dvd_prime Nat.prime_two).1 hd with h1 | h1
      · exact absurd (Monoid.exp_eq_one_iff.1 h1) (not_subsingleton G)
      · exact h1
    have k1 : IsKleinFour G := ⟨h, e4⟩
    have k2 : IsKleinFour V4 := ⟨V4_card, by
      rw [Monoid.exponent_prod]
      have : Monoid.exponent (Multiplicative (ZMod 2)) = 2 := ZMod.exponent 2
      rw [this]; rfl⟩
    exact IsKleinFour.nonempty_mulEquiv

/-- x.grp.series.jordan-holder.05.solution, part (a). -/
theorem factors_two_three :
    (∀ (G : Type u) [Group G], ((HasTwo G 2 3 ∨ HasTwo G 3 2) ↔
      (Nonempty (G ≃* C6) ∨ Nonempty (G ≃* S3)))) ∧
    HasTwo C6 2 3 ∧ HasTwo S3 2 3 ∧ ¬ Nonempty (C6 ≃* S3) := by
  refine ⟨fun G _ => ⟨fun h => ?_, fun h => ?_⟩, C6_two.1, S3_two, ?_⟩
  · refine order_six G ?_
    rcases h with h | h <;> rw [hasTwo_card h]
  · rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact .inl (hasTwo_of_equiv e C6_two.1)
    · exact .inl (hasTwo_of_equiv e S3_two)
  · rintro ⟨e⟩
    have : ∀ x y : S3, x * y = y * x := fun x y => by
      have := congrArg e (mul_comm (e.symm x) (e.symm y))
      simpa only [map_mul, e.apply_symm_apply] using this
    revert this; decide

/-- x.grp.series.jordan-holder.05.solution, part (b). -/
theorem factors_two_two :
    (∀ (G : Type u) [Group G], (HasTwo G 2 2 ↔ (Nonempty (G ≃* C4) ∨ Nonempty (G ≃* V4)))) ∧
    HasTwo C4 2 2 ∧ HasTwo V4 2 2 ∧ ¬ Nonempty (C4 ≃* V4) := by
  refine ⟨fun G _ => ⟨fun h => order_four G (hasTwo_card h), fun h => ?_⟩, C4_two, V4_two, ?_⟩
  · rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact hasTwo_of_equiv e C4_two
    · exact hasTwo_of_equiv e V4_two
  · rintro ⟨e⟩
    have h2 : ∀ y : V4, y ^ 2 = 1 := by decide
    have : ∀ x : C4, x ^ 2 = 1 := fun x => e.injective (by rw [map_pow, map_one, h2])
    revert this; decide

abbrev A5 := alternatingGroup (Fin 5)
abbrev S5 := Equiv.Perm (Fin 5)
abbrev P := Multiplicative (ZMod 2) × A5

theorem A5_simple : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)

def NP : Subgroup P := (MonoidHom.fst (Multiplicative (ZMod 2)) A5).ker

instance : NP.Normal := by unfold NP; infer_instance

def NPequiv : NP ≃* A5 where
  toFun x := x.1.2
  invFun a := ⟨(1, a), rfl⟩
  left_inv := by
    rintro ⟨⟨c, a⟩, h⟩
    change c = 1 at h
    subst h; rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem composition_A5 {G : Type} [Group G] (N : Subgroup G) [N.Normal] (e1 : N ≃* A5)
    (e2 : G ⧸ N ≃* Multiplicative (ZMod 2)) : (two N).IsComposition ∧
    Nonempty (Factor (⊤ : Subgroup G) N ≃* Multiplicative (ZMod 2)) ∧
    Nonempty (Factor N (⊥ : Subgroup G) ≃* A5) := by
  have := A5_simple
  have f : FactorIso (⊤ : Subgroup G) N (⊤ : Subgroup (G ⧸ N)) ⊥ := by
    have := factorIso_comap (f := QuotientGroup.mk' N) (H' := ⊤) (K' := ⊥)
      (by simp) (normal_bot _)
    rwa [Subgroup.comap_top, MonoidHom.comap_bot, QuotientGroup.ker_mk'] at this
  have q1 : Factor (⊤ : Subgroup G) N ≃* G ⧸ N := by
    have e := Classical.choice f.2.2
    exact e.trans ((QuotientGroup.quotientMulEquivOfEq (Subgroup.bot_subgroupOf _)).trans
      (QuotientGroup.quotientBot.trans Subgroup.topEquiv))
  have q2 : Factor N (⊥ : Subgroup G) ≃* N :=
    (QuotientGroup.quotientMulEquivOfEq (Subgroup.bot_subgroupOf _)).trans QuotientGroup.quotientBot
  have t1 : Factor (⊤ : Subgroup G) N ≃* Multiplicative (ZMod 2) := q1.trans e2
  have t2 : Factor N (⊥ : Subgroup G) ≃* A5 := q2.trans e1
  refine ⟨fun i => ?_, ⟨t1⟩, ⟨t2⟩⟩
  change Fin 2 at i
  fin_cases i
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine simple_of_relIndex (normal_top N) Nat.prime_two ?_
    change Nat.card (Factor (⊤ : Subgroup G) N) = 2
    rw [Nat.card_congr t1.toEquiv]; exact Nat.card_zmod 2
  · exact ⟨normal_bot N, t2.isSimpleGroup⟩

theorem S5_series : (two (G := S5) (alternatingGroup (Fin 5))).IsComposition ∧
    Nonempty (Factor (⊤ : Subgroup S5) A5 ≃* Multiplicative (ZMod 2)) ∧
    Nonempty (Factor (alternatingGroup (Fin 5)) (⊥ : Subgroup S5) ≃* A5) := by
  refine composition_A5 _ (MulEquiv.refl _) ?_
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : Nat.card (S5 ⧸ alternatingGroup (Fin 5)) = 2 := alternatingGroup.index_eq_two
  exact mulEquivOfPrimeCardEq (p := 2) h2 (Nat.card_zmod 2)

theorem P_series : (two NP).IsComposition ∧
    Nonempty (Factor (⊤ : Subgroup P) NP ≃* Multiplicative (ZMod 2)) ∧
    Nonempty (Factor NP (⊥ : Subgroup P) ≃* A5) :=
  composition_A5 NP NPequiv (QuotientGroup.quotientKerEquivOfSurjective
    (MonoidHom.fst (Multiplicative (ZMod 2)) A5) Prod.fst_surjective)

/-- x.grp.series.jordan-holder.05.solution, part (c). -/
theorem factors_two_A5 :
    ((two (G := S5) (alternatingGroup (Fin 5))).IsComposition ∧
      Nonempty (Factor (⊤ : Subgroup S5) A5 ≃* Multiplicative (ZMod 2)) ∧
      Nonempty (Factor (alternatingGroup (Fin 5)) (⊥ : Subgroup S5) ≃* A5)) ∧
    ((two NP).IsComposition ∧ (NP : Set P) = {x | x.1 = 1} ∧
      Nonempty (Factor (⊤ : Subgroup P) NP ≃* Multiplicative (ZMod 2)) ∧
      Nonempty (Factor NP (⊥ : Subgroup P) ≃* A5)) ∧
    Subgroup.center S5 = ⊥ ∧ (Multiplicative.ofAdd (1 : ZMod 2), (1 : A5)) ∈ Subgroup.center P ∧
    ¬ Nonempty (S5 ≃* P) := by
  have c : Subgroup.center S5 = ⊥ := by
    have key : ∀ σ : S5, (∀ i j : Fin 5, Equiv.swap i j * σ = σ * Equiv.swap i j) → σ = 1 := by
      decide +kernel
    rw [eq_bot_iff]
    intro σ hσ
    exact Subgroup.mem_bot.2 (key σ fun i j => Subgroup.mem_center_iff.1 hσ _)
  have z : (Multiplicative.ofAdd (1 : ZMod 2), (1 : A5)) ∈ Subgroup.center P := by
    rw [Subgroup.mem_center_iff]
    intro g
    exact Prod.ext (mul_comm _ _) (by simp)
  refine ⟨S5_series, ⟨P_series.1, rfl, P_series.2⟩, c, z, ?_⟩
  rintro ⟨e⟩
  have : e.symm (Multiplicative.ofAdd (1 : ZMod 2), (1 : A5)) ∈ Subgroup.center S5 := by
    rw [Subgroup.mem_center_iff]
    intro g
    apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact Subgroup.mem_center_iff.1 z (e g)
  rw [c, Subgroup.mem_bot] at this
  have h := congrArg e this
  rw [e.apply_symm_apply, e.map_one] at h
  exact absurd (congrArg Prod.fst h) (by decide)

/-- x.grp.series.jordan-holder.05.solution. -/
theorem sol05 : type_of% factors_two_three.{u} ∧ type_of% factors_two_two.{u} ∧
    type_of% factors_two_A5 ∧ type_of% @hasTwo_iff_series.{u} :=
  ⟨factors_two_three, factors_two_two, factors_two_A5, @hasTwo_iff_series⟩

end Five

/-! ### Common facts for Exercises 6 to 10 -/

section Diamonds

variable {G : Type u} [Group G]

/-- The factors agree position by position. -/
def Agree {H : Type v} [Group H] (S : Series G) (T : Series H) : Prop :=
  S.length = T.length ∧ ∀ i < S.length,
    FactorIso (tm S i) (tm S (i + 1)) (tm T i) (tm T (i + 1))

theorem addTop_agree_succ {M N : Subgroup G} [M.Normal] [N.Normal] {A : Series M} {B : Series N}
    (hA : A.IsSubnormal) (hB : B.IsSubnormal) {i : ℕ} (hi : i < A.length) (hj : i < B.length)
    (h : FactorIso (tm A i) (tm A (i + 1)) (tm B i) (tm B (i + 1))) :
    FactorIso (tm (addTop A) (i + 1)) (tm (addTop A) (i + 2))
      (tm (addTop B) (i + 1)) (tm (addTop B) (i + 2)) :=
  factorIso_trans (addTop_factor_succ hA hi)
    (factorIso_trans h (factorIso_symm (addTop_factor_succ hB hj)))

end Diamonds

/-! ### Exercise 6 -/

section Six

/-- x.grp.series.jordan-holder.06.solution, step 1. -/
theorem step_one {G : Type u} [Group G] (S T : Series G) (hS : S.IsComposition)
    (hT : T.IsComposition) :
    (S.length = 0 → Subsingleton G ∧ T.length = 0) ∧
    (S.length = 1 → IsSimpleGroup G ∧ T = S) := by
  constructor
  · intro h
    have := subsingleton_of_length h
    exact ⟨this, length_eq_zero hT⟩
  · intro h
    have h0 := factorsHave_iff.1 hS 0 (by omega)
    have h1 : tm S 1 = ⊥ := tm_of_le S h.le
    rw [tm_zero, zero_add, h1] at h0
    have simple : IsSimpleGroup G := by
      obtain ⟨_, s⟩ := h0
      have e : Factor (⊤ : Subgroup G) ⊥ ≃* G :=
        (QuotientGroup.quotientMulEquivOfEq (Subgroup.bot_subgroupOf _)).trans
          (QuotientGroup.quotientBot.trans Subgroup.topEquiv)
      have := s
      exact e.symm.isSimpleGroup
    refine ⟨simple, series_ext ?_ fun i hi => ?_⟩
    · rw [length_of_simple hT, h]
    · rw [length_of_simple hT] at hi
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
      · rw [tm_zero, tm_zero]
      · rw [h1, tm_of_le T (length_of_simple hT).le]

/-- x.grp.series.jordan-holder.06.solution, step 2. -/
theorem step_two {G : Type u} [Group G] (M : Subgroup G) [M.Normal] (A B : Series M)
    (hA : A.IsComposition) (hB : B.IsComposition) (h : Agree A B) :
    Agree (addTop A) (addTop B) := by
  obtain ⟨hl, hf⟩ := h
  refine ⟨congrArg (· + 1) hl, fun i hi => ?_⟩
  rcases i with _ | i
  · exact factorIso_trans (addTop_factor_zero A) (factorIso_symm (addTop_factor_zero B))
  · have hi' : i < A.length := Nat.lt_of_succ_lt_succ hi
    exact addTop_agree_succ (isSubnormal_of_factorsHave hA) (isSubnormal_of_factorsHave hB) hi'
      (hl ▸ hi') (hf i hi')

/-- x.grp.series.jordan-holder.06.solution, step 3 (the diamond lemma). -/
theorem step_three {G : Type u} [Group G] (M N : Subgroup G) [M.Normal] [N.Normal]
    (hM : FactorHas (fun Q _ => IsSimpleGroup Q) ⊤ M)
    (hN : FactorHas (fun Q _ => IsSimpleGroup Q) ⊤ N) (hne : M ≠ N) :
    FactorIso (⊤ : Subgroup N) (M.subgroupOf N) (⊤ : Subgroup G) M ∧
    FactorIso (⊤ : Subgroup M) (N.subgroupOf M) (⊤ : Subgroup G) N ∧
    FactorHas (fun Q _ => IsSimpleGroup Q) (⊤ : Subgroup M) (N.subgroupOf M) ∧
    FactorHas (fun Q _ => IsSimpleGroup Q) (⊤ : Subgroup N) (M.subgroupOf N) := by
  have a := side (sup_eq_top hM hN hne)
  have b := side (sup_eq_top hN hM hne.symm)
  exact ⟨a, b, factorHas_of_iso UnrefinableSeries.isSimpleGroup_invariant (factorIso_symm b) hN,
    factorHas_of_iso UnrefinableSeries.isSimpleGroup_invariant (factorIso_symm a) hM⟩

/-- x.grp.series.jordan-holder.06.solution, steps 4 and 5. -/
theorem steps_four_five {G : Type u} [Group G] (M N : Subgroup G) [M.Normal] [N.Normal]
    (A : Series M) (B : Series N) (hA : A.IsComposition) (hB : B.IsComposition)
    (R : Series (N.subgroupOf M)) (hR : R.IsComposition)
    (ihM : Agree A (addTop R)) (ihN : Agree (addTop (transport R (meetEquiv M N))) B) :
    R.length + 1 = A.length ∧ (addTop A).length = (addTop B).length ∧
    ∀ i, 2 ≤ i → i < (addTop A).length →
      FactorIso (tm (addTop A) i) (tm (addTop A) (i + 1))
        (tm (addTop B) i) (tm (addTop B) (i + 1)) := by
  have l1 : A.length = R.length + 1 := ihM.1
  have l2 : R.length + 1 = B.length := ihN.1
  refine ⟨l1.symm, congrArg (· + 1) (l1.trans l2), fun i h2 hi => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  change k + 2 < A.length + 1 at hi
  have hk : k < R.length := by omega
  have hR' : R.IsSubnormal := isSubnormal_of_factorsHave hR
  have hT : (transport R (meetEquiv M N)).IsSubnormal := image_isSubnormal hR' _
  have x := ihM.2 (k + 1) (by omega)
  have y := ihN.2 (k + 1) (show k + 1 < R.length + 1 by omega)
  have mid : FactorIso (tm A (k + 1)) (tm A (k + 2)) (tm B (k + 1)) (tm B (k + 2)) :=
    factorIso_trans x (factorIso_trans (addTop_factor_succ hR' hk)
      (factorIso_trans (transport_factor hR' (meetEquiv M N) hk)
        (factorIso_trans (factorIso_symm (addTop_factor_succ hT hk)) y)))
  exact addTop_agree_succ (isSubnormal_of_factorsHave hA) (isSubnormal_of_factorsHave hB)
    (by omega) (by omega) mid

/-- x.grp.series.jordan-holder.06.solution, the correct conclusion at positions 0 and 1:
`G > M > D > ⋯` and `G > N > D > ⋯` are equivalent with positions 0 and 1 exchanged. -/
theorem exchange {G : Type u} [Group G] (M N : Subgroup G) [M.Normal] [N.Normal]
    (hM : FactorHas (fun Q _ => IsSimpleGroup Q) ⊤ M)
    (hN : FactorHas (fun Q _ => IsSimpleGroup Q) ⊤ N) (hne : M ≠ N)
    (R : Series (N.subgroupOf M)) (hR : R.IsSubnormal) :
    let S' := addTop (addTop R)
    let T' := addTop (addTop (transport R (meetEquiv M N)))
    FactorIso (tm S' 0) (tm S' 1) (tm T' 1) (tm T' 2) ∧
    FactorIso (tm S' 1) (tm S' 2) (tm T' 0) (tm T' 1) ∧
    ∀ i < R.length, FactorIso (tm S' (i + 2)) (tm S' (i + 3)) (tm T' (i + 2)) (tm T' (i + 3)) := by
  intro S' T'
  have hR' : (transport R (meetEquiv M N)).IsSubnormal := image_isSubnormal hR _
  have second : ∀ {M N : Subgroup G} [M.Normal] [N.Normal] {R : Series (N.subgroupOf M)},
      R.IsSubnormal → N ⊔ M = ⊤ →
      FactorIso (tm (addTop (addTop R)) 1) (tm (addTop (addTop R)) 2)
        (tm (addTop (addTop R)) 0) (tm (addTop (addTop R)) 1) → True := fun _ _ _ => trivial
  have low : ∀ {M N : Subgroup G} [M.Normal] [N.Normal] {R : Series (N.subgroupOf M)},
      R.IsSubnormal → N ⊔ M = ⊤ →
      FactorIso (tm (addTop (addTop R)) 1) (tm (addTop (addTop R)) 2) (⊤ : Subgroup G) N := by
    intro M N _ _ R hR h
    have e := addTop_factor_succ (addTop_isSubnormal hR) (i := 0) (Nat.succ_pos _)
    rw [tm_zero] at e
    change FactorIso (tm (addTop (addTop R)) 1) (tm (addTop (addTop R)) 2) _ (tm (addTop R) 1) at e
    rw [tm_addTop_one R] at e
    exact factorIso_trans e (side h)
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · have e := factorIso_symm (low hR' (sup_eq_top hM hN hne))
    change FactorIso (tm (addTop (addTop R)) 0) (tm (addTop (addTop R)) 1) _ _
    rw [tm_zero, tm_addTop_one]; exact e
  · have e := low hR (sup_eq_top hN hM hne.symm)
    change FactorIso (tm (addTop (addTop R)) 1) (tm (addTop (addTop R)) 2)
      (tm (addTop (addTop (transport R (meetEquiv M N)))) 0)
      (tm (addTop (addTop (transport R (meetEquiv M N)))) 1)
    rw [tm_zero, tm_addTop_one (addTop (transport R (meetEquiv M N)))]; exact e
  · have x : ∀ {M N : Subgroup G} [M.Normal] [N.Normal] {R : Series (N.subgroupOf M)},
        R.IsSubnormal → i < R.length → FactorIso (tm (addTop (addTop R)) (i + 2))
          (tm (addTop (addTop R)) (i + 3)) (tm R i) (tm R (i + 1)) :=
      fun {M N _ _ R} hR hi => factorIso_trans
        (addTop_factor_succ (addTop_isSubnormal hR) (Nat.succ_lt_succ hi)) (addTop_factor_succ hR hi)
    exact factorIso_trans (x hR hi) (factorIso_trans (transport_factor hR (meetEquiv M N) hi)
      (factorIso_symm (x hR' hi)))

def V3 : Subgroup C6 := Subgroup.zpowers (Multiplicative.ofAdd 2)
def V2 : Subgroup C6 := Subgroup.zpowers (Multiplicative.ofAdd 3)

theorem V3_index : V3.relIndex ⊤ = 2 ∧ (⊥ : Subgroup C6).relIndex V3 = 3 := by
  have c : Nat.card V3 = 3 := by rw [V3, Nat.card_zpowers, C6_order2]
  refine ⟨relIndex_of_card le_top c ?_ (by norm_num), ?_⟩
  · rw [Subgroup.card_top]; exact Nat.card_zmod 6
  · rw [Subgroup.relIndex_bot_left, c]
theorem V2_index : V2.relIndex ⊤ = 3 ∧ (⊥ : Subgroup C6).relIndex V2 = 2 := by
  have c : Nat.card V2 = 2 := by rw [V2, Nat.card_zpowers, C6_order3]
  refine ⟨relIndex_of_card le_top c ?_ (by norm_num), ?_⟩
  · rw [Subgroup.card_top]; exact Nat.card_zmod 6
  · rw [Subgroup.relIndex_bot_left, c]

/-- x.grp.series.jordan-holder.06.solution: the counterexample in `C₆`, and that the claim of the
exercise is false. -/
theorem counterexample :
    (two V3).IsComposition ∧ (two V2).IsComposition ∧
    V3.relIndex ⊤ = 2 ∧ V2.relIndex ⊤ = 3 ∧
    ¬ FactorIso (⊤ : Subgroup C6) V3 (⊤ : Subgroup C6) V2 ∧
    ¬ ∀ (G : Type) [Group G] (S T : Series G), S.IsComposition → T.IsComposition → Agree S T := by
  have a : (two V3).IsComposition :=
    composition_two V3 Nat.prime_two Nat.prime_three V3_index.1 V3_index.2
  have b : (two V2).IsComposition :=
    composition_two V2 Nat.prime_three Nat.prime_two V2_index.1 V2_index.2
  have no : ¬ FactorIso (⊤ : Subgroup C6) V3 (⊤ : Subgroup C6) V2 := by
    intro h
    have := relIndex_of_factorIso h
    rw [V3_index.1, V2_index.1] at this
    exact absurd this (by norm_num)
  refine ⟨a, b, V3_index.1, V2_index.1, no, fun h => no ?_⟩
  exact (h C6 (two V3) (two V2) a b).2 0 (show 0 < 2 by norm_num)

/-- x.grp.series.jordan-holder.06.solution. -/
theorem sol06 : type_of% @step_one.{u} ∧ type_of% @step_two.{u} ∧ type_of% @step_three.{u} ∧
    type_of% @steps_four_five.{u} ∧ type_of% @exchange.{u} ∧ type_of% counterexample :=
  ⟨@step_one, @step_two, @step_three, @steps_four_five, @exchange, counterexample⟩

end Six

/-! ### Exercise 7 -/

section Seven

/-- Lines (d), (h), (b), (f), (j), (e), (i), (a): all composition series of a group are
equivalent, by induction on the length. -/
theorem lines (n : ℕ) : ∀ (G : Type u) [Group G] (S T : Series G), S.length = n →
    S.IsComposition → T.IsComposition → S.Equivalent T := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ S T hn hS hT
    -- (d): the base case
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · have := subsingleton_of_length (hn.trans h0)
      have : T = S := series_ext ((length_eq_zero hT).trans (length_eq_zero hS).symm)
        fun i _ => Subsingleton.elim _ _
      rw [this]; exact equivalent_refl (isSubnormal_of_factorsHave hS)
    have hT0 : T.length ≠ 0 := fun h => by
      have := subsingleton_of_length h
      have := length_eq_zero hS
      omega
    obtain ⟨M, _, A, hA, hM, rfl⟩ := exists_addTop hS (by omega)
    obtain ⟨N, _, B, hB, hN, rfl⟩ := exists_addTop hT hT0
    have hAn : A.length + 1 = n := hn
    by_cases hne : M = N
    · -- (h): the same first term
      subst hne
      exact addTop_equivalent (isSubnormal_of_factorsHave hA) (isSubnormal_of_factorsHave hB)
        (ih A.length (by omega) M A B rfl hA hB)
    · -- (b): the diamond
      have d := step_three M N hM hN hne
      -- (f): `D` is normal in `M`, so it has a composition series
      have hR := restrict_isComposition hA (N.subgroupOf M)
      set R := reduced (restrict A (N.subgroupOf M))
      have cM := UnrefinableSeries.addTop_isComposition (M := N.subgroupOf M) d.2.2.1 hR
      -- (j)
      have h1 := ih A.length (by omega) M A (addTop R) rfl hA cM
      have hk : R.length + 1 = A.length := (length_eq_of_equivalent h1).symm
      have cN : (addTop (transport R (meetEquiv M N))).IsComposition :=
        UnrefinableSeries.addTop_isComposition (M := M.subgroupOf N) d.2.2.2
          (transport_factorsHave UnrefinableSeries.isSimpleGroup_invariant hR _)
      -- (e)
      have h2 := ih (addTop (transport R (meetEquiv M N))).length
        (by change R.length + 1 < n; omega) N _ B rfl cN hB
      have eS := addTop_equivalent (isSubnormal_of_factorsHave hA) (isSubnormal_of_factorsHave cM) h1
      have eT := addTop_equivalent (isSubnormal_of_factorsHave cN) (isSubnormal_of_factorsHave hB) h2
      -- (i)
      have e := swap (sup_eq_top hM hN hne) (isSubnormal_of_factorsHave hR)
      -- (a)
      exact equivalent_trans (equivalent_trans eS e) eT

/-- x.grp.series.jordan-holder.07.solution: the theorem, and line (g) is false. -/
theorem order_of_lines :
    (∀ (G : Type u) [Group G] (S T : Series G), S.IsComposition → T.IsComposition →
      S.Equivalent T) ∧
    ∀ (G : Type u) [Group G] (M N : Subgroup G) [M.Normal] [N.Normal],
      FactorHas (fun Q _ => IsSimpleGroup Q) ⊤ M → FactorHas (fun Q _ => IsSimpleGroup Q) ⊤ N →
      M ≠ N → (M ⊓ N).Normal ∧ (M ⊓ N).relIndex ⊤ ≠ 1 ∧
        ¬ FactorHas (fun Q _ => IsSimpleGroup Q) ⊤ (M ⊓ N) := by
  refine ⟨fun G _ S T hS hT => lines _ G S T rfl hS hT, fun G _ M N _ _ hM hN hne => ?_⟩
  obtain ⟨_, hMlt, hMmax⟩ := (factorHas_isSimpleGroup_iff le_top).1 hM
  obtain ⟨_, hNlt, hNmax⟩ := (factorHas_isSimpleGroup_iff le_top).1 hN
  have i1 : (M ⊓ N) ≠ ⊤ := fun h => hMlt.ne (top_le_iff.1 (h.ge.trans inf_le_left))
  refine ⟨inferInstance, fun h => i1 (top_le_iff.1 (Subgroup.relIndex_eq_one.1 h)), fun h => ?_⟩
  obtain ⟨_, _, hmax⟩ := (factorHas_isSimpleGroup_iff le_top).1 h
  rcases hmax M inf_le_left le_top (normal_top M) with e | e
  · have hMN : M ≤ N := e.le.trans inf_le_right
    rcases hMmax N hMN le_top (normal_top N) with h' | h'
    · exact hne h'.symm
    · exact hNlt.ne h'
  · exact hMlt.ne e

end Seven

/-! ### Exercise 8 -/

section Eight

/-- x.grp.series.jordan-holder.08.solution. Here `M` is the group itself. -/
theorem missing_step {M : Type u} [Group M] (S : Series M) (hS : S.IsComposition)
    (D : Subgroup M) [D.Normal] :
    (∀ i < S.length, ∃ n : ((tm S (i + 1)).subgroupOf (tm S i)).Normal,
      let image := (D.subgroupOf (tm S i)).map
        (QuotientGroup.mk' ((tm S (i + 1)).subgroupOf (tm S i)))
      ((D ⊓ tm S i).subgroupOf (tm S i)).Normal ∧ image.Normal ∧ (image = ⊥ ∨ image = ⊤) ∧
      (tm (restrict S D) (i + 1) = tm (restrict S D) i ∨
        FactorIso (tm (restrict S D) i) (tm (restrict S D) (i + 1)) (tm S i) (tm S (i + 1)))) ∧
    ∃ U : Series D, U.IsComposition ∧ U.length ≤ S.length := by
  have hs := isSubnormal_of_factorsHave hS
  have main : ∀ i < S.length, ∃ n : ((tm S (i + 1)).subgroupOf (tm S i)).Normal,
      let image := (D.subgroupOf (tm S i)).map
        (QuotientGroup.mk' ((tm S (i + 1)).subgroupOf (tm S i)))
      ((D ⊓ tm S i).subgroupOf (tm S i)).Normal ∧ image.Normal ∧ (image = ⊥ ∨ image = ⊤) ∧
      (tm (restrict S D) (i + 1) = tm (restrict S D) i ∨
        FactorIso (tm (restrict S D) i) (tm (restrict S D) (i + 1)) (tm S i) (tm S (i + 1))) := by
    intro i hi
    obtain ⟨n, simple⟩ := factorsHave_iff.1 hS i hi
    refine ⟨n, ?_⟩
    intro image
    have nim : image.Normal := Subgroup.Normal.map (normal_of_normal inferInstance) _
      (QuotientGroup.mk'_surjective _)
    have tri : image = ⊥ ∨ image = ⊤ := nim.eq_bot_or_eq_top
    have nD : ((D ⊓ tm S i).subgroupOf (tm S i)).Normal := by
      rw [Subgroup.inf_subgroupOf_right]; exact normal_of_normal inferInstance
    refine ⟨nD, nim, tri, ?_⟩
    have le := tm_antitone S i.le_succ
    rcases tri with h | h
    · left
      refine le_antisymm (tm_antitone _ i.le_succ) ?_
      rw [tm_restrict, tm_restrict]
      intro x hx
      rw [Subgroup.mem_subgroupOf] at hx ⊢
      have m : QuotientGroup.mk' ((tm S (i + 1)).subgroupOf (tm S i)) ⟨x, hx⟩ ∈ image :=
        Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 x.2)
      rw [h, Subgroup.mem_bot] at m
      have := n
      exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff
        (N := (tm S (i + 1)).subgroupOf (tm S i)) _).1 m)
    · right
      refine factorIso_trans (restrict_factor hs D hi) ?_
      have sup : tm S i ≤ tm S (i + 1) ⊔ (tm S i ⊓ D) := by
        intro g hg
        have m : QuotientGroup.mk' ((tm S (i + 1)).subgroupOf (tm S i)) ⟨g, hg⟩ ∈ image := by
          rw [h]; exact Subgroup.mem_top _
        obtain ⟨d, hd, e⟩ := Subgroup.mem_map.1 m
        have k := QuotientGroup.eq.1 e
        rw [Subgroup.mem_subgroupOf] at k hd
        simp only [Subgroup.coe_mul, Subgroup.coe_inv] at k
        have m2 : (d : M) * ((d : M)⁻¹ * g) ∈ (tm S i ⊓ D) ⊔ tm S (i + 1) :=
          Subgroup.mul_mem_sup (Subgroup.mem_inf.2 ⟨d.2, hd⟩) k
        rw [mul_inv_cancel_left, sup_comm] at m2
        exact m2
      have f := factorIso_second (H := tm S i) (K := tm S (i + 1)) (L := tm S i ⊓ D) n le
        inf_le_left sup
      have e : (tm S i ⊓ D) ⊓ tm S (i + 1) = tm S (i + 1) ⊓ D :=
        le_antisymm (le_inf inf_le_right (inf_le_left.trans inf_le_right))
          (le_inf (le_inf (inf_le_left.trans le) inf_le_right) inf_le_left)
      rwa [e] at f
  refine ⟨main, reduced (restrict S D), ?_, ?_⟩
  · refine reduced_isComposition fun i hi ne => ?_
    have hi' : i < S.length := hi
    obtain ⟨_, _, _, _, h | h⟩ := main i hi'
    · exact absurd h ne
    · exact factorHas_of_iso UnrefinableSeries.isSimpleGroup_invariant (factorIso_symm h)
        (factorsHave_iff.1 hS i hi')
  · change jumps (restrict S D) (restrict S D).length ≤ S.length
    classical exact Nat.count_le _

/-- x.grp.series.jordan-holder.08.solution, the remark that normality of `D` matters: the image of
a subgroup that is not normal in a simple factor need be neither trivial nor everything. -/
theorem not_normal_image : IsSimpleGroup A5 ∧ ∃ D : Subgroup A5, ¬ D.Normal ∧ D ≠ ⊥ ∧ D ≠ ⊤ := by
  have := A5_simple
  let g : A5 := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by
    rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  have hg : orderOf g = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have c : Nat.card (Subgroup.zpowers g) = 2 := by rw [Nat.card_zpowers, hg]
  have b : Subgroup.zpowers g ≠ ⊥ := fun h => by
    rw [h, Subgroup.card_bot] at c; omega
  have t : Subgroup.zpowers g ≠ ⊤ := fun h => by
    rw [h, Subgroup.card_top, nat_card_alternatingGroup] at c
    simp [Nat.factorial] at c
  refine ⟨this, Subgroup.zpowers g, fun n => ?_, b, t⟩
  exact n.eq_bot_or_eq_top.elim b t

/-- x.grp.series.jordan-holder.08.solution. -/
theorem sol08 : type_of% @missing_step.{u} ∧ type_of% not_normal_image :=
  ⟨@missing_step, not_normal_image⟩

end Eight

/-! ### Exercise 9 -/

section Nine

/-- x.grp.series.jordan-holder.09.solution: `G > M > 1` is a composition series exactly when `M`
and `G ⧸ M` are simple. -/
theorem length_two {G : Type u} [Group G] (M : Subgroup G) [M.Normal] [IsSimpleGroup M]
    [IsSimpleGroup (G ⧸ M)] (T : Series G) (hT : T.IsComposition) :
    T.length = 2 ∧ ∃ _ : (tm T 1).Normal,
      (Nonempty (G ⧸ tm T 1 ≃* G ⧸ M) ∧ Nonempty (tm T 1 ≃* M)) ∨
      (Nonempty (G ⧸ tm T 1 ≃* M) ∧ Nonempty (tm T 1 ≃* G ⧸ M)) := by
  have M1 : M ≠ ⊥ := (Subgroup.nontrivial_iff_ne_bot M).1 inferInstance
  have Mtop : M ≠ ⊤ := fun h => by
    have : Subsingleton (G ⧸ M) := QuotientGroup.subsingleton_iff.2 h
    exact false_of_nontrivial_of_subsingleton (G ⧸ M)
  have T0 : T.length ≠ 0 := fun h => by
    have := subsingleton_of_length h
    exact M1 (Subsingleton.elim _ _)
  obtain ⟨N, _, B, hB, hN, rfl⟩ := exists_addTop hT T0
  have q : ∀ (K : Subgroup G) [K.Normal], FactorIso (⊤ : Subgroup G) K (⊤ : Subgroup (G ⧸ K)) ⊥ := by
    intro K _
    have := factorIso_comap (f := QuotientGroup.mk' K) (H' := ⊤) (K' := ⊥) (by simp) (normal_bot _)
    rwa [Subgroup.comap_top, MonoidHom.comap_bot, QuotientGroup.ker_mk'] at this
  have hM : FactorHas (fun Q _ => IsSimpleGroup Q) ⊤ M := by
    refine factorHas_of_iso UnrefinableSeries.isSimpleGroup_invariant (factorIso_symm (q M)) ?_
    have e : Factor (⊤ : Subgroup (G ⧸ M)) ⊥ ≃* G ⧸ M :=
      (QuotientGroup.quotientMulEquivOfEq (Subgroup.bot_subgroupOf _)).trans
        (QuotientGroup.quotientBot.trans Subgroup.topEquiv)
    exact ⟨normal_bot _, e.isSimpleGroup⟩
  have topFactor : ∀ (K : Subgroup G) [K.Normal], Factor (⊤ : Subgroup G) K ≃* G ⧸ K := by
    intro K _
    have h := q K
    exact (Classical.choice h.2.2).trans ((QuotientGroup.quotientMulEquivOfEq
      (Subgroup.bot_subgroupOf _)).trans (QuotientGroup.quotientBot.trans Subgroup.topEquiv))
  have iso : ∀ (K L : Subgroup G) [K.Normal] [L.Normal],
      FactorIso (⊤ : Subgroup K) (L.subgroupOf K) (⊤ : Subgroup G) L → L.subgroupOf K = ⊥ →
      Nonempty (K ≃* G ⧸ L) := by
    intro K L _ _ h e
    obtain ⟨_, _, ⟨f⟩⟩ := h
    have a : Factor (⊤ : Subgroup K) (L.subgroupOf K) ≃* K := by
      refine (QuotientGroup.quotientMulEquivOfEq ?_).trans
        (QuotientGroup.quotientBot.trans Subgroup.topEquiv)
      rw [e, Subgroup.bot_subgroupOf]
    exact ⟨a.symm.trans (f.trans (topFactor L))⟩
  change B.length + 1 = 2 ∧ ∃ _ : (tm (addTop B) 1).Normal, _
  rw [tm_addTop_one]
  by_cases h : N = M
  · subst h
    refine ⟨by rw [length_of_simple hB], inferInstance, .inl ⟨⟨MulEquiv.refl _⟩, ⟨MulEquiv.refl _⟩⟩⟩
  · have d := step_three M N hM hN (Ne.symm h)
    have DM : N.subgroupOf M = ⊥ := by
      refine (inferInstance : (N.subgroupOf M).Normal).eq_bot_or_eq_top.resolve_right fun e => ?_
      have le : M ≤ N := Subgroup.subgroupOf_eq_top.1 e
      obtain ⟨_, hNlt, _⟩ := (factorHas_isSimpleGroup_iff le_top).1 hN
      obtain ⟨_, _, hMmax⟩ := (factorHas_isSimpleGroup_iff le_top).1 hM
      rcases hMmax N le le_top (normal_top N) with h' | h'
      · exact h h'
      · exact hNlt.ne h'
    have DN : M.subgroupOf N = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have : (⟨x, Subgroup.mem_subgroupOf.1 hx⟩ : M) ∈ N.subgroupOf M :=
        Subgroup.mem_subgroupOf.2 x.2
      rw [DM, Subgroup.mem_bot] at this
      rw [Subgroup.mem_bot]
      exact Subtype.ext (by simpa using congrArg Subtype.val this)
    obtain ⟨eN⟩ := iso N M d.1 DN
    obtain ⟨eM⟩ := iso M N d.2.1 DM
    have : IsSimpleGroup N := eN.isSimpleGroup
    exact ⟨by rw [length_of_simple hB], inferInstance, .inr ⟨⟨eM.symm⟩, ⟨eN⟩⟩⟩

end Nine

/-! ### Exercise 10 -/

section Ten

open ArithmeticFunction

theorem cardFactors_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) (h : ∀ i ∈ s, f i ≠ 0) :
    Ω (∏ i ∈ s, f i) = ∑ i ∈ s, Ω (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      cardFactors_mul (h a (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.2 fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem bound {G : Type u} [Group G] [Finite G] (S : Series G) (hS : S.IsComposition) :
    S.length ≤ Ω (Nat.card G) ∧ (S.length = Ω (Nat.card G) ↔
      ∀ i : Fin S.length, ((S.term i.succ).relIndex (S.term i.castSucc)).Prime) := by
  set f : Fin S.length → ℕ := fun i => (S.term i.succ).relIndex (S.term i.castSucc) with hf
  have big : ∀ i, 1 < f i := by
    intro i
    obtain ⟨n, s⟩ := hS i
    have : Finite (Factor (S.term i.castSucc) (S.term i.succ)) :=
      inferInstanceAs (Finite (_ ⧸ _))
    exact Finite.one_lt_card (α := Factor (S.term i.castSucc) (S.term i.succ))
  have sum : Ω (Nat.card G) = ∑ i, Ω (f i) := by
    rw [← prod_relIndex S, cardFactors_finset_prod]
    intro i _
    exact Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one (big i))
  have one : ∀ i ∈ Finset.univ, 1 ≤ Ω (f i) := fun i _ => cardFactors_pos_iff_one_lt.2 (big i)
  have l : S.length = ∑ _i : Fin S.length, 1 := by simp
  refine ⟨?_, ?_⟩
  · rw [sum]; exact l.le.trans (Finset.sum_le_sum one)
  · rw [sum]
    constructor
    · intro h i
      exact cardFactors_eq_one_iff_prime.1
        ((Finset.sum_eq_sum_iff_of_le one).1 (l.symm.trans h) i (Finset.mem_univ _)).symm
    · intro h
      exact l.trans (Finset.sum_congr rfl fun i _ => (cardFactors_eq_one_iff_prime.2 (h i)).symm)

theorem omega60 : Ω 60 = 4 := by
  rw [show 60 = 2 * 2 * 3 * 5 by norm_num, cardFactors_mul (by norm_num) (by norm_num),
    cardFactors_mul (by norm_num) (by norm_num), cardFactors_mul (by norm_num) (by norm_num),
    cardFactors_apply_prime Nat.prime_two, cardFactors_apply_prime Nat.prime_three,
    cardFactors_apply_prime Nat.prime_five]

theorem omega120 : Ω 120 = 5 := by
  rw [show 120 = 2 * 60 by norm_num, cardFactors_mul (by norm_num) (by norm_num),
    cardFactors_apply_prime Nat.prime_two, omega60]

/-- x.grp.series.jordan-holder.10.solution. -/
theorem length_le_omega :
    (∀ (G : Type u) [Group G] [Finite G],
      (∃ S : Series G, S.IsComposition) ∧ ∀ S : Series G, S.IsComposition →
        S.length ≤ Ω (Nat.card G) ∧ (S.length = Ω (Nat.card G) ↔
          ∀ i : Fin S.length, ∃ _ : ((S.term i.succ).subgroupOf (S.term i.castSucc)).Normal,
            (Nat.card (Factor (S.term i.castSucc) (S.term i.succ))).Prime)) ∧
    ((∃ S : Series A5, S.IsComposition) ∧ Ω (Nat.card A5) = 4 ∧
      ∀ S : Series A5, S.IsComposition → S.length = 1) ∧
    ((∃ S : Series S5, S.IsComposition) ∧ Ω (Nat.card S5) = 5 ∧
      ∀ S : Series S5, S.IsComposition → S.length = 2) ∧
    ∀ (F : Type u) [Group F] [Finite F] [IsSimpleGroup F], (¬ ∀ x y : F, x * y = y * x) →
      2 ≤ Ω (Nat.card F) := by
  refine ⟨fun G _ _ => ⟨UnrefinableSeries.exists_composition_by_descent G, fun S hS => ?_⟩,
    ⟨UnrefinableSeries.exists_composition_by_descent A5, ?_, fun S hS => ?_⟩,
    ⟨⟨_, S5_series.1⟩, ?_, fun S hS => ?_⟩, fun F _ _ _ nc => ?_⟩
  · refine ⟨(bound S hS).1, (bound S hS).2.trans (forall_congr' fun i => ?_)⟩
    obtain ⟨n, _⟩ := hS i
    exact ⟨fun h => ⟨n, h⟩, fun ⟨_, h⟩ => h⟩
  · rw [nat_card_alternatingGroup]
    have : Nat.factorial (Nat.card (Fin 5)) / 2 = 60 := by simp [Nat.factorial]
    rw [this, omega60]
  · have := A5_simple
    exact length_of_simple hS
  · have : Nat.card S5 = 120 := by
      rw [Nat.card_perm]; simp [Nat.factorial]
    rw [this, omega120]
  · exact ((by_refinements (two (G := S5) (alternatingGroup (Fin 5))) S S5_series.1 hS).length_eq).symm
  · have h1 : 1 ≤ Ω (Nat.card F) := cardFactors_pos_iff_one_lt.2 Finite.one_lt_card
    have h2 : Ω (Nat.card F) ≠ 1 := fun h => by
      have : Fact (Nat.card F).Prime := ⟨cardFactors_eq_one_iff_prime.1 h⟩
      have : IsCyclic F := isCyclic_of_prime_card (p := Nat.card F) rfl
      let _ : CommGroup F := IsCyclic.commGroup
      exact nc mul_comm
    omega

end Ten

end Arche.Lessons.Sol.L7.B02
