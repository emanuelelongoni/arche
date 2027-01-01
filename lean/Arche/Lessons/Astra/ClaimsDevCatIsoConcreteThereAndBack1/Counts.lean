import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevCatIsoConcreteThereAndBack1.Counts

abbrev D (m : ℕ) := ↥m.divisors

def matchesDiv (m n : ℕ) : Prop :=
  ∃ t : D m ≃ D n, ∀ a b, a.val ∣ b.val ↔ (t a).val ∣ (t b).val

def pairs (m : ℕ) : ℕ :=
  Fintype.card {p : D m × D m // p.1.val ∣ p.2.val}

theorem preserved {m n : ℕ} (h : matchesDiv m n) :
    m.divisors.card = n.divisors.card ∧ pairs m = pairs n := by
  obtain ⟨t,ht⟩ := h
  constructor
  · simpa [D] using Fintype.card_congr t
  · exact Fintype.card_congr ((t.prodCongr t).subtypeEquiv fun p => ht p.1 p.2)


def signature (m : ℕ) : List ℕ :=
  (m.primeFactorsList.dedup.map (fun p => m.primeFactorsList.count p)).insertionSort (· ≤ ·)

theorem spec (m : ℕ) (_hm : 0 < m) (_hu : m ≤ 60) :
    (signature m : Multiset ℕ) = m.factorization.support.val.map m.factorization := by
  unfold signature
  rw [Multiset.coe_eq_coe.mpr (List.perm_insertionSort _ _)]
  simp only [Nat.primeFactorsList_count_eq]
  rfl


set_option maxHeartbeats 3000000 in
theorem exhaustive : ∀ i j : Fin 60,
    (i.val+1).divisors.card = (j.val+1).divisors.card →
    pairs (i.val+1) = pairs (j.val+1) →
    signature (i.val+1) = signature (j.val+1) := by
  decide +kernel

private lemma fibers (s : Finset ℕ) (f : ℕ → ℕ) (k : ℕ) :
    Fintype.card {x : s // f x.val = k} =
      ((s.val.map f).filter (· = k)).card := by
  let t := s.filter (fun x => f x = k)
  let e : {x : s // f x.val = k} ≃ ↥t :=
    { toFun := fun a => ⟨a.val.val, Finset.mem_filter.mpr ⟨a.val.property, a.property⟩⟩
      invFun := fun b => ⟨⟨b.val, (Finset.mem_filter.mp b.property).1⟩,
        (Finset.mem_filter.mp b.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Multiset.filter_map, Multiset.card_map]
  rfl

private lemma match_exp (f g : ℕ →₀ ℕ) (h : f.support.val.map f = g.support.val.map g) :
    ∃ e : Equiv.Perm ℕ, ∀ p, g (e p) = f p := by
  let parts (k : ℕ) : {x : f.support // f x.val = k} ≃ {x : g.support // g x.val = k} :=
    Fintype.equivOfCardEq (by rw [fibers, fibers, h])
  let e : ↥f.support ≃ ↥g.support := Equiv.ofFiberEquiv
    (f := fun x : f.support => f x.val) (g := fun x : g.support => g x.val) parts
  have he (x : f.support) : g (e x).val = f x.val :=
    Equiv.ofFiberEquiv_map (f := fun x : f.support => f x.val)
      (g := fun x : g.support => g x.val) parts x
  refine ⟨Equiv.extendSubtype e, fun p => ?_⟩
  by_cases hp : p ∈ f.support
  · rw [Equiv.extendSubtype_apply_of_mem e p hp]
    exact he ⟨p,hp⟩
  · exact (Finsupp.notMem_support_iff.mp (Equiv.extendSubtype_not_mem e p hp)).trans
      (Finsupp.notMem_support_iff.mp hp).symm

private noncomputable def coords {m : ℕ} (hm : 0 < m) :
    ↥m.divisors ≃ {f : ℕ →₀ ℕ // f ≤ m.factorization} where
  toFun a := ⟨a.val.factorization, (Nat.factorization_le_iff_dvd
    (Nat.pos_of_mem_divisors a.property).ne' hm.ne').mpr (Nat.mem_divisors.mp a.property).1⟩
  invFun f := ⟨f.val.prod (· ^ ·), Nat.mem_divisors.mpr
    ⟨Nat.prod_pow_dvd_of_le_factorization f.property, hm.ne'⟩⟩
  left_inv a := Subtype.ext (Nat.prod_factorization_pow_eq_self
    (Nat.pos_of_mem_divisors a.property).ne')
  right_inv f := Subtype.ext (Nat.factorization_prod_pow_eq_self_of_le_factorization f.property)

theorem iso {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : m.factorization.support.val.map m.factorization =
      n.factorization.support.val.map n.factorization) :
    ∃ t : (↥m.divisors) ≃ (↥n.divisors), ∀ a b, a.val ∣ b.val ↔ (t a).val ∣ (t b).val := by
  obtain ⟨e,he⟩ := match_exp _ _ h
  let r : (ℕ →₀ ℕ) ≃ (ℕ →₀ ℕ) := (Finsupp.domCongr e).toEquiv
  have re (f : ℕ →₀ ℕ) (p : ℕ) : r f (e p) = f p := by
    change f (e.symm (e p)) = _
    rw [Equiv.symm_apply_apply]
  have le (f g : ℕ →₀ ℕ) : f ≤ g ↔ r f ≤ r g := by
    rw [Finsupp.le_def, Finsupp.le_def, e.surjective.forall (p := fun q => r f q ≤ r g q)]
    simp only [re]
  have eq : r m.factorization = n.factorization := by
    ext p
    obtain ⟨q,rfl⟩ := e.surjective p
    rw [re,he]
  let E : {f : ℕ →₀ ℕ // f ≤ m.factorization} ≃ {f : ℕ →₀ ℕ // f ≤ n.factorization} :=
    r.subtypeEquiv (fun f => by rw [← eq, ← le])
  let t := (coords hm).trans (E.trans (coords hn).symm)
  have ht (a : m.divisors) : (t a).val.factorization = r a.val.factorization := by
    change ((coords hn) ((coords hn).symm (E (coords hm a)))).val = _
    rw [Equiv.apply_symm_apply]
    rfl
  refine ⟨t,fun a b => ?_⟩
  rw [← Nat.factorization_le_iff_dvd (Nat.pos_of_mem_divisors a.property).ne'
      (Nat.pos_of_mem_divisors b.property).ne',
    ← Nat.factorization_le_iff_dvd (Nat.pos_of_mem_divisors (t a).property).ne'
      (Nat.pos_of_mem_divisors (t b).property).ne', ht, ht, ← le]


def exps (m : ℕ) := m.factorization.support.val.map m.factorization

theorem certificate :
    (∀ m n : ℕ, 0 < m → 0 < n → matchesDiv m n → pairs m = pairs n) ∧
    (∀ m n : ℕ, 1 ≤ m → m ≤ 60 → 1 ≤ n → n ≤ 60 →
      (matchesDiv m n ↔ m.divisors.card = n.divisors.card ∧ pairs m = pairs n) ∧
      (matchesDiv m n ↔ exps m = exps n)) := by
  refine ⟨fun _ _ _ _ h => (preserved h).2, ?_⟩
  intro m n hm hu hn hv
  have step (h : m.divisors.card = n.divisors.card ∧ pairs m = pairs n) :
      exps m = exps n := by
    have test := exhaustive ⟨m-1,by omega⟩ ⟨n-1,by omega⟩
    dsimp only at test
    rw [Nat.sub_add_cancel hm, Nat.sub_add_cancel hn] at test
    unfold exps
    rw [← spec m hm hu, ← spec n hn hv, test h.1 h.2]
  exact ⟨⟨preserved, fun h => iso hm hn (step h)⟩,
    ⟨fun h => step (preserved h), iso hm hn⟩⟩

end Arche.Lessons.Astra.ClaimsDevCatIsoConcreteThereAndBack1.Counts
