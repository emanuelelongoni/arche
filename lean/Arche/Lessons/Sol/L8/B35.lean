import Mathlib
import Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Polyhedral
import Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups2.Smallest

/-!
Witnesses of eight false claims from technique pages.
-/

namespace Arche.Lessons.Sol.L8.B35

open Equiv Subgroup
open scoped commutatorElement
open scoped Pointwise

/-! ### Shared facts -/

lemma small_comm (G : Type*) [Group G] [Finite G] (h : Nat.card G < 6) (x y : G) :
    x * y = y * x := by
  have pos : 0 < Nat.card G := Nat.card_pos
  have cyc : IsCyclic G → x * y = y * x := fun hc => by
    let := hc.commGroup
    exact mul_comm x y
  obtain h1 | h1 | h1 | h1 | h1 : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨
      Nat.card G = 4 ∨ Nat.card G = 5 := by omega
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h1).1
    exact Subsingleton.elim _ _
  · have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    exact cyc (isCyclic_of_prime_card h1)
  · have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    exact cyc (isCyclic_of_prime_card h1)
  · have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    let := IsPGroup.commGroupOfCardEqPrimeSq (p := 2) (G := G) (by rw [h1]; norm_num)
    exact mul_comm x y
  · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact cyc (isCyclic_of_prime_card h1)

lemma card_perm3 : Nat.card (Perm (Fin 3)) = 6 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma card_perm4 : Nat.card (Perm (Fin 4)) = 24 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- A commutative image of a symmetric group has at most two elements. -/
lemma comm_image {n : ℕ} {Q : Type*} [CommGroup Q] (f : Perm (Fin n) →* Q)
    (hf : Function.Surjective f) : Nat.card Q ≤ 2 := by
  by_cases h : ∃ s : Perm (Fin n), s.IsSwap
  · obtain ⟨s, x, y, hxy, rfl⟩ := h
    set t := f (swap x y) with ht
    have t2 : t ^ 2 = 1 := by
      rw [ht, ← map_pow, sq, swap_mul_self, map_one]
    have le : (⊤ : Subgroup (Perm (Fin n))) ≤ (zpowers t).comap f := by
      rw [← Perm.closure_isSwap, closure_le]
      rintro _ ⟨u, v, huv, rfl⟩
      have : f (swap u v) = t := isConj_iff_eq.mp (f.map_isConj (Perm.isConj_swap huv hxy))
      change f (swap u v) ∈ zpowers t
      rw [this]; exact mem_zpowers t
    have top : zpowers t = ⊤ := by
      rw [eq_top_iff]
      intro q _
      obtain ⟨g, rfl⟩ := hf q
      exact le (mem_top g)
    have : Nat.card Q = orderOf t := by
      rw [← Nat.card_zpowers, top, card_top]
    rw [this]
    exact Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one t2)
  · have : (⊤ : Subgroup (Perm (Fin n))) = ⊥ := by
      rw [← Perm.closure_isSwap, closure_eq_bot_iff]
      intro s hs
      exact absurd ⟨s, hs⟩ h
    have triv : ∀ g : Perm (Fin n), g = 1 := fun g => by
      have : g ∈ (⊥ : Subgroup (Perm (Fin n))) := this ▸ mem_top g
      exact mem_bot.mp this
    have : Subsingleton Q := ⟨fun a b => by
      obtain ⟨g, rfl⟩ := hf a
      obtain ⟨h, rfl⟩ := hf b
      rw [triv g, triv h]⟩
    exact (Finite.card_le_one_iff_subsingleton.mpr this).trans (by norm_num)

lemma ab_index {n k : ℕ} (hk : 2 < k) (S : Subgroup (Group.Abelianization (Perm (Fin n)))) :
    S.index ≠ k := by
  intro h
  have := comm_image ((QuotientGroup.mk' S).comp Group.Abelianization.of)
    ((QuotientGroup.mk'_surjective S).comp (QuotientGroup.mk_surjective))
  rw [← index_eq_card, h] at this
  omega

/-- The abelianisation of a symmetric group on at least two points is `C₂`. -/
lemma ab_C2 {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (Group.Abelianization (Perm (Fin n)) ≃* Multiplicative (ZMod 2)) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have le : Nat.card (Group.Abelianization (Perm (Fin n))) ≤ 2 :=
    comm_image Group.Abelianization.of QuotientGroup.mk_surjective
  have s : Function.Surjective (Group.Abelianization.lift (Perm.sign (α := Fin n))) := by
    intro u
    obtain ⟨g, hg⟩ := Perm.sign_surjective (Fin n) u
    exact ⟨Group.Abelianization.of g, by rw [Group.Abelianization.lift_apply_of, hg]⟩
  have ge := Nat.card_le_card_of_surjective _ s
  have units : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; rfl
  have two : Nat.card (Group.Abelianization (Perm (Fin n))) = 2 := by omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := isCyclic_of_prime_card two
  exact ⟨mulEquivOfCyclicCardEq (two.trans (by simp))⟩

/-- The subgroup `{1, x}` for an element with `x * x = 1`. -/
def two {G : Type*} [Group G] (x : G) (h : x * x = 1) : Subgroup G where
  carrier := {g | g = 1 ∨ g = x}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp [h]
  inv_mem' := by
    rintro a (rfl | rfl)
    · simp
    · exact Or.inr (inv_eq_of_mul_eq_one_right h)

lemma mem_two {G : Type*} [Group G] {x : G} {h : x * x = 1} {g : G} :
    g ∈ two x h ↔ g = 1 ∨ g = x := Iff.rfl

lemma two_eq {G : Type*} [Group G] (x : G) (h : x * x = 1) : two x h = zpowers x := by
  apply le_antisymm
  · rintro g (rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _
  · rw [zpowers_le]; exact Or.inr rfl

lemma card_two {G : Type*} [Group G] (x : G) (h : x * x = 1) (hx : x ≠ 1) :
    Nat.card (two x h) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rw [two_eq, Nat.card_zpowers]
  exact orderOf_eq_prime (by rw [sq, h]) hx

/-! ### Subgroups of every index -/

/-- The four elements `e, (12)(34), (13)(24), (14)(23)`. -/
def V : Subgroup (Perm (Fin 4)) where
  carrier := {g | g = 1 ∨ g = swap 0 1 * swap 2 3 ∨ g = swap 0 2 * swap 1 3 ∨
    g = swap 0 3 * swap 1 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      simp only [Set.mem_ofPred_eq] <;> decide
  inv_mem' := by
    rintro a (rfl | rfl | rfl | rfl) <;> simp only [Set.mem_ofPred_eq] <;> decide

instance : DecidablePred (· ∈ V) := fun g => inferInstanceAs (Decidable (g = 1 ∨
  g = swap 0 1 * swap 2 3 ∨ g = swap 0 2 * swap 1 3 ∨ g = swap 0 3 * swap 1 2))

instance V_normal : V.Normal :=
  ⟨by
    have : ∀ n : Perm (Fin 4), n ∈ V → ∀ g : Perm (Fin 4), g * n * g⁻¹ ∈ V := by decide
    exact this⟩

lemma card_V : Nat.card V = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma index_V : V.index = 6 := by
  have := V.card_mul_index
  rw [card_V, card_perm4] at this
  omega

/-- `S₄ / V₄ ≅ S₃`. -/
lemma quot_V : Nonempty (Perm (Fin 3) ≃* Perm (Fin 4) ⧸ V) := by
  let j : Perm (Fin 3) →* Perm (Fin 4) :=
    Perm.extendDomainHom (finSuccAboveEquiv (3 : Fin 4))
  have key : ∀ g : Perm (Fin 3), j g ∈ V → g = 1 := by
    intro g hg
    have fix : j g 3 = 3 := Perm.extendDomain_apply_not_subtype g _ (by simp)
    have only : ∀ v : Perm (Fin 4), v ∈ V → v 3 = 3 → v = 1 := by decide
    apply Perm.extendDomainHom_injective (finSuccAboveEquiv (3 : Fin 4))
    rw [map_one]
    exact only _ hg fix
  have inj : Function.Injective ((QuotientGroup.mk' V).comp j) := by
    rw [injective_iff_map_eq_one]
    intro g hg
    exact key g ((QuotientGroup.eq_one_iff _).mp hg)
  have card : Nat.card (Perm (Fin 4) ⧸ V) = Nat.card (Perm (Fin 3)) := by
    rw [← index_eq_card, index_V, card_perm3]
  exact ⟨MulEquiv.ofBijective _ (inj.bijective_of_nat_card_le card.le)⟩

lemma prime_index {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (p : ℕ) (hp : p.Prime)
    (h : N.index = p) : IsCyclic (G ⧸ N) ∧ commutator G ≤ N := by
  have : Fact p.Prime := ⟨hp⟩
  have c : IsCyclic (G ⧸ N) := isCyclic_of_prime_card (p := p) (by rw [← index_eq_card, h])
  refine ⟨c, ?_⟩
  let := c.commGroup
  exact (Normal.quotient_commutative_iff_commutator_le).mp ⟨⟨fun a b => mul_comm a b⟩⟩

lemma prime_sq_index {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (p : ℕ) (hp : p.Prime)
    (h : N.index = p ^ 2) : commutator G ≤ N := by
  have : Fact p.Prime := ⟨hp⟩
  let := IsPGroup.commGroupOfCardEqPrimeSq (p := p) (G := G ⧸ N) (by rw [← index_eq_card, h])
  exact (Normal.quotient_commutative_iff_commutator_le).mp ⟨⟨fun a b => mul_comm a b⟩⟩

set_option maxHeartbeats 1000000 in
/-- `tech.abelianise.false-subgroups-of-every-index.witness` -/
theorem subgroups_of_every_index :
    ((∀ S : Subgroup (Group.Abelianization (Perm (Fin 3))), S.index ≠ 3) ∧
      (zpowers (swap 0 1 : Perm (Fin 3))).index = 3 ∧
      (zpowers (swap 0 2 : Perm (Fin 3))).index = 3 ∧
      (zpowers (swap 1 2 : Perm (Fin 3))).index = 3 ∧
      zpowers (swap 0 1 : Perm (Fin 3)) ≠ zpowers (swap 0 2) ∧
      zpowers (swap 0 1 : Perm (Fin 3)) ≠ zpowers (swap 1 2) ∧
      zpowers (swap 0 2 : Perm (Fin 3)) ≠ zpowers (swap 1 2) ∧
      ¬ (zpowers (swap 0 1 : Perm (Fin 3))).Normal ∧
      ¬ (zpowers (swap 0 2 : Perm (Fin 3))).Normal ∧
      ¬ (zpowers (swap 1 2 : Perm (Fin 3))).Normal) ∧
    (Nonempty (Group.Abelianization (Perm (Fin 3)) ≃* Multiplicative (ZMod 2)) ∧
      Nonempty (Group.Abelianization (Perm (Fin 4)) ≃* Multiplicative (ZMod 2))) ∧
    (¬ ∀ (G : Type) [Group G] (n : ℕ), (∀ S : Subgroup (Group.Abelianization G), S.index ≠ n) →
        ∀ H : Subgroup G, H.index ≠ n) ∧
    (∀ (G : Type) [CommGroup G], ∃ e : G ≃* Group.Abelianization G,
        ∀ H : Subgroup G, (H.map e.toMonoidHom).index = H.index) ∧
    ((∀ (G : Type) [Group G] [Finite G], Nat.card G < 6 → ∀ x y : G, x * y = y * x) ∧
      Nat.card (Perm (Fin 3)) = 6 ∧ ¬ ∀ x y : Perm (Fin 3), x * y = y * x) ∧
    (V.Normal ∧ V.index = 6 ∧
      (∀ S : Subgroup (Group.Abelianization (Perm (Fin 4))), S.index ≠ 6) ∧
      Nonempty (Perm (Fin 3) ≃* Perm (Fin 4) ⧸ V) ∧
      ¬ ∀ x y : Perm (Fin 4) ⧸ V, x * y = y * x) ∧
    (∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal] (p : ℕ), p.Prime →
      (N.index = p → IsCyclic (G ⧸ N) ∧ commutator G ≤ N) ∧
      (N.index = p ^ 2 → commutator G ≤ N)) := by
  have idx : ∀ x y : Fin 3, x ≠ y → (zpowers (swap x y : Perm (Fin 3))).index = 3 := by
    intro x y h
    have h2 : swap x y * swap x y = 1 := swap_mul_self x y
    have := (two (swap x y) h2).card_mul_index
    rw [card_two _ _ (by rwa [Ne, Perm.one_def, swap_eq_refl_iff]), card_perm3,
      two_eq] at this
    omega
  have mem : ∀ (x y : Fin 3) (g : Perm (Fin 3)),
      g ∈ zpowers (swap x y : Perm (Fin 3)) ↔ g = 1 ∨ g = swap x y := by
    intro x y g
    rw [← two_eq _ (swap_mul_self x y)]
    rfl
  have ne : ∀ a b c d : Fin 3, swap a b ≠ (1 : Perm (Fin 3)) → swap a b ≠ swap c d →
      zpowers (swap a b : Perm (Fin 3)) ≠ zpowers (swap c d) := by
    intro a b c d h1 h2 e
    have : swap a b ∈ zpowers (swap c d : Perm (Fin 3)) := e ▸ mem_zpowers _
    rw [mem] at this
    exact this.elim h1 h2
  have nn : ∀ (x y : Fin 3) (g : Perm (Fin 3)), g * swap x y * g⁻¹ ≠ 1 →
      g * swap x y * g⁻¹ ≠ swap x y → ¬ (zpowers (swap x y : Perm (Fin 3))).Normal := by
    intro x y g h1 h2 hn
    have := hn.conj_mem _ (mem_zpowers _) g
    rw [mem] at this
    exact this.elim h1 h2
  have i3 : ∀ S : Subgroup (Group.Abelianization (Perm (Fin 3))), S.index ≠ 3 :=
    ab_index (by norm_num)
  have nc : ¬ ∀ x y : Perm (Fin 3), x * y = y * x := by decide
  refine ⟨⟨i3, idx 0 1 (by decide), idx 0 2 (by decide), idx 1 2 (by decide),
    ne 0 1 0 2 (by decide) (by decide), ne 0 1 1 2 (by decide) (by decide),
    ne 0 2 1 2 (by decide) (by decide),
    nn 0 1 (swap 0 2) (by decide) (by decide), nn 0 2 (swap 0 1) (by decide) (by decide),
    nn 1 2 (swap 0 1) (by decide) (by decide)⟩,
    ⟨ab_C2 (by norm_num), ab_C2 (by norm_num)⟩, ?_, ?_,
    ⟨fun G _ _ h => small_comm G h, card_perm3, nc⟩,
    ⟨V_normal, index_V, ab_index (by norm_num), quot_V, ?_⟩, ?_⟩
  · intro h
    exact h (Perm (Fin 3)) 3 i3 _ (idx 0 1 (by decide))
  · intro G _
    obtain ⟨e⟩ : Nonempty (G ≃* Group.Abelianization G) := ⟨Group.Abelianization.equivOfComm⟩
    exact ⟨e, fun H => H.index_map_equiv e⟩
  · intro h
    obtain ⟨e⟩ := quot_V
    apply nc
    intro x y
    apply e.injective
    rw [map_mul, map_mul]
    exact h _ _
  · intro G _ N _ p hp
    exact ⟨prime_index N p hp, prime_sq_index N p hp⟩

/-! ### Trivial abelianisation -/

open Arche.Lessons.Next.N2Obey ThreeOrders in
open Arche.Lessons.Astra.FreePresentationsOfStandardGroups1 in
/-- `tech.abelianise.false-trivial-abelianisation-means-trivial.witness` -/
theorem trivial_abelianisation :
    (Submodule.span ℤ ({(2, 0), (0, 3), (5, 5)} : Set (ℤ × ℤ)) = ⊤) ∧
    commutator (T 2 3 5) = ⊤ ∧
    (orderOf Polyhedral.x5 = 2 ∧ orderOf Polyhedral.y5 = 3 ∧
      orderOf (Polyhedral.x5 * Polyhedral.y5) = 5 ∧
      (∀ i : Fin 5, (Polyhedral.x5 * Polyhedral.y5).1 i = (![3, 0, 4, 2, 1] : Fin 5 → Fin 5) i)) ∧
    (∃ e : T 2 3 5 ≃* alternatingGroup (Fin 5),
      e (a 2 3 5) = Polyhedral.x5 ∧ e (b 2 3 5) = Polyhedral.y5) ∧
    Nat.card (T 2 3 5) = 60 ∧
    (∀ (H : Type) [Group H] [Finite H] [Nontrivial H], commutator H = ⊤ →
      60 ≤ Nat.card H ∧ (Nat.card H = 60 → Nonempty (H ≃* T 2 3 5))) ∧
    (¬ ∀ (G : Type) [Group G], (∀ (A : Type) [CommGroup A] (f : G →* A), f = 1) →
      Subsingleton G) := by
  have model := Polyhedral.certificate.2.2.2.1
  obtain ⟨card, e, ea, eb⟩ := model
  have perfect : commutator (T 2 3 5) = ⊤ := by
    let q : T 2 3 5 →* Group.Abelianization (T 2 3 5) := Group.Abelianization.of
    have ha : q (a 2 3 5) ^ 2 = 1 := by rw [← map_pow, a_pow, map_one]
    have hb : q (b 2 3 5) ^ 3 = 1 := by rw [← map_pow, b_pow, map_one]
    have hab : (q (a 2 3 5) * q (b 2 3 5)) ^ 5 = 1 := by
      rw [← map_mul, ← map_pow, ab_pow, map_one]
    set x := q (a 2 3 5) with hx
    set y := q (b 2 3 5) with hy
    have x5 : x ^ 5 = x := by
      calc x ^ 5 = (x ^ 2) ^ 2 * x := by rw [← pow_mul, ← pow_succ]
        _ = x := by rw [ha, one_pow, one_mul]
    have y5 : y ^ 5 = y ^ 2 := by
      calc y ^ 5 = y ^ 3 * y ^ 2 := pow_add y 3 2
        _ = y ^ 2 := by rw [hb, one_mul]
    have rel : x * y ^ 2 = 1 := by
      have := hab
      rw [mul_pow, x5, y5] at this
      exact this
    have xy : x = y := by
      have : x * y ^ 2 = y * y ^ 2 := by rw [rel, ← pow_succ', hb]
      exact mul_right_cancel this
    have y1 : y = 1 := by
      rw [xy] at ha
      calc y = y ^ 2 * y := by rw [ha, one_mul]
        _ = 1 := by rw [← pow_succ, hb]
    have x1 : x = 1 := xy.trans y1
    have gens : (⊤ : Subgroup (T 2 3 5)) ≤ q.ker := by
      rw [← PresentedGroup.closure_range_of, closure_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact x1
      · exact y1
    rw [← Group.Abelianization.ker_of]
    exact top_le_iff.mp gens
  have o2 : orderOf Polyhedral.x5 = 2 := orderOf_eq_prime (by decide) (by decide)
  have o3 : orderOf Polyhedral.y5 = 3 := orderOf_eq_prime (by decide) (by decide)
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have o5 : orderOf (Polyhedral.x5 * Polyhedral.y5) = 5 :=
    orderOf_eq_prime (by decide) (by decide)
  refine ⟨?_, perfect, ⟨o2, o3, o5, by decide⟩, ⟨e, ea, eb⟩, card, ?_, ?_⟩
  · rw [eq_top_iff]
    rintro ⟨m, n⟩ -
    set S := Submodule.span ℤ ({(2, 0), (0, 3), (5, 5)} : Set (ℤ × ℤ))
    have u : ((2, 0) : ℤ × ℤ) ∈ S := Submodule.subset_span (by simp)
    have v : ((0, 3) : ℤ × ℤ) ∈ S := Submodule.subset_span (by simp)
    have w : ((5, 5) : ℤ × ℤ) ∈ S := Submodule.subset_span (by simp)
    have p : ((1, 2) : ℤ × ℤ) ∈ S := by
      have := S.sub_mem (S.sub_mem w (S.smul_mem 2 u)) v
      simpa using this
    have e2 : ((0, 1) : ℤ × ℤ) ∈ S := by
      have := S.sub_mem (S.sub_mem (S.smul_mem 2 p) u) v
      simpa using this
    have e1 : ((1, 0) : ℤ × ℤ) ∈ S := by
      have := S.sub_mem p (S.smul_mem 2 e2)
      simpa using this
    have := S.add_mem (S.smul_mem m e1) (S.smul_mem n e2)
    simpa using this
  · intro H _ _ _ hH
    have bad : ¬ Group.IsSolvable H := by
      intro s
      exact (Group.IsSolvable.commutator_lt_top_of_nontrivial H).ne hH
    have big := Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups2.Smallest.certificate.1 H
    constructor
    · by_contra h
      have := (big (by omega) bad).1
      omega
    · intro h
      obtain ⟨f⟩ := (big h.le bad).2.2.2
      exact ⟨f.trans e.symm⟩
  · intro h
    have sub : Subsingleton (T 2 3 5) := h (T 2 3 5) (fun A _ f => by
      have : commutator (T 2 3 5) ≤ f.ker := by
        rw [_root_.commutator_def, commutator_le]
        intro u _ v _
        rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact mul_comm _ _
      rw [perfect] at this
      apply MonoidHom.ext
      intro g
      exact this (mem_top g))
    have : Finite (T 2 3 5) := Finite.of_equiv _ e.symm.toEquiv
    have one : Nat.card (T 2 3 5) ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr sub
    rw [show Nat.card (T 2 3 5) = 60 from card] at one
    omega

/-! ### Intersection of two products -/

abbrev K4 := Multiplicative (ZMod 2 × ZMod 2)

/-- `tech.apply-dedekind-modular-law.false-intersection-of-two-products.witness` -/
theorem intersection_of_products :
    (let a : K4 := Multiplicative.ofAdd (1, 0)
     let b : K4 := Multiplicative.ofAdd (0, 1)
     let H := zpowers a
     let K := zpowers b
     let N := zpowers (a * b)
     N.Normal ∧ (H : Set K4) * (N : Set K4) = Set.univ ∧ (K : Set K4) * (N : Set K4) = Set.univ ∧
       ((H ⊓ K : Subgroup K4) : Set K4) * (N : Set K4) = N ∧ Nat.card N = 2 ∧ Nat.card K4 = 4 ∧
       H ⊓ (K ⊔ N) = H ∧ H ⊓ K = ⊥) ∧
    (¬ ∀ (G : Type) [Group G] (N H K : Subgroup G) [N.Normal],
        (H : Set G) * (N : Set G) ∩ ((K : Set G) * (N : Set G)) =
          ((H ⊓ K : Subgroup G) : Set G) * (N : Set G)) ∧
    (∀ (G : Type) [Group G] [Finite G],
      (Nat.card G < 4 ∨ (Nat.card G = 4 ∧ IsCyclic G)) → ∀ N H K : Subgroup G,
        (H : Set G) * (N : Set G) ∩ ((K : Set G) * (N : Set G)) =
          ((H ⊓ K : Subgroup G) : Set G) * (N : Set G)) := by
  have W : (let a : K4 := Multiplicative.ofAdd (1, 0)
     let b : K4 := Multiplicative.ofAdd (0, 1)
     let H := zpowers a
     let K := zpowers b
     let N := zpowers (a * b)
     N.Normal ∧ (H : Set K4) * (N : Set K4) = Set.univ ∧ (K : Set K4) * (N : Set K4) = Set.univ ∧
       ((H ⊓ K : Subgroup K4) : Set K4) * (N : Set K4) = N ∧ Nat.card N = 2 ∧ Nat.card K4 = 4 ∧
       H ⊓ (K ⊔ N) = H ∧ H ⊓ K = ⊥) := by
    intro a b H K N
    have sq : ∀ x : K4, x * x = 1 := by decide
    have mem : ∀ x g : K4, g ∈ zpowers x ↔ g = 1 ∨ g = x := by
      intro x g
      rw [← two_eq x (sq x)]; rfl
    have key : ∀ x y : K4, x ≠ 1 → y ≠ 1 → x ≠ y →
        (zpowers x : Set K4) * (zpowers y : Set K4) = Set.univ := by
      intro x y h1 h2 h3
      apply Set.eq_univ_of_forall
      intro g
      rw [Set.mem_mul]
      set_option synthInstance.maxSize 1000 in
      set_option synthInstance.maxHeartbeats 100000 in
      have : ∀ x y g : K4, x ≠ 1 → y ≠ 1 → x ≠ y →
          ∃ u v : K4, (u = 1 ∨ u = x) ∧ (v = 1 ∨ v = y) ∧ u * v = g := by decide
      obtain ⟨u, v, hu, hv, e⟩ := this x y g h1 h2 h3
      exact ⟨u, (mem _ _).mpr hu, v, (mem _ _).mpr hv, e⟩
    have bot : H ⊓ K = ⊥ := by
      rw [eq_bot_iff]
      rintro g ⟨h1, h2⟩
      have h1 := (mem a g).mp h1
      have h2 := (mem b g).mp h2
      rw [mem_bot]
      rcases h1 with h1 | h1
      · exact h1
      rcases h2 with h2 | h2
      · exact h2
      exact absurd (h1.symm.trans h2) (by decide)
    have KN : (K : Set K4) * (N : Set K4) = Set.univ :=
      key b (a * b) (by decide) (by decide) (by decide)
    refine ⟨inferInstance, key a (a * b) (by decide) (by decide) (by decide), KN, ?_, ?_, ?_, ?_, bot⟩
    · rw [bot, coe_bot, Set.singleton_one, one_mul]
    · show Nat.card (zpowers (a * b)) = 2
      rw [← two_eq _ (sq _)]
      exact card_two _ _ (by decide)
    · rw [Nat.card_eq_fintype_card]; decide
    · have : K ⊔ N = ⊤ := by
        rw [eq_top_iff]
        intro g _
        have : g ∈ (K : Set K4) * (N : Set K4) := KN ▸ Set.mem_univ g
        obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp this
        exact mul_mem_sup hu hv
      rw [this, inf_top_eq]
  refine ⟨W, ?_, ?_⟩
  · intro h
    obtain ⟨n, hn, kn, mid, c, c4, -, -⟩ := W
    have := h K4 (zpowers (Multiplicative.ofAdd (1, 0) * Multiplicative.ofAdd (0, 1)))
      (zpowers (Multiplicative.ofAdd (1, 0))) (zpowers (Multiplicative.ofAdd (0, 1)))
    rw [hn, kn, mid, Set.inter_self] at this
    have t : (zpowers (Multiplicative.ofAdd (1, 0) * Multiplicative.ofAdd (0, 1) : K4)) = ⊤ := by
      rw [eq_top_iff]
      intro g _
      have m : g ∈ (Set.univ : Set K4) := Set.mem_univ g
      rw [this] at m
      exact m
    rw [t, card_top, c4] at c
    omega
  · intro G _ _ hG N H K
    have chain : ∀ H K : Subgroup G, H ≤ K ∨ K ≤ H := by
      intro H K
      by_cases hH : H = ⊥
      · exact Or.inl (hH ▸ bot_le)
      by_cases hK : K = ⊥
      · exact Or.inr (hK ▸ bot_le)
      by_cases hH' : H = ⊤
      · exact Or.inr (hH' ▸ le_top)
      by_cases hK' : K = ⊤
      · exact Or.inl (hK' ▸ le_top)
      have proper : ∀ L : Subgroup G, L ≠ ⊥ → L ≠ ⊤ → Nat.card G = 4 ∧ Nat.card L = 2 := by
        intro L h1 h2
        have d := L.card_subgroup_dvd_card
        have n1 : Nat.card L ≠ 1 := fun h => h1 (L.eq_bot_of_card_eq h)
        have n2 : Nat.card L ≠ Nat.card G := fun h => h2 (L.eq_top_of_card_eq h)
        have pos : 0 < Nat.card L := Nat.card_pos
        have le := Nat.le_of_dvd Nat.card_pos d
        have G4 : Nat.card G ≤ 4 := by omega
        have gpos : 0 < Nat.card G := Nat.card_pos
        obtain ⟨m, hm⟩ := d
        have m2 : 2 ≤ m := by
          rcases m with _ | _ | m
          · omega
          · omega
          · omega
        have : 2 * Nat.card L ≤ Nat.card G := by
          rw [hm, mul_comm]; exact Nat.mul_le_mul_left _ m2
        omega
      obtain ⟨g4, cH⟩ := proper H hH hH'
      obtain ⟨-, cK⟩ := proper K hK hK'
      have cyc : IsCyclic G := by
        rcases hG with h | h
        · omega
        · exact h.2
      have one : ∀ L : Subgroup G, Nat.card L = 2 → ∃ t : G, orderOf t = 2 ∧ L = zpowers t := by
        intro L hL
        have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
        have : IsCyclic L := isCyclic_of_prime_card hL
        obtain ⟨t, ht⟩ := L.isCyclic_iff_exists_zpowers_eq.mp this
        refine ⟨t, ?_, ht.symm⟩
        rw [← Nat.card_zpowers, ht, hL]
      obtain ⟨s, hs, rfl⟩ := one H cH
      obtain ⟨t, ht, rfl⟩ := one K cK
      have : s = t := by
        have := Fintype.ofFinite G
        classical
        have count := IsCyclic.card_orderOf_eq_totient (α := G) (d := 2)
          (by rw [← Nat.card_eq_fintype_card, g4]; norm_num)
        rw [Nat.totient_two] at count
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp count
        have hs' : s ∈ ({u} : Finset G) := hu ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
        have ht' : t ∈ ({u} : Finset G) := hu ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
        rw [Finset.mem_singleton] at hs' ht'
        rw [hs', ht']
      exact Or.inl (this ▸ le_rfl)
    rcases chain H K with h | h
    · rw [inf_eq_left.mpr h]
      exact Set.inter_eq_left.mpr (Set.mul_subset_mul_right h)
    · rw [inf_eq_right.mpr h]
      exact Set.inter_eq_right.mpr (Set.mul_subset_mul_right h)

/-! ### Join in place of product -/

open DihedralGroup

def L4 : Subgroup (DihedralGroup 4) where
  carrier := {g | g = 1 ∨ g = r 2 ∨ g = sr 0 ∨ g = sr 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      simp only [Set.mem_ofPred_eq] <;> decide
  inv_mem' := by
    rintro a (rfl | rfl | rfl | rfl) <;> simp only [Set.mem_ofPred_eq] <;> decide

/-- `tech.apply-dedekind-modular-law.false-join-in-place-of-product.witness` -/
theorem join_in_place_of_product :
    (let H := zpowers (sr 0 : DihedralGroup 4)
     let K := zpowers (sr 1 : DihedralGroup 4)
     (sr 0 : DihedralGroup 4) * sr 1 = r 1 ∧ closure {r 1, sr 0} = (⊤ : Subgroup (DihedralGroup 4)) ∧
       H ⊔ K = ⊤ ∧ H ≤ L4 ∧ (sr 1 : DihedralGroup 4) ∉ L4 ∧ K ⊓ L4 = ⊥ ∧
       H ⊔ (K ⊓ L4) = H ∧ H ≠ L4 ∧
       (⊥ < H ∧ H < L4 ∧ L4 < ⊤ ∧ ⊥ < K ∧ K < ⊤ ∧ L4 ⊓ K = ⊥ ∧ H ⊔ K = ⊤) ∧
       (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) = {1, sr 0, sr 1, r 1} ∧
       ({1, sr 0, sr 1, r 1} : Finset (DihedralGroup 4)).card = 4 ∧
       (¬ ∃ S : Subgroup (DihedralGroup 4), (S : Set (DihedralGroup 4)) = (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4))) ∧
       (r 2 : DihedralGroup 4) ∈ L4 ∧ sr 2 ∈ L4 ∧
       (r 2 : DihedralGroup 4) ∉ (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) ∧
       (sr 2 : DihedralGroup 4) ∉ (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) ∧
       ((H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4))) ∩ (L4 : Set (DihedralGroup 4)) = (H : Set (DihedralGroup 4))) ∧
    (¬ ∀ (G : Type) [Group G] (H K : Subgroup G), H ⊔ K = ⊤ → ∀ L : Subgroup G, H ≤ L →
        L = H ⊔ (K ⊓ L)) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 8 → ∀ H K : Subgroup G, H ⊔ K = ⊤ →
        ∀ L : Subgroup G, H ≤ L → L = H ⊔ (K ⊓ L)) := by
  have W : (let H := zpowers (sr 0 : DihedralGroup 4)
     let K := zpowers (sr 1 : DihedralGroup 4)
     (sr 0 : DihedralGroup 4) * sr 1 = r 1 ∧ closure {r 1, sr 0} = (⊤ : Subgroup (DihedralGroup 4)) ∧
       H ⊔ K = ⊤ ∧ H ≤ L4 ∧ (sr 1 : DihedralGroup 4) ∉ L4 ∧ K ⊓ L4 = ⊥ ∧
       H ⊔ (K ⊓ L4) = H ∧ H ≠ L4 ∧
       (⊥ < H ∧ H < L4 ∧ L4 < ⊤ ∧ ⊥ < K ∧ K < ⊤ ∧ L4 ⊓ K = ⊥ ∧ H ⊔ K = ⊤) ∧
       (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) = {1, sr 0, sr 1, r 1} ∧
       ({1, sr 0, sr 1, r 1} : Finset (DihedralGroup 4)).card = 4 ∧
       (¬ ∃ S : Subgroup (DihedralGroup 4), (S : Set (DihedralGroup 4)) = (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4))) ∧
       (r 2 : DihedralGroup 4) ∈ L4 ∧ sr 2 ∈ L4 ∧
       (r 2 : DihedralGroup 4) ∉ (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) ∧
       (sr 2 : DihedralGroup 4) ∉ (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) ∧
       ((H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4))) ∩ (L4 : Set (DihedralGroup 4)) = (H : Set (DihedralGroup 4))) := by
    intro H K
    have s0 : (sr 0 : DihedralGroup 4) * sr 0 = 1 := by decide
    have s1 : (sr 1 : DihedralGroup 4) * sr 1 = 1 := by decide
    have mH : ∀ g, g ∈ H ↔ g = 1 ∨ g = sr 0 := fun g => by
      show g ∈ zpowers (sr 0 : DihedralGroup 4) ↔ _
      rw [← two_eq _ s0]; rfl
    have mK : ∀ g, g ∈ K ↔ g = 1 ∨ g = sr 1 := fun g => by
      show g ∈ zpowers (sr 1 : DihedralGroup 4) ↔ _
      rw [← two_eq _ s1]; rfl
    have mL : ∀ g, g ∈ L4 ↔ g = 1 ∨ g = r 2 ∨ g = sr 0 ∨ g = sr 2 := fun g => Iff.rfl
    have gen : closure {r 1, sr 0} = (⊤ : Subgroup (DihedralGroup 4)) := by
      rw [eq_top_iff]
      intro g _
      have hr : (r 1 : DihedralGroup 4) ∈ closure {r 1, sr 0} := subset_closure (by simp)
      have hs : (sr 0 : DihedralGroup 4) ∈ closure {r 1, sr 0} := subset_closure (by simp)
      have rr : ∀ i : ZMod 4, (r i : DihedralGroup 4) ∈ closure {r 1, sr 0} := by
        intro i
        have : (r i : DihedralGroup 4) = r 1 ^ i.val := by
          rw [r_one_pow, ZMod.natCast_zmod_val]
        rw [this]; exact pow_mem hr _
      cases g with
      | r i => exact rr i
      | sr i =>
        have : (sr i : DihedralGroup 4) = sr 0 * r i := by rw [sr_mul_r, zero_add]
        rw [this]; exact mul_mem hs (rr i)
    have join : H ⊔ K = ⊤ := by
      rw [eq_top_iff, ← gen, closure_le]
      have h0 : (sr 0 : DihedralGroup 4) ∈ H ⊔ K := Subgroup.mem_sup_left (mem_zpowers _)
      have h1 : (sr 1 : DihedralGroup 4) ∈ H ⊔ K := Subgroup.mem_sup_right (mem_zpowers _)
      intro g hg
      rcases hg with rfl | rfl
      · have : (r 1 : DihedralGroup 4) = sr 0 * sr 1 := by decide
        rw [this]; exact mul_mem h0 h1
      · exact h0
    have HL : H ≤ L4 := by
      intro g hg
      rw [mL]
      rcases (mH g).mp hg with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    have n1 : (sr 1 : DihedralGroup 4) ∉ L4 := by
      rw [mL]; decide
    have KL : K ⊓ L4 = ⊥ := by
      rw [eq_bot_iff]
      rintro g ⟨hk, hl⟩
      rcases (mK g).mp hk with h | h
      · exact mem_bot.mpr h
      · exact absurd (h ▸ hl) n1
    have r2H : (r 2 : DihedralGroup 4) ∉ H := by rw [mH]; decide
    have HneL : H ≠ L4 := fun e => r2H (e ▸ (mL _).mpr (Or.inr (Or.inl rfl)))
    have prod : (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) =
        {1, sr 0, sr 1, r 1} := by
      ext g
      simp only [Set.mem_mul, SetLike.mem_coe, mH, mK, Set.mem_insert_iff, Set.mem_singleton_iff]
      have : ∀ g : DihedralGroup 4, (∃ x, (x = 1 ∨ x = sr 0) ∧ ∃ y, (y = 1 ∨ y = sr 1) ∧ x * y = g) ↔
          g = 1 ∨ g = sr 0 ∨ g = sr 1 ∨ g = r 1 := by decide
      exact this g
    have s1H : (sr 1 : DihedralGroup 4) ∉ H := fun h => n1 (HL h)
    refine ⟨by decide, gen, join, HL, n1, KL, by rw [KL, sup_bot_eq], HneL,
      ⟨?_, lt_of_le_of_ne HL HneL, ?_, ?_, ?_, by rw [inf_comm, KL], join⟩, prod, by decide, ?_,
      (mL _).mpr (Or.inr (Or.inl rfl)), (mL _).mpr (Or.inr (Or.inr (Or.inr rfl))), ?_, ?_, ?_⟩
    · rw [bot_lt_iff_ne_bot]
      show zpowers (sr 0 : DihedralGroup 4) ≠ ⊥
      rw [Ne, zpowers_eq_bot]; decide
    · rw [lt_top_iff_ne_top]
      exact fun e => n1 (e ▸ mem_top _)
    · rw [bot_lt_iff_ne_bot]
      show zpowers (sr 1 : DihedralGroup 4) ≠ ⊥
      rw [Ne, zpowers_eq_bot]; decide
    · rw [lt_top_iff_ne_top]
      intro e
      have : (sr 0 : DihedralGroup 4) ∈ K := e ▸ mem_top _
      rw [mK] at this
      revert this; decide
    · rintro ⟨S, hS⟩
      rw [prod] at hS
      have m : ∀ g, g ∈ S ↔ g ∈ ({1, sr 0, sr 1, r 1} : Set (DihedralGroup 4)) := fun g => by
        rw [← hS]; rfl
      have h := mul_mem ((m (r 1)).mpr (by simp)) ((m (r 1)).mpr (by simp))
      rw [m] at h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      revert h; decide
    · rw [prod]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
    · rw [prod]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
    · rw [prod]
      ext g
      simp only [Set.mem_inter_iff, SetLike.mem_coe, mH, mL, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      have : ∀ g : DihedralGroup 4, ((g = 1 ∨ g = sr 0 ∨ g = sr 1 ∨ g = r 1) ∧
          (g = 1 ∨ g = r 2 ∨ g = sr 0 ∨ g = sr 2)) ↔ (g = 1 ∨ g = sr 0) := by decide
      exact this g
  refine ⟨W, ?_, ?_⟩
  · intro h
    obtain ⟨-, -, join, HL, -, -, e, ne, -⟩ := W
    have := h (DihedralGroup 4) _ _ join L4 HL
    rw [e] at this
    exact ne this.symm
  · intro G _ _ small H K join L HL
    have low : H ⊔ (K ⊓ L) ≤ L := sup_le HL inf_le_right
    refine le_antisymm ?_ low
    by_cases e1 : L = H
    · rw [e1]; exact le_sup_left
    by_cases e2 : L = ⊤
    · rw [e2, inf_top_eq, join]
    by_cases e3 : H = ⊥
    · rw [e3, bot_sup_eq] at join
      rw [join, top_inf_eq]; exact le_sup_right
    exfalso
    have dbl : ∀ {A B : Subgroup G}, A < B → 2 * Nat.card A ≤ Nat.card B := by
      intro A B h
      obtain ⟨m, hm⟩ := card_dvd_of_le h.le
      have pos : 0 < Nat.card B := Nat.card_pos
      have m0 : m ≠ 0 := by rintro rfl; omega
      have m1 : m ≠ 1 := by
        rintro rfl
        exact h.ne (eq_of_le_of_card_ge h.le (by omega))
      rw [hm, mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    have a := dbl (bot_lt_iff_ne_bot.mpr e3)
    have b := dbl (lt_of_le_of_ne HL (Ne.symm e1))
    have c := dbl (lt_top_iff_ne_top.mpr e2)
    rw [card_bot] at a
    rw [card_top] at c
    omega

/-! ### Abelian automorphism group -/

def scale : ℚˣ →* MulAut (Multiplicative ℚ) where
  toFun c :=
    { toFun := fun x => Multiplicative.ofAdd (c.val * x.toAdd)
      invFun := fun x => Multiplicative.ofAdd (c.inv * x.toAdd)
      left_inv := fun x => by
        apply Multiplicative.toAdd.injective
        show c.inv * (c.val * x.toAdd) = x.toAdd
        rw [← mul_assoc, c.inv_val, one_mul]
      right_inv := fun x => by
        apply Multiplicative.toAdd.injective
        show c.val * (c.inv * x.toAdd) = x.toAdd
        rw [← mul_assoc, c.val_inv, one_mul]
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        show c.val * (x.toAdd + y.toAdd) = c.val * x.toAdd + c.val * y.toAdd
        rw [mul_add] }
  map_one' := by
    apply MulEquiv.ext
    intro x
    apply Multiplicative.toAdd.injective
    show (1 : ℚ) * x.toAdd = x.toAdd
    rw [one_mul]
  map_mul' c d := by
    apply MulEquiv.ext
    intro x
    apply Multiplicative.toAdd.injective
    show (c.val * d.val) * x.toAdd = c.val * (d.val * x.toAdd)
    rw [mul_assoc]

/-- `tech.ask-for-the-converse.false-aut-abelian-means-cyclic.witness` -/
theorem aut_abelian_not_cyclic :
    (∀ f : MulAut (Multiplicative ℚ), ∃ c : ℚ, c ≠ 0 ∧
        ∀ x : ℚ, (f (Multiplicative.ofAdd x)).toAdd = c * x) ∧
    Nonempty (ℚˣ ≃* MulAut (Multiplicative ℚ)) ∧
    (∀ f g : MulAut (Multiplicative ℚ), f * g = g * f) ∧
    ¬ IsCyclic (Multiplicative ℚ) ∧
    (¬ ∀ (G : Type) [Group G], (∀ f g : MulAut G, f * g = g * f) → IsCyclic G) ∧
    (∀ (G : Type) [Group G], (∀ f g : MulAut G, f * g = g * f) →
      ∀ x y : G ⧸ center G, x * y = y * x) := by
  have form : ∀ f : MulAut (Multiplicative ℚ), ∃ c : ℚ, c ≠ 0 ∧
        ∀ x : ℚ, (f (Multiplicative.ofAdd x)).toAdd = c * x := by
    intro f
    let g : ℚ →+ ℚ := MonoidHom.toAdditive f.toMonoidHom
    have lin : ∀ x : ℚ, g x = g 1 * x := by
      intro x
      have := map_rat_smul g x 1
      simpa [mul_comm] using this
    refine ⟨g 1, ?_, lin⟩
    intro h
    have z : g 1 = g 0 := by rw [h, map_zero]
    have : f (Multiplicative.ofAdd 1) = f (Multiplicative.ofAdd 0) :=
      Multiplicative.toAdd.injective z
    exact one_ne_zero (Multiplicative.ofAdd.injective (f.injective this))
  have bij : Function.Bijective scale := by
    constructor
    · intro c d h
      have := congrArg (fun f : MulAut (Multiplicative ℚ) => (f (Multiplicative.ofAdd 1)).toAdd) h
      change c.val * 1 = d.val * 1 at this
      rw [mul_one, mul_one] at this
      exact Units.ext this
    · intro f
      obtain ⟨c, c0, h⟩ := form f
      refine ⟨Units.mk0 c c0, ?_⟩
      apply MulEquiv.ext
      intro x
      apply Multiplicative.toAdd.injective
      exact (h x.toAdd).symm
  have comm : ∀ f g : MulAut (Multiplicative ℚ), f * g = g * f := by
    intro f g
    obtain ⟨c, rfl⟩ := bij.2 f
    obtain ⟨d, rfl⟩ := bij.2 g
    rw [← map_mul, ← map_mul, mul_comm]
  have nc : ¬ IsCyclic (Multiplicative ℚ) := by
    intro h
    obtain ⟨u, hu⟩ := h.exists_generator
    have pow : ∀ q : ℚ, ∃ k : ℤ, (k : ℚ) * u.toAdd = q := by
      intro q
      obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (hu (Multiplicative.ofAdd q))
      refine ⟨k, ?_⟩
      have := congrArg Multiplicative.toAdd hk
      rwa [toAdd_zpow, zsmul_eq_mul] at this
    have u0 : u.toAdd ≠ 0 := by
      intro h0
      obtain ⟨k, hk⟩ := pow 1
      rw [h0, mul_zero] at hk
      exact zero_ne_one hk
    obtain ⟨t, ht⟩ := pow (u.toAdd / 2)
    have : (t : ℚ) = 1 / 2 := by
      apply mul_right_cancel₀ u0
      rw [ht]; ring
    have h2 : (2 : ℤ) * t = 1 := by
      have : (2 : ℚ) * t = 1 := by rw [this]; norm_num
      exact_mod_cast this
    omega
  refine ⟨form, ⟨MulEquiv.ofBijective scale bij⟩, comm, nc, fun h => nc (h _ comm), ?_⟩
  intro G _ h x y
  have le : commutator G ≤ center G := by
    have : commutator G ≤ (MulAut.conj : G →* MulAut G).ker := by
      rw [_root_.commutator_def, commutator_le]
      intro a _ b _
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact h _ _
    intro z hz
    have e := MonoidHom.mem_ker.mp (this hz)
    rw [mem_center_iff]
    intro g
    have := DFunLike.congr_fun e g
    rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at this
    exact this.symm
  exact ((Normal.quotient_commutative_iff_commutator_le).mpr le).is_comm.comm x y

/-! ### One Hall subgroup -/

abbrev A5 := alternatingGroup (Fin 5)

lemma card_A5 : Nat.card A5 = 60 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]; rfl

lemma no_small_index {G : Type*} [Group G] [IsSimpleGroup G] [Finite G] (H : Subgroup G)
    (h1 : 1 < H.index) (h2 : H.index.factorial < Nat.card G) : False := by
  let f := MulAction.toPermHom G (G ⧸ H)
  have ker : f.ker ≤ H := by
    rw [← H.normalCore_eq_ker]; exact H.normalCore_le
  rcases (inferInstance : f.ker.Normal).eq_bot_or_eq_top with h | h
  · have inj : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp h
    have := Nat.card_le_card_of_injective f inj
    rw [Nat.card_perm, ← index_eq_card] at this
    omega
  · have : H = ⊤ := top_le_iff.mp (h ▸ ker)
    rw [this, index_top] at h1
    omega

lemma fixers (i : Fin 5) :
    Fintype.card {g : Perm (Fin 5) // Perm.sign g = 1 ∧ g i = i} = 12 := by
  revert i
  decide

lemma stab (i : Fin 5) : ∃ H : Subgroup A5, (∀ g : A5, g ∈ H ↔ g.1 i = i) ∧
    Nat.card H = 12 ∧ H.index = 5 ∧ Nonempty (alternatingGroup (Fin 4) ≃* H) := by
  let H : Subgroup A5 := (MulAction.stabilizer (Perm (Fin 5)) i).comap (alternatingGroup (Fin 5)).subtype
  have mem : ∀ g : A5, g ∈ H ↔ g.1 i = i := fun g => Iff.rfl
  let e := finSuccAboveEquiv i
  let j : alternatingGroup (Fin 4) →* A5 :=
    MonoidHom.codRestrict ((Perm.extendDomainHom e).comp (alternatingGroup (Fin 4)).subtype) _
      (fun g => by
        rw [Perm.mem_alternatingGroup]
        show Perm.sign (Perm.extendDomain g.1 e) = 1
        rw [Perm.sign_extendDomain]
        exact Perm.mem_alternatingGroup.mp g.2)
  have jm : ∀ g, j g ∈ H := fun g => by
    rw [mem]
    exact Perm.extendDomain_apply_not_subtype g.1 e (by simp)
  let k := j.codRestrict H jm
  have inj : Function.Injective k := by
    intro a b h
    apply Subtype.ext
    apply Perm.extendDomainHom_injective e
    exact congrArg (fun z : H => z.1.1) h
  have c4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  have cH : Nat.card H = 12 := by
    have eq : H ≃ {g : Perm (Fin 5) // Perm.sign g = 1 ∧ g i = i} :=
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun g : Perm (Fin 5) => g ∈ alternatingGroup (Fin 5))
        (fun g => g i = i)).trans
        (Equiv.subtypeEquivRight (fun g => by rw [Perm.mem_alternatingGroup]))
    rw [Nat.card_congr eq, Nat.card_eq_fintype_card]
    exact fixers i
  have idx : H.index = 5 := by
    have := H.card_mul_index
    rw [cH, card_A5] at this
    omega
  exact ⟨H, mem, cH, idx, ⟨MulEquiv.ofBijective k
    (inj.bijective_of_nat_card_le (by rw [cH, c4]))⟩⟩

/-- `tech.ask-for-the-converse.false-one-hall-subgroup-is-enough.witness` -/
theorem one_hall_subgroup :
    (∃ H : Fin 5 → Subgroup A5, Function.Injective H ∧ ∀ i,
      Nat.card (H i) = 12 ∧ (H i).index = 5 ∧ Nonempty (alternatingGroup (Fin 4) ≃* H i)) ∧
    (12 = 2 ^ 2 * 3 ∧ ¬ 2 ∣ 5 ∧ ¬ 3 ∣ 5) ∧
    (¬ Group.IsSolvable A5 ∧ IsSimpleGroup A5 ∧ (¬ ∀ x y : A5, x * y = y * x) ∧
      ∀ N : Subgroup A5, N.Normal → N = ⊥ ∨ N = ⊤) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G] (π : Set ℕ),
      (∃ p ∈ π, ∃ q ∈ π, p ≠ q ∧ p.Prime ∧ q.Prime ∧ p ∣ Nat.card G ∧ q ∣ Nat.card G) →
      (∃ r ∉ π, r.Prime ∧ r ∣ Nat.card G) →
      (∃ H : Subgroup G, (∀ p : ℕ, p.Prime → p ∣ Nat.card H → p ∈ π) ∧
        (∀ p ∈ π, p.Prime → ¬ p ∣ H.index)) → Group.IsSolvable G) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 60 → Group.IsSolvable G) ∧
    ((¬ ∃ H : Subgroup A5, Nat.card H = 20) ∧ ¬ ∃ H : Subgroup A5, Nat.card H = 15) := by
  choose H mem cH idx iso using stab
  have simple : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])
  have ns : ¬ Group.IsSolvable A5 :=
    (Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups2.Smallest.certificate.{0}).2.2
  have inj : Function.Injective H := by
    intro i j h
    by_contra ne
    have : ∀ i j : Fin 5, i ≠ j → ∃ g : A5, g.1 i = i ∧ g.1 j ≠ j := by
      intro i j h
      have : ∀ i j : Fin 5, i ≠ j → ∃ a b c : Fin 5, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
          a ≠ i ∧ b ≠ i ∧ c ≠ i ∧ a = j := by decide
      obtain ⟨a, b, c, ab, bc, ac, ai, bi, ci, rfl⟩ := this i j h
      refine ⟨⟨swap a b * swap b c, ?_⟩, ?_, ?_⟩
      · rw [Perm.mem_alternatingGroup, map_mul, Perm.sign_swap ab, Perm.sign_swap bc]
        decide
      · show swap a b (swap b c i) = i
        rw [swap_apply_of_ne_of_ne bi.symm ci.symm, swap_apply_of_ne_of_ne ai.symm bi.symm]
      · show swap a b (swap b c a) ≠ a
        rw [swap_apply_of_ne_of_ne ab ac, swap_apply_left]
        exact ab.symm
    obtain ⟨g, g1, g2⟩ := this i j ne
    exact g2 ((mem j g).mp (h ▸ (mem i g).mpr g1))
  have nc : ¬ ∀ x y : A5, x * y = y * x := by
    intro h
    apply ns
    exact Group.isSolvable_of_comm h
  have no : ∀ n m : ℕ, n * m = 60 → 1 < m → m.factorial < 60 → ¬ ∃ K : Subgroup A5, Nat.card K = n := by
    rintro n m e h1 h2 ⟨K, hK⟩
    have := K.card_mul_index
    rw [hK, card_A5, ← e] at this
    have n0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have : K.index = m := Nat.eq_of_mul_eq_mul_left n0 this
    exact no_small_index K (this ▸ h1) (by rw [this, card_A5]; exact h2)
  refine ⟨⟨H, inj, fun i => ⟨cH i, idx i, iso i⟩⟩, by norm_num,
    ⟨ns, simple, nc, fun N hN => hN.eq_bot_or_eq_top⟩, ?_,
    fun G _ _ h => Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups1.Orders.minimal G h,
    no 20 3 (by norm_num) (by norm_num) (by decide), no 15 4 (by norm_num) (by norm_num) (by decide)⟩
  intro h
  apply ns
  apply h A5 {2, 3}
  · exact ⟨2, by simp, 3, by simp, by norm_num, by norm_num, by norm_num,
      by rw [card_A5]; norm_num, by rw [card_A5]; norm_num⟩
  · exact ⟨5, by simp, by norm_num, by rw [card_A5]; norm_num⟩
  · refine ⟨H 0, ?_, ?_⟩
    · intro p hp d
      rw [cH, show 12 = 2 * 2 * 3 by norm_num, hp.dvd_mul, hp.dvd_mul,
        Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,
        Nat.prime_dvd_prime_iff_eq hp Nat.prime_three] at d
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · intro p hp _
      rw [idx]
      rcases hp with rfl | rfl <;> norm_num

/-! ### Solvable but not CLT -/

abbrev A4 := alternatingGroup (Fin 4)

/-- `tech.ask-for-the-converse.false-solvable-groups-are-clt.witness` -/
theorem solvable_not_clt :
    (Group.IsSolvable A4 ∧
      (∀ g : A4, g ∈ commutator A4 ↔ g.1 = 1 ∨ g.1 = swap 0 1 * swap 2 3 ∨
        g.1 = swap 0 2 * swap 1 3 ∨ g.1 = swap 0 3 * swap 1 2) ∧
      (∀ x y : commutator A4, x * y = y * x) ∧ Subgroup.derivedSeries A4 2 = ⊥) ∧
    (Nat.card A4 = 12 ∧ ¬ ∃ H : Subgroup A4, Nat.card H = 6) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G → ∀ d : ℕ, d ∣ Nat.card G →
      ∃ H : Subgroup G, Nat.card H = d) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 12 → ∀ d : ℕ, d ∣ Nat.card G →
      ∃ H : Subgroup G, Nat.card H = d) ∧
    ((∀ N : Subgroup A4, N.Normal → Nat.card N = 1 ∨ Nat.card N = 4 ∨ Nat.card N = 12) ∧
      (∃ N : Subgroup A4, N.Normal ∧ Nat.card N = 4)) ∧
    ((alternatingGroup (Fin 3)).Normal ∧ Nat.card (alternatingGroup (Fin 3)) = 3 ∧
      (alternatingGroup (Fin 3)).index = 2 ∧
      (∀ N : Subgroup (Perm (Fin 3)), N.Normal → Nat.card N ≠ 2) ∧
      {H : Subgroup (Perm (Fin 3)) | Nat.card H = 2}.ncard = 3 ∧
      (∀ H K : Subgroup (Perm (Fin 3)), Nat.card H = 2 → Nat.card K = 2 →
        ∃ g : Perm (Fin 3), H.map (MulAut.conj g).toMonoidHom = K)) := by
  have cA : Nat.card A4 = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  have vmem : ∀ g : A4, g ∈ commutator A4 ↔ g.1 = 1 ∨ g.1 = swap 0 1 * swap 2 3 ∨
        g.1 = swap 0 2 * swap 1 3 ∨ g.1 = swap 0 3 * swap 1 2 := by
    intro g
    let W : Subgroup A4 := V.comap (alternatingGroup (Fin 4)).subtype
    have le : commutator A4 ≤ W := by
      rw [_root_.commutator_def, commutator_le]
      intro a _ b _
      have : ∀ a b : A4, (⁅a, b⁆ : A4).1 ∈ V := by decide
      exact this a b
    have ge : W ≤ commutator A4 := by
      intro x hx
      have : ∀ x : A4, x.1 ∈ V → ∃ a b : A4, ⁅a, b⁆ = x := by decide
      obtain ⟨a, b, rfl⟩ := this x hx
      rw [_root_.commutator_def]
      exact commutator_mem_commutator (mem_top a) (mem_top b)
    rw [le_antisymm le ge]
    rfl
  have ab : ∀ x y : commutator A4, x * y = y * x := by
    intro x y
    have : ∀ a b : A4, a.1 ∈ V → b.1 ∈ V → a * b = b * a := by decide
    apply Subtype.ext
    exact this x.1 y.1 ((vmem _).mp x.2) ((vmem _).mp y.2)
  have d2 : Subgroup.derivedSeries A4 2 = ⊥ := by
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_one, commutator_eq_bot_iff_le_centralizer]
    intro x hx
    rw [mem_centralizer_iff]
    intro y hy
    exact congrArg Subtype.val (ab ⟨y, hy⟩ ⟨x, hx⟩)
  have sol : Group.IsSolvable A4 := (Group.isSolvable_def _).mpr ⟨2, d2⟩
  have no6 : ¬ ∃ H : Subgroup A4, Nat.card H = 6 := by
    rintro ⟨H, h⟩
    have i2 : H.index = 2 := by
      have := H.card_mul_index
      rw [h, cA] at this
      omega
    have sq : Finset.univ.image (fun g : A4 => g ^ 2) ⊆ (Set.toFinite (H : Set A4)).toFinset := by
      intro x hx
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hx
      rw [Set.Finite.mem_toFinset]
      exact sq_mem_of_index_two i2 g
    have nine : (Finset.univ.image (fun g : A4 => g ^ 2)).card = 9 := by decide
    have := Finset.card_le_card sq
    rw [nine, ← Set.ncard_eq_toFinset_card _ (Set.toFinite _), ← Nat.card_coe_set_eq] at this
    change 9 ≤ Nat.card H at this
    omega
  have small : ∀ (G : Type) [Group G] [Finite G], Nat.card G < 12 → ∀ d : ℕ, d ∣ Nat.card G →
      ∃ H : Subgroup G, Nat.card H = d := by
    intro G _ _ h d hd
    have pos : 0 < Nat.card G := Nat.card_pos
    by_cases e : d = Nat.card G
    · exact ⟨⊤, by rw [card_top, e]⟩
    have pp : ∃ p n : ℕ, p.Prime ∧ d = p ^ n := by
      set_option synthInstance.maxSize 1000 in
      set_option synthInstance.maxHeartbeats 100000 in
      have key : ∀ m < 12, ∀ d < 12, d ∣ m → 0 < m → d ≠ m →
          d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by decide
      have le := Nat.le_of_dvd pos hd
      rcases key _ h d (by omega) hd pos e with rfl | rfl | rfl | rfl | rfl
      · exact ⟨2, 0, Nat.prime_two, rfl⟩
      · exact ⟨2, 1, Nat.prime_two, rfl⟩
      · exact ⟨3, 1, Nat.prime_three, rfl⟩
      · exact ⟨2, 2, Nat.prime_two, rfl⟩
      · exact ⟨5, 1, Nat.prime_five, rfl⟩
    obtain ⟨p, n, hp, rfl⟩ := pp
    have : Fact p.Prime := ⟨hp⟩
    exact Sylow.exists_subgroup_card_pow_prime p hd
  have normals : ∀ N : Subgroup A4, N.Normal → Nat.card N = 1 ∨ Nat.card N = 4 ∨ Nat.card N = 12 := by
    intro N hN
    have d := N.card_subgroup_dvd_card
    rw [cA] at d
    have n6 : Nat.card N ≠ 6 := fun h => no6 ⟨N, h⟩
    have n2 : Nat.card N ≠ 2 := by
      intro h
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have : IsCyclic N := isCyclic_of_prime_card h
      obtain ⟨t, ht⟩ := N.isCyclic_iff_exists_zpowers_eq.mp this
      have ot : orderOf t = 2 := by rw [← Nat.card_zpowers, ht, h]
      have t1 : t ≠ 1 := by
        intro e; rw [e, orderOf_one] at ot; omega
      have t2 : t * t = 1 := by rw [← sq, ← ot, pow_orderOf_eq_one]
      have : ∀ t : A4, t ≠ 1 → t * t = 1 → ∃ g : A4, g * t * g⁻¹ ≠ 1 ∧ g * t * g⁻¹ ≠ t := by
        decide
      obtain ⟨g, g1, g2⟩ := this t t1 t2
      have m := hN.conj_mem t (ht ▸ mem_zpowers t) g
      rw [← ht, ← two_eq t t2, mem_two] at m
      exact m.elim g1 g2
    have n3 : Nat.card N ≠ 3 := by
      intro h
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have : IsCyclic N := isCyclic_of_prime_card h
      obtain ⟨t, ht⟩ := N.isCyclic_iff_exists_zpowers_eq.mp this
      have ot : orderOf t = 3 := by rw [← Nat.card_zpowers, ht, h]
      have t1 : t ≠ 1 := by
        intro e; rw [e, orderOf_one] at ot; omega
      have t3 : t ^ 3 = 1 := by rw [← ot, pow_orderOf_eq_one]
      have : ∀ t : A4, t ≠ 1 → t ^ 3 = 1 → ∃ g : A4, g * t * g⁻¹ ≠ 1 ∧ g * t * g⁻¹ ≠ t ∧
          g * t * g⁻¹ ≠ t ^ 2 := by decide
      obtain ⟨g, g1, g2, g3⟩ := this t t1 t3
      have m := hN.conj_mem t (ht ▸ mem_zpowers t) g
      rw [← ht] at m
      obtain ⟨k, hk⟩ := mem_zpowers_iff.mp m
      have : g * t * g⁻¹ = t ^ (k % 3) := by
        rw [← hk]
        have := zpow_mod_orderOf t k
        rw [ot] at this
        exact this.symm
      have r0 := Int.emod_nonneg k (by norm_num : (3 : ℤ) ≠ 0)
      have r3 := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 3)
      obtain h0 | h0 | h0 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      · rw [h0, zpow_zero] at this; exact g1 this
      · rw [h0, zpow_one] at this; exact g2 this
      · rw [h0, zpow_two, ← sq] at this; exact g3 this
    have pos : 0 < Nat.card N := Nat.card_pos
    have le := Nat.le_of_dvd (by norm_num) d
    set_option synthInstance.maxSize 1000 in
    set_option synthInstance.maxHeartbeats 100000 in
    have key : ∀ n < 13, n ∣ 12 → 0 < n → n ≠ 2 → n ≠ 3 → n ≠ 6 → n = 1 ∨ n = 4 ∨ n = 12 := by
      decide
    exact key _ (by omega) d pos n2 n3 n6
  have cA3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  have order2 : ∀ H : Subgroup (Perm (Fin 3)), Nat.card H = 2 →
      ∃ t : Perm (Fin 3), ∃ h : t * t = 1, t ≠ 1 ∧ H = two t h := by
    intro H h
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic H := isCyclic_of_prime_card h
    obtain ⟨t, ht⟩ := H.isCyclic_iff_exists_zpowers_eq.mp this
    have ot : orderOf t = 2 := by rw [← Nat.card_zpowers, ht, h]
    have t2 : t * t = 1 := by rw [← sq, ← ot, pow_orderOf_eq_one]
    refine ⟨t, t2, ?_, by rw [two_eq, ht]⟩
    intro e; rw [e, orderOf_one] at ot; omega
  refine ⟨⟨sol, vmem, ab, d2⟩, ⟨cA, no6⟩, ?_, small, ⟨normals, ?_⟩,
    inferInstance, cA3, ?_, ?_, ?_, ?_⟩
  · intro h
    exact no6 (h A4 sol 6 (by rw [cA]; norm_num))
  · refine ⟨commutator A4, inferInstance, ?_⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight vmem), Nat.card_eq_fintype_card]
    decide
  · have := (alternatingGroup (Fin 3)).card_mul_index
    rw [cA3, card_perm3] at this
    omega
  · intro N hN h
    obtain ⟨t, t2, t1, rfl⟩ := order2 N h
    have : ∀ t : Perm (Fin 3), t ≠ 1 → t * t = 1 → ∃ g, g * t * g⁻¹ ≠ 1 ∧ g * t * g⁻¹ ≠ t := by
      decide
    obtain ⟨g, g1, g2⟩ := this t t1 t2
    have m := hN.conj_mem t (Or.inr rfl) g
    exact (mem_two.mp m).elim g1 g2
  · have e : {H : Subgroup (Perm (Fin 3)) | Nat.card H = 2} =
        {zpowers (swap 0 1), zpowers (swap 0 2), zpowers (swap 1 2)} := by
      ext H
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro h
        obtain ⟨t, t2, t1, rfl⟩ := order2 H h
        have : ∀ t : Perm (Fin 3), t ≠ 1 → t * t = 1 →
            t = swap 0 1 ∨ t = swap 0 2 ∨ t = swap 1 2 := by decide
        rw [two_eq]
        rcases this t t1 t2 with rfl | rfl | rfl <;> simp
      · rintro (rfl | rfl | rfl) <;> rw [Nat.card_zpowers] <;>
          exact orderOf_eq_prime (by decide) (by decide)
    have ne : ∀ s t : Perm (Fin 3), s * s = 1 → s ≠ 1 → s ≠ t → zpowers s ≠ zpowers t := by
      intro s t s2 s1 st h
      have m : s ∈ zpowers t := h ▸ mem_zpowers s
      have t2 : t * t = 1 := by
        have key : ∀ x ∈ zpowers s, x * x = 1 := by
          intro x hx
          rw [← two_eq s s2, mem_two] at hx
          rcases hx with rfl | rfl
          · exact one_mul 1
          · exact s2
        exact key t (h ▸ mem_zpowers t)
      rw [← two_eq t t2, mem_two] at m
      exact m.elim s1 st
    rw [e, Set.ncard_insert_of_notMem, Set.ncard_pair]
    · exact ne _ _ (by decide) (by decide) (by decide)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨ne _ _ (by decide) (by decide) (by decide),
        ne _ _ (by decide) (by decide) (by decide)⟩
  · intro H K hH hK
    obtain ⟨s, s2, s1, rfl⟩ := order2 H hH
    obtain ⟨t, t2, t1, rfl⟩ := order2 K hK
    have : ∀ s t : Perm (Fin 3), s ≠ 1 → s * s = 1 → t ≠ 1 → t * t = 1 →
        ∃ g, g * s * g⁻¹ = t := by decide
    obtain ⟨g, hg⟩ := this s t s1 s2 t1 t2
    refine ⟨g, ?_⟩
    rw [two_eq, two_eq, MonoidHom.map_zpowers]
    exact congrArg zpowers hg

/-! ### Coprime to the index -/

lemma normal_case {G : Type*} [Group G] (H : Subgroup G) [H.Normal] (g : G) (m : ℕ)
    (hm : g ^ m ∈ H) (cop : Nat.Coprime m H.index) : g ∈ H := by
  have h1 : (QuotientGroup.mk g : G ⧸ H) ^ m = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hm
  have h2 : (QuotientGroup.mk g : G ⧸ H) ^ H.index = 1 := by
    rw [index_eq_card]; exact pow_card_eq_one'
  have h3 := pow_gcd_eq_one.mpr ⟨h1, h2⟩
  rw [cop, pow_one, QuotientGroup.eq_one_iff] at h3
  exact h3

/-- `tech.bezout-on-exponents.false-coprime-to-the-index-of-a-subgroup.witness` -/
theorem coprime_to_index :
    (let H := zpowers (swap 0 1 : Perm (Fin 3))
     let g : Perm (Fin 3) := swap 0 2
     H.index = 3 ∧ (∀ x, x ∈ H ↔ x = 1 ∨ x = swap 0 1) ∧ g ^ 2 = 1 ∧ g ^ 2 ∈ H ∧
       Nat.gcd 2 3 = 1 ∧ g ∉ H ∧ g ^ 3 = g ∧ g ^ 3 ∉ H ∧ ¬ H.Normal) ∧
    (¬ ∀ (G : Type) [Group G] (H : Subgroup G) (g : G) (m : ℕ), H.index ≠ 0 →
        g ^ m ∈ H → Nat.Coprime m H.index → g ∈ H) ∧
    (∀ (G : Type) [Group G] (H : Subgroup G) [H.Normal] (g : G) (m : ℕ),
        g ^ m ∈ H → Nat.Coprime m H.index → g ∈ H) ∧
    (∀ (G : Type) [CommGroup G] (H : Subgroup G) (g : G) (m : ℕ),
        g ^ m ∈ H → Nat.Coprime m H.index → g ∈ H) ∧
    ((∀ (G : Type) [Group G] [Finite G], Nat.card G < 6 → ∀ x y : G, x * y = y * x) ∧
      Nat.card (Perm (Fin 3)) = 6 ∧ ¬ ∀ x y : Perm (Fin 3), x * y = y * x) := by
  have s2 : (swap 0 1 : Perm (Fin 3)) * swap 0 1 = 1 := swap_mul_self _ _
  have mem : ∀ x : Perm (Fin 3), x ∈ zpowers (swap 0 1 : Perm (Fin 3)) ↔ x = 1 ∨ x = swap 0 1 := by
    intro x
    rw [← two_eq _ s2]; rfl
  have idx : (zpowers (swap 0 1 : Perm (Fin 3))).index = 3 :=
    subgroups_of_every_index.1.2.1
  have g2 : (swap 0 2 : Perm (Fin 3)) ^ 2 = 1 := by rw [sq, swap_mul_self]
  have gn : (swap 0 2 : Perm (Fin 3)) ∉ zpowers (swap 0 1 : Perm (Fin 3)) := by
    rw [mem]; decide
  have g3 : (swap 0 2 : Perm (Fin 3)) ^ 3 = swap 0 2 := by rw [pow_succ, g2, one_mul]
  refine ⟨⟨idx, mem, g2, by rw [g2]; exact one_mem _, by decide, gn, g3, by rw [g3]; exact gn,
    subgroups_of_every_index.1.2.2.2.2.2.2.2.1⟩, ?_,
    fun G _ H _ g m => normal_case H g m, fun G _ H g m => normal_case H g m,
    fun G _ _ h => small_comm G h, card_perm3, by decide⟩
  intro h
  exact gn (h _ _ (swap 0 2) 2 (by rw [idx]; norm_num) (by rw [g2]; exact one_mem _)
    (by rw [idx]; decide))

end Arche.Lessons.Sol.L8.B35
