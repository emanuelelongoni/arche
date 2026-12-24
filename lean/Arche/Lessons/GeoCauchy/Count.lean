import Arche.Lessons.Graphs.Genus

/-! A map of the sphere cannot carry many changes of sign around every vertex. -/

open Equiv Equiv.Perm Finset
open Arche.Lessons.Graphs.Genus
namespace Arche.Lessons.GeoCauchy.Count
variable {D : Type*} [Fintype D] [DecidableEq D]
noncomputable section

/-- The map of the permutations `σ` (the next dart at a vertex) and `α` (the reversed dart) belongs
to a graph: no edge joins a vertex to itself, and no two edges join the same vertices. -/
def IsGraph (σ α : Perm D) : Prop := (∀ x, ¬ σ.SameCycle x (α x)) ∧
  ∀ x y, σ.SameCycle x y → σ.SameCycle (α x) (α y) → x = y

/-- The dart `x` has a mark, and the next dart with a mark at the same vertex has the other one. -/
def ChangeAt (σ : Perm D) (m : D → SignType) (x : D) : Prop := m x ≠ 0 ∧
  ∃ k, 0 < k ∧ m ((σ ^ k) x) = -m x ∧ ∀ j, 0 < j → j < k → m ((σ ^ j) x) = 0

open Classical in
/-- The number of changes of the mark around the vertex of `d`. -/
def changesAt (σ : Perm D) (m : D → SignType) (d : D) : ℕ :=
  (univ.filter fun x => σ.SameCycle d x ∧ ChangeAt σ m x).card

/-! ### Step 2: removing edges

Removed darts stay in `D` as fixed points of both permutations. -/

/-- The Euler numbers of the connected parts have a sum of at least twice the number of parts: `f`
is a labelling that is constant on each part. For parts of a sphere this is an equality. -/
def Good (s a : Perm D) : Prop := ∀ f : D → D, (∀ x, f (s x) = f x) → (∀ x, f (a x) = f x) →
  Fintype.card D + 2 * num f ≤ z s + z a + z (s * a)

/-- The edge of the darts `d`, `e` is cut: if they lie in two faces, these are joined and the rest
is still connected; if they lie in one face, this is divided, and there may be one part more. -/
lemma cutEdge {s a : Perm D} (g : Good s a) {d e : D} (de : a d = e) (ed : a e = d) (ne : d ≠ e) :
    Good s (a * swap d e) := by
  intro f fs fa
  have za := splitCount a ne ⟨1, by simpa using de⟩
  have eq : s * (a * swap d e) = s * a * swap d e := (mul_assoc _ _ _).symm
  have other (x : D) (h1 : x ≠ d) (h2 : x ≠ e) : f (a x) = f x := by
    have := fa x
    rwa [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2] at this
  by_cases h : f d = f e
  · have G := g f fs fun x => by
      by_cases h1 : x = d
      · rw [h1, de, h]
      by_cases h2 : x = e
      · rw [h2, ed, h]
      exact other x h1 h2
    rw [eq, za]
    by_cases o : (s * a).SameCycle d e
    · rw [splitCount _ ne o]; omega
    · have := merge _ o; omega
  · -- going along the face shows that both darts lie in one face
    have o : ¬ (s * a * swap d e).SameCycle d e := fun o => h (invariant (c := f)
      (p := s * a * swap d e) (fun x => by rw [← eq, Perm.mul_apply, fs, fa]) o)
    have zf := merge _ o
    rw [mul_assoc (s * a), swap_mul_self, mul_one] at zf
    have G := g (join f d e) (fun x => by simp only [join, fs]) fun x => by
      by_cases h1 : x = d
      · rw [h1, de]; simp [join]
      by_cases h2 : x = e
      · rw [h2, ed]; simp [join]
      simp only [join, other x h1 h2]
    have := dropOne h
    rw [eq, za]; omega

/-- The dart `d`, whose edge has been cut, is skipped in its vertex. -/
def del (s : Perm D) (d : D) : Perm D := s * swap (s⁻¹ d) d

omit [Fintype D] in
lemma del_self (s : Perm D) (d : D) : del s d d = d := by simp [del]
omit [Fintype D] in
lemma del_prev (s : Perm D) {d x : D} (h : s x = d) : del s d x = s d := by
  have : s⁻¹ d = x := by rw [← h]; simp
  simp [del, this]
omit [Fintype D] in
lemma del_other (s : Perm D) {d x : D} (h : s x ≠ d) (h' : x ≠ d) : del s d x = s x := by
  have : x ≠ s⁻¹ d := by rintro rfl; simp at h
  rw [del, Perm.mul_apply, swap_apply_of_ne_of_ne this h']

lemma delDart {s a : Perm D} (g : Good s a) {d : D} (hd : a d = d) : Good (del s d) a := by
  by_cases sd : s d = d
  · have : s⁻¹ d = d := by rw [Perm.inv_eq_iff_eq]; exact sd.symm
    rwa [del, this, swap_self, show (Equiv.refl D : Perm D) = 1 from rfl, mul_one]
  intro f fs fa
  have nd : s⁻¹ d ≠ d := fun h => sd (Perm.inv_eq_iff_eq.mp h).symm
  have z1 : z (del s d) = z s + 1 := splitCount s nd ⟨1, by simp⟩
  have inv : (s * a)⁻¹ d = a⁻¹ (s⁻¹ d) := by simp
  have ai : a⁻¹ d = d := by rw [Perm.inv_eq_iff_eq]; exact hd.symm
  have eq : del s d * a = s * a * swap ((s * a)⁻¹ d) d := by
    have := mul_swap_eq_swap_mul a (a⁻¹ (s⁻¹ d)) d
    rw [show a (a⁻¹ (s⁻¹ d)) = s⁻¹ d by simp, hd] at this
    rw [inv, mul_assoc, this, del, mul_assoc]
  have nd' : (s * a)⁻¹ d ≠ d := fun h => sd (by
    have := (Perm.inv_eq_iff_eq.mp h).symm
    rwa [Perm.mul_apply, hd] at this)
  have z2 : z (del s d * a) = z (s * a) + 1 := by
    rw [eq]; exact splitCount _ nd' ⟨1, by simp⟩
  have prev : f (s⁻¹ d) = f (s d) := by
    have := fs (s⁻¹ d)
    rw [del_prev s (by simp)] at this
    exact this.symm
  have other (x : D) (h1 : s x ≠ d) (h2 : x ≠ d) : f (s x) = f x := by
    have := fs x; rwa [del_other s h1 h2] at this
  have px (x : D) (h : s x = d) : x = s⁻¹ d := by rw [← h]; simp
  by_cases h : f d = f (s d)
  · have := g f (fun x => by
      by_cases h1 : s x = d
      · rw [h1, px x h1, prev, h]
      by_cases h2 : x = d
      · rw [h2, h]
      exact other x h1 h2) fa
    omega
  · have := g (join f d (s d)) (fun x => by
      by_cases h1 : s x = d
      · rw [h1, px x h1]; simp only [join, prev]; simp
      by_cases h2 : x = d
      · rw [h2]; simp [join]
      simp only [join, other x h1 h2]) fun x => by simp only [join, fa]
    have := dropOne h
    omega

/-- `y` is the first dart after `x` at its vertex that does not lie in `R`. -/
def Next (σ : Perm D) (R : Finset D) (x y : D) : Prop := y ∉ R ∧
  ∃ k, 0 < k ∧ (σ ^ k) x = y ∧ ∀ j, 0 < j → j < k → (σ ^ j) x ∈ R

omit [Fintype D] in
lemma skipDart {σ s : Perm D} {R : Finset D} (fix : ∀ x ∈ R, s x = x)
    (next : ∀ x ∉ R, Next σ R x (s x)) {d : D} (hd : d ∉ R) :
    (∀ x ∈ insert d R, del s d x = x) ∧ ∀ x ∉ insert d R, Next σ (insert d R) x (del s d x) := by
  constructor
  · intro x hx
    rcases mem_insert.mp hx with h | hx
    · rw [h]; exact del_self s d
    · have : x ≠ d := fun h => hd (h ▸ hx)
      rw [del_other s (by rwa [fix x hx]) this, fix x hx]
  · intro x hx
    rw [mem_insert, not_or] at hx
    obtain ⟨n1, k, k0, e, b⟩ := next x hx.2
    by_cases h : s x = d
    · rw [del_prev s h]
      obtain ⟨n2, l, l0, e', b'⟩ := next d hd
      have : s d ≠ d := fun h' => hx.1 (s.injective (h.trans h'.symm))
      refine ⟨by rw [mem_insert, not_or]; exact ⟨this, n2⟩, l + k, by omega, ?_, fun j j0 hj => ?_⟩
      · rw [pow_add, Perm.mul_apply, e, h, e']
      · rw [mem_insert]
        rcases lt_trichotomy j k with jk | rfl | jk
        · exact Or.inr (b j j0 jk)
        · exact Or.inl (e.trans h)
        · right
          rw [show j = j - k + k by omega, pow_add, Perm.mul_apply, e, h]
          exact b' _ (by omega) (by omega)
    · rw [del_other s h hx.1]
      exact ⟨by rw [mem_insert, not_or]; exact ⟨h, n1⟩, k, k0, e,
        fun j j0 hj => mem_insert_of_mem (b j j0 hj)⟩

/-- Step 2, repeated: all edges with darts in `R` are removed one after the other. -/
lemma removeAll {σ α : Perm D} (sq : ∀ x, α (α x) = x) (free : ∀ x, α x ≠ x) (g : Good σ α)
    (R : Finset D) (cl : ∀ x ∈ R, α x ∈ R) : ∃ s a : Perm D, Good s a ∧ (∀ x ∈ R, s x = x) ∧
      (∀ x ∉ R, Next σ R x (s x)) ∧ (∀ x ∈ R, a x = x) ∧ ∀ x ∉ R, a x = α x := by
  induction R using Finset.strongInduction with
  | H R ih =>
    rcases R.eq_empty_or_nonempty with rfl | ⟨d, hd⟩
    · exact ⟨σ, α, g, by simp, fun x _ => ⟨by simp, 1, one_pos, by simp, by omega⟩, by simp,
        fun _ _ => rfl⟩
    have he := cl d hd
    let R' := (R.erase d).erase (α d)
    have ne := (free d).symm
    have hR : insert (α d) (insert d R') = R := by
      ext x; simp only [R', mem_insert, mem_erase]
      constructor
      · rintro (rfl | rfl | h); exacts [he, hd, h.2.2]
      · intro h; by_cases h1 : x = α d <;> by_cases h2 : x = d <;> simp [h1, h2, h]
    have d1 : d ∉ R' := by simp [R']
    have d2 : α d ∉ insert d R' := by simp [R', free d]
    obtain ⟨s, a, G, s1, s2, a1, a2⟩ := ih R'
      ((erase_subset _ _).trans_ssubset (erase_ssubset hd)) (fun x hx => by
        simp only [R', mem_erase] at hx ⊢
        exact ⟨fun h => hx.2.1 (α.injective h), fun h => hx.1 (by rw [← h, sq]), cl x hx.2.2⟩)
    have ad := a2 d d1
    have ae : a (α d) = d := by rw [a2 _ fun h => d2 (mem_insert_of_mem h), sq]
    have G1 := cutEdge G ad ae ne
    have G2 := delDart G1 (d := d) (by simp [ae])
    have G3 := delDart G2 (d := α d) (by simp [ad])
    have S1 := skipDart s1 s2 d1
    have S2 := skipDart S1.1 S1.2 d2
    rw [hR] at S2
    have out (x : D) (h1 : x ≠ d) (h2 : x ≠ α d) : (a * swap d (α d)) x = a x := by
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
    refine ⟨_, _, G3, S2.1, S2.2, fun x hx => ?_, fun x hx => ?_⟩
    · rw [← hR, mem_insert, mem_insert] at hx
      by_cases h2 : x = α d
      · rw [h2]; simp [ad]
      by_cases h1 : x = d
      · rw [h1]; simp [ae]
      · rw [out x h1 h2]; exact a1 x ((hx.resolve_left h2).resolve_left h1)
    · rw [← hR, mem_insert, mem_insert, not_or, not_or] at hx
      rw [out x hx.2.1 hx.1]; exact a2 x hx.2.2

/-! ### Step 1: counting the changes -/

omit [Fintype D] [DecidableEq D] in
/-- Around a circle the number of changes is even. -/
lemma evenChanges (π : Perm D) (g : D → SignType) (S : Finset D) (inv : ∀ x, π x ∈ S ↔ x ∈ S)
    (g0 : ∀ x ∈ S, g x ≠ 0) : Even (S.filter fun x => g (π x) ≠ g x).card := by
  have two : ∀ u v : SignType, u ≠ 0 → v ≠ 0 → u * v = if u ≠ v then -1 else 1 := by decide
  have sq : ∀ u : SignType, u ≠ 0 → u * u = 1 := by decide
  have h1 : ∏ x ∈ S, g (π x) = ∏ x ∈ S, g x :=
    prod_bij (fun x _ => π x) (fun x hx => (inv x).mpr hx) (fun _ _ _ _ h => π.injective h)
      (fun y hy => ⟨π⁻¹ y, by rw [← inv]; simpa using hy, by simp⟩) fun _ _ => rfl
  have h2 : ∏ x ∈ S, g (π x) * g x = 1 := by
    rw [prod_mul_distrib, h1, ← prod_mul_distrib]
    exact prod_eq_one fun x hx => sq _ (g0 x hx)
  rw [prod_congr rfl fun x hx => two _ _ (g0 _ ((inv x).mpr hx)) (g0 x hx), prod_ite, prod_const,
    prod_const_one, mul_one] at h2
  by_contra odd
  rw [Nat.not_even_iff_odd] at odd
  obtain ⟨k, hk⟩ := odd
  rw [hk, pow_succ, pow_mul] at h2
  simp at h2

/-- Cycles outside of a set of fixed points. -/
lemma cyclesOff (π : Perm D) (M : Finset D) (fix : ∀ x ∉ M, π x = x) :
    z π = (M.image (rep π)).card + Mᶜ.card := by
  have rf (x : D) (hx : π x = x) (y : D) (h : π.SameCycle x y) : y = x := by
    obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    exact Perm.pow_apply_eq_self_of_apply_eq_self hx i
  have rr (x : D) : π.SameCycle (rep π x) x := by
    rw [← same]
    have : π.SameCycle x (rep π x) :=
      ((@Quotient.exact _ (SameCycle.setoid π) _ _ (Quotient.out_eq (Quotient.mk (SameCycle.setoid π) x)))).symm
    exact ((same π _ _).mpr this).symm
  have rx (x : D) (hx : x ∉ M) : rep π x = x := rf x (fix x hx) _ (rr x).symm
  have im : Mᶜ.image (rep π) = Mᶜ := by
    ext y; simp only [mem_image, mem_compl]
    exact ⟨fun ⟨x, hx, e⟩ => by rwa [← e, rx x hx], fun h => ⟨y, h, rx y h⟩⟩
  have dis : Disjoint (M.image (rep π)) Mᶜ := by
    rw [disjoint_left]
    intro y hy hy'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rw [mem_compl] at hy'
    have := rf _ (fix _ hy') x (rr x)
    exact hy' (this ▸ hx)
  unfold z num
  rw [← union_compl M, image_union, im, card_union_of_disjoint dis]

/-- Step 1 for the part of the map that consists of the marked edges `M`. -/
lemma countChanges {σ s a α : Perm D} (gr : IsGraph σ α) (sq : ∀ x, α (α x) = x)
    (free : ∀ x, α x ≠ x) (g : Good s a) (m : D → SignType) (inv : ∀ x, m (α x) = m x)
    (ex : ∃ x, m x ≠ 0) (s1 : ∀ x ∈ univ.filter (fun x => m x = 0), s x = x)
    (s2 : ∀ x ∉ univ.filter (fun x => m x = 0), Next σ (univ.filter fun x => m x = 0) x (s x))
    (a1 : ∀ x ∈ univ.filter (fun x => m x = 0), a x = x)
    (a2 : ∀ x ∉ univ.filter (fun x => m x = 0), a x = α x) :
    ∃ d, m d ≠ 0 ∧ changesAt σ m d ≤ 2 := by
  classical
  by_contra! H
  simp only [mem_filter, mem_univ, true_and] at s1 s2 a1 a2
  let M := univ.filter fun x => m x ≠ 0
  have hM (x : D) : x ∈ M ↔ m x ≠ 0 := by simp [M]
  have sM (x : D) : m (s x) ≠ 0 ↔ m x ≠ 0 := by
    by_cases h : m x = 0
    · rw [s1 x h]
    · have := (s2 x h).1
      simp only [mem_filter, mem_univ, true_and] at this
      simp [h, this]
  have ma (x : D) : m (a x) = m x := by
    by_cases h : m x = 0
    · rw [a1 x h]
    · rw [a2 x h, inv]
  have aa (x : D) : a (a x) = x := by
    by_cases h : m x = 0
    · rw [a1 x h, a1 x h]
    · rw [a2 x h, a2 _ (by rwa [inv]), sq]
  -- the cycles of `s` among marked darts are the vertices
  have toσ (x : D) : σ.SameCycle x (s x) := by
    by_cases h : m x = 0
    · rw [s1 x h]
    · obtain ⟨-, k, -, e, -⟩ := s2 x h
      exact ⟨k, by simpa using e⟩
  have cyc (x y : D) (h : s.SameCycle x y) : σ.SameCycle x y := by
    obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction i with
    | zero => simp [SameCycle.refl]
    | succ i ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (toσ _)
  have ofσ (n : ℕ) : ∀ x, m x ≠ 0 → m ((σ ^ n) x) ≠ 0 → s.SameCycle x ((σ ^ n) x) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx hn
      rcases Nat.eq_zero_or_pos n with rfl | n0
      · simp [SameCycle.refl]
      obtain ⟨-, k, k0, e, b⟩ := s2 x hx
      have kn : k ≤ n := by
        by_contra! h
        have := b n n0 h
        simp only [mem_filter, mem_univ, true_and] at this
        exact hn this
      have e' : (σ ^ n) x = (σ ^ (n - k)) (s x) := by
        rw [← e, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel kn]
      rw [e'] at hn ⊢
      exact (SameCycle.refl s x).apply_right.trans (ih _ (by omega) _ ((sM x).mpr hx) hn)
  -- a change is a change from `x` to `s x`
  have two : ∀ u v : SignType, u ≠ 0 → v = -u → v ≠ u := by decide
  have neg0 : ∀ u : SignType, u ≠ 0 → -u ≠ 0 := by decide
  have chg (x : D) (h : ChangeAt σ m x) : m (s x) ≠ m x := by
    obtain ⟨hx, k, k0, e, b⟩ := h
    obtain ⟨n1, l, l0, e', b'⟩ := s2 x hx
    simp only [mem_filter, mem_univ, true_and] at n1 b'
    have : k = l := by
      rcases lt_trichotomy k l with h | h | h
      · have := b' k k0 h
        rw [e] at this; exact absurd this (neg0 _ hx)
      · exact h
      · exact absurd (e' ▸ b l l0 h) n1
    rw [← e', ← this]
    exact two _ _ hx e
  let N := M.filter fun x => m (s x) ≠ m x
  -- there are at least four changes at each vertex
  have atVertex (d : D) (hd : m d ≠ 0) :
      4 ≤ ((M.filter fun x => rep s x = rep s d).filter fun x => m (s x) ≠ m x).card := by
    have sub : (univ.filter fun x => σ.SameCycle d x ∧ ChangeAt σ m x) ⊆
        (M.filter fun x => rep s x = rep s d).filter fun x => m (s x) ≠ m x := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and, hM] at hx ⊢
      refine ⟨⟨hx.2.1, ?_⟩, chg x hx.2⟩
      obtain ⟨i, e⟩ := hx.1.exists_nat_pow_eq
      rw [same, ← e]
      exact (ofσ i d hd (by rw [e]; exact hx.2.1)).symm
    have h3 := (H d hd).trans_le (card_le_card sub)
    have ev := evenChanges s m (M.filter fun x => rep s x = rep s d) (fun x => by
      simp only [mem_filter, hM, sM, same]; rw [sameCycle_apply_left]) (fun x hx => by
      rw [mem_filter, hM] at hx; exact hx.1)
    obtain ⟨k, hk⟩ := ev
    omega
  have lower : 4 * (M.image (rep s)).card ≤ N.card := by
    rw [card_eq_sum_card_fiberwise (f := rep s) (t := M.image (rep s)) (s := N)
      fun x hx => mem_coe.mpr (mem_image_of_mem _ (mem_filter.mp hx).1), mul_comm, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun b hb => ?_
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hb
    refine (atVertex d ((hM d).mp hd)).trans (card_le_card fun x hx => ?_)
    simp only [mem_filter, N] at hx ⊢; tauto
  -- the changes counted in the faces
  let φ := s * a
  have φM (x : D) : m (φ x) ≠ 0 ↔ m x ≠ 0 := by
    change m (s (a x)) ≠ 0 ↔ _; rw [sM, ma]
  let N' := M.filter fun x => m (φ x) ≠ m x
  have NN : N'.card = N.card := by
    refine card_bij (fun x _ => a x) (fun x hx => ?_) (fun _ _ _ _ h => a.injective h) fun y hy => ?_
    · simp only [N', N, mem_filter, hM, ma] at hx ⊢; exact hx
    · refine ⟨a y, ?_, aa y⟩
      simp only [N, mem_filter, hM] at hy
      change a y ∈ M.filter fun x => m (φ x) ≠ m x
      refine mem_filter.mpr ⟨(hM _).mpr (by rw [ma]; exact hy.1), ?_⟩
      change m (s (a (a y))) ≠ m (a y)
      rw [aa, ma]; exact hy.2
  -- a face has at least three darts
  have no1 (x : D) (hx : m x ≠ 0) : φ x ≠ x := by
    intro h
    have := toσ (a x)
    rw [a2 x hx] at this
    change s (a x) = x at h
    rw [a2 x hx] at h
    rw [h] at this
    exact gr.1 x this.symm
  have no2 (x : D) (hx : m x ≠ 0) : φ (φ x) ≠ x := by
    intro h
    have hy := (φM x).mpr hx
    have e1 := toσ (α x)
    have ey : φ x = s (α x) := by change s (a x) = _; rw [a2 x hx]
    have e2 := toσ (α (φ x))
    have ez : φ (φ x) = s (α (φ x)) := by change s (a (φ x)) = _; rw [a2 _ hy]
    rw [← ey] at e1; rw [← ez, h] at e2
    have eq := gr.2 (φ x) (α x) e1.symm (by rwa [sq])
    -- the vertex of `α x` has only one marked edge
    rw [ey] at eq
    have h4 := atVertex (α x) (by rwa [inv])
    rw [card_eq_zero.mpr] at h4
    · omega
    rw [filter_eq_empty_iff]
    intro y hy
    rw [mem_filter, same] at hy
    obtain ⟨i, rfl⟩ := hy.2.symm.exists_nat_pow_eq
    rw [Perm.pow_apply_eq_self_of_apply_eq_self eq i, eq]; simp
  have face (d : D) (hd : m d ≠ 0) :
      ((M.filter fun x => rep φ x = rep φ d).filter fun x => m (φ x) ≠ m x).card + 4 ≤
        2 * (M.filter fun x => rep φ x = rep φ d).card := by
    have le := card_filter_le (M.filter fun x => rep φ x = rep φ d) fun x => m (φ x) ≠ m x
    obtain ⟨k, hk⟩ := evenChanges φ m (M.filter fun x => rep φ x = rep φ d) (fun x => by
      simp only [mem_filter, hM, φM, same]; rw [sameCycle_apply_left]) (fun x hx => by
      rw [mem_filter, hM] at hx; exact hx.1)
    have three : 3 ≤ (M.filter fun x => rep φ x = rep φ d).card := by
      have : ({d, φ d, φ (φ d)} : Finset D).card = 3 := card_eq_three.mpr
        ⟨_, _, _, (no1 d hd).symm, (no2 d hd).symm, fun h => no1 d hd (φ.injective h).symm, rfl⟩
      rw [← this]
      refine card_le_card fun x hx => ?_
      simp only [mem_insert, mem_singleton] at hx
      rw [mem_filter, hM, same]
      rcases hx with rfl | rfl | rfl
      · exact ⟨hd, SameCycle.refl _ _⟩
      · exact ⟨(φM _).mpr hd, (SameCycle.refl _ _).apply_left⟩
      · exact ⟨(φM _).mpr ((φM _).mpr hd), (SameCycle.refl _ _).apply_left.apply_left⟩
    omega
  have upper : N'.card + 4 * (M.image (rep φ)).card ≤ 2 * M.card := by
    rw [card_eq_sum_card_fiberwise (f := rep φ) (t := M.image (rep φ)) (s := N')
      fun x hx => mem_coe.mpr (mem_image_of_mem _ (mem_filter.mp hx).1),
      card_eq_sum_card_fiberwise (f := rep φ) (t := M.image (rep φ)) (s := M)
      fun x hx => mem_coe.mpr (mem_image_of_mem _ hx), mul_sum, mul_comm 4, ← smul_eq_mul,
      ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun b hb => ?_
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hb
    refine le_trans (add_le_add_left (card_le_card fun x hx => ?_) 4) (face d ((hM d).mp hd))
    simp only [mem_filter, N'] at hx ⊢; tauto
  have edges : 2 * (M.image (rep a)).card ≤ M.card := by
    rw [card_eq_sum_card_fiberwise (f := rep a) (t := M.image (rep a)) (s := M)
      fun x hx => mem_coe.mpr (mem_image_of_mem _ hx), mul_comm, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun b hb => ?_
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hb
    have hd' := (hM d).mp hd
    rw [← card_pair (show d ≠ a d by rw [a2 d hd']; exact (free d).symm)]
    refine card_le_card fun x hx => ?_
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_filter, hM, same]
    rcases hx with rfl | rfl
    · exact ⟨hd', SameCycle.refl _ _⟩
    · exact ⟨by rwa [ma], (SameCycle.refl _ _).apply_left⟩
  -- Euler's formula for the marked part
  obtain ⟨x0, h0⟩ := ex
  have G := g (fun x => if m x = 0 then x else x0) (fun x => by
      by_cases h : m x = 0
      · rw [s1 x h]
      · simp [h, (sM x).mpr h]) fun x => by
      by_cases h : m x = 0
      · rw [a1 x h]
      · simp [h, ma]
  have nf : num (fun x => if m x = 0 then x else x0) = Mᶜ.card + 1 := by
    unfold num
    rw [show univ.image (fun x => if m x = 0 then x else x0) = insert x0 Mᶜ by
      ext y; simp only [mem_image, mem_univ, true_and, mem_insert, mem_compl, hM, not_not]
      constructor
      · rintro ⟨x, rfl⟩; by_cases h : m x = 0 <;> simp [h]
      · rintro (rfl | h)
        · exact ⟨y, by simp [h0]⟩
        · exact ⟨y, by simp [h]⟩]
    exact card_insert_of_notMem (by simpa [hM] using h0)
  have out (x : D) (h : x ∉ M) : m x = 0 := by simpa [hM] using h
  rw [nf, cyclesOff s M fun x h => s1 x (out x h), cyclesOff a M fun x h => a1 x (out x h),
    cyclesOff (s * a) M fun x h => by rw [Perm.mul_apply, a1 x (out x h), s1 x (out x h)]] at G
  have tot := card_add_card_compl M
  change _ ≤ _ + _ + ((M.image (rep φ)).card + _) at G
  omega

/-- geo.cauchy.count.proof. The faces and vertices of a map of genus `0` that belongs to a graph
are the cycles of `σ * α` and `σ`. If all edges are marked, there is a vertex around which the mark
changes at most twice. If only some are marked, there is a vertex with a marked edge around which
the mark changes at most twice, where edges without a mark are skipped. -/
theorem count [Nonempty D] (σ α : Perm D) (conn : TransitivePair σ α) (sq : α ^ 2 = 1)
    (free : ∀ x, α x ≠ x) (genus0 : (z σ : ℤ) - z α + z (σ * α) = 2) (gr : IsGraph σ α)
    (m : D → SignType) (inv : ∀ x, m (α x) = m x) :
    ((∀ x, m x ≠ 0) →
      ∃ d, (univ.filter fun x => σ.SameCycle d x ∧ m (σ x) ≠ m x).card ≤ 2) ∧
    ((∃ x, m x ≠ 0) → ∃ d, m d ≠ 0 ∧ changesAt σ m d ≤ 2) := by
  have sq' (x : D) : α (α x) = x := by
    have := congrArg (fun p : Perm D => p x) sq
    simpa [pow_two] using this
  have start : Good σ α := by
    intro f fs fa
    have all (x y : D) : f x = f y := by
      induction conn x y with
      | refl => rfl
      | tail _ step ih =>
        rcases step with rfl | rfl
        · rw [fs, ih]
        · rw [fa, ih]
    have one : num f ≤ 1 := card_le_one.mpr fun x hx y hy => by
      obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      obtain ⟨j, -, rfl⟩ := mem_image.mp hy
      exact all i j
    have := pairs α sq free
    omega
  have main (ex : ∃ x, m x ≠ 0) : ∃ d, m d ≠ 0 ∧ changesAt σ m d ≤ 2 := by
    obtain ⟨s, a, G, s1, s2, a1, a2⟩ := removeAll sq' free start (univ.filter fun x => m x = 0)
      (fun x hx => by simpa [inv] using hx)
    exact countChanges gr sq' free G m inv ex s1 s2 a1 a2
  refine ⟨fun all => ?_, main⟩
  obtain ⟨d, -, h⟩ := main ⟨Classical.arbitrary D, all _⟩
  refine ⟨d, le_trans (card_le_card fun x hx => ?_) h⟩
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  have : ∀ u v : SignType, u ≠ 0 → v ≠ 0 → v ≠ u → v = -u := by decide
  exact ⟨hx.1, all x, 1, one_pos, by simpa using this _ _ (all x) (all _) hx.2, by omega⟩
end
end Arche.Lessons.GeoCauchy.Count
