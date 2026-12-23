import Arche.Lessons.SimplicialCohomology.DualEdges

/-! Every class of degree 1 of the subdivision of a closed surface contains a cycle `Θ(a)`. -/
noncomputable section
namespace Arche.Lessons.SimplicialCohomology.DualCycles
open Finset Arche.Lessons.Simplicial Arche.Lessons.Simplicial.Chains Shared Subdivision DualEdges
open Arche.Lessons.Morse.HeightsSurface (IsSurface IsCycle)
open Arche.Lessons.Simplicial.Components (Vertex)

variable {R : Type} [CommRing R] {V : Type} [Finite V] [LinearOrder V] {K : Complex V}

/-- The vertex `{v}` of `K'`. -/
def top (v : Vertex K) : Simp K := ⟨{v.val}, v.property, singleton_nonempty _⟩

variable (R) in
/-- The chains on the edges and triangles of `K` that contain `v`, as vertices of `K'`. -/
def U (v : Vertex K) : Submodule R (E R (Simp K)) :=
  Submodule.span R {x | ∃ σ : Simp K, v.val ∈ σ.val ∧ σ ≠ top v ∧ vtx R σ = x}

variable (R) in
/-- The chains on the cycle around `{v}` in `K'`: its edges are the `[e,t]` with `v ∈ e ⊂ t`. -/
def M (v : Vertex K) : Submodule R (E R (Simp K)) :=
  Submodule.span R {x | ∃ (e : Face K 2) (t : Face K 3), v.val ∈ e.val ∧ e.val ⊆ t.val ∧
    word R [pt e, pt t] = x}

lemma flag_single (e : Face K 2) (t : Face K 3) (h : e.val ⊆ t.val) :
    word R [pt e, pt t] = flag fun e' t' => if e' = e ∧ t' = t then 1 else 0 := by
  classical
  rw [flag, sum_eq_single_of_mem t (mem_univ _) fun t' _ n => sum_eq_zero fun e' _ => ?_,
    sum_eq_single_of_mem e (mem_univ _) fun e' _ n => ?_]
  · simp [h]
  · simp [n]
  · simp [n]

lemma flag_add (c c' : Face K 2 → Face K 3 → R) :
    flag c + flag c' = flag fun e t => c e t + c' e t := by
  simp only [flag, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => sum_congr rfl fun e _ => ?_
  split <;> simp [add_smul]

lemma flag_smul (r : R) (c : Face K 2 → Face K 3 → R) :
    r • flag c = flag fun e t => r * c e t := by
  simp only [flag, smul_sum]
  refine sum_congr rfl fun t _ => sum_congr rfl fun e _ => ?_
  split <;> simp [mul_smul]

lemma flag_zero : flag (K := K) (fun _ _ => (0 : R)) = 0 := by simp [flag]

lemma M_flag {v : Vertex K} {x : E R (Simp K)} (h : x ∈ M R v) : ∃ c, x = flag c := by
  induction h using Submodule.span_induction with
  | mem x h => obtain ⟨e, t, _, h, rfl⟩ := h; exact ⟨_, flag_single e t h⟩
  | zero => exact ⟨_, flag_zero.symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, rfl⟩ := hx; obtain ⟨c', rfl⟩ := hy; exact ⟨_, flag_add c c'⟩
  | smul r x _ hx => obtain ⟨c, rfl⟩ := hx; exact ⟨_, flag_smul r c⟩

/-- The cycle around `{v}` lies in a cone with the apex `{v}`. -/
lemma M_cone {v : Vertex K} {x : E R (Simp K)} (h : x ∈ M R v) :
    vtx R (top v) * x ∈ C R (bary K) 3 := by
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨e, t, hv, h, rfl⟩ := h
    refine gen R (l := [top v, pt e, pt t]) ?_
    have a₁ : (top v).val ⊆ (pt e).val := singleton_subset_iff.mpr hv
    have a₂ : (pt e).val ⊆ (pt t).val := h
    intro a ha b hb
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, mem_insert,
      mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact .inl (Subset.refl _) | exact .inl a₁ | exact .inl a₂ | exact .inr a₁ |
        exact .inr a₂ | exact .inl (a₁.trans a₂) | exact .inr (a₁.trans a₂)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

/-- The cycle around `{v}` in `K'` is connected: each chain of its vertices with the coefficient sum
0 is the boundary of a chain of its edges. -/
lemma around (hK : IsSurface K) (v : Vertex K) {u : E R (Simp K)} (hu : u ∈ U R v)
    (zero : ep R u = 0) : ∃ r ∈ M R v, d R r = u := by
  obtain ⟨m, c, three, inj, link⟩ := hK v.val v.property
  have := NeZero.mk (show m ≠ 0 by omega)
  have e1 (i : ZMod m) : v.val ∉ ({c i} : Finset V) ∧ insert v.val {c i} ∈ K.faces :=
    (link _).mpr (.inr (.inl ⟨i, rfl⟩))
  have e2 (i : ZMod m) : v.val ∉ ({c i, c (i+1)} : Finset V) ∧
      insert v.val {c i, c (i+1)} ∈ K.faces := (link _).mpr (.inr (.inr ⟨i, rfl⟩))
  have ne (i : ZMod m) : c i ≠ c (i+1) :=
    inj.ne (Arche.Lessons.Morse.HeightsSurface.neOne three i)
  let ed (i : ZMod m) : Face K 2 := ⟨insert v.val {c i}, (e1 i).2, by
    rw [card_insert_of_notMem (e1 i).1, card_singleton]⟩
  let tr (i : ZMod m) : Face K 3 := ⟨insert v.val {c i, c (i+1)}, (e2 i).2, by
    rw [card_insert_of_notMem (e2 i).1, card_pair (ne i)]⟩
  let B := (M R v).map (d R)
  have l1 (i : ZMod m) : vtx R (pt (tr i)) - vtx R (pt (ed i)) ∈ B :=
    ⟨_, Submodule.subset_span ⟨ed i, tr i, mem_insert_self _ _,
      insert_subset_insert _ (by simp), rfl⟩, d_edge _ _⟩
  have l2 (i : ZMod m) : vtx R (pt (tr i)) - vtx R (pt (ed (i+1))) ∈ B :=
    ⟨_, Submodule.subset_span ⟨ed (i+1), tr i, mem_insert_self _ _,
      insert_subset_insert _ (by simp), rfl⟩, d_edge _ _⟩
  have walk (n : ℕ) : vtx R (pt (ed n)) - vtx R (pt (ed 0)) ∈ B := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := Submodule.add_mem _ (Submodule.sub_mem _ (l1 (n : ZMod m)) (l2 (n : ZMod m))) ih
      push_cast
      convert this using 1
      abel
  have edge (i : ZMod m) : vtx R (pt (ed i)) - vtx R (pt (ed 0)) ∈ B := by
    have := walk i.val
    rwa [ZMod.natCast_zmod_val] at this
  have every (σ : Simp K) (h : v.val ∈ σ.val) (n : σ ≠ top v) :
      vtx R σ - vtx R (pt (ed 0)) ∈ B := by
    have back : insert v.val (σ.val.erase v.val) = σ.val := insert_erase h
    rcases (link (σ.val.erase v.val)).mp ⟨notMem_erase _ _, by rw [back]; exact σ.property.1⟩ with
      g | ⟨i, g⟩ | ⟨i, g⟩
    · exact (n (Subtype.ext (by rw [← back, g]; rfl))).elim
    · rw [show σ = pt (ed i) from Subtype.ext (by rw [← back, g]; rfl)]
      exact edge i
    · rw [show σ = pt (tr i) from Subtype.ext (by rw [← back, g]; rfl)]
      have := Submodule.add_mem _ (l1 i) (edge i)
      rwa [sub_add_sub_cancel] at this
  have all : u - ep R u • vtx R (pt (ed 0)) ∈ B := by
    clear zero
    induction hu using Submodule.span_induction with
    | mem x h => obtain ⟨σ, h, n, rfl⟩ := h; rw [ep_vtx, one_smul]; exact every σ h n
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, add_smul, add_sub_add_comm]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      rw [map_smul, smul_eq_mul, mul_smul, ← smul_sub]; exact Submodule.smul_mem _ r hx
  rw [zero, zero_smul, sub_zero] at all
  exact all

/-- For a vertex `v` of `K` the part `z_v` of a chain on the edges of `K'` at `{v}` has the form
`{v} * u_v`. The rest uses only edges `[e,t]`. -/
lemma decompose (dim : ∀ s ∈ K.faces, s.card ≤ 3) {z : E R (Simp K)} (hz : z ∈ C R (bary K) 2) :
    ∃ u : Vertex K → E R (Simp K), (∀ v, u v ∈ U R v) ∧ ∃ c : Face K 2 → Face K 3 → R,
      z = ∑ v, vtx R (top v) * u v + flag c := by
  classical
  have key : ∀ σ τ : Simp K, σ.val ⊆ τ.val → σ ≠ τ →
      ∃ u : Vertex K → E R (Simp K), (∀ v, u v ∈ U R v) ∧ ∃ c : Face K 2 → Face K 3 → R,
      word R [σ, τ] = ∑ v, vtx R (top v) * u v + flag c := by
    intro σ τ sub n
    have lt : σ.val.card < τ.val.card := card_lt_card (sub.ssubset_of_ne fun e => n (Subtype.ext e))
    have le := dim _ τ.property.1
    have pos := card_pos.mpr σ.property.2
    by_cases one : σ.val.card = 1
    · obtain ⟨v, hv⟩ := card_eq_one.mp one
      let w : Vertex K := ⟨v, hv ▸ σ.property.1⟩
      have e : σ = top w := Subtype.ext hv
      refine ⟨Pi.single w (vtx R τ), fun v' => ?_, fun _ _ => 0, ?_⟩
      · by_cases h : v' = w
        · subst h
          rw [Pi.single_eq_same]
          exact Submodule.subset_span ⟨τ, sub (by rw [hv]; exact mem_singleton_self _),
            fun g => n (e.trans g.symm), rfl⟩
        · rw [Pi.single_eq_of_ne h]; exact Submodule.zero_mem _
      · rw [flag_zero, add_zero, sum_eq_single_of_mem w (mem_univ _) fun v' _ h => by
          rw [Pi.single_eq_of_ne h, mul_zero], Pi.single_eq_same, e]
        simp [word]
    · let e₀ : Face K 2 := ⟨σ.val, σ.property.1, by omega⟩
      let t₀ : Face K 3 := ⟨τ.val, τ.property.1, by omega⟩
      refine ⟨0, fun v => Submodule.zero_mem _, fun e' t' => if e' = e₀ ∧ t' = t₀ then 1 else 0, ?_⟩
      rw [← flag_single e₀ t₀ sub]
      simp [pt, e₀, t₀]
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, hK, rfl⟩ := hx
    obtain ⟨σ, τ, rfl⟩ := List.length_eq_two.mp hl
    by_cases n : σ = τ
    · subst n
      rw [word_zero R (by simp)]
      exact ⟨0, fun v => Submodule.zero_mem _, fun _ _ => 0, by simp [flag_zero]⟩
    rcases hK σ (by simp) τ (by simp) with h | h
    · exact key σ τ h n
    · obtain ⟨u, hu, c, e⟩ := key τ σ h (Ne.symm n)
      refine ⟨-u, fun v => Submodule.neg_mem _ (hu v),
      fun e t => -1 * c e t, ?_⟩
      · rw [← flag_smul, ReducedChains.turn, e]
        simp
        abel
  | zero => exact ⟨0, fun v => Submodule.zero_mem _, fun _ _ => 0, by simp [flag_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, hu, c, rfl⟩ := hx
    obtain ⟨u', hu', c', rfl⟩ := hy
    refine ⟨u + u', fun v => Submodule.add_mem _ (hu v) (hu' v),
      fun e t => c e t + c' e t, ?_⟩
    · rw [← flag_add]
      simp only [Pi.add_apply, mul_add, sum_add_distrib]
      abel
  | smul r x _ hx =>
    obtain ⟨u, hu, c, rfl⟩ := hx
    refine ⟨r • u, fun v => Submodule.smul_mem _ r (hu v),
      fun e t => r * c e t, ?_⟩
    · rw [← flag_smul]
      simp only [Pi.smul_apply, mul_smul_comm, smul_add, smul_sum]

omit [LinearOrder V] in
lemma d_U {v : Vertex K} {u : E R (Simp K)} (h : u ∈ U R v) : d R u = ep R u • 1 := by
  induction h using Submodule.span_induction with
  | mem x h => obtain ⟨σ, _, _, rfl⟩ := h; simp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_smul]
  | smul r x _ hx => rw [map_smul, map_smul, hx, smul_assoc]

lemma co_U {v w : Vertex K} {u : E R (Simp K)} (h : u ∈ U R v) : co (top w) u = 0 := by
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨σ, h, n, rfl⟩ := h
    rw [co_vtx, ite_eq_right]
    rintro rfl
    have e : v.val = w.val := mem_singleton.mp h
    exact n (Subtype.ext (by change {w.val} = {v.val}; rw [e]))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

omit [LinearOrder V] in
lemma top_ne {n : ℕ} (w : Vertex K) (s : Face K (n+2)) : pt s ≠ top w := fun e => by
  have := congrArg (fun a : Simp K => a.val.card) e
  change s.val.card = ({w.val} : Finset V).card at this
  rw [s.property.2, card_singleton] at this
  omega

lemma co_flag (w : Vertex K) (c : Face K 2 → Face K 3 → R) : co (top w) (d R (flag c)) = 0 := by
  rw [d_flag]
  simp [co_vtx, top_ne]

omit [LinearOrder V] in
lemma top_inj {v w : Vertex K} : top v = top w ↔ v = w :=
  ⟨fun h => Subtype.ext (singleton_injective (congrArg (fun a : Simp K => a.val) h)), congrArg _⟩

/-- Step 2, first part. Replace all `z_v` by `r_v`: up to a boundary each cycle uses only edges
`[e,t]`. -/
lemma replace (hK : IsSurface K) {z : E R (Simp K)} (hz : z ∈ C R (bary K) 2) (h : d R z = 0) :
    ∃ c : Face K 2 → Face K 3 → R, ∃ y ∈ C R (bary K) 3, z - flag c = d R y ∧ d R (flag c) = 0 := by
  classical
  obtain ⟨u, hu, c, rfl⟩ := decompose (Arche.Lessons.Morse.TorusHeights.dim hK) hz
  have dz : ∀ v, d R (vtx R (top v) * u v) = u v - ep R (u v) • vtx R (top v) := fun v => by
    rw [d_join, d_U (hu v), mul_smul_comm, mul_one]
  -- `∂z` is 0 at `{v}`
  have zero : ∀ v, ep R (u v) = 0 := by
    intro w
    have := congrArg (co (top w)) h
    rw [map_add, map_add, co_flag, map_sum, map_sum, map_zero, add_zero] at this
    simpa [dz, co_U (hu _), co_vtx, top_inj] using this
  choose r hr hd using fun v => around hK v (hu v) (zero v)
  choose c' hc' using fun v => M_flag (hr v)
  have sum : ∃ g : Face K 2 → Face K 3 → R, ∑ v, r v + flag c = flag g := by
    have : ∀ s : Finset (Vertex K), ∃ g : Face K 2 → Face K 3 → R, ∑ v ∈ s, r v = flag g := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨_, flag_zero.symm⟩
      | insert a s n ih =>
        obtain ⟨g, hg⟩ := ih
        rw [sum_insert n, hg, hc']; exact ⟨_, flag_add _ _⟩
    obtain ⟨g, hg⟩ := this univ
    rw [hg]; exact ⟨_, flag_add _ _⟩
  obtain ⟨g, hg⟩ := sum
  have dy : ∑ v, vtx R (top v) * u v + flag c - flag g =
      d R (-∑ v, vtx R (top v) * r v) := by
    rw [← hg, map_neg, map_sum]
    simp only [d_join, hd, sum_sub_distrib]
    abel
  refine ⟨g, _, ?_, dy, ?_⟩
  · exact Submodule.neg_mem _ (Submodule.sum_mem _ fun v _ => M_cone (hr v))
  · have dd : d R (d R (-∑ v, vtx R (top v) * r v)) = 0 :=
      dd_zero (K := bary K) (k := 3)
        (Submodule.neg_mem _ (Submodule.sum_mem _ fun v _ => M_cone (hr v)))
    rw [← dy, map_sub, h, zero_sub, neg_eq_zero] at dd
    exact dd

/-- An edge lies in exactly two triangles. -/
lemma two (hK : IsSurface K) (e : Face K 2) : ∃ t t' : Face K 3, t ≠ t' ∧ e.val ⊆ t.val ∧
    e.val ⊆ t'.val ∧ ∀ s : Face K 3, e.val ⊆ s.val → s = t ∨ s = t' := by
  obtain ⟨a, b, n, h⟩ := Set.ncard_eq_two.mp
    (Arche.Lessons.Morse.TorusHeights.two hK e.val e.property.1 e.property.2)
  have ha : a ∈ Arche.Lessons.Morse.SurfaceBounds.around K e.val := h ▸ .inl rfl
  have hb : b ∈ Arche.Lessons.Morse.SurfaceBounds.around K e.val := h ▸ .inr rfl
  refine ⟨⟨a, ha.1, ha.2.1⟩, ⟨b, hb.1, hb.2.1⟩, fun g => n (congrArg Subtype.val g), ha.2.2,
    hb.2.2, fun s hs => ?_⟩
  have : s.val ∈ Arche.Lessons.Morse.SurfaceBounds.around K e.val :=
    ⟨s.property.1, s.property.2, hs⟩
  rw [h] at this
  exact this.imp (fun g => Subtype.ext g) (fun g => Subtype.ext g)

lemma sum_two {A : Type} [AddCommMonoid A] {e : Face K 2} {t t' : Face K 3} (n : t ≠ t')
    (h : e.val ⊆ t.val) (h' : e.val ⊆ t'.val)
    (only : ∀ s : Face K 3, e.val ⊆ s.val → s = t ∨ s = t') (F : Face K 3 → A) :
    (∑ s : Face K 3, if e.val ⊆ s.val then F s else 0) = F t + F t' := by
  classical
  rw [← sum_filter, show univ.filter (fun s : Face K 3 => e.val ⊆ s.val) = {t, t'} from ?_,
    sum_pair n]
  ext s
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  exact ⟨only s, by rintro (rfl | rfl) <;> assumption⟩

/-- Step 2. Each class of `H₁(K')` contains a cycle `Θ(a)` with a cocycle `a`. -/
theorem step2 (hK : IsSurface K) {ε : Face K 3 → R} (h : ∀ t, ε t = 1 ∨ ε t = -1)
    (hε : (chains R K).bd 1 (whole ε) = 0) (z : (chains R (bary K)).Z 1) :
    ∃ a ∈ (chains R K).ZC 1, z.val - Θ ε a ∈ (chains R (bary K)).B 1 := by
  have z0 : (chains R (bary K)).bd 0 z.val = 0 := z.property
  have z1 : d R z.val.val = 0 := (bd_val 0 z.val).symm.trans (congrArg (fun x => x.val) z0)
  obtain ⟨c, y, hy, e, cyc⟩ := replace hK z.val.property z1
  -- at each `e` both `c(e,t)` and `ε_t [t:e]` have the sum 0
  choose t t' n s s' only using two hK
  have unit : ∀ (e : Face K 2) (t : Face K 3), e.val ⊆ t.val →
      (ε t * inc R t.val e.val) * (ε t * inc R t.val e.val) = 1 := by
    intro e t sub
    rcases h t with a | a <;>
      rcases inc_unit (R := R) sub (by rw [t.property.2, e.property.2]) with b | b <;> simp [a, b]
  have c0 : ∀ e, c e (t e) + c e (t' e) = 0 := fun e => by
    rw [← sum_two (n e) (s e) (s' e) (only e)]; exact ((flag_cycle c).mp cyc).2 e
  have u0 : ∀ e, ε (t e) * inc R (t e).val e.val + ε (t' e) * inc R (t' e).val e.val = 0 :=
    fun e => by
      rw [← sum_two (n e) (s e) (s' e) (only e) fun t => ε t * inc R t.val e.val]
      refine Eq.trans ?_ ((whole_cycle ε).mp hε e)
      refine sum_congr rfl fun r _ => ?_
      split
      · rfl
      · next g => rw [inc_zero g, mul_zero]
  let a : (chains R K).Co 1 := (faceBasis R K 2).constr R fun e =>
    c e (t e) * (ε (t e) * inc R (t e).val e.val)
  have ha : ∀ e, a (bs R e) = c e (t e) * (ε (t e) * inc R (t e).val e.val) :=
    fun e => (faceBasis R K 2).constr_basis _ _ _
  have same : (Θ ε a).val = flag c := by
    change flag (coeff ε a) = flag c
    refine sum_congr rfl fun r _ => sum_congr rfl fun e _ => ?_
    split
    · next g =>
      congr 1
      rw [coeff, ha]
      rcases only e r g with rfl | rfl
      · linear_combination c e (t e) * unit e _ (s e)
      · linear_combination c e (t e) * (ε (t e) * inc R (t e).val e.val) * u0 e -
          c e (t e) * unit e _ (s e) - c0 e
    · rfl
  refine ⟨a, converse h (by rw [same, cyc]), ⟨y, hy⟩, Subtype.ext ((bd_val _ _).trans ?_)⟩
  change d R y = z.val.val - (Θ ε a).val
  rw [same, e]
end Arche.Lessons.SimplicialCohomology.DualCycles
