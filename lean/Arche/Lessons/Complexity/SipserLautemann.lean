import Arche.Lessons.Complexity.Amplify

/-!
Sipser–Gács–Lautemann. The random words of length `m` are the functions `V = Fin m → Bool`,
with `⊕` the exclusive or in each place. Probabilities are counts over `V` divided by `2^m`
(uniform distribution). The covering argument is formalised; that the test on `(x, u, v)` runs in
polynomial time is not, and `u` is a list of `m` words of length `m` (`m^2` bits), while `v` is
one word of length `m` (filling it up to `m^2` ignored bits is not formalised).
-/

namespace Arche.Lessons.Complexity.SipserLautemann

open Finset Classical Arche.Lessons.Complexity.Amplify

/-- `v ⊕ u`. -/
def xorv {m : ℕ} (v u : Fin m → Bool) : Fin m → Bool := fun j => xor (v j) (u j)

lemma xorv_xorv {m : ℕ} (v u : Fin m → Bool) : xorv (xorv v u) u = v := by
  funext j; simp [xorv]

/-- For fixed `u`, there are `|W|` words `v` with `v ⊕ u ∈ W`. -/
lemma card_shift {m : ℕ} (W : Finset (Fin m → Bool)) (u : Fin m → Bool) :
    (univ.filter (fun v => xorv v u ∈ W)).card = W.card :=
  card_bij' (fun v _ => xorv v u) (fun w _ => xorv w u) (by simp) (by simp [xorv_xorv])
    (by simp [xorv_xorv]) (by simp [xorv_xorv])

/-- Step 2. If fewer than `2^m/(2m)` words lie outside `W`, there are `u_1, …, u_m` such that
for every `v` some `v ⊕ u_i` is in `W`. Counted: for a fixed `v`, the `u` with no
`v ⊕ u_i ∈ W` are `|V \ W|^m`; over all `2^m` words `v` these are fewer than all `(2^m)^m`
choices of `u`. -/
lemma large (m : ℕ) (hm : 1 ≤ m) (W : Finset (Fin m → Bool))
    (hW : 2 * m * Wᶜ.card < 2 ^ m) :
    ∃ u : Fin m → (Fin m → Bool), ∀ v, ∃ i, xorv v (u i) ∈ W := by
  let bad : Finset (Fin m → (Fin m → Bool)) :=
    univ.biUnion (fun v => univ.filter (fun u => ∀ i, xorv v (u i) ∉ W))
  have each : ∀ v : Fin m → Bool,
      (univ.filter (fun u : Fin m → (Fin m → Bool) => ∀ i, xorv v (u i) ∉ W)).card = Wᶜ.card ^ m := by
    intro v
    have : univ.filter (fun u : Fin m → (Fin m → Bool) => ∀ i, xorv v (u i) ∉ W) =
        Fintype.piFinset (fun _ => univ.filter (fun w => xorv w v ∈ Wᶜ)) := by
      ext u; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_compl]
      refine forall_congr' (fun i => ?_)
      rw [show xorv (u i) v = xorv v (u i) by funext j; simp [xorv, Bool.xor_comm]]
    rw [this, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, card_shift]
  have hbad : bad.card < (2 ^ m) ^ m := by
    calc bad.card ≤ ∑ v : Fin m → Bool, Wᶜ.card ^ m := by
          refine card_biUnion_le.trans (le_of_eq (sum_congr rfl (fun v _ => each v)))
      _ = 2 ^ m * Wᶜ.card ^ m := by simp
      _ ≤ 2 ^ m * Wᶜ.card ^ m * m ^ m := Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < m) m)
      _ = (2 * m * Wᶜ.card) ^ m := by ring
      _ < (2 ^ m) ^ m := Nat.pow_lt_pow_left hW (by omega)
  obtain ⟨u, -, hu⟩ : ∃ u ∈ (univ : Finset (Fin m → (Fin m → Bool))), u ∉ bad := by
    by_contra h; push Not at h
    have : (univ : Finset (Fin m → (Fin m → Bool))).card ≤ bad.card := card_le_card (fun u hu => h u hu)
    simp at this; omega
  refine ⟨u, fun v => ?_⟩
  by_contra h; push Not at h
  exact hu (mem_biUnion.2 ⟨v, mem_univ _, by simpa using h⟩)

/-- Step 3. If `W` has fewer than `2^m/(2m)` words, then for all `u_1, …, u_m` some `v` has no
`v ⊕ u_i` in `W`: for each `i` there are `|W|` words `v` with `v ⊕ u_i ∈ W`, together fewer
than `2^m`. -/
lemma small (m : ℕ) (W : Finset (Fin m → Bool)) (hW : 2 * m * W.card < 2 ^ m)
    (u : Fin m → (Fin m → Bool)) : ∃ v, ∀ i, xorv v (u i) ∉ W := by
  let hit := univ.biUnion (fun i => univ.filter (fun v => xorv v (u i) ∈ W))
  have : hit.card < 2 ^ m := by
    calc hit.card ≤ ∑ i : Fin m, W.card := by
          refine card_biUnion_le.trans (le_of_eq (sum_congr rfl (fun i _ => card_shift W (u i))))
      _ = m * W.card := by simp
      _ < 2 ^ m := by nlinarith
  obtain ⟨v, -, hv⟩ : ∃ v ∈ (univ : Finset (Fin m → Bool)), v ∉ hit := by
    by_contra h; push Not at h
    have : (univ : Finset (Fin m → Bool)).card ≤ hit.card := card_le_card (fun u hu => h u hu)
    simp at this; omega
  exact ⟨v, fun i hi => hv (mem_biUnion.2 ⟨i, mem_univ _, by simpa using hi⟩)⟩

/-- Steps 2 and 3 together: with an error below `1/(2m)`, `x ∈ L` exactly if some `u` has a
shift `v ⊕ u_i` in `W_x` for every `v`. -/
lemma sigma2 (L : Word → Prop) (R : Word → Word → Prop) (m : ℕ) (x : Word) (hm : 2 ≤ m)
    (herr : err L R m x < 1 / (2 * m)) :
    L x ↔ ∃ u : Fin m → (Fin m → Bool), ∀ v : Fin m → Bool, ∃ i, R x (List.ofFn (xorv v (u i))) := by
  let W : Finset (Fin m → Bool) := univ.filter (fun w => R x (List.ofFn w))
  have hcount : 2 * m * (univ.filter (fun w : Fin m → Bool => ¬ (R x (List.ofFn w) ↔ L x))).card < 2 ^ m := by
    unfold err at herr
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at herr
    exact_mod_cast (by linarith : (2 * m * (univ.filter (fun w : Fin m → Bool => ¬ (R x (List.ofFn w) ↔ L x))).card : ℝ) < 2 ^ m)
  constructor
  · intro hL
    have : Wᶜ = univ.filter (fun w : Fin m → Bool => ¬ (R x (List.ofFn w) ↔ L x)) := by
      ext w; simp [W, hL]
    obtain ⟨u, hu⟩ := large m (by omega) W (this ▸ hcount)
    exact ⟨u, fun v => by obtain ⟨i, hi⟩ := hu v; exact ⟨i, by simpa [W] using hi⟩⟩
  · rintro ⟨u, hu⟩
    by_contra hL
    have : W = univ.filter (fun w : Fin m → Bool => ¬ (R x (List.ofFn w) ↔ L x)) := by
      ext w; simp [W, hL]
    obtain ⟨v, hv⟩ := small m W (this ▸ hcount) u
    obtain ⟨i, hi⟩ := hu v
    exact hv i (by simpa [W] using hi)

/-- logic.complexity.sipser-lautemann.proof. For `L ∈ BPP` there are a problem `R'` and a
polynomial `p'` (step 1, by amplification) such that, with `m = p'(|x|) ≥ 2`,
`x ∈ L ⟺ ∃ u ∀ v ∃ i, (x, v ⊕ u_i) ∈ R'` (the form of `Σ₂`) and
`x ∉ L ⟺ ∃ u ∀ v ∃ i, (x, v ⊕ u_i) ∉ R'` (so the complement is in `Σ₂`, and `L ∈ Π₂`). -/
theorem certificate (L : Word → Prop) (R : Word → Word → Prop) (p : Polynomial ℕ)
    (h : IsBPP L R p) :
    ∃ (R' : Word → Word → Prop) (p' : Polynomial ℕ), IsBPP L R' p' ∧ ∀ x : Word,
      2 ≤ p'.eval x.length ∧
      (L x ↔ ∃ u : Fin (p'.eval x.length) → (Fin (p'.eval x.length) → Bool),
        ∀ v : Fin (p'.eval x.length) → Bool, ∃ i, R' x (List.ofFn (xorv v (u i)))) ∧
      (¬ L x ↔ ∃ u : Fin (p'.eval x.length) → (Fin (p'.eval x.length) → Bool),
        ∀ v : Fin (p'.eval x.length) → Bool, ∃ i, ¬ R' x (List.ofFn (xorv v (u i)))) := by
  -- Step 1.
  obtain ⟨R', p', hb, hp⟩ := ((Arche.Lessons.Complexity.Amplify.certificate L R p h).2.2)
  refine ⟨R', p', hb, fun x => ⟨(hp x).1, ?_, ?_⟩⟩
  · -- Steps 2–4.
    exact sigma2 L R' _ x (hp x).1 (hp x).2
  · -- The complement, with the opposite answers, has the same error.
    have e : err (fun y => ¬ L y) (fun y w => ¬ R' y w) (p'.eval x.length) x =
        err L R' (p'.eval x.length) x := by
      unfold err; congr 3; ext w; simp only [mem_filter, mem_univ, true_and]; tauto
    exact sigma2 (fun y => ¬ L y) (fun y w => ¬ R' y w) _ x (hp x).1 (e ▸ (hp x).2)

end Arche.Lessons.Complexity.SipserLautemann
