module

public import Mathlib

/-!
# Erdős Problem 902: Probabilistic Upper Bound on Schütte Tournaments

Complete Lean 4 / Mathlib proof of `Erdos902.erdos_902.variants.erdos_upper`:
for every `ε > 0` and all sufficiently large `n`,
$$f(n) \le (\log 2 + \varepsilon)\, n^2\, 2^n.$$

The proof uses Erdős's (1963) probabilistic method formalized purely via finite counting
over all tournaments on `Fin m` (encoded as orientations of unordered pairs `{i, j}` with
`i < j`):
1. For a fixed `n`-element subset `E` of `Fin m`, the probability that no `x ∉ E` dominates
   every vertex of `E` is `(1 - 2⁻ⁿ)^(m - n)`.
2. By a union bound over all `m.choose n` subsets `E` of size `n`, if
   `(m.choose n : ℝ) * (1 - 2⁻ⁿ)^(m - n) < 1`, then some tournament on `Fin m` has property `S_n`.
3. Taking `m = ⌊(log 2 + ε) * n² * 2ⁿ⌋₊` and applying `m.choose n ≤ m^n` and
   `1 - x ≤ exp (-x)`, the exponent is bounded above by
   `-ε n² + 2 n log n + n log (log 2 + ε) + (n + 1) 2⁻ⁿ`, which tends to `-∞` as `n → ∞`.
-/

@[expose] public section

namespace Digraph

/--
A **tournament** is a directed graph in which every pair of distinct vertices is connected
by exactly one directed edge.
-/
def IsTournament {V : Type*} (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

end Digraph

open Filter Asymptotics

namespace Erdos902

/-- `HasPropertyS G n` is Schütte's property $S_n$ [Er63c]: every set `E` of `n` vertices is
dominated by a vertex outside it, that is, some vertex `x ∉ E` has an edge to every vertex of
`E`. -/
def HasPropertyS {V : Type*} (G : Digraph V) (n : ℕ) : Prop :=
  ∀ E : Finset V, E.card = n → ∃ x ∉ E, ∀ e ∈ E, G.Adj x e

/-- $f(n)$: the least number of vertices of a tournament with property $S_n$.

A tournament with fewer than $n$ vertices has no set of $n$ vertices, so it has property $S_n$
vacuously; the condition `n ≤ m` excludes this case. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | n ≤ m ∧ ∃ G : Digraph (Fin m), G.IsTournament ∧ HasPropertyS G n}

section ProbabilisticProof

open scoped Classical

/-- The unordered pairs of distinct vertices in `Fin m`, represented canonically as
ordered pairs `(i, j)` with `i < j`. -/
private abbrev Edge (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}

/-- A tournament encoded as a Boolean orientation on each canonical edge `(i, j)` with `i < j`:
`true` means `i → j`, and `false` means `j → i`. -/
private abbrev Tour (m : ℕ) := Edge m → Bool

/-- Convert an edge orientation to a `Digraph (Fin m)`. -/
private def Tour.toDigraph {m : ℕ} (T : Tour m) : Digraph (Fin m) where
  Adj u v :=
    if h : u < v then T ⟨(u, v), h⟩ = true
    else if h' : v < u then T ⟨(v, u), h'⟩ = false
    else False

private lemma Tour.toDigraph_isTournament {m : ℕ} (T : Tour m) : T.toDigraph.IsTournament := by
  refine ⟨fun u hu => by simp [Tour.toDigraph] at hu, ?_⟩
  intro u v huv
  rcases lt_or_gt_of_ne huv with h | h
  · have hno : ¬ (v < u) := not_lt.mpr h.le
    cases hT : T ⟨(u, v), h⟩
    · simp [Tour.toDigraph, h, hno, hT]
    · simp [Tour.toDigraph, h, hno, hT]
  · have hno : ¬ (u < v) := not_lt.mpr h.le
    cases hT : T ⟨(v, u), h⟩
    · simp [Tour.toDigraph, h, hno, hT]
    · simp [Tour.toDigraph, h, hno, hT]

/-- The canonical edge between two distinct vertices `u ≠ v`. -/
private def mkEdge {m : ℕ} (u v : Fin m) (h : u ≠ v) : Edge m :=
  if hlt : u < v then ⟨(u, v), hlt⟩ else ⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩

/-- The required orientation value on `mkEdge x e h` for `x` to dominate `e`. -/
private def domBit {m : ℕ} (x e : Fin m) : Bool :=
  decide (x < e)

private lemma Tour.adj_iff_eq_domBit {m : ℕ} (T : Tour m) (x e : Fin m) (h : x ≠ e) :
    T.toDigraph.Adj x e ↔ T (mkEdge x e h) = domBit x e := by
  by_cases hlt : x < e
  · simp [Tour.toDigraph, mkEdge, domBit, hlt]
  · have hgt : e < x := lt_of_le_of_ne (not_lt.mp hlt) h.symm
    simp [Tour.toDigraph, mkEdge, domBit, hlt, hgt]

/-- For a subset `E : Finset (Fin m)`, the set of "cross edges" connecting a vertex in `Eᶜ`
to a vertex in `E`. -/
private def crossEdgeSet {m : ℕ} (E : Finset (Fin m)) : Finset (Edge m) :=
  Finset.univ.filter fun p => (p.1.1 ∈ E) ≠ (p.1.2 ∈ E)

/-- For a vertex `x ∉ E`, the orientation `f : E → Bool` describing whether `x → e` for each
`e ∈ E`, packaged as a function on `E`. -/
private def crossEquiv {m : ℕ} (E : Finset (Fin m)) :
    {p : Edge m // p ∈ crossEdgeSet E} ≃ ({x : Fin m // x ∉ E} × {e : Fin m // e ∈ E}) where
  toFun p :=
    if h1 : p.1.1.1 ∈ E then
      have h2 : p.1.1.2 ∉ E := fun h2 => (Finset.mem_filter.mp p.2).2 (by simp [h1, h2])
      (⟨p.1.1.2, h2⟩, ⟨p.1.1.1, h1⟩)
    else
      have h2 : p.1.1.2 ∈ E := by
        by_contra h2
        exact (Finset.mem_filter.mp p.2).2 (by simp [h1, h2])
      (⟨p.1.1.1, h1⟩, ⟨p.1.1.2, h2⟩)
  invFun xe :=
    have hne : xe.1.1 ≠ xe.2.1 := fun h => xe.1.2 (h ▸ xe.2.2)
    ⟨mkEdge xe.1.1 xe.2.1 hne, by
      rw [crossEdgeSet, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases hlt : xe.1.1 < xe.2.1
      · simp [mkEdge, hlt, xe.1.2, xe.2.2]
      · simp [mkEdge, hlt, xe.1.2, xe.2.2]⟩
  left_inv p := by
    apply Subtype.ext
    by_cases h1 : p.1.1.1 ∈ E
    · have h2 : p.1.1.2 ∉ E := fun h2 => (Finset.mem_filter.mp p.2).2 (by simp [h1, h2])
      have hno : ¬ (p.1.1.2 < p.1.1.1) := not_lt.mpr p.1.2.le
      simp [h1, mkEdge, hno]
    · have hlt : p.1.1.1 < p.1.1.2 := p.1.2
      simp [h1, mkEdge, hlt]
  right_inv xe := by
    by_cases hlt : xe.1.1 < xe.2.1
    · simp [mkEdge, hlt, xe.1.2]
    · simp [mkEdge, hlt, xe.2.2]

/-- Number of tournaments on `Fin m` for which no vertex outside `E` dominates all of `E`. -/
private lemma card_bad_tournaments {m : ℕ} (E : Finset (Fin m)) :
    (Finset.univ.filter fun T : Tour m =>
      ¬ ∃ x ∉ E, ∀ e ∈ E, T.toDigraph.Adj x e).card =
    2 ^ (Fintype.card {p : Edge m // p ∉ crossEdgeSet E}) *
      (2 ^ E.card - 1) ^ (m - E.card) := by
  let S := crossEdgeSet E
  let Out := {p : Edge m // p ∉ S}
  let X := {x : Fin m // x ∉ E}
  let Y := {e : Fin m // e ∈ E}
  let F := (Out → Bool) × (X → Y → Bool)
  let eSplit : ({p : Edge m // p ∈ S} ⊕ {p : Edge m // p ∉ S}) ≃ Edge m :=
    Equiv.sumCompl (· ∈ S)
  let enc : Tour m ≃ F :=
    (Equiv.arrowCongr eSplit.symm (Equiv.refl Bool)).trans <|
      (Equiv.sumArrowEquivProdArrow _ _ Bool).trans <|
        (Equiv.prodComm _ _).trans <|
          Equiv.prodCongr (Equiv.refl _) <|
            (Equiv.arrowCongr (crossEquiv E) (Equiv.refl Bool)).trans <|
              Equiv.curry X Y Bool
  have hpred : ∀ T : Tour m,
      (¬ ∃ x ∉ E, ∀ e ∈ E, T.toDigraph.Adj x e) ↔
      ∀ x : X, ∃ e : Y, (enc T).2 x e ≠ domBit x.1 e.1 := by
    intro T
    have hval : ∀ (x : X) (e : Y),
        (enc T).2 x e = T (mkEdge x.1 e.1 (fun h => x.2 (h ▸ e.2))) := by
      intro x e
      rfl
    constructor
    · intro h ⟨x, hx⟩
      push Not at h
      obtain ⟨e, he, hna⟩ := h x hx
      refine ⟨⟨e, he⟩, ?_⟩
      have hne : x ≠ e := fun h' => hx (h' ▸ he)
      rw [Tour.adj_iff_eq_domBit T x e hne] at hna
      rw [hval]
      exact hna
    · intro h ⟨x, hx, hall⟩
      obtain ⟨⟨e, he⟩, hne_bit⟩ := h ⟨x, hx⟩
      have hne : x ≠ e := fun h' => hx (h' ▸ he)
      have hbit := (Tour.adj_iff_eq_domBit T x e hne).mp (hall e he)
      rw [hval] at hne_bit
      exact hne_bit hbit
  have hcard_eq :
      (Finset.univ.filter fun T : Tour m =>
        ¬ ∃ x ∉ E, ∀ e ∈ E, T.toDigraph.Adj x e).card =
      (Finset.univ.filter fun fg : F =>
        ∀ x : X, ∃ e : Y, fg.2 x e ≠ domBit x.1 e.1).card := by
    refine Finset.card_bij (fun T _ => enc T) ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      exact (hpred T).mp hT
    · intro T₁ _ T₂ _ h; exact enc.injective h
    · intro fg hfg
      refine ⟨enc.symm fg, ?_, enc.apply_symm_apply fg⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfg ⊢
      exact (hpred (enc.symm fg)).mpr (by simpa using hfg)
  rw [hcard_eq]
  have hprod :
      (Finset.univ.filter fun fg : F =>
        ∀ x : X, ∃ e : Y, fg.2 x e ≠ domBit x.1 e.1) =
      (Finset.univ : Finset (Out → Bool)) ×ˢ
        (Finset.univ.filter fun g : X → Y → Bool =>
          ∀ x : X, ∃ e : Y, g x e ≠ domBit x.1 e.1) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.mem_product]
    simp
  rw [hprod, Finset.card_product]
  have hcard_out : (Finset.univ : Finset (Out → Bool)).card = 2 ^ Fintype.card Out := by
    simp
  rw [hcard_out]
  congr 1
  let bad_for (x : X) : Finset (Y → Bool) :=
    Finset.univ.erase (fun e : Y => domBit x.1 e.1)
  have hpi :
      (Finset.univ.filter fun g : X → Y → Bool =>
        ∀ x : X, ∃ e : Y, g x e ≠ domBit x.1 e.1) =
      Fintype.piFinset bad_for := by
    ext g
    simp [bad_for, Fintype.mem_piFinset, funext_iff]
  rw [hpi, Fintype.card_piFinset]
  have hcard_bad : ∀ x : X, (bad_for x).card = 2 ^ E.card - 1 := by
    intro x
    simp [bad_for, Finset.card_erase_of_mem, Y]
  simp only [hcard_bad, Finset.prod_const, Finset.card_univ]
  have hcard_X : Fintype.card X = m - E.card := by
    calc Fintype.card X
        = Fintype.card {x : Fin m // x ∈ (Eᶜ : Finset (Fin m))} :=
          Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp)
      _ = (Eᶜ : Finset (Fin m)).card := Fintype.card_coe _
      _ = m - E.card := by rw [Finset.card_compl, Fintype.card_fin]
  rw [hcard_X]

/-- For a fixed `E` of size `n`, the number of edges in `crossEdgeSet E` is `(m - n) * n`. -/
private lemma card_crossEdgeSet {m : ℕ} (E : Finset (Fin m)) :
    (crossEdgeSet E).card = (m - E.card) * E.card := by
  have h1 : (crossEdgeSet E).card = Fintype.card {p : Edge m // p ∈ crossEdgeSet E} := by
    simp [Fintype.card_coe]
  rw [h1, Fintype.card_congr (crossEquiv E), Fintype.card_prod]
  have hcard_X : Fintype.card {x : Fin m // x ∉ E} = m - E.card := by
    calc Fintype.card {x : Fin m // x ∉ E}
        = Fintype.card {x : Fin m // x ∈ (Eᶜ : Finset (Fin m))} :=
          Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp)
      _ = (Eᶜ : Finset (Fin m)).card := Fintype.card_coe _
      _ = m - E.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hcard_Y : Fintype.card {e : Fin m // e ∈ E} = E.card := Fintype.card_coe E
  rw [hcard_X, hcard_Y]

/-- Probabilistic existence criterion: if `C(m, n) * (1 - 2⁻ⁿ)^(m - n) < 1`, then there
exists a tournament on `Fin m` with property `S_n`, and hence `f n ≤ m`. -/
private lemma f_le_of_union_bound {m n : ℕ} (hnm : n ≤ m)
    (hbound : (m.choose n : ℝ) * (1 - (2 : ℝ)⁻¹ ^ n) ^ (m - n) < 1) :
    f n ≤ m := by
  let tot : ℕ := Fintype.card (Tour m)
  have htot_eq : tot = 2 ^ Fintype.card (Edge m) := by
    simp [tot]
  have htot_pos : (0 : ℝ) < (tot : ℝ) := by
    rw [htot_eq]; positivity
  let subs := (Finset.univ : Finset (Fin m)).powersetCard n
  let bad (E : Finset (Fin m)) : Finset (Tour m) :=
    Finset.univ.filter fun T : Tour m => ¬ ∃ x ∉ E, ∀ e ∈ E, T.toDigraph.Adj x e
  have hbad_real : ∀ E ∈ subs,
      ((bad E).card : ℝ) = (tot : ℝ) * (1 - (2 : ℝ)⁻¹ ^ n) ^ (m - n) := by
    intro E hE
    have hcardE : E.card = n := (Finset.mem_powersetCard.mp hE).2
    rw [show (bad E).card = _ from card_bad_tournaments E, hcardE]
    have hsum : Fintype.card {p : Edge m // p ∉ crossEdgeSet E} + (crossEdgeSet E).card =
        Fintype.card (Edge m) := by
      rw [← Fintype.card_coe]
      have h := Fintype.card_sum (α := {p : Edge m // p ∈ crossEdgeSet E})
        (β := {p : Edge m // p ∉ crossEdgeSet E})
      rw [Fintype.card_congr (Equiv.sumCompl (· ∈ crossEdgeSet E))] at h
      omega
    have hcross : (crossEdgeSet E).card = (m - n) * n := by
      rw [card_crossEdgeSet, hcardE]
    have hsplit : Fintype.card (Edge m) =
        Fintype.card {p : Edge m // p ∉ crossEdgeSet E} + n * (m - n) := by
      rw [mul_comm n (m - n)]; omega
    rw [htot_eq, hsplit, pow_add]
    push_cast
    rw [mul_assoc]
    congr 1
    rw [pow_mul, ← mul_pow]
    congr 1
    rw [Nat.cast_sub (Nat.one_le_two_pow (n := n))]
    push_cast
    rw [inv_pow]
    field_simp
  have hunion_lt : (subs.biUnion bad).card < tot := by
    have hle : ((subs.biUnion bad).card : ℝ) ≤ ∑ E ∈ subs, ((bad E).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum_eq : ∑ E ∈ subs, ((bad E).card : ℝ) =
        (m.choose n : ℝ) * ((tot : ℝ) * (1 - (2 : ℝ)⁻¹ ^ n) ^ (m - n)) := by
      rw [Finset.sum_congr rfl hbad_real, Finset.sum_const, nsmul_eq_mul]
      congr 1
      simp [subs, Finset.card_powersetCard]
    have hlt : ((subs.biUnion bad).card : ℝ) < (tot : ℝ) := by
      calc ((subs.biUnion bad).card : ℝ)
          ≤ (m.choose n : ℝ) * ((tot : ℝ) * (1 - (2 : ℝ)⁻¹ ^ n) ^ (m - n)) := by linarith
        _ = (tot : ℝ) * ((m.choose n : ℝ) * (1 - (2 : ℝ)⁻¹ ^ n) ^ (m - n)) := by ring
        _ < (tot : ℝ) * 1 := mul_lt_mul_of_pos_left hbound htot_pos
        _ = (tot : ℝ) := mul_one _
    exact_mod_cast hlt
  have hne : (Finset.univ \ subs.biUnion bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have : Finset.univ ⊆ subs.biUnion bad := Finset.sdiff_eq_empty_iff_subset.mp he
    have hcard_le : tot ≤ (subs.biUnion bad).card := by
      simpa [tot] using Finset.card_le_card this
    omega
  obtain ⟨T, hT⟩ := hne
  have hT_not_bad : T ∉ subs.biUnion bad := (Finset.mem_sdiff.mp hT).2
  have hS : HasPropertyS T.toDigraph n := by
    intro E hE
    by_contra hno
    apply hT_not_bad
    refine Finset.mem_biUnion.mpr ⟨E, ?_, ?_⟩
    · simp [subs, Finset.mem_powersetCard, hE]
    · simp [bad]; push Not at hno; exact hno
  exact Nat.sInf_le ⟨hnm, T.toDigraph, T.toDigraph_isTournament, hS⟩

end ProbabilisticProof

/--
Erdős [Er63c] proved
$$2^{n+1}-1 \leq f(n) \ll n^22^n.$$

This is the upper bound, in the form proved in [Er63c, (2)]:
$\limsup_n f(n)2^{-n}n^{-2} \leq \log 2$.
-/
theorem erdos_902.variants.erdos_upper :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (Real.log 2 + ε) * n ^ 2 * 2 ^ n := by
  intro ε hε
  set c : ℝ := Real.log 2 + ε
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < c := add_pos hlog2_pos hε
  have hlog_div : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    exact (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
      |>.congr (fun n => by simp)
  have h_small_log : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / (n : ℝ) < ε / 4 := by
    exact hlog_div.eventually (gt_mem_nhds (by linarith))
  have h_large_n : ∀ᶠ n : ℕ in atTop, (max 2 ((|Real.log c| + 1) / (ε / 2)) : ℝ) ≤ (n : ℝ) := by
    exact tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have h_n_le_pow : ∀ᶠ n : ℕ in atTop, (n : ℝ) + 1 ≤ c * (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (2 / c) + 2)] with n hn
    have h1 : (2 / c : ℝ) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 / c) ≤ n))
    have h2 : (2 : ℝ) ≤ c * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 hc_pos.le
      field_simp at this
      linarith
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.one_le_two_pow (n := n)
    have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    calc (n : ℝ) + 1
        ≤ 2 * (n : ℝ) := by linarith
      _ ≤ (c * (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = c * (n : ℝ) ^ 2 := by ring
      _ ≤ c * (n : ℝ) ^ 2 * (2 : ℝ) ^ n := le_mul_of_one_le_right (by positivity) hpow
  filter_upwards [h_small_log, h_large_n, h_n_le_pow] with n hlog hlarge hnle
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := le_trans (le_max_left _ _) hlarge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnc_ge : (|Real.log c| + 1) / (ε / 2) ≤ (n : ℝ) := le_trans (le_max_right _ _) hlarge
  let target : ℝ := c * (n : ℝ) ^ 2 * (2 : ℝ) ^ n
  let m : ℕ := ⌊target⌋₊
  have htarget_nonneg : 0 ≤ target := by positivity
  have hm_le_target : (m : ℝ) ≤ target := Nat.floor_le htarget_nonneg
  have htarget_sub_lt : target - 1 < (m : ℝ) := Nat.sub_one_lt_floor target
  have hnm : n ≤ m := by
    have : (n : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith [show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast hnm]
  have hchoose_le : (m.choose n : ℝ) ≤ (m : ℝ) ^ n := by
    have : m.choose n ≤ m ^ n := by
      calc m.choose n ≤ m.descFactorial n := Nat.choose_le_descFactorial m n
        _ ≤ m ^ n := Nat.descFactorial_le_pow m n
    exact_mod_cast this
  have hprob_exp : (1 - (2 : ℝ)⁻¹ ^ n) ^ (m - n) ≤
      Real.exp (-((m - n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n) := by
    have hx_le : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ n := by
      rw [inv_pow]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.one_le_two_pow (n := n)
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ this)
    calc (1 - (2 : ℝ)⁻¹ ^ n) ^ (m - n)
        ≤ (Real.exp (-(2 : ℝ)⁻¹ ^ n)) ^ (m - n) := by
          gcongr
          linarith [Real.add_one_le_exp (-(2 : ℝ)⁻¹ ^ n)]
      _ = Real.exp (((m - n : ℕ) : ℝ) * (-(2 : ℝ)⁻¹ ^ n)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-((m - n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n) := by ring_nf
  have hexp_neg : (n : ℝ) * Real.log (m : ℝ) + (-((m - n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n) < 0 := by
    have hlogm : Real.log (m : ℝ) ≤ Real.log target := Real.log_le_log hm_pos hm_le_target
    have hlog_target : Real.log target = Real.log c + 2 * Real.log (n : ℝ) + (n : ℝ) * Real.log 2 := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      simp only [target, Real.log_mul (mul_pos hc_pos (pow_pos hn_pos 2)).ne' h2pos.ne',
        Real.log_mul hc_pos.ne' (pow_pos hn_pos 2).ne', Real.log_pow]
      ring
    have hm_sub : target - (n : ℝ) - 1 < ((m - n : ℕ) : ℝ) := by
      rw [Nat.cast_sub hnm]; linarith
    have h2inv_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
    have hterm2 : -((m - n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n <
        -(c * (n : ℝ) ^ 2) + ((n : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n := by
      have := mul_lt_mul_of_pos_right hm_sub h2inv_pos
      have hcancel : target * (2 : ℝ)⁻¹ ^ n = c * (n : ℝ) ^ 2 := by
        simp only [target, inv_pow]; field_simp
      linarith
    have hlog_bound : 2 * Real.log (n : ℝ) < ε / 2 * (n : ℝ) := by
      rw [div_lt_iff₀ hn_pos] at hlog
      linarith
    have hc_bound : Real.log c ≤ ε / 2 * (n : ℝ) - 1 := by
      have h1 : |Real.log c| + 1 ≤ ε / 2 * (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hnc_ge (by linarith : (0 : ℝ) ≤ ε / 2)
        field_simp at this
        linarith
      linarith [le_abs_self (Real.log c)]
    have hstep1 : (n : ℝ) * Real.log (m : ℝ) ≤
        (n : ℝ) * (Real.log c + 2 * Real.log (n : ℝ) + (n : ℝ) * Real.log 2) := by
      nlinarith
    have h_inner : Real.log c + 2 * Real.log (n : ℝ) < ε * (n : ℝ) - 1 := by linarith
    have h_main : (n : ℝ) * Real.log (m : ℝ) - c * (n : ℝ) ^ 2 < -(n : ℝ) := by
      simp only [c] at hstep1 ⊢
      nlinarith
    have h_tail : ((n : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n < (n : ℝ) := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h2ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
        have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by
          exact_mod_cast (by linarith : (1 : ℝ) ≤ (n : ℝ)))
        exact_mod_cast this
      have hlt : (n : ℝ) + 1 < (2 : ℝ) ^ n * (n : ℝ) := by nlinarith
      rw [inv_pow]
      have := mul_lt_mul_of_pos_right hlt (inv_pos.mpr h2pos)
      field_simp at this ⊢
      linarith
    linarith
  have hbound : (m.choose n : ℝ) * (1 - (2 : ℝ)⁻¹ ^ n) ^ (m - n) < 1 := by
    have hchoose_nonneg : (0 : ℝ) ≤ (m.choose n : ℝ) := by positivity
    have hpow_nonneg : (0 : ℝ) ≤ (1 - (2 : ℝ)⁻¹ ^ n) ^ (m - n) := by
      apply pow_nonneg
      rw [inv_pow]
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_two_pow (n := n)))
    calc (m.choose n : ℝ) * (1 - (2 : ℝ)⁻¹ ^ n) ^ (m - n)
        ≤ (m : ℝ) ^ n * Real.exp (-((m - n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n) :=
          mul_le_mul hchoose_le hprob_exp hpow_nonneg (by positivity)
      _ = Real.exp ((n : ℝ) * Real.log (m : ℝ)) *
            Real.exp (-((m - n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n) := by
          rw [Real.exp_nat_mul, Real.exp_log hm_pos]
      _ = Real.exp ((n : ℝ) * Real.log (m : ℝ) + (-((m - n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n)) := by
          rw [← Real.exp_add]
      _ < Real.exp 0 := Real.exp_lt_exp.mpr hexp_neg
      _ = 1 := Real.exp_zero
  have hf_le : f n ≤ m := f_le_of_union_bound hnm hbound
  exact (Nat.cast_le.mpr hf_le).trans hm_le_target

end Erdos902
