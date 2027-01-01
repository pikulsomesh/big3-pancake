import Shifts.Parts
import Shifts.Ratio
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.GroupTheory.Perm.List

/-!
# Small character ratios give Hamilton cycles

One published theorem is an explicit hypothesis, `PublishedExpanderConnected`: graphs that expand well
enough have a Hamilton path between any two vertices. `tour_of_ratio` shows that the graph made by a
set of group elements with small character ratios expands that well.
-/

open Finset Equiv

universe u

namespace Shifts

open Classical in
/-- The `C`-expanders of Draganić, Montgomery, Munhá Correia, Pokrovskiy and Sudakov (2024),
Definition 1.2, for a graph with `n` vertices: a set of fewer than `n / 2C` vertices has at least `C`
times as many neighbours outside it, and there is an edge between any two disjoint sets of at least
`n / 2C` vertices. -/
def IsExpander (C : ℝ) {W : Type*} [Fintype W] (Γ : SimpleGraph W) : Prop :=
  (∀ A : Finset W, (A.card : ℝ) < Fintype.card W / (2 * C) →
    C * A.card ≤ (univ.filter fun v => v ∉ A ∧ ∃ u ∈ A, Γ.Adj u v).card) ∧
  ∀ A B : Finset W, Disjoint A B → (Fintype.card W : ℝ) / (2 * C) ≤ A.card →
    (Fintype.card W : ℝ) / (2 * C) ≤ B.card → ∃ u ∈ A, ∃ v ∈ B, Γ.Adj u v

/-- **Published** (Draganić, Montgomery, Munhá Correia, Pokrovskiy and Sudakov, *Hamiltonicity of
expanders: optimal bounds and applications*, 2024, Theorem 7.1): for every sufficiently large `C`, every
`C`-expander has a Hamilton path between any two different vertices. Not proved here. -/
def PublishedExpanderConnected : Prop :=
  ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C → ∀ (W : Type) [Fintype W] [DecidableEq W] (Γ : SimpleGraph W),
    IsExpander C Γ → ∀ u v : W, u ≠ v → ∃ p : Γ.Walk u v, p.IsHamiltonian

/-- A Hamilton path from `u` to `v` gives a cyclic order in which `u` follows `v` and all other steps
are edges. -/
lemma perm_of_path {W : Type*} [Fintype W] [DecidableEq W] {Γ : SimpleGraph W} {u v : W} (huv : u ≠ v)
    {p : Γ.Walk u v} (hp : p.IsHamiltonian) :
    ∃ σ : Perm W, σ v = u ∧ (∀ x, x ≠ v → Γ.Adj x (σ x)) ∧ ∀ x y, σ.SameCycle x y := by
  let l := p.support
  have hnd : l.Nodup := hp.isPath.support_nodup
  have hall : ∀ x, x ∈ l := fun x => hp.mem_support x
  have hlen : 2 ≤ l.length := by
    by_contra h
    have h1 : l.length = 1 := by
      have : 0 < l.length := List.length_pos_of_mem (hall u)
      omega
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 h1
    have h2 := hall u
    have h3 := hall v
    rw [ha, List.mem_singleton] at h2 h3
    exact huv (h2.trans h3.symm)
  have hsame : ∀ x, l.formPerm.SameCycle (l[0]'(by omega)) x := by
    intro x
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hall x)
    refine ⟨i, ?_⟩
    rw [zpow_natCast, List.formPerm_pow_apply_getElem l hnd i 0 (by omega)]
    congr 1
    rw [zero_add, Nat.mod_eq_of_lt hi]
  refine ⟨l.formPerm, ?_, ?_, fun x y => (hsame x).symm.trans (hsame y)⟩
  · have hne : l ≠ [] := List.ne_nil_of_mem (hall u)
    have h1 : l.getLast hne = v := p.getLast_support
    have h2 : l.head hne = u := p.head_support
    obtain ⟨a, t, e⟩ := List.exists_cons_of_ne_nil hne
    have h3 : (a :: t).formPerm ((a :: t).getLast (List.cons_ne_nil a t)) = a :=
      List.formPerm_apply_getLast a t
    have h4 : l.formPerm (l.getLast hne) = l.head hne := by
      simp only [e] at h3 ⊢; exact h3
    rwa [h1, h2] at h4
  · intro x hxv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hall x)
    have hne : l ≠ [] := List.ne_nil_of_mem (hall u)
    have hi' : i + 1 < l.length := by
      by_contra h
      apply hxv
      have h1 : l.getLast hne = v := p.getLast_support
      rw [← h1, List.getLast_eq_getElem]
      congr 1; omega
    rw [List.formPerm_apply_lt_getElem l hnd i hi']
    exact p.isChain_adj_support.getElem i hi'

lemma arith_few {a b y n C : ℝ} (hC : 2 ≤ C) (hn : 0 < n) (hb : 0 ≤ b) (hsum : a + b + y = n)
    (hA : a * (2 * C) < n) (hB : b < C * a) (hk : 16 * C ^ 2 * (a * y) ≤ n * (n - y)) : False := by
  have hC0 : 0 < C := by linarith
  have ha : 0 < a := by
    by_contra h'
    nlinarith
  have h1 : 16 * C ^ 2 * (a * y) ≤ n * ((C + 1) * a) := by
    refine hk.trans (mul_le_mul_of_nonneg_left ?_ hn.le)
    linarith
  have h2 : 16 * C ^ 2 * y ≤ n * (C + 1) := by
    have : a * (16 * C ^ 2 * y) ≤ a * (n * (C + 1)) := by linarith
    exact le_of_mul_le_mul_left this ha
  have h3 : n - (C + 1) * a < y := by linarith
  have h4 : 2 * C * (n - (C + 1) * a) < 2 * C * y := mul_lt_mul_of_pos_left h3 (by positivity)
  have h5 : (C + 1) * (a * (2 * C)) < (C + 1) * n := mul_lt_mul_of_pos_left hA (by positivity)
  have h6 : (C - 1) * n < 2 * C * y := by linarith
  have h7 : 8 * C * ((C - 1) * n) < 8 * C * (2 * C * y) :=
    mul_lt_mul_of_pos_left h6 (by positivity)
  have h8 : 8 * C * ((C - 1) * n) < n * (C + 1) := by linarith
  nlinarith [mul_pos hn hC0, mul_nonneg (mul_pos hn hC0).le (sub_nonneg.2 hC)]

lemma arith_many {a b n C : ℝ} (hC : 2 ≤ C) (hn : 0 < n) (hA : n ≤ a * (2 * C))
    (hB : n ≤ b * (2 * C)) (hk : 16 * C ^ 2 * (a * b) ≤ n * (n - b)) : False := by
  have hC0 : 0 < C := by linarith
  have hb : 0 < b := by
    by_contra h'
    nlinarith
  have h1 : n * n ≤ (a * (2 * C)) * (b * (2 * C)) := mul_le_mul hA hB hn.le (hn.le.trans hA)
  nlinarith [mul_pos hn hb, mul_pos hn hn]

section ratio
variable {G : Type*} [Group G] {V : Type} [MulAction G V] {N : Subgroup G} {T : Finset G}

/-- The graph that the steps of `T` make on one orbit of `N`. -/
def stepGraph (T : Finset G) (N : Subgroup G) (x₀ : V) (hTi : ∀ s ∈ T, s⁻¹ ∈ T) :
    SimpleGraph (MulAction.orbit N x₀) where
  Adj u v := u ≠ v ∧ ∃ s ∈ T, s • (u : V) = v
  symm := ⟨by
    rintro u v ⟨h, s, hs, e⟩
    exact ⟨h.symm, s⁻¹, hTi s hs, by rw [← e, inv_smul_smul]⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

variable [Fintype V] [N.Normal]

open Classical in
/-- **Character ratios of at most `1 / 4C` make a `C`-expander.** -/
theorem isExpander_of_ratio (hTc : ∀ g : G, ∀ s ∈ T, g * s * g⁻¹ ∈ T) (hTi : ∀ s ∈ T, s⁻¹ ∈ T)
    (hT : T.Nonempty) (hTN : ∀ s ∈ T, s ∈ N) {C : ℝ} (hC : 2 ≤ C)
    (hr : ∀ s ∈ T, RatioBound N s (1 / (4 * C))) (x₀ : V) :
    IsExpander C (stepGraph T N x₀ hTi) := by
  let W := MulAction.orbit N x₀
  let ι : W ↪ V := Function.Embedding.subtype _
  let n : ℝ := Fintype.card W
  have hn : ((univ.filter fun y => y ∈ MulAction.orbit N x₀).card : ℝ) = n := by
    show _ = ((Fintype.card W : ℕ) : ℝ)
    rw [Fintype.card_subtype]
  have hnpos : 0 < n := by
    show (0 : ℝ) < ((Fintype.card W : ℕ) : ℝ)
    exact_mod_cast Fintype.card_pos_iff.2 ⟨(⟨x₀, MulAction.mem_orbit_self x₀⟩ : W)⟩
  have hC0 : 0 < C := by linarith
  have key : ∀ A B : Finset W, (∀ u ∈ A, ∀ v ∈ B, u ≠ v ∧ ¬ (stepGraph T N x₀ hTi).Adj u v) →
      16 * C ^ 2 * (A.card * B.card) ≤ n * (n - B.card) := by
    intro A B hno
    have h := card_mul_card_le (ε := 1 / (4 * C)) hTc hTi hT hTN hr hn (X := A.map ι) (Y := B.map ι)
      (fun x hx => by obtain ⟨u, -, rfl⟩ := mem_map.1 hx; exact u.2)
      (fun x hx => by obtain ⟨u, -, rfl⟩ := mem_map.1 hx; exact u.2)
      (fun x hx s hs hy => by
        obtain ⟨u, hu, rfl⟩ := mem_map.1 hx
        obtain ⟨v, hv, e⟩ := mem_map.1 hy
        exact (hno u hu v hv).2 ⟨(hno u hu v hv).1, s, hs, e.symm⟩)
    rw [card_map, card_map] at h
    have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ 16 * C ^ 2 by positivity)
    calc 16 * C ^ 2 * ((A.card : ℝ) * B.card) ≤ _ := h2
      _ = n * (n - B.card) := by field_simp; ring
  refine ⟨fun A hA => ?_, fun A B hd hA hB => ?_⟩
  · by_contra h
    push Not at h
    set B := univ.filter fun v => v ∉ A ∧ ∃ u ∈ A, (stepGraph T N x₀ hTi).Adj u v with hBdef
    let Y := univ.filter fun v => v ∉ A ∧ v ∉ B
    have hsum : (A.card : ℝ) + B.card + Y.card = n := by
      have h1 : A.card + B.card + Y.card = Fintype.card W := by
        rw [← card_union_of_disjoint, ← card_union_of_disjoint, ← card_univ]
        · congr 1; ext v; simp only [Y, mem_union, mem_filter, mem_univ, true_and, iff_true]; tauto
        · rw [disjoint_left]; intro v hv hv'
          have := (mem_filter.1 hv').2
          rcases mem_union.1 hv with h | h
          · exact this.1 h
          · exact this.2 h
        · rw [disjoint_left]; intro v hv hv'; exact (mem_filter.1 hv').2.1 hv
      show _ = ((Fintype.card W : ℕ) : ℝ)
      exact_mod_cast h1
    have hk := key A Y fun u hu v hv => by
      have h1 := (mem_filter.1 hv).2
      refine ⟨fun h => h1.1 (h ▸ hu), fun h => h1.2 ?_⟩
      exact mem_filter.2 ⟨mem_univ _, h1.1, u, hu, h⟩
    have hA' : (A.card : ℝ) * (2 * C) < n := (lt_div_iff₀ (by positivity)).1 hA
    exact arith_few hC hnpos (Nat.cast_nonneg _) hsum hA' (by convert h) hk
  · by_contra h
    push Not at h
    have hk := key A B fun u hu v hv =>
      ⟨fun e => disjoint_left.1 hd hu (e ▸ hv), h u hu v hv⟩
    have hA' : n ≤ (A.card : ℝ) * (2 * C) := (div_le_iff₀ (by positivity)).1 hA
    have hB' : n ≤ (B.card : ℝ) * (2 * C) := (div_le_iff₀ (by positivity)).1 hB
    exact arith_many hC hnpos hA' hB' hk

/-- With small character ratios `T` moves every point that `N` moves. -/
lemma exists_move_of_ratio (hTc : ∀ g : G, ∀ s ∈ T, g * s * g⁻¹ ∈ T) (hTi : ∀ s ∈ T, s⁻¹ ∈ T)
    (hT : T.Nonempty) (hTN : ∀ s ∈ T, s ∈ N) {C : ℝ} (hC : 2 ≤ C)
    (hr : ∀ s ∈ T, RatioBound N s (1 / (4 * C))) {x y : V} (hy : y ∈ MulAction.orbit N x)
    (hxy : y ≠ x) : ∃ r ∈ T, r • x ≠ x := by
  classical
  by_contra hc
  push Not at hc
  let O := univ.filter fun y => y ∈ MulAction.orbit N x
  have hxO : x ∈ O := mem_filter.2 ⟨mem_univ _, MulAction.mem_orbit_self x⟩
  have h := card_mul_card_le hTc hTi hT hTN hr (x₀ := x) rfl (X := {x}) (Y := O.erase x)
    (fun z hz => by rw [mem_singleton.1 hz]; exact MulAction.mem_orbit_self x)
    (fun z hz => (mem_filter.1 (mem_of_mem_erase hz)).2)
    (fun z hz s hs => by rw [mem_singleton.1 hz, hc s hs]; exact notMem_erase x O)
  have h2 : 2 ≤ O.card := by
    have : ({x, y} : Finset V) ⊆ O := by
      intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · exact hxO
      · rw [mem_singleton.1 hz]; exact mem_filter.2 ⟨mem_univ _, hy⟩
    calc 2 = ({x, y} : Finset V).card := (card_pair hxy.symm).symm
      _ ≤ _ := card_le_card this
  have h3 : ((O.erase x).card : ℝ) = O.card - 1 := by
    rw [card_erase_of_mem hxO, Nat.cast_sub (by omega), Nat.cast_one]
  have h4 : (2 : ℝ) ≤ O.card := by exact_mod_cast h2
  rw [card_singleton, h3] at h
  have h5 : (1 / (4 * C)) ^ 2 ≤ 1 / 64 := by
    rw [div_pow, one_pow]
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  change ((1 : ℕ) : ℝ) * (O.card - 1) ≤ (1 / (4 * C)) ^ 2 * O.card * (O.card - (O.card - 1)) at h
  rw [Nat.cast_one] at h
  nlinarith

end ratio

/-- **Small character ratios give tours.** There is an `ε > 0` with the following property. Let `T` be a
finite set of elements of a normal subgroup `N` of `G`, closed under conjugation by `G` and inverses,
and suppose that `|χ(s)| ≤ ε χ(1)` for every `s ∈ T` and every irreducible complex character `χ` of `G`
that is not trivial on `N`. Then, in every finite set with an action of `G`, every step from `x` to
`r • x ≠ x` with `r ∈ T` is on a tour of the orbit of `x` under `N`, with all steps in `T`. If `T` is
not empty, it moves every point that `N` moves. -/
theorem tour_of_ratio (hpub : PublishedExpanderConnected) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (G : Type u) [Group G] (V : Type) [Finite V] [MulAction G V] (N : Subgroup G)
      [N.Normal] (T : Finset G), (∀ g : G, ∀ s ∈ T, g * s * g⁻¹ ∈ T) → (∀ s ∈ T, s⁻¹ ∈ T) →
      (∀ s ∈ T, s ∈ N) → (∀ s ∈ T, RatioBound N s ε) → ∀ x : V,
      (∀ r ∈ T, r • x ≠ x →
        ∃ σ : Perm V, Tour (T : Set G) N (MulAction.orbit N x) σ ∧ σ x = r • x) ∧
      (T.Nonempty → ∀ y ∈ MulAction.orbit N x, y ≠ x → ∃ r ∈ T, r • x ≠ x) := by
  classical
  obtain ⟨C₀, h₀⟩ := hpub
  refine ⟨1 / (4 * max C₀ 2), by positivity, ?_⟩
  intro G _ V _ _ N _ T hTc hTi hTN hr x
  have : Fintype V := Fintype.ofFinite V
  refine ⟨fun r hrT hrx => ?_, fun hT y hy hyx =>
    exists_move_of_ratio hTc hTi hT hTN (le_max_right C₀ 2) hr hy hyx⟩
  have hexp := isExpander_of_ratio hTc hTi ⟨r, hrT⟩ hTN (le_max_right C₀ 2) hr x
  let v : MulAction.orbit N x := ⟨x, MulAction.mem_orbit_self x⟩
  let u : MulAction.orbit N x := ⟨r • x, ⟨⟨r, hTN r hrT⟩, rfl⟩⟩
  have huv : u ≠ v := fun h => hrx (congrArg Subtype.val h)
  obtain ⟨p, hp⟩ := h₀ _ (le_max_left C₀ 2) _ _ hexp u v huv
  obtain ⟨κ, k1, k2, k3⟩ := perm_of_path huv hp
  have hκ : Tour {x : N | (x : G) ∈ (T : Set G)} ⊤ (Set.univ : Set (MulAction.orbit N x)) κ := by
    refine ⟨fun y hy => absurd trivial hy, fun y _ => ?_, fun y _ z => ⟨fun _ => k3 y z, fun _ => trivial⟩⟩
    by_cases hy : y = v
    · subst hy
      exact ⟨⟨r, hTN r hrT⟩, hrT, trivial, by rw [k1]; rfl⟩
    · obtain ⟨-, s, hs, e⟩ := k2 y hy
      exact ⟨⟨s, hTN s hs⟩, hs, trivial, Subtype.ext e.symm⟩
  refine ⟨_, hκ.ofSubtype, ?_⟩
  exact (Perm.ofSubtype_apply_coe κ v).trans (congrArg Subtype.val k1)

end Shifts
