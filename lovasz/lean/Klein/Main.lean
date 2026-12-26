import Klein.PathTree
import Zigzag.Glue

/-! The theorem: a Hamilton cycle of the Cayley graph from a Hamilton path of the line graph. -/

namespace Klein

universe u
variable {G : Type u} [Group G]

/-- The graph of lines: two left cosets of `⟨b, c⟩` are joined when an `a`-edge joins them. -/
def lineGraph (a b c : G) : SimpleGraph (G ⧸ Subgroup.closure ({b, c} : Set G)) :=
  SimpleGraph.fromRel fun p q => ∃ g : G, (g : G ⧸ Subgroup.closure ({b, c} : Set G)) = p ∧
    ((g * a : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) = q

namespace Setup
variable {a b c : G} {r : ℕ} (H : Setup a b c r)
include H

local notation "z" => (b * c) ^ r

lemma adj {p q : Line b c} (h : (lineGraph a b c).Adj p q) :
    ∃ g : G, (g : Line b c) = p ∧ ((g * a : G) : Line b c) = q := by
  obtain ⟨-, h | ⟨g, h1, h2⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
  · exact h
  · exact ⟨g * a, h2, by rwa [H.raa]⟩

lemma tree_of [DecidableEq (Line b c)] {n : ℕ} {σ τ : ℕ → ℕ} (N : NTree n σ τ) (v : ℕ → Line b c)
    (hinj : ∀ i < n, ∀ j < n, v i = v j → i = j) (hsurj : ∀ p, ∃ i < n, v i = p)
    (hadj : ∀ i < n - 1, (lineGraph a b c).Adj (v (σ i)) (v (τ i))) :
    ∃ g : ℕ → G, Tree a b c (Finset.range (n - 1)) g := by
  have h1 : ∀ i, ∃ g : G, i < n - 1 → (g : Line b c) = v (σ i) ∧ ((g * a : G) : Line b c) = v (τ i) := by
    intro i
    by_cases hi : i < n - 1
    · obtain ⟨g, hg⟩ := H.adj (hadj i hi); exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hi⟩
  choose g hg using h1
  have e : ∀ i ∈ Finset.range (n - 1), i < n - 1 := fun i hi => Finset.mem_range.1 hi
  have vv : ∀ i < n, ∀ j < n, v i = v j ↔ i = j := fun i hi j hj =>
    ⟨hinj i hi j hj, fun h => by rw [h]⟩
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj h
    have hi := e i hi
    have hj := e j hj
    rw [(hg i hi).1, (hg i hi).2, (hg j hj).1, (hg j hj).2, vv _ (N.lts i hi) _ (N.lts j hj),
      vv _ (N.ltt i hi) _ (N.ltt j hj), vv _ (N.lts i hi) _ (N.ltt j hj),
      vv _ (N.ltt i hi) _ (N.lts j hj)] at h
    exact N.simple i hi j hj h
  · intro δ h i hi
    refine N.acyclic δ (fun k hk => ?_) i (e i hi)
    refine (Finset.sum_congr rfl fun i hi => ?_).trans (h (v k))
    have hi := e i hi
    simp only [(hg i hi).1, (hg i hi).2, vv _ (N.lts i hi) k hk, vv _ (N.ltt i hi) k hk]
  · intro x h p
    obtain ⟨k, hk, rfl⟩ := hsurj p
    refine N.nonsing (fun k => x (v k)) (fun k hk => ?_) k hk
    show x (v k) = _
    rw [h (v k)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := e i hi
    simp only [(hg i hi).1, (hg i hi).2, vv _ (N.lts i hi) k hk, vv _ (N.ltt i hi) k hk]
  · intro x h
    have := N.conn (fun k => x (v k)) fun i hi => by
      have := h i (Finset.mem_range.2 hi)
      rwa [(hg i hi).1, (hg i hi).2] at this
    intro p q
    obtain ⟨k, hk, rfl⟩ := hsurj p
    obtain ⟨l, hl, rfl⟩ := hsurj q
    exact (this k hk).trans (this l hl).symm

/-- The 2-factor: all `c`-edges, the `a`-edges of switched octagons, the other `b`-edges. -/
def factor (H : Setup a b c r) (I : Finset ℕ) (g : ℕ → G) (hab : a ≠ 1) (hb : b ≠ 1) : SimpleGraph G where
  Adj u v := v = u * c ∨ (Tog a b z I g u ∧ v = u * a) ∨ (¬ Tog a b z I g u ∧ v = u * b)
  symm := ⟨by
    rintro u v (rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact Or.inl (H.rcc u).symm
    · exact Or.inr (Or.inl ⟨(H.tog_a u).2 h, (H.raa u).symm⟩)
    · exact Or.inr (Or.inr ⟨fun h' => h ((H.tog_b u).1 h'), (H.rbb u).symm⟩)⟩
  loopless := ⟨fun u h => by
    rcases h with h | ⟨-, h⟩ | ⟨-, h⟩
    exacts [H.c1 (by simpa using h.symm), hab (by simpa using h.symm), hb (by simpa using h.symm)]⟩

open Classical in
theorem ham_of_tree [Fintype G] [DecidableEq (Line b c)] {I : Finset ℕ} {g : ℕ → G}
    (T : Tree a b c I g) (ha1 : a ≠ 1) (hb1 : b ≠ 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  classical
  have hac : a ≠ c := fun h => H.aD (h ▸ H.c_mem)
  have hbc : b ≠ c := fun h => by
    have h1 := H.ord
    rw [← h, H.bb, orderOf_one] at h1
    omega
  refine Zigzag.ham_of_factor (H.factor I g ha1 hb1) _ ?_ ?_ ?_
  · intro u v h
    have hne := h.ne
    rcases h with h | ⟨-, h⟩ | ⟨-, h⟩ <;> refine (SimpleGraph.mulCayley_adj' _ _ _).2 ⟨hne, ?_⟩
    exacts [⟨c, by simp, Or.inl h.symm⟩, ⟨a, by simp, Or.inl h.symm⟩, ⟨b, by simp, Or.inl h.symm⟩]
  · intro u
    by_cases hu : Tog a b z I g u
    · have : (H.factor I g ha1 hb1).neighborSet u = {u * c, u * a} := by
        ext v; simp [SimpleGraph.mem_neighborSet, factor, hu]
      rw [this, Set.ncard_pair fun h => hac (mul_left_cancel h).symm]
    · have : (H.factor I g ha1 hb1).neighborSet u = {u * c, u * b} := by
        ext v; simp [SimpleGraph.mem_neighborSet, factor, hu]
      rw [this, Set.ncard_pair fun h => hbc (mul_left_cancel h).symm]
  · intro v
    set F := H.factor I g ha1 hb1
    have step : ∀ u w, F.Adj u w → (if F.Reachable 1 w then (1 : ZMod 2) else 0) =
        if F.Reachable 1 u then 1 else 0 := by
      intro u w h
      have : F.Reachable 1 w ↔ F.Reachable 1 u :=
        ⟨fun h' => h'.trans h.symm.reachable, fun h' => h'.trans h.reachable⟩
      simp only [this]
    have := H.const T (fun u => if F.Reachable 1 u then (1 : ZMod 2) else 0)
      (fun u => step _ _ (Or.inl rfl)) (fun u hu => step _ _ (Or.inr (Or.inl ⟨hu, rfl⟩)))
      (fun u hu => step _ _ (Or.inr (Or.inr ⟨hu, rfl⟩))) 1 v
    by_contra hv
    simp [hv] at this

end Setup

open Classical in
/-- **Theorem.** Let `a, b, c` be involutions of a finite group with `b * c` of order `2 * r`,
`a * b * a = (b * c) ^ r` and `a ∉ ⟨b, c⟩`. Suppose the graph of the cosets of `⟨b, c⟩` has a
Hamilton path, and either the number of cosets is not `2` mod `3`, or every coset has at least
three neighbours. Then the Cayley graph for `a, b, c` has a Hamilton cycle. -/
theorem hamilton [Fintype G] (a b c : G) (r : ℕ) (ha : orderOf a = 2) (hb : orderOf b = 2)
    (hc : orderOf c = 2) (hr : orderOf (b * c) = 2 * r) (hz : a * b * a = (b * c) ^ r)
    (haD : a ∉ Subgroup.closure ({b, c} : Set G))
    (p q : G ⧸ Subgroup.closure ({b, c} : Set G)) (w : (lineGraph a b c).Walk p q)
    (hw : w.IsHamiltonian)
    (h : Nat.card (G ⧸ Subgroup.closure ({b, c} : Set G)) % 3 ≠ 2 ∨
      ∀ p, 3 ≤ ((lineGraph a b c).neighborSet p).ncard) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have sq : ∀ x : G, orderOf x = 2 → x * x = 1 ∧ x ≠ 1 := fun x hx =>
    ⟨by rw [← pow_two, ← hx, pow_orderOf_eq_one], fun h1 => by rw [h1, orderOf_one] at hx; omega⟩
  have H : Setup a b c r := ⟨(sq a ha).1, (sq b hb).1, (sq c hc).1, (sq c hc).2, by
    have := orderOf_pos (b * c); omega, hr, hz, haD⟩
  have hlen := hw.length_eq
  have hpos : 0 < Fintype.card (Line b c) := Fintype.card_pos_iff.2 ⟨p⟩
  rw [Nat.card_eq_fintype_card] at h
  set n := Fintype.card (Line b c) with hn
  set v : ℕ → Line b c := w.getVert with hv
  have hinj : ∀ i < n, ∀ j < n, v i = v j → i = j := fun i hi j hj hij =>
    hw.isPath.getVert_injOn (show i ≤ w.length by omega) (show j ≤ w.length by omega) hij
  have hsurj : ∀ p, ∃ i < n, v i = p := by
    intro p
    obtain ⟨i, h1, h2⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 (hw.mem_support p)
    exact ⟨i, by omega, h1⟩
  have hadj : ∀ i < n - 1, (lineGraph a b c).Adj (v i) (v (i + 1)) := fun i hi =>
    w.adj_getVert_succ (by omega)
  have fin : ∀ σ τ, NTree n σ τ → (∀ i < n - 1, (lineGraph a b c).Adj (v (σ i)) (v (τ i))) →
      ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
    intro σ τ N hN
    obtain ⟨g, T⟩ := H.tree_of N v hinj hsurj hN
    exact H.ham_of_tree T (sq a ha).2 (sq b hb).2
  by_cases hmod : n % 3 = 2
  · have hd := h.resolve_left (not_not.2 hmod)
    have h5 : 5 ≤ n := by
      have h1 := hd p
      have h2 : ((lineGraph a b c).neighborSet p).ncard ≤ n := by
        rw [hn, ← Nat.card_eq_fintype_card]; exact Set.ncard_le_card _
      omega
    have h3 : (({v 1, v 3} : Set (Line b c))).ncard < ((lineGraph a b c).neighborSet (v 2)).ncard :=
      lt_of_le_of_lt ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])) (hd (v 2))
    obtain ⟨x, hx, hx'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard h3
    obtain ⟨j, hj, rfl⟩ := hsurj x
    have j1 : j ≠ 1 := fun h => hx' (by simp [h])
    have j3 : j ≠ 3 := fun h => hx' (by simp [h])
    have j2 : j ≠ 2 := fun h => by rw [h] at hx; exact (lineGraph a b c).loopless.irrefl _ hx
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · refine fin _ _ (ntree_first n hmod h5) fun i hi => ?_
      by_cases h0 : i = 0
      · simp only [h0, ite_true]; exact ((lineGraph a b c).mem_neighborSet _ _).1 hx |>.symm
      · simp only [h0, ite_false]; exact hadj i hi
    · refine fin _ _ (ntree_later n j hmod (by omega) hj) fun i hi => ?_
      by_cases h0 : i = 3
      · simp only [h0, ite_true]; exact ((lineGraph a b c).mem_neighborSet _ _).1 hx
      · simp only [h0, ite_false]; exact hadj i hi
  · exact fin _ _ (ntree_path n hmod) hadj

end Klein
#print axioms Klein.hamilton
