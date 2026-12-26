import HardCase.TheoremJ
import ShortestLoop.LemmaR

/-! Lemma 3 of `lovasz/SHORT_RINGS.md`: the 2-factors of the Cayley graph correspond to the sets of
disjoint directed cycles of `Cay(G⁺; ab, ac)`. -/

namespace ShortRings

open TheoremD hiding Good Good.const Good.connected
open ShortestLoop Equiv

universe u
variable {G : Type u} [Group G] {a b c : G}

/-! ### The statement -/

/-- The Cayley graph of `a, b, c`. -/
abbrev cay (a b c : G) : SimpleGraph G := SimpleGraph.mulCayley ({a, b, c} : Set G)

/-- A 2-factor of the Cayley graph: a spanning subgraph in which every vertex has two neighbours. -/
structure TwoFactor (a b c : G) (F : SimpleGraph G) : Prop where
  le : F ≤ cay a b c
  two : ∀ g, (F.neighborSet g).ncard = 2

/-- The edges of a set of disjoint directed cycles of `Cay(G⁺; ab, ac)`, seen in the Cayley graph of
`a, b, c`: a step from `g` to `gax`, with `x` in `{b, c}`, runs along the edges `{g, ga}` and
`{ga, gax}`. -/
def loopEdges (a : G) (π : Perm G) : Set (Sym2 G) :=
  {e | ∃ g, π g ≠ g ∧ (e = s(g, g * a) ∨ e = s(g * a, π g))}

/-- Toggle a set of loops in the 2-factor of all `b`- and `c`-edges. -/
def toggled (a b c : G) (π : Perm G) : SimpleGraph G :=
  SimpleGraph.fromEdgeSet
    (symmDiff (SimpleGraph.mulCayley ({b, c} : Set G)).edgeSet (loopEdges a π))

/-! ### The proof -/

lemma invs {χ : G →* ℤˣ} (P : Odd3 a b c χ) : Invs a b c where
  a2 := P.a2
  b2 := P.b2
  c2 := P.c2
  a1 h := by have := P.xa; rw [h, map_one] at this; exact absurd this (by decide)
  b1 h := by have := P.xb; rw [h, map_one] at this; exact absurd this (by decide)
  c1 h := by have := P.xc; rw [h, map_one] at this; exact absurd this (by decide)
  ab := P.ab
  ac := P.ac
  bc := P.bc

section
variable (I : Invs a b c)
include I

lemma ss {s : G} (hs : s = a ∨ s = b ∨ s = c) (g : G) : g * s * s = g := by
  rw [mul_assoc, (I.sq hs).1, mul_one]

lemma cay_iff {g h : G} : (cay a b c).Adj g h ↔ ∃ s, (s = a ∨ s = b ∨ s = c) ∧ h = g * s := by
  rw [SimpleGraph.mulCayley_adj']
  constructor
  · rintro ⟨-, s, hs, h | h⟩
    · exact ⟨s, by simpa using hs, h.symm⟩
    · exact ⟨s, by simpa using hs, by rw [h, ss I (by simpa using hs)]⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨fun h => (I.sq hs).2 (by simpa using h.symm), s, by simpa using hs, Or.inl rfl⟩

lemma fac_iff {col : G → G} (hv : Valid a b c col) {s : G} (hs : s = a ∨ s = b ∨ s = c) (g : G) :
    (fac a b c col).Adj g (g * s) ↔ s ≠ col g := by
  refine ⟨fun h => ?_, I.adj hv hs g⟩
  obtain ⟨t, -, h1, h2, -⟩ := Invs.adj_iff h
  rwa [mul_left_cancel h1]

lemma fac_le (col : G → G) : fac a b c col ≤ cay a b c := fun g h hadj => by
  obtain ⟨s, hs, rfl, -⟩ := Invs.adj_iff hadj
  exact (cay_iff I).2 ⟨s, hs, rfl⟩

/-- Two subgraphs of the Cayley graph are equal if they have the same edges at each vertex. -/
lemma ext_cay {F F' : SimpleGraph G} (h : F ≤ cay a b c) (h' : F' ≤ cay a b c)
    (H : ∀ g s, (s = a ∨ s = b ∨ s = c) → (F.Adj g (g * s) ↔ F'.Adj g (g * s))) : F = F' := by
  ext u v
  constructor <;> intro huv
  · obtain ⟨s, hs, rfl⟩ := (cay_iff I).1 (h huv); exact (H u s hs).1 huv
  · obtain ⟨s, hs, rfl⟩ := (cay_iff I).1 (h' huv); exact (H u s hs).2 huv

lemma twoFactor_fac {col : G → G} (hv : Valid a b c col) : TwoFactor a b c (fac a b c col) where
  le := fac_le I col
  two g := by
    refine I.isCycles hv ?_
    by_cases h : a = col g
    · exact ⟨_, I.adj hv (s := b) (by simp) g (h ▸ I.ab.symm)⟩
    · exact ⟨_, I.adj hv (s := a) (by simp) g h⟩

/-- Every 2-factor leaves out one edge at each vertex. -/
lemma TwoFactor.exists_col {F : SimpleGraph G} (hF : TwoFactor a b c F) :
    ∃ col, Valid a b c col ∧ F = fac a b c col := by
  have hab := I.ab
  have hac := I.ac
  have hbc := I.bc
  have key : ∀ g, ∃ x, (x = a ∨ x = b ∨ x = c) ∧
      ∀ s, (s = a ∨ s = b ∨ s = c) → (F.Adj g (g * s) ↔ s ≠ x) := by
    intro g
    have hsub : ∀ x, F.Adj g x → ∃ s, (s = a ∨ s = b ∨ s = c) ∧ x = g * s := fun x hx =>
      (cay_iff I).1 (hF.le hx)
    obtain ⟨x, y, hxy, hn⟩ := Set.ncard_eq_two.1 (hF.two g)
    have hx : ∀ z, F.Adj g z ↔ z = x ∨ z = y := fun z => by
      rw [← SimpleGraph.mem_neighborSet, hn]; simp
    obtain ⟨s, hs, rfl⟩ := hsub x ((hx x).2 (Or.inl rfl))
    obtain ⟨t, ht, rfl⟩ := hsub y ((hx y).2 (Or.inr rfl))
    have hst : s ≠ t := fun h => hxy (by rw [h])
    have h3 : ∀ z, F.Adj g (g * z) ↔ z = s ∨ z = t := fun z => by rw [hx]; simp
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
    · exact absurd rfl hst
    · refine ⟨c, by simp, ?_⟩; rintro z (rfl | rfl | rfl) <;> simp [h3, *, Ne.symm]
    · refine ⟨b, by simp, ?_⟩; rintro z (rfl | rfl | rfl) <;> simp [h3, *, Ne.symm]
    · refine ⟨c, by simp, ?_⟩; rintro z (rfl | rfl | rfl) <;> simp [h3, *, Ne.symm]
    · exact absurd rfl hst
    · refine ⟨a, by simp, ?_⟩; rintro z (rfl | rfl | rfl) <;> simp [h3, *, Ne.symm]
    · refine ⟨b, by simp, ?_⟩; rintro z (rfl | rfl | rfl) <;> simp [h3, *, Ne.symm]
    · refine ⟨a, by simp, ?_⟩; rintro z (rfl | rfl | rfl) <;> simp [h3, *, Ne.symm]
    · exact absurd rfl hst
  choose col h1 h2 using key
  have hv : Valid a b c col := fun g => ⟨h1 g, by
    by_contra h
    have h3 := (h2 (g * col g) (col g) (h1 g)).2 (Ne.symm h)
    rw [ss I (h1 g)] at h3
    exact (h2 g (col g) (h1 g)).1 h3.symm rfl⟩
  exact ⟨col, hv, ext_cay I hF.le (fac_le I col) fun g s hs => by rw [h2 g s hs, fac_iff I hv hs]⟩

end

section
variable {χ : G →* ℤˣ} (P : Odd3 a b c χ)
include P

omit P in
lemma odd_mul {s : G} (hs : χ s = -1) (g : G) : χ (g * s) = -χ g := by rw [map_mul, hs, mul_neg_one]

lemma chi {s : G} (hs : s = a ∨ s = b ∨ s = c) : χ s = -1 := by
  rcases hs with rfl | rfl | rfl
  exacts [P.xa, P.xb, P.xc]

omit P in
lemma ne_of_chi {g h : G} (h1 : χ g = 1) (h2 : χ h = -1) : g ≠ h := by
  rintro rfl; rw [h1] at h2; exact absurd h2 (by decide)

/-- The three edges at the odd vertex `ga`. -/
lemma toggled_adj {π : Perm G} (hπ : IsLoops a b c χ π) {g : G} (hg : χ g = 1) {s : G}
    (hs : s = a ∨ s = b ∨ s = c) :
    (toggled a b c π).Adj (g * a) (g * a * s) ↔ π g ≠ g * a * s := by
  have I := invs P
  have hga : χ (g * a) = -1 := by rw [odd_mul P.xa, hg]
  have hgs : χ (g * a * s) = 1 := by rw [odd_mul (chi P hs), hga, neg_neg]
  have hne : g * a ≠ g * a * s := (ne_of_chi hgs hga).symm
  have h1 : s(g * a, g * a * s) ∈ (SimpleGraph.mulCayley ({b, c} : Set G)).edgeSet ↔ s ≠ a := by
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.mulCayley_adj']
    constructor
    · rintro ⟨-, t, ht, h | h⟩ rfl
      · rw [mul_right_inj] at h
        subst h
        rcases ht with h | h
        exacts [P.ab h, P.ac h]
      · rw [ss I (by simp)] at h
        have h3 : t = s := (mul_left_cancel h).symm
        subst h3
        rcases ht with h | h
        exacts [P.ab h, P.ac h]
    · intro h
      exact ⟨hne, s, by simpa using hs.resolve_left h, Or.inl rfl⟩
  have h2 : s(g * a, g * a * s) ∈ loopEdges a π ↔
      (s = a ∧ π g ≠ g) ∨ (s ≠ a ∧ π g = g * a * s) := by
    constructor
    · rintro ⟨k, hk, h | h⟩
      · have hk1 := (hπ k hk).1
        have hka : χ (k * a) = -1 := by rw [odd_mul P.xa, hk1]
        rcases Sym2.eq_iff.1 h with ⟨h3, -⟩ | ⟨h3, h4⟩
        · exact absurd h3.symm (ne_of_chi hk1 hga)
        · have := mul_right_cancel h3
          subst this
          left
          refine ⟨?_, hk⟩
          have : g * a * s = g * a * a := by rw [h4, ss I (by simp)]
          exact mul_left_cancel this
      · have hk1 := (hπ k hk).1
        have hka : χ (k * a) = -1 := by rw [odd_mul P.xa, hk1]
        have hpk : χ (π k) = 1 := by
          rcases (hπ k hk).2 with h' | h' <;> rw [h', odd_mul (by first | exact P.xb | exact P.xc), hka, neg_neg]
        rcases Sym2.eq_iff.1 h with ⟨h3, h4⟩ | ⟨h3, -⟩
        · have := mul_right_cancel h3
          subst this
          by_cases hsa : s = a
          · exact Or.inl ⟨hsa, hk⟩
          · exact Or.inr ⟨hsa, h4.symm⟩
        · exact absurd h3.symm (ne_of_chi hpk hga)
    · rintro (⟨rfl, h⟩ | ⟨h, h'⟩)
      · exact ⟨g, h, Or.inl (by rw [ss I (by simp)]; exact Sym2.eq_swap)⟩
      · refine ⟨g, fun h3 => h ?_, Or.inr (by rw [h'])⟩
        rw [h3] at h'
        have : g * a * s = g * a * a := by rw [← h', ss I (by simp)]
        exact mul_left_cancel this
  rw [toggled, SimpleGraph.fromEdgeSet_adj, Set.mem_symmDiff, h1, h2]
  by_cases hsa : s = a
  · subst hsa
    rw [ss I (by simp)]
    simp only [ne_eq, not_true_eq_false, false_and, true_and, or_false, false_or, not_false_eq_true, and_true]
    exact ⟨fun h => h.1, fun h => ⟨h, by rw [ss I (by simp)] at hne; exact hne⟩⟩
  · simp only [hsa, false_and, ne_eq, not_false_eq_true, true_and, false_or, not_true_eq_false, and_false, or_false]
    exact ⟨fun h => h.1, fun h => ⟨h, hne⟩⟩

omit P in
lemma sym2_parity {a b c : G} {χ : G →* ℤˣ} (P : Odd3 a b c χ) (g : G) (hg : χ g = -1) :
    ∃ h, χ h = 1 ∧ g = h * a := ⟨g * a, by rw [odd_mul P.xa, hg, neg_neg], (ss (invs P) (by simp) g).symm⟩

lemma toggled_le {π : Perm G} (hπ : IsLoops a b c χ π) : toggled a b c π ≤ cay a b c := by
  have I := invs P
  intro u v h
  rw [toggled, SimpleGraph.fromEdgeSet_adj, Set.mem_symmDiff] at h
  rcases h.1 with ⟨h1, -⟩ | ⟨⟨k, hk, h1 | h1⟩, -⟩
  · refine (SimpleGraph.mulCayley_mono (by simp) : SimpleGraph.mulCayley ({b, c} : Set G) ≤ _) h1
  · have : (cay a b c).Adj k (k * a) := (cay_iff I).2 ⟨a, by simp, rfl⟩
    rwa [← SimpleGraph.mem_edgeSet, ← h1] at this
  · have : (cay a b c).Adj (k * a) (π k) := by
      rcases (hπ k hk).2 with h' | h' <;> rw [h']
      exacts [(cay_iff I).2 ⟨b, by simp, rfl⟩, (cay_iff I).2 ⟨c, by simp, rfl⟩]
    rwa [← SimpleGraph.mem_edgeSet, ← h1] at this

/-- Two subgraphs of the Cayley graph are equal if they have the same edges at the odd vertices. -/
lemma ext_odd {F F' : SimpleGraph G} (h : F ≤ cay a b c) (h' : F' ≤ cay a b c)
    (H : ∀ g s, χ g = 1 → (s = a ∨ s = b ∨ s = c) →
      (F.Adj (g * a) (g * a * s) ↔ F'.Adj (g * a) (g * a * s))) : F = F' := by
  have I := invs P
  have H' : ∀ g s, χ g = -1 → (s = a ∨ s = b ∨ s = c) → (F.Adj g (g * s) ↔ F'.Adj g (g * s)) := by
    intro g s hg hs
    obtain ⟨k, hk, rfl⟩ := sym2_parity P g hg
    exact H k s hk hs
  refine ext_cay I h h' fun g s hs => ?_
  rcases Int.units_eq_one_or (χ g) with hg | hg
  · have := H' (g * s) s (by rw [odd_mul (chi P hs), hg]) hs
    rw [ss I hs] at this
    rw [F.adj_comm, F'.adj_comm, this]
  · exact H' g s hg hs

/-- The relation between a set of loops and the matching that is left out. -/
def Match (a : G) (χ : G →* ℤˣ) (col : G → G) (π : Perm G) : Prop :=
  ∀ g, χ g = 1 → π g = g * a * col (g * a)

lemma toggled_eq_fac {col : G → G} {π : Perm G} (hv : Valid a b c col) (hπ : IsLoops a b c χ π)
    (h : Match a χ col π) : toggled a b c π = fac a b c col := by
  refine ext_odd P (toggled_le P hπ) (fac_le (invs P) col) fun g s hg hs => ?_
  rw [toggled_adj P hπ hg hs, fac_iff (invs P) hv hs, h g hg]
  simp [eq_comm]

/-- From a matching to loops. -/
lemma exists_perm [Finite G] {col : G → G} (hv : Valid a b c col) :
    ∃ π : Perm G, IsLoops a b c χ π ∧ Match a χ col π := by
  classical
  have I := invs P
  let f : G → G := fun g => if χ g = 1 then g * a * col (g * a) else g
  have f1 : ∀ g, χ g = 1 → f g = g * a * col (g * a) := fun g hg => if_pos hg
  have f2 : ∀ g, χ g ≠ 1 → f g = g := fun g hg => if_neg hg
  have f3 : ∀ g, χ g = 1 → χ (f g) = 1 := fun g hg => by
    rw [f1 g hg, odd_mul (chi P (hv _).1), odd_mul P.xa, hg]; rfl
  have hf : Function.Injective f := by
    intro g h hgh
    by_cases hg : χ g = 1 <;> by_cases hh : χ h = 1
    · rw [f1 g hg, f1 h hh] at hgh
      have e1 := (hv (g * a)).2
      have e2 := (hv (h * a)).2
      rw [hgh, e2] at e1
      rw [e1] at hgh
      exact mul_right_cancel (mul_right_cancel hgh)
    · exact absurd (hgh ▸ f3 g hg) (by rwa [f2 h hh])
    · exact absurd (hgh ▸ f3 h hh) (by rwa [f2 g hg])
    · rwa [f2 g hg, f2 h hh] at hgh
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), ?_, fun g hg => f1 g hg⟩
  intro g hg
  rw [Equiv.ofBijective_apply] at hg ⊢
  by_cases h : χ g = 1
  · refine ⟨h, ?_⟩
    rw [f1 g h] at hg ⊢
    rcases (hv (g * a)).1 with h' | h' | h'
    · rw [h', ss I (by simp)] at hg; exact absurd rfl hg
    · left; rw [h']
    · right; rw [h']
  · exact absurd (f2 g h) hg

/-- From loops to a matching. -/
lemma exists_col [Finite G] {π : Perm G} (hπ : IsLoops a b c χ π) :
    ∃ col, Valid a b c col ∧ Match a χ col π := by
  classical
  have I := invs P
  have hab := I.ab
  have hac := I.ac
  have hbc := I.bc
  have key : ∀ g, χ g = 1 → ∃ x, (x = a ∨ x = b ∨ x = c) ∧ π g = g * a * x := by
    intro g hg
    by_cases h : π g = g
    · exact ⟨a, by simp, by rw [h, ss I (by simp)]⟩
    · rcases (hπ g h).2 with h' | h'
      exacts [⟨b, by simp, h'⟩, ⟨c, by simp, h'⟩]
  choose! x h1 h2 using key
  have h3 : ∀ g, χ g = 1 → χ (π g) = 1 := fun g hg => by
    rw [h2 g hg, odd_mul (chi P (h1 g hg)), odd_mul P.xa, hg]; rfl
  have h4 : ∀ g, χ g = 1 → χ (π.symm g) = 1 := fun g hg => by
    by_cases h : π (π.symm g) = π.symm g
    · rw [← h, Equiv.apply_symm_apply, hg]
    · exact (hπ _ h).1
  let col : G → G := fun g => if χ g = 1 then x (π.symm g) else x (g * a)
  have c1 : ∀ g, χ g = 1 → col g = x (π.symm g) := fun g h => if_pos h
  have c2 : ∀ g, χ g = 1 → col (g * a) = x g := fun g h => by
    have : col (g * a) = x (g * a * a) := if_neg (by rw [odd_mul P.xa, h]; decide)
    rw [this, ss I (by simp)]
  have c3 : ∀ g, χ g = 1 → col (π g) = x g := fun g h => by rw [c1 _ (h3 g h), Equiv.symm_apply_apply]
  refine ⟨col, fun g => ?_, fun g hg => by rw [c2 g hg]; exact h2 g hg⟩
  rcases Int.units_eq_one_or (χ g) with hg | hg
  · obtain ⟨k, rfl⟩ := π.surjective g
    have hk : χ k = 1 := by have := h4 _ hg; rwa [Equiv.symm_apply_apply] at this
    rw [c3 k hk]
    refine ⟨h1 k hk, ?_⟩
    rw [h2 k hk, ss I (h1 k hk), c2 k hk]
  · obtain ⟨k, hk, rfl⟩ := sym2_parity P g hg
    rw [c2 k hk]
    refine ⟨h1 k hk, ?_⟩
    rw [← h2 k hk, c3 k hk]

/-- Toggling a set of disjoint loops gives a 2-factor. -/
theorem toggled_twoFactor [Finite G] {π : Perm G} (hπ : IsLoops a b c χ π) :
    TwoFactor a b c (toggled a b c π) := by
  obtain ⟨col, hv, h⟩ := exists_col P hπ
  rw [toggled_eq_fac P hv hπ h]
  exact twoFactor_fac (invs P) hv

/-- **Lemma 3** of `SHORT_RINGS.md`: each 2-factor of the Cayley graph comes from exactly one set of
disjoint directed cycles of `Cay(G⁺; ab, ac)`. With `toggled_twoFactor` this is a one-to-one
correspondence. -/
theorem lemma_3 [Finite G] {F : SimpleGraph G} (hF : TwoFactor a b c F) :
    ∃! π : Perm G, IsLoops a b c χ π ∧ toggled a b c π = F := by
  obtain ⟨col, hv, rfl⟩ := hF.exists_col (invs P)
  obtain ⟨π, hπ, h⟩ := exists_perm P hv
  refine ⟨π, ⟨hπ, toggled_eq_fac P hv hπ h⟩, fun π' ⟨hπ', h'⟩ => ?_⟩
  ext g
  rcases Int.units_eq_one_or (χ g) with hg | hg
  · rw [h g hg]
    by_contra h1
    have hc := (hv (g * a)).1
    have h2 := (toggled_adj P hπ' hg hc).2 h1
    rw [h', fac_iff (invs P) hv hc] at h2
    exact h2 rfl
  · have : ∀ σ : Perm G, IsLoops a b c χ σ → σ g = g := fun σ hσ => by
      by_contra h1
      exact ne_of_chi (hσ g h1).1 hg rfl
    rw [this _ hπ, this _ hπ']

omit P in
/-- A connected 2-factor is a Hamilton cycle. -/
lemma TwoFactor.hamiltonian [Fintype G] [DecidableEq G] (I : Invs a b c) {F : SimpleGraph G}
    (hF : TwoFactor a b c F) (hc : F.Connected) :
    ∃ g, ∃ w : (cay a b c).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨col, hv, rfl⟩ := hF.exists_col I
  exact I.hamiltonian hv fun g => hc.preconnected 1 g

omit P in
/-- The edges of a Hamilton cycle form a connected 2-factor. -/
lemma factor_of_hamiltonian [Fintype G] [DecidableEq G] {g : G} {w : (cay a b c).Walk g g}
    (hw : w.IsHamiltonianCycle) : ∃ F, TwoFactor a b c F ∧ F.Connected := by
  have hv : ∀ x, x ∈ w.toSubgraph.verts := fun x => by
    rw [SimpleGraph.Walk.mem_verts_toSubgraph]; exact hw.mem_support x
  refine ⟨w.toSubgraph.spanningCoe, ⟨w.toSubgraph.spanningCoe_le, fun x => ?_⟩, ?_⟩
  · exact hw.isCycle.ncard_neighborSet_toSubgraph_eq_two (hw.mem_support x)
  · have h := w.toSubgraph_connected
    have : Nonempty G := ⟨g⟩
    refine ⟨fun x y => ?_⟩
    have h1 := h.coe.preconnected ⟨x, hv x⟩ ⟨y, hv y⟩
    exact h1.map (f := (⟨Subtype.val, fun h => h⟩ : w.toSubgraph.coe →g w.toSubgraph.spanningCoe))

/-- **Lemma 3**, last sentence: the graph has a Hamilton cycle exactly when toggling some set of
disjoint directed cycles leaves one cycle. -/
theorem lemma_3_hamiltonian [Fintype G] [DecidableEq G] :
    (∃ g, ∃ w : (cay a b c).Walk g g, w.IsHamiltonianCycle) ↔
      ∃ π : Perm G, IsLoops a b c χ π ∧ (toggled a b c π).Connected := by
  constructor
  · rintro ⟨g, w, hw⟩
    obtain ⟨F, hF, hc⟩ := factor_of_hamiltonian hw
    obtain ⟨π, ⟨h1, h2⟩, -⟩ := lemma_3 P hF
    exact ⟨π, h1, h2 ▸ hc⟩
  · rintro ⟨π, h1, h2⟩
    exact (toggled_twoFactor P h1).hamiltonian (invs P) h2

end

end ShortRings
