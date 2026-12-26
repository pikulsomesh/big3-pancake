import Order3.Mixed
import Mathlib.Combinatorics.SimpleGraph.Cayley

/-! What is left, for every order of `ac`: a component whose sites are all of one kind. -/

set_option linter.unusedSectionVars false

namespace Order3

open HexMap

universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]

/-- Either there is a Hamilton cycle, or some component `K` off the closed walk has the site `ψ d`,
with `d = 1` or `d = b`, has no site of the other kind, and has the size the parity formula asks
for. -/
theorem Trio.hamilton_or_pure (T : Trio G) :
    (∃ g, ∃ w : (SimpleGraph.mulCayley ({T.a, T.b, T.c} : Set G)).Walk g g,
      w.IsHamiltonianCycle) ∨
    ∃ (K : Finset G) (d : G), Comp T.zig K ∧ (d = 1 ∨ d = T.b) ∧ T.zig.ψ d ∈ K ∧
      (∀ i : ℤ, T.t ^ i * T.zig.ψ (d * T.b) ∉ K) ∧
      (K.card + 3 * (T.zig.sites K).card) % 12 = 6 := by
  by_cases h : ∃ J, Tree T.zig J
  · left
    obtain ⟨J, hJ⟩ := h
    have hadj : ∀ s ∈ ({T.a, T.b, T.c} : Set G), ∀ g,
        (SimpleGraph.mulCayley ({T.a, T.b, T.c} : Set G)).Adj g (g * s) := by
      intro s hs g
      refine (SimpleGraph.mulCayley_adj' _ _ _).2 ⟨fun h => ?_, s, hs, Or.inl rfl⟩
      have h1 : s = 1 := by simpa using h.symm
      have h2 : T.χ s = -1 := by
        rcases hs with rfl | rfl | rfl
        exacts [T.xa, T.xb, T.xc]
      rw [h1, map_one] at h2
      exact absurd h2 (by decide)
    refine T.zig.hamilton_of_tree hJ _ (fun g => hadj T.b (by simp) g) fun g => ?_
    rcases T.x1 g with h | h
    · rw [show T.zig.φ g = g * T.c from T.tau_b_e h]; exact hadj T.c (by simp) g
    · rw [show T.zig.φ g = g * T.a from T.tau_b_o h]; exact hadj T.a (by simp) g
  right
  obtain ⟨Q, C, -, hs, h6⟩ := T.zig.exists_comp T.cuts h
  have hc : ∀ i : ℤ, ((HexMap.tr (T.tl i) Q).card
      + 3 * (T.zig.sites (HexMap.tr (T.tl i) Q)).card) % 12 = 6 := by
    intro i
    have : T.zig.sites (HexMap.tr (T.tl i) Q) = HexMap.tr (T.tl i) (T.zig.sites Q) := by
      ext g
      have e : T.zig.α (T.t ^ (-i) * g) = T.t ^ (-i) * T.zig.α g := mul_assoc _ _ _
      simp only [Zig.sites, Finset.mem_filter, T.mem_trt, e, T.V_t]
    rw [this, card_tr, card_tr]; exact h6
  by_cases h1 : ∃ i : ℤ, T.t ^ i * T.zig.ψ 1 ∈ Q
  · obtain ⟨i, hi⟩ := h1
    refine ⟨HexMap.tr (T.tl (-i)) Q, 1, Comp'.tr C (-i), Or.inl rfl,
      by rw [T.mem_trt, neg_neg]; exact hi, fun j hj => ?_, hc _⟩
    rw [one_mul, T.mem_trt, T.ttL] at hj
    have := Comp'.mixed C hi hj
    omega
  · push Not at h1
    obtain ⟨g, hg⟩ := hs
    obtain ⟨hgQ, hga⟩ := Finset.mem_filter.1 hg
    rw [Zig.mem_V, not_not] at hga
    obtain ⟨i, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := T.site_kind (T.zig.mem_V.1 (C.sub hgQ)) hga
    · exact absurd hgQ (h1 i)
    refine ⟨HexMap.tr (T.tl (-i)) Q, T.b, Comp'.tr C (-i), Or.inr rfl,
      by rw [T.mem_trt, neg_neg]; exact hgQ, fun j hj => ?_, hc _⟩
    rw [T.b2, T.mem_trt, T.ttL] at hj
    exact h1 _ hj

end Order3
