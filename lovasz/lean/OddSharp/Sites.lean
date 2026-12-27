import OverlapOrder3.Split2

/-! A small set of hexagons off the closed walk has at most as many sites as other leaving edges, since
each face at the walk visits it only once. So the size of the set is bounded by the number of its
edges to the rest. -/

set_option linter.unusedSectionVars false

namespace OddSharp

open HexMap Order3 Order3.Trio

universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {T : Trio G} {m : ℕ}

section
variable (B : Big T m)
include B

/-- The run of a face from the walk back to the walk. -/
lemma run {d : G} (hd : d ∈ T.zig.D) :
    (∀ n, 0 < n → n < 2 * orderOf (T.a * T.c) → T.zig.ψ^[n] d ∉ T.zig.D) ∧
    ∀ j, 1 ≤ j → j + 3 ≤ 2 * orderOf (T.a * T.c) → T.zig.ψ^[j] d ∈ T.zig.V := by
  obtain ⟨i, h | h⟩ := T.mem_D.1 hd
  · have D : T.Base 1 1 := Or.inl ⟨rfl, rfl⟩
    have e : d = T.t ^ i * 1 := by rw [h, mul_one]
    subst e
    exact ⟨fun n h0 h1 => ψ_notD B D h0 h1 i, fun j => arc_V B D i j⟩
  · have D : T.Base T.b (-1) := Or.inr ⟨rfl, rfl⟩
    subst h
    exact ⟨fun n h0 h1 => ψ_notD B D h0 h1 i, fun j => arc_V B D i j⟩

lemma run_inj {d d' : G} (hd : d ∈ T.zig.D) (hd' : d' ∈ T.zig.D) {n n' : ℕ}
    (hn : n < 2 * orderOf (T.a * T.c)) (hn' : n' < 2 * orderOf (T.a * T.c))
    (e : T.zig.ψ^[n] d = T.zig.ψ^[n'] d') : n = n' ∧ d = d' := by
  have inj : Function.Injective T.zig.ψ := fun x y h => by rw [← T.zig.φψ x, h, T.zig.φψ]
  have key : ∀ {d d' : G}, d ∈ T.zig.D → d' ∈ T.zig.D → ∀ {n n' : ℕ}, n ≤ n' →
      n' < 2 * orderOf (T.a * T.c) → T.zig.ψ^[n] d = T.zig.ψ^[n'] d' → n = n' ∧ d = d' := by
    intro d d' hd hd' n n' hle hn' e
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Function.iterate_add_apply] at e
    have e1 := inj.iterate n e
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨rfl, e1⟩
    · exact absurd (e1 ▸ hd) ((run B hd').1 k hk (by omega))
  rcases le_total n n' with h | h
  · exact key hd hd' h hn' e
  · obtain ⟨h1, h2⟩ := key hd' hd h hn e.symm
    exact ⟨h1.symm, h2.symm⟩

/-- **Few sites.** -/
theorem sites_le {A : Finset G} (hA : TC T.zig A) (hAV : A ⊆ T.zig.V)
    (hs : A.card + 2 < orderOf (T.a * T.c)) :
    (T.zig.sites A).card ≤ (cut T.zig T.zig.V A).card := by
  classical
  set o := orderOf (T.a * T.c) with ho
  have ex : ∀ g ∈ T.zig.sites A, ∃ (d : G) (j : ℕ), d ∈ T.zig.D ∧ g = T.zig.ψ d ∧ 1 ≤ j ∧ j + 4 ≤ 2 * o ∧
      T.zig.ψ^[j] d ∈ A ∧ T.zig.ψ^[j + 1] d ∉ A := by
    intro g hg
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hg
    rw [Zig.mem_V, not_not] at h2
    obtain ⟨d, hd, e⟩ := (T.zig.site_iff (T.zig.mem_V.1 (hAV h1))).1 h2
    by_contra hno
    push Not at hno
    have hall : ∀ j, 1 ≤ j → j + 3 ≤ 2 * o → T.zig.ψ^[j] d ∈ A := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => intro _; rw [Function.iterate_one, ← e]; exact h1
      | succ j hj ih => intro h3; exact hno d j hd e hj (by omega) (ih (by omega))
    have h3 : (Finset.range (o - 2)).card ≤ A.card := by
      refine Finset.card_le_card_of_injOn (fun j => T.zig.ψ^[2 * (j + 1)] d) (fun j hj => ?_) ?_
      · have := Finset.mem_range.1 (Finset.mem_coe.1 hj)
        exact hall _ (by omega) (by omega)
      · intro j hj j' hj' h
        have h4 := Finset.mem_range.1 (Finset.mem_coe.1 hj)
        have h5 := Finset.mem_range.1 (Finset.mem_coe.1 hj')
        have := (run_inj B hd hd (by omega) (by omega) h).1
        omega
    rw [Finset.card_range] at h3
    omega
  choose! d j h1 h2 h3 h4 h5 h6 using ex
  refine Finset.card_le_card_of_injOn (fun g => T.zig.τ (T.zig.τ (T.zig.ψ^[j g] (d g))))
    (fun g hg => ?_) fun g hg g' hg' e => ?_
  · have h4' := h4 g hg
    refine mem_cut.2 ⟨hA _ (hA _ (h5 g hg)), ?_, ?_⟩
    · have := (run B (h1 g hg)).2 (j g + 1) (by omega) (by omega)
      rwa [Function.iterate_succ_apply'] at this
    · have := h6 g hg
      rwa [Function.iterate_succ_apply'] at this
  · have ti : Function.Injective T.zig.τ := fun x y h => by rw [← T.zig.ttt x, h, T.zig.ttt]
    have h7 := h4 g hg
    have h8 := h4 g' hg'
    rw [h2 g hg, h2 g' hg', (run_inj B (h1 g hg) (h1 g' hg') (by omega) (by omega) (ti (ti e))).2]

/-- **A small set of hexagons off the walk** has at most `2e(4e + 2)` darts, where `e` is the number of
its edges to the rest off the walk. -/
theorem card_small {A : Finset G} (hA : TC T.zig A) (hAV : A ⊆ T.zig.V) {n : ℕ}
    (hn : A.card ≤ n) (hm : n + 2 < m) (he : 2 * (cut T.zig T.zig.V A).card < m) :
    A.card ≤ 2 * (cut T.zig T.zig.V A).card * (4 * (cut T.zig T.zig.V A).card + 2) := by
  classical
  have ho := le_ord B
  have h1 := sites_le B hA hAV (by omega)
  have h2 : (cut T.zig Finset.univ A).card ≤ 2 * (cut T.zig T.zig.V A).card := by
    have hsub : cut T.zig Finset.univ A ⊆ cut T.zig T.zig.V A ∪ T.zig.sites A := by
      intro g hg
      rw [mem_cut] at hg
      by_cases hv : T.zig.α g ∈ T.zig.V
      · exact Finset.mem_union_left _ (mem_cut.2 ⟨hg.1, hv, hg.2.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hg.1, hv⟩)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  have h3 : ¬ (whole T A).Nonempty := by
    rintro ⟨p, hp⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
    have h4 : (Finset.range (orderOf (T.a * T.c))).card ≤ A.card := by
      refine Finset.card_le_card_of_injOn (fun j : ℕ => x * (T.a * T.c) ^ j) (fun j _ => ?_)
        fun j hj j' hj' h => ?_
      · exact mem_whole.1 hp _ (T.pt_mul x (pow_mem (mul_mem T.a_mem T.c_mem) j))
      · exact pow_injOn_Iio_orderOf (by simpa using hj) (by simpa using hj') (mul_left_cancel h)
    rw [Finset.card_range] at h4
    omega
  refine (card_of_no_whole B hA h2 he h3).trans (le_of_eq (by ring))

end
end OddSharp
