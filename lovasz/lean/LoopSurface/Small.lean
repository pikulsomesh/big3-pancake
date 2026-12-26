import LoopSurface.Cases

/-! The five small cases in section 3 of `lovasz/LOOP_SURFACE.md`. -/

namespace LoopSurface

open TheoremD hiding Good Good.const Good.connected
open ShortestLoop ShortRings Equiv Module

universe u
variable {G : Type u} [Group G] [Fintype G] {a b c : G}

section
variable {χ : G →* ℤˣ} (P : Odd3 a b c χ) {π : Perm G} (hπ : IsLoops a b c χ π)

/-- One loop gives a connected surface. -/
lemma conn_cycle (h : π.IsCycle) : Conn a b c π :=
  ⟨h.imp fun _ h => h.1, fun _ hR _ _ _ hg hh => rel_same hR (h.sameCycle hg hh)⟩

/-- Two loops with a common point give a connected surface. -/
lemma conn_two {g h : G} (hg : π g ≠ g) (hh : π h ≠ h) (e : SamePt a b c g h)
    (hall : ∀ k, π k ≠ k → π.SameCycle g k ∨ π.SameCycle h k) : Conn a b c π := by
  refine ⟨⟨g, hg⟩, fun R hR hR' k l hk hl => ?_⟩
  have key : ∀ k, π k ≠ k → R g k := fun k hk => by
    rcases hall k hk with h1 | h1
    · exact rel_same hR h1
    · exact R.trans (hR' g h hg hh e) (rel_same hR h1)
  exact R.trans (R.symm (key k hk)) (key l hl)

lemma mul_eq_ite (t : ZMod 2) : t = 0 ∨ t = 1 := by revert t; decide

/-- The value of a cycle at a point that is visited once is zero. -/
lemma zero_of_once {x : G → ZMod 2} (hx : x ∈ H1 a b c π) {g : G}
    (h : ∀ k, π k ≠ k → SamePt a b c k g → k = g) : x g = 0 := by
  classical
  have := hx.2.2 (g * a : G)
  rw [Finset.sum_eq_single g] at this
  · exact this
  · intro k hk hne
    by_contra hxk
    exact hne (h k (fun hk' => hxk (hx.1 k hk')) (Finset.mem_filter.1 hk).2)
  · intro h'; exact absurd (by simp) h'

/-- The values of a cycle at a point that is visited twice are equal. -/
lemma eq_of_twice {x : G → ZMod 2} (hx : x ∈ H1 a b c π) {g h : G} (hne : g ≠ h)
    (e : SamePt a b c g h) (hh : ∀ k, π k ≠ k → SamePt a b c k g → k = g ∨ k = h) :
    x g = x h := by
  classical
  have := hx.2.2 (g * a : G)
  rw [Finset.sum_eq_add g h hne] at this
  · exact ShortestLoop.eq_of_add this
  · rintro k hk ⟨h1, h2⟩
    by_contra hxk
    rcases hh k (fun hk' => hxk (hx.1 k hk')) (Finset.mem_filter.1 hk).2 with h' | h'
    exacts [h1 h', h2 h']
  · intro h'; exact absurd (by simp) h'
  · intro h'
    have e' : ((h * a : G) : Pt b c) = (g * a : G) := e.symm
    exact absurd (by simp [e']) h'

/-- The same on a loop. -/
lemma eq_on_loop {x : G → ZMod 2} (hx : x ∈ H1 a b c π) {g h : G} (hne : g ≠ h)
    (e : π.SameCycle g h) (hh : ∀ k, π.SameCycle g k → x k ≠ 0 → k = g ∨ k = h) :
    x g = x h := by
  classical
  have := hx.2.1 g
  rw [Finset.sum_eq_add g h hne] at this
  · exact ShortestLoop.eq_of_add this
  · rintro k hk ⟨h1, h2⟩
    by_contra hxk
    rcases hh k (by simpa using hk) hxk with h' | h'
    exacts [h1 h', h2 h']
  · intro h'
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, Perm.SameCycle.refl _ _⟩) h'
  · intro h'; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩) h'

lemma zero_on_loop {x : G → ZMod 2} (hx : x ∈ H1 a b c π) {g : G}
    (hh : ∀ k, π.SameCycle g k → x k ≠ 0 → k = g) : x g = 0 := by
  classical
  have := hx.2.1 g
  rw [Finset.sum_eq_single g] at this
  · exact this
  · intro k hk hne
    by_contra hxk
    exact hne (hh k (by simpa using hk) hxk)
  · intro h'
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, Perm.SameCycle.refl _ _⟩) h'

include P hπ

/-- If the homology is zero, one cycle is left. -/
lemma one_of_zero (hS : Conn a b c π) (h : ∀ x ∈ H1 a b c π, x = 0) :
    zCycles a b c π = 1 ∧ finrank (ZMod 2) (H1 a b c π) = 0 := by
  refine ⟨(one_cycle_iff P hπ hS).2 fun x _ => Subtype.ext (h x.1 x.2), ?_⟩
  rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  exact h

/-- If the homology has one generator, its self-intersection decides. -/
lemma of_one_dim (hS : Conn a b c π) {z : G → ZMod 2} (hz : z ∈ H1 a b c π) (h0 : z ≠ 0)
    (h : ∀ x ∈ H1 a b c π, ∃ t : ZMod 2, x = t • z) :
    zCycles a b c π = (if inter a b c π z z = 1 then 1 else 2) ∧
      finrank (ZMod 2) (H1 a b c π) = 1 := by
  have hdim : finrank (ZMod 2) (H1 a b c π) = 1 := by
    have : H1 a b c π = Submodule.span (ZMod 2) {z} := by
      apply le_antisymm
      · intro x hx
        obtain ⟨t, rfl⟩ := h x hx
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · rwa [Submodule.span_singleton_le_iff_mem]
    rw [this, finrank_span_singleton h0]
  refine ⟨?_, hdim⟩
  split_ifs with h1
  · rw [one_cycle_iff P hπ hS]
    intro x hx
    obtain ⟨t, ht⟩ := h x.1 x.2
    have e : x = t • ⟨z, hz⟩ := Subtype.ext ht
    have h2 := hx ⟨z, hz⟩
    rw [e, map_smul, LinearMap.smul_apply, interForm_apply, h1, smul_eq_mul, mul_one] at h2
    rw [e, h2, zero_smul]
  · have h2 : inter a b c π z z = 0 := (mul_eq_ite _).resolve_right h1
    have : LinearMap.ker (interForm P hπ) = ⊤ := by
      rw [LinearMap.ker_eq_top]
      ext x y
      obtain ⟨t, ht⟩ := h x.1 x.2
      obtain ⟨s, hs⟩ := h y.1 y.2
      have e : x = t • ⟨z, hz⟩ := Subtype.ext ht
      have e' : y = s • ⟨z, hz⟩ := Subtype.ext hs
      rw [e, e']
      simp only [map_smul, LinearMap.smul_apply]
      rw [interForm_apply, h2]; simp
    rw [theorem_P P hπ hS, this, finrank_top, hdim]

/-- **Case 1**: one loop that visits distinct points leaves one cycle. -/
theorem case_1 (hc : π.IsCycle)
    (hd : ∀ g h, π g ≠ g → π h ≠ h → SamePt a b c g h → g = h) : zCycles a b c π = 1 := by
  refine (one_of_zero P hπ (conn_cycle hc) fun x hx => funext fun g => ?_).1
  by_cases hg : π g = g
  · exact hx.1 g hg
  · exact zero_of_once hx fun k hk e => hd k g hk hg e

open Classical in
/-- **Case 2**: one loop that visits one point twice, by the steps from `g` and `h`, and the others
once. One cycle is left if the point is visited once by `b` and once by `c`, and two cycles if both
visits use the same letter. There are `r - 1` points. -/
theorem case_2 (hc : π.IsCycle) {g h : G} (hne : g ≠ h) (hg : π g ≠ g)
    (hh : π h ≠ h) (e : SamePt a b c g h)
    (hd : ∀ k l, π k ≠ k → π l ≠ l → SamePt a b c k l →
      k = l ∨ (k = g ∧ l = h) ∨ (k = h ∧ l = g)) :
    zCycles a b c π = (if (π g = g * a * c) ↔ (π h = h * a * c) then 2 else 1) ∧
      visited b c π + 1 = π.support.card := by
  have hS : Conn a b c π := conn_cycle hc
  let z : G → ZMod 2 := Pi.single g 1 + Pi.single h 1
  have hz : z ∈ H1 a b c π := by
    refine ⟨fun k hk => ?_, fun k => ?_, fun p => ?_⟩
    · have h1 : k ≠ g := fun h => hg (h ▸ hk)
      have h2 : k ≠ h := fun h' => hh (h' ▸ hk)
      simp [z, h1, h2]
    · have h1 : π.SameCycle k g ↔ π.SameCycle k h :=
        ⟨fun h' => h'.trans (hc.sameCycle hg hh), fun h' => h'.trans (hc.sameCycle hh hg)⟩
      simp only [z, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_filter,
        Finset.mem_univ, true_and, h1]
      exact two_smul' _
    · have h1 : ((g * a : G) : Pt b c) = (h * a : G) := e
      simp only [z, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_filter,
        Finset.mem_univ, true_and, h1]
      exact two_smul' _
  have hzg : z g = 1 := by simp [z, hne]
  have hgen : ∀ x ∈ H1 a b c π, ∃ t : ZMod 2, x = t • z := by
    intro x hx
    refine ⟨x g, funext fun k => ?_⟩
    have hgh : x g = x h := eq_of_twice hx hne e fun k hk h' => by
      rcases hd k g hk hg h' with h1 | ⟨h1, -⟩ | ⟨h1, -⟩
      exacts [Or.inl h1, Or.inl h1, Or.inr h1]
    by_cases h1 : k = g
    · subst h1; simp [hzg]
    by_cases h2 : k = h
    · subst h2; simp [z, h1, hgh]
    have : x k = 0 := by
      by_cases hk : π k = k
      · exact hx.1 k hk
      · refine zero_of_once hx fun l hl h' => ?_
        rcases hd l k hl hk h' with h3 | ⟨-, h3⟩ | ⟨-, h3⟩
        exacts [h3, absurd h3 h2, absurd h3 h1]
    simp [z, h1, h2, this]
  obtain ⟨h1, h2⟩ := of_one_dim P hπ hS hz (fun h => by rw [h] at hzg; simp at hzg) hgen
  constructor
  · rw [h1, inter_self P hπ hz]
    have : (∑ k, if π k = k * a * c then z k else 0) =
        (if π g = g * a * c then 1 else 0) + if π h = h * a * c then 1 else 0 := by
      rw [Finset.sum_eq_add g h hne]
      · simp [z, hne, hne.symm]
      · rintro k - ⟨h1, h2⟩; simp [z, h1, h2]
      · simp
      · simp
    rw [this]
    by_cases p : π g = g * a * c <;> by_cases q : π h = h * a * c <;> simp [p, q] <;> decide
  · have h3 := finrank_H1 P hπ hS
    rw [h2, hc.cycleType, Multiset.card_singleton] at h3
    omega

/-- The number of loops is two if two elements on different loops reach everything. -/
lemma two_loops [DecidableEq G] {g h : G} (hg : π g ≠ g) (hh : π h ≠ h) (hne : ¬ π.SameCycle g h)
    (hall : ∀ k, π k ≠ k → π.SameCycle g k ∨ π.SameCycle h k) :
    Multiset.card π.cycleType = 2 := by
  have : π.cycleFactorsFinset = {π.cycleOf g, π.cycleOf h} := by
    ext σ
    rw [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hσ
      obtain ⟨⟨k, hk, -⟩, h2⟩ := Perm.mem_cycleFactorsFinset_iff.1 hσ
      have hk' : k ∈ σ.support := Perm.mem_support.2 hk
      rw [Perm.cycle_is_cycleOf hk' hσ]
      rcases hall k (by rw [← h2 k hk']; exact hk) with h | h
      exacts [Or.inl h.cycleOf_eq.symm, Or.inr h.cycleOf_eq.symm]
    · rintro (rfl | rfl)
      exacts [Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (Perm.mem_support.2 hg),
        Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (Perm.mem_support.2 hh)]
  rw [Perm.cycleType_def, Multiset.card_map, this]
  refine Finset.card_pair fun e => hne ?_
  by_contra h'
  have h1 := Perm.cycleOf_apply_of_not_sameCycle h'
  rw [e, Perm.cycleOf_apply_self] at h1
  exact hh h1

/-- **Case 3**: two loops with one common point, visited by the steps from `g` and `h`; otherwise
all points are distinct. One cycle is left, and there are `r - 1` points. -/
theorem case_3 [DecidableEq G] {g h : G} (hg : π g ≠ g) (hh : π h ≠ h)
    (hne : ¬ π.SameCycle g h) (hall : ∀ k, π k ≠ k → π.SameCycle g k ∨ π.SameCycle h k)
    (e : SamePt a b c g h)
    (hd : ∀ k l, π k ≠ k → π l ≠ l → SamePt a b c k l →
      k = l ∨ (k = g ∧ l = h) ∨ (k = h ∧ l = g)) :
    zCycles a b c π = 1 ∧ visited b c π + 1 = π.support.card := by
  have hS := conn_two (a := a) (b := b) (c := c) hg hh e hall
  have hoff : ∀ x ∈ H1 a b c π, ∀ k, k ≠ g → k ≠ h → x k = 0 := by
    intro x hx k h1 h2
    by_cases hk : π k = k
    · exact hx.1 k hk
    · refine zero_of_once hx fun l hl h' => ?_
      rcases hd l k hl hk h' with h3 | ⟨-, h3⟩ | ⟨-, h3⟩
      exacts [h3, absurd h3 h2, absurd h3 h1]
  obtain ⟨h1, h2⟩ := one_of_zero P hπ hS fun x hx => funext fun k => by
    by_cases h1 : k = g
    · rw [h1]
      refine zero_on_loop hx fun l hl hxl => ?_
      by_contra h3
      refine hxl (hoff x hx l h3 fun h4 => hne (h4 ▸ hl))
    by_cases h2 : k = h
    · rw [h2]
      refine zero_on_loop hx fun l hl hxl => ?_
      by_contra h3
      refine hxl (hoff x hx l (fun h4 => hne (h4 ▸ hl).symm) h3)
    exact hoff x hx k h1 h2
  refine ⟨h1, ?_⟩
  have h3 := finrank_H1 P hπ hS
  rw [h2, two_loops P hπ hg hh hne hall] at h3
  omega

open Classical in
/-- **Case 4**: two loops with two common points. One is visited by the steps from `g` and `h`, the
other by the steps from `g'` and `h'`, where `g`, `g'` are on the first loop and `h`, `h'` on the
second; otherwise all points are distinct. One cycle is left if the two loops use different letters
at exactly one of the two points, and two cycles otherwise. There are `r - 2` points. -/
theorem case_4 {g h g' h' : G} (hg : π g ≠ g) (hh : π h ≠ h)
    (hne : ¬ π.SameCycle g h) (hall : ∀ k, π k ≠ k → π.SameCycle g k ∨ π.SameCycle h k)
    (hgg : π.SameCycle g g') (hhh : π.SameCycle h h') (hgne : g ≠ g') (hhne : h ≠ h')
    (e : SamePt a b c g h) (e' : SamePt a b c g' h')
    (hd : ∀ k l, π k ≠ k → π l ≠ l → SamePt a b c k l → k = l ∨ (k = g ∧ l = h) ∨
      (k = h ∧ l = g) ∨ (k = g' ∧ l = h') ∨ (k = h' ∧ l = g')) :
    zCycles a b c π = (if ((π g = g * a * c) ↔ (π h = h * a * c)) ↔
        ((π g' = g' * a * c) ↔ (π h' = h' * a * c)) then 2 else 1) ∧
      visited b c π + 2 = π.support.card := by
  have hS := conn_two (a := a) (b := b) (c := c) hg hh e hall
  have hg' : π g' ≠ g' := fun h => hg (hgg.apply_eq_self_iff.2 h)
  have hh' : π h' ≠ h' := fun h => hh (hhh.apply_eq_self_iff.2 h)
  have n1 : g ≠ h := fun h1 => hne (h1 ▸ Perm.SameCycle.refl _ _)
  have n2 : g ≠ h' := fun h1 => hne (h1 ▸ hhh.symm)
  have n3 : g' ≠ h := fun h1 => hne (h1 ▸ hgg)
  have n4 : g' ≠ h' := fun h1 => hne ((h1 ▸ hgg).trans hhh.symm)
  let z : G → ZMod 2 := (Pi.single g 1 + Pi.single h 1) + (Pi.single g' 1 + Pi.single h' 1)
  have hz : z ∈ H1 a b c π := by
    refine ⟨fun k hk => ?_, fun k => ?_, fun p => ?_⟩
    · have m : ∀ l, π l ≠ l → k ≠ l := fun l hl h => hl (h ▸ hk)
      simp [z, m g hg, m h hh, m g' hg', m h' hh']
    · have h1 : π.SameCycle k g ↔ π.SameCycle k g' :=
        ⟨fun h => h.trans hgg, fun h => h.trans hgg.symm⟩
      have h2 : π.SameCycle k h ↔ π.SameCycle k h' :=
        ⟨fun h => h.trans hhh, fun h => h.trans hhh.symm⟩
      simp only [z, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_filter,
        Finset.mem_univ, true_and, h1, h2]
      exact two_smul' _
    · have h1 : ((g * a : G) : Pt b c) = (h * a : G) := e
      have h2 : ((g' * a : G) : Pt b c) = (h' * a : G) := e'
      simp only [z, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_filter,
        Finset.mem_univ, true_and, h1, h2]
      rw [two_smul', two_smul', add_zero]
  have hzg : z g = 1 := by simp [z, hgne, n1, n2]
  have hgen : ∀ x ∈ H1 a b c π, ∃ t : ZMod 2, x = t • z := by
    intro x hx
    have hoff : ∀ k, k ≠ g → k ≠ h → k ≠ g' → k ≠ h' → x k = 0 := by
      intro k h1 h2 h3 h4
      by_cases hk : π k = k
      · exact hx.1 k hk
      · refine zero_of_once hx fun l hl h' => ?_
        rcases hd l k hl hk h' with h5 | ⟨-, h5⟩ | ⟨-, h5⟩ | ⟨-, h5⟩ | ⟨-, h5⟩
        exacts [h5, absurd h5 h2, absurd h5 h1, absurd h5 h4, absurd h5 h3]
    have x1 : x g = x h := eq_of_twice hx n1 e fun k hk h' => by
      rcases hd k g hk hg h' with h1 | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1⟩ | ⟨-, h1⟩
      exacts [Or.inl h1, Or.inl h1, Or.inr h1, absurd h1 n2, absurd h1 hgne]
    have x2 : x g = x g' := eq_on_loop hx hgne hgg fun k hk hxk => by
      by_contra h1
      push Not at h1
      exact hxk (hoff k h1.1 (fun h2 => hne (h2 ▸ hk)) h1.2
        fun h2 => hne ((h2 ▸ hk : π.SameCycle g h').trans hhh.symm))
    have x3 : x h = x h' := eq_on_loop hx hhne hhh fun k hk hxk => by
      by_contra h1
      push Not at h1
      exact hxk (hoff k (fun h2 => hne (h2 ▸ hk).symm) h1.1
        (fun h2 => hne (hgg.trans (h2 ▸ hk : π.SameCycle h g').symm)) h1.2)
    refine ⟨x g, funext fun k => ?_⟩
    by_cases h1 : k = g
    · subst h1; simp [hzg]
    by_cases h2 : k = h
    · subst h2; simp [z, n1.symm, n3.symm, hhne, x1]
    by_cases h3 : k = g'
    · subst h3; simp [z, hgne.symm, n3, n4, x2]
    by_cases h4 : k = h'
    · subst h4; simp [z, n2.symm, hhne.symm, n4.symm, x1, x3]
    simp [z, h1, h2, h3, h4, hoff k h1 h2 h3 h4]
  obtain ⟨h1, h2⟩ := of_one_dim P hπ hS hz (fun h => by rw [h] at hzg; simp at hzg) hgen
  constructor
  · rw [h1, inter_self P hπ hz]
    have : (∑ k, if π k = k * a * c then z k else 0) =
        ((if π g = g * a * c then 1 else 0) + if π h = h * a * c then 1 else 0) +
        ((if π g' = g' * a * c then 1 else 0) + if π h' = h' * a * c then 1 else 0) := by
      have e1 : ∀ k, (if π k = k * a * c then z k else 0) =
          ((if g = k then (if π k = k * a * c then 1 else 0) else 0) +
            (if h = k then (if π k = k * a * c then 1 else 0) else 0)) +
          ((if g' = k then (if π k = k * a * c then 1 else 0) else 0) +
            (if h' = k then (if π k = k * a * c then (1 : ZMod 2) else 0) else 0)) := by
        intro k
        simp only [z, Pi.add_apply, Pi.single_apply, eq_comm (a := k)]
        split_ifs <;> simp
      simp only [e1, Finset.sum_add_distrib]
      rw [sum_ite_one, sum_ite_one, sum_ite_one, sum_ite_one]
    rw [this]
    by_cases p : π g = g * a * c <;> by_cases q : π h = h * a * c <;>
      by_cases p' : π g' = g' * a * c <;> by_cases q' : π h' = h' * a * c <;>
      simp [p, q, p', q'] <;> decide
  · have h3 := finrank_H1 P hπ hS
    rw [h2, two_loops P hπ hg hh hne hall] at h3
    omega

/-- **Case 5**: if no point is visited by both letters, the form is alternating and its rank is even. -/
theorem case_5 (hl : ∀ g h, π g = g * a * b → π h = h * a * c → ¬ SamePt a b c g h) :
    (∀ x : H1 a b c π, interForm P hπ x x = 0) ∧
      Even (finrank (ZMod 2) (LinearMap.range (interForm P hπ))) := by
  classical
  have halt : ∀ x : H1 a b c π, interForm P hπ x x = 0 := by
    intro x
    rw [interForm_apply, inter_self P hπ x.2]
    refine Eq.trans ?_ (sum_point x.2 fun p =>
      if ∃ g, π g = g * a * c ∧ ((g * a : G) : Pt b c) = p then 1 else 0)
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : π g = g
    · rw [x.2.1 g hg, mul_zero]; split_ifs <;> rfl
    · rcases (hπ g hg).2 with h | h
      · have h1 : ¬ π g = g * a * c := fun h' => P.bc (mul_left_cancel (h.symm.trans h'))
        have h2 : ¬ ∃ k, π k = k * a * c ∧ ((k * a : G) : Pt b c) = (g * a : G) :=
          fun ⟨k, hk, e⟩ => hl g k h hk e.symm
        rw [if_neg h1, if_neg h2, zero_mul]
      · rw [if_pos h, if_pos ⟨g, h, rfl⟩, one_mul]
  refine ⟨halt, ?_⟩
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker (interForm P hπ))
  have h1 := (interForm P hπ).finrank_range_add_finrank_ker
  have h2 := Submodule.finrank_add_eq_of_isCompl hW
  have h3 : finrank (ZMod 2) (LinearMap.range (interForm P hπ)) = finrank (ZMod 2) W := by omega
  rw [h3]
  refine Parity.even_of_alt _ W ((interForm P hπ).domRestrict₁₂ W W) rfl (fun x => halt x.1) fun x hx => ?_
  have : x.1 ∈ LinearMap.ker (interForm P hπ) := by
    rw [LinearMap.mem_ker]
    ext y
    obtain ⟨k, hk, w, hw, rfl⟩ := Submodule.mem_sup.1
      ((hW.sup_eq_top ▸ Submodule.mem_top : y ∈ LinearMap.ker (interForm P hπ) ⊔ W))
    rw [map_add, inter_symm P hπ x.1 k, LinearMap.mem_ker.1 hk, LinearMap.zero_apply, zero_add]
    exact LinearMap.congr_fun hx ⟨w, hw⟩
  exact Subtype.ext ((Submodule.disjoint_def.1 hW.disjoint) _ this x.2)

/-- **Case 5**, the consequence: if no point is visited by both letters and one cycle is left, then
`r - λ - ℓ + 1` is even. -/
theorem case_5_even [DecidableEq G] (hS : Conn a b c π)
    (hl : ∀ g h, π g = g * a * b → π h = h * a * c → ¬ SamePt a b c g h)
    (h1 : zCycles a b c π = 1) :
    Even (π.support.card + 1 - visited b c π - Multiset.card π.cycleType) := by
  have h2 := (case_5 P hπ hl).2
  have h3 := theorem_P P hπ hS
  have h4 := (interForm P hπ).finrank_range_add_finrank_ker
  have h5 := finrank_H1 P hπ hS
  have : π.support.card + 1 - visited b c π - Multiset.card π.cycleType =
      finrank (ZMod 2) (LinearMap.range (interForm P hπ)) := by omega
  rwa [this]

end

end LoopSurface
