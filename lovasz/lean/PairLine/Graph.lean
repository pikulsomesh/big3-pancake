import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Two facts on finite graphs. A connected vertex-transitive graph with an even number of vertices
has a perfect matching (Gallai's lemma, proved here directly), and a perfect matching extends to a
rooted spanning tree. -/

namespace PairLine

open Finset Classical

universe u
variable {V : Type u} [Fintype V] {Γ : SimpleGraph V}

/-- A matching, as an involution. -/
def IsM (Γ : SimpleGraph V) (f : V → V) : Prop := ∀ v, f (f v) = v ∧ (f v ≠ v → Γ.Adj v (f v))

noncomputable def fix (f : V → V) : Finset V := univ.filter fun v => f v = v

/-- Match `x` with `y`, and drop their old partners. -/
noncomputable def join (h : V → V) (x y v : V) : V :=
  if v = x then y else if v = y then x else if v = h x ∨ v = h y then v else h v

omit [Fintype V] in
lemma join_isM {h : V → V} (hh : IsM Γ h) {x y : V} (hxy : Γ.Adj x y) : IsM Γ (join h x y) := by
  intro v
  have hne := hxy.ne
  have i := fun v => (hh v).1
  have a := (hh v).2
  constructor
  · unfold join
    by_cases h1 : v = x
    · subst h1; simp [hne.symm]
    by_cases h2 : v = y
    · subst h2; simp [hne.symm]
    by_cases h3 : v = h x ∨ v = h y
    · simp [h1, h2, h3]
    · have h4 : h v ≠ x := fun e => h3 (Or.inl (by rw [← e, i]))
      have h5 : h v ≠ y := fun e => h3 (Or.inr (by rw [← e, i]))
      have h6 : ¬ (h v = h x ∨ h v = h y) := by
        rintro (e | e)
        · exact h1 (by rw [← i v, e, i])
        · exact h2 (by rw [← i v, e, i])
      simp only [h1, h2, h3, h4, h5, h6, if_false, i]
  · unfold join
    split_ifs with h1 h2 h3
    · subst h1; exact fun _ => hxy
    · subst h2; exact fun _ => hxy.symm
    · simp
    · exact a

def IsMax (Γ : SimpleGraph V) (f : V → V) : Prop :=
  IsM Γ f ∧ ∀ g, IsM Γ g → (fix f).card ≤ (fix g).card

lemma exists_max (Γ : SimpleGraph V) : ∃ f, IsMax Γ f := by
  have h : ∃ n, ∃ f, IsM Γ f ∧ (fix f).card = n := ⟨_, id, fun v => ⟨rfl, by simp⟩, rfl⟩
  obtain ⟨f, h1, h2⟩ := Nat.find_spec h
  exact ⟨f, h1, fun g hg => h2 ▸ Nat.find_min' h ⟨g, hg, rfl⟩⟩

lemma not_adj_fix {f : V → V} (hf : IsMax Γ f) {x y : V} (hx : f x = x) (hy : f y = y) :
    ¬ Γ.Adj x y := by
  intro hxy
  have h1 := hf.2 _ (join_isM hf.1 hxy)
  have : fix (join f x y) ⊂ fix f := by
    refine ⟨fun v hv => ?_, fun h => ?_⟩
    · simp only [fix, mem_filter, mem_univ, true_and, join, hx, hy] at hv ⊢
      split_ifs at hv with a1 a2 a3
      · exact absurd (hv.trans a1) hxy.ne'
      · exact absurd (hv.trans a2) hxy.ne
      · exact absurd a3 (by tauto)
      · exact hv
    · have := h (show x ∈ fix f by simp [fix, hx])
      rw [fix, mem_filter] at this
      have := this.2
      simp only [join, if_true] at this
      exact hxy.ne' this
  exact absurd (card_lt_card this) (by omega)

/-- **Gallai's lemma**: if every vertex is missed by a maximum matching of a connected graph, a
maximum matching misses at most one vertex. -/
lemma gallai (hc : Γ.Connected) (hall : ∀ t, ∃ f, IsMax Γ f ∧ f t = t) :
    ∀ n, ∀ u v, Γ.dist u v = n → u ≠ v → ∀ f, IsMax Γ f → f u = u → f v ≠ v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u v hn huv f hf hu hv
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
  cases p with
  | nil => exact huv rfl
  | @cons _ t _ hut p =>
  have l1 : Γ.dist t v < n := by
    have := SimpleGraph.dist_le p
    simp only [SimpleGraph.Walk.length_cons] at hp
    omega
  by_cases htv : t = v
  · subst htv; exact not_adj_fix hf hu hv hut
  have l2 : Γ.dist u t < n := by
    have h1 : Γ.dist u t = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hut
    have h2 : 0 < Γ.dist t v := hc.pos_dist_of_ne htv
    omega
  -- a maximum matching that misses `t` and agrees with `f` as much as possible
  have hex : ∃ k, ∃ h, (IsMax Γ h ∧ h t = t) ∧ (univ.filter fun v => ¬ f v = h v).card = k := by
    obtain ⟨h, hh⟩ := hall t; exact ⟨_, h, hh, rfl⟩
  obtain ⟨h, ⟨hh, ht⟩, hk⟩ := Nat.find_spec hex
  have hmin : ∀ g, IsMax Γ g → g t = t →
      (univ.filter fun v => ¬ f v = h v).card ≤ (univ.filter fun v => ¬ f v = g v).card :=
    fun g h1 h2 => hk ▸ Nat.find_min' hex ⟨g, ⟨h1, h2⟩, rfl⟩
  have hu' : h u ≠ u := fun e => ih _ l2 u t rfl hut.ne h hh e ht
  have hv' : h v ≠ v := ih _ l1 t v rfl htv h hh ht
  have hcard : (fix h).card = (fix f).card := le_antisymm (hh.2 _ hf.1) (hf.2 _ hh.1)
  obtain ⟨x, hx, hxt⟩ : ∃ x, x ∈ fix h \ fix f ∧ x ≠ t := by
    have h1 : 1 < (fix f \ fix h).card :=
      one_lt_card.2 ⟨u, by simp [fix, hu, hu'], v, by simp [fix, hv, hv'], huv⟩
    have h2 := card_sdiff_add_card_inter (fix f) (fix h)
    have h3 := card_sdiff_add_card_inter (fix h) (fix f)
    rw [inter_comm] at h3
    exact exists_mem_ne (by omega) t
  simp only [fix, mem_sdiff, mem_filter, mem_univ, true_and] at hx
  obtain ⟨hx1, hx2⟩ := hx
  have hxy : Γ.Adj x (f x) := (hf.1 x).2 hx2
  have hy : h (f x) ≠ f x := fun e => not_adj_fix hh hx1 e hxy
  have ff := fun v => (hf.1 v).1
  have hi := fun v => (hh.1 v).1
  have hyx : h (f x) ≠ x := fun e => hx2 (by have := hi (f x); rw [e, hx1] at this; exact this.symm)
  have hj := join_isM hh.1 hxy
  have hfix : (fix (join h x (f x))).card ≤ (fix h).card := by
    have : fix (join h x (f x)) ⊆ insert (h (f x)) ((fix h).erase x) := by
      intro w hw
      simp only [fix, mem_filter, mem_univ, true_and, join, hx1, mem_insert, mem_erase] at hw ⊢
      split_ifs at hw with a1 a2 a3
      · exact absurd (hw.trans a1) hx2
      · exact absurd (a2.symm.trans hw.symm) hx2
      · exact Or.inl (a3.resolve_left a1)
      · exact Or.inr ⟨a1, hw⟩
    have h1 := card_le_card this
    have h2 := card_insert_le (h (f x)) ((fix h).erase x)
    have h3 : ((fix h).erase x).card + 1 = (fix h).card :=
      card_erase_add_one (by simp [fix, hx1])
    omega
  have hjm : IsMax Γ (join h x (f x)) := ⟨hj, fun g hg => hfix.trans (hh.2 g hg)⟩
  have hty : t ≠ f x := fun e => hy (by rw [← e, ht])
  have hjt : join h x (f x) t = t := by
    simp only [join, hxt.symm, hty, ht, if_false, ite_self]
  refine absurd (hmin _ hjm hjt) (not_le.2 (card_lt_card ⟨fun w hw => ?_, fun h' => ?_⟩))
  · simp only [mem_filter, mem_univ, true_and, join, hx1] at hw ⊢
    split_ifs at hw with a1 a2 a3
    · exact absurd (by rw [a1]) hw
    · exact absurd (by rw [a2, ff]) hw
    · have e := a3.resolve_left a1
      intro e2
      rw [e, hi] at e2
      have := ff (h (f x))
      rw [e2, ff] at this
      exact hyx this.symm
    · exact hw
  · have := h' (show x ∈ univ.filter fun v => ¬ f v = h v by simpa [hx1] using hx2)
    rw [mem_filter] at this
    exact this.2 (by simp [join])

/-- In a vertex-transitive graph, if some largest matching misses a vertex, every vertex is missed by one. -/
lemma max_at (htr : ∀ u v, ∃ φ : Γ ≃g Γ, φ u = v) {f : V → V} (hf : IsMax Γ f) {w : V}
    (hw : w ∈ fix f) (t : V) : ∃ g, IsMax Γ g ∧ g t = t := by
  obtain ⟨φ, hφ⟩ := htr w t
  refine ⟨fun v => φ (f (φ.symm v)), ⟨fun v => ⟨by simp [(hf.1 _).1], fun h => ?_⟩, fun g hg => ?_⟩, ?_⟩
  · have := (hf.1 (φ.symm v)).2 fun e => h (by simp only [e]; simp)
    simpa using φ.map_rel_iff.2 this
  · refine le_trans (le_of_eq ?_) (hf.2 g hg)
    refine card_bij (fun v _ => φ.symm v) (fun v hv => ?_) (fun _ _ _ _ h => by simpa using h)
      fun v hv => ⟨φ v, ?_, by simp⟩
    · simp only [fix, mem_filter, mem_univ, true_and] at hv ⊢
      nth_rewrite 2 [← hv]; simp
    · simp only [fix, mem_filter, mem_univ, true_and] at hv ⊢
      simp [hv]
  · simp only [fix, mem_filter, mem_univ, true_and] at hw
    simp only [← hφ]; simp [hw]

/-- A connected vertex-transitive graph with an even number of vertices has a perfect matching. -/
theorem exists_perfect (hc : Γ.Connected) (htr : ∀ u v, ∃ φ : Γ ≃g Γ, φ u = v)
    (hev : Even (Fintype.card V)) : ∃ M : V → V, ∀ v, M (M v) = v ∧ Γ.Adj v (M v) := by
  obtain ⟨f, hf⟩ := exists_max Γ
  by_cases h0 : fix f = ∅
  · refine ⟨f, fun v => ⟨(hf.1 v).1, (hf.1 v).2 fun h => ?_⟩⟩
    have : v ∈ fix f := by simp [fix, h]
    simp [h0] at this
  exfalso
  obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.2 h0
  have hall := max_at htr hf hw
  have hpar : Even (fix f).card := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let σ : Function.End V := f
    have h1 : σ ^ 2 ^ 1 = 1 := by
      funext v; exact (hf.1 v).1
    have h2 := Equiv.Perm.card_fixedPoints_modEq h1
    have h3 : Fintype.card (Function.fixedPoints σ) = (fix f).card := by
      rw [fix, Fintype.card_subtype]; rfl
    rw [h3] at h2
    rw [Nat.even_iff] at hev ⊢
    rw [← h2]; exact hev
  have h2 : 1 < (fix f).card := by
    have := card_pos.2 ⟨w, hw⟩
    obtain ⟨k, hk⟩ := hpar
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 h2
  simp only [fix, mem_filter, mem_univ, true_and] at hu hv
  exact gallai hc hall _ u v rfl huv f hf hu hv

/-- A connected vertex-transitive graph stays connected when one vertex `P` is removed. -/
theorem cut_minus [Nontrivial V] (hc : Γ.Connected) (htr : ∀ u v, ∃ φ : Γ ≃g Γ, φ u = v) (P : V)
    (U : Finset V) (hU : U.Nonempty) (hP : P ∉ U) (hv : ∃ v, v ≠ P ∧ v ∉ U) :
    ∃ u ∈ U, ∃ v, v ≠ P ∧ v ∉ U ∧ Γ.Adj v u := by
  obtain ⟨q, hq⟩ := hc.exists_connected_induce_compl_singleton_of_finite_nontrivial
  obtain ⟨φ, hφ⟩ := htr q P
  by_contra h
  push Not at h
  have key : ∀ x y, (Γ.induce {q}ᶜ).Reachable x y → φ x ∈ U → φ y ∈ U := by
    rintro x y ⟨p⟩ hx
    induction p with
    | nil => exact hx
    | @cons _ w _ e _ ih =>
      refine ih (by_contra fun h' => h _ hx _ (fun e' => w.2 ?_) h' ?_)
      · exact φ.injective (e'.trans hφ.symm)
      · exact φ.map_rel_iff.2 (SimpleGraph.Adj.symm e)
  obtain ⟨u, hu⟩ := hU
  obtain ⟨v, hv1, hv2⟩ := hv
  have hmem : ∀ w, w ≠ P → φ.symm w ∈ ({q}ᶜ : Set V) := fun w hw h' => hw (by
    rw [← hφ, ← show φ.symm w = q from h']; simp)
  have := key ⟨φ.symm u, hmem u fun e => hP (e ▸ hu)⟩ ⟨φ.symm v, hmem v hv1⟩
    (hq.preconnected _ _) (by simpa using hu)
  exact hv2 (by simpa using this)

/-- A rooted spanning tree of the vertices outside `Z` that contains the edges `v, M v`. Vertices
with `M v = v` are unmatched. -/
theorem exists_tree (Z : Finset V) (r : V) (hr : r ∉ Z) (M : V → V)
    (hM : ∀ v ∉ Z, M v ∉ Z ∧ M (M v) = v ∧ (M v ≠ v → Γ.Adj v (M v)))
    (hc : ∀ U : Finset V, r ∈ U → (∀ v ∈ U, v ∉ Z) → (∃ v, v ∉ Z ∧ v ∉ U) →
      ∃ u ∈ U, ∃ v, v ∉ Z ∧ v ∉ U ∧ Γ.Adj v u) :
    ∃ (par : V → V) (rk : V → ℕ), (M r ≠ r → par (M r) = r) ∧ ∀ v ∉ Z, v ≠ r →
      par v ∉ Z ∧ Γ.Adj v (par v) ∧ rk (par v) < rk v ∧ (par v = M v ∨ par (M v) = v ∨ M v = v) := by
  suffices h : ∀ n, ∀ U : Finset V, (univ \ U).card ≤ n → r ∈ U → (∀ v ∈ U, v ∉ Z) →
      (∀ v ∈ U, M v ∈ U) → (∃ (par : V → V) (rk : V → ℕ), (M r ≠ r → par (M r) = r) ∧
        ∀ v ∈ U, v ≠ r → par v ∈ U ∧ Γ.Adj v (par v) ∧ rk (par v) < rk v ∧
          (par v = M v ∨ par (M v) = v ∨ M v = v)) →
      ∃ (par : V → V) (rk : V → ℕ), (M r ≠ r → par (M r) = r) ∧ ∀ v ∉ Z, v ≠ r →
        par v ∉ Z ∧ Γ.Adj v (par v) ∧ rk (par v) < rk v ∧
          (par v = M v ∨ par (M v) = v ∨ M v = v) by
    refine h _ {r, M r} le_rfl (by simp) (by simp [hr, (hM r hr).1])
      (by simp [(hM r hr).2.1]) ⟨fun _ => r, fun v => if v = r then 0 else 1, fun _ => rfl, ?_⟩
    intro v hv hvr
    have hv : v = M r := by simpa [hvr] using hv
    subst hv
    exact ⟨by simp, ((hM r hr).2.2 hvr).symm, by simp [hvr], Or.inl (hM r hr).2.1.symm⟩
  intro n
  induction n with
  | zero =>
    rintro U hU - hUZ - ⟨par, rk, h1, h2⟩
    have hall : ∀ v, v ∈ U := fun v => by
      by_contra h
      have : v ∈ univ \ U := by simp [h]
      rw [card_eq_zero.1 (Nat.le_zero.1 hU)] at this
      simp at this
    exact ⟨par, rk, h1, fun v _ hr => ⟨hUZ _ (hall _), (h2 v (hall v) hr).2⟩⟩
  | succ n ih =>
    rintro U hU hrU hUZ hUM ⟨par, rk, h1, h2⟩
    by_cases hfull : ∃ v, v ∉ Z ∧ v ∉ U
    · obtain ⟨u, huU, v, hvZ, hvU, hvu⟩ := hc U hrU hUZ hfull
      obtain ⟨m1, m2, m3⟩ := hM v hvZ
      have mU : M v ∉ U := fun h => hvU (by have := hUM _ h; rwa [m2] at this)
      set N := ∑ w ∈ U, rk w with hN
      have hle : ∀ w ∈ U, rk w ≤ N := fun w hw => single_le_sum (fun _ _ => Nat.zero_le _) hw
      refine ih (insert v (insert (M v) U)) ?_ (by simp [hrU]) ?_ ?_
        ⟨fun w => if w = v then u else if w = M v then v else par w,
          fun w => if w = v then N + 1 else if w = M v then N + 2 else rk w, ?_, ?_⟩
      · have : univ \ insert v (insert (M v) U) ⊂ univ \ U := by
          refine ⟨fun w hw => ?_, fun h => ?_⟩
          · simp only [mem_sdiff, mem_univ, true_and, mem_insert, not_or] at hw ⊢; exact hw.2.2
          · have := h (show v ∈ univ \ U by simp [hvU])
            simp at this
        have := card_lt_card this
        omega
      · intro w hw
        simp only [mem_insert] at hw
        rcases hw with rfl | rfl | hw
        exacts [hvZ, m1, hUZ w hw]
      · intro w hw
        simp only [mem_insert] at hw ⊢
        rcases hw with rfl | rfl | hw
        exacts [Or.inr (Or.inl rfl), Or.inl m2, Or.inr (Or.inr (hUM w hw))]
      · intro h
        have := hUM r hrU
        have e1 : M r ≠ v := fun e => hvU (e ▸ this)
        have e2 : M r ≠ M v := fun e => mU (e ▸ this)
        simp only [e1, e2, if_false]; exact h1 h
      · intro w hw hwr
        have uv : u ≠ v := fun e => hvU (e ▸ huU)
        have um : u ≠ M v := fun e => mU (e ▸ huU)
        simp only [mem_insert] at hw
        by_cases hwv : w = v
        · subst hwv
          simp only [if_true, uv, um, if_false]
          refine ⟨by simp [huU], hvu, Nat.lt_succ_of_le (hle u huU), ?_⟩
          by_cases e : M w = w
          · exact Or.inr (Or.inr e)
          · exact Or.inr (Or.inl (by simp [e]))
        by_cases hwm : w = M v
        · subst hwm
          simp only [hwv, if_true, if_false]
          exact ⟨by simp, (m3 hwv).symm, by omega, Or.inl m2.symm⟩
        · have hwU : w ∈ U := (hw.resolve_left hwv).resolve_left hwm
          obtain ⟨q1, q2, q3, q4⟩ := h2 w hwU hwr
          have p1 : par w ≠ v := fun e => hvU (e ▸ q1)
          have p2 : par w ≠ M v := fun e => mU (e ▸ q1)
          have p3 : M w ≠ v := fun e => hvU (e ▸ hUM w hwU)
          have p4 : M w ≠ M v := fun e => mU (e ▸ hUM w hwU)
          simp only [hwv, hwm, p1, p2, p3, p4, if_false]
          exact ⟨by simp [q1], q2, q3, q4⟩
    · push Not at hfull
      exact ⟨par, rk, h1, fun v hv hr => ⟨hUZ _ (h2 v (hfull v hv) hr).1, (h2 v (hfull v hv) hr).2⟩⟩

end PairLine
