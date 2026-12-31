import Shifts.Ladder
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Symmetric and alternating groups acting on any set

Let the symmetric group act transitively on the vertices of a graph so that each transposition moves
each vertex to a neighbour or leaves it where it is. Then the graph has a Hamilton cycle, through any
given edge from `x` to `s • x` with `s` a transposition. The same holds for alternating groups and
3-cycles.
-/

open Equiv

namespace Shifts

variable {α : Type*} [DecidableEq α]

/-- The permutations that move only points of `A`. -/
def fixOut (A : Finset α) : Subgroup (Perm α) where
  carrier := {g | ∀ x, x ∉ A → g x = x}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {f g} hf hg x hx => by rw [Perm.mul_apply, hg x hx, hf x hx]
  inv_mem' := fun {g} hg x hx => by rw [Perm.inv_eq_iff_eq, hg x hx]

omit [DecidableEq α] in
lemma mem_fixOut {A : Finset α} {g : Perm α} : g ∈ fixOut A ↔ ∀ x, x ∉ A → g x = x := Iff.rfl

lemma apply_mem {A : Finset α} {g : Perm α} (hg : g ∈ fixOut A) {x : α} (hx : x ∈ A) : g x ∈ A := by
  by_contra h
  have := g.injective (hg _ h)
  exact h (this.symm ▸ hx)

lemma swap_mem {A : Finset α} {a b : α} (ha : a ∈ A) (hb : b ∈ A) : swap a b ∈ fixOut A :=
  fun _ hx => swap_apply_of_ne_of_ne (fun h => hx (h ▸ ha)) (fun h => hx (h ▸ hb))

lemma mem_fixOut_erase {A : Finset α} {a : α} {g : Perm α} (hg : g ∈ fixOut A) (h : g a = a) :
    g ∈ fixOut (A.erase a) := by
  intro x hx
  by_cases hxa : x = a
  · rw [hxa, h]
  · exact hg x fun hxA => hx (Finset.mem_erase.2 ⟨hxa, hxA⟩)

omit [DecidableEq α] in
lemma fixOut_mono {A B : Finset α} (h : A ⊆ B) : fixOut A ≤ fixOut B :=
  fun _ hg x hx => hg x fun hxA => hx (h hxA)

lemma apply_of_mem_erase {A : Finset α} {a : α} {g : Perm α} (hg : g ∈ fixOut (A.erase a)) :
    g a = a := hg a (Finset.notMem_erase a A)

lemma fixOut_pair {a b : α} {g : Perm α} (hg : g ∈ fixOut {a, b}) : g = 1 ∨ g = swap a b := by
  have hb : ∀ {h : Perm α}, h ∈ fixOut {a, b} → h a = a → h = 1 := by
    intro h hh ha
    ext x
    by_cases hx : x = b
    · subst hx
      have h1 := apply_mem hh (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
      rw [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h1 | h1
      · have := h.injective (h1.trans ha.symm); rw [this, ha]; rfl
      · exact h1
    · by_cases hxa : x = a
      · rw [hxa, ha]; rfl
      · exact hh x (by simp [hx, hxa])
  have h1 := apply_mem hg (Finset.mem_insert_self a _)
  rw [Finset.mem_insert, Finset.mem_singleton] at h1
  rcases h1 with h1 | h1
  · exact Or.inl (hb hg h1)
  · right
    have h2 := hb (h := swap a b * g) (Subgroup.mul_mem _ (swap_mem (by simp) (by simp)) hg)
      (by rw [Perm.mul_apply, h1, swap_apply_right])
    have h3 := congrArg (swap a b * ·) h2
    simpa [← mul_assoc] using h3

/-! ### Transpositions -/

/-- The transpositions, and `1`. -/
def swaps (α : Type*) [DecidableEq α] : Set (Perm α) := {g | g = 1 ∨ g.IsSwap}

lemma swaps_inv : ∀ s ∈ swaps α, s⁻¹ ∈ swaps α := by
  rintro s (rfl | ⟨a, b, h, rfl⟩)
  · exact Or.inl inv_one
  · exact Or.inr ⟨a, b, h, swap_inv a b⟩

lemma swaps_conj : ∀ g : Perm α, ∀ s ∈ swaps α, g * s * g⁻¹ ∈ swaps α := by
  rintro g s (rfl | ⟨a, b, h, rfl⟩)
  · exact Or.inl (by simp)
  · refine Or.inr ⟨g a, g b, fun h' => h (g.injective h'), ?_⟩
    rw [Equiv.mul_swap_eq_swap_mul, mul_inv_cancel_right]

lemma ladder_swaps (n : ℕ) : ∀ A : Finset α, A.card = n + 2 → Ladder (swaps α) (fixOut A) := by
  induction n with
  | zero =>
    intro A hA
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hA
    have e : fixOut {a, b} = Subgroup.zpowers (swap a b) := by
      apply le_antisymm
      · intro g hg
        rcases fixOut_pair hg with rfl | rfl
        · exact one_mem _
        · exact Subgroup.mem_zpowers _
      · rw [Subgroup.zpowers_le]; exact swap_mem (by simp) (by simp)
    rw [e]
    refine .base _ (Or.inr ⟨a, b, hab, rfl⟩) fun s _ hs => ?_
    rw [← e] at hs
    rcases fixOut_pair hs with h | rfl
    · exact Or.inl h
    · exact Or.inr rfl
  | succ n ih =>
    intro A hA
    obtain ⟨a, ha⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
    refine .step _ _ (ih (A.erase a) (by rw [Finset.card_erase_of_mem ha]; omega))
      (fixOut_mono (Finset.erase_subset a A)) (fun k hk hkH => ?_) (fun s hs hsK => ?_)
    · have hb : k⁻¹ a ∈ A := apply_mem (inv_mem hk) ha
      have hba : k⁻¹ a ≠ a := fun h => hkH (mem_fixOut_erase hk (by
        rw [Perm.inv_eq_iff_eq] at h; exact h.symm))
      refine ⟨swap a (k⁻¹ a), Or.inr ⟨_, _, hba.symm, rfl⟩, swap_mem ha hb,
        swap a (k⁻¹ a) * k⁻¹, mem_fixOut_erase (mul_mem (swap_mem ha hb) (inv_mem hk)) ?_, ?_⟩
      · rw [Perm.mul_apply, swap_apply_right]
      · rw [inv_mul_cancel_right]
    · rcases hs with rfl | ⟨u, v, huv, rfl⟩
      · exact ⟨1, one_mem _, by simp⟩
      · obtain ⟨w, hw, hwuv⟩ : ∃ w ∈ A, w ∉ ({u, v} : Finset α) := by
          apply Finset.exists_mem_notMem_of_card_lt_card
          have := Finset.card_le_two (a := u) (b := v)
          omega
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwuv
        refine ⟨swap a w, swap_mem ha hw, mem_fixOut_erase
          (mul_mem (mul_mem (swap_mem ha hw) hsK) (inv_mem (swap_mem ha hw))) ?_⟩
        rw [swap_inv, Perm.mul_apply, Perm.mul_apply, swap_apply_left,
          swap_apply_of_ne_of_ne hwuv.1 hwuv.2, swap_apply_right]

omit [DecidableEq α] in
lemma fixOut_univ [Fintype α] : fixOut (Finset.univ : Finset α) = ⊤ :=
  top_unique fun _ _ x hx => absurd (Finset.mem_univ x) hx

/-- **Theorem 5, symmetric groups.** The symmetric group acts transitively on the vertices of a graph
with at least three vertices, and each transposition moves each vertex to a neighbour or fixes it.
Every edge from `x` to `r • x` with `r` a transposition is on a Hamilton cycle. -/
theorem symmetric_cycle_through_edge [Fintype α] {V : Type*} [Fintype V] [DecidableEq V]
    [MulAction (Perm α) V] [MulAction.IsPretransitive (Perm α) V] (h3 : 3 ≤ Fintype.card V)
    {X : SimpleGraph V} (hadj : ∀ s : Perm α, s.IsSwap → ∀ x : V, s • x = x ∨ X.Adj x (s • x))
    {r : Perm α} (hr : r.IsSwap) {x : V} (hrx : r • x ≠ x) :
    ∃ p : X.Walk x x, p.IsHamiltonianCycle ∧ s(x, r • x) ∈ p.edges := by
  have hc : 2 ≤ Fintype.card α := by
    obtain ⟨a, b, hab, -⟩ := hr
    exact Fintype.one_lt_card_iff.2 ⟨a, b, hab⟩
  have h := (ladder_swaps (Fintype.card α - 2) (Finset.univ : Finset α)
    (by rw [Finset.card_univ]; omega)).edgeFull (V := V) (show (1 : Perm α) ∈ swaps α from Or.inl rfl) swaps_inv swaps_conj
  rw [fixOut_univ] at h
  refine h.2.cycle h3 (fun s hs y => ?_) (Or.inr hr) hrx
  rcases hs with rfl | hs
  · exact Or.inl (one_smul _ _)
  · exact hadj s hs y

/-- The symmetric group is generated by transpositions, so one of them moves a point. -/
theorem isHamiltonian_of_symmetric [Fintype α] {V : Type*} [Fintype V] [DecidableEq V]
    [MulAction (Perm α) V] [MulAction.IsPretransitive (Perm α) V] (h3 : 3 ≤ Fintype.card V)
    {X : SimpleGraph V} (hadj : ∀ s : Perm α, s.IsSwap → ∀ x : V, s • x = x ∨ X.Adj x (s • x)) :
    X.IsHamiltonian := by
  obtain ⟨r, hr, x, hrx⟩ : ∃ r : Perm α, r.IsSwap ∧ ∃ x : V, r • x ≠ x := by
    by_contra hc
    push Not at hc
    obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card V)
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (Perm α) x y
    have : (⊤ : Subgroup (Perm α)) ≤ MulAction.stabilizer (Perm α) x := by
      rw [← Perm.closure_isSwap, Subgroup.closure_le]
      exact fun s hs => hc s hs x
    exact hxy (this (Subgroup.mem_top g)).symm
  obtain ⟨p, hp, -⟩ := symmetric_cycle_through_edge h3 hadj hr hrx
  exact fun _ => ⟨x, p, hp⟩

/-! ### 3-cycles -/

section alternating
variable [Fintype α]

/-- The 3-cycles, and `1`. -/
def threes (α : Type*) [Fintype α] [DecidableEq α] : Set (alternatingGroup α) :=
  {g | g = 1 ∨ (g : Perm α).IsThreeCycle}

lemma threes_inv : ∀ s ∈ threes α, s⁻¹ ∈ threes α := by
  rintro s (rfl | h)
  · exact Or.inl inv_one
  · exact Or.inr h.inv

lemma threes_conj : ∀ g : alternatingGroup α, ∀ s ∈ threes α, g * s * g⁻¹ ∈ threes α := by
  rintro g s (rfl | h)
  · exact Or.inl (by simp)
  · right
    have h' : (s : Perm α).cycleType = {3} := h
    show ((g * s * g⁻¹ : alternatingGroup α) : Perm α).cycleType = {3}
    push_cast
    rw [Perm.cycleType_conj, h']

/-- The 3-cycle `c → b → a → c`. -/
def three {a b c : α} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : alternatingGroup α :=
  ⟨swap a b * swap a c, (Perm.isThreeCycle_swap_mul_swap_same h1 h2 h3).mem_alternatingGroup⟩

lemma three_mem {a b c : α} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : three h1 h2 h3 ∈ threes α :=
  Or.inr (Perm.isThreeCycle_swap_mul_swap_same h1 h2 h3)

lemma three_b {a b c : α} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    (three h1 h2 h3 : Perm α) b = a := by
  show swap a b (swap a c b) = a
  rw [swap_apply_of_ne_of_ne h1.symm h3, swap_apply_right]

lemma three_a {a b c : α} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    (three h1 h2 h3 : Perm α) a = c := by
  show swap a b (swap a c a) = c
  rw [swap_apply_left, swap_apply_of_ne_of_ne h2.symm h3.symm]

/-- The even permutations that move only points of `A`. -/
def evenOut (A : Finset α) : Subgroup (alternatingGroup α) :=
  (fixOut A).comap (alternatingGroup α).subtype

lemma mem_evenOut {A : Finset α} {g : alternatingGroup α} :
    g ∈ evenOut A ↔ (g : Perm α) ∈ fixOut A := Iff.rfl

lemma three_mem_evenOut {A : Finset α} {a b c : α} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) : three h1 h2 h3 ∈ evenOut A :=
  mem_evenOut.2 (mul_mem (swap_mem ha hb) (swap_mem ha hc))

lemma even_pair {b c : α} (hbc : b ≠ c) {g : alternatingGroup α} (hg : g ∈ evenOut {b, c}) :
    g = 1 := by
  rcases fixOut_pair (mem_evenOut.1 hg) with h | h
  · exact Subtype.ext h
  · have h1 := Perm.mem_alternatingGroup.1 g.2
    rw [h, Perm.sign_swap hbc] at h1
    exact absurd h1 (by decide)

lemma ladder_threes (n : ℕ) : ∀ A : Finset α, A.card = n + 3 → Ladder (threes α) (evenOut A) := by
  induction n with
  | zero =>
    intro A hA
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hA
    set r := three hab hac hbc with hr
    have hrA : r ∈ evenOut {a, b, c} := three_mem_evenOut _ _ _ (by simp) (by simp) (by simp)
    have h0 : ∀ g ∈ evenOut {a, b, c}, (g : Perm α) a = a → g = 1 := by
      intro g hg h
      refine even_pair hbc (mem_evenOut.2 ?_)
      have := mem_fixOut_erase (mem_evenOut.1 hg) h
      rwa [Finset.erase_insert (by simp [hab, hac])] at this
    -- an element is a power of `r`
    have h1 : ∀ g ∈ evenOut {a, b, c}, g = 1 ∨ g = r ∨ g = r⁻¹ := by
      intro g hg
      have h2 := apply_mem (mem_evenOut.1 hg) (Finset.mem_insert_self a _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h2 | h2 | h2
      · exact Or.inl (h0 g hg h2)
      · right; right
        have := h0 (r * g) (mul_mem hrA hg) (by
          show (r : Perm α) ((g : Perm α) a) = a
          rw [h2]; exact three_b _ _ _)
        exact eq_inv_of_mul_eq_one_right this
      · right; left
        have := h0 (r⁻¹ * g) (mul_mem (inv_mem hrA) hg) (by
          show ((r⁻¹ : alternatingGroup α) : Perm α) ((g : Perm α) a) = a
          rw [h2, InvMemClass.coe_inv, Perm.inv_eq_iff_eq]; exact (three_a _ _ _).symm)
        exact (inv_mul_eq_one.1 this).symm
    have e : evenOut {a, b, c} = Subgroup.zpowers r := by
      apply le_antisymm
      · intro g hg
        rcases h1 g hg with rfl | rfl | rfl
        · exact one_mem _
        · exact Subgroup.mem_zpowers _
        · exact inv_mem (Subgroup.mem_zpowers _)
      · rw [Subgroup.zpowers_le]; exact hrA
    rw [e]
    refine .base _ (three_mem _ _ _) fun s _ hs => ?_
    rw [← e] at hs
    rcases h1 s hs with h | rfl | rfl
    · exact Or.inl h
    · exact Or.inr rfl
    · exact Or.inr (Subgroup.zpowers_inv)
  | succ n ih =>
    intro A hA
    obtain ⟨a, ha⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
    -- a 3-cycle in `A` that takes a given point to `a`
    have ex : ∀ b ∈ A, b ≠ a → ∃ s ∈ threes α, s ∈ evenOut A ∧ (s : Perm α) b = a := by
      intro b hb hba
      obtain ⟨c, hc, hcab⟩ : ∃ c ∈ A, c ∉ ({a, b} : Finset α) := by
        apply Finset.exists_mem_notMem_of_card_lt_card
        have := Finset.card_le_two (a := a) (b := b)
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcab
      exact ⟨three hba.symm (Ne.symm hcab.1) (Ne.symm hcab.2), three_mem _ _ _,
        three_mem_evenOut _ _ _ ha hb hc, three_b _ _ _⟩
    refine .step _ _ (ih (A.erase a) (by rw [Finset.card_erase_of_mem ha]; omega))
      (fun g hg => fixOut_mono (Finset.erase_subset a A) hg) (fun k hk hkH => ?_)
      (fun s hs hsK => ?_)
    · have hk' := mem_evenOut.1 hk
      have hb : (k : Perm α)⁻¹ a ∈ A := apply_mem (inv_mem hk') ha
      have hba : (k : Perm α)⁻¹ a ≠ a := fun h => hkH (mem_evenOut.2 (mem_fixOut_erase hk' (by
        rw [Perm.inv_eq_iff_eq] at h; exact h.symm)))
      obtain ⟨s, h1, h2, h3⟩ := ex _ hb hba
      refine ⟨s, h1, h2, s * k⁻¹, mem_evenOut.2 (mem_fixOut_erase
        (mem_evenOut.1 (mul_mem h2 (inv_mem hk))) ?_), by rw [inv_mul_cancel_right]⟩
      exact h3
    · by_cases hsa : (s : Perm α) a = a
      · exact ⟨1, one_mem _, by simpa using mem_evenOut.2 (mem_fixOut_erase (mem_evenOut.1 hsK) hsa)⟩
      · rcases hs with rfl | hs
        · exact absurd rfl hsa
        obtain ⟨w, hw, hws⟩ : ∃ w ∈ A, w ∉ (s : Perm α).support := by
          apply Finset.exists_mem_notMem_of_card_lt_card
          rw [hs.card_support]; omega
        rw [Perm.notMem_support] at hws
        obtain ⟨k, -, h2, h3⟩ := ex w hw fun h => hsa (h ▸ hws)
        refine ⟨k, h2, mem_evenOut.2 (mem_fixOut_erase
          (mem_evenOut.1 (mul_mem (mul_mem h2 hsK) (inv_mem h2))) ?_)⟩
        show (k : Perm α) ((s : Perm α) ((k : Perm α)⁻¹ a)) = a
        rw [(Perm.inv_eq_iff_eq).2 h3.symm, hws, h3]

/-- **Theorem 5, alternating groups.** The same for alternating groups and 3-cycles. -/
theorem alternating_cycle_through_edge {V : Type*} [Fintype V] [DecidableEq V]
    [MulAction (alternatingGroup α) V] [MulAction.IsPretransitive (alternatingGroup α) V]
    (h3 : 3 ≤ Fintype.card V) {X : SimpleGraph V}
    (hadj : ∀ s : alternatingGroup α, (s : Perm α).IsThreeCycle →
      ∀ x : V, s • x = x ∨ X.Adj x (s • x))
    {r : alternatingGroup α} (hr : (r : Perm α).IsThreeCycle) {x : V} (hrx : r • x ≠ x) :
    ∃ p : X.Walk x x, p.IsHamiltonianCycle ∧ s(x, r • x) ∈ p.edges := by
  have hc : 3 ≤ Fintype.card α := by
    rw [← hr.card_support]; exact Finset.card_le_univ _
  have h := (ladder_threes (Fintype.card α - 3) (Finset.univ : Finset α)
    (by rw [Finset.card_univ]; omega)).edgeFull (V := V)
      (show (1 : alternatingGroup α) ∈ threes α from Or.inl rfl) threes_inv threes_conj
  have e : evenOut (Finset.univ : Finset α) = ⊤ := by
    rw [evenOut, fixOut_univ, Subgroup.comap_top]
  rw [e] at h
  refine h.2.cycle h3 (fun s hs y => ?_) (Or.inr hr) hrx
  rcases hs with rfl | hs
  · exact Or.inl (one_smul _ _)
  · exact hadj s hs y

theorem isHamiltonian_of_alternating {V : Type*} [Fintype V] [DecidableEq V]
    [MulAction (alternatingGroup α) V] [MulAction.IsPretransitive (alternatingGroup α) V]
    (h3 : 3 ≤ Fintype.card V) {X : SimpleGraph V}
    (hadj : ∀ s : alternatingGroup α, (s : Perm α).IsThreeCycle →
      ∀ x : V, s • x = x ∨ X.Adj x (s • x)) : X.IsHamiltonian := by
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card V)
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (alternatingGroup α) x y
  have hc : 3 ≤ Fintype.card α := by
    by_contra hlt
    have : Subsingleton (alternatingGroup α) := by
      refine ⟨fun g h => ?_⟩
      have key : ∀ g : alternatingGroup α, g = 1 := by
        intro g
        have h1 : (g : Perm α).support.card ≤ 2 := (Finset.card_le_univ _).trans (by omega)
        have h2 := Perm.mem_alternatingGroup.1 g.2
        apply Subtype.ext
        by_contra hne
        have h4 := Perm.two_le_card_support_of_ne_one hne
        have h5 : (g : Perm α).IsSwap := Perm.card_support_eq_two.1 (le_antisymm h1 h4)
        rw [h5.sign_eq] at h2
        exact absurd h2 (by decide)
      rw [key g, key h]
    exact hxy (by rw [Subsingleton.elim g 1, one_smul])
  have h := (ladder_threes (Fintype.card α - 3) (Finset.univ : Finset α)
    (by rw [Finset.card_univ]; omega)).edgeFull (V := V)
      (show (1 : alternatingGroup α) ∈ threes α from Or.inl rfl) threes_inv threes_conj
  obtain ⟨r, hr, -, hrx⟩ := exists_move h.1 (y := x) ⟨g, fun a ha => absurd (Finset.mem_univ a) ha,
    hxy.symm⟩
  rcases hr with rfl | hr
  · exact absurd (one_smul _ _) hrx
  obtain ⟨p, hp, -⟩ := alternating_cycle_through_edge h3 hadj hr hrx
  exact fun _ => ⟨x, p, hp⟩

end alternating

end Shifts

#print axioms Shifts.symmetric_cycle_through_edge
#print axioms Shifts.isHamiltonian_of_symmetric
#print axioms Shifts.alternating_cycle_through_edge
#print axioms Shifts.isHamiltonian_of_alternating
#print axioms Shifts.Ladder.edgeFull
