import TwoPower.Core
import Klein.General

/-! The theorem: if `a * b * a ∈ ⟨b, c⟩` and `a * b` has order a power of two, there is a Hamilton
cycle. -/

set_option linter.unusedSectionVars false

namespace TwoPower
open Klein (Line lineGraph Lists two exists_lists dihedral)
open SimpleGraph Finset
open scoped Classical

universe u
variable {G : Type u} [Group G]

namespace Setup
variable {a b c : G} {j : ℤ} (H : Setup a b c j)
include H

lemma adj {p q : Line b c} (h : (lineGraph a b c).Adj p q) :
    ∃ g : G, (g : Line b c) = p ∧ ((g * a : G) : Line b c) = q := by
  obtain ⟨-, h | ⟨g, h1, h2⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
  · exact h
  · exact ⟨g * a, h2, by rwa [H.raa]⟩

lemma mk_mul {g d : G} (hd : d ∈ Subgroup.closure ({b, c} : Set G)) :
    ((g * d : G) : Line b c) = g := by
  rw [eq_comm, QuotientGroup.eq, inv_mul_cancel_left]; exact hd

lemma connected : (lineGraph a b c).Connected := by
  have st : ∀ u s : G, s ∈ ({a, b, c} : Set G) →
      (lineGraph a b c).Reachable (u : Line b c) ((u * s : G) : Line b c) := by
    rintro u s (h | h | h) <;> rw [h]
    · exact ((SimpleGraph.fromRel_adj _ _ _).2 ⟨H.line_ne u, Or.inl ⟨u, rfl, rfl⟩⟩ :
        (lineGraph a b c).Adj _ _).reachable
    · rw [H.mk_mul H.b_mem]
    · rw [H.mk_mul H.c_mem]
  have key : ∀ g : G, (lineGraph a b c).Reachable ((1 : G) : Line b c) (g : Line b c) := by
    intro g
    have : g ∈ Subgroup.closure ({a, b, c} : Set G) := H.gen ▸ Subgroup.mem_top g
    induction this using Subgroup.closure_induction_right with
    | one => rfl
    | mul_right u _ s hs ih => exact ih.trans (st u s hs)
    | mul_inv_cancel u _ s hs ih =>
      refine ih.trans ?_
      have := st (u * s⁻¹) s hs
      rw [inv_mul_cancel_right] at this
      exact this.symm
  have : Nonempty (Line b c) := ⟨((1 : G) : Line b c)⟩
  refine ⟨fun p q => ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
  exact (key g).symm.trans (key h)

lemma exists_tree [Fintype G] : ∃ (I : Finset ℕ) (g : ℕ → G), Tree a b c I g := by
  obtain ⟨T, hle, hT⟩ := H.connected.exists_isTree_le
  have : Nonempty (Line b c) := ⟨((1 : G) : Line b c)⟩
  obtain ⟨N, s, t, h⟩ := exists_lists T
  have h1 : ∀ i, ∃ g : G, i < N → (g : Line b c) = s i ∧ ((g * a : G) : Line b c) = t i := by
    intro i
    by_cases hi : i < N
    · obtain ⟨g, hg⟩ := H.adj (hle (h.adj i hi)); exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hi⟩
  choose g hg using h1
  refine ⟨range N, g, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj e
    have hi := mem_range.1 hi; have hj := mem_range.1 hj
    rw [(hg i hi).1, (hg i hi).2, (hg j hj).1, (hg j hj).2] at e
    exact h.inj i hi j hj (Sym2.eq_iff.2 e)
  · intro δ e i hi
    refine h.acyclic hT.2 δ (fun p => ?_) i (mem_range.1 hi)
    refine (sum_congr rfl fun i hi => ?_).trans (e p)
    have hi := mem_range.1 hi
    rw [(hg i hi).1, (hg i hi).2]; congr
  · have e : (range N).image (fun i => s(s i, t i)) = T.edgeFinset := by
      ext x
      induction x using Sym2.ind with
      | _ u v =>
        rw [mem_image, mem_edgeFinset, mem_edgeSet]
        constructor
        · rintro ⟨i, hi, hx⟩
          rw [← mem_edgeSet, ← hx]; exact h.adj i (mem_range.1 hi)
        · intro huv
          obtain ⟨i, hi, hx⟩ := h.surj u v huv
          exact ⟨i, mem_range.2 hi, hx⟩
    have e2 := card_image_of_injOn (s := range N) (f := fun i => s(s i, t i)) (fun i hi j hj hij =>
      h.inj i (mem_range.1 (mem_coe.1 hi)) j (mem_range.1 (mem_coe.1 hj)) hij)
    rw [← e2, e, Nat.card_eq_fintype_card]; convert hT.card_edgeFinset
  · intro x e p q
    obtain ⟨w⟩ := hT.1.preconnected p q
    induction w with
    | nil => rfl
    | cons k _ ih =>
      refine Eq.trans ?_ ih
      obtain ⟨i, hi, hs⟩ := h.surj _ _ k
      have := e i (mem_range.2 hi)
      rw [(hg i hi).1, (hg i hi).2] at this
      rcases Sym2.eq_iff.1 hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [← e1, ← e2, this]
      · rw [← e1, ← e2, this]

/-- The 2-factor: all `c`-edges, the `a`-edges of switched `ab`-cycles, the other `b`-edges. -/
def factor (H : Setup a b c j) (I : Finset ℕ) (g : ℕ → G) : SimpleGraph G where
  Adj u v := v = u * c ∨ (Tog a b I g u ∧ v = u * a) ∨ (¬ Tog a b I g u ∧ v = u * b)
  symm := ⟨by
    rintro u v (rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact Or.inl (H.rcc u).symm
    · exact Or.inr (Or.inl ⟨(H.tog_a u).2 h, (H.raa u).symm⟩)
    · exact Or.inr (Or.inr ⟨fun h' => h ((H.tog_E H.bE u).1 h'), (H.rbb u).symm⟩)⟩
  loopless := ⟨fun u h => by
    rcases h with h | ⟨-, h⟩ | ⟨-, h⟩
    · exact H.c1 (by simpa using h.symm)
    · have h1 : a = 1 := by simpa using h.symm
      exact H.aD (h1 ▸ Subgroup.one_mem _)
    · exact H.b1 (by simpa using h.symm)⟩

theorem ham [Fintype G] {m : ℕ} (hm : (a * b * a * b) ^ 2 ^ m = 1) (hbc : b ≠ c) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨I, g, T⟩ := H.exists_tree
  have hac : a ≠ c := fun h => H.aD (h ▸ H.c_mem)
  refine Zigzag.ham_of_factor (H.factor I g) _ ?_ ?_ ?_
  · intro u v h
    have hne := h.ne
    rcases h with h | ⟨-, h⟩ | ⟨-, h⟩ <;> refine (SimpleGraph.mulCayley_adj' _ _ _).2 ⟨hne, ?_⟩
    exacts [⟨c, by simp, Or.inl h.symm⟩, ⟨a, by simp, Or.inl h.symm⟩, ⟨b, by simp, Or.inl h.symm⟩]
  · intro u
    by_cases hu : Tog a b I g u
    · have : (H.factor I g).neighborSet u = {u * c, u * a} := by
        ext v; simp [SimpleGraph.mem_neighborSet, factor, hu]
      rw [this, Set.ncard_pair fun h => hac (mul_left_cancel h).symm]
    · have : (H.factor I g).neighborSet u = {u * c, u * b} := by
        ext v; simp [SimpleGraph.mem_neighborSet, factor, hu]
      rw [this, Set.ncard_pair fun h => hbc (mul_left_cancel h).symm]
  · intro v
    set F := H.factor I g
    have step : ∀ u w, F.Adj u w → (if F.Reachable 1 w then (1 : ZMod 2) else 0) =
        if F.Reachable 1 u then 1 else 0 := by
      intro u w h
      have : F.Reachable 1 w ↔ F.Reachable 1 u :=
        ⟨fun h' => h'.trans h.symm.reachable, fun h' => h'.trans h.reachable⟩
      simp only [this]
    have := H.const T hm (fun u => if F.Reachable 1 u then (1 : ZMod 2) else 0)
      ⟨fun u => step _ _ (Or.inl rfl), fun u hu => step _ _ (Or.inr (Or.inl ⟨hu, rfl⟩)),
      fun u hu => step _ _ (Or.inr (Or.inr ⟨hu, rfl⟩))⟩ 1 v
    by_contra hv
    simp [hv] at this

end Setup

/-- **Theorem.** Let a finite group be generated by involutions `a, b, c` with
`a * b * a ∈ ⟨b, c⟩`, and let the order of `a * b` be a power of two. Then its Cayley graph for
`a, b, c` has a Hamilton cycle. -/
theorem hamilton [Fintype G] (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2)
    (hc : orderOf c = 2) (hbc : b ≠ c) (hg : Subgroup.closure ({a, b, c} : Set G) = ⊤)
    (hD : a * b * a ∈ Subgroup.closure ({b, c} : Set G)) (m : ℕ) (hm : orderOf (a * b) = 2 ^ m) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have sq : ∀ x : G, orderOf x = 2 → x * x = 1 ∧ x ≠ 1 := fun x hx =>
    ⟨by rw [← pow_two, ← hx, pow_orderOf_eq_one], fun h1 => by rw [h1, orderOf_one] at hx; omega⟩
  obtain ⟨aa, a1⟩ := sq a ha
  obtain ⟨bb, b1⟩ := sq b hb
  obtain ⟨cc, c1⟩ := sq c hc
  by_cases haD : a ∈ Subgroup.closure ({b, c} : Set G)
  · refine dihedral _ bb cc b1 c1 hbc ?_ (by simp) (by simp)
    rw [eq_top_iff, ← hg, Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    exacts [haD, Subgroup.subset_closure (by simp), Subgroup.subset_closure (by simp)]
  have bi : b⁻¹ = b := inv_eq_of_mul_eq_one_left bb
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_left cc
  have ρb : ∀ k : ℤ, (b * c) ^ k * b = b * (b * c) ^ (-k) := by
    intro k
    have h1 : b * (b * c) * b⁻¹ = (b * c)⁻¹ := by
      rw [mul_inv_rev, bi, ci, ← mul_assoc, bb, one_mul]
    have h2 : b * (b * c) ^ (-k) * b⁻¹ = (b * c) ^ k := by
      rw [← conj_zpow, h1, inv_zpow, zpow_neg, inv_inv]
    rw [← h2, inv_mul_cancel_right]
  obtain ⟨j, hj | hj⟩ := form (m := 1) bb ρb (by rw [zpow_one, ← mul_assoc, bb, one_mul]) hD
  · -- `a * b * a` is the half turn of `⟨b, c⟩`
    have h1 : orderOf (a * b * a) = 2 := by
      have : a * b * a = a * b * a⁻¹ := by rw [inv_eq_of_mul_eq_one_left aa]
      rw [this, ← MulAut.conj_apply, MulEquiv.orderOf_eq, hb]
    have h2 : orderOf (b * c) ≠ 0 := (orderOf_pos _).ne'
    have hmem : a * b * a ∈ Subgroup.zpowers (b * c) := ⟨j, hj.symm⟩
    obtain ⟨r, hr⟩ : 2 ∣ orderOf (b * c) := h1 ▸ orderOf_dvd_of_mem_zpowers hmem
    refine Klein.hamilton_all a b c r ha hb hc hg hr ?_
    obtain ⟨k, hk⟩ := (isOfFinOrder_of_finite (b * c)).mem_powers_iff_mem_zpowers.2 hmem
    simp only at hk
    have h3 : (b * c) ^ (k * 2) = 1 := by rw [pow_mul, hk, ← h1, pow_orderOf_eq_one]
    have h4 := orderOf_dvd_of_pow_eq_one h3
    rw [hr, mul_comm k 2] at h4
    obtain ⟨l, rfl⟩ := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h4
    rcases Nat.even_or_odd' l with ⟨q, rfl | rfl⟩
    · rw [show r * (2 * q) = 2 * r * q by ring, pow_mul, ← hr, pow_orderOf_eq_one, one_pow] at hk
      rw [← hk, orderOf_one] at h1; omega
    · rw [← hk, show r * (2 * q + 1) = 2 * r * q + r by ring, pow_add, pow_mul, ← hr,
        pow_orderOf_eq_one, one_pow, one_mul]
  · refine Setup.ham (m := m) ⟨aa, bb, cc, b1, c1, hj, haD, hg⟩ ?_ hbc
    rw [show a * b * a * b = (a * b) ^ 2 by rw [pow_two]; simp only [mul_assoc], ← pow_mul,
      mul_comm, pow_mul, ← hm, pow_orderOf_eq_one, one_pow]

end TwoPower
#print axioms TwoPower.hamilton
