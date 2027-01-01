import SquareNormal.Parity
import Klein.SpanningTree

/-! Spanning trees of the graph of lines, as families of `ab`-cycles. -/

set_option linter.unusedSectionVars false

namespace SquareNormal
open TwoPower (E Tog)
open Klein (Lists exists_lists)
open SimpleGraph Finset
open scoped Classical

universe u
variable {G : Type u} [Group G]

/-- Two lines are joined if an `ab`-cycle meets both. -/
def lineGraph (a b c : G) : SimpleGraph (Line a b c) :=
  SimpleGraph.fromRel fun p q => ∃ g : G, (g : Line a b c) = p ∧ ((g * a : G) : Line a b c) = q

/-- A family of `ab`-cycles that forms a spanning tree of the graph of lines. -/
structure Tree [Fintype G] (a b c : G) (I : Finset ℕ) (g : ℕ → G) : Prop where
  simple : Simple a b I g
  acyclic : ∀ δ : ℕ → ZMod 2, (∀ p : Line a b c, ∑ i ∈ I, ((if (g i : Line a b c) = p then δ i else 0) +
    if ((g i * a : G) : Line a b c) = p then δ i else 0) = 0) → ∀ i ∈ I, δ i = 0
  conn : ∀ x : Line a b c → ZMod 2, (∀ i ∈ I, x (g i) = x (g i * a : G)) → ∀ p q, x p = x q
  card : I.card + 1 = Fintype.card (Line a b c)

namespace Setup
variable {a b c : G} (H : Setup a b c)
include H

local notation "ρ" => b * c
local notation "t" => a * b * a * b

lemma adj {p q : Line a b c} (h : (lineGraph a b c).Adj p q) :
    ∃ g : G, (g : Line a b c) = p ∧ ((g * a : G) : Line a b c) = q := by
  obtain ⟨-, h | ⟨g, h1, h2⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
  · exact h
  · exact ⟨g * a, h2, by rwa [H.raa]⟩

lemma mk_mul {g d : G} (hd : d ∈ D a b c) : ((g * d : G) : Line a b c) = g := by
  rw [eq_comm, QuotientGroup.eq, inv_mul_cancel_left]; exact hd

lemma connected : (lineGraph a b c).Connected := by
  have st : ∀ u s : G, s ∈ ({a, b, c} : Set G) →
      (lineGraph a b c).Reachable (u : Line a b c) ((u * s : G) : Line a b c) := by
    rintro u s (h | h | h) <;> rw [h]
    · by_cases hu : (u : Line a b c) = (u * a : G)
      · rw [← hu]
      · exact ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hu, Or.inl ⟨u, rfl, rfl⟩⟩ :
          (lineGraph a b c).Adj _ _).reachable
    · rw [H.mk_mul H.bD]
    · rw [H.mk_mul H.cD]
  have key : ∀ g : G, (lineGraph a b c).Reachable ((1 : G) : Line a b c) (g : Line a b c) := by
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
  have : Nonempty (Line a b c) := ⟨((1 : G) : Line a b c)⟩
  refine ⟨fun p q => ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
  exact (key g).symm.trans (key h)

/-- From a spanning tree, as a graph, to a family of `ab`-cycles. `Q` is a property of the chosen
representatives that may depend on the edge. -/
lemma tree_of_graph [Fintype G] {T : SimpleGraph (Line a b c)} (hT : T.IsTree)
    (Q : Sym2 (Line a b c) → G → Prop) (hQ : ∀ p q, T.Adj p q →
      ∃ g : G, (g : Line a b c) = p ∧ ((g * a : G) : Line a b c) = q ∧ Q s(p, q) g) :
    ∃ (N : ℕ) (g : ℕ → G) (s t' : ℕ → Line a b c), Lists T N s t' ∧
      (∀ i < N, (g i : Line a b c) = s i ∧ ((g i * a : G) : Line a b c) = t' i ∧ Q s(s i, t' i) (g i)) ∧
      Tree a b c (range N) g := by
  have : Nonempty (Line a b c) := ⟨((1 : G) : Line a b c)⟩
  obtain ⟨N, s, t', h⟩ := exists_lists T
  have h1 : ∀ i, ∃ g : G, i < N →
      (g : Line a b c) = s i ∧ ((g * a : G) : Line a b c) = t' i ∧ Q s(s i, t' i) g := by
    intro i
    by_cases hi : i < N
    · obtain ⟨g, hg⟩ := hQ _ _ (h.adj i hi); exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hi⟩
  choose g hg using h1
  refine ⟨N, g, s, t', h, hg, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj e
    have hi := mem_range.1 hi; have hj := mem_range.1 hj
    refine h.inj i hi j hj ?_
    rw [← (hg i hi).1, ← (hg i hi).2.1, ← (hg j hj).1, ← (hg j hj).2.1]
    rcases e with e | e
    · rw [H.line_eq e, H.line_eq ((H.E_a _ _).2 e)]
    · have e' := (H.E_a _ _).2 e
      rw [H.raa] at e'
      rw [H.line_eq e, H.line_eq e', Sym2.eq_swap]
  · intro δ e i hi
    refine h.acyclic hT.2 δ (fun p => ?_) i (mem_range.1 hi)
    refine (sum_congr rfl fun i hi => ?_).trans (e p)
    have hi := mem_range.1 hi
    rw [(hg i hi).1, (hg i hi).2.1]; congr
  · intro x e p q
    obtain ⟨w⟩ := hT.1.preconnected p q
    induction w with
    | nil => rfl
    | cons k _ ih =>
      refine Eq.trans ?_ ih
      obtain ⟨i, hi, hs⟩ := h.surj _ _ k
      have := e i (mem_range.2 hi)
      rw [(hg i hi).1, (hg i hi).2.1] at this
      rcases Sym2.eq_iff.1 hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [← e1, ← e2, this]
      · rw [← e1, ← e2, this]
  · have e : (range N).image (fun i => s(s i, t' i)) = T.edgeFinset := by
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
    have e2 := card_image_of_injOn (s := range N) (f := fun i => s(s i, t' i)) (fun i hi j hj hij =>
      h.inj i (mem_range.1 (mem_coe.1 hi)) j (mem_range.1 (mem_coe.1 hj)) hij)
    rw [← e2, e]; convert hT.card_edgeFinset

lemma exists_tree [Fintype G] : ∃ (I : Finset ℕ) (g : ℕ → G), Tree a b c I g := by
  obtain ⟨T, hle, hT⟩ := H.connected.exists_isTree_le
  obtain ⟨N, g, _, _, _, _, h⟩ := H.tree_of_graph hT (fun _ _ => True) fun p q hpq => by
    obtain ⟨g, h1, h2⟩ := H.adj (hle hpq)
    exact ⟨g, h1, h2, trivial⟩
  exact ⟨_, g, h⟩

/-- The jumps modulo 2: they are the same along each side and on both sides of a switched `ab`-cycle. -/
lemma jumps {I : Finset ℕ} {g : ℕ → G} [Finite G] (S : Simple a b I g) (f : G → ZMod 2)
    (hf : Good a b c I g f) (ft : ∀ u, f (u * t) = f u) :
    (∀ u, Tog a b I g u → f (u * a * b) - f (u * a) = f (u * b) - f u) ∧
    (∀ x ∈ E a b, ∀ u, f (u * x * b) - f (u * x) = f (u * b) - f u) ∧
    ∀ y : G, ∑ i ∈ I, ((if (g i : Line a b c) = (y : Line a b c) then f (g i * b) - f (g i) else 0) +
      if ((g i * a : G) : Line a b c) = (y : Line a b c) then f (g i * a * b) - f (g i * a) else 0) = 0 := by
  have n1 : (1 : ZMod 2) = -1 := by decide
  have ho : Orient a b c I g (fun _ => (1 : ZMod 2)) :=
    ⟨fun _ => n1, fun _ => n1, fun _ => rfl, fun _ _ => n1⟩
  obtain ⟨s, s0, hs⟩ := H.exists_s
  obtain ⟨i₀, hi₀⟩ := H.ρs_form hs
  obtain ⟨h1, h2, h3⟩ := H.line_sum (e := fun _ => (1 : ZMod 2)) (ω := 0) hf ho (fun _ _ => by simp)
    n1 n1 (fun y => by rw [ft]; simp) S s0 hs hi₀
  simp only [one_mul, mul_zero, sub_zero, CharTwo.neg_eq] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- If there are no jumps, the function is constant on lines. -/
lemma const_line {I : Finset ℕ} {g : ℕ → G} [Finite G] (S : Simple a b I g) (f : G → ZMod 2)
    (hf : Good a b c I g f) (ft : ∀ u, f (u * t) = f u) (J0 : ∀ i ∈ I, f (g i * b) - f (g i) = 0) :
    ∀ d ∈ D a b c, ∀ u, f (u * d) = f u := by
  obtain ⟨h1, h2, -⟩ := H.jumps S f hf ft
  have fb : ∀ u, f (u * b) = f u := by
    intro u
    by_cases hu : Tog a b I g u
    · obtain ⟨i, hi, hu | hu⟩ := hu
      · have := h2 _ hu (g i)
        rw [mul_inv_cancel_left, J0 i hi] at this
        exact sub_eq_zero.1 this
      · have := h2 _ hu (g i * a)
        rw [mul_inv_cancel_left, h1 _ (H.tog_g hi), J0 i hi] at this
        exact sub_eq_zero.1 this
    · exact hf.kb u hu
  intro d hd
  induction hd using Subgroup.closure_induction with
  | mem d hd =>
    intro u
    rcases hd with h | h | h <;> rw [h]
    · exact fb u
    · exact hf.kc u
    · rw [← fb, ← ft u]; simp only [mul_assoc]
  | one => intro u; rw [mul_one]
  | mul d d' _ _ h1 h2 => intro u; rw [← mul_assoc, h2, h1]
  | inv d _ h1 => intro u; rw [← h1, inv_mul_cancel_right]

/-- A function modulo 2 that is constant along the 2-factor of a tree and does not change under `t` is
constant. -/
lemma tree_const [Fintype G] {I : Finset ℕ} {g : ℕ → G} (T : Tree a b c I g) (f : G → ZMod 2)
    (hf : Good a b c I g f) (ft : ∀ u, f (u * t) = f u) : ∀ u v, f u = f v := by
  obtain ⟨h1, h2, h3⟩ := H.jumps T.simple f hf ft
  have J0 : ∀ i ∈ I, f (g i * b) - f (g i) = 0 := by
    refine T.acyclic (fun i => f (g i * b) - f (g i)) fun p => ?_
    have := h3 p.out
    rw [QuotientGroup.out_eq'] at this
    refine Eq.trans ?_ this
    refine sum_congr rfl fun i hi => ?_
    rw [h1 _ (H.tog_g hi)]
  have fD := H.const_line T.simple f hf ft J0
  have fo : ∀ u : G, f (u : Line a b c).out = f u := by
    intro u
    have := fD _ (QuotientGroup.eq.1 (QuotientGroup.out_eq' (u : Line a b c))) (u : Line a b c).out
    rw [mul_inv_cancel_left] at this
    exact this.symm
  have := T.conn (fun p => f p.out) fun i hi => by
    simp only [fo]; exact (hf.ka _ (H.tog_g hi)).symm
  intro u v
  have := this u v
  rwa [fo, fo] at this

/-- The prime 2 does not stand in the way if the number of switched `ab`-cycles has the other parity than
the number of lines. -/
lemma tree_two [Fintype G] {I : Finset ℕ} {g : ℕ → G} (S : Simple a b I g)
    (hcard : ((I.card : ℕ) : ZMod 2) + 1 = (Fintype.card (Line a b c) : ℕ)) (ho : 2 ∣ orderOf t)
    (f : G → ZMod 2) (hf : Good a b c I g f) (ft : ∀ u, f (t * u) = f u + 1) : False := by
  have n1 : (1 : ZMod 2) = -1 := by decide
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hor : Orient a b c I g (fun _ => (1 : ZMod 2)) :=
    ⟨fun _ => n1, fun _ => n1, fun _ => rfl, fun _ _ => n1⟩
  obtain ⟨s, s0, hs⟩ := H.exists_s
  obtain ⟨i₀, hi₀⟩ := H.ρs_form hs
  have hz : ∀ (k : ℕ) u, f (t ^ k * u) = f u + k := by
    intro k
    induction k with
    | zero => intro u; simp
    | succ k ih => intro u; rw [pow_succ', mul_assoc t, ft, ih]; push_cast; ring
  have ft' : ∀ u, f (u * t) = f u + 1 * 1 := by
    intro u
    obtain ⟨k, hk⟩ : ∃ k : ℕ, t ^ k = u * t * u⁻¹ := by
      obtain ⟨j, hj⟩ := H.t_conj u
      rw [hj]
      exact (isOfFinOrder_of_finite t).mem_powers_iff_mem_zpowers.2
        (Subgroup.zpow_mem _ (Subgroup.mem_zpowers t) j)
    obtain ⟨j', hj'⟩ := H.t_conj u⁻¹
    have hodd : ¬ Even (k : ℤ) := by
      intro hev
      have e : t ^ (1 : ℤ) = t ^ (j' * k) := by
        rw [zpow_mul, ← hj', conj_zpow, zpow_natCast, hk]; group
      have := (H.zpow_parity (even_iff_two_dvd.2 ho) e).2 (hev.mul_left j')
      revert this; decide
    have e : u * t = t ^ k * u := by rw [hk]; group
    rw [e, hz]
    obtain ⟨q, hq⟩ := Int.not_even_iff_odd.1 hodd
    have : ((k : ℤ) : ZMod 2) = 1 := by rw [hq]; push_cast; rw [h2]; ring
    rw [Int.cast_natCast] at this; rw [this, mul_one]
  have key := H.total (e := fun _ => (1 : ZMod 2)) (ω := 1) hf hor (fun _ _ => by simp) n1 n1 ft'
    S s0 hs hi₀
  simp only [mul_one, sum_const, card_univ, nsmul_eq_mul] at key
  rcases Nat.even_or_odd (Fintype.card (Line a b c)) with ⟨q, hq⟩ | hodd
  · rw [hq] at key hcard; push_cast at key hcard
    have : (1 : ZMod 2) = 0 := by linear_combination hcard - key + (i₀ : ZMod 2) * q * h2 + q * h2
    exact absurd this (by decide)
  · obtain ⟨m, hm⟩ := H.odd_i₀ hs hi₀ (even_iff_two_dvd.2 ho) hodd
    obtain ⟨q, hq⟩ := hodd
    rw [hq] at hcard
    rw [hq, hm] at key; push_cast at key hcard
    have : (1 : ZMod 2) = 0 := by linear_combination key - hcard - (2 * m * q + m + 2 * q) * h2
    exact absurd this (by decide)

end Setup
end SquareNormal
