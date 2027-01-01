import ReflCubic.Geo4
import ReflCubic.Tree4

/-! The 2-factor of the curve through `P₀` and `P₁` satisfies the conditions of `ReflCubic.Bag4`, if `|bc| ≥ 15` is odd,
`r = (cb)ⁿ b` with `n` prime to `|bc|`, and two points on a common hexagon have at most four common neighbours. -/

namespace ReflCubic

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset ReflMap
open ReflFine hiding Sy toSy exists_forest
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open HardCase.Pts (cr)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable [Fintype G]
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n)
include H I xa xb xc E

/-- **The cut bound for six points.** -/
lemma cut_six (hD : Nat.card D = 2 * orderOf (c * b)) (h15 : 15 ≤ orderOf (c * b)) (A : Finset (G ⧸ D))
    (h2 : 6 ≤ A.card) (h3 : 6 ≤ Aᶜ.card) : 4 * orderOf (c * b) ≤ (crs (trh a b D) A).card := by
  have hm : 0 < orderOf (c * b) := orderOf_pos _
  have key : 24 * orderOf (c * b) ≤ cr a b D A := by
    refine H.cut_general (k := 6) (by norm_num) ?_ ?_ A h2 (h3.trans (le_of_eq (by congr!)))
    · rw [hD]; omega
    · intro B b1 _ b3
      have h1 : 2 * cr a b D B + ∑ p ∈ B, ∑ q ∈ B.erase p, Pts.cod a b D p q =
          2 * (B.card * (3 * Nat.card D)) := by convert H.cr_pairs B
      have h4 : ∀ p ∈ B, ∑ q ∈ B.erase p, Pts.cod a b D p q ≤ 12 * (B.card - 1) := by
        intro p hp
        rw [← card_erase_of_mem hp, mul_comm, ← smul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun q hq => ?_
        have h4 := H.codeg_le p q (mem_erase.1 hq).1.symm
        rw [nbrs_eq H E hD, hD] at h4
        refine Nat.le_of_mul_le_mul_left ?_ hm
        calc _ ≤ 2 * (3 * (2 * orderOf (c * b))) := h4
          _ = _ := by ring
      have h5 := sum_le_card_nsmul B _ (12 * (B.card - 1)) h4
      rw [hD] at h1
      rw [smul_eq_mul] at h5
      generalize B.card = x at *
      have b4 : x ≤ 10 := by omega
      interval_cases x <;> omega
  have h4 := cr_le_lines H E A
  change _ ≤ (crs (trh a b D) A).card * 6 at h4
  omega

lemma mem_nbs_iff {p q : G ⧸ D} : q ∈ nbs (trh a b D) p ↔ Nb a D p q := by
  rw [mem_nbs]
  constructor
  · rintro ⟨h, t, h1, h2⟩
    exact nb_of_on H h.symm (mem_trh.1 h1) (mem_trh.1 h2)
  · intro h
    refine ⟨?_, on_line H h⟩
    obtain ⟨y, rfl, rfl⟩ := h
    exact (H.ne1 y).symm

variable (R : Ring a b c D χ g i neg)
include R

/-- A bag off the curve. -/
lemma bag_case {p : G ⧸ D} (hp : p ∉ Cf a b c D g i neg) :
    (∃ s, Cm a b c D g i s ∧ bagC a b c D g i neg s = bagC a b c D g i neg p) ∨
    ((fb (bagC a b c D g i neg) (bagC a b c D g i neg p)).card ≤ 2 ∧
      ∀ q, bagC a b c D g i neg q = bagC a b c D g i neg p → q = p ∨ Bd a b c D g i p q) := by
  by_cases h : ∃ s, Cm a b c D g i s ∧ bagC a b c D g i neg s = bagC a b c D g i neg p
  · exact Or.inl h
  right
  push Not at h
  have hpC : ¬ OnC a b c D g i neg p := fun h' => hp (mem_Cf.2 h')
  have f : ∀ q, bagC a b c D g i neg q = bagC a b c D g i neg p → q = p ∨ Bd a b c D g i p q := by
    intro q hq
    rcases (ch_iff H I xa xb xc E R hpC).1 hq with h1 | h1 | ⟨s, hs, h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
    · exact absurd ((ch_iff H I xa xb xc E R hpC).2 (Or.inr (Or.inl h1))) (h s hs)
  have key : ∀ q q', Bd a b c D g i p q → Bd a b c D g i p q' → q' = q := fun q q' h1 h2 => by
    by_contra hne
    exact h p (cm_of H xb xc E R h1 h2 hne) rfl
  refine ⟨?_, f⟩
  by_contra h
  push Not at h
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.1 h
  rcases f x (mem_fb.1 hx) with h1 | h1 <;> rcases f y (mem_fb.1 hy) with h2 | h2 <;> rcases f z (mem_fb.1 hz) with h3 | h3
  · exact hxy (h1.trans h2.symm)
  · exact hxy (h1.trans h2.symm)
  · exact hxz (h1.trans h3.symm)
  · exact hyz (key _ _ h3 h2)
  · exact hyz (h2.trans h3.symm)
  · exact hxz (key _ _ h3 h1)
  · exact hxy (key _ _ h2 h1)
  · exact hxy (key _ _ h2 h1)

/-- The bag of a point in both bands. -/
lemma bag_J {s : G ⧸ D} (h : Cm a b c D g i s) : ∃ q q', BK a b c D g i 0 s q ∧ BK a b c D g i 1 s q' ∧
    s ≠ q ∧ s ≠ q' ∧ q ≠ q' ∧ fb (bagC a b c D g i neg) (bagC a b c D g i neg s) = {s, q, q'} := by
  obtain ⟨q, hq⟩ := h 0
  obtain ⟨q', hq'⟩ := h 1
  have hoff := hq.off H xb xc E R
  refine ⟨q, q', hq, hq', Bd.ne (g := g) (i := i) H ⟨0, hq⟩, Bd.ne (g := g) (i := i) H ⟨1, hq'⟩, ?_, ?_⟩
  · rintro rfl
    refine no_rg H xa xb xc E R ⟨0, hq⟩ h fun k => ?_
    rcases t2 0 k with rfl | rfl
    exacts [⟨s, hq.symm⟩, ⟨s, hq'.symm⟩]
  · ext x
    rw [mem_fb, ch_iff H I xa xb xc E R hoff, mem_insert, mem_insert, mem_singleton]
    constructor
    · rintro (rfl | ⟨k, h1⟩ | ⟨s, hs, h1, -⟩)
      · exact Or.inl rfl
      · rcases t2 0 k with rfl | rfl
        · exact Or.inr (Or.inl (h1.uniq H xb xc E R hq))
        · exact Or.inr (Or.inr (h1.uniq H xb xc E R hq'))
      · exact absurd hs (no_rg H xa xb xc E R h1 h)
    · rintro (rfl | rfl | rfl)
      exacts [Or.inl rfl, Or.inr (Or.inl ⟨0, hq⟩), Or.inr (Or.inl ⟨1, hq'⟩)]

lemma Mt_sub : Mt (bagC a b c D g i neg) (Cf a b c D g i neg) ⊆ Mf a b c D g i 0 ∪ Mf a b c D g i 1 := by
  intro p hp
  obtain ⟨-, hp, q, hq, h⟩ := mem_filter.1 hp
  rcases (ch_iff H I xa xb xc E R fun h' => hp (mem_Cf.2 h')).1 h with h | h | ⟨s, -, h, -⟩
  exacts [absurd h hq, mem_M.2 ⟨q, h⟩, mem_M.2 ⟨s, h⟩]

/-- **A pole** has most of its neighbours on the curve and in the bands. -/
lemma pole_nbs (hD : Nat.card D = 2 * orderOf (c * b)) (hn : Nat.Coprime n (orderOf (c * b)))
    (h4 : (Cf a b c D g i neg).card = 4) (k : ZMod 2) :
    (nbs (trh a b D) (g k : G ⧸ D) \ (Cf a b c D g i neg ∪ Mt (bagC a b c D g i neg) (Cf a b c D g i neg))).card +
      2 * (i 0 + 1) + 1 ≤ orderOf (c * b) := by
  set M := toMap H I xa xb xc E hD hn
  set U := Cf a b c D g i neg ∪ Mt (bagC a b c D g i neg) (Cf a b c D g i neg) with hU
  have ik : i k = i 0 := by rcases t2 0 k with rfl | rfl; exacts [rfl, by have := R.si 0; rwa [zero_add] at this ⊢]
  have hkC : (g k : G ⧸ D) ∈ Cf a b c D g i neg := mem_Cf.2 (Or.inl ⟨k, rfl⟩)
  have h1 : Mf a b c D g i k ∪ (Cf a b c D g i neg).erase (g k : G ⧸ D) ⊆ nbs (trh a b D) (g k : G ⧸ D) ∩ U := by
    intro p hp
    rcases mem_union.1 hp with hp | hp
    · obtain ⟨q, hq⟩ := mem_Mf.1 hp
      have hoff := hq.off H xb xc E R
      refine mem_inter.2 ⟨(mem_nbs_iff H I xa xb xc E).2 (hq.nbr H xb xc E R), mem_union_right _
        (mem_filter.2 ⟨mem_univ _, fun h => hoff (mem_Cf.1 h), q, (Bd.ne (g := g) (i := i) H ⟨k, hq⟩).symm, ?_⟩)⟩
      exact (ch_iff H I xa xb xc E R hoff).2 (Or.inr (Or.inl ⟨k, hq⟩))
    · obtain ⟨hne, hp⟩ := mem_erase.1 hp
      refine mem_inter.2 ⟨(mem_nbs_iff H I xa xb xc E).2 ?_, mem_union_left _ hp⟩
      rcases mem_Cf.1 hp with ⟨l, rfl⟩ | ⟨l, hl, rfl⟩
      · rcases t2 k l with rfl | rfl
        · exact absurd rfl hne
        · exact ReflDense.nb_P H R k |> fun h => by first | exact h | exact nb_symm H h
      · rcases t2 k l with rfl | rfl
        · exact nb_of_on H hne.symm (onP2 H l (i l + 1)) (On.nb H _ true)
        · have e := next_n H R hl
          rw [(u1 k).2] at e
          rw [← e]
          exact nb_of_on H (nb_ne' H _ false) (On.nb H _ false) (On.nb H _ true)
  have h2 := card_le_card h1
  rw [card_union_of_disjoint, card_Mf H xa xb xc E R, card_erase_of_mem hkC, h4, ik] at h2
  · have h3 := card_sdiff_add_card_inter (nbs (trh a b D) (g k : G ⧸ D)) U
    rw [M.card_nbs] at h3
    omega
  · rw [disjoint_left]
    intro p h5 h6
    exact Mf_off H xa xb xc E R h5 (mem_Cf.1 (mem_of_mem_erase h6))

/-- **The bags.** -/
theorem toBag4 [Fintype (Cyl a b c g i neg)] (hL : ColCommon a D 4) (hD : Nat.card D = 2 * orderOf (c * b)) (hn : Nat.Coprime n (orderOf (c * b)))
    (ho : Odd (orderOf (c * b))) (h15 : 15 ≤ orderOf (c * b)) (h3κ : 3 * (i 0 + 1) ≠ orderOf (c * b)) :
    Bag4 (trh a b D) (bagC a b c D g i neg) (Cf a b c D g i neg) (orderOf (c * b)) (i 0 + 1) := by
  have M := toMap H I xa xb xc E hD hn
  have cM : ∀ k, (Mf a b c D g i k).card = 2 * i k := card_Mf H xa xb xc E R
  have c0 := cM 0
  have c1 := cM 1
  have si : i 1 = i 0 := by have := R.si 0; rwa [zero_add] at this
  have w0 := R.wide 0
  have cJ := card_J2 H I xa xb xc E R hL
  have cU := card_union_add_card_inter (Mf a b c D g i 0) (Mf a b c D g i 1)
  have hT : (Tb (bagC a b c D g i neg) (Cf a b c D g i neg)).card ≤ (Mf a b c D g i 0 ∩ Mf a b c D g i 1).card := by
    refine (card_le_card (t := (Mf a b c D g i 0 ∩ Mf a b c D g i 1).image (bagC a b c D g i neg)) fun v hv => ?_).trans
      card_image_le
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hv
    obtain ⟨p, rfl⟩ := bagC_surj H I xa xb xc E R v
    have hp : p ∉ Cf a b c D g i neg := fun hp => h1 (by
      ext q; rw [mem_fb, bagC_on H I xa xb xc E R (mem_Cf.1 hp), mem_Cf])
    rcases bag_case H I xa xb xc E R hp with ⟨s, hs, h3⟩ | ⟨h3, -⟩
    · exact mem_image.2 ⟨s, mem_J.2 hs, h3⟩
    · omega
  have hMt := card_le_card (Mt_sub H I xa xb xc E R)
  have Cb : ∀ p ∈ Cf a b c D g i neg, fb (bagC a b c D g i neg) (bagC a b c D g i neg p) = Cf a b c D g i neg := by
    intro p hp; ext q
    rw [mem_fb, bagC_on H I xa xb xc E R (mem_Cf.1 hp), mem_Cf]
  refine ⟨M, h15, ho, cut_six H I xa xb xc E hD h15, ?_, bagC_surj H I xa xb xc E R, Cb, card_C H I xa xb xc E R,
    fun v => ?_, fun p q hpq h hp h2 => ?_, fun v hv => ?_, by omega, by omega, by omega, h3κ, fun h4 => ?_⟩
  · -- the neighbours of two points
    have h1 := card_union_add_card_inter (nbs (trh a b D) ((1 : G) : G ⧸ D)) (nbs (trh a b D) ((1 * a : G) : G ⧸ D))
    rw [M.card_nbs, M.card_nbs] at h1
    have h2 : (nbs (trh a b D) ((1 : G) : G ⧸ D) ∩ nbs (trh a b D) ((1 * a : G) : G ⧸ D)).card ≤ 4 := by
      refine le_trans (card_le_card fun q hq => ?_) (cnb_le hL (p := ((1 : G) : G ⧸ D)) (q := ((1 * a : G) : G ⧸ D))
        ⟨1, rfl, rfl⟩)
      obtain ⟨h3, h4⟩ := mem_inter.1 hq
      exact mem_cnb.2 ⟨(mem_nbs_iff H I xa xb xc E).1 h3, (mem_nbs_iff H I xa xb xc E).1 h4⟩
    have h3 := card_le_univ (nbs (trh a b D) ((1 : G) : G ⧸ D) ∪ nbs (trh a b D) ((1 * a : G) : G ⧸ D))
    omega
  · obtain ⟨p, rfl⟩ := bagC_surj H I xa xb xc E R v
    by_cases hp : p ∈ Cf a b c D g i neg
    · exact Or.inl (Cb p hp)
    right
    rcases bag_case H I xa xb xc E R hp with ⟨s, hs, h3⟩ | ⟨h3, -⟩
    · obtain ⟨q, q', -, -, -, -, -, e⟩ := bag_J H I xa xb xc E R hs
      rw [← h3, e]; exact card_le_three
    · omega
  · rcases bag_case H I xa xb xc E R hp with ⟨s, hs, h3⟩ | ⟨-, h3⟩
    · obtain ⟨q, q', -, -, n1, n2, n3, e⟩ := bag_J H I xa xb xc E R hs
      rw [← h3, e, card_insert_of_notMem (by simp [n1, n2]), card_pair n3] at h2
      omega
    · rcases h3 q h.symm with h1 | ⟨k, h1⟩
      · exact absurd h1.symm hpq
      · exact on_line H (BK.nb H I xa xb xc E R h1)
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hv
    obtain ⟨p, rfl⟩ := bagC_surj H I xa xb xc E R v
    have hp : p ∉ Cf a b c D g i neg := fun hp => h1 (Cb p hp)
    rcases bag_case H I xa xb xc E R hp with ⟨s, hs, h3⟩ | ⟨h3, -⟩
    swap
    · omega
    obtain ⟨q, q', hq, hq', n1, n2, n3, e⟩ := bag_J H I xa xb xc E R hs
    refine ⟨s, q, q', n1, n2, n3, by rw [← h3, e], on_line H (BK.nb H I xa xb xc E R hq),
      on_line H (BK.nb H I xa xb xc E R hq'), ?_⟩
    by_cases hqq : ∃ t, q ∈ trh a b D t ∧ q' ∈ trh a b D t
    swap
    · exact Or.inr hqq
    left
    obtain ⟨t, t1, t2⟩ := hqq
    have hnb := nb_of_on H n3 (mem_trh.1 t1) (mem_trh.1 t2)
    obtain ⟨j, t, j0, jl, e1, e2⟩ := hq
    obtain ⟨j', t', j0', jl', e1', e2'⟩ := hq'
    have hop : t' = !t := opp H xa xb xc E R (k := 0) j0 jl j0' jl' (e1.symm.trans e1')
    subst hop
    cases t
    · exact triple_hx H xa xb xc E R hL ho (k := 0) j0 jl j0' jl' e1 e2 e1' e2' hnb
    · obtain ⟨t, ht⟩ := triple_hx H xa xb xc E R hL ho (k := 1) j0' jl' j0 jl e1' e2' e1 e2 (nb_symm H hnb)
      exact ⟨t, by rw [ht, Finset.pair_comm]⟩
  · refine ⟨(g 0 : G ⧸ D), mem_Cf.2 (Or.inl ⟨0, rfl⟩), (g 1 : G ⧸ D), mem_Cf.2 (Or.inl ⟨1, rfl⟩),
      fun h => absurd (R.inj _ _ h) (by decide), pole_nbs H I xa xb xc E R hD hn h4 0, pole_nbs H I xa xb xc E R hD hn h4 1⟩

/-- **The tree.** -/
theorem tree4 (hL : ColCommon a D 4) (hD : Nat.card D = 2 * orderOf (c * b)) (hn : Nat.Coprime n (orderOf (c * b)))
    (ho : Odd (orderOf (c * b))) (h15 : 15 ≤ orderOf (c * b)) (h3κ : 3 * (i 0 + 1) ≠ orderOf (c * b))
    (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) S ∧ 2 * S.card + 1 ≤ Nat.card (Cyl a b c g i neg) ∧
      ∀ e ∈ S, ∀ e' ∈ S, hx a b e = hx a b e' → e = e' := by
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hodd := odd_cycles H I xa xb xc E R hv
  rw [Nat.card_eq_fintype_card] at hodd
  obtain ⟨S, hS, hc⟩ := Four.exists_forest (toBag4 H I xa xb xc E R hL hD hn ho h15 h3κ) (by convert hodd)
  exact ReflChain.tree_of H I xa xb xc E R (ReflChain.all_of_forest hS (by convert hc)) (by
    rw [hc])

end

end ReflCubic
