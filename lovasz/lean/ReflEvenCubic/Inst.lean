import ReflCubic.Inst4
import ReflEvenCubic.Geo
import ReflEvenCubic.Tree

/-! The 2-factor of the curve through `P₀` and `P₁` satisfies the conditions of `ReflEvenCubic.Bag6`, if `|bc| ≥ 15`, even or odd,
`r = (cb)ⁿ b` with `n` prime to `|bc|`, half of `|bc|` is not a period of the solutions, and two points on a common hexagon have at
most four common neighbours. -/

namespace ReflEvenCubic

set_option linter.unusedSectionVars false

open ReflCubic
open HardCase hiding pt
open OddOrders hiding pt
open PathTheorem CoreLoop ShortChains Finset ReflMap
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

variable (R : Ring a b c D χ g i neg)
include R

/-- **A pole** has most of its neighbours on the curve and in the bands. -/
lemma pole_nbs' (hD : Nat.card D = 2 * orderOf (c * b)) (hn : Nat.Coprime n (orderOf (c * b))) (k : ZMod 2) :
    (nbs (trh a b D) (g k : G ⧸ D) \ (Cf a b c D g i neg ∪ Mt (bagC a b c D g i neg) (Cf a b c D g i neg))).card +
      2 * (i 0 + 1) + (Cf a b c D g i neg).card ≤ orderOf (c * b) + 3 := by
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
  rw [card_union_of_disjoint, card_Mf H xa xb xc E R, card_erase_of_mem hkC, ik] at h2
  · have h3 := card_sdiff_add_card_inter (nbs (trh a b D) (g k : G ⧸ D)) U
    rw [M.card_nbs] at h3
    omega
  · rw [disjoint_left]
    intro p h5 h6
    exact Mf_off H xa xb xc E R h5 (mem_Cf.1 (mem_of_mem_erase h6))

/-- **The bags.** -/
theorem toBag6 [Fintype (Cyl a b c g i neg)] (hL : ColCommon a D 4) (hD : Nat.card D = 2 * orderOf (c * b)) (hn : Nat.Coprime n (orderOf (c * b)))
    (hper : Even (orderOf (c * b)) → ¬ ReflShift.Per (c * b) (a * r) ((orderOf (c * b) / 2 : ℕ) : ℤ))
    (h15 : 15 ≤ orderOf (c * b)) (hκ : 2 * (i 0 + 1) + 2 ≤ orderOf (c * b)) :
    Bag6 (trh a b D) (bagC a b c D g i neg) (Cf a b c D g i neg) (orderOf (c * b)) (i 0 + 1) := by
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
  refine ⟨M, h15, cut_six H I xa xb xc E hD h15, ?_, bagC_surj H I xa xb xc E R, Cb, card_C H I xa xb xc E R,
    fun v => ?_, fun p q hpq h hp h2 => ?_, fun v hv => ?_, by omega, by omega, hκ, ?_⟩
  · have := v_ge3 H xa xb xc E hL
    rw [Nat.card_eq_fintype_card] at this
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
    · exact triple_hx' H xa xb xc E R hL h15 hn hper (k := 0) j0 jl j0' jl' e1 e2 e1' e2' hnb
    · obtain ⟨t, ht⟩ := triple_hx' H xa xb xc E R hL h15 hn hper (k := 1) j0' jl' j0 jl e1' e2' e1 e2 (nb_symm H hnb)
      exact ⟨t, by rw [ht, Finset.pair_comm]⟩
  · exact ⟨(g 0 : G ⧸ D), mem_Cf.2 (Or.inl ⟨0, rfl⟩), pole_nbs' H I xa xb xc E R hD hn 0⟩

/-- **The tree.** -/
theorem tree6 (hL : ColCommon a D 4) (hD : Nat.card D = 2 * orderOf (c * b)) (hn : Nat.Coprime n (orderOf (c * b)))
    (hper : Even (orderOf (c * b)) → ¬ ReflShift.Per (c * b) (a * r) ((orderOf (c * b) / 2 : ℕ) : ℤ))
    (h15 : 15 ≤ orderOf (c * b)) (hκ : 2 * (i 0 + 1) + 2 ≤ orderOf (c * b))
    (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) S ∧ 2 * S.card + 1 ≤ Nat.card (Cyl a b c g i neg) ∧
      ∀ e ∈ S, ∀ e' ∈ S, hx a b e = hx a b e' → e = e' := by
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hodd := odd_cycles H I xa xb xc E R hv
  rw [Nat.card_eq_fintype_card] at hodd
  obtain ⟨S, hS, hc⟩ := Four.exists_forest (toBag6 H I xa xb xc E R hL hD hn hper h15 hκ) (by convert hodd)
  exact ReflChain.tree_of H I xa xb xc E R (ReflChain.all_of_forest hS (by convert hc)) (by
    rw [hc])

end

end ReflEvenCubic
