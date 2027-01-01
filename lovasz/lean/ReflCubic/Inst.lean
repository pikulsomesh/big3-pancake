import ReflTiny.Fields
import ReflFine.Main
import ReflMap.Tree
import ReflCubic.Tree
import ReflChain.Trees

/-! The 2-factor of the curve through `P₀` and `P₁` satisfies the conditions of `ReflCubic.Bag`, if `D ∩ aDa = {1, r}`,
`r = (cb)ⁿ b` with `n` prime to `|bc|`, and two points on a common hexagon have at most two common neighbours. -/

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
variable (H : Pts a b c D)
include H

/-- a hexagon through two neighbours -/
lemma on_line {p q : G ⧸ D} (h : Nb a D p q) : ∃ t, p ∈ trh a b D t ∧ q ∈ trh a b D t := by
  obtain ⟨y, h1, h2⟩ := h
  refine ⟨hx a b y, ?_, ?_⟩ <;> rw [trh_hx H] <;> simp only [tri, mem_insert, mem_singleton]
  · exact Or.inl h1.symm
  · exact Or.inr (Or.inl h2.symm)

variable (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n)
include I xa xb xc E

/-- **The cut bound for two points.** -/
lemma cut_two (hD : Nat.card D = 2 * orderOf (c * b)) (A : Finset (G ⧸ D)) (h2 : 2 ≤ A.card)
    (h3 : 2 ≤ Aᶜ.card) : 2 * orderOf (c * b) ≤ (crs (trh a b D) A).card + 2 := by
  have hm : 0 < orderOf (c * b) := orderOf_pos _
  have key : 12 * (orderOf (c * b) - 1) ≤ cr a b D A := by
    refine H.cut_general (k := 2) (by norm_num) ?_ ?_ A h2 (h3.trans (le_of_eq (by congr!)))
    · rw [hD]; omega
    · intro B b1 _ b3
      have hB : B.card = 2 := by omega
      have h1 : 2 * cr a b D B + ∑ p ∈ B, ∑ q ∈ B.erase p, Pts.cod a b D p q =
          2 * (B.card * (3 * Nat.card D)) := by convert H.cr_pairs B
      have h4 : ∀ p ∈ B, ∑ q ∈ B.erase p, Pts.cod a b D p q ≤ 12 := by
        intro p hp
        have h5 : (B.erase p).card = 1 := by rw [card_erase_of_mem hp, hB]
        obtain ⟨q, hq⟩ := card_eq_one.1 h5
        have hqp : q ≠ p := (mem_erase.1 (by rw [hq]; simp : q ∈ B.erase p)).1
        rw [hq, sum_singleton]
        have h4 := H.codeg_le p q hqp.symm
        rw [nbrs_eq H E hD, hD] at h4
        refine Nat.le_of_mul_le_mul_left ?_ hm
        calc _ ≤ 2 * (3 * (2 * orderOf (c * b))) := h4
          _ = _ := by ring
      have h5 := sum_le_card_nsmul B _ 12 h4
      rw [hB, hD] at h1
      rw [hB, smul_eq_mul] at h5
      omega
  have h4 := cr_le_lines H E A
  change _ ≤ (crs (trh a b D) A).card * 6 at h4
  omega

/-- **The lines at a point** form one closed chain. -/
lemma lines_chain (hn : Nat.Coprime n (orderOf (c * b))) (p : G ⧸ D) (S : Finset (Hx a b))
    (hS : S ⊆ At (trh a b D) p) (h0 : S.Nonempty)
    (hcl : ∀ t ∈ S, ∀ t' ∈ At (trh a b D) p, ∀ q, q ≠ p → q ∈ trh a b D t → q ∈ trh a b D t' → t' ∈ S) :
    S = At (trh a b D) p := by
  refine Subset.antisymm hS fun t ht => ?_
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective p
  have at' : ∀ {t}, t ∈ At (trh a b D) (u : G ⧸ D) → ∃ j < orderOf (c * b), t = hx a b (u * (c * b) ^ j) :=
    fun h => ReflDense.hx_at H xb xc (mem_trh.1 (mem_At.1 h))
  have mem : ∀ j, hx a b (u * (c * b) ^ j) ∈ At (trh a b D) (u : G ⧸ D) := fun j => by
    rw [mem_At, trh_hx H]
    simp only [tri, mem_insert, mem_singleton]
    exact Or.inl (p_pow H u j).symm
  have step : ∀ j, hx a b (u * (c * b) ^ j) ∈ S → hx a b (u * (c * b) ^ (j + n)) ∈ S := by
    intro j hj
    refine hcl _ hj _ (mem _) ((u * (c * b) ^ j * a : G) : G ⧸ D) ?_ ?_ ?_
    · rw [← p_pow H u j]; exact (H.ne1 _).symm
    · rw [trh_hx H]; simp [tri]
    · rw [trh_hx H]
      have e1 : u * (c * b) ^ (j + n) * b = u * (c * b) ^ j * r := by rw [E.eq, pow_add]; simp only [mul_assoc]
      have e2 : ((u * (c * b) ^ (j + n) * b * a : G) : G ⧸ D) = (u * (c * b) ^ j * a : G) := by
        rw [e1, mul_assoc _ r a, ← E.com, ← mul_assoc]
        exact QuotientGroup.mk_mul_of_mem _ E.mem
      simp only [tri, mem_insert, mem_singleton]
      exact Or.inr (Or.inr e2.symm)
  obtain ⟨t₀, ht₀⟩ := h0
  obtain ⟨j₀, -, rfl⟩ := at' (hS ht₀)
  obtain ⟨j, -, rfl⟩ := at' ht
  have steps : ∀ l, hx a b (u * (c * b) ^ (j₀ + l * n)) ∈ S := by
    intro l
    induction l with
    | zero => simpa using ht₀
    | succ l ih => rw [Nat.succ_mul, ← add_assoc]; exact step _ ih
  have hm : 0 < orderOf (c * b) := orderOf_pos _
  -- `j ≡ j₀ + l n`
  obtain ⟨l, hl⟩ : ∃ l, j₀ + l * n ≡ j [MOD orderOf (c * b)] := by
    obtain ⟨z, hz⟩ := Nat.exists_mul_mod_eq_of_coprime (j + (orderOf (c * b) - 1) * j₀) hn hm.ne'
    refine ⟨z, ?_⟩
    have h1 : z * n ≡ j + (orderOf (c * b) - 1) * j₀ [MOD orderOf (c * b)] := by
      rw [mul_comm]; exact hz.2
    refine (h1.add_left j₀).trans ?_
    have h2 : j₀ + (j + (orderOf (c * b) - 1) * j₀) = j + orderOf (c * b) * j₀ := by
      obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      rw [hm', Nat.succ_sub_one, Nat.succ_mul]; omega
    rw [h2]
    exact (Nat.modEq_zero_iff_dvd.2 (dvd_mul_right _ _)).add_left j |>.trans (by rw [add_zero])
  have := steps l
  rwa [pow_eq_pow_iff_modEq.2 hl] at this

/-- **The points and hexagons.** -/
theorem toMap (hD : Nat.card D = 2 * orderOf (c * b)) (hn : Nat.Coprime n (orderOf (c * b))) :
    Map (trh a b D) (orderOf (c * b)) := by
  refine ⟨(ReflDense.geoL H xb xc E).card3, fun p => ?_, orderOf_pos _, fun p q t h h1 h2 => ?_,
    fun p S => lines_chain H I xa xb xc E hn p S, cut_two H I xa xb xc E hD⟩
  · rw [At, ← deg_hx H xb xc p]
  · exact le_antisymm (ReflDense.two_lines H E h)
      (line_two H xb xc E h (nb_of_on H h (mem_trh.1 h1) (mem_trh.1 h2)))

variable (R : Ring a b c D χ g i neg)
include R

/-- **The bags.** -/
theorem toBag (hL : ColCommon a D 2) (hD : Nat.card D = 2 * orderOf (c * b))
    (hn : Nat.Coprime n (orderOf (c * b))) :
    Bag (trh a b D) (bagC a b c D g i neg) (Cf a b c D g i neg) (orderOf (c * b)) := by
  have cM : ∀ k, (Mf a b c D g i k).card = 2 * i k := card_Mf H xa xb xc E R
  have c0 := cM 0
  have c1 := cM 1
  have si : i 1 = i 0 := by have := R.si 0; rwa [zero_add] at this
  have w0 := R.wide 0
  have P0 : OnC a b c D g i neg (g 0 : G ⧸ D) := Or.inl ⟨0, rfl⟩
  have noC : ∀ p, ¬ Cm a b c D g i p := by
    intro p hp
    have h1 := card_J2 H I xa xb xc E R hL
    have h2 : p ∈ Mf a b c D g i 0 ∩ Mf a b c D g i 1 := mem_J.2 hp
    have := card_pos.2 ⟨p, h2⟩
    omega
  have bag_ne : ∀ {p q}, p ∉ Cf a b c D g i neg → bagC a b c D g i neg q = bagC a b c D g i neg p →
      q = p ∨ Bd a b c D g i p q := by
    intro p q hp h
    rcases (ch_iff H I xa xb xc E R fun h' => hp (mem_Cf.2 h')).1 h with h | h | ⟨s, hs, -⟩
    exacts [Or.inl h, Or.inr h, absurd hs (noC s)]
  refine ⟨toMap H I xa xb xc E hD hn, bagC_surj H I xa xb xc E R, fun p hp => ?_, card_C H I xa xb xc E R,
    fun h4 => ?_, fun v => ?_, fun p q hpq h hp => ?_, ?_⟩
  · ext q
    rw [mem_fb, bagC_on H I xa xb xc E R (mem_Cf.1 hp), mem_Cf]
  · -- a hexagon of the curve
    have hneg : ∃ k, neg k := by
      by_contra h
      push Not at h
      have h1 : Cf a b c D g i neg ⊆ {(g 0 : G ⧸ D), (g 1 : G ⧸ D)} := by
        intro p hp
        rcases mem_Cf.1 hp with ⟨k, rfl⟩ | ⟨k, hk, -⟩
        · rcases t2 0 k with rfl | rfl <;> simp
        · exact absurd hk (h k)
      have := (card_le_card h1).trans card_le_two
      omega
    obtain ⟨k, hk⟩ := hneg
    refine ⟨hx a b (g k * (c * b) ^ (i k + 1)), ?_⟩
    rw [trh_hx H]
    intro p hp
    simp only [tri, mem_insert, mem_singleton] at hp
    rw [mem_Cf]
    rcases hp with rfl | rfl | rfl
    · exact Or.inl ⟨k, p_pow H _ _⟩
    · exact Or.inl ⟨k + 1, next_n H R hk⟩
    · exact Or.inr ⟨k, hk, rfl⟩
  · obtain ⟨p, rfl⟩ := bagC_surj H I xa xb xc E R v
    by_cases hp : p ∈ Cf a b c D g i neg
    · left; ext q; rw [mem_fb, bagC_on H I xa xb xc E R (mem_Cf.1 hp), mem_Cf]
    right
    by_contra h
    push Not at h
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.1 h
    -- two bands at one point
    have key : ∀ q q', Bd a b c D g i p q → Bd a b c D g i p q' → q' = q := fun q q' h h' => by
      by_contra hne
      exact noC p (cm_of H xb xc E R h h' hne)
    have f := fun q (hq : q ∈ fb (bagC a b c D g i neg) (bagC a b c D g i neg p)) => bag_ne hp (mem_fb.1 hq)
    rcases f x hx with h1 | h1 <;> rcases f y hy with h2 | h2 <;> rcases f z hz with h3 | h3
    · exact hxy (h1.trans h2.symm)
    · exact hxy (h1.trans h2.symm)
    · exact hxz (h1.trans h3.symm)
    · exact hyz (key _ _ h3 h2)
    · exact hyz (h2.trans h3.symm)
    · exact hxz (key _ _ h3 h1)
    · exact hxy (key _ _ h2 h1)
    · exact hxy (key _ _ h2 h1)
  · rcases bag_ne hp h.symm with h1 | ⟨k, h1⟩
    · exact absurd h1.symm hpq
    · exact on_line H (BK.nb H I xa xb xc E R h1)
  · have h1 : (univ.filter fun p => p ∉ Cf a b c D g i neg ∧ ∃ q, q ≠ p ∧ bagC a b c D g i neg q =
        bagC a b c D g i neg p) ⊆ Mf a b c D g i 0 ∪ Mf a b c D g i 1 := by
      intro p hp
      obtain ⟨-, hp, q, hq, h⟩ := mem_filter.1 hp
      exact mem_M.2 ⟨q, (bag_ne hp h).resolve_left hq⟩
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    omega

/-- **The tree.** -/
theorem tree (hL : ColCommon a D 2) (hD : Nat.card D = 2 * orderOf (c * b))
    (hn : Nat.Coprime n (orderOf (c * b))) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) S ∧ 2 * S.card + 1 ≤ Nat.card (Cyl a b c g i neg) ∧
      ∀ e ∈ S, ∀ e' ∈ S, hx a b e = hx a b e' → e = e' := by
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hodd := odd_cycles H I xa xb xc E R hv
  rw [Nat.card_eq_fintype_card] at hodd
  obtain ⟨S, hS, hc⟩ := exists_forest (toBag H I xa xb xc E R hL hD hn) hodd
  exact ReflChain.tree_of H I xa xb xc E R (ReflChain.all_of_forest hS hc) hc.le

end

end ReflCubic
