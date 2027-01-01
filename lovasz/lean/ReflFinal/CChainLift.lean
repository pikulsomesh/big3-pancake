import ReflFinal.CTree
import ReflFinal.RSlots
import EvenRefl.Combine
import EvenFull.Lift

/-! From the closed curve in `G/K₁` to a 2-factor of `G` with one cycle, as in `EvenFull.Lift`, with small
constants. -/

namespace ReflFinal.Ch

open EvenFull hiding Fat Flp Inn Rg Rg₀ Slo Sta T0 T0_card T0_g T0_ord Uc_cut Uc_cut' Uc_notP Uc_notP' Uc_same Uc_same' before card_inn chi_Uc chi_Uc' cross curve_P curve_run cut_Uc cut_Uc' cut_at cut_fat cyc_cases exists_slo exists_slots far_inj fre_of hx_Uc hx_Uc' inn_cases map_Uc meet not_inner ord_circle ord_eq ord_full prev_cut rep_reach rg_quot run run_fat st_a st_a' st_b st_b' sta_fre sta_not sta_run to_cut tree_bag tree_few tree_quot
open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset
open OddOverlap (Ker pull pull_iff pull_valid pull_down pull_same pull_circle map_hexagon)
open EvenRefl (Fl RotN exists_points one_cycle_of_slots)
open Dense (Ord cy cy_iff)
open TheoremD hiding Good Good.const Good.connected
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {π : G →* Q}

/-- **One cycle.** The curve is closed in `Q = G/K₁`. If the 2-factor of `G` over it has an odd number of
cycles, then `G` has a 2-factor with one cycle. The number `J + 1` is small against `|bc|/|K₀|`. -/
theorem chain_lift {Q₀ : Type u} [Group Q₀] {π₀ : G →* Q₀} {χ : G →* ℤˣ} {χq : Q →* ℤˣ} {χ₀ : Q₀ →* ℤˣ}
    {g : ZMod 3 → Q} {y n M : ℕ} {od : ℕ → Prop} {m n' : ℕ} {r : Q₀}
    [Fintype G] [Fintype Q] [Fintype Q₀] (O : RotN a b c m) (H : Pts a b c D) (I : Invs a b c)
    (xb : χ b = -1) (xc : χ c = -1)
    (hπ : Function.Surjective π) (hker : π.ker = Ker b c m) (hK : π.ker ≤ D)
    (Hq : Pts (π a) (π b) (π c) (D.map π)) (Iq : Invs (π a) (π b) (π c))
    (ya : χq (π a) = -1) (yb : χq (π b) = -1) (yc : χq (π c) = -1)
    (R : Rg (π a) (π b) (π c) (D.map π) χq g y n M od)
    (hn : 20 * y + 20 ≤ n) (hn' : n + 20 * y + 20 ≤ M)
    (hπ₀ : Function.Surjective π₀) (hK₀ : π₀.ker ≤ D)
    (H₀ : Pts (π₀ a) (π₀ b) (π₀ c) (D.map π₀)) (wb : χ₀ (π₀ b) = -1) (wc : χ₀ (π₀ c) = -1)
    (E : Fl (π₀ a) (π₀ b) (π₀ c) (D.map π₀) χ₀ r n')
    (hD : Nat.card (D.map π₀) = 2 * orderOf (π₀ c * π₀ b))
    (hm0 : 10000 ≤ orderOf (π₀ c * π₀ b))
    (hm : 52 * (y + 1) ≤ orderOf (π₀ c * π₀ b))
    (hodd : Odd (Nat.card (fac a b c (pull π a b c
      (col0 (π a) (π b) (π c) g (fun _ => y - 1) (fun _ => False)))).ConnectedComponent)) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  obtain ⟨φ, hφ⟩ := exists_points (D := D) hπ hK
  have vq := ShortChains.col0_valid Hq (R.cv Hq)
  have y2 := R.y2
  obtain ⟨f, f1, f2⟩ := exists_slots Hq Iq ya yb yc R hn hn'
  let ι := {z // Inn (π a) (π b) (π c) (D.map π) g y z}
  have : Fintype ι := Fintype.ofFinite _
  obtain ⟨cb, cz⟩ := card_inn Hq Iq ya yb yc R
  have o₀ : ι := ⟨cy (π a) (π b) (π c) g y (g 0), g 0, rfl, fun h => h.1 0 rfl⟩
  let Out : G ⧸ D → Prop := fun p => Ord (π a) (π b) (π c) (D.map π) g y (φ p)
  have hO : ∀ x : G, Out (x : G ⧸ D) ↔ Ord (π a) (π b) (π c) (D.map π) g y (π x : Q ⧸ D.map π) :=
    fun x => by simp only [Out, hφ]
  -- lifts
  obtain ⟨l, hl⟩ := hπ.hasRightInverse
  let T : Finset G := univ.image fun o : ι => l (f (o, false))
  have hTi : ∀ e, ∃ o : ι, e ∈ T → l (f (o, false)) = e := fun e => by
    by_cases h : e ∈ T
    · obtain ⟨o, -, h⟩ := mem_image.1 h; exact ⟨o, fun _ => h⟩
    · exact ⟨o₀, fun h' => absurd h' h⟩
  choose ix hix using hTi
  let F : Bool → G → G := fun σ e => if σ then l (f (ix e, true)) else e
  have hF0 : ∀ e, F false e = e := fun e => by simp [F]
  have hF : ∀ e ∈ T, ∀ σ, π (F σ e) = f (ix e, σ) := fun e he σ => by
    cases σ
    · rw [hF0]
      conv_lhs => rw [← hix e he]
      exact hl _
    · simp only [F, ite_true]; exact hl _
  have hixi : ∀ e ∈ T, ∀ e' ∈ T, ix e = ix e' → e = e' := fun e he e' he' h => by
    rw [← hix e he, ← hix e' he', h]
  have hnb : ∀ e ∈ T, ∀ σ s, φ (nb a b (F σ e) s : G) =
      (nb (π a) (π b) (f (ix e, σ)) s : Q) := fun e he σ s => by
    rw [hφ, ← hF e he σ]
    congr 1
    cases s <;> simp [nb]
  have hsep : ∀ e ∈ T, ∀ e' ∈ T, ∀ σ σ' s s', ((nb a b (F σ e) s : G) : G ⧸ D) = (nb a b (F σ' e') s' : G) →
        e = e' ∧ σ = σ' ∧ s = s' := fun e he e' he' σ σ' s s' h => by
    have h1 := congrArg φ h
    rw [hnb e he, hnb e' he'] at h1
    obtain ⟨h1, h2⟩ := f2 _ _ _ _ h1
    obtain ⟨h3, h4⟩ := Prod.mk.inj h1
    exact ⟨hixi e he e' he' h3, h4, h2⟩
  have hou : ∀ e ∈ T, ∀ σ s, Out (nb a b (F σ e) s : G) := fun e he σ s => by
    simp only [Out]; rw [hnb e he]; exact ((f1 (ix e, σ)).2.2.2 s).1
  have hT : ∀ o : ι, l (f (o, false)) ∈ T := fun o => mem_image_of_mem _ (mem_univ _)
  have hTc : T.card + 2 ≤ 3 * y := by
    refine (Nat.add_le_add_right card_image_le 2).trans ?_
    rw [card_univ, ← Nat.card_eq_fintype_card]; exact cz
  have hker' : ∀ κ, κ ∈ Ker b c m ↔ π κ = 1 := fun κ => by rw [← hker, MonoidHom.mem_ker]
  refine one_cycle_of_slots O H I (pull_valid Iq vq) xb xc
    (fun κ hκ x => OddOverlap.pull_ker ((hker' κ).1 hκ) x) (Out := Out)
    (fun x hx => pull_circle Iq vq I (ord_circle Hq ya yb yc R ((hO x).1 hx)))
    ⟨_, hou _ (hT o₀) false false⟩ (T := T) (f := F) hF0 ?_ ?_ hou ?_ ?_ ?_ hsep hodd ?_
  · intro e he σ x hx
    rw [pull_iff Iq vq I (by simp)]
    have h1 := map_hexagon (π := π) hx
    rw [hF e he] at h1
    exact (f1 (ix e, σ)).2.2.1 _ h1
  · intro e he h
    have h2 := hF e he false
    rw [hF0] at h2
    rw [hO, h2] at h
    exact (f1 (ix e, false)).2.1 h
  · intro e he
    have h2 := hF e he false
    rw [hF0] at h2
    obtain ⟨κ, h1, h3⟩ := pull_same Iq vq I (x := F true e) (y := e)
      (by rw [hF e he, h2]; exact cy_iff.1 ((f1 (ix e, true)).1.trans (f1 (ix e, false)).1.symm))
    exact ⟨κ, by rwa [← hker], h3⟩
  · intro x hx
    rw [hO] at hx
    let o : ι := ⟨cy (π a) (π b) (π c) g y (π x), π x, rfl, hx⟩
    obtain ⟨κ, h6, h7⟩ := pull_same Iq vq I (x := l (f (o, false))) (y := x)
      (by rw [hl (f (o, false))]; exact cy_iff.1 (f1 (o, false)).1)
    exact ⟨_, hT o, κ, by rwa [← hker], h7⟩
  · intro e he e' he' κ hκ h
    have h1 := pull_down Iq vq h
    have h2 := hF e he false
    have h3 := hF e' he' false
    rw [hF0] at h2 h3
    rw [map_mul, (hker' κ).1 hκ, one_mul, h2, h3] at h1
    exact hixi e he e' he' (Subtype.ext
      ((f1 (ix e, false)).1.symm.trans ((cy_iff.2 h1).trans (f1 (ix e', false)).1)))
  · intro R' hR hodd'
    have hRT : ∀ t ∈ R', t.1 ∈ T := fun t ht => (mem_product.1 (hR ht)).1
    let X₀ : Finset (G ⧸ D) := univ.filter fun p => ¬ Out p
    have hX : ∀ p, p ∉ X₀ ↔ Out p := fun p => by simp [X₀]
    have cX : X₀.card ≤ 6 * y + 3 := by
      refine le_trans ?_ cb
      rw [← card_image_of_injective X₀ φ.injective, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun p hp => ?_) (Set.toFinite _)
      obtain ⟨q, hq, rfl⟩ := mem_image.1 (mem_coe.1 hp)
      exact (mem_filter.1 hq).2
    have cO : Nat.card {p // p ∉ X₀} = Nat.card {p // Out p} :=
      Nat.card_congr (Equiv.subtypeEquivRight hX)
    have cR : R'.card ≤ T.card * 2 := by
      have := card_le_card hR
      rwa [card_product, card_univ, Fintype.card_bool] at this
    obtain ⟨S, s1, s2, s3⟩ := tree_quot hπ₀ hK₀ H₀ wb wc E hD (X₀ := X₀) R'
      (fun t s => ((nb a b (F t.2 t.1) s : G) : G ⧸ D))
      (fun t ht s => (hX _).2 (hou t.1 (hRT t ht) t.2 s))
      (fun t ht t' ht' s s' h => by
        obtain ⟨h1, h2, h3⟩ := hsep _ (hRT t ht) _ (hRT t' ht') _ _ _ _ h
        exact ⟨Prod.ext h1 h2, h3⟩)
      hm0 (fun t ht => ⟨F t.2 t.1, by
          refine by_contra fun h => (f1 (ix t.1, t.2)).2.1 ?_
          rw [← hF t.1 (hRT t ht) t.2]
          exact (hO _).1 ((hX _).1 h), fun s => by cases s <;> simp [nb, tri]⟩)
      (by omega) (by omega) (by omega)
      (by rwa [cO])
    rw [cO] at s2
    exact ⟨S, fun e he p hp => (hX p).1 (s1 e he p hp), s2, fun Z h1 h2 p q hp hq =>
      s3 Z h1 h2 p q ((hX p).2 hp) ((hX q).2 hq)⟩


end ReflFinal.Ch
