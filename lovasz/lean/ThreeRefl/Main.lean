import ThreeRefl.Curve
import ReflFine.Tree
import Graphic.Main
import Straight.Join

/-! Hamilton cycles if `D ∩ aDa = {1, r}` for `D = ⟨aba, c⟩` and a reflection `r` (`THREE_ORDERS.md`,
section 6). The tree of hexagons is the one that `ReflFine` finds for the letters `a`, `aba`, `c`. -/

namespace ThreeRefl

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Straight (hexes3 hexes3_o const_coset adj3)
open ReflMap (Ch bagC TU ta Us)
open Dense (ColCommon)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable [Fintype G]
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg) (hn : ∀ k, ¬ neg k)
  (I' : Invs a (a * b * a) c) (h' : a * (a * b * a) * a = a * b * a * a * (a * b * a))
include H I xa xb xc E I' h'

include R hn in
/-- **From a tree of hexagons to one circle** for the letters `a`, `aba`, `c`. -/
theorem state_of_tree {S : Finset (TU (trh a b D) (bagC a b c D g i neg))}
    [Fintype (Cyl a b c g i neg)]
    (hS : IsForest (ta (trh a b D) (bagC a b c D g i neg)) S)
    (hcard : 2 * S.card + 1 = Fintype.card (Cyl a b c g i neg)) :
    ∃ st : G → Fin 3, (pat H xb xc E R hn I' h').sys.Inv st ∧ (pat H xb xc E R hn I' h').sys.OC (InC b c g i) st ∧
      ∀ x, Free (hexes3 I' h') (InC b c g i) x → st x ≠ 2 := by
  have W := pat H xb xc E R hn I' h'
  let fl : TU (trh a b D) (bagC a b c D g i neg) → G := fun t => t.1.out
  have hrep : ∀ t, hx a b (fl t) = t.1 := fun t => QuotientGroup.out_eq' t.1
  have htri : ∀ t : TU (trh a b D) (bagC a b c D g i neg), trh a b D t.1 = tri a b D (fl t) :=
    fun t => by rw [← trh_hx H, hrep]
  have htv : ∀ t, ta (trh a b D) (bagC a b c D g i neg) t =
      {bagC a b c D g i neg (fl t : G ⧸ D), bagC a b c D g i neg ((fl t * a : G) : G ⧸ D),
        bagC a b c D g i neg ((fl t * b * a : G) : G ⧸ D)} := fun t => by
    ext A
    rw [ta, htri]
    simp only [tri, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
      exists_eq_left]
    exact or_congr eq_comm (or_congr eq_comm eq_comm)
  have hm := (Graphic.isMatching_iff_isForest (𝕜 := ZMod 2) htv S).2 hS
  -- the hexagons of the tree are free
  have hin : ∀ t : TU (trh a b D) (bagC a b c D g i neg), ∀ x, hx a b x = hx a b (fl t) →
      ¬ InC b c g i x := fun t x hx' h => by
    have h1 := ReflMap.us_free H I xa xb xc E R (e := fl t) (by rw [hrep]; exact t.2) x
      ((hx_iff H).2 hx')
    rw [ShortChains.col_c H (cv H xb xc E R) h] at h1
    exact I.ac h1.symm
  have hfree : ∀ t, Free (hexes3 I' h') (InC b c g i) (fl t) := fun t => by
    refine ⟨hin t _ rfl, hin t _ (hx_a H _), hin t _ ?_, hin t _ ?_⟩
    · rw [be I' h' H, hx_b H, hx_a H, hx_b H]
    · rw [oo I' h' H, hx_b H]
  have hinj : Set.InjOn fl S := fun t _ t' _ h => Subtype.ext (by rw [← hrep t, ← hrep t', h])
  have hFr : ∀ x ∈ S.image fl, W.sys.Fr x := fun x hx' => by
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hx'
    exact hfree t
  obtain ⟨T, hT1, hT2, hT3⟩ := W.sys.exists_reps (S.image fl) hFr
  have hTF : ∀ t ∈ T, W.sys.Fr t := fun t ht => hFr t (hT1 ht)
  have hsub : ∀ x y : ZMod 2, x - y = x + y := fun x y => CharTwo.sub_eq_add x y
  -- they are independent
  have htest : ∀ k : Cyl a b c g i neg, W.sys.Test (fun _ => 0) 0
      (fun x => if bagC a b c D g i neg (x : G ⧸ D) = k then 1 else 0) := fun k => by
    refine ⟨fun x => ?_, fun x => ?_, fun x _ => by simp⟩
    · change (if bagC a b c D g i neg ((x * c : G) : G ⧸ D) = k then (1 : ZMod 2) else 0) + _ = _
      rw [pc H]; simp
    · change (if bagC a b c D g i neg
        ((base (hexes3 I' h') (InC b c g i) (Ends b c g i) x : G) : G ⧸ D) = k then (1 : ZMod 2)
          else 0) + _ = _
      rw [bag_base H I xa xb xc E R hn I' h']; simp
  have hind : W.sys.Indep (fun _ => 0) T := by
    refine Straight.indep_of_matching (RingHom.id (ZMod 2)) hm hinj
      (fun k : Cyl a b c g i neg => LinearMap.proj k) (fun u hu => funext hu)
      (fun k x => if bagC a b c D g i neg (x : G ⧸ D) = k then 1 else 0) (fun _ => 0) htest
      (fun t _ k => ?_) (fun t _ k => ?_) hT1
    · have e1 : W.sys.α (fl t) = fl t * a := rfl
      simp only [LinearMap.proj_apply, Graphic.edF, Pi.sub_apply, Pi.single_apply, hsub, RingHom.id_apply,
        e1, eq_comm]
    · have e1 : W.sys.β (fl t) = fl t * b * a * b := be I' h' H (fl t)
      simp only [LinearMap.proj_apply, Graphic.edF, Pi.sub_apply, Pi.single_apply, hsub, RingHom.id_apply,
        e1, eq_comm, H.pb]
  -- they connect all bags
  have hcl : classes (joinS (ta (trh a b D) (bagC a b c D g i neg))
      (S : Set (TU (trh a b D) (bagC a b c D g i neg)))) = 1 := by
    rw [IsForest, Nat.card_eq_fintype_card] at hS; omega
  have hone := Straight.Sys.oc_on hTF hT3 hind (P := InC b c g i) fun f hτ hb hf x y hx' hy' => ?_
  · exact Straight.Sys.exists_state (Y := W.sys)
      (fun x (h : Free (hexes3 I' h') (InC b c g i) x) => h.1) (Straight.Sys.inv_on hTF) hone
  · have hsubs := (Nat.card_eq_one_iff_unique.1 hcl).1
    have hbag : ∀ x y, ¬ InC b c g i x → ¬ InC b c g i y →
        bagC a b c D g i neg (x : G ⧸ D) = bagC a b c D g i neg (y : G ⧸ D) → f x = f y :=
      fun x y h1 h2 h3 => const_bag H I xa xb xc E R hn I' h' hτ hb h1 h2 h3
    have hne : ∀ A : Cyl a b c g i neg, ∃ z : G, ¬ InC b c g i z ∧
        bagC a b c D g i neg (z : G ⧸ D) = A := fun A => by
      obtain ⟨p, rfl⟩ := ReflMap.bagC_surj H I xa xb xc E R A
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective p
      by_cases h1 : OnC a b c D g i neg (z : G ⧸ D)
      · refine ⟨g 0 * b, ends_b H xb xc E R hn ⟨0, Or.inl rfl⟩, ?_⟩
        rw [H.pb]
        exact (ReflMap.bagC_on H I xa xb xc E R h1).2 (Or.inl ⟨0, rfl⟩)
      · exact ⟨z, not_inC H xb xc E R hn fun k hk => h1 (Or.inl ⟨k, hk⟩), rfl⟩
    let Rl : Setoid (Cyl a b c g i neg) :=
      { r := fun A B => ∀ x y, ¬ InC b c g i x → ¬ InC b c g i y →
          bagC a b c D g i neg (x : G ⧸ D) = A → bagC a b c D g i neg (y : G ⧸ D) = B → f x = f y
        iseqv := by
          refine ⟨fun A x y h1 h2 h3 h4 => hbag x y h1 h2 (h3.trans h4.symm),
            fun h x y h1 h2 h3 h4 => (h y x h2 h1 h4 h3).symm, fun {A B C} h h1 x y h2 h3 h4 h5 => ?_⟩
          obtain ⟨z, hz, hz'⟩ := hne B
          exact (h x z h2 hz h4 hz').trans (h1 z y hz h3 hz' h5) }
    have hle : joinS (ta (trh a b D) (bagC a b c D g i neg))
        (S : Set (TU (trh a b D) (bagC a b c D g i neg))) ≤ Rl := by
      refine Setoid.eqvGen_le ?_
      rintro A B ⟨t, ht, hA, hB⟩
      -- `f` is constant on the hexagon of `t`
      obtain ⟨s, hs, hts⟩ := hT2 (fl t) (Finset.mem_image_of_mem _ ht)
      have hs' := hTF s hs
      have hc : ∀ z ∈ W.sys.hex s, f z = f s := by
        obtain ⟨k1, k2⟩ := hf s hs
        intro z hz
        have hbα := hb (W.sys.α s)
        have hbβ := hb (W.sys.β s)
        rw [Straight.Sys.bα hs'] at hbα
        rw [Straight.Sys.bβ hs'] at hbβ
        rcases W.sys.mem_hex.1 hz with rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · exact k1
        · exact k2
        · rw [hbα, k1]
        · rw [hbβ, k2]
        · exact hb s
      have hF := hfree t
      have hval : ∀ C ∈ ta (trh a b D) (bagC a b c D g i neg) t, ∃ z, ¬ InC b c g i z ∧
          bagC a b c D g i neg (z : G ⧸ D) = C ∧ f z = f s := by
        intro C hC
        rw [htv t] at hC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with rfl | rfl | rfl
        · exact ⟨fl t, hF.1, rfl, hc _ hts⟩
        · exact ⟨fl t * a, hF.2.1, rfl, hc _ (Straight.Sys.hex_α hs' hts)⟩
        · refine ⟨(hexes3 I' h').β (fl t), hF.2.2.1, ?_, hc _ (Straight.Sys.hex_β hs' hts)⟩
          rw [be I' h' H, H.pb]
      obtain ⟨z, hz, hz1, hz2⟩ := hval A hA
      obtain ⟨w, hw, hw1, hw2⟩ := hval B hB
      intro x y h1 h2 h3 h4
      rw [hbag x z h1 hz (h3.trans hz1.symm), hbag y w h2 hw (h4.trans hw1.symm), hz2, hw2]
    exact hle (Quotient.exact (Subsingleton.elim
      (Quotient.mk _ (bagC a b c D g i neg (x : G ⧸ D)))
      (Quotient.mk _ (bagC a b c D g i neg (y : G ⧸ D))))) x y hx' hy' rfl rfl

omit I' h' in
/-- **The curve and one circle, smaller turn.** -/
theorem state_of_fl (h2n : 2 * n < orderOf (c * b)) {L : ℕ} (hL : ColCommon a D L)
    (hD : Nat.card D = 2 * orderOf (c * b)) (h85 : 85 ≤ orderOf (c * b)) (h18 : 18 * L + 21 ≤ orderOf (c * b))
    (hQ : L * L + 8 * L + 32 ≤ orderOf (c * b)) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop) (R : Ring a b c D χ g i neg) (hn : ∀ k, ¬ neg k),
      ∀ (I' : Invs a (a * b * a) c) (h' : a * (a * b * a) * a = a * b * a * a * (a * b * a)),
      ∃ st : G → Fin 3, (pat H xb xc E R hn I' h').sys.Inv st ∧
        (pat H xb xc E R hn I' h').sys.OC (InC b c g i) st ∧
        ∀ x, Free (hexes3 I' h') (InC b c g i) x → st x ≠ 2 := by
  obtain ⟨g, i, neg, R, hi⟩ := ReflMap.exists_ring' H xa xb xc E
  have w := R.wide 0
  have hi0 : i 0 + 1 = n := by omega
  have hn : ∀ k, ¬ neg k := by
    intro k hk
    have w := R.wide k
    have t := R.turn k
    have h1 := (next_n H R hk).trans (prev_n H R hk).1.symm
    have := E.flip H xb xc (by omega) (by omega) h1
    omega
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  obtain ⟨S, hS, hc⟩ := ReflFine.exists_tree H I xa xb xc E R hL hD h85 h18 hQ hv
  exact ⟨g, i, neg, R, hn, fun I' h' => state_of_tree H I xa xb xc E R hn I' h' hS (by convert hc)⟩

/-- **One reflection, letters `a`, `aba`, `c`, smaller turn.** The order of `bc` may be odd or even. -/
theorem cycle_of_fl (h2n : 2 * n < orderOf (c * b)) {L : ℕ} (hL : ColCommon a D L)
    (hD : Nat.card D = 2 * orderOf (c * b)) (h85 : 85 ≤ orderOf (c * b)) (h18 : 18 * L + 21 ≤ orderOf (c * b))
    (hQ : L * L + 8 * L + 32 ≤ orderOf (c * b)) (hv : Even (Nat.card (G ⧸ D))) (v : G) :
    ∃ p : (SimpleGraph.mulCayley ({a, a * b * a, c} : Set G)).Walk v v, p.IsHamiltonianCycle := by
  obtain ⟨g, i, neg, R, hn, h⟩ := state_of_fl H I xa xb xc E h2n hL hD h85 h18 hQ hv
  obtain ⟨st, h3, h4, h5⟩ := h I' h'
  exact (pat H xb xc E R hn I' h').ham h3 h5 h4 _ (fun x => adj3 I' x c (by simp)) (fun x => adj3 I' x a (by simp))
    (fun x => adj3 I' x (a * b * a) (by simp)) v

end

end ThreeRefl
