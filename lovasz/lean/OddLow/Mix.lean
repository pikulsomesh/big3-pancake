import MixedAll.Bags
import OverlapDense.Curve3
import OverlapDense.Curve4

/-! The bags of a mixed 3-chain as in `ChainsQ.Mix`: a leaf hexagon, and from a tree on the other bags to
a Hamilton cycle with twin ears. -/

namespace OddLow

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders
open ShortChains hiding tp bagOf
open SmallTurns hiding Hx
open Dense hiding ham_or_normal
open DenseSharp hiding ham_or_normal
open ChainsQ.Mix hiding almost
open MixedAll
open OverlapDense (Done done_of_tree done_of_split Band Ear Ears Fit Rest rbag grow grow_card grow_not rbag_val band3
  circle3 exists_hex)
open OddOverlap (Circle)
open ManyNeighbours (bp mem_bp Usable trh mem_trh trh_hx deg_hx)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {s : ZMod 3 → Bool}

/-- The final 2-factor from a tree `S` on the bags and the hexagons `e z` of the clusters. -/
structure Fin3 (a b c : G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (neg : ZMod 3 → Prop) {Z : Type}
    (e : Z → G) (S S' : Finset G) (col : G → G) : Prop where
  done : Done a b c (col0 a b c g i neg) S' col
  sub : S ⊆ S'
  mem : ∀ s ∈ S', s ∈ S ∨ ∃ z, s = e z
  free : ∀ s ∈ S', ∀ x ∈ hexagon a b s, col0 a b c g i neg x = a

lemma fin3 {Z : Type} [Fintype Z] {e : Z → G} {S : Finset G} {col : G → G}
    (h : Done a b c (col0 a b c g i neg) (S ∪ Finset.univ.image e) col)
    (h1 : ∀ s ∈ S ∪ Finset.univ.image e, ∀ x ∈ hexagon a b s, col0 a b c g i neg x = a) :
    Fin3 a b c g i neg e S (S ∪ Finset.univ.image e) col :=
  ⟨h, Finset.subset_union_left, fun s hs => (Finset.mem_union.1 hs).imp id fun hs => by
    obtain ⟨z, -, h⟩ := Finset.mem_image.1 hs; exact ⟨z, h.symm⟩, h1⟩

section
variable (H : Pts a b c D) (I : Invs a b c)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg) (R : Nice a b c D g i neg)
include H I xa xb xc T B R

/-- `ChainsQ.Mix.hamilton_unit`, with the final 2-factor. -/
theorem done_unit [Fintype G] {e : Unit → G}
    (K : Clu a b c D g i neg (fun _ => ()) e) {S : Finset G}
    (hX : ∀ s ∈ S, ∀ p ∈ tri a b D s, p ∉ X0 a b c D g i neg e)
    (hS : JoinsV a b (fun x : G => bagOf a b c D g i neg (fun _ => ()) e (x : G ⧸ D)) S)
    (hcard : 2 * S.card + 1 ≤ Nat.card (BagT a b c D g i neg (fun _ => ()) e)) :
    ∃ (S' : Finset G) (col : G → G), Fin3 a b c g i neg e S S' col := by
  obtain ⟨h1, h2, h3⟩ := joins_of_bags H I xa xb xc T B R K hX hS hcard
  have : Finite (VT a b c D g i neg (fun _ : G ⧸ D => ())) := Set.finite_range _
  have := Fintype.ofFinite (VT a b c D g i neg (fun _ : G ⧸ D => ()))
  rw [Nat.card_eq_fintype_card] at h3
  suffices h : ∃ col, Done a b c (col0 a b c g i neg) (S ∪ Finset.univ.image e) col by
    obtain ⟨col, h⟩ := h
    exact ⟨_, col, fin3 h h1⟩
  refine done_of_tree H.toHex I (col0_valid H (B.cv3 H xb xc T)) (verT_surj H xb xc T B R _)
    (fun x y => ⟨fun h => reach_of_ver H I xa xb xc T B R _ (Or.inl (Subtype.ext_iff.1 h)),
      fun h => Subtype.ext ?_⟩) h1 h2 h3
  rcases ver_reach H xb xc T B R (fun _ => ()) h with h | ⟨z, z', h1, h2⟩
  · exact h
  · exact h1.trans h2.symm

/-- `ChainsQ.Mix.hamilton_bool`, with the final 2-factor. -/
theorem done_bool [Fintype G] {e : Bool → G}
    (K : Clu a b c D g i neg (fun p => decide (¬ ∃ k, p = (g k : G ⧸ D))) e) {S : Finset G}
    (hX : ∀ s ∈ S, ∀ p ∈ tri a b D s, p ∉ X0 a b c D g i neg e)
    (hS : JoinsV a b (fun x : G =>
      bagOf a b c D g i neg (fun p => decide (¬ ∃ k, p = (g k : G ⧸ D))) e (x : G ⧸ D)) S)
    (hcard : 2 * S.card + 1 ≤
      Nat.card (BagT a b c D g i neg (fun p => decide (¬ ∃ k, p = (g k : G ⧸ D))) e)) :
    ∃ (S' : Finset G) (col : G → G), Fin3 a b c g i neg e S S' col := by
  obtain ⟨h1, h2, h3⟩ := joins_of_bags H I xa xb xc T B R K hX hS hcard
  have : Finite (VT a b c D g i neg (fun p : G ⧸ D => decide (¬ ∃ k, p = (g k : G ⧸ D)))) :=
    Set.finite_range _
  have := Fintype.ofFinite (VT a b c D g i neg (fun p : G ⧸ D => decide (¬ ∃ k, p = (g k : G ⧸ D))))
  rw [Nat.card_eq_fintype_card] at h3
  have m0 : ∀ z : Bool, (Sum.inl z : Bool ⊕ Quotient (Bs a b c D g i)) ∈
      Set.range (lab a b c D g i neg fun p => decide (¬ ∃ k, p = (g k : G ⧸ D))) := fun z =>
    ⟨_, by rw [ChainsQ.Mix.lab_on _ (K.onC z), K.val z]⟩
  suffices h : ∃ col, Done a b c (col0 a b c g i neg) (S ∪ Finset.univ.image e) col by
    obtain ⟨col, h⟩ := h
    exact ⟨_, col, fin3 h h1⟩
  exact done_of_split (split H I xa xb xc T B R (fun _ => rfl) h1 (z₁ := ⟨_, m0 true⟩)
    (z₂ := ⟨_, m0 false⟩) rfl rfl) I (col0_valid H (B.cv3 H xb xc T)) H.toHex (verT_surj H xb xc T B R _)
    (fun h => by have := Subtype.ext_iff.1 h; simp at this) xa xb xc h2 h3

omit H I xa xb xc T B R in
/-- The leaf hexagon `f` meets no point of `X0`, no cluster and no component with a point in two bands,
and its two leaves are both on bands or both on none. -/
structure LeafM (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (neg : ZMod 3 → Prop)
    {Z : Type} (e : Z → G) (f : G) : Prop where
  off : ∀ p ∈ tri a b D f, p ∉ X0 a b c D g i neg e
  far : ∀ p ∈ tri a b D f, p ∉ Set.range (tp a b D e)
  cln : ∀ p ∈ tri a b D f, ¬ Dirty a b c D g i neg p
  twin : (∃ q, Bd a b c D g i (f * a : G) q) ↔ ∃ q, Bd a b c D g i (f * b * a : G) q

/-- **From a tree with a leaf hexagon to twin ears.** -/
theorem ears_mix [Fintype G] {Z : Type} {φ : G ⧸ D → Z} {e : Z → G} (K : Clu a b c D g i neg φ e)
    {f : G} (L : LeafM a b c D g i neg e f) {X₀ : Finset (G ⧸ D)}
    (A : Fit a b D X₀ (bagOf a b c D g i neg φ e) f)
    (hX₀ : ∀ p, p ∈ X0 a b c D g i neg e → p ∈ X₀)
    {S : Finset G} (hX : ∀ s ∈ S, ∀ p ∈ tri a b D s, p ∉ grow a b X₀ (bagOf a b c D g i neg φ e) f)
    (hS : JoinsV a b (fun x : G => rbag (A.base H) (x : G ⧸ D)) S)
    (hcard : 2 * S.card + 1 ≤ Nat.card (Rest a b (bagOf a b c D g i neg φ e) f))
    (fin : ∀ S : Finset G, (∀ s ∈ S, ∀ p ∈ tri a b D s, p ∉ X0 a b c D g i neg e) →
      JoinsV a b (fun x : G => bagOf a b c D g i neg φ e (x : G ⧸ D)) S →
      2 * S.card + 1 ≤ Nat.card (BagT a b c D g i neg φ e) →
      ∃ (S' : Finset G) (col : G → G), Fin3 a b c g i neg e S S' col) :
    ∃ col, Ears a b c D col f := by
  set bag := bagOf a b c D g i neg φ e with hbag
  have : Finite (BagT a b c D g i neg φ e) := Set.finite_range _
  obtain ⟨t1, t2, t3, t4⟩ := A.tree H hX hS hcard
  obtain ⟨S', col, R', hsub, hin, hf⟩ := fin _ (fun s hs p hp h => t1 s hs p hp (hX₀ p h)) t3 t4
  have hfS := hsub (Finset.mem_insert_self f S)
  have m1 : ((f * a : G) : G ⧸ D) ∈ tri a b D f := by simp [tri]
  have m2 : ((f * b * a : G) : G ⧸ D) ∈ tri a b D f := by simp [tri]
  have far : ∀ s ∈ S', s ≠ f → ∀ x ∈ hexagon a b s, ∀ p : G ⧸ D, p ∉ X0 a b c D g i neg e →
      p ∉ Set.range (tp a b D e) → bag p = bag (f * a : G) ∨ bag p = bag (f * b * a : G) →
      (x : G ⧸ D) ≠ p := by
    rintro s hs hsf x hx p hp hp' hb rfl
    rcases hin s hs with h | ⟨z, rfl⟩
    · have := t2 s h hsf _ ((mem_tri_hx H).2 ⟨x, (hx_iff H).1 hx, rfl⟩)
      exact hb.elim this.1 this.2
    · rcases hx_pts H ((hx_iff H).1 hx) with h | ⟨s', h⟩
      · have h5 : (x : G ⧸ D) = e z := by
          rcases h with rfl | rfl
          · rfl
          · exact H.pb _
        exact hp (Or.inl (by rw [h5]; exact K.onC z))
      · exact hp' ⟨(z, s'), h.symm⟩
  by_cases hk : ∃ q, Bd a b c D g i (f * a : G) q
  · obtain ⟨q₁, hq₁⟩ := hk
    obtain ⟨q₂, hq₂⟩ := L.twin.1 ⟨q₁, hq₁⟩
    have pq : ∀ {p q}, p ∈ tri a b D f → Bd a b c D g i p q → q ∉ X0 a b c D g i neg e ∧
        q ∉ Set.range (tp a b D e) ∧ bag q = bag p := by
      intro p q hp h
      have r : (Bs a b c D g i) p q := .rel _ _ h
      have n : ∀ t, ¬ (Bs a b c D g i) p (tp a b D e t) := fun t h1 =>
        L.off p hp (Or.inr ⟨t, h1, fun h2 => L.far p hp ⟨t, h2.symm⟩⟩)
      refine ⟨?_, ?_, ?_⟩
      · rintro (h1 | ⟨t, h1, -⟩)
        · exact Bd_off R h.symm h1
        · exact n t ((Bs a b c D g i).trans r h1)
      · rintro ⟨t, rfl⟩; exact n t r
      · refine Subtype.ext ?_
        simp only [hbag, bagOf]
        rw [ChainsQ.Mix.lab_off φ (Bd_off R h.symm), ChainsQ.Mix.lab_off φ (Bd_off R h)]
        congr 2
        exact (Quotient.sound r).symm
    obtain ⟨u1, u2, u3⟩ := pq m1 hq₁
    obtain ⟨v1, v2, v3⟩ := pq m2 hq₂
    obtain ⟨y₁, B1, e1, e1'⟩ := band3 H I xa xb xc T B hq₁ (L.cln _ m1)
    obtain ⟨y₂, B2, e2, e2'⟩ := band3 H I xa xb xc T B hq₂ (L.cln _ m2)
    obtain ⟨n1, n2, n3⟩ := A.ne H
    refine ⟨col, R'.ears_band H I hf hfS B1 B2 e1 e2 ?_ ?_ ?_ ?_ fun s hs hsf x hx => ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [e1']; intro h; exact n1 (by rw [← h, u3])
    · rw [e1']; intro h; exact n3 (by rw [← h, u3])
    · rw [e2']; intro h; exact n2 (by rw [← h, v3])
    · rw [e2']; intro h; exact n3 (by rw [← h, v3])
    · exact far s hs hsf x hx _ (L.off _ m1) (L.far _ m1) (Or.inl rfl)
    · exact far s hs hsf x hx _ (L.off _ m2) (L.far _ m2) (Or.inr rfl)
    · rw [e1']; exact far s hs hsf x hx _ u1 u2 (Or.inl u3)
    · rw [e2']; exact far s hs hsf x hx _ v1 v2 (Or.inr v3)
  · have hk' : ¬ ∃ q, Bd a b c D g i (f * b * a : G) q := fun h => hk (L.twin.2 h)
    push Not at hk hk'
    have c1 := circle3 H I xa xb xc T B ⟨(clean_iff.1 (L.cln _ m1)).1, hk⟩
    have c2 := circle3 H I xa xb xc T B ⟨(clean_iff.1 (L.cln _ m2)).1, hk'⟩
    exact ⟨col, (R'.ear H I hfS c1 c2 fun s hs hsf x hx =>
      ⟨(far s hs hsf x hx _ (L.off _ m1) (L.far _ m1) (Or.inl rfl)).symm,
        (far s hs hsf x hx _ (L.off _ m2) (L.far _ m2) (Or.inr rfl)).symm⟩).ears⟩

end

section
variable [Fintype G] (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) (T : Two a b D)
  (B : Bas a b c D χ 3 g i neg) (S : Sol a b c D g i neg s) (R : Nice a b c D g i neg)
  {Z : Type} [Fintype Z] {φ : G ⧸ D → Z} {e : Z → G} (K : Clu a b c D g i neg φ e)
include H xb xc T B S R K

/-- **There is a leaf hexagon.** -/
lemma exists_leafM (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1) (hZ : Fintype.card Z ≤ 2)
    (hm : 2 * ((Xm a b c D g i neg e).card + 6 * (DF a b c D g i).card + 4) < orderOf (c * b)) :
    ∃ f, LeafM a b c D g i neg e f ∧ Fit a b D (Xm a b c D g i neg e) (bagOf a b c D g i neg φ e) f := by
  set P : Finset (G ⧸ D) := Finset.univ.image (tp a b D e)
  have cP : P.card ≤ 4 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool]; omega
  have cY := card_YF H xb xc T B S
  obtain ⟨f₀, hf₀⟩ := exists_hex H hF (Xm a b c D g i neg e ∪ (YF a b c D g i ∪ P)) (by
    have h1 := Finset.card_union_le (Xm a b c D g i neg e) (YF a b c D g i ∪ P)
    have h2 := Finset.card_union_le (YF a b c D g i) P
    omega)
  have t₁ : tri a b D (f₀ * a) = tri a b D f₀ := tri_hx H (hx_a H _)
  have t₂ : tri a b D (f₀ * b * a) = tri a b D f₀ := tri_hx H (by rw [hx_a H, hx_b H])
  let kd : G ⧸ D → Prop := fun p => ∃ q, Bd a b c D g i p q
  obtain ⟨f, hf, htw⟩ : ∃ f, tri a b D f = tri a b D f₀ ∧
      (kd (f * a : G) ↔ kd (f * b * a : G)) := by
    by_cases k0 : kd (f₀ : G) <;> by_cases k1 : kd (f₀ * a : G) <;>
      by_cases k2 : kd (f₀ * b * a : G)
    all_goals first
      | exact ⟨f₀, rfl, iff_of_true k1 k2⟩
      | exact ⟨f₀, rfl, iff_of_false k1 k2⟩
      | exact ⟨f₀ * a, t₁, by rw [H.aa, H.aba, H.pb]; exact iff_of_true k0 k2⟩
      | exact ⟨f₀ * a, t₁, by rw [H.aa, H.aba, H.pb]; exact iff_of_false k0 k2⟩
      | exact ⟨f₀ * b * a, t₂, by
          rw [H.aa, H.pb, ← H.aba, H.aa, H.pb]; exact iff_of_true k0 k1⟩
      | exact ⟨f₀ * b * a, t₂, by
          rw [H.aa, H.pb, ← H.aba, H.aa, H.pb]; exact iff_of_false k0 k1⟩
  rw [← hf] at hf₀
  have o1 : ∀ p ∈ tri a b D f, p ∉ Xm a b c D g i neg e := fun p hp h =>
    hf₀ p hp (Finset.mem_union_left _ h)
  have o1' : ∀ p ∈ tri a b D f, p ∉ X0 a b c D g i neg e := fun p hp h => o1 p hp (mem_Xm.2 (Or.inl h))
  have o2 : ∀ p ∈ tri a b D f, p ∉ Set.range (tp a b D e) := by
    rintro p hp ⟨q, rfl⟩
    exact hf₀ _ hp (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ q))))
  have o3 : ∀ p ∈ tri a b D f, ∀ d, (Bs a b c D g i) p d → d ∉ Dbl a b c D g i := fun p hp d h hd =>
    hf₀ p hp (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, d, hd, h⟩)))
  refine ⟨f, ⟨o1', o2, fun p hp => clean_iff.2 ⟨fun h => o1' p hp (Or.inl h), fun q hq =>
    ⟨Bd_off R hq.symm, fun r hr => ?_, fun r hr => ?_⟩⟩, htw⟩, o1, fun p hp q hq hpq => ?_⟩
  · by_contra h
    exact o3 p hp p ((Bs a b c D g i).refl _) ⟨q, r, hq, hr, h⟩
  · by_contra h
    exact o3 p hp q (.rel _ _ hq) ⟨p, r, hq.symm, hr, h⟩
  · by_contra hne
    have ht : ∀ r, r ∈ trh a b D (hx a b f) ↔ r ∈ tri a b D f := fun r => by rw [trh_hx H]
    obtain ⟨d, h1, h2, -⟩ := two_dbl H xb xc T B S K (t := hx a b f)
      (fun r hr => o1 r ((ht r).1 hr)) ((ht p).2 hp) ((ht q).2 hq) hne hpq
    exact o3 p hp d h2 h1

end

end OddLow
