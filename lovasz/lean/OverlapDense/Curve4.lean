import OverlapDense.Leaf
import OverlapDense.Del4
import Reflection.FourBags

/-! 4-chains: from a tree on the bags with a leaf hexagon to a Hamilton cycle with twin ears. -/

namespace OverlapDense

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open OddShort.Four (Dirty Bd BK3 clean_iff clean_band Fr fr_col cut_col)
open OddOverlap (Circle)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 4 → G} {i : ZMod 4 → ℕ} {neg : ZMod 4 → Prop}

/-- The final 2-factor from a tree `S` on the bags and the hexagons `e z` of the clusters. -/
structure Fin4 (a b c : G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ) (neg : ZMod 4 → Prop) {Z : Type}
    (e : Z → G) (S S' : Finset G) (col : G → G) : Prop where
  done : Done a b c (col0 a b c g i neg) S' col
  sub : S ⊆ S'
  mem : ∀ s ∈ S', s ∈ S ∨ ∃ z, s = e z
  free : ∀ s ∈ S', ∀ x ∈ hexagon a b s, col0 a b c g i neg x = a

lemma fin4 {Z : Type} [Fintype Z] {e : Z → G} {S : Finset G} {col : G → G}
    (h : Done a b c (col0 a b c g i neg) (S ∪ Finset.univ.image e) col)
    (h1 : ∀ s ∈ S ∪ Finset.univ.image e, ∀ x ∈ hexagon a b s, col0 a b c g i neg x = a) :
    Fin4 a b c g i neg e S (S ∪ Finset.univ.image e) col :=
  ⟨h, Finset.subset_union_left, fun s hs => (Finset.mem_union.1 hs).imp id fun hs => by
    obtain ⟨z, -, h⟩ := Finset.mem_image.1 hs; exact ⟨z, h.symm⟩, h1⟩

section
variable (H : Pts a b c D) (I : Invs a b c)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Lin (On a b D)) (B : Bas a b c D χ 4 g i neg)
include H I xa xb xc T B

/-- A clean point on a band is one end of a pair. -/
lemma band4 {p q : G ⧸ D} (h : Bd a b c D g i p q) (hc : ¬ Dirty a b c D g i neg p) :
    ∃ y, Band a b c D (col0 a b c g i neg) y ∧ ((y * a : G) : G ⧸ D) = p ∧
      ((y * b * a : G) : G ⧸ D) = q := by
  have C := B.cv H xb xc T
  have hc' := clean_band h hc
  obtain ⟨k, j, s, j0, hj, e1, e2⟩ := h
  have hcl : ∀ s, ¬ Dirty a b c D g i neg (nb a b (g k * (c * b) ^ j) s : G) := fun s' => by
    by_cases hs : s = s'
    · subst hs; rwa [← e1]
    · obtain rfl := SmallTurns.bool_not hs; rwa [← e2]
  have hin : ∀ q, q = g k * (c * b) ^ j ∨ q = g k * (c * b) ^ j * b →
      col0 a b c g i neg q = c := fun q hq =>
    ShortChains.col_c H C (Inner.inC H ⟨k, j, j0, hj, hq⟩)
  have key : Band a b c D (col0 a b c g i neg) (g k * (c * b) ^ j) := by
    refine ⟨hin _ (Or.inl rfl), hin _ (Or.inr rfl), fun w hw => ?_, fun w hw => ?_⟩
    · have h3 := cut_col H I xa xb xc T B (u := g k * (c * b) ^ j * a * b)
        (Or.inl ⟨k, j, j0, hj, Or.inr rfl⟩) (by rw [H.pb]; exact hcl false) (mul_mem H.b_mem hw)
      rw [← mul_assoc, H.bb] at h3
      refine h3.imp id (And.imp id fun h4 => ?_)
      rcases h4 with h4 | h4
      · exact Or.inr (by rw [← mul_one b, ← h4, ← mul_assoc, I.b2, one_mul])
      · exact Or.inl (mul_eq_left.1 h4)
    · exact cut_col H I xa xb xc T B (Or.inl ⟨k, j, j0, hj, Or.inl rfl⟩) (hcl true) hw
  cases s
  · exact ⟨_, key, e1.symm, e2.symm⟩
  · refine ⟨g k * (c * b) ^ j * b, ⟨key.y₂, by rw [H.bb]; exact key.y₁, key.p₂, by
      rw [H.bb]; exact key.p₁⟩, e1.symm, ?_⟩
    rw [H.bb]; exact e2.symm

/-- A point off the curve and on no band is an untouched circle. -/
lemma circle4 {x : G} (h : Fr a b c D g i neg (x : G ⧸ D)) :
    Circle a D (col0 a b c g i neg) x := fun d hd =>
  fr_col H I xa xb xc T B (by rw [QuotientGroup.mk_mul_of_mem _ hd]; exact h)

/-- **Proposition 2, one vertex for the long cycle.** -/
theorem done_unit [Fintype G] {e : Unit → G}
    (K : Clu a b c D g i neg (fun _ => ()) e) {S : Finset G}
    (hX : ∀ s ∈ S, ∀ p ∈ tri a b D s, p ∉ X0 a b c D g i neg e)
    (hS : JoinsV a b (fun x : G => bagOf a b c D g i neg (fun _ => ()) e (x : G ⧸ D)) S)
    (hcard : 2 * S.card + 1 ≤ Nat.card (BagT a b c D g i neg (fun _ => ()) e)) :
    ∃ (S' : Finset G) (col : G → G), Fin4 a b c g i neg e S S' col := by
  obtain ⟨h1, h2, h3⟩ := joins_of_bags H I xa xb xc T B K hX hS hcard
  have : Finite (VT a b c D g i neg (fun _ : G ⧸ D => ())) := Set.finite_range _
  have := Fintype.ofFinite (VT a b c D g i neg (fun _ : G ⧸ D => ()))
  rw [Nat.card_eq_fintype_card] at h3
  suffices h : ∃ col, Done a b c (col0 a b c g i neg) (S ∪ Finset.univ.image e) col by
    obtain ⟨col, h⟩ := h
    exact ⟨_, col, fin4 h h1⟩
  refine done_of_tree H.toHex I (col0_valid H (B.cv H xb xc T)) (verT_surj H xb xc T B _)
    (fun x y => ⟨fun h => reach_of_ver H I xa xb xc T B _ (Or.inl (Subtype.ext_iff.1 h)),
      fun h => Subtype.ext ?_⟩) h1 h2 h3
  rcases ver_reach H xb xc T B (fun _ => ()) h with h | ⟨z, z', h1, h2⟩
  · exact h
  · exact h1.trans h2.symm

/-- **Proposition 2, the long cycle split into two vertices.** -/
theorem done_bool [Fintype G] {e : Bool → G}
    (K : Clu a b c D g i neg (fun p => decide (¬ ∃ k, p = (g k : G ⧸ D))) e) {S : Finset G}
    (hX : ∀ s ∈ S, ∀ p ∈ tri a b D s, p ∉ X0 a b c D g i neg e)
    (hS : JoinsV a b (fun x : G =>
      bagOf a b c D g i neg (fun p => decide (¬ ∃ k, p = (g k : G ⧸ D))) e (x : G ⧸ D)) S)
    (hcard : 2 * S.card + 1 ≤
      Nat.card (BagT a b c D g i neg (fun p => decide (¬ ∃ k, p = (g k : G ⧸ D))) e)) :
    ∃ (S' : Finset G) (col : G → G), Fin4 a b c g i neg e S S' col := by
  obtain ⟨h1, h2, h3⟩ := joins_of_bags H I xa xb xc T B K hX hS hcard
  have : Finite (VT a b c D g i neg (fun p : G ⧸ D => decide (¬ ∃ k, p = (g k : G ⧸ D)))) :=
    Set.finite_range _
  have := Fintype.ofFinite (VT a b c D g i neg (fun p : G ⧸ D => decide (¬ ∃ k, p = (g k : G ⧸ D))))
  rw [Nat.card_eq_fintype_card] at h3
  have m0 : ∀ z : Bool, (Sum.inl z : Bool ⊕ Quotient (Bs a b c D g i)) ∈
      Set.range (lab a b c D g i neg fun p => decide (¬ ∃ k, p = (g k : G ⧸ D))) := fun z =>
    ⟨_, by rw [ShortChains.lab_on _ (K.onC z), K.val z]⟩
  suffices h : ∃ col, Done a b c (col0 a b c g i neg) (S ∪ Finset.univ.image e) col by
    obtain ⟨col, h⟩ := h
    exact ⟨_, col, fin4 h h1⟩
  exact done_of_split (split H I xa xb xc T B (fun _ => rfl) h1 (z₁ := ⟨_, m0 true⟩)
    (z₂ := ⟨_, m0 false⟩) rfl rfl) I (col0_valid H (B.cv H xb xc T)) H.toHex (verT_surj H xb xc T B _)
    (fun h => by have := Subtype.ext_iff.1 h; simp at this) xa xb xc h2 h3

omit H I xa xb xc T B in
/-- The leaf hexagon `f` meets no point of `X0`, no cluster and no component of three points, and its
two leaves are both on bands or both on none. -/
structure Leaf4 (a b c : G) (D : Subgroup G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ) (neg : ZMod 4 → Prop)
    {Z : Type} (e : Z → G) (f : G) : Prop where
  off : ∀ p ∈ tri a b D f, p ∉ X0 a b c D g i neg e
  far : ∀ p ∈ tri a b D f, p ∉ Set.range (tp a b D e)
  cln : ∀ p ∈ tri a b D f, ¬ Dirty a b c D g i neg p
  twin : (∃ q, Bd a b c D g i (f * a : G) q) ↔ ∃ q, Bd a b c D g i (f * b * a : G) q

/-- **Twin ears for 4-chains.** -/
theorem ears4 [Fintype G] {Z : Type} {φ : G ⧸ D → Z} {e : Z → G} (K : Clu a b c D g i neg φ e)
    {f : G} (L : Leaf4 a b c D g i neg e f) {X₀ : Finset (G ⧸ D)}
    (A : Fit a b D X₀ (bagOf a b c D g i neg φ e) f)
    (hX₀ : ∀ p, p ∈ X0 a b c D g i neg e → p ∈ X₀)
    {S : Finset G} (hX : ∀ s ∈ S, ∀ p ∈ tri a b D s, p ∉ grow a b X₀ (bagOf a b c D g i neg φ e) f)
    (hS : JoinsV a b (fun x : G => rbag (A.base H) (x : G ⧸ D)) S)
    (hcard : 2 * S.card + 1 ≤ Nat.card (Rest a b (bagOf a b c D g i neg φ e) f))
    (fin : ∀ S : Finset G, (∀ s ∈ S, ∀ p ∈ tri a b D s, p ∉ X0 a b c D g i neg e) →
      JoinsV a b (fun x : G => bagOf a b c D g i neg φ e (x : G ⧸ D)) S →
      2 * S.card + 1 ≤ Nat.card (BagT a b c D g i neg φ e) →
      ∃ (S' : Finset G) (col : G → G), Fin4 a b c g i neg e S S' col) :
    ∃ col, Ears a b c D col f := by
  set bag := bagOf a b c D g i neg φ e with hbag
  have : Finite (BagT a b c D g i neg φ e) := Set.finite_range _
  obtain ⟨t1, t2, t3, t4⟩ := A.tree H hX hS hcard
  obtain ⟨S', col, R, hsub, hin, hf⟩ := fin _ (fun s hs p hp h => t1 s hs p hp (hX₀ p h)) t3 t4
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
      have h' : Bnd a b c D g i p q := h
      have r : (Bs a b c D g i) p q := (bs_iff H xb xc T B).2 (Or.inr (Or.inl h'))
      have n : ∀ t, ¬ (Bs a b c D g i) p (tp a b D e t) := fun t h1 =>
        L.off p hp (Or.inr ⟨t, h1, fun h2 => L.far p hp ⟨t, h2.symm⟩⟩)
      refine ⟨?_, ?_, ?_⟩
      · rintro (h1 | ⟨t, h1, -⟩)
        · exact Bnd.off H xb xc T B h'.symm h1
        · exact n t ((Bs a b c D g i).trans r h1)
      · rintro ⟨t, rfl⟩; exact n t r
      · exact ManyNeighbours.bag_same H xb xc T B (Bnd.off H xb xc T B h'.symm)
          (Bnd.off H xb xc T B h') ((Bs a b c D g i).symm r)
    obtain ⟨u1, u2, u3⟩ := pq m1 hq₁
    obtain ⟨v1, v2, v3⟩ := pq m2 hq₂
    obtain ⟨y₁, B1, e1, e1'⟩ := band4 H I xa xb xc T B hq₁ (L.cln _ m1)
    obtain ⟨y₂, B2, e2, e2'⟩ := band4 H I xa xb xc T B hq₂ (L.cln _ m2)
    obtain ⟨n1, n2, n3⟩ := A.ne H
    refine ⟨col, R.ears_band H I hf hfS B1 B2 e1 e2 ?_ ?_ ?_ ?_ fun s hs hsf x hx => ⟨?_, ?_, ?_, ?_⟩⟩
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
    have c1 := circle4 H I xa xb xc T B ⟨(clean_iff.1 (L.cln _ m1)).1, hk⟩
    have c2 := circle4 H I xa xb xc T B ⟨(clean_iff.1 (L.cln _ m2)).1, hk'⟩
    exact ⟨col, (R.ear H I hfS c1 c2 fun s hs hsf x hx =>
      ⟨(far s hs hsf x hx _ (L.off _ m1) (L.far _ m1) (Or.inl rfl)).symm,
        (far s hs hsf x hx _ (L.off _ m2) (L.far _ m2) (Or.inr rfl)).symm⟩).ears⟩

end

end OverlapDense
