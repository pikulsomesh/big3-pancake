import OverlapDense.Leaf
import Reflection.Short3
import Dense.TreeBags

/-! 3-chains: from a tree on the bags with a leaf hexagon to a Hamilton cycle with twin ears. -/

namespace OverlapDense

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders SmallTurns
open ShortChains hiding Wt cv wz ph bag3 ph_false ph_other card_bags3 bag3_eq bags3 vt_surj bag3_ph
  joins3 hamilton3 card_split
open OddShort (cut_col fr_col split3)
open OddOverlap (Circle)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {l₀ : ZMod 3} {σ : Prop}

section
variable (H : Pts a b c D) (I : Invs a b c)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg)
  {e : Sp a b c D g i neg l₀ σ → G} (K : Chx a b c D g i neg l₀ σ e)
include H I xa xb xc T B

/-- A clean point on a band is one end of a pair. -/
lemma band3 {p q : G ⧸ D} (h : Bd a b c D g i p q) (hc : ¬ Dirty a b c D g i neg p) :
    ∃ y, Band a b c D (col0 a b c g i neg) y ∧ ((y * a : G) : G ⧸ D) = p ∧
      ((y * b * a : G) : G ⧸ D) = q := by
  have C := B.cv3 H xb xc T
  have hc' := clean_band h hc
  obtain ⟨k, j, s, j0, hj, e1, e2⟩ := h
  have hcl : ∀ s, ¬ Dirty a b c D g i neg (nb a b (g k * (c * b) ^ j) s : G) := fun s' => by
    by_cases hs : s = s'
    · subst hs; rwa [← e1]
    · obtain rfl := bool_not hs; rwa [← e2]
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
lemma circle3 {x : G} (h : Fr a b c D g i neg (x : G ⧸ D)) :
    Circle a D (col0 a b c g i neg) x := fun d hd =>
  fr_col H I xa xb xc T B (by rw [QuotientGroup.mk_mul_of_mem _ hd]; exact h)

include K

/-- `SmallTurns.hamilton3`, with the final 2-factor. -/
theorem done3 [Fintype G] (hn : neg l₀) (z₀ : Sp a b c D g i neg l₀ σ)
    {S : Finset G} (hX : ∀ s ∈ S, ∀ p ∈ tri a b D s, ¬ Dirty a b c D g i neg p)
    (hS : JoinsV a b (fun x : G => bag3 K H z₀ (x : G ⧸ D)) S)
    (hcard : 2 * S.card + 1 ≤ Nat.card (Wt a b c D g i neg l₀ σ e)) :
    ∃ (S' : Finset G) (col : G → G), Done a b c (col0 a b c g i neg) S' col ∧ S ⊆ S' ∧
      (∀ s ∈ S', s ∈ S ∨ ∃ z, s = e z) ∧ ∀ s ∈ S', ∀ x ∈ hexagon a b s, col0 a b c g i neg x = a := by
  have C := B.cv3 H xb xc T
  have := Fintype.ofFinite (Sp a b c D g i neg l₀ σ)
  have := Fintype.ofFinite (Vt a b c D g i neg l₀ σ)
  obtain ⟨h1, h2, h3⟩ := joins3 H xb xc T B K z₀ hX hS hcard
  rw [Nat.card_eq_fintype_card] at h3
  have hsurj : Function.Surjective (vt a b c D g i neg l₀ σ) := vt_surj H xb xc T B
  suffices h : ∃ col, Done a b c (col0 a b c g i neg) (S ∪ Finset.univ.image e) col by
    obtain ⟨col, h⟩ := h
    exact ⟨S ∪ Finset.univ.image e, col, h, Finset.subset_union_left, fun s hs =>
      (Finset.mem_union.1 hs).imp id fun hs => by
        obtain ⟨z, -, h⟩ := Finset.mem_image.1 hs; exact ⟨z, h.symm⟩, h1⟩
  by_cases hσ : σ
  · obtain ⟨z₁, z₂, k1, k2, -, P⟩ := split3 H I xa xb xc T B K hσ hn hX h1
    exact done_of_split P I (col0_valid H C) H.toHex hsurj
      (fun h => by have := congrArg (fun z => z.1.2) (Sum.inr.inj h); simp [k1, k2] at this)
      xa xb xc h2 h3
  · exact done_of_tree H.toHex I (col0_valid H C) hsurj
      (fun x y => ⟨reach_of_vt H I xa xb xc T B, fun h =>
        (vt_reach H xb xc T B h).resolve_right fun h => hσ h.2.2.1⟩) h1 h2 h3

omit H I xa xb xc T B K in
/-- The leaf hexagon `f` meets no dirty point and no cluster, and its two leaves are both on bands or
both on none. -/
structure Leaf3 (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (neg : ZMod 3 → Prop)
    (e : Sp a b c D g i neg l₀ σ → G) (f : G) : Prop where
  cln : ∀ p ∈ tri a b D f, ¬ Dirty a b c D g i neg p
  far : ∀ p ∈ tri a b D f, ∀ z s, p ∉ cl a b c D g i (nb a b (e z) s : G)
  twin : (∃ q, Bd a b c D g i (f * a : G) q) ↔ ∃ q, Bd a b c D g i (f * b * a : G) q

omit I xa in
/-- There is a leaf hexagon off a small set. -/
lemma exists_leaf3 [Finite G] (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1) (z₀ : Sp a b c D g i neg l₀ σ)
    (X : Finset (G ⧸ D)) (hX : 2 * X.card < orderOf (c * b))
    (h1 : ∀ p, Dirty a b c D g i neg p → p ∈ X)
    (h2 : ∀ p z s, p ∈ cl a b c D g i (nb a b (e z) s : G) → p ∈ X) {X₀ : Finset (G ⧸ D)}
    (h3 : X₀ ⊆ X) : ∃ f, Leaf3 a b c D g i neg e f ∧ Fit a b D X₀ (bag3 K H z₀) f := by
  obtain ⟨f₀, hf₀⟩ := exists_hex H hF X hX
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
  have hc : ∀ p ∈ tri a b D f, ¬ Dirty a b c D g i neg p := fun p hp h => hf₀ p hp (h1 p h)
  refine ⟨f, ⟨hc, fun p hp z s h => hf₀ p hp (h2 p z s h), htw⟩, fun p hp h => hf₀ p hp (h3 h),
    fun p hp q hq hpq => ?_⟩
  by_contra hne
  rcases bag3_eq K H (hc p hp) (hc q hq) hpq with ⟨z, s, s', h4, -⟩ | h4
  · exact hf₀ p hp (h2 p z s h4)
  · obtain ⟨k, j, s, h0, hj, e1, e2⟩ := (cl_eq h4).resolve_left (Ne.symm hne)
    have h5 : hx a b f = hx a b (g k * (c * b) ^ j) :=
      T hne ((mem_tri_hx H).1 hp) ((mem_tri_hx H).1 hq)
        (by rw [e1]; exact On.nb H _ _) (by rw [e2]; exact On.nb H _ _)
    refine hc (g k : G) ((mem_tri_hx H).2 ?_) (dirtyP H xb xc T B k)
    have := onP3 H xb xc B k j
    rw [← h5] at this; exact this

/-- **Twin ears for 3-chains.** -/
theorem ears3 [Fintype G] (hn : neg l₀) (z₀ : Sp a b c D g i neg l₀ σ) {f : G}
    (L : Leaf3 a b c D g i neg e f) {X₀ : Finset (G ⧸ D)} (A : Fit a b D X₀ (bag3 K H z₀) f)
    (hX₀ : ∀ p, Dirty a b c D g i neg p → p ∈ X₀)
    {S : Finset G} (hX : ∀ s ∈ S, ∀ p ∈ tri a b D s, p ∉ grow a b X₀ (bag3 K H z₀) f)
    (hS : JoinsV a b (fun x : G => rbag (A.base H) (x : G ⧸ D)) S)
    (hcard : 2 * S.card + 1 ≤ Nat.card (Rest a b (bag3 K H z₀) f)) :
    ∃ col, Ears a b c D col f := by
  have C := B.cv3 H xb xc T
  obtain ⟨t1, t2, t3, t4⟩ := A.tree H hX hS hcard
  obtain ⟨S', col, R, hsub, hin, hf⟩ := done3 H I xa xb xc T B K hn z₀
    (fun s hs p hp h => t1 s hs p hp (hX₀ p h)) t3 t4
  have hfS := hsub (Finset.mem_insert_self f S)
  have m1 : ((f * a : G) : G ⧸ D) ∈ tri a b D f := by simp [tri]
  have m2 : ((f * b * a : G) : G ⧸ D) ∈ tri a b D f := by simp [tri]
  have far : ∀ s ∈ S', s ≠ f → ∀ x ∈ hexagon a b s, ∀ p : G ⧸ D, ¬ Dirty a b c D g i neg p →
      (∀ z s, p ∉ cl a b c D g i (nb a b (e z) s : G)) →
      bag3 K H z₀ p = bag3 K H z₀ (f * a : G) ∨ bag3 K H z₀ p = bag3 K H z₀ (f * b * a : G) →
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
        have h6 := (vt_inr (K.ho z).val).1
        rw [rep_not fun h' => by
          have := (K.ho z).free _ (mem_hexagon_self _)
          rw [ShortChains.col_c H C (Inner.inC H h')] at this; exact I.ac this.symm, ← h5] at h6
        exact hp h6
      · exact hp' z s' (by rw [h]; exact Or.inl rfl)
  by_cases hk : ∃ q, Bd a b c D g i (f * a : G) q
  · obtain ⟨q₁, hq₁⟩ := hk
    obtain ⟨q₂, hq₂⟩ := L.twin.1 ⟨q₁, hq₁⟩
    have pq : ∀ {p q}, p ∈ tri a b D f → Bd a b c D g i p q → ¬ Dirty a b c D g i neg q ∧
        (∀ z s, q ∉ cl a b c D g i (nb a b (e z) s : G)) ∧ bag3 K H z₀ q = bag3 K H z₀ p := by
      intro p q hp h
      have h3 := clean_band h (L.cln p hp)
      refine ⟨h3, fun z s h4 => ?_, (Dense.bag3_of_cl K H z₀ (L.cln p hp) h3
        (cl_band h (L.cln p hp))).symm⟩
      have h5 := Dense.cl_of_mem K h4
      rw [← cl_band h (L.cln p hp)] at h5
      exact L.far p hp z s (by rw [← h5]; exact Or.inl rfl)
    obtain ⟨u1, u2, u3⟩ := pq m1 hq₁
    obtain ⟨v1, v2, v3⟩ := pq m2 hq₂
    obtain ⟨y₁, B1, e1, e1'⟩ := band3 H I xa xb xc T B hq₁ (L.cln _ m1)
    obtain ⟨y₂, B2, e2, e2'⟩ := band3 H I xa xb xc T B hq₂ (L.cln _ m2)
    obtain ⟨n1, n2, n3⟩ := A.ne H
    refine ⟨col, R.ears_band H I hf hfS B1 B2 e1 e2 ?_ ?_ ?_ ?_ fun s hs hsf x hx => ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [e1']; intro h; exact n1 (by rw [← h, u3])
    · rw [e1']; intro h; exact n3 (by rw [← h, u3])
    · rw [e2']; intro h; exact n2 (by rw [← h, v3])
    · rw [e2']; intro h; exact n3 (by rw [← h, v3])
    · exact far s hs hsf x hx _ (L.cln _ m1) (L.far _ m1) (Or.inl rfl)
    · exact far s hs hsf x hx _ (L.cln _ m2) (L.far _ m2) (Or.inr rfl)
    · rw [e1']; exact far s hs hsf x hx _ u1 u2 (Or.inl u3)
    · rw [e2']; exact far s hs hsf x hx _ v1 v2 (Or.inr v3)
  · have hk' : ¬ ∃ q, Bd a b c D g i (f * b * a : G) q := fun h => hk (L.twin.2 h)
    push Not at hk hk'
    have c1 := circle3 H I xa xb xc T B ⟨(clean_iff.1 (L.cln _ m1)).1, hk⟩
    have c2 := circle3 H I xa xb xc T B ⟨(clean_iff.1 (L.cln _ m2)).1, hk'⟩
    exact ⟨col, (R.ear H I hfS c1 c2 fun s hs hsf x hx =>
      ⟨(far s hs hsf x hx _ (L.cln _ m1) (L.far _ m1) (Or.inl rfl)).symm,
        (far s hs hsf x hx _ (L.cln _ m2) (L.far _ m2) (Or.inr rfl)).symm⟩).ears⟩

end

end OverlapDense
