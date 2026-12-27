import Explicit.Flags

/-! The cut condition (Z2) for the loop: sections 3 and 4 of `EXPLICIT_LENGTH.md` joined. Take a
set `B` with the fewest flags, and then the fewest points, that violates (Z2). Its translates under
the symmetry group of the loop are equal or disjoint, so few flags leave it, so it has few points,
and small sets do not violate (Z2). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace Tiling

open Tits HardCase Finset
open Classical

universe u

variable {l m : ℕ} {hl : 4 ≤ l} {hm : 5 ≤ m}
variable {W : Type} [Group W] {cs : CoxeterSystem (triM l m hl hm) W}
variable {G : Type u} [Group G] [Fintype G] {a b c : G} {χ : G →* ℤˣ} {π : W →* G} {R : ℕ}

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)

/-- a set of points that cuts a component outside `Z` -/
structure Gd (a b : G) (D : Subgroup G) (Z B : Finset (G ⧸ D)) : Prop where
  rel : ∀ p ∈ B, ∀ q ∈ B, HardCase.Rel a b D Z p q
  cut : ∃ p ∈ B, ∃ q, q ∉ B ∧ HardCase.Rel a b D Z p q

variable {D : Subgroup G} {Z B C : Finset (G ⧸ D)}

lemma Gd.out (h : Gd a b D Z B) {p : G ⧸ D} (hp : p ∈ B) : p ∉ Z := (h.rel p hp p hp).1

lemma flS_union (B C : Finset (G ⧸ D)) (hB : ∀ p ∈ B, p ∉ Z) (hC : ∀ p ∈ C, p ∉ Z) :
    (flS a b D Z (B ∩ C)).card + (flS a b D Z (B ∪ C)).card ≤ (flS a b D Z B).card + (flS a b D Z C).card := by
  rw [← card_union_add_card_inter (flS a b D Z B), ← card_union_add_card_inter (flS a b D Z (B ∩ C))]
  refine Nat.add_le_add (card_le_card fun g => ?_) (card_le_card fun g => ?_)
  · simp only [mem_union, mem_flS, mem_inter]
    rintro (⟨⟨p, hp, h1, h2⟩, q, hq, h3, h4⟩ | ⟨⟨p, hp, h1⟩, q, hq, h3, h4⟩)
    · by_cases h : q ∈ B
      · exact Or.inr ⟨⟨p, hp, h2⟩, q, hq, fun h' => h3 ⟨h, h'⟩, h4⟩
      · exact Or.inl ⟨⟨p, hp, h1⟩, q, hq, h, h4⟩
    · rcases h1 with h1 | h1
      · exact Or.inl ⟨⟨p, hp, h1⟩, q, hq, fun h => h3 (Or.inl h), h4⟩
      · exact Or.inr ⟨⟨p, hp, h1⟩, q, hq, fun h => h3 (Or.inr h), h4⟩
  · simp only [mem_union, mem_flS, mem_inter]
    rintro ⟨⟨⟨p, hp, h1, h2⟩, -⟩, -, q, hq, h3, h4⟩
    exact ⟨⟨⟨p, hp, h1⟩, q, hq, fun h => h3 (Or.inl h), h4⟩, ⟨p, hp, h2⟩, q, hq, fun h => h3 (Or.inr h), h4⟩

lemma mem_smul_image {x : G} {p : G ⧸ D} : p ∈ B.image (fun p => x • p) ↔ x⁻¹ • p ∈ B := by
  rw [mem_image]
  exact ⟨fun ⟨q, hq, h⟩ => by rw [← h, inv_smul_smul]; exact hq, fun h => ⟨_, h, smul_inv_smul _ _⟩⟩

lemma flS_smul {x : G} (hx : ∀ p : G ⧸ D, x • p ∈ Z ↔ p ∈ Z) :
    (flS a b D Z (B.image fun p => x • p)).card = (flS a b D Z B).card := by
  refine (card_bij (fun g _ => x * g) (fun g hg => ?_) (fun _ _ _ _ h => mul_left_cancel h) fun g hg => ?_).symm
  · rw [mem_flS] at hg ⊢
    obtain ⟨⟨p, hp, h1⟩, q, hq, h2, h3⟩ := hg
    exact ⟨⟨x • p, (Pts.mem_tri_smul x g p).2 hp, mem_image_of_mem _ h1⟩, x • q, (Pts.mem_tri_smul x g q).2 hq,
      by rw [mem_smul_image, inv_smul_smul]; exact h2, by rw [hx]; exact h3⟩
  · refine ⟨x⁻¹ * g, ?_, by group⟩
    rw [mem_flS] at hg ⊢
    obtain ⟨⟨p, hp, h1⟩, q, hq, h2, h3⟩ := hg
    rw [mem_smul_image] at h1 h2
    refine ⟨⟨x⁻¹ • p, (Pts.mem_tri_smul _ _ _).2 hp, h1⟩, x⁻¹ • q, (Pts.mem_tri_smul _ _ _).2 hq, h2, ?_⟩
    rw [← hx, smul_inv_smul]; exact h3

lemma rel_smul {x : G} (hx : ∀ p : G ⧸ D, x • p ∈ Z ↔ p ∈ Z) {p q : G ⧸ D} (h : HardCase.Rel a b D Z p q) :
    HardCase.Rel a b D Z (x • p) (x • q) := by
  obtain ⟨hp, hq, h⟩ := h
  refine ⟨fun h => hp ((hx p).1 h), fun h => hq ((hx q).1 h), ?_⟩
  let f : outGraph a b D Z →g outGraph a b D Z :=
    { toFun := fun p => ⟨x • p.1, fun h => p.2 ((hx _).1 h)⟩
      map_rel' := by
        rintro ⟨p, hp⟩ ⟨q, hq⟩ ⟨h1, g, h2, h3⟩
        exact ⟨fun h => h1 (Subtype.ext (MulAction.injective x (congrArg Subtype.val h))), x * g,
          (Pts.mem_tri_smul _ _ _).2 h2, (Pts.mem_tri_smul _ _ _).2 h3⟩ }
  exact h.map f

lemma Gd.smul {x : G} (hx : ∀ p : G ⧸ D, x • p ∈ Z ↔ p ∈ Z) (h : Gd a b D Z B) :
    Gd a b D Z (B.image fun p => x • p) := by
  refine ⟨fun p hp q hq => ?_, ?_⟩
  · obtain ⟨p, hp', rfl⟩ := mem_image.1 hp
    obtain ⟨q, hq', rfl⟩ := mem_image.1 hq
    exact rel_smul hx (h.rel p hp' q hq')
  · obtain ⟨p, hp, q, hq, h⟩ := h.cut
    exact ⟨_, mem_image_of_mem _ hp, x • q, by rw [mem_smul_image, inv_smul_smul]; exact hq, rel_smul hx h⟩

/-- a violating set with the fewest flags, then the fewest points -/
structure Mn (a b : G) (D : Subgroup G) (Z B : Finset (G ⧸ D)) : Prop extends Gd a b D Z B where
  le : ∀ C, Gd a b D Z C → (flS a b D Z B).card ≤ (flS a b D Z C).card
  lt : ∀ C, Gd a b D Z C → C.card < B.card → (flS a b D Z B).card < (flS a b D Z C).card

lemma exists_mn (h : Gd a b D Z B) : ∃ C, Mn a b D Z C ∧ (flS a b D Z C).card ≤ (flS a b D Z B).card := by
  let M := Fintype.card (G ⧸ D) + 1
  have hlt : ∀ B : Finset (G ⧸ D), B.card < M := fun B => Nat.lt_succ_of_le (card_le_univ B)
  obtain ⟨C, hC, hmin⟩ := exists_min_image (univ.filter fun C => Gd a b D Z C)
    (fun C => (flS a b D Z C).card * M + C.card) ⟨B, mem_filter.2 ⟨mem_univ _, h⟩⟩
  have key : ∀ C', Gd a b D Z C' → (flS a b D Z C).card ≤ (flS a b D Z C').card := by
    intro C' h'
    have h1 := hmin C' (mem_filter.2 ⟨mem_univ _, h'⟩)
    by_contra h2
    have h3 := Nat.mul_le_mul_right M (Nat.succ_le_of_lt (not_le.1 h2))
    rw [Nat.succ_mul] at h3
    have := hlt C'
    omega
  refine ⟨C, ⟨(mem_filter.1 hC).2, key, fun C' h' h'' => ?_⟩, key B h⟩
  refine lt_of_le_of_ne (key C' h') fun h2 => ?_
  have h1 := hmin C' (mem_filter.2 ⟨mem_univ _, h'⟩)
  simp only [h2] at h1
  omega

namespace Mn
variable (M : Mn a b D Z B)
include M

/-- the other part of the component -/
lemma comp {p : G ⧸ D} (hp : p ∈ B) :
    2 * B.card ≤ (univ.filter fun q => HardCase.Rel a b D Z p q).card := by
  set K := univ.filter fun q => HardCase.Rel a b D Z p q with hK
  have hBK : B ⊆ K := fun q hq => mem_filter.2 ⟨mem_univ _, M.rel p hp q hq⟩
  have hg : Gd a b D Z (K \ B) := by
    refine ⟨fun q hq r hr => ?_, ?_⟩
    · exact (mem_filter.1 (mem_sdiff.1 hq).1).2.symm.trans (mem_filter.1 (mem_sdiff.1 hr).1).2
    · obtain ⟨u, hu, v, hv, h⟩ := M.cut
      exact ⟨v, mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, (M.rel p hp u hu).trans h⟩, hv⟩, u,
        fun h' => (mem_sdiff.1 h').2 hu, h.symm⟩
  have hf : (flS a b D Z (K \ B)).card ≤ (flS a b D Z B).card := by
    refine card_le_card fun g hg => ?_
    rw [mem_flS] at hg ⊢
    obtain ⟨⟨q, hq, h1⟩, r, hr, h2, h3⟩ := hg
    obtain ⟨h4, h5⟩ := mem_sdiff.1 h1
    have h6 := (mem_filter.1 h4).2
    refine ⟨⟨r, hr, ?_⟩, q, hq, h5, h6.2.1⟩
    by_contra h7
    exact h2 (mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, h6.trans (.of_tri h6.2.1 h3 hq hr)⟩, h7⟩)
  have h1 : ¬ (K \ B).card < B.card := fun h => absurd (M.lt _ hg h) (not_lt.2 hf)
  have := card_sdiff_add_card_eq_card hBK
  omega

/-- translates are equal or disjoint -/
lemma translate {x : G} (hx : ∀ p : G ⧸ D, x • p ∈ Z ↔ p ∈ Z) {p : G ⧸ D} (hp : p ∈ B) (hp' : x • p ∈ B) :
    (B.image fun p => x • p) = B := by
  by_contra hne
  set B' := B.image fun p => x • p with hB'
  have hg' : Gd a b D Z B' := M.toGd.smul hx
  have hc : B'.card = B.card := card_image_of_injective _ (MulAction.injective x)
  have hp2 : x • p ∈ B' := mem_image_of_mem _ hp
  have hrel : ∀ q ∈ B ∪ B', HardCase.Rel a b D Z (x • p) q := fun q hq =>
    (mem_union.1 hq).elim (M.rel _ hp' q) (hg'.rel _ hp2 q)
  have hlt : (B ∩ B').card < B.card := by
    refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun h => hne ?_⟩)
    exact (eq_of_subset_of_card_le (inter_eq_left.1 h) hc.le).symm
  have hu := card_union_add_card_inter B B'
  have h0 : 0 < (B ∩ B').card := card_pos.2 ⟨_, mem_inter.2 ⟨hp', hp2⟩⟩
  have g1 : Gd a b D Z (B ∩ B') := by
    refine ⟨fun q hq r hr => M.rel q (mem_inter.1 hq).1 r (mem_inter.1 hr).1, x • p, mem_inter.2 ⟨hp', hp2⟩, ?_⟩
    obtain ⟨q, hq, hq'⟩ := exists_mem_notMem_of_card_lt_card hlt
    exact ⟨q, hq', M.rel _ hp' q hq⟩
  have g2 : Gd a b D Z (B ∪ B') := by
    refine ⟨fun q hq r hr => (hrel q hq).symm.trans (hrel r hr), x • p, mem_union_left _ hp', ?_⟩
    have := M.comp hp'
    obtain ⟨q, hq, hq'⟩ := exists_mem_notMem_of_card_lt_card (show (B ∪ B').card < _ from lt_of_lt_of_le (by omega) this)
    exact ⟨q, hq', (mem_filter.1 hq).2⟩
  have h1 := M.lt _ g1 hlt
  have h2 := M.le _ g2
  have h3 := flS_union (a := a) (b := b) (Z := Z) B B' (fun p hp => M.out hp) fun p hp => hg'.out hp
  rw [hB', flS_smul hx, ← hB'] at h3
  omega

end Mn

namespace Ps
variable (S : Ps cs a b c χ π)
include S

variable {Z B : Finset (G ⧸ (Subgroup.closure {b, c} : Subgroup G))}
  (hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c (Subgroup.closure {b, c}))
include hZ

/-- an edge leaves the set outside the loop -/
lemma fu_pos (h : Gd a b 𝔻 Z B) : (fuS a 𝔻 Z B).Nonempty := by
  obtain ⟨p, hp, q, hq, hp', hq', ⟨w⟩⟩ := h.cut
  obtain ⟨d, -, h1, h2⟩ := w.exists_boundary_dart {x | x.1 ∈ B} hp hq
  obtain ⟨h3, g, h4, h5⟩ := d.adj
  obtain ⟨y, -, e1, e2⟩ := S.flags h4 h5 fun h => h3 (Subtype.ext h)
  exact ⟨g * y, mem_fuS.2 ⟨e1 ▸ h1, e2 ▸ h2, e2 ▸ d.snd.2⟩⟩

/-- **Section 3**: few flags leave a smallest violating set. -/
lemma esc_small (H : Pts a b c 𝔻) (hN : Nat.card 𝔻 = 2 * m) (M : Mn a b 𝔻 Z B)
    (hf : (flS a b 𝔻 Z B).card < 6 * m) : (flS a b 𝔻 Z B).card + 6 ≤ 6 * m ∧ esc 𝔻 B a ≤ 4 * (m - 1) ^ 2 := by
  have h6 : (flS a b 𝔻 Z B).card + 6 ≤ 6 * m := by
    have : Nat.card (Subgroup.closure {a, b} : Subgroup G) ∣ (flS a b 𝔻 Z B).card := by
      refine six_dvd _ fun g hg y hy => ?_
      induction hy using Subgroup.closure_induction_right with
      | one => rwa [mul_one]
      | mul_right x _ y hy h =>
        rw [← mul_assoc]
        rcases hy with rfl | rfl
        · rw [mem_flS, H.tri_a, ← mem_flS]; exact h
        · rw [mem_flS, H.tri_b, ← mem_flS]; exact h
      | mul_inv_cancel x _ y hy h =>
        rw [← mul_assoc]
        rcases hy with rfl | rfl
        · rw [S.L.toPar.ia, mem_flS, H.tri_a, ← mem_flS]; exact h
        · rw [S.L.toPar.ib, mem_flS, H.tri_b, ← mem_flS]; exact h
    rw [S.cardT] at this
    omega
  refine ⟨h6, ?_⟩
  have hfu := fu_le H Z B
  -- the stabilizer
  set E : Finset G := univ.filter fun x => x ∈ loopGroup a b c with hE
  set st := E.filter fun x => (B.image fun p => x • p) = B with hst
  have hEZ : ∀ x ∈ E, ∀ p : G ⧸ 𝔻, x • p ∈ Z ↔ p ∈ Z := fun x hx => S.Z_smul hZ (mem_filter.1 hx).2
  have hs1 : st.card ≤ (fuS a 𝔻 Z B).card := by
    obtain ⟨g, hg⟩ := S.fu_pos hZ M.toGd
    refine card_le_card_of_injOn (fun x => x * g) (fun x hx => ?_) fun _ _ _ _ h => mul_right_cancel h
    obtain ⟨hx, hxB⟩ := mem_filter.1 (mem_coe.1 hx)
    have hB : ∀ p, x • p ∈ B ↔ p ∈ B := fun p => by
      conv_lhs => rw [← hxB, mem_smul_image, inv_smul_smul]
    rw [mem_fuS] at hg
    refine mem_coe.2 (mem_fuS.2 ?_)
    simp only [mul_assoc, ← Pts.smul_mk x]
    rw [hB, hB, hEZ x hx]; exact hg
  -- the flags into the loop
  have hs2 : E.card * (fzS a 𝔻 Z B).card ≤
      (univ.filter fun g : G => (g : G ⧸ 𝔻) ∉ Z ∧ ((g * a : G) : G ⧸ 𝔻) ∈ Z).card * st.card := by
    set V := univ.filter fun g : G => (g : G ⧸ 𝔻) ∉ Z ∧ ((g * a : G) : G ⧸ 𝔻) ∈ Z with hV
    rw [← card_product, ← smul_eq_mul, ← sum_const]
    have h0 : ∀ x ∈ E ×ˢ fzS a 𝔻 Z B, x.1 * x.2 ∈ V := by
      rintro ⟨x, g⟩ h
      obtain ⟨hx, hg⟩ := mem_product.1 h
      rw [mem_fzS] at hg
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      simp only [mul_assoc, ← Pts.smul_mk x]
      rw [hEZ x hx, hEZ x hx]; exact ⟨M.out hg.1, hg.2⟩
    rw [card_eq_sum_card_fiberwise h0]
    refine sum_le_sum fun h _ => ?_
    rcases eq_empty_or_nonempty ((E ×ˢ fzS a 𝔻 Z B).filter fun x => x.1 * x.2 = h) with h1 | ⟨⟨x₀, g₀⟩, h1⟩
    · rw [h1]; simp
    obtain ⟨h1, h2⟩ := mem_filter.1 h1
    obtain ⟨hx₀, hg₀⟩ := mem_product.1 h1
    simp only at h2 hx₀ hg₀
    refine card_le_card_of_injOn (fun y => y.1⁻¹ * x₀) ?_ ?_
    · rintro ⟨x, g⟩ hy
      obtain ⟨hy, hy2⟩ := mem_filter.1 (mem_coe.1 hy)
      obtain ⟨hx, hg⟩ := mem_product.1 hy
      simp only at hy2 hx hg
      have hE' : x⁻¹ * x₀ ∈ E := mem_filter.2 ⟨mem_univ _, mul_mem (inv_mem (mem_filter.1 hx).2) (mem_filter.1 hx₀).2⟩
      refine mem_coe.2 (mem_filter.2 ⟨hE', M.translate (hEZ _ hE') (mem_fzS.1 hg₀).1 ?_⟩)
      rw [Pts.smul_mk, mul_assoc, h2, ← hy2, inv_mul_cancel_left]; exact (mem_fzS.1 hg).1
    · rintro ⟨x, g⟩ hy ⟨x', g'⟩ hy' e
      have e1 : x = x' := inv_injective (mul_right_cancel e)
      subst e1
      have e2 := (mem_filter.1 (mem_coe.1 hy)).2.trans (mem_filter.1 (mem_coe.1 hy')).2.symm
      exact Prod.ext rfl (mul_left_cancel e2)
  have hk := S.hk
  have h1 := S.wz hZ hN
  have h2 := S.E_ge
  have h3 : E.card = Nat.card (loopGroup a b c) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← h3] at h2
  have h4 := esc_le (a := a) Z B
  generalize orderOf (turn a b c) = k at *
  generalize (fuS a 𝔻 Z B).card = fu at *
  generalize (fzS a 𝔻 Z B).card = fz at *
  generalize st.card = s at *
  generalize E.card = e at *
  generalize (univ.filter fun g : G => (g : G ⧸ 𝔻) ∉ Z ∧ ((g * a : G) : G ⧸ 𝔻) ∈ Z).card = v at *
  generalize (flS a b 𝔻 Z B).card = f at *
  obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h5 : v ≤ k * (4 * x - 2) := by
    have : k * (4 * x - 2) + 6 * k = 4 * (x + 1) * k := by
      obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
      rw [show 4 * (y + 1) - 2 = 4 * y + 2 by omega]; ring
    omega
  have h7 : (2 * k) * fz ≤ (2 * k) * ((2 * x - 1) * fu) := by
    calc (2 * k) * fz ≤ e * fz := Nat.mul_le_mul_right _ h2
      _ ≤ v * s := hs2
      _ ≤ k * (4 * x - 2) * fu := Nat.mul_le_mul h5 hs1
      _ = _ := by rw [show 4 * x - 2 = 2 * (2 * x - 1) by omega]; ring
  have h8 := Nat.le_of_mul_le_mul_left h7 (by omega)
  have h9 : fu ≤ 2 * x := by omega
  calc esc 𝔻 B a ≤ fu + fz := h4
    _ ≤ fu + (2 * x - 1) * fu := by omega
    _ = 2 * x * fu := by
      obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
      rw [show 2 * (y + 1) - 1 = 2 * y + 1 by omega]; ring
    _ ≤ 2 * x * (2 * x) := Nat.mul_le_mul_left _ h9
    _ = _ := by ring

/-- the counts at the triples of a violating set -/
lemma count_cut (H : Pts a b c 𝔻) (hN : Nat.card 𝔻 = 2 * m) (hB : ∀ p ∈ B, p ∉ Z) :
    12 * m * B.card ≤ 2 * (flS a b 𝔻 Z B).card + 3 * X a b 𝔻 B + 3 * m * B.card ∧
    (B.card ≤ 1 → 6 * m * B.card ≤ (flS a b 𝔻 Z B).card) := by
  let i : G → ℕ := fun g => ((tri a b 𝔻 g).filter fun p => p ∈ B).card
  let f : G → ℕ := fun g => if (∃ p ∈ tri a b 𝔻 g, p ∈ B) ∧ ∃ p ∈ tri a b 𝔻 g, p ∉ B ∧ p ∉ Z then 1 else 0
  have hf : (flS a b 𝔻 Z B).card = ∑ g, f g := by unfold flS; rw [card_filter]
  have hi : ∑ g, i g = 6 * m * B.card := by
    have h1 := sum_flags H (Ω := univ) (fun g _ => mem_univ _) (fun g _ => mem_univ _) (fun _ p => p ∈ B)
    have h2 := card_pts (D := 𝔻) B
    rw [hN] at h2
    calc ∑ g, i g = 3 * (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ B).card := by convert h1
      _ = _ := by rw [h2]; ring
  have key : ∀ g, i g ≠ 0 → f g = 0 → 2 ≤ i g := by
    intro g h1 h2
    obtain ⟨p, hp⟩ := card_pos.1 (Nat.pos_of_ne_zero h1)
    obtain ⟨hp, hpB⟩ := mem_filter.1 hp
    have h3 : ∀ q ∈ tri a b 𝔻 g, q ∉ B → q ∈ Z := by
      by_contra h
      push Not at h
      obtain ⟨q, h3, h4, h5⟩ := h
      have : f g = 1 := ite_eq_left ⟨⟨p, hp, hpB⟩, q, h3, h4, h5⟩
      omega
    have h4 : ((tri a b 𝔻 g).filter fun p => p ∈ Z) = (tri a b 𝔻 g).filter fun p => ¬ p ∈ B :=
      filter_congr fun q hq => ⟨fun h h' => hB q h' h, h3 q hq⟩
    have h5 := card_filter_add_card_filter_not (s := tri a b 𝔻 g) (fun p => p ∈ B)
    rw [H.tri_card, ← h4] at h5
    have h6 := S.z1 hZ H g
    have h7 : i g = ((tri a b 𝔻 g).filter fun p => p ∈ B).card := rfl
    omega
  have hi3 : ∀ g, i g ≤ 3 := fun g => (card_filter_le _ _).trans (H.tri_card g).le
  constructor
  · -- `4 i ≤ 4 f + 6 (i - 1) + i`
    have h1 : ∀ g, 4 * i g ≤ 4 * f g + 6 * (i g - 1) + i g := by
      intro g
      have := key g
      have := hi3 g
      by_cases h0 : f g = 0
      · by_cases h : i g = 0 <;> omega
      · omega
    have h2 := sum_le_sum fun g (_ : g ∈ (univ : Finset G)) => h1 g
    simp only [sum_add_distrib, ← mul_sum] at h2
    rw [hi, ← hf] at h2
    have h3 : ∑ g, (i g - 1) = X a b 𝔻 B := rfl
    rw [h3] at h2
    have e1 : 12 * m * B.card = 12 * (m * B.card) := by ring
    have e2 : 6 * m * B.card = 6 * (m * B.card) := by ring
    have e3 : 3 * m * B.card = 3 * (m * B.card) := by ring
    omega
  · intro h1
    rw [← hi, hf]
    refine sum_le_sum fun g _ => ?_
    have h2 : i g ≤ 1 := (card_le_card fun p hp => (mem_filter.1 hp).2).trans h1
    have := key g
    by_cases h : i g = 0 <;> omega

/-- (Z2) holds for every set that cuts a component, if there is no small violating set. -/
theorem cut_of (H : Pts a b c 𝔻) (hN : Nat.card 𝔻 = 2 * m)
    (hno : ∀ C : Finset (G ⧸ 𝔻), 2 ≤ C.card → 2 * C.card ≤ Fintype.card (G ⧸ 𝔻) →
      esc 𝔻 C a ≤ 4 * (m - 1) ^ 2 → (∀ p ∈ C, p ∉ Z) → (flS a b 𝔻 Z C).card + 6 ≤ 6 * m → False)
    (B : Finset (G ⧸ 𝔻))
    (h : ∃ x y : {p // p ∉ Z}, x.1 ∈ B ∧ y.1 ∉ B ∧ (outGraph a b 𝔻 Z).Reachable x y) : Z2 a b 𝔻 Z B := by
  obtain ⟨x, y, hx, hy, hxy⟩ := h
  have hr : HardCase.Rel a b 𝔻 Z x.1 y.1 := ⟨x.2, y.2, hxy⟩
  by_contra hcon
  have hcon : (flS a b 𝔻 Z B).card < 6 * m := by
    have : ¬ 3 * Nat.card 𝔻 ≤ (flS a b 𝔻 Z B).card := hcon
    rw [hN] at this; omega
  -- the part in one component
  set B₁ := B.filter fun q => HardCase.Rel a b 𝔻 Z x.1 q with hB₁
  have g1 : Gd a b 𝔻 Z B₁ := by
    refine ⟨fun p hp q hq => (mem_filter.1 hp).2.symm.trans (mem_filter.1 hq).2, x.1,
      mem_filter.2 ⟨hx, .refl x.2⟩, y.1, fun h => hy (mem_filter.1 h).1, hr⟩
  have f1 : (flS a b 𝔻 Z B₁).card ≤ (flS a b 𝔻 Z B).card := by
    refine card_le_card fun g hg => ?_
    rw [mem_flS] at hg ⊢
    obtain ⟨⟨p, hp, h1⟩, q, hq, h2, h3⟩ := hg
    obtain ⟨h4, h5⟩ := mem_filter.1 h1
    exact ⟨⟨p, hp, h4⟩, q, hq, fun h => h2 (mem_filter.2 ⟨h, h5.trans (.of_tri h5.2.1 h3 hp hq)⟩), h3⟩
  obtain ⟨C, M, f2⟩ := exists_mn g1
  obtain ⟨e1, e2⟩ := S.esc_small hZ H hN M (by omega)
  obtain ⟨p, hp, -⟩ := M.cut
  have e3 : 2 * C.card ≤ Fintype.card (G ⧸ 𝔻) := (M.comp hp).trans (card_le_univ _)
  obtain ⟨-, e6⟩ := S.count_cut hZ H hN (B := C) fun p hp => M.out hp
  have e7 : 0 < C.card := card_pos.2 ⟨p, hp⟩
  by_cases h1 : C.card ≤ 1
  · have := e6 h1
    rw [show C.card = 1 by omega] at this
    omega
  · exact hno C (by omega) e3 e2 (fun p hp => M.out hp) e1

end Ps

namespace Sh
open Ps
variable (S : Sh cs a b c χ π R)
include S

variable {Z B : Finset (G ⧸ (Subgroup.closure {b, c} : Subgroup G))}
  (hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c (Subgroup.closure {b, c}))
include hZ

/-- **(Z2) holds** for every set that cuts a component. -/
theorem cut (hR8 : l + 8 ≤ R) (H : Pts a b c 𝔻) (hN : Nat.card 𝔻 = 2 * m) (B : Finset (G ⧸ 𝔻))
    (h : ∃ x y : {p // p ∉ Z}, x.1 ∈ B ∧ y.1 ∉ B ∧ (outGraph a b 𝔻 Z).Reachable x y) : Z2 a b 𝔻 Z B := by
  refine S.cut_of hZ H hN (fun C h2 e3 e2 hC e1 => ?_) B h
  have e4 := S.few_points hR8 H hN C e3 e2
  obtain ⟨e5, -⟩ := S.count_cut hZ H hN (B := C) hC
  have e8 : 12 * m * C.card = 4 * (3 * m * C.card) := by ring
  exact absurd e4 (not_le.2 (S.small hR8 H hN C h2 (by omega)))

end Sh

end Tiling
