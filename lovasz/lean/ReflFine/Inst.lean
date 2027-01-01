import ReflFine.Points

/-! The 2-factor of the curve through `P₀` and `P₁` satisfies the conditions of `ReflFine.Sy`. -/

namespace ReflFine

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset ReflMap
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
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
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H I xa xb xc E R

lemma BK.nb {k : ZMod 2} {p q : G ⧸ D} (h : BK a b c D g i k p q) : Nb a D p q := by
  have hne := Bd.ne (g := g) (i := i) H ⟨k, h⟩
  obtain ⟨j, s, h0, hj, rfl, rfl⟩ := h
  exact nb_of_on H hne (On.nb H _ _) (On.nb H _ _)

/-- A bag with a point in both bands. -/
lemma ty_J {p : G ⧸ D} (h : Cm a b c D g i p) :
    TJ (bagC a b c D g i neg) (Mf a b c D g i 0) (Mf a b c D g i 1) (bagC a b c D g i neg p) := by
  obtain ⟨q, hq⟩ := h 0
  obtain ⟨q', hq'⟩ := h 1
  have hoff := hq.off H xb xc E R
  have h0 : q ∈ Mf a b c D g i 0 := mem_Mf.2 ⟨p, hq.symm⟩
  have h1 : q' ∈ Mf a b c D g i 1 := mem_Mf.2 ⟨p, hq'.symm⟩
  have n0 : ¬ Cm a b c D g i q := no_rg H xa xb xc E R ⟨0, hq⟩ h
  have n1 : ¬ Cm a b c D g i q' := no_rg H xa xb xc E R ⟨1, hq'⟩ h
  refine ⟨p, q, q', mem_Mf.2 ⟨q, hq⟩, mem_Mf.2 ⟨q', hq'⟩, h0, fun h' => n0 (mem_J.1 (mem_inter.2 ⟨h0, h'⟩)),
    h1, fun h' => n1 (mem_J.1 (mem_inter.2 ⟨h', h1⟩)), ?_⟩
  ext x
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

/-- A bag with two points. -/
lemma ty_W {L : ℕ} (hL : ColCommon a D L) {k : ZMod 2} {p q : G ⧸ D} (hq : BK a b c D g i k p q)
    (hp : ¬ Cm a b c D g i p) (hp' : ¬ Cm a b c D g i q) :
    TW (trh a b D) (bagC a b c D g i neg) L (Mf a b c D g i k) (Mf a b c D g i (k + 1))
      (bagC a b c D g i neg p) := by
  have hoff := hq.off H xb xc E R
  have cm : ∀ {x}, x ∈ Mf a b c D g i k → x ∈ Mf a b c D g i (k + 1) → Cm a b c D g i x := by
    intro x h h' l
    rcases t2 k l with rfl | rfl
    exacts [mem_Mf.1 h, mem_Mf.1 h']
  have h0 : p ∈ Mf a b c D g i k := mem_Mf.2 ⟨q, hq⟩
  have h1 : q ∈ Mf a b c D g i k := mem_Mf.2 ⟨p, hq.symm⟩
  refine ⟨p, q, Bd.ne (g := g) (i := i) H ⟨k, hq⟩, h0, fun h => hp (cm h0 h), h1, fun h => hp' (cm h1 h), ?_,
    pair_lnk H E hL (BK.nb H I xa xb xc E R hq)⟩
  ext x
  rw [mem_fb, ch_iff H I xa xb xc E R hoff, mem_insert, mem_singleton]
  have hu : ∀ x, Bd a b c D g i p x → x = q := fun x hx => by
    by_contra hne
    exact hp (cm_of H xb xc E R ⟨k, hq⟩ hx hne)
  constructor
  · rintro (rfl | h1 | ⟨s, hs, h1, -⟩)
    · exact Or.inl rfl
    · exact Or.inr (hu _ h1)
    · exact absurd (hu _ h1 ▸ hs) hp'
  · rintro (rfl | rfl)
    exacts [Or.inl rfl, Or.inr (Or.inl ⟨k, hq⟩)]

/-- **The conditions.** -/
theorem toSy {L : ℕ} (hL : ColCommon a D L) (hD : Nat.card D = 2 * orderOf (c * b))
    (h85 : 85 ≤ orderOf (c * b)) (h18 : 18 * L + 21 ≤ orderOf (c * b))
    (hQ : L * L + 8 * L + 32 ≤ orderOf (c * b)) :
    Sy (trh a b D) (bagC a b c D g i neg) (Cf a b c D g i neg) (Mf a b c D g i 0) (Mf a b c D g i 1)
      (g 0 : G ⧸ D) (g 1 : G ⧸ D) (orderOf (c * b)) L := by
  have cM : ∀ k, (Mf a b c D g i k).card = 2 * i k := card_Mf H xa xb xc E R
  have c0 := cM 0
  have c1 := cM 1
  have si : i 1 = i 0 := by have := R.si 0; rwa [zero_add] at this
  have P0 : OnC a b c D g i neg (g 0 : G ⧸ D) := Or.inl ⟨0, rfl⟩
  refine ⟨tr3 H I xa xb xc E R, fun p => ?_, fun p q h => two' H I xa xb xc E R h,
    mem_Cf.2 P0, mem_Cf.2 (Or.inl ⟨1, rfl⟩),
    fun h => pne H R 0 h.symm, card_C H I xa xb xc E R, ?_, ?_, ?_, card_J2 H I xa xb xc E R hL,
    ?_, ?_, ?_, ?_, ov_le H I xa xb xc E R hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h85, h18, hQ⟩
  · rw [At, ← deg_hx H xb xc p]
  · ext q
    rw [mem_fb, bagC_on H I xa xb xc E R P0, mem_Cf]
  · exact fun p hp => ⟨fun h => Mf_off H xa xb xc E R h (mem_Cf.1 hp),
      fun h => Mf_off H xa xb xc E R h (mem_Cf.1 hp)⟩
  · intro v
    obtain ⟨p, rfl⟩ := bagC_surj H I xa xb xc E R v
    by_cases hp : OnC a b c D g i neg p
    · exact Or.inl ((bagC_on H I xa xb xc E R P0).2 hp)
    right
    by_cases h1 : Cm a b c D g i p
    · exact Or.inl (ty_J H I xa xb xc E R h1)
    by_cases h2 : ∃ q, Bd a b c D g i p q
    · obtain ⟨q, k, hq⟩ := h2
      by_cases h3 : Cm a b c D g i q
      · left
        rw [← (ch_iff H I xa xb xc E R hp).2 (Or.inr (Or.inl ⟨k, hq⟩))]
        exact ty_J H I xa xb xc E R h3
      · right
        have h4 := ty_W H I xa xb xc E R hL hq h1 h3
        rcases t2 0 k with rfl | rfl
        · exact Or.inl h4
        · exact Or.inr (Or.inl h4)
    · refine Or.inr (Or.inr (Or.inr ⟨p, fun h => h2 (mem_M.1 (mem_union_left _ h)),
        fun h => h2 (mem_M.1 (mem_union_right _ h)), ?_⟩))
      ext x
      rw [mem_fb, ch_iff H I xa xb xc E R hp, mem_singleton]
      constructor
      · rintro (h | h | ⟨s, -, h, -⟩)
        exacts [h, absurd ⟨_, h⟩ h2, absurd ⟨_, h⟩ h2]
      · exact fun h => Or.inl h
  · exact fun p hp => lnk_nb H xb xc E hL (nb_symm H (Mf_nbr H xa xb xc E R hp)) _
      fun x hx => Mf_nbr H xa xb xc E R hx
  · exact fun p hp => lnk_nb H xb xc E hL (nb_symm H (Mf_nbr H xa xb xc E R hp)) _
      fun x hx => Mf_nbr H xa xb xc E R hx
  · intro p hp
    have hp := mem_J.1 hp
    have h1 := uln_union (tr := trh a b D) (bag := bagC a b c D g i neg) (Mf a b c D g i 0) (Mf a b c D g i 1) p
    have h2 := uln_J H I xa xb xc E R hL hp 0
    have h3 := uln_J H I xa xb xc E R hL hp 1
    omega
  · intro p hp _
    obtain ⟨q, hq⟩ := mem_M.1 hp
    have hne := hq.ne H
    have hoff := hq.choose_spec.off H xb xc E R
    have hnb : Nb a D p q := BK.nb H I xa xb xc E R hq.choose_spec
    refine (line_two H xb xc E hne hnb).trans (card_le_card fun t ht => ?_)
    obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨mem_At.2 h1, q, h2, hne.symm,
      (ch_iff H I xa xb xc E R hoff).2 (Or.inr (Or.inl hq))⟩
  · have := tot_le H I xa xb xc E R hL
    omega
  · have := un_le' H I xa xb xc E R hL 0
    omega
  · have := un_le' H I xa xb xc E R hL 1
    omega
  · have := un_ge H I xa xb xc E R 0
    have := un_ge H I xa xb xc E R 1
    omega
  · intro p hp h0 h1
    obtain ⟨k, hk⟩ | ⟨k, hk, rfl⟩ := mem_Cf.1 hp
    · rcases t2 0 k with rfl | rfl
      exacts [absurd hk h0, absurd hk h1]
    have h2 : Nb a D ((nxt a b c g i k : G) : G ⧸ D) (g k : G ⧸ D) := by
      refine nb_symm H ⟨g k * (c * b) ^ (i k + 1) * b, by rw [H.pb, p_pow H], rfl⟩
    have h3 : Nb a D ((nxt a b c g i k : G) : G ⧸ D) (g (k + 1) : G ⧸ D) := by
      refine ⟨nxt a b c g i k * b, H.pb _, ?_⟩
      rw [R.next' k hk]
    have h4 := lnk_union (tr := trh a b D) (Mf a b c D g i 0) (Mf a b c D g i 1)
      ((nxt a b c g i k : G) : G ⧸ D)
    have key : ∀ l, lnk (trh a b D) (Mf a b c D g i l) ((nxt a b c g i k : G) : G ⧸ D) ≤ 2 * L := by
      intro l
      refine lnk_nb H xb xc E hL (q := (g l : G ⧸ D)) ?_ _ fun x hx => Mf_nbr H xa xb xc E R hx
      rcases t2 k l with rfl | rfl
      exacts [h2, h3]
    have := key 0
    have := key 1
    omega
  · have := R.wide 0
    omega
  · exact cut_few H E hL hD

end

end ReflFine
