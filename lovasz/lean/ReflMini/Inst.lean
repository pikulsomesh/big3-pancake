import ReflTiny.Fields
import ReflMini.Sys

/-! The 2-factor of the curve through `P₀` and `P₁` satisfies the conditions of `ReflMini.Sy`. -/

namespace ReflMini

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset ReflMap
open ReflFine hiding Sy toSy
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

/-- **The conditions.** -/
theorem toSy {L : ℕ} (hL : ColCommon a D L) (hD : Nat.card D = 2 * orderOf (c * b))
    {W : ℕ} (hok : Ok (orderOf (c * b)) L W) :
    Sy (trh a b D) (bagC a b c D g i neg) (Cf a b c D g i neg) (Mf a b c D g i 0) (Mf a b c D g i 1)
      (g 0 : G ⧸ D) (g 1 : G ⧸ D) (orderOf (c * b)) L W := by
  have cM : ∀ k, (Mf a b c D g i k).card = 2 * i k := card_Mf H xa xb xc E R
  have c0 := cM 0
  have c1 := cM 1
  have si : i 1 = i 0 := by have := R.si 0; rwa [zero_add] at this
  have P0 : OnC a b c D g i neg (g 0 : G ⧸ D) := Or.inl ⟨0, rfl⟩
  have pr : ∀ (k : ZMod 2) p q, p ∈ Mf a b c D g i k → q ∈ Mf a b c D g i k → ¬ Cm a b c D g i p →
      ¬ Cm a b c D g i q → p ≠ q → bagC a b c D g i neg p = bagC a b c D g i neg q → ∀ X, (g k : G ⧸ D) ∉ X →
      lnk (trh a b D) X p + lnk (trh a b D) X q + 2 ≤ 2 * X.card + 2 * L := by
    intro k p q hp hq np nq hne e X hX
    refine ReflTiny.pair_lnk' H xb xc E hL ?_ (Mf_nbr H xa xb xc E R hp) (Mf_nbr H xa xb xc E R hq) X hX
    obtain ⟨x, hx⟩ := mem_Mf.1 hp
    have hoff := hx.off H xb xc E R
    rcases (ch_iff H I xa xb xc E R hoff).1 e.symm with h | ⟨l, h⟩ | ⟨s, hs, h, l', h3⟩
    · exact absurd h.symm hne
    · exact BK.nb H I xa xb xc E R h
    · have h1 : s = x := by
        by_contra h2
        exact np (cm_of H xb xc E R ⟨k, hx⟩ h h2)
      subst h1
      obtain ⟨y, hy⟩ := mem_Mf.1 hq
      rcases t2 k l' with rfl | rfl
      · exact absurd (BK.uniq H xb xc E R hx.symm h3) hne
      · refine absurd (fun l'' => ?_) nq
        rcases t2 k l'' with rfl | rfl
        exacts [⟨y, hy⟩, ⟨_, h3.symm⟩]
  have cm : ∀ {p}, p ∈ Mf a b c D g i 0 ∨ p ∈ Mf a b c D g i 1 →
      (p ∉ Mf a b c D g i 0 ∨ p ∉ Mf a b c D g i 1) → ¬ Cm a b c D g i p := fun _ h hc => by
    rcases h with h | h
    exacts [h (mem_Mf.2 (hc 0)), h (mem_Mf.2 (hc 1))]
  refine ⟨tr3 H I xa xb xc E R, fun p => ?_, fun p q h => two' H I xa xb xc E R h,
    mem_Cf.2 P0, mem_Cf.2 (Or.inl ⟨1, rfl⟩),
    fun h => pne H R 0 h.symm, card_C H I xa xb xc E R, ?_, ?_, ?_, card_J2 H I xa xb xc E R hL,
    fun p hp => ReflTiny.uln_W H I xa xb xc E R hL hp, fun p hp => ReflTiny.uln_W H I xa xb xc E R hL hp,
    fun p q h1 h2 h3 h4 => pr 0 p q h1 h3 (cm (Or.inl h1) (Or.inr h2)) (cm (Or.inl h3) (Or.inr h4)),
    fun p q h1 h2 h3 h4 => pr 1 p q h1 h3 (cm (Or.inr h1) (Or.inl h2)) (cm (Or.inr h3) (Or.inl h4)),
    fun p q t h1 h2 h3 X => pair_lnk H E hL (nb_of_on H h3 (mem_trh.1 h1) (mem_trh.1 h2)) X,
    ?_, ?_, ReflTiny.ov_le H I xa xb xc E R hL, ?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hok⟩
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
  · have := ReflTiny.tot_le H I xa xb xc E R hL
    omega
  · have := ReflTiny.un_le' H I xa xb xc E R hL 0
    omega
  · have := ReflTiny.un_le' H I xa xb xc E R hL 1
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
    have key : ∀ l, lnk (trh a b D) (Mf a b c D g i l) ((nxt a b c g i k : G) : G ⧸ D) + 2 ≤ 2 * L := by
      intro l
      have h5 : ∀ l, Nb a D ((nxt a b c g i k : G) : G ⧸ D) (g l : G ⧸ D) := fun l => by
        rcases t2 k l with rfl | rfl
        exacts [h2, h3]
      exact ReflTiny.lnk_nb' H xb xc E hL (h5 l) (h5 (l + 1)) (nb_symm H (ReflDense.nb_P H R l)) _
        (fun x hx => Mf_nbr H xa xb xc E R hx) fun hx => Mf_off H xa xb xc E R hx (Or.inl ⟨l + 1, rfl⟩)
    have := key 0
    have := key 1
    omega
  · have := R.wide 0
    omega
  · exact cut_few H E hL hD
  · intro p q t h1 h2 h3 X
    refine (card_le_card fun x hx => ?_).trans (cnb_le hL (nb_of_on H h3 (mem_trh.1 h1) (mem_trh.1 h2)))
    obtain ⟨-, ⟨s, s1, s2, s3⟩, s', s1', s2', s3'⟩ := mem_filter.1 hx
    exact mem_cnb.2 ⟨nb_of_on H s3.symm (mem_trh.1 s1) (mem_trh.1 s2),
      nb_of_on H s3'.symm (mem_trh.1 s1') (mem_trh.1 s2')⟩
  · obtain ⟨y, h1, h2⟩ := ReflDense.nb_P H R 0
    rw [zero_add] at h1
    refine ⟨hx a b y, ?_, ?_⟩ <;> rw [trh_hx H] <;> simp only [tri, mem_insert, mem_singleton]
    · exact Or.inr (Or.inl h2.symm)
    · exact Or.inl h1.symm
  · intro p hp h0 h1
    have on : ∀ {u v : G ⧸ D}, Nb a D v u → ∃ t, u ∈ trh a b D t ∧ v ∈ trh a b D t := by
      rintro u v ⟨y, h1, h2⟩
      refine ⟨hx a b y, ?_, ?_⟩ <;> rw [trh_hx H] <;> simp only [tri, mem_insert, mem_singleton]
      · exact Or.inr (Or.inl h2.symm)
      · exact Or.inl h1.symm
    obtain ⟨k, hk⟩ | ⟨k, hk, rfl⟩ := mem_Cf.1 hp
    · rcases t2 0 k with rfl | rfl
      exacts [absurd hk h0, absurd hk h1]
    have h2 : Nb a D ((nxt a b c g i k : G) : G ⧸ D) (g k : G ⧸ D) := by
      refine nb_symm H ⟨g k * (c * b) ^ (i k + 1) * b, by rw [H.pb, p_pow H], rfl⟩
    have h3 : Nb a D ((nxt a b c g i k : G) : G ⧸ D) (g (k + 1) : G ⧸ D) := by
      refine ⟨nxt a b c g i k * b, H.pb _, ?_⟩
      rw [R.next' k hk]
    have h5 : ∀ l, Nb a D ((nxt a b c g i k : G) : G ⧸ D) (g l : G ⧸ D) := fun l => by
      rcases t2 k l with rfl | rfl
      exacts [h2, h3]
    exact ⟨on (h5 0), on (h5 1)⟩

end

end ReflMini
