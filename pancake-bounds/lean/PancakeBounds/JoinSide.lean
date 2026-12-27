import PancakeBounds.JoinBlocks

/-!
# One side of the joining argument

Towards `Batching → Joining` (Section 5 of Qin, Sun and Wang, arXiv 2612.29200). One plan with its rows in
classes, a set of joins without short cycles, and the blocks of joined rows are given. After a few blocks are
discarded, the others form a bounded number of classes in the sense of `Classes`, so that `Batching` applies.
-/

namespace Pancake.FT
open Pancake.Rows Finset

variable {α : Type}

/-- everything about one side -/
structure Setup (G F Λ J : Links α) (𝓡 : Finset (Row α)) (cl : Row α → ℕ) (B M b g : ℕ)
    (𝓑 Br : Finset (Row α)) (κ : Row α → ℕ) : Prop where
  sched : Sched G 𝓡 cl B M
  blocks : Blocks 𝓡 cl J b 𝓑 Br κ
  hF : F ⊆ G
  hFc : ∀ r ∈ 𝓡, ∀ l ∈ F, l ∉ cuts r
  hGΛ : G ⊆ Λ
  hcΛ : ∀ r ∈ 𝓡, ∀ l ∈ contacts r, l ∈ Λ
  hJ : Matching J
  far : Far Λ J g
  hg : 0 < g
  hB : 0 < B
  hb : 0 < b

namespace Setup
variable {G F Λ J : Links α} {𝓡 : Finset (Row α)} {cl : Row α → ℕ} {B M b g : ℕ}
  {𝓑 Br : Finset (Row α)} {κ : Row α → ℕ} (S : Setup G F Λ J 𝓡 cl B M b g 𝓑 Br κ)
include S

theorem notΛ {l : Sym2 (End α)} (h : l ∈ J) : l ∉ Λ := by
  induction l with
  | h e f =>
    intro h'
    exact S.far e f h (((Near.refl 0 _).step (Adj.of_mem (Or.inl h'))).le S.hg)

theorem sepB : Sep G {β | β ∈ 𝓑} := by
  refine ⟨?_, ?_, S.blocks.uniq⟩
  · intro β hβ
    obtain ⟨C, -, -, -, h, -, rfl⟩ := S.blocks.mem β hβ
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨r, hr, hv⟩ := List.mem_flatten.1 hv
    exact S.sched.sep.sub r (h r hr).1 (cut_mem hv)
  · intro β hβ
    obtain ⟨C, -, -, h1, h, -, rfl⟩ := S.blocks.mem β hβ
    exact flat_sep S.sched.sep h1 fun r hr => (h r hr).1

theorem block_ne {β : Row α} (hβ : β ∈ 𝓑) : β ≠ [] := by
  obtain ⟨C, h0, -, -, h, -, rfl⟩ := S.blocks.mem β hβ
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ h0
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (S.sched.ne r (h r hr).1)
  exact List.ne_nil_of_mem (List.mem_flatten.2 ⟨r, hr, hv⟩)

theorem block_len {β : Row α} (hβ : β ∈ 𝓑) : β.length ≤ b * B := by
  obtain ⟨C, -, h1, -, h, -, rfl⟩ := S.blocks.mem β hβ
  refine le_trans ?_ (Nat.mul_le_mul_right B h1)
  replace h := fun r hr => (h r hr).1
  clear h1 hβ
  induction C with
  | nil => simp
  | cons r C ih =>
    have h2 := S.sched.len r (h r (by simp))
    have h3 := ih (fun r h' => h r (by simp [h']))
    simp only [List.flatten_cons, List.length_append, List.length_cons, add_mul, one_mul]; omega

theorem block_row {β : Row α} (hβ : β ∈ 𝓑) {v : Visit α} (hv : v ∈ β) :
    ∃ r ∈ 𝓡, v ∈ r ∧ (∀ u ∈ r, u ∈ β) ∧ cl r = κ β := by
  obtain ⟨C, -, -, -, h, -, rfl⟩ := S.blocks.mem β hβ
  obtain ⟨r, hr, hv⟩ := List.mem_flatten.1 hv
  exact ⟨r, (h r hr).1, hv, fun u hu => List.mem_flatten.2 ⟨r, hr, hu⟩, (h r hr).2⟩

theorem block_contacts {β : Row α} (hβ : β ∈ 𝓑) {l} (hl : l ∈ contacts β) :
    (∃ r ∈ 𝓡, l ∈ contacts r ∧ (∀ u ∈ r, u ∈ β) ∧ cl r = κ β) ∨ l ∈ J := by
  obtain ⟨C, -, -, -, h, hch, rfl⟩ := S.blocks.mem β hβ
  rcases contacts_flatten (fun r hr => S.sched.ne r (h r hr).1) hl with ⟨r, hr, h1⟩ | ⟨A, r, r', E, h7, h8⟩
  · exact Or.inl ⟨r, (h r hr).1, h1, fun u hu => List.mem_flatten.2 ⟨r, hr, hu⟩, (h r hr).2⟩
  · right
    rw [h7] at hch
    obtain ⟨-, -, -, l', hl', h9⟩ := (List.isChain_cons_cons.1 (List.isChain_append.1 hch).2.1).1
    obtain ⟨p, p', q1, q2, rfl⟩ := h8
    obtain ⟨p2, p2', q1', q2', rfl⟩ := h9
    rw [q1] at q1'; rw [q2] at q2'
    obtain rfl := Option.some_inj.1 q1'
    obtain rfl := Option.some_inj.1 q2'
    exact hl'

theorem contacts_ΛJ {β : Row α} (hβ : β ∈ 𝓑) {l} (hl : l ∈ contacts β) : l ∈ Λ ∪ J := by
  rcases S.block_contacts hβ hl with ⟨r, hr, h, -⟩ | h
  · exact Or.inl (S.hcΛ r hr l h)
  · exact Or.inr h

theorem F_not_block {l} (hl : l ∈ F) {β : Row α} (hβ : β ∈ 𝓑) : l ∉ cuts β := by
  rintro ⟨v, hv, rfl⟩
  obtain ⟨r, hr, hv, -⟩ := S.block_row hβ hv
  exact S.hFc r hr _ hl (cut_mem hv)

theorem states_ΛJ {W : Set (Row α)} (hW : ∀ β ∈ W, β ∈ 𝓑) : st G W ⊆ Λ ∪ J := by
  rintro l (⟨h, -⟩ | ⟨β, hβ, h⟩)
  · exact Or.inl (S.hGΛ h)
  · exact S.contacts_ΛJ (hW β hβ) h

/-! ### Discarding -/

omit S in
open Classical in
/-- the block of an end, or the end itself -/
noncomputable def own (𝓑 : Finset (Row α)) (e : End α) : Row α ⊕ End α :=
  if h : ∃ β ∈ 𝓑, ∃ v ∈ β, IsEnd e v then .inl h.choose else .inr e

theorem own_eq {β : Row α} (hβ : β ∈ 𝓑) {v : Visit α} (hv : v ∈ β) {e : End α} (he : IsEnd e v) :
    own 𝓑 e = .inl β := by
  have hex : ∃ β ∈ 𝓑, ∃ v ∈ β, IsEnd e v := ⟨β, hβ, v, hv, he⟩
  rw [own, dif_pos hex]
  obtain ⟨h1, u, hu, hu'⟩ := hex.choose_spec
  rw [(S.sepB.ends (.of_real S.sched.real) h1 hβ hu hv hu' he).1]

omit S in
theorem own_inl {β : Row α} {e : End α} (h : own 𝓑 e = .inl β) : β ∈ 𝓑 ∧ ∃ v ∈ β, IsEnd e v := by
  unfold own at h
  split_ifs at h with hex
  have := hex.choose_spec
  rw [Sum.inl.inj h] at this
  exact this

omit S in
theorem own_inr {e e' : End α} (h : own 𝓑 e = .inr e') : e = e' := by
  unfold own at h
  split_ifs at h with hex
  exact Sum.inr.inj h

open Classical in
theorem own_card [Fintype α] (o : Row α ⊕ End α) :
    (univ.filter fun e : End α => own 𝓑 e = o).card ≤ 2 * (b * B) := by
  classical
  have hbB : 0 < b * B := Nat.mul_pos S.hb S.hB
  rcases o with β | e
  · by_cases hβ : β ∈ 𝓑
    · have : (univ.filter fun e : End α => own 𝓑 e = .inl β) ⊆
          (β.map Prod.fst).toFinset ∪ (β.map Prod.snd).toFinset := by
        intro e he
        obtain ⟨-, v, hv, h⟩ := own_inl (mem_filter.1 he).2
        rcases h with rfl | rfl
        · exact mem_union_left _ (by simp only [List.mem_toFinset]; exact List.mem_map_of_mem hv)
        · exact mem_union_right _ (by simp only [List.mem_toFinset]; exact List.mem_map_of_mem hv)
      refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
      have h1 := List.toFinset_card_le (β.map Prod.fst)
      have h2 := List.toFinset_card_le (β.map Prod.snd)
      rw [List.length_map] at h1 h2
      have := S.block_len hβ
      omega
    · rw [filter_eq_empty_iff.2 fun e _ h => hβ (own_inl h).1]; simp
  · refine (card_le_one.2 fun x hx y hy => ?_).trans (by omega)
    rw [own_inr (mem_filter.1 hx).2, own_inr (mem_filter.1 hy).2]

omit S in
/-- the links to start from: the kept links that are not discarded, and the cuts of the blocks in `U` -/
def G₂ (G F : Links α) (D : Set (Row α ⊕ End α)) (U : Set (Row α)) : Links α :=
  {l | l ∈ G ∧ ((l ∈ F ∧ ∀ e f, l = s(e, f) → .inr e ∉ D) ∨ ∃ β ∈ U, l ∈ cuts β)}

theorem state_sub {D : Set (Row α ⊕ End α)} {U : Set (Row α)} (hU : ∀ β ∈ U, β ∈ 𝓑) (P : Row α → Prop) :
    st (G₂ G F D U) {β | β ∈ U ∧ P β} ⊆ st G {β | β ∈ 𝓑 ∧ P β} := by
  rintro l (⟨⟨h, h1⟩, h2⟩ | ⟨β, hβ, h⟩)
  · refine Or.inl ⟨h, fun β hβ hl => ?_⟩
    rcases h1 with ⟨h1, -⟩ | ⟨β', hβ', h1⟩
    · exact S.F_not_block h1 hβ.1 hl
    · obtain ⟨v, hv, rfl⟩ := hl
      obtain ⟨v', hv', e⟩ := h1
      obtain rfl := S.blocks.uniq β hβ.1 β' (hU _ hβ') v hv v' hv' e
      exact h2 β ⟨hβ', hβ.2⟩ (cut_mem hv)
  · exact Or.inr ⟨β, ⟨hU β hβ.1, hβ.2⟩, h⟩

/-- the links of a state avoid what was discarded -/
theorem state_avoids {D : Set (Row α ⊕ End α)} {U : Set (Row α)} (hU : ∀ β ∈ U, β ∈ 𝓑)
    (hUD : ∀ β ∈ U, .inl β ∉ D) {W : Set (Row α)} (hW : W ⊆ U) {e f : End α}
    (h : s(e, f) ∈ st (G₂ G F D U) W) : own 𝓑 e ∉ D := by
  have hM := Matching.of_real S.sched.real
  rcases h with ⟨⟨h, h1⟩, -⟩ | ⟨β, hβ, h⟩
  · rcases h1 with ⟨h1, h2⟩ | ⟨β', hβ', v, hv, h1⟩
    · cases ho : own 𝓑 e with
      | inl β =>
        obtain ⟨hβ, v, hv, he⟩ := own_inl ho
        obtain ⟨f', h3, -⟩ := isEnd_link he
        have h4 : s(e, f') ∈ G := h3 ▸ S.sepB.sub β hβ (cut_mem hv)
        rw [← hM _ _ _ h h4] at h3
        exact absurd (h3 ▸ cut_mem hv) (S.F_not_block h1 hβ)
      | inr e' =>
        obtain rfl := own_inr ho
        exact h2 _ f rfl
    · have he : IsEnd e v := by
        have h1 : s(e, f) = s(v.1, v.2) := h1
        rcases Sym2.eq_iff.1 h1 with ⟨h, -⟩ | ⟨h, -⟩
        · exact Or.inl h
        · exact Or.inr h
      rw [S.own_eq (hU _ hβ') hv he]
      exact hUD _ hβ'
  · obtain ⟨v, hv, he⟩ := (contact_ends h).1
    rw [S.own_eq (hU _ (hW hβ)) hv he]
    exact hUD _ (hW hβ)

/-! ### One class -/

/-- the conflict between blocks: they come near each other -/
def Conf (Λ J : Links α) (n : ℕ) (β β' : Row α) : Prop :=
  ∃ v ∈ β, ∃ v' ∈ β', Near (Adj (Λ ∪ J)) n v.1.1 v'.1.1

/-- **The blocks of one class** work in the state before the class and use different pieces. -/
theorem isClass_of [Fintype α] {D : Set (Row α ⊕ End α)} {U : Set (Row α)} (hU : ∀ β ∈ U, β ∈ 𝓑)
    (tick : Row α → ℕ) (d n : ℕ) (col : Row α → ℕ) (hcol : ∀ β, col β ≤ d)
    (htick : ∀ β, tick β = κ β * (d + 1) + col β)
    (hconf : ∀ β ∈ 𝓑, ∀ β' ∈ 𝓑, β ≠ β' → Conf Λ J n β β' → col β ≠ col β')
    (hg : 2 * n + 4 * (b * B) ≤ g) (t : ℕ)
    (hreal : ∃ T, Full T ∧ Realizes T (st (G₂ G F D U) {β | β ∈ U ∧ tick β < t}))
    (hshort : ∀ X ⊆ st (G₂ G F D U) {β | β ∈ U ∧ tick β < t}, ∀ β ∈ U, tick β = t → ∀ v ∈ β, ∀ a,
      SamePiece X v.1.1 a → Near (Adj X) n v.1.1 a) :
    (∀ β ∈ U, tick β = t → Works (st (G₂ G F D U) {β | β ∈ U ∧ tick β < t}) β) ∧
    ∀ β ∈ U, tick β = t → ∀ β' ∈ U, tick β' = t → β ≠ β' →
      ¬ Meet (st (G₂ G F D U) {β | β ∈ U ∧ tick β < t}) β β' := by
  classical
  set H := st (G₂ G F D U) {β | β ∈ U ∧ tick β < t} with hH
  have hHΛ : H ⊆ Λ ∪ J := (S.state_sub hU _).trans (S.states_ΛJ fun β hβ => hβ.1)
  have symm : ∀ L : Links α, ∀ x y, Adj L x y → Adj L y x := fun L x y h => h.symm
  have hdiv : ∀ β, tick β = t → κ β = t / (d + 1) ∧ col β = t % (d + 1) := by
    intro β h
    have h1 := hcol β
    rw [htick β, mul_comm] at h
    have h2 := (Nat.div_mod_unique (a := t) (b := d + 1) (c := col β) (d := κ β) (by omega)).2
      ⟨by omega, by omega⟩
    exact ⟨h2.1.symm, h2.2.symm⟩
  refine ⟨fun β hβ ht => ?_, fun β hβ ht β' hβ' ht' hne => ?_⟩
  · have hβB := hU β hβ
    obtain ⟨C, hC0, hCb, hCn, hC, hch, hCe⟩ := S.blocks.mem β hβB
    -- first without the joins
    let X := H \ J
    have hXr : ∃ T, Full T ∧ Realizes T X := by
      obtain ⟨T, h1, h2⟩ := hreal
      exact ⟨T, h1, Set.sdiff_subset.trans h2⟩
    let W : Set (Row α) := {r | r ∈ 𝓡 ∧ ∃ β' ∈ 𝓑, (∀ v ∈ r, v ∈ β') ∧ tick β' < t ∧ cl r = κ β'}
    have hdt := Nat.div_add_mod t (d + 1)
    have hmt := Nat.mod_lt t (show 0 < d + 1 by omega)
    have hXW : X ⊆ st G W := by
      rintro l ⟨⟨⟨h, h1⟩, h2⟩ | ⟨β', hβ', h⟩, hlJ⟩
      · refine Or.inl ⟨h, ?_⟩
        rintro r ⟨hr, β'', hβ'', hsub, ht'', -⟩ ⟨v, hv, rfl⟩
        rcases h1 with ⟨h1, -⟩ | ⟨β₁, hβ₁, v₁, hv₁, h1⟩
        · exact S.hFc r hr _ h1 (cut_mem hv)
        · obtain rfl := S.blocks.uniq _ hβ'' _ (hU _ hβ₁) v (hsub v hv) v₁ hv₁ h1
          exact h2 _ ⟨hβ₁, ht''⟩ (cut_mem (hsub v hv))
      · rcases S.block_contacts (hU _ hβ'.1) h with ⟨r, hr, h1, h2, h3⟩ | h1
        · exact Or.inr ⟨r, ⟨hr, β', hU _ hβ'.1, h2, hβ'.2, h3⟩, h1⟩
        · exact absurd h1 hlJ
    have hcutX : cuts β ⊆ X := by
      rintro _ ⟨v, hv, rfl⟩
      have hG := S.sepB.sub β hβB (cut_mem hv)
      refine ⟨Or.inl ⟨⟨hG, Or.inr ⟨β, hβ, cut_mem hv⟩⟩, ?_⟩, fun h => S.notΛ h (S.hGΛ hG)⟩
      rintro β' hβ' ⟨v', hv', e⟩
      obtain rfl := S.blocks.uniq β hβB β' (hU _ hβ'.1) v hv v' hv' e
      have := hβ'.2; omega
    have hrows : ∀ r ∈ C, Works X r ∧ ∀ r' ∈ 𝓡, cl r' = t / (d + 1) → r' ∉ W → r' ≠ r → ¬ Meet X r r' := by
      intro r hr
      have hsub : ∀ v ∈ r, v ∈ β := fun v hv => by
        rw [hCe]; exact List.mem_flatten.2 ⟨r, hr, hv⟩
      refine S.sched.works (t / (d + 1)) W X ?_ ?_ hXW hXr r (hC r hr).1 ?_ ?_ ?_
      · rintro r' ⟨h1, β', -, -, h2, h3⟩
        refine ⟨h1, ?_⟩
        rw [h3, Nat.le_div_iff_mul_le (by omega)]
        have := htick β'; omega
      · intro r' hr' h1
        obtain ⟨β', h2, h3, -, h4⟩ := S.blocks.cover r' hr'
        refine ⟨hr', β', h2, h3, ?_, h4.symm⟩
        have h5 := hcol β'
        rw [← h4] at h1
        have h6 : (κ β' + 1) * (d + 1) ≤ t / (d + 1) * (d + 1) := Nat.mul_le_mul_right _ h1
        have h7 := Nat.div_mul_le_self t (d + 1)
        have h8 := htick β'
        rw [add_mul, one_mul] at h6
        omega
      · rw [(hC r hr).2]; exact (hdiv β ht).1
      · rintro ⟨-, β', h1, h2, h3, -⟩
        obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (S.sched.ne r (hC r hr).1)
        obtain rfl := S.blocks.uniq β hβB β' h1 v (hsub v hv) v (h2 v hv) rfl
        omega
      · rintro _ ⟨v, hv, rfl⟩; exact hcutX (cut_mem (hsub v hv))
    have hnotW : ∀ r ∈ C, r ∉ W := by
      rintro r hr ⟨-, β', h1, h2, h3, -⟩
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (S.sched.ne r (hC r hr).1)
      obtain rfl := S.blocks.uniq β hβB β' h1 v (by rw [hCe]; exact List.mem_flatten.2 ⟨r, hr, hv⟩)
        v (h2 v hv) rfl
      omega
    have hnd := S.sepB.nd β hβB
    have hWX : Works X β := by
      rw [hCe] at hnd ⊢
      refine works_flatten hXr (fun r hr => (hrows r hr).1) ?_ hnd
      refine List.Pairwise.imp_of_mem ?_ hCn
      intro r r' hr hr' hne
      exact (hrows r hr).2 r' (hC r' hr').1 (by rw [(hC r' hr').2]; exact (hdiv β ht).1) (hnotW r' hr') hne.symm
    -- a join between two cuts of the block would lie on a short cycle
    refine works_extend hreal hnd _ rfl Set.sdiff_subset ?_ hWX
    rintro e f hl hlX ⟨⟨v, hv, hve⟩, ⟨v', hv', hvf⟩⟩
    have hlJ : s(e, f) ∈ J := by by_contra h; exact hlX ⟨hl, h⟩
    have hsubL : H \ {s(e, f)} ⊆ Λ ∪ J \ {s(e, f)} := by
      rintro l ⟨h1, h2⟩
      rcases hHΛ h1 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, h2⟩
    have n1 := (hshort _ Set.sdiff_subset β hβ ht v hv _ hve.symm').mono' (Adj.mono hsubL)
    have n2 := (hshort _ Set.sdiff_subset β hβ ht v' hv' _ hvf.symm').mono' (Adj.mono hsubL)
    have n3 : Near (Adj (Λ ∪ J \ {s(e, f)})) (4 * β.length) v.1.1 v'.1.1 := by
      refine near_row' (fun l h => Or.inl (S.hGΛ (S.sepB.sub β hβB h))) (fun l h => ?_) hv hv'
      rcases S.contacts_ΛJ hβB h with h1 | h1
      · exact Or.inl h1
      · refine Or.inr ⟨h1, ?_⟩
        rintro rfl
        rcases hl with ⟨⟨h2, -⟩, -⟩ | ⟨β', hβ', h2⟩
        · exact S.notΛ hlJ (S.hGΛ h2)
        · obtain rfl := (S.sepB.contact_unique S.sched.real hβB (hU _ hβ'.1) h h2).1
          have := hβ'.2; omega
    have hlen := S.block_len hβB
    exact S.far e f hlJ ((((n1.symm (symm _)).trans n3).trans n2).le (by omega))
  · rintro ⟨v, hv, v', hv', h⟩
    have h1 := (hshort H subset_rfl β hβ ht v hv _ h).mono' (Adj.mono hHΛ)
    refine hconf β (hU _ hβ) β' (hU _ hβ') hne ⟨v, hv, v', hv', h1⟩ ?_
    rw [(hdiv β ht).2, (hdiv β' ht').2]

end Setup

/-! ### All classes -/

theorem classes_build {G : Links α} (hG : Matching G) (C : ℕ → List (Row α))
    (hc : ∀ t, ∀ r ∈ C t, cuts r ⊆ G) (hn : ∀ t, ((C t).flatten.map cut).Nodup)
    (hreal : ∃ T, Full T ∧ Realizes T G)
    (h : ∀ t, (∃ T, Full T ∧ Realizes T (st G {r | ∃ t' < t, r ∈ C t'})) →
      IsClass (st G {r | ∃ t' < t, r ∈ C t'}) (C t)) :
    ∀ m t, (∃ T, Full T ∧ Realizes T (st G {r | ∃ t' < t, r ∈ C t'})) →
      Classes (st G {r | ∃ t' < t, r ∈ C t'}) ((List.range' t m).map C) := by
  have hn' : ∀ t, ∀ r ∈ C t, (r.map cut).Nodup := fun t r hr =>
    List.Nodup.sublist ((List.sublist_flatten_of_mem hr).map _) (hn t)
  intro m
  induction m with
  | zero => intro t _; trivial
  | succ m ih =>
    intro t ht
    rw [List.range'_succ, List.map_cons]
    have h1 := h t ht
    refine ⟨h1, ?_⟩
    have h2 := class_realize h1 (hn t) ht
    have e : performAll (st G {r | ∃ t' < t, r ∈ C t'}) (C t) = st G {r | ∃ t' < t + 1, r ∈ C t'} := by
      rw [performAll_st hG (C t) _ (hc t) (by rintro r ⟨t', -, hr⟩; exact ⟨hc t' r hr, hn' t' r hr⟩) (hn' t)]
      congr 1
      ext r
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨t', h, h'⟩ | h)
        · exact ⟨t', by omega, h'⟩
        · exact ⟨t, by omega, h⟩
      · rintro ⟨t', h, h'⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
        · exact Or.inl ⟨t', h, h'⟩
        · exact Or.inr h'
    rw [e] at h2 ⊢
    exact ih (t + 1) h2

theorem card_filter_link {G : Links α} [DecidableEq (Sym2 (End α))] (hG : Matching G)
    (A : Finset (Sym2 (End α))) (hA : ∀ l ∈ A, l ∈ G) (e : End α) (h : ∀ l ∈ A, ∃ f, l = s(e, f)) :
    A.card ≤ 1 := by
  refine card_le_one.2 fun l hl l' hl' => ?_
  obtain ⟨f, rfl⟩ := h l hl
  obtain ⟨f', rfl⟩ := h l' hl'
  rw [hG e f f' (hA _ hl) (hA _ hl')]

/-- **One side.** What `Batching` needs, with all losses counted. -/
theorem Setup.classes [Fintype α] [DecidableEq α] {G F Λ J : Links α} {𝓡 : Finset (Row α)}
    {cl : Row α → ℕ} {B M b g : ℕ} {𝓑 Br : Finset (Row α)} {κ : Row α → ℕ}
    (S : Setup G F Λ J 𝓡 cl B M b g 𝓑 Br κ) (m t q : ℕ)
    (hdeg : ∀ a, {x | Adj (Λ ∪ J) a x}.ncard ≤ q)
    (hg : 2 * (2 * (b * B) * m) + 4 * (b * B) ≤ g)
    (hJ : ∀ l ∈ J, ∃ r r', Follow 𝓡 cl J r r' ∧ OutIn r r' l) :
    ∃ (G' : Links α) (C : List (List (Row α))) (miss : ℕ),
      (miss : ℚ) * (2 * Fintype.card α + t * m) ≤ 8 * (Fintype.card α : ℚ) ^ 2 ∧
      (∃ T, Full T ∧ Realizes T G') ∧
      C.length = M * (2 * (b * B) * (q + 1) ^ (2 * (b * B) * m) + 1) ∧
      (∀ c ∈ C, ∀ r ∈ c, r ≠ [] ∧ r.length ≤ b * B) ∧
      (C.flatten.flatten.map cut).Nodup ∧ (∀ v ∈ C.flatten.flatten, cut v ∈ G') ∧ Classes G' C ∧
      ((F ∪ {l | ∃ r ∈ 𝓡, l ∈ cuts r}) \ G').ncard ≤ t + (t + miss) * (b * B) ∧
      ((F ∪ {l | ∃ r ∈ 𝓡, l ∈ contacts r} ∪ J) \ performAll G' C.flatten).ncard ≤
        t + (t + miss) * (b * B) + Br.card ∧
      C.flatten.flatten.length ≤ ∑ r ∈ 𝓡, r.length := by
  classical
  have hM := Matching.of_real S.sched.real
  set R := b * B with hRdef
  have hR0 : 0 < R := Nat.mul_pos S.hb S.hB
  set n := 2 * R * m with hn
  set d := 2 * R * (q + 1) ^ n with hd
  -- colours
  have hball := ball_card q hdeg n
  obtain ⟨col, hcol, hcol2⟩ := colour (Setup.Conf Λ J n) (by
      rintro β β' ⟨v, hv, v', hv', h⟩
      exact ⟨v', hv', v, hv, h.symm fun _ _ h => h.symm⟩) d 𝓑 (by
      intro β hβ N hN hc
      -- a neighbour has an input near the block, and an input determines its block
      have hch : ∀ β' ∈ N, ∃ e : End α, (∃ v ∈ β, Near (Adj (Λ ∪ J)) n v.1.1 e.1) ∧
          Setup.own 𝓑 e = .inl β' := by
        intro β' hβ'
        obtain ⟨v, hv, v', hv', h⟩ := hc β' hβ'
        exact ⟨v'.1, ⟨v, hv, h⟩, S.own_eq (hN hβ') hv' (Or.inl rfl)⟩
      let near : Finset (End α) := (β.toFinset).biUnion fun v =>
        univ.filter fun e : End α => Near (Adj (Λ ∪ J)) n v.1.1 e.1
      have h1 : N.map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ near.image (Setup.own 𝓑) := by
        intro o ho
        obtain ⟨β', hβ', rfl⟩ := mem_map.1 ho
        obtain ⟨e, ⟨v, hv, h2⟩, h3⟩ := hch β' hβ'
        exact mem_image.2 ⟨e, mem_biUnion.2 ⟨v, by simpa using hv, by simpa using h2⟩, h3⟩
      have h2 := (card_le_card h1).trans card_image_le
      rw [card_map] at h2
      have h3 : near.card ≤ β.toFinset.card * (2 * (q + 1) ^ n) := by
        refine card_biUnion_le_card_mul _ _ _ fun v _ => ?_
        have h4 : (univ.filter fun e : End α => Near (Adj (Λ ∪ J)) n v.1.1 e.1) ⊆
            (univ.filter fun a => Near (Adj (Λ ∪ J)) n v.1.1 a) ×ˢ (univ : Finset Bool) := by
          intro e he; simpa using he
        have h5 := card_le_card h4
        have h6 : (univ.filter fun a => Near (Adj (Λ ∪ J)) n v.1.1 a).card ≤ (q + 1) ^ n := by
          rw [← Set.ncard_coe_finset]; simpa using hball v.1.1
        rw [card_product, card_univ, Fintype.card_bool] at h5
        omega
      have h4 := (List.toFinset_card_le β).trans (S.block_len hβ)
      calc N.card ≤ β.toFinset.card * (2 * (q + 1) ^ n) := h2.trans h3
        _ ≤ R * (2 * (q + 1) ^ n) := Nat.mul_le_mul_right _ h4
        _ = d := by rw [hd]; ring)
  let tick : Row α → ℕ := fun β => κ β * (d + 1) + col β
  -- the states without discarding, and the walks in them
  let H : Row α → Links α := fun β => st G {β' | β' ∈ 𝓑 ∧ tick β' < tick β}
  have hHM : ∀ β, Matching (H β) := fun β =>
    (S.sepB.mono (fun β' h => h.1)).st_matching S.sched.real
  let wk : Row α → α × Bool → Finset (Row α ⊕ End α) := fun β e => owners (Setup.own 𝓑) (H β) n e
  let Sj : End α × Bool → Finset (Row α ⊕ End α) := fun j =>
    match Setup.own 𝓑 j.1 with
    | .inl β => wk β (j.1.1, j.2)
    | .inr _ => ∅
  let E : Finset (Row α ⊕ End α) := univ.image (Setup.own 𝓑)
  have hE : E.card ≤ 2 * Fintype.card α := by
    refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_prod, Fintype.card_bool]; omega
  let 𝓕 : Finset (End α × Bool) := univ.filter fun j => m ≤ (Sj j).card
  obtain ⟨D, -, hDt, hDm⟩ := hit E 𝓕 Sj m (2 * Fintype.card α) hE (by
    intro j hj
    refine ⟨?_, (mem_filter.1 hj).2⟩
    intro o ho
    simp only [Sj] at ho
    cases h : Setup.own 𝓑 j.1 with
    | inl β =>
      rw [h] at ho
      obtain ⟨k, -, rfl⟩ := owners_mem.1 ho
      exact mem_image_of_mem _ (mem_univ _)
    | inr e => rw [h] at ho; simp at ho) t
  set Ms := 𝓕.filter fun j => Disjoint (Sj j) D with hMs
  -- the blocks that are kept
  let D₂ : Finset (Row α) := 𝓑.filter fun β => ∃ j ∈ Ms, Setup.own 𝓑 j.1 = .inl β
  let U : Finset (Row α) := 𝓑.filter fun β => .inl β ∉ D ∧ β ∉ D₂
  have hUB : ∀ β ∈ (U : Set (Row α)), β ∈ 𝓑 := fun β h => (mem_filter.1 h).1
  have hUD : ∀ β ∈ (U : Set (Row α)), .inl β ∉ (D : Set (Row α ⊕ End α)) := fun β h => by
    have := (mem_filter.1 h).2.1; simpa using this
  have hD₂ : D₂.card ≤ Ms.card := by
    have : D₂.map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ Ms.image fun j => Setup.own 𝓑 j.1 := by
      intro o ho
      obtain ⟨β, hβ, rfl⟩ := mem_map.1 ho
      obtain ⟨j, hj, h⟩ := (mem_filter.1 hβ).2
      exact mem_image.2 ⟨j, hj, h⟩
    have := (card_le_card this).trans card_image_le
    rwa [card_map] at this
  set G' := Setup.G₂ G F (D : Set (Row α ⊕ End α)) (U : Set (Row α)) with hG'
  have hG'G : G' ⊆ G := fun l h => h.1
  have hG'M : Matching G' := hM.mono hG'G
  have hreal' : ∃ T, Full T ∧ Realizes T G' := by
    obtain ⟨T, h1, h2⟩ := S.sched.real
    exact ⟨T, h1, hG'G.trans h2⟩
  let Ct : ℕ → List (Row α) := fun i => (U.filter fun β => tick β = i).toList
  have hCt : ∀ i β, β ∈ Ct i ↔ β ∈ U ∧ tick β = i := by intro i β; simp [Ct]
  have hstate : ∀ i, {r | ∃ t' < i, r ∈ Ct t'} = {β | β ∈ (U : Set (Row α)) ∧ tick β < i} := by
    intro i; ext β
    simp only [Set.mem_ofPred_eq, hCt, mem_coe]
    constructor
    · rintro ⟨t', h, h1, rfl⟩; exact ⟨h1, h⟩
    · rintro ⟨h1, h⟩; exact ⟨_, h, h1, rfl⟩
  have hcutG' : ∀ β ∈ U, cuts β ⊆ G' := fun β hβ l hl =>
    ⟨S.sepB.sub β (hUB β hβ) hl, Or.inr ⟨β, hβ, hl⟩⟩
  have hsepU : Sep G' {β | β ∈ U} := ⟨hcutG', fun β h => S.sepB.nd β (hUB β h),
    fun β h β' h' => S.blocks.uniq β (hUB β h) β' (hUB β' h')⟩
  have hclass : ∀ i, (∃ T, Full T ∧ Realizes T (st G' {r | ∃ t' < i, r ∈ Ct t'})) →
      IsClass (st G' {r | ∃ t' < i, r ∈ Ct t'}) (Ct i) := by
    intro i hreal
    rw [hstate] at hreal ⊢
    obtain ⟨h1, h2⟩ := S.isClass_of (D := D) hUB tick d n col hcol (fun _ => rfl) hcol2 hg i hreal (by
      intro X hX β hβ hti v hv a ha
      obtain ⟨T, hT, hTr⟩ := hreal
      have hβB := hUB β hβ
      have hXH : X ⊆ H β := by
        refine hX.trans ?_
        have := S.state_sub (D := (D : Set (Row α ⊕ End α))) hUB (fun β' => tick β' < i)
        simp only [H, hti]
        exact this
      refine short_walk (hHM β) hXH hT (hX.trans hTr) (Setup.own 𝓑) D m (2 * R) (fun o => by
          convert S.own_card o) (by omega)
        ?_ ?_ ha
      · intro e f hef
        have := S.state_avoids hUB hUD (W := {β | β ∈ (U : Set (Row α)) ∧ tick β < i})
          (fun β h => h.1) (hX hef)
        simpa using this
      · intro s hs hdis
        have hown := S.own_eq hβB hv (e := v.1) (Or.inl rfl)
        have hSj : Sj (v.1, s) = wk β (v.1.1, s) := by simp only [Sj, hown]
        have hmem : (v.1, s) ∈ Ms := by
          refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
          · rw [hSj]; exact hs
          · rw [hSj]; exact hdis
        exact (mem_filter.1 hβ).2.2 (mem_filter.2 ⟨hβB, _, hmem, hown⟩))
    refine ⟨fun β hβ => h1 β ((hCt i β).1 hβ).1 ((hCt i β).1 hβ).2, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (nodup_toList _)
    intro β β' hβ hβ' hne
    exact h2 β ((hCt i β).1 hβ).1 ((hCt i β).1 hβ).2 β' ((hCt i β').1 hβ').1 ((hCt i β').1 hβ').2 hne
  set N := M * (d + 1) with hN
  have hκM : ∀ β ∈ 𝓑, tick β < N := by
    intro β hβ
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (S.block_ne hβ)
    obtain ⟨r, hr, -, -, h1⟩ := S.block_row hβ hv
    have h2 := S.sched.lt r hr
    have h3 := hcol β
    have h4 : (κ β + 1) * (d + 1) ≤ M * (d + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [add_mul, one_mul] at h4
    simp only [tick]; omega
  let C : List (List (Row α)) := (List.range' 0 N).map Ct
  have hCmem : ∀ β, β ∈ C.flatten ↔ β ∈ U := by
    intro β
    simp only [C, List.mem_flatten, List.mem_map, List.mem_range'_1]
    constructor
    · rintro ⟨_, ⟨i, -, rfl⟩, h⟩; exact ((hCt i β).1 h).1
    · intro h
      exact ⟨_, ⟨tick β, ⟨by omega, by have := hκM β (hUB β h); omega⟩, rfl⟩, (hCt _ β).2 ⟨h, rfl⟩⟩
  have hCn : C.flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro c hc
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
      exact nodup_toList _
    · rw [List.pairwise_map]
      refine List.Pairwise.imp ?_ (List.nodup_range' (step := 1))
      intro i j hij β hβ hβ'
      exact hij (((hCt i β).1 hβ).2.symm.trans ((hCt j β).1 hβ').2)
  have hvis : ∀ v ∈ C.flatten.flatten, ∃ β ∈ U, v ∈ β := by
    intro v hv
    obtain ⟨β, hβ, hv⟩ := List.mem_flatten.1 hv
    exact ⟨β, (hCmem β).1 hβ, hv⟩
  have hcutn : (C.flatten.flatten.map cut).Nodup :=
    flat_sep hsepU hCn fun β hβ => (hCmem β).1 hβ
  -- what is lost
  let bad : Finset (Row α) := 𝓑 \ U
  have hbad : bad.card ≤ t + Ms.card := by
    have h1 : bad.map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ D ∪ D₂.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      intro o ho
      obtain ⟨β, hβ, rfl⟩ := mem_map.1 ho
      obtain ⟨h2, h3⟩ := mem_sdiff.1 hβ
      by_cases h4 : (Sum.inl β : Row α ⊕ End α) ∈ D
      · exact mem_union_left _ h4
      · refine mem_union_right _ (mem_map.2 ⟨β, ?_, rfl⟩)
        by_contra h5
        exact h3 (mem_filter.2 ⟨h2, h4, h5⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    rw [card_map, card_map] at h2
    omega
  let lostF : Finset (Sym2 (End α)) := D.biUnion fun o => match o with
    | .inl _ => ∅
    | .inr e => univ.filter fun l => l ∈ G ∧ ∃ f, l = s(e, f)
  have hlostF : lostF.card ≤ t := by
    refine (card_biUnion_le_card_mul D _ 1 fun o _ => ?_).trans (by omega)
    cases o with
    | inl β => simp
    | inr e =>
      exact card_filter_link hM _ (fun l hl => (mem_filter.1 hl).2.1) e fun l hl => (mem_filter.1 hl).2.2
  have hFl : ∀ l ∈ F, l ∉ lostF → l ∈ G' := by
    intro l hl hlost
    refine ⟨S.hF hl, Or.inl ⟨hl, ?_⟩⟩
    rintro e f rfl he
    exact hlost (mem_biUnion.2 ⟨_, he, mem_filter.2 ⟨mem_univ _, S.hF hl, f, rfl⟩⟩)
  have hbadlen : ∀ (f : Row α → List (Sym2 (End α))), (∀ β, (f β).length ≤ β.length) →
      (bad.biUnion fun β => (f β).toFinset).card ≤ (t + Ms.card) * R := by
    intro f hf
    refine (card_biUnion_le_card_mul bad _ R fun β hβ => ?_).trans (Nat.mul_le_mul_right _ hbad)
    exact (List.toFinset_card_le _).trans ((hf β).trans (S.block_len (mem_sdiff.1 hβ).1))
  have hfinal : performAll G' C.flatten = st G' {β | β ∈ U} := by
    rw [performAll_eq hG'M _ (fun β hβ => hcutG' β ((hCmem β).1 hβ))
      (fun β hβ => S.sepB.nd β (hUB β ((hCmem β).1 hβ)))]
    congr 1; ext β; exact hCmem β
  refine ⟨G', C, Ms.card, ?_, hreal', ?_, ?_, hcutn, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (𝓕.card : ℚ) ≤ 4 * Fintype.card α := by
      have h2 : 𝓕.card ≤ 4 * Fintype.card α := by
        refine (card_le_univ _).trans ?_
        rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]; omega
      exact_mod_cast h2
    replace hDm : (Ms.card : ℚ) * (((2 * Fintype.card α : ℕ) : ℚ) + t * m) ≤
        ((2 * Fintype.card α : ℕ) : ℚ) * 𝓕.card := by rw [hMs]; convert hDm
    push_cast at hDm
    have h3 : (0 : ℚ) ≤ Fintype.card α := by positivity
    have h4 := mul_le_mul_of_nonneg_left h1 h3
    nlinarith
  · simp [C, hN]
  · intro c hc β hβ
    have : β ∈ U := (hCmem β).1 (List.mem_flatten.2 ⟨c, hc, hβ⟩)
    exact ⟨S.block_ne (hUB β this), S.block_len (hUB β this)⟩
  · intro v hv
    obtain ⟨β, hβ, hv⟩ := hvis v hv
    exact hcutG' β hβ (cut_mem hv)
  · have h0 : st G' {r | ∃ t' < 0, r ∈ Ct t'} = G' := by
      have : {r | ∃ t' < 0, r ∈ Ct t'} = (∅ : Set (Row α)) := by ext; simp
      rw [this, st_empty]
    have := classes_build hG'M Ct (fun i β hβ => hcutG' β ((hCt i β).1 hβ).1)
      (fun i => flat_sep hsepU (nodup_toList _) fun β hβ => ((hCt i β).1 hβ).1) hreal' hclass N 0
      (by rw [h0]; exact hreal')
    rwa [h0] at this
  · have hsub : ((F ∪ {l | ∃ r ∈ 𝓡, l ∈ cuts r}) \ G') ⊆
        ((lostF ∪ bad.biUnion fun β => (β.map cut).toFinset : Finset (Sym2 (End α))) : Set _) := by
      rintro l ⟨hl | ⟨r, hr, v, hv, rfl⟩, hl'⟩
      · rw [coe_union]; left
        by_contra h; exact hl' (hFl l hl h)
      · rw [coe_union]; right
        obtain ⟨β, hβ, h1, -⟩ := S.blocks.cover r hr
        refine mem_coe.2 (mem_biUnion.2 ⟨β, mem_sdiff.2 ⟨hβ, fun h => ?_⟩, ?_⟩)
        · exact hl' (hcutG' β h (cut_mem (h1 v hv)))
        · simp only [List.mem_toFinset]; exact List.mem_map.2 ⟨v, h1 v hv, rfl⟩
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    exact (card_union_le _ _).trans (Nat.add_le_add hlostF (hbadlen _ fun β => by simp))
  · rw [hfinal]
    let brk : Finset (Sym2 (End α)) := Br.biUnion fun r =>
      univ.filter fun l => l ∈ J ∧ ∃ v, r.getLast? = some v ∧ ∃ f, l = s(v.2, f)
    have hbrk : brk.card ≤ Br.card := by
      refine (card_biUnion_le_card_mul Br _ 1 fun r _ => ?_).trans (by omega)
      cases h : r.getLast? with
      | none => simp
      | some v =>
        refine card_filter_link S.hJ _ (fun l hl => (mem_filter.1 hl).2.1) v.2 fun l hl => ?_
        obtain ⟨-, -, v', h1, h2⟩ := mem_filter.1 hl
        obtain rfl := Option.some_inj.1 h1
        exact h2
    have hcon : ∀ β ∈ 𝓑, ∀ l ∈ contacts β,
        l ∉ (bad.biUnion fun β => (contacts β).toFinset) → l ∈ st G' {β | β ∈ U} := by
      intro β hβ l hl h
      refine Or.inr ⟨β, ?_, hl⟩
      by_contra h1
      exact h (mem_biUnion.2 ⟨β, mem_sdiff.2 ⟨hβ, h1⟩, by simpa using hl⟩)
    have hsub : ((F ∪ {l | ∃ r ∈ 𝓡, l ∈ contacts r} ∪ J) \ st G' {β | β ∈ U}) ⊆
        ((lostF ∪ (bad.biUnion fun β => (contacts β).toFinset) ∪ brk :
          Finset (Sym2 (End α))) : Set _) := by
      rintro l ⟨hl, hl'⟩
      by_contra hno
      simp only [coe_union, Set.mem_union, mem_coe, not_or] at hno
      obtain ⟨⟨n1, n2⟩, n3⟩ := hno
      apply hl'
      rcases hl with (hl | ⟨r, hr, hl⟩) | hl
      · exact Or.inl ⟨hFl l hl n1, fun β hβ => S.F_not_block hl (hUB β hβ)⟩
      · obtain ⟨β, hβ, -, h1, -⟩ := S.blocks.cover r hr
        exact hcon β hβ l (h1 l hl) n2
      · obtain ⟨r, r', h1, h2⟩ := hJ l hl
        have h3 : r ∉ Br := by
          intro h3
          obtain ⟨v, v', h4, -, h5⟩ := h2
          exact n3 (mem_biUnion.2 ⟨r, h3, mem_filter.2 ⟨mem_univ _, hl, v, h4, _, h5⟩⟩)
        obtain ⟨β, hβ, h4⟩ := S.blocks.joins r r' l h1 hl h2 h3
        exact hcon β hβ l h4 n2
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    have h1 := hbadlen contacts contacts_length
    have h2 := card_union_le (lostF ∪ bad.biUnion fun β => (contacts β).toFinset) brk
    have h3 := card_union_le lostF (bad.biUnion fun β => (contacts β).toFinset)
    omega
  · -- the cuts are different cuts of the rows
    have h1 : C.flatten.flatten.Nodup := List.Nodup.of_map _ hcutn
    rw [← List.toFinset_card_of_nodup h1]
    have h2 : C.flatten.flatten.toFinset ⊆ 𝓡.biUnion fun r => r.toFinset := by
      intro v hv
      rw [List.mem_toFinset] at hv
      obtain ⟨β, hβ, hv⟩ := hvis v hv
      obtain ⟨r, hr, h3, -⟩ := S.block_row (hUB β hβ) hv
      exact mem_biUnion.2 ⟨r, hr, by simpa using h3⟩
    exact (card_le_card h2).trans (card_biUnion_le.trans (sum_le_sum fun r _ => List.toFinset_card_le r))

end Pancake.FT
