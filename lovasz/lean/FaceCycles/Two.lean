import FaceCycles.Even
import FaceOverlap.Group

/-! Two special points: the set `Z` is replaced by two points `S₀`, `S₁`, and a triple with one point in `Z` stands
for two triples (the system `M₂` of `lovasz/FACE_CYCLES.md`). -/

namespace FaceCycles

universe u

open Finset HardCase FaceAny
open Face (nZ)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {s : V} {w n : ℚ} {Z : Finset V}

/-- the points of `M₂` -/
abbrev V2 (Z : Finset V) : Type u := {p // p ∉ Z} ⊕ ULift.{u} Bool

/-- the point of `M₂` below a point, for the copy `i` -/
noncomputable def dn (Z : Finset V) (i : Bool) (p : V) : V2 Z := if h : p ∈ Z then Sum.inr ⟨i⟩ else Sum.inl ⟨p, h⟩

omit [Fintype V] in
lemma dn_in {i : Bool} {p : V} (h : p ∈ Z) : dn Z i p = Sum.inr ⟨i⟩ := dite_eq_left h
omit [Fintype V] in
lemma dn_out {i : Bool} {p : V} (h : p ∉ Z) : dn Z i p = Sum.inl ⟨p, h⟩ := dite_eq_right h

/-- the triples of `M₂` -/
noncomputable def tr2 (τ : T → Finset V) (Z : Finset V) (t : {t // nZ τ Z t ≤ 1} × Bool) : Finset (V2 Z) :=
  (τ t.1.1).image (dn Z t.2)

omit [Fintype V] [Fintype T] in
lemma tr2_card (h3 : ∀ t, (τ t).card = 3) (t : {t // nZ τ Z t ≤ 1} × Bool) : (tr2 τ Z t).card = 3 := by
  rw [tr2, card_image_of_injOn, h3]
  intro p hp q hq h
  by_cases hp' : p ∈ Z <;> by_cases hq' : q ∈ Z
  · exact card_le_one.1 t.1.2 _ (mem_filter.2 ⟨hp, hp'⟩) _ (mem_filter.2 ⟨hq, hq'⟩)
  · rw [dn_in hp', dn_out hq'] at h; exact absurd h (by simp)
  · rw [dn_out hp', dn_in hq'] at h; exact absurd h (by simp)
  · rw [dn_out hp', dn_out hq'] at h; simpa using h

lemma V2_card : Fintype.card (V2 Z) + Z.card = Fintype.card V + 2 := by
  rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_coe]
  have := card_le_univ Z
  simp; omega

lemma wt_mono {m k : ℕ} (h : m ≤ k) : wt m ≤ wt k := by unfold wt; omega

omit [Fintype V] in
/-- Merging blocks, with an odd block `R ∋ o` that is followed: at the end an odd block, or `{o}`, contains it, or the
sum of the weights has dropped by two. The parts of `Z` are all `o`. -/
lemma follow {P : Type u} [Fintype P] (h3 : ∀ t, (τ t).card = 3) (π : V → P) {o : P}
    (hZ : ∀ z ∈ Z, π z = o) (𝓑 : Finset (Finset P)) {R : Finset P} (ho : o ∈ R) (hR : R.card % 2 = 1)
    (cover : ∀ t, nZ τ Z t ≤ 1 → 2 ≤ ((τ t).image π).card → (τ t).image π ⊆ R ∨ ∃ B ∈ 𝓑, (τ t).image π ⊆ B) :
    ∃ 𝓒 : Finset (Finset P), (∀ B ∈ 𝓒, 2 ≤ B.card) ∧ (∀ t, 2 ≤ ((τ t).image π).card → ∃ B ∈ 𝓒, (τ t).image π ⊆ B) ∧
      (∀ B ∈ 𝓒, ∀ C ∈ 𝓒, B ≠ C → (B ∩ C).card ≤ 1) ∧
      ((∑ B ∈ 𝓒, wt B.card ≤ ∑ B ∈ 𝓑, wt B.card + wt R.card ∧
        ∃ Q : Finset P, R ⊆ Q ∧ Q.card % 2 = 1 ∧ (Q ∈ 𝓒 ∨ Q = {o})) ∨
      ∑ B ∈ 𝓒, wt B.card + 2 ≤ ∑ B ∈ 𝓑, wt B.card + wt R.card) := by
  have hsome : Function.Injective (some : P → Option P) := Option.some_injective P
  -- blocks with an extra part `none` in the block `R`
  let R₁ : Finset (Option P) := insert none (R.image some)
  have hR₁ : R₁.card = R.card + 1 := by
    rw [card_insert_of_notMem (by simp), card_image_of_injective _ hsome]
  have hRpos : 0 < R.card := card_pos.2 ⟨o, ho⟩
  let 𝓑₁ : Finset (Finset (Option P)) := (insert R₁ (𝓑.image (image some) ∪
    (univ.erase o).image fun Y => {some o, some Y})).filter fun B => 2 ≤ B.card
  obtain ⟨𝓒, k1, k2, k3, k4⟩ := exists_merged (fun s => s = R₁ ∨
      ∃ t, s = ((τ t).image π).image some ∧ 2 ≤ s.card) 𝓑₁ (fun B hB => (mem_filter.1 hB).2) (by
    rintro s (rfl | ⟨t, rfl, ht⟩)
    · exact ⟨R₁, mem_filter.2 ⟨mem_insert_self _ _, by omega⟩, subset_rfl⟩
    have ht' := ht
    rw [card_image_of_injective _ hsome] at ht'
    have fin : ∀ B ∈ insert R₁ (𝓑.image (image some) ∪ (univ.erase o).image fun Y => {some o, some Y}),
        ((τ t).image π).image some ⊆ B → ∃ B ∈ 𝓑₁, ((τ t).image π).image some ⊆ B := fun B hB h =>
      ⟨B, mem_filter.2 ⟨hB, ht.trans (card_le_card h)⟩, h⟩
    by_cases hk : nZ τ Z t ≤ 1
    · rcases cover t hk ht' with h | ⟨B, hB, h⟩
      · exact fin R₁ (mem_insert_self _ _) ((image_subset_image h).trans (subset_insert _ _))
      · exact fin _ (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hB))) (image_subset_image h)
    · have h1 := card_filter_add_card_filter_not (s := τ t) (fun p => p ∈ Z)
      rw [h3] at h1
      unfold nZ at hk
      have h2 : ((τ t).filter fun p => ¬ p ∈ Z).card ≤ 1 := by omega
      have h4 : ∀ p ∈ τ t, π p ≠ o → p ∈ (τ t).filter fun p => ¬ p ∈ Z :=
        fun p hp h => mem_filter.2 ⟨hp, fun h' => h (hZ p h')⟩
      obtain ⟨Y, hY, hYo⟩ : ∃ Y ∈ (τ t).image π, Y ≠ o := by
        by_contra hn
        push Not at hn
        have := card_le_card (show (τ t).image π ⊆ {o} from fun Y hY => mem_singleton.2 (hn Y hY))
        rw [card_singleton] at this
        omega
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hY
      refine fin {some o, some (π p)} (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem
        (fun Y => ({some o, some Y} : Finset (Option P))) (mem_erase.2 ⟨hYo, mem_univ _⟩)))) fun Y hY => ?_
      obtain ⟨X, hX, rfl⟩ := mem_image.1 hY
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hX
      by_cases hq' : π q = o
      · simp [hq']
      · rw [card_le_one.1 h2 q (h4 q hq hq') p (h4 p hp hYo)]
        simp)
  have hsum : ∑ B ∈ 𝓒, wt B.card ≤ ∑ B ∈ 𝓑, wt B.card + wt R.card := by
    refine k4.trans ((sum_le_sum_of_subset (filter_subset _ _)).trans ?_)
    have h1 : ∑ B ∈ (univ.erase o).image (fun Y => ({some o, some Y} : Finset (Option P))), wt B.card = 0 := by
      refine sum_eq_zero fun B hB => ?_
      obtain ⟨Y, hY, rfl⟩ := mem_image.1 hB
      rw [card_pair (hsome.ne (ne_of_mem_erase hY).symm)]; rfl
    have h2 : ∑ B ∈ 𝓑.image (image some), wt B.card ≤ ∑ B ∈ 𝓑, wt B.card := by
      refine (sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans (le_of_eq (sum_congr rfl fun B _ => ?_))
      rw [card_image_of_injective _ hsome]
    have h4 := sum_union_inter (s₁ := 𝓑.image (image some))
      (s₂ := (univ.erase o).image fun Y => ({some o, some Y} : Finset (Option P))) (f := fun B => wt B.card)
    have h5 : wt R₁.card = wt R.card := by rw [hR₁]; unfold wt; omega
    have h6 : ∀ (A : Finset (Finset (Option P))), ∑ B ∈ insert R₁ A, wt B.card ≤ wt R₁.card + ∑ B ∈ A, wt B.card := fun A => by
      by_cases h : R₁ ∈ A
      · rw [insert_eq_of_mem h]; omega
      · rw [sum_insert h]
    have h7 := h6 (𝓑.image (image some) ∪ (univ.erase o).image fun Y => {some o, some Y})
    omega
  obtain ⟨C, hC, hRC⟩ := k2 R₁ (Or.inl rfl)
  have hnC : none ∈ C := hRC (mem_insert_self _ _)
  -- remove the extra part
  have hers : ∀ B : Finset (Option P), (eraseNone B).card ≤ B.card := fun B => by
    rw [← card_image_of_injective _ hsome]
    refine card_le_card fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    exact mem_eraseNone.1 hy
  have hCe : (eraseNone C).card + 1 = C.card := by
    have : C = insert none ((eraseNone C).image some) := by
      ext x; cases x <;> simp [hnC]
    rw [← card_image_of_injective _ hsome, ← card_insert_of_notMem (s := (eraseNone C).image some) (a := none) (by simp), ← this]
  have hRQ : R ⊆ eraseNone C := fun Y hY => mem_eraseNone.2 (hRC (mem_insert_of_mem (mem_image_of_mem _ hY)))
  have hcap : ∀ B B' : Finset (Option P), (eraseNone B ∩ eraseNone B').card ≤ (B ∩ B').card := fun B B' => by
    rw [← card_image_of_injective _ hsome]
    refine card_le_card fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    obtain ⟨h1, h2⟩ := mem_inter.1 hy
    exact mem_inter.2 ⟨mem_eraseNone.1 h1, mem_eraseNone.1 h2⟩
  have hs1 : ∑ B ∈ (𝓒.image fun B => eraseNone B).filter (fun B => 2 ≤ B.card), wt B.card ≤ ∑ B ∈ 𝓒, wt (eraseNone B).card :=
    (sum_le_sum_of_subset (filter_subset _ _)).trans (sum_image_le_of_nonneg fun _ _ => Nat.zero_le _)
  have hs2 : ∑ B ∈ 𝓒, wt (eraseNone B).card + wt C.card ≤ ∑ B ∈ 𝓒, wt B.card + wt (eraseNone C).card := by
    have e1 := sum_erase_add 𝓒 (fun B => wt (eraseNone B).card) hC
    have e2 := sum_erase_add 𝓒 (fun B => wt B.card) hC
    have := sum_le_sum fun B (_ : B ∈ 𝓒.erase C) => wt_mono (hers B)
    omega
  refine ⟨(𝓒.image fun B => eraseNone B).filter fun B => 2 ≤ B.card, fun B hB => (mem_filter.1 hB).2, fun t ht => ?_,
    fun B hB B' hB' hne => ?_, ?_⟩
  · obtain ⟨B, hB, h⟩ := k2 (((τ t).image π).image some) (Or.inr ⟨t, rfl, by rwa [card_image_of_injective _ hsome]⟩)
    have h' : (τ t).image π ⊆ eraseNone B := fun Y hY => mem_eraseNone.2 (h (mem_image_of_mem _ hY))
    exact ⟨_, mem_filter.2 ⟨mem_image_of_mem _ hB, ht.trans (card_le_card h')⟩, h'⟩
  · obtain ⟨B, b1, rfl⟩ := mem_image.1 (mem_filter.1 hB).1
    obtain ⟨B', b2, rfl⟩ := mem_image.1 (mem_filter.1 hB').1
    exact (hcap B B').trans (by convert k3 B b1 B' b2 fun h => hne (by rw [h]))
  · have h2 := wt_mono (Nat.le_of_succ_le hCe.le)
    rcases Nat.mod_two_eq_zero_or_one (eraseNone C).card with h | h
    · right
      have : wt (eraseNone C).card + 2 = wt C.card := by
        have := card_le_card hRQ
        unfold wt; omega
      omega
    · left
      refine ⟨by omega, _, hRQ, h, ?_⟩
      by_cases h4 : 2 ≤ (eraseNone C).card
      · exact Or.inl (mem_filter.2 ⟨mem_image_of_mem _ hC, h4⟩)
      · right
        obtain ⟨Y, hY⟩ := card_eq_one.1 (by omega : (eraseNone C).card = 1)
        have := hRQ ho
        rw [hY, mem_singleton] at this
        rw [hY, this]

/-- two parts merged into one -/
lemma merge {P : Type u} [Fintype P] {X₀ X₁ : P} (h : X₀ ≠ X₁) :
    ∃ (P' : Type u) (_ : Fintype P') (m : P → P'), Function.Surjective m ∧ m X₀ = m X₁ ∧
      (∀ {X X'}, m X = m X' → X = X' ∨ (X = X₀ ∨ X = X₁) ∧ (X' = X₀ ∨ X' = X₁)) ∧
      Fintype.card P' + 1 = Fintype.card P := by
  refine ⟨{X // X ≠ X₁}, inferInstance, fun X => if h' : X = X₁ then ⟨X₀, h⟩ else ⟨X, h'⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨X, hX⟩
    exact ⟨X, dite_eq_right hX⟩
  · simp [h]
  · intro X X' e
    by_cases h1 : X = X₁ <;> by_cases h2 : X' = X₁ <;> simp only [h1, h2, dite_true, dite_false, Subtype.mk.injEq] at e ⊢ <;> tauto
  · have h1 : 0 < Fintype.card P := Fintype.card_pos_iff.2 ⟨X₁⟩
    simp only [ne_eq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega

/-- a normal form from its parts -/
def mkN {P : Type u} [Fintype P] (π : V → P) (surj : Function.Surjective π) (𝓒 : Finset (Finset P))
    (k1 : ∀ B ∈ 𝓒, 2 ≤ B.card) (k2 : ∀ t, 2 ≤ ((τ t).image π).card → ∃ B ∈ 𝓒, (τ t).image π ⊆ B)
    (k3 : ∀ B ∈ 𝓒, ∀ C ∈ 𝓒, B ≠ C → (B ∩ C).card ≤ 1) {e k : ℕ}
    (count : Fintype.card V + e + ∑ B ∈ 𝓒, wt B.card ≤ 2 * Fintype.card P + k) : Normal τ e k where
  P := P
  π := π
  surj := surj
  𝓑 := 𝓒
  two_le := k1
  cover := k2
  inter := k3
  count := count

omit [Fintype V] [Fintype T] in
lemma third_pt (h3 : ∀ t, (τ t).card = 3) {t : T} {z x : V} (hz : z ∈ τ t) (hx : x ∈ τ t) (h : z ≠ x) :
    ∃ x', x' ≠ z ∧ x' ≠ x ∧ τ t = {z, x, x'} := by
  have h1 : (((τ t).erase z).erase x).card = 1 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨h.symm, hx⟩), card_erase_of_mem hz, h3]
  obtain ⟨x', hx'⟩ := card_eq_one.1 h1
  have h2 : x' ∈ ((τ t).erase z).erase x := by rw [hx']; simp
  refine ⟨x', (mem_erase.1 (mem_erase.1 h2).2).1, (mem_erase.1 h2).1, ?_⟩
  rw [← hx', insert_erase (mem_erase.2 ⟨h.symm, hx⟩), insert_erase hz]

omit [Fintype V] [Fintype T] in
/-- the two points outside `Z` of a triple at `Z` are in one part, or a block contains them and both special parts -/
lemma both [Fintype V] (N : Normal (tr2 τ Z)) {t : T} (ht : nZ τ Z t ≤ 1) {z x x' : V} (hz : z ∈ Z) (hx : x ∉ Z)
    (hx' : x' ∉ Z) (e : τ t = {z, x, x'}) (h : N.π (Sum.inl ⟨x, hx⟩) ≠ N.π (Sum.inl ⟨x', hx'⟩)) :
    ∃ B ∈ N.𝓑, (∀ i, N.π (Sum.inr ⟨i⟩) ∈ B) ∧ N.π (Sum.inl ⟨x, hx⟩) ∈ B := by
  have key : ∀ i, ∃ B ∈ N.𝓑, N.π (Sum.inr ⟨i⟩) ∈ B ∧ N.π (Sum.inl ⟨x, hx⟩) ∈ B ∧ N.π (Sum.inl ⟨x', hx'⟩) ∈ B := fun i => by
    have e1 : (tr2 τ Z (⟨t, ht⟩, i)).image N.π = {N.π (Sum.inr ⟨i⟩), N.π (Sum.inl ⟨x, hx⟩), N.π (Sum.inl ⟨x', hx'⟩)} := by
      simp only [tr2, e, image_insert, image_singleton, dn_in hz, dn_out hx, dn_out hx']
    obtain ⟨B, hB, h1⟩ := N.cover (⟨t, ht⟩, i) (by
      have h5 := one_lt_card.2 ⟨_, (by simp : N.π (Sum.inl ⟨x, hx⟩) ∈
        ({N.π (Sum.inr ⟨i⟩), N.π (Sum.inl ⟨x, hx⟩), N.π (Sum.inl ⟨x', hx'⟩)} : Finset N.P)), _, (by simp), h⟩
      rw [← e1] at h5
      exact h5)
    have h1 : ({N.π (Sum.inr ⟨i⟩), N.π (Sum.inl ⟨x, hx⟩), N.π (Sum.inl ⟨x', hx'⟩)} : Finset N.P) ⊆ B := by
      rw [← e1]; convert h1
    exact ⟨B, hB, h1 (by simp), h1 (by simp), h1 (by simp)⟩
  obtain ⟨B, hB, b1, b2, b3⟩ := key false
  obtain ⟨C, hC, c1, c2, c3⟩ := key true
  have : B = C := by
    by_contra hne
    have := N.inter B hB C hC hne
    have h4 := one_lt_card.2 ⟨_, mem_inter.2 ⟨b2, c2⟩, _, mem_inter.2 ⟨b3, c3⟩, h⟩
    omega
  subst this
  exact ⟨B, hB, fun i => by cases i <;> assumption, b2⟩

/-- the points of `Z` are in one part -/
def One (Z : Finset V) {e k : ℕ} (M : Normal τ e k) (s : V) : Prop := ∀ z ∈ Z, M.π z = M.π s

/-- **From two special points to one.** A failure for `M₂` gives a failure for the merged set `Z`, or a normal form
with one unit less, so that the good single points are in one odd block with `Z`, or the two other points of each
unblocked triple at `Z` are in one part. -/
theorem two_cases (h3 : ∀ t, (τ t).card = 3) (hs : s ∈ Z) (N : Normal (tr2 τ Z)) :
    (∃ M : Normal τ 4 Z.card, One Z M s) ∨ ∃ M : Normal τ 3 Z.card, One Z M s ∧
      ((∃ Q : Finset M.P, M.π s ∈ Q ∧ Q.card % 2 = 1 ∧ (Q ∈ M.𝓑 ∨ Q = {M.π s}) ∧
        ∀ x ∈ good τ Z, sz M (M.π x) = 1 → M.π x ∈ Q) ∨
      ∀ t, nZ τ Z t = 1 → ∀ x ∈ τ t, ∀ x' ∈ τ t, x ∉ Z → x' ∉ Z → M.π x = M.π x') := by
  set Y : Bool → N.P := fun i => N.π (Sum.inr ⟨i⟩) with hY
  have hV := V2_card (Z := Z)
  have hcount := N.count
  have hcov : ∀ t, nZ τ Z t ≤ 1 → 2 ≤ ((τ t).image fun p => N.π (dn Z false p)).card →
      ∃ B ∈ N.𝓑, ((τ t).image fun p => N.π (dn Z false p)) ⊆ B := fun t ht h => by
    have e1 : (tr2 τ Z (⟨t, ht⟩, false)).image N.π = (τ t).image fun p => N.π (dn Z false p) := by
      rw [tr2, image_image]; rfl
    obtain ⟨B, hB, h1⟩ := N.cover (⟨t, ht⟩, false) (by rw [e1]; exact h)
    exact ⟨B, hB, by rw [← e1]; convert h1⟩
  by_cases hYY : Y false = Y true
  · -- both special points in one part
    obtain ⟨𝓒, k1, k2, k3, k4⟩ := follow (Z := Z) h3 (fun p => N.π (dn Z false p)) (o := Y false)
      (fun z hz => by simp only [dn_in hz, hY]) N.𝓑 (mem_singleton_self _) (by simp) fun t ht h => Or.inr (hcov t ht h)
    have k5 : ∑ B ∈ 𝓒, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card := by
      have : wt ({Y false} : Finset N.P).card = 0 := by rw [card_singleton]; rfl
      rcases k4 with ⟨h, -⟩ | h <;> omega
    have surj : Function.Surjective fun p => N.π (dn Z false p) := fun X => by
      obtain ⟨x, rfl⟩ := N.surj X
      rcases x with ⟨p, hp⟩ | ⟨i⟩
      · exact ⟨p, by simp only [dn_out hp]⟩
      · refine ⟨s, ?_⟩
        simp only [dn_in hs]
        rcases i with _ | _
        · rfl
        · exact hYY
    exact Or.inl ⟨mkN _ surj 𝓒 k1 k2 k3 (by omega), fun z hz => by
      simp only [mkN, dn_in hz, dn_in hs]⟩
  -- merge the two special parts
  obtain ⟨P', _, m, msurj, m0, m2, hP'⟩ := merge hYY
  set o : P' := m (Y false) with ho
  have m1 : ∀ i, m (Y i) = o := fun i => by
    cases i
    · rfl
    · exact m0.symm
  let ρ : V → P' := fun p => m (N.π (dn Z false p))
  have hρZ : ∀ z ∈ Z, ρ z = o := fun z hz => by simp only [ρ, dn_in hz]; exact m1 false
  have surj : Function.Surjective ρ := fun X => by
    obtain ⟨X, rfl⟩ := msurj X
    obtain ⟨x, rfl⟩ := N.surj X
    rcases x with ⟨p, hp⟩ | ⟨i⟩
    · exact ⟨p, by simp only [ρ, dn_out hp]⟩
    · exact ⟨s, (hρZ s hs).trans (m1 i.down).symm⟩
  have himg : ∀ t, (τ t).image ρ = ((τ t).image fun p => N.π (dn Z false p)).image m := fun t => by
    rw [image_image]; rfl
  have hcov' : ∀ t, nZ τ Z t ≤ 1 → 2 ≤ ((τ t).image ρ).card → ∃ B ∈ N.𝓑, (τ t).image ρ ⊆ B.image m := fun t ht h => by
    rw [himg] at h ⊢
    obtain ⟨B, hB, h1⟩ := hcov t ht (h.trans card_image_le)
    exact ⟨B, hB, image_subset_image h1⟩
  have hs1 : ∀ A : Finset (Finset N.P), ∑ B ∈ A.image (image m), wt B.card ≤ ∑ B ∈ A, wt B.card := fun A =>
    (sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans (sum_le_sum fun B _ => wt_mono card_image_le)
  have wt1 : wt ({o} : Finset P').card = 0 := by rw [card_singleton]; rfl
  have hsame : ∀ {𝓒 : Finset (Finset P')} {k1 k2 k3} {e : ℕ} {c}, ∀ z ∈ Z,
      (mkN (τ := τ) (e := e) (k := Z.card) ρ surj 𝓒 k1 k2 k3 c).π z = (mkN (τ := τ) ρ surj 𝓒 k1 k2 k3 c).π s :=
    fun z hz => (hρZ z hz).trans (hρZ s hs).symm
  by_cases hQ : ∃ Q ∈ N.𝓑, ∀ i, Y i ∈ Q
  · obtain ⟨Q, hQ, hQY⟩ := hQ
    have hQc : (Q.image m).card + 1 = Q.card := by
      have : Q.image m = (Q.erase (Y true)).image m := by
        refine subset_antisymm (fun X hX => ?_) (image_subset_image (erase_subset _ _))
        obtain ⟨X, hX, rfl⟩ := mem_image.1 hX
        by_cases h : X = Y true
        · rw [h, m1 true, ← m1 false]
          exact mem_image_of_mem _ (mem_erase.2 ⟨hYY, hQY false⟩)
        · exact mem_image_of_mem _ (mem_erase.2 ⟨h, ‹_›⟩)
      rw [this, card_image_of_injOn, card_erase_add_one (hQY true)]
      intro X hX X' hX' h
      rcases m2 h with h | ⟨h1 | h1, h2 | h2⟩
      · exact h
      · exact h1.trans h2.symm
      · exact absurd h2 (ne_of_mem_erase (mem_coe.1 hX'))
      · exact absurd h1 (ne_of_mem_erase (mem_coe.1 hX))
      · exact h1.trans h2.symm
    have hse := sum_erase_add N.𝓑 (fun B => wt B.card) hQ
    have hs2 := hs1 (N.𝓑.erase Q)
    have hQ2 := N.two_le Q hQ
    rcases Nat.mod_two_eq_zero_or_one (Q.image m).card with hpar | hpar
    · -- the weight drops
      obtain ⟨𝓒, k1, k2, k3, k4⟩ := follow (Z := Z) h3 ρ (o := o) hρZ (insert (Q.image m) ((N.𝓑.erase Q).image (image m)))
        (mem_singleton_self _) (by simp) fun t ht h => Or.inr (by
          obtain ⟨B, hB, h1⟩ := hcov' t ht h
          by_cases hBQ : B = Q
          · exact ⟨_, mem_insert_self _ _, hBQ ▸ h1⟩
          · exact ⟨_, mem_insert_of_mem (mem_image_of_mem _ (mem_erase.2 ⟨hBQ, hB⟩)), h1⟩)
      have h5 : wt (Q.image m).card + 2 ≤ wt Q.card := by unfold wt; omega
      have h6 : ∑ B ∈ insert (Q.image m) ((N.𝓑.erase Q).image (image m)), wt B.card ≤
          wt (Q.image m).card + ∑ B ∈ (N.𝓑.erase Q).image (image m), wt B.card := by
        by_cases h : Q.image m ∈ (N.𝓑.erase Q).image (image m)
        · rw [insert_eq_of_mem h]; omega
        · rw [sum_insert h]
      have h7 : ∑ B ∈ 𝓒, wt B.card + 2 ≤ ∑ B ∈ N.𝓑, wt B.card := by
        rcases k4 with ⟨h, -⟩ | h <;> omega
      exact Or.inl ⟨mkN ρ surj 𝓒 k1 k2 k3 (by omega), hsame⟩
    · obtain ⟨𝓒, k1, k2, k3, k4⟩ := follow (Z := Z) h3 ρ (o := o) hρZ ((N.𝓑.erase Q).image (image m)) (R := Q.image m)
        (by exact mem_image_of_mem _ (hQY false)) hpar fun t ht h => by
          obtain ⟨B, hB, h1⟩ := hcov' t ht h
          by_cases hBQ : B = Q
          · exact Or.inl (hBQ ▸ h1)
          · exact Or.inr ⟨_, mem_image_of_mem _ (mem_erase.2 ⟨hBQ, hB⟩), h1⟩
      have h5 : wt (Q.image m).card ≤ wt Q.card := wt_mono card_image_le
      rcases k4 with ⟨h, R, hR, hRo, hR'⟩ | h
      · have hsR : ρ s ∈ R := hR (by rw [hρZ s hs]; exact mem_image_of_mem _ (hQY false))
        refine Or.inr ⟨mkN ρ surj 𝓒 k1 k2 k3 (by omega), hsame, Or.inl ⟨R, hsR, hRo,
          hR'.imp id fun h => h.trans (by rw [← hρZ s hs]; rfl), fun x hx hx1 => hR ?_⟩⟩
        -- a good single point is in `Q`
        obtain ⟨-, hxZ, t, ht, hxt⟩ := mem_filter.1 hx
        obtain ⟨z, hz⟩ := card_eq_one.1 ht
        obtain ⟨hzt, hzZ⟩ := mem_filter.1 (show z ∈ (τ t).filter fun x => x ∈ Z by rw [hz]; exact mem_singleton_self _)
        obtain ⟨x', h1, h2, h3⟩ := third_pt h3 hzt hxt fun h => hxZ (h ▸ hzZ)
        have hx' : x' ∉ Z := fun h => h1 (by
          have : x' ∈ (τ t).filter fun x => x ∈ Z := mem_filter.2 ⟨by rw [h3]; simp, h⟩
          rw [hz] at this; exact mem_singleton.1 this)
        have h4 : N.π (Sum.inl ⟨x, hxZ⟩) ≠ N.π (Sum.inl ⟨x', hx'⟩) := fun e => by
          refine h2 (card_le_one.1 (le_of_eq hx1) x' (mem_filter.2 ⟨mem_univ _, ?_⟩) x (by simp))
          change ρ x' = ρ x
          simp only [ρ, dn_out hxZ, dn_out hx', e]
        obtain ⟨B, hB, b1, b2⟩ := both N ht.le hzZ hxZ hx' h3 h4
        have : B = Q := by
          by_contra hne
          have h5 := N.inter B hB Q hQ hne
          have h6 := one_lt_card.2 ⟨_, mem_inter.2 ⟨b1 false, hQY false⟩, _, mem_inter.2 ⟨b1 true, hQY true⟩, hYY⟩
          omega
        change ρ x ∈ _
        simp only [ρ, dn_out hxZ]
        exact mem_image_of_mem _ (this ▸ b2)
      · exact Or.inl ⟨mkN ρ surj 𝓒 k1 k2 k3 (by omega), hsame⟩
  · -- no block with both special parts
    obtain ⟨𝓒, k1, k2, k3, k4⟩ := follow (Z := Z) h3 ρ (o := o) hρZ (N.𝓑.image (image m))
      (mem_singleton_self _) (by simp) fun t ht h => Or.inr (by
        obtain ⟨B, hB, h1⟩ := hcov' t ht h
        exact ⟨_, mem_image_of_mem _ hB, h1⟩)
    have h5 := hs1 N.𝓑
    have h6 : ∑ B ∈ 𝓒, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card := by rcases k4 with ⟨h, -⟩ | h <;> omega
    refine Or.inr ⟨mkN ρ surj 𝓒 k1 k2 k3 (by omega), hsame, Or.inr fun t ht x hx x' hx' hxZ hxZ' => ?_⟩
    obtain ⟨z, hz⟩ := card_eq_one.1 ht
    obtain ⟨hzt, hzZ⟩ := mem_filter.1 (show z ∈ (τ t).filter fun x => x ∈ Z by rw [hz]; exact mem_singleton_self _)
    obtain ⟨y, g1, g2, g3⟩ := third_pt h3 hzt hx fun h => hxZ (h ▸ hzZ)
    rcases eq_or_ne x' x with rfl | hne
    · rfl
    have : x' = y := by
      rw [g3] at hx'
      simp only [mem_insert, mem_singleton] at hx'
      exact (hx'.resolve_left fun h => hxZ' (h ▸ hzZ)).resolve_left hne
    subst this
    have h4 : N.π (Sum.inl ⟨x, hxZ⟩) = N.π (Sum.inl ⟨x', hxZ'⟩) := by
      by_contra h4
      obtain ⟨B, hB, b1, -⟩ := both N ht.le hzZ hxZ hxZ' g3 h4
      exact hQ ⟨B, hB, b1⟩
    change ρ x = ρ x'
    simp only [ρ, dn_out hxZ, dn_out hxZ', h4]

/-- **`M₂` is perfect.** `4 ≤ |Z| ≤ d/2`, `d ≥ 18`; the unblocked triples at `Z` have weight at least `n`, the
blocked ones at most `nJ/2`, and at least `2(n - J)` points lie on an unblocked triple with a point of `Z`, where
`J < 8(n - 1)/15`. -/
theorem no_two (H : Sys τ s w n Z) (hn : 9 ≤ n) {J : ℚ}
    (hJ : 15 * J < 8 * (n - 1)) (hp : 2 * pp τ w Z ≤ n * J) (hg : 2 * n - 2 * J ≤ (good τ Z).card)
    (h0 : n ≤ w * (univ.filter fun t => nZ τ Z t = 1).card) (N : Normal (tr2 τ Z)) : False := by
  rcases two_cases H.card3 H.mem N with ⟨M, hM⟩ | ⟨M, hM, ⟨Q, q1, q2, q3, q4⟩ | hsame⟩
  · exact no_normal H hM
  · exact no_half H hM hn hJ hp hg q1 q2 q3 q4
  refine no_normal_slack H (N := M) hM (slack_one H M ?_)
  have h7 : w * (univ.filter fun t => nZ τ Z t = 1).card ≤ gg M w Z (M.π s) + iS M w Z s := by
    rw [← μ_card, gg, iS, ← μ_add]
    refine μ_le H.wpos fun t => ?_
    split_ifs with ht h8 h9 h9 <;> try omega
    exfalso
    obtain ⟨z, hz⟩ := card_eq_one.1 ht
    obtain ⟨hzt, hzZ⟩ := mem_filter.1 (show z ∈ (τ t).filter fun x => x ∈ Z by rw [hz]; exact mem_singleton_self _)
    obtain ⟨x, hxt, hxz⟩ := exists_mem_ne (by rw [H.card3]; norm_num : 1 < (τ t).card) z
    have hout : ∀ y ∈ τ t, y ≠ z → y ∉ Z := fun y hy hyz h => hyz (by
      have : y ∈ (τ t).filter fun x => x ∈ Z := mem_filter.2 ⟨hy, h⟩
      rw [hz] at this; exact mem_singleton.1 this)
    obtain ⟨x', h1, h2, h3⟩ := third_pt H.card3 hzt hxt hxz.symm
    have hx' : x' ∈ τ t := by rw [h3]; simp
    have h4 : M.π x' = M.π x := hsame t ht x' hx' x hxt (hout x' hx' h1) (hout x hxt hxz)
    have e1 := hM z hzZ
    by_cases e2 : M.π x = M.π s
    · refine h9 ⟨ht, ?_⟩
      rw [ct, filter_true_of_mem, H.card3]
      intro y hy
      rw [h3] at hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact e1
      · exact e2
      · exact h4.trans e2
    · refine h8 ⟨ht.le, ?_, ?_⟩
      · rw [ct, card_eq_one]
        refine ⟨z, ?_⟩
        ext y
        rw [mem_filter, h3, mem_singleton]
        simp only [mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h⟩
          · rfl
          · exact absurd h e2
          · exact absurd (h4.symm.trans h) e2
        · rintro rfl; exact ⟨Or.inl rfl, e1⟩
      · rw [im, h3, image_insert, image_insert, image_singleton, h4, e1, pair_eq_singleton, card_pair (Ne.symm e2)]
  have h8 : 0 ≤ iS M w Z s := μ_nonneg H.wpos
  linarith

/-- **`M₂` has a forest** that joins everything. -/
theorem forest_two (H : Sys τ s w n Z) (hn : 9 ≤ n) {J : ℚ}
    (hJ : 15 * J < 8 * (n - 1)) (hp : 2 * pp τ w Z ≤ n * J) (hg : 2 * n - 2 * J ≤ (good τ Z).card)
    (h0 : n ≤ w * (univ.filter fun t => nZ τ Z t = 1).card) (hv : Odd (Fintype.card V + Z.card)) :
    ∃ S : Finset ({t // nZ τ Z t ≤ 1} × Bool), (∀ x y, joinS (tr2 τ Z) (S : Set _) x y) ∧
      2 * S.card + Z.card = Fintype.card V + 1 := by
  have hV := V2_card (Z := Z)
  obtain ⟨S, h1, h2⟩ := FaceOverlap.forest_or (tr2_card H.card3) (by
    rw [Nat.odd_iff] at hv ⊢; omega) (no_two H hn hJ hp hg h0)
  exact ⟨S, h1, by omega⟩

end FaceCycles
