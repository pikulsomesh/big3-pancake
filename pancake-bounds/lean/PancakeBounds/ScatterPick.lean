import PancakeBounds.ScatterSteer
import PancakeBounds.ScatterCore

/-!
# A choice of rows with a linear value

`pick`: a background of rows `x, r x, r² x, …` and some rows that choose their way in it. The rows are far apart, and the value of the gaps is large.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Pancake.FT.Scat
open Pancake.FT Pancake.FT.Restart Finset Equiv

/-! ### Colours -/

theorem exists_class {α : Type} [Fintype α] [DecidableEq α] (R : α → α → Prop) (hs : ∀ a b, R a b → R b a) (D : ℕ)
    (h : ∀ a, {b | R a b}.ncard ≤ D) (w : α → ℚ) :
    ∃ I : Finset α, (∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ R a b) ∧ ∑ a, w a ≤ (D + 1) * ∑ a ∈ I, w a := by
  classical
  have h1 : ∀ s : Finset α, ∃ f : α → Fin (D + 1), ∀ a ∈ s, ∀ b ∈ s, a ≠ b → R a b → f a ≠ f b := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | insert c s hc ih =>
      obtain ⟨f, hf⟩ := ih
      have h2 : ((univ.filter fun b => R c b).image f).card < (univ : Finset (Fin (D + 1))).card := by
        refine lt_of_le_of_lt card_image_le ?_
        rw [card_univ, Fintype.card_fin, Nat.lt_succ_iff, ← Set.ncard_coe_finset]
        simpa using h c
      obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card h2
      have hx : ∀ b, R c b → f b ≠ x := fun b hb e => hx (mem_image.2 ⟨b, by simpa using hb, e⟩)
      refine ⟨Function.update f c x, fun a ha b hb hab hr => ?_⟩
      rcases mem_insert.1 ha with rfl | ha
      · have hb' : b ≠ a := hab.symm
        rw [Function.update_self, Function.update_of_ne hb']; exact (hx b hr).symm
      · have ha' : a ≠ c := fun e => hc (e ▸ ha)
        rcases mem_insert.1 hb with rfl | hb
        · rw [Function.update_self, Function.update_of_ne ha']; exact hx a (hs _ _ hr)
        · have hb' : b ≠ c := fun e => hc (e ▸ hb)
          rw [Function.update_of_ne ha', Function.update_of_ne hb']; exact hf a ha b hb hab hr
  obtain ⟨f, hf⟩ := h1 univ
  have h2 : ∑ x : Fin (D + 1), ∑ a ∈ univ.filter (fun a => f a = x), w a = ∑ a, w a := sum_fiberwise _ _ _
  by_contra hn
  push Not at hn
  have h3 : ∀ x : Fin (D + 1), ∑ a ∈ univ.filter (fun a => f a = x), w a < (∑ a, w a) / (D + 1) := by
    intro x
    rw [lt_div_iff₀ (by positivity), mul_comm]
    refine hn _ fun a ha b hb hab hr => hf a (mem_univ _) b (mem_univ _) hab hr ?_
    rw [(mem_filter.1 ha).2, (mem_filter.1 hb).2]
  have h4 := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin (D + 1)))) univ_nonempty fun x _ => h3 x
  rw [h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  push_cast at h4
  rw [mul_div_cancel₀ _ (by positivity : ((D : ℚ) + 1) ≠ 0)] at h4
  exact lt_irrefl _ h4

/-- the lists of at most `N` signs -/
def Bl (N : ℕ) : Finset (List Bool) := (range (N + 1)).biUnion fun i => (univ : Finset (Fin i → Bool)).image List.ofFn

theorem mem_Bl {N : ℕ} {bs : List Bool} : bs ∈ Bl N ↔ bs.length ≤ N := by
  unfold Bl
  simp only [mem_biUnion, mem_range, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, h, v, rfl⟩; simp; omega
  · intro h; exact ⟨bs.length, by omega, bs.get, List.ofFn_get bs⟩

theorem card_Bl (N : ℕ) : (Bl N).card ≤ 2 ^ (N + 1) := by
  refine card_biUnion_le.trans ((sum_le_sum fun i _ => card_image_le).trans ?_)
  simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have := Nat.geomSum_lt (m := 2) (n := N + 1) (s := range (N + 1)) le_rfl (fun k hk => mem_range.1 hk)
  exact this.le

theorem card_abs (D : ℕ) : (Icc (-(D : ℤ)) D).card = 2 * D + 1 := by rw [Int.card_Icc]; omega

variable {α : Type} {p q : Perm α}

theorem Wd_inj (u : List ℤ) : Function.Injective (Wd p q u) := by
  induction u with
  | nil => exact fun _ _ h => h
  | cons e u ih => exact fun a b h => (q ^ e).injective (p.injective (ih h))

/-- a word of signs -/
abbrev Ws (p q : Perm α) (bs : List Bool) (a : α) : α := Wd p q (bs.map sg) a

theorem Ws_rep (i : ℕ) (a : α) : Ws p q (List.replicate i true) a = ((p * q) ^ i) a := by
  rw [rr_word, Ws, List.map_replicate]; rfl

theorem sg_inj : Function.Injective sg := by intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- two rows can come near each other -/
def Near (p q : Perm α) (N D : ℕ) (z z' : α) : Prop := ∃ bs bs' : List Bool, bs.length ≤ N ∧ bs'.length ≤ N ∧ ∃ d : ℤ, |d| ≤ D ∧ (q ^ d) (Ws p q bs z) = Ws p q bs' z'

theorem Near.symm {N D : ℕ} {z z' : α} (h : Near p q N D z z') : Near p q N D z' z := by
  obtain ⟨bs, bs', h1, h2, d, h3, h4⟩ := h
  exact ⟨bs', bs, h2, h1, -d, by rwa [abs_neg], by rw [zpow_neg, Perm.inv_eq_iff_eq, h4]⟩

variable [Fintype α] [DecidableEq α] {K : ℕ}

theorem near_card (N D : ℕ) (z : α) : {z' | Near p q N D z z'}.ncard ≤ 2 ^ (N + 1) * 2 ^ (N + 1) * (2 * D + 1) := by
  refine (card_rel (B := ((Bl N ×ˢ Bl N ×ˢ Icc (-(D : ℤ)) D : Finset _) : Set (List Bool × List Bool × ℤ))) (Set.toFinite _)
    (fun z' x => (q ^ x.2.2) (Ws p q x.1 z) = Ws p q x.2.1 z') ?_ ?_).trans ?_
  · rintro z' ⟨bs, bs', h1, h2, d, h3, h4⟩
    refine ⟨(bs, bs', d), ?_, h4⟩
    rw [mem_coe, mem_product, mem_product, mem_Icc]; exact ⟨mem_Bl.2 h1, mem_Bl.2 h2, abs_le.1 h3⟩
  · rintro z' z'' x - - h1 h2
    exact Wd_inj _ (h1.symm.trans h2)
  · rw [Set.ncard_coe_finset, card_product, card_product, card_abs, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (card_Bl N) (card_Bl N))

/-- the letters near `z` are nice -/
def Good (p q : Perm α) (Nice : α → Prop) (l : ℕ) (z : α) : Prop := ∀ bs : List Bool, bs.length ≤ l → Nice (Ws p q bs z)

theorem good_card (Nice : α → Prop) (l : ℕ) : {z | ¬ Good p q Nice l z}.ncard ≤ 2 ^ (l + 1) * {z | ¬ Nice z}.ncard := by
  classical
  refine (card_rel (B := (((Bl l : Finset _) : Set (List Bool)) ×ˢ {z | ¬ Nice z})) ((Set.toFinite _).prod (Set.toFinite _))
    (fun z x => x.2 = Ws p q x.1 z) ?_ ?_).trans ?_
  · intro z hz
    unfold Good at hz
    simp only [Set.mem_ofPred_eq, not_forall] at hz
    obtain ⟨bs, h1, h2⟩ := hz
    exact ⟨(bs, Ws p q bs z), ⟨mem_Bl.2 h1, h2⟩, rfl⟩
  · rintro z z' x - - h1 h2
    exact Wd_inj _ (h1.symm.trans h2)
  · rw [Set.ncard_prod, Set.ncard_coe_finset]; exact Nat.mul_le_mul_right _ (card_Bl l)

/-! ### The value of rows in the background -/

theorem val_ge (hq : Tr q) (N₀ m : ℕ) (ω : α → Fin K) (O : Finset α) (hO : (O : Set α) = Oc p q N₀ ω) (T : Finset α)
    (hd : ∀ c ∈ T, c ∉ O) (hs : ∀ c ∈ T, ∀ c' ∈ T, ∀ d : ℤ, |d| ≤ (3 * m : ℕ) → (q ^ d) c = c' → c = c') :
    (val q O : ℚ) + 3 * ∑ c ∈ T, Fw p q N₀ m ω c ≤ val q (O ∪ T) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert c T hc ih =>
    have ih := ih (fun c' h => hd c' (mem_insert_of_mem h)) fun a h b h' => hs a (mem_insert_of_mem h) b (mem_insert_of_mem h')
    rw [sum_insert hc, union_insert]
    have hc' : c ∉ O ∪ T := by
      rw [mem_union]; rintro (h | h)
      exacts [hd c (mem_insert_self _ _) h, hc h]
    -- no other new point is near
    have far : ∀ s : Perm α, (s = q ∨ s = q⁻¹) → 1 ≤ up s (Oc p q N₀ ω) c → up s (Oc p q N₀ ω) c ≤ 3 * m → up s ((O ∪ T : Finset α) : Set α) c = up s (Oc p q N₀ ω) c := by
      intro s hs' h1 h2
      have h3 : (s ^ up s (Oc p q N₀ ω) c) c ∈ Oc p q N₀ ω := by
        have hne : {u | 1 ≤ u ∧ (s ^ u) c ∈ Oc p q N₀ ω}.Nonempty := by
          by_contra h
          rw [Set.not_nonempty_iff_eq_empty] at h
          unfold up at h1; rw [h] at h1; simp at h1
        exact (Nat.sInf_mem hne).2
      refine up_eq h1 (by rw [coe_union, hO]; exact .inl h3) fun v h4 h5 h6 => ?_
      rw [coe_union, hO] at h6
      rcases h6 with h6 | h6
      · exact up_min h4 h5 h6
      · have h6 : (s ^ v) c ∈ T := h6
        have : c = (s ^ v) c := by
          rcases hs' with rfl | rfl
          · exact hs c (mem_insert_self _ _) _ (mem_insert_of_mem h6) v (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega)) (by simp)
          · exact hs c (mem_insert_self _ _) _ (mem_insert_of_mem h6) (-v) (by rw [abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast (by omega)) (by simp)
        exact hc (this ▸ h6)
    rcases (O ∪ T).eq_empty_or_nonempty with h0 | h0
    · -- the first point
      rw [h0]
      rw [union_eq_empty] at h0
      obtain ⟨rfl, rfl⟩ := h0
      have hO' : ∀ s : Perm α, up s (Oc p q N₀ ω) c = 0 := by
        intro s
        rw [← hO]; unfold up; simp
      have e1 : Fw p q N₀ m ω c = -1 := by unfold Fw; rw [hO', hO']; simp
      have e2 : (-1 : ℤ) ≤ val q (insert c (∅ : Finset α)) := by unfold val; rw [insert_empty_eq, sum_singleton]; exact ee_ge _
      have e2 : (-1 : ℚ) ≤ val q (insert c (∅ : Finset α)) := by exact_mod_cast e2
      have e3 : val q (∅ : Finset α) = 0 := rfl
      rw [e1, e3, sum_empty]; push_cast; linarith
    · rw [val_insert hq h0 hc']
      have : Fw p q N₀ m ω c ≤ gn (up q⁻¹ ((O ∪ T : Finset α) : Set α) c) (up q ((O ∪ T : Finset α) : Set α) c) := by
        unfold Fw
        split_ifs with h
        · rw [far _ (.inr rfl) h.1.1 h.1.2, far _ (.inl rfl) h.2.1 h.2.2]
        · exact_mod_cast gn_ge _ _
      rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat]; linarith

theorem pb_length (N₀ m : ℕ) (ω : α → Fin K) (N : ℕ) (z : α) : (pb p q N₀ m ω N z).length = N := by
  induction N generalizing z with
  | zero => rfl
  | succ N ih => simp [pb, ih]

theorem Gs_run (N₀ m : ℕ) (ω : α → Fin K) (N : ℕ) (z : α) :
    ((run p q z (pb p q N₀ m ω N z)).map (Fw p q N₀ m ω)).sum = Fw p q N₀ m ω z + Gs p q N₀ m ω N z := by
  induction N generalizing z with
  | zero => simp [run, pb, Gs]
  | succ N ih => rw [pb, run, List.map_cons, List.sum_cons, ih, Gs]

theorem Gs_le (N₀ m : ℕ) (ω : α → Fin K) (N : ℕ) (z : α) : Gs p q N₀ m ω N z ≤ N := by
  induction N generalizing z with
  | zero => simp [Gs]
  | succ N ih =>
    rw [Gs]; push_cast
    linarith [ih (ch p q z (bt p q N₀ m ω z)), Fw_le (p := p) (q := q) N₀ m ω (ch p q z (bt p q N₀ m ω z))]

theorem Gs_rl (N₀ m : ℕ) (ω : α → Fin K) (N : ℕ) (z : α) :
    Gs p q N₀ m ω N z - 2 ≤ (((run p q z (pb p q N₀ m ω N z)).take N).map (Fw p q N₀ m ω)).sum := by
  have h1 := Gs_run (p := p) (q := q) N₀ m ω N z
  have h2 : (run p q z (pb p q N₀ m ω N z)).length = N + 1 := by rw [run_length, pb_length]
  rw [← List.take_append_drop N (run p q z (pb p q N₀ m ω N z)), List.map_append, List.sum_append] at h1
  obtain ⟨y, hy⟩ : ∃ y, (run p q z (pb p q N₀ m ω N z)).drop N = [y] := List.length_eq_one_iff.1 (by rw [List.length_drop, h2]; omega)
  rw [hy] at h1
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
  linarith [Fw_le (p := p) (q := q) N₀ m ω y, Fw_ge (p := p) (q := q) N₀ m ω z]

/-! ### The rows for one background -/

section
variable (p q : Perm α) (Nice : α → Prop) (N N₀ m : ℕ) (ω : α → Fin K) (I : Finset α)

/-- a row of the background that comes near another one -/
def Cf1 (a : α) : Prop := ∃ i ≤ N₀, ∃ j ≤ N₀, ∃ d : ℤ, |d| ≤ (12 : ℕ) ∧ ∃ a', a' ≠ a ∧ (ω a').val = 0 ∧ (q ^ d) (((p * q) ^ i) a) = ((p * q) ^ j) a'
def Ret (a : α) : Prop := (ω a).val = 0 ∧ Good p q Nice (N + N₀) a ∧ ¬ Cf1 p q N₀ ω a
/-- a way from `z` comes near a row of the background -/
def Cf2 (z : α) : Prop := ∃ bs : List Bool, bs.length ≤ N ∧ ∃ d : ℤ, |d| ≤ (12 : ℕ) ∧ (q ^ d) (Ws p q bs z) ∈ Oc p q (N₀ + 1) ω
def Tst (z : α) : Prop := z ∈ I ∧ Good p q Nice (N + N₀) z ∧ ¬ Cf2 p q N N₀ ω z

abbrev Ix : Type := {a // Ret p q Nice N N₀ ω a} ⊕ {z // Tst p q Nice N N₀ ω I z}
def zz : Ix p q Nice N N₀ ω I → α := Sum.elim Subtype.val Subtype.val
noncomputable def bb : Ix p q Nice N N₀ ω I → List Bool := Sum.elim (fun _ => List.replicate N₀ true) fun z => pb p q N₀ m ω N z.1
end

variable {Nice : α → Prop} {N N₀ m L : ℕ} {ω : α → Fin K} {I : Finset α}

theorem run_ws {z : α} {bs : List Bool} {t : ℕ} {y : α} (h : (run p q z bs)[t]? = some y) : t ≤ bs.length ∧ y = Ws p q (bs.take t) z := run_get z bs h

theorem oc_iff {M : ℕ} {y : α} : y ∈ Oc p q M ω ↔ ∃ i < M, ∃ a, (ω a).val = 0 ∧ y = ((p * q) ^ i) a := by
  constructor
  · rintro ⟨x, ⟨i, hi, h⟩, h'⟩; exact ⟨i, hi, x, h', h.symm⟩
  · rintro ⟨i, hi, x, h', h⟩; exact ⟨x, ⟨i, hi, h.symm⟩, h'⟩

/-- the same row: a letter is near itself only -/
theorem self_far {z : α} (H : Fr p q L z) {bs : List Bool} (hL : bs.length + 1 ≤ L) {s t : ℕ} (hs : s ≤ bs.length) (ht : t ≤ bs.length) {d : ℤ}
    (hd : |d| ≤ L) (h : (q ^ d) (Ws p q (bs.take s) z) = Ws p q (bs.take t) z) : s = t := by
  have h1 : ∀ cs : List Bool, ∀ e ∈ cs.map sg, |e| ≤ (L : ℤ) := by
    intro cs e he
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 he
    rw [sg_abs]; omega
  have h2 := congrArg List.length (H d 0 ((bs.take s).map sg) ((bs.take t).map sg) hd (by simp) (by simp; omega) (by simp; omega) (h1 _) (h1 _) (by rw [zpow_zero, Perm.one_apply]; exact h)).2
  simp at h2; omega

theorem rows_fam (hN : ∀ a, Nice a → Fr p q L a) (hL : N + N₀ + 3 * m + 13 ≤ L) (hI : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ Near p q N (3 * m + 12) a b) :
    Fam p q (zz p q Nice N N₀ ω I) (bb p q Nice N N₀ m ω I) (N + N₀) L ∧
      ∀ i, ∀ y ∈ run p q (zz p q Nice N N₀ ω I i) (bb p q Nice N N₀ m ω I i), Nice y := by
  have nice : ∀ i, ∀ y ∈ run p q (zz p q Nice N N₀ ω I i) (bb p q Nice N N₀ m ω I i), Nice y := by
    intro i y hy
    obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hy
    obtain ⟨h1, rfl⟩ := run_ws ht
    rcases i with ⟨a, ha⟩ | ⟨z, hz⟩
    · exact ha.2.1 _ (by simp [bb])
    · exact hz.2.1 _ (by simp [bb, pb_length])
  have hd12 : ∀ d : ℤ, |d| ≤ 12 → |d| ≤ ((12 : ℕ) : ℤ) := fun d h => by exact_mod_cast h
  -- a row of the background and a row that chooses its way
  have cross : ∀ (a : {a // Ret p q Nice N N₀ ω a}) (z : {z // Tst p q Nice N N₀ ω I z}) (s t : ℕ), s ≤ N₀ → ∀ d : ℤ, |d| ≤ 12 →
      (q ^ d) (Ws p q ((pb p q N₀ m ω N z.1).take t) z.1) = ((p * q) ^ s) a.1 → False := by
    intro a z s t hs d hd h
    exact z.2.2.2 ⟨_, by simp [pb_length], d, hd12 d hd, oc_iff.2 ⟨s, by omega, a.1, a.2.1, h⟩⟩
  have rep : ∀ (a : α) (s : ℕ), s ≤ N₀ → Ws p q ((List.replicate N₀ true).take s) a = ((p * q) ^ s) a := by
    intro a s hs; rw [List.take_replicate, min_eq_left hs, Ws_rep]
  refine ⟨⟨fun i => ?_, fun i y hy => hN y (nice i y hy), ?_⟩, nice⟩
  · rcases i with a | z <;> simp [bb, pb_length]
  · intro i j s t y y' h h' d hd e
    obtain ⟨h1, rfl⟩ := run_ws h
    obtain ⟨h2, rfl⟩ := run_ws h'
    rcases i with a | z <;> rcases j with a' | z' <;> simp only [zz, bb, Sum.elim_inl, Sum.elim_inr, List.length_replicate, pb_length] at h1 h2 e
    · by_cases haa : a = a'
      · subst haa
        have := self_far (hN _ (a.2.2.1 [] (by simp))) (bs := List.replicate N₀ true) (by simp; omega) (by simpa using h1) (by simpa using h2)
          (hd.trans (by omega)) e
        exact ⟨rfl, this⟩
      · rw [rep _ _ h1, rep _ _ h2] at e
        exact absurd ⟨s, h1, t, h2, d, hd12 d hd, a'.1, fun h => haa (Subtype.ext h.symm), a'.2.1, e⟩ a.2.2.2
    · rw [rep _ _ h1] at e
      exact (cross a z' s t h1 (-d) (by rwa [abs_neg]) (by rw [zpow_neg, Perm.inv_eq_iff_eq, e])).elim
    · rw [rep _ _ h2] at e
      exact (cross a' z t s h2 d hd e).elim
    · by_cases hzz : z = z'
      · subst hzz
        have := self_far (hN _ (z.2.2.1 [] (by simp))) (bs := pb p q N₀ m ω N z.1) (by rw [pb_length]; omega) (by rwa [pb_length]) (by rwa [pb_length])
          (hd.trans (by omega)) e
        exact ⟨rfl, this⟩
      · exact absurd ⟨_, _, by simp [pb_length], by simp [pb_length], d, hd.trans (by push_cast; omega), e⟩
          (hI z.1 z.2.1 z'.1 z'.2.1 fun h => hzz (Subtype.ext h))

open Classical in
theorem rows_val (hq : Tr q) (hN : ∀ a, Nice a → Fr p q L a) (hL : N + N₀ + 3 * m + 13 ≤ L)
    (hI : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ Near p q N (3 * m + 12) a b) :
    (val q (univ.filter fun c => c ∈ Oc p q N₀ ω) : ℚ) + 3 * ∑ z ∈ univ.filter (Tst p q Nice N N₀ ω I), (Gs p q N₀ m ω N z - 2)
      - 3 * (N₀ * (univ.filter fun a => (ω a).val = 0 ∧ ¬ Ret p q Nice N N₀ ω a).card) ≤
    val q (univ.biUnion fun i => (rl p q (zz p q Nice N N₀ ω I) (bb p q Nice N N₀ m ω I) i).toFinset) := by
  obtain ⟨H, nice⟩ := rows_fam (ω := ω) hN hL hI
  set O : Finset α := univ.filter fun c => c ∈ Oc p q N₀ ω with hO
  set Sa := univ.biUnion fun i => (rl p q (zz p q Nice N N₀ ω I) (bb p q Nice N N₀ m ω I) i).toFinset with hSa
  let lt : α → List α := fun z => (run p q z (pb p q N₀ m ω N z)).take N
  set T := (univ.filter (Tst p q Nice N N₀ ω I)).biUnion fun z => (lt z).toFinset with hT
  have mO : ∀ c, c ∈ O ↔ c ∈ Oc p q N₀ ω := fun c => by simp [hO]
  have mlt : ∀ z c, c ∈ lt z → ∃ t < N, c = Ws p q ((pb p q N₀ m ω N z).take t) z := by
    intro z c hc
    obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hc
    simp only [lt, List.getElem?_take] at ht
    split_ifs at ht with h
    exact ⟨t, h, (run_ws ht).2⟩
  have mT : ∀ c ∈ T, ∃ z, Tst p q Nice N N₀ ω I z ∧ ∃ t < N, c = Ws p q ((pb p q N₀ m ω N z).take t) z := by
    intro c hc
    obtain ⟨z, hz, h⟩ := mem_biUnion.1 hc
    exact ⟨z, (mem_filter.1 hz).2, mlt z c (List.mem_toFinset.1 h)⟩
  have near : ∀ z z', Tst p q Nice N N₀ ω I z → Tst p q Nice N N₀ ω I z' → ∀ t t', ∀ d : ℤ, |d| ≤ (3 * m : ℕ) →
      (q ^ d) (Ws p q ((pb p q N₀ m ω N z).take t) z) = Ws p q ((pb p q N₀ m ω N z').take t') z' → z = z' := by
    intro z z' hz hz' t t' d hd h
    by_contra hne
    exact hI z hz.1 z' hz'.1 hne ⟨_, _, by simp [pb_length], by simp [pb_length], d, hd.trans (by push_cast; omega), h⟩
  have h1 := val_ge (p := p) hq N₀ m ω O (by ext c; simp [hO]) T (fun c hc h => by
      obtain ⟨z, hz, t, ht, rfl⟩ := mT c hc
      obtain ⟨i, hi, a, h2, h3⟩ := oc_iff.1 ((mO _).1 h)
      exact hz.2.2 ⟨(pb p q N₀ m ω N z).take t, by simp [pb_length], 0, by simp, by rw [zpow_zero]; exact oc_iff.2 ⟨i, by omega, a, h2, h3⟩⟩) (by
      intro c hc c' hc' d hd h
      obtain ⟨z, hz, t, ht, rfl⟩ := mT c hc
      obtain ⟨z', hz', t', ht', rfl⟩ := mT c' hc'
      obtain rfl := near z z' hz hz' t t' d hd h
      rw [self_far (hN _ (hz.2.1 [] (by simp))) (by rw [pb_length]; omega) (by rw [pb_length]; omega) (by rw [pb_length]; omega)
        (hd.trans (by omega)) h])
  -- the gains
  have h2 : ∑ z ∈ univ.filter (Tst p q Nice N N₀ ω I), (Gs p q N₀ m ω N z - 2) ≤ ∑ c ∈ T, Fw p q N₀ m ω c := by
    rw [hT, sum_biUnion]
    · refine sum_le_sum fun z hz => ?_
      have hz := (mem_filter.1 hz).2
      have fz : Fr p q L z := hN _ (hz.2.1 [] (by simp))
      have hnd : (lt z).Nodup := by
        have : (run p q z (pb p q N₀ m ω N z)).Nodup := by
          rw [List.nodup_iff_getElem?_ne_getElem?]
          intro s t hst ht e
          have a1 := List.getElem?_eq_getElem (hst.trans ht)
          have a2 := run_ws a1
          have a3 := run_ws (e ▸ a1)
          exact hst.ne (self_far fz (by rw [pb_length]; omega) a2.1 a3.1 (d := 0) (by simp) (by
            rw [zpow_zero, Perm.one_apply, ← a2.2, ← a3.2]))
        exact this.sublist (List.take_sublist _ _)
      rw [List.sum_toFinset _ hnd]
      exact Gs_rl N₀ m ω N z
    · intro z hz z' hz' hne
      show Disjoint (lt z).toFinset (lt z').toFinset
      rw [disjoint_left]
      intro c hc hc'
      obtain ⟨t, -, h2⟩ := mlt z c (List.mem_toFinset.1 hc)
      obtain ⟨t', -, h3⟩ := mlt z' c (List.mem_toFinset.1 hc')
      exact hne (near z z' (mem_filter.1 (mem_coe.1 hz)).2 (mem_filter.1 (mem_coe.1 hz')).2 t t' 0 (by simp) (by rw [zpow_zero, Perm.one_apply, ← h2, ← h3]))
  -- the letters of the rows
  have mSa : ∀ c, c ∈ Sa ↔ (∃ a, Ret p q Nice N N₀ ω a ∧ ∃ i < N₀, c = ((p * q) ^ i) a) ∨ c ∈ T := by
    intro c
    simp only [hSa, mem_biUnion, mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨a | z, h⟩
      · obtain ⟨t, h3, h4⟩ := rl_get.1 h
        have h3 : t < N₀ := by simpa [bb] using h3
        refine .inl ⟨a.1, a.2, t, h3, ?_⟩
        rw [(run_ws h4).2]; simp only [bb, zz, Sum.elim_inl]; rw [List.take_replicate, min_eq_left h3.le, Ws_rep]
      · refine .inr (mem_biUnion.2 ⟨z.1, mem_filter.2 ⟨mem_univ _, z.2⟩, List.mem_toFinset.2 ?_⟩)
        rw [rl, con_run] at h
        simpa [bb, zz, pb_length, lt] using h
    · rintro (⟨a, ha, t, ht, rfl⟩ | h)
      · refine ⟨.inl ⟨a, ha⟩, rl_get.2 ⟨t, by simpa [bb] using ht, ?_⟩⟩
        rw [run_get' _ _ (by simp [bb]; omega)]
        simp only [bb, zz, Sum.elim_inl]; rw [List.take_replicate, min_eq_left ht.le]; exact congrArg some (Ws_rep t a)
      · obtain ⟨z, hz, h⟩ := mem_biUnion.1 h
        refine ⟨.inr ⟨z, (mem_filter.1 hz).2⟩, ?_⟩
        rw [rl, con_run]
        have := List.mem_toFinset.1 h
        simpa [bb, zz, pb_length, lt] using this
  have h3 : O ∪ T = Sa ∪ (O \ Sa) := by
    ext c
    rw [mem_union, mem_union, mem_sdiff]
    constructor
    · rintro (h | h)
      · by_cases h4 : c ∈ Sa
        exacts [.inl h4, .inr ⟨h, h4⟩]
      · exact .inl ((mSa c).2 (.inr h))
    · rintro (h | h)
      · rcases (mSa c).1 h with ⟨a, ha, i, hi, rfl⟩ | h
        · exact .inl ((mO _).2 (oc_iff.2 ⟨i, hi, a, ha.1, rfl⟩))
        · exact .inr h
      · exact .inl h.1
  have h4 := val_sub hq (S := Sa) (O \ Sa) disjoint_sdiff
  rw [← h3] at h4
  have h5 : (O \ Sa).card ≤ (univ.filter fun a => (ω a).val = 0 ∧ ¬ Ret p q Nice N N₀ ω a).card * N₀ := by
    refine (card_le_card (t := (univ.filter fun a => (ω a).val = 0 ∧ ¬ Ret p q Nice N N₀ ω a).biUnion fun a =>
      (range N₀).image fun i => ((p * q) ^ i) a) ?_).trans (card_biUnion_le_card_mul _ _ _ fun a _ => card_image_le.trans (by rw [card_range]))
    intro c hc
    obtain ⟨h5, h6⟩ := mem_sdiff.1 hc
    obtain ⟨i, hi, a, h7, h8⟩ := oc_iff.1 ((mO c).1 h5)
    exact mem_biUnion.2 ⟨a, mem_filter.2 ⟨mem_univ _, h7, fun h => h6 ((mSa c).2 (.inl ⟨a, h, i, hi, h8⟩))⟩, mem_image.2 ⟨i, mem_range.2 hi, h8.symm⟩⟩
  have h4 : (val q (O ∪ T) : ℚ) ≤ val q Sa + 3 * (O \ Sa).card := by exact_mod_cast h4
  have h5 : ((O \ Sa).card : ℚ) ≤ (univ.filter fun a => (ω a).val = 0 ∧ ¬ Ret p q Nice N N₀ ω a).card * N₀ := by exact_mod_cast h5
  linarith

end Pancake.FT.Scat
