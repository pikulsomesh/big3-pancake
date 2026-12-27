import PancakeBounds.ScatterTurn
import PancakeBounds.ScatterLayout
import PancakeBounds.ScatterNear
import PancakeBounds.LayoutRestart

/-!
# Far rows with a value

`core`: a family of rows on free letters that are far apart leads from `P` to the sorted stack with `4 n / 3` flips, less a third of the value of the
gaps, and three for a row.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Pancake.FT.Scat
open Pancake.Rows Pancake.FT.Game Pancake.FT.Lay Pancake.FT.Restart Finset Equiv

/-- `p` moves a pancake to the next one below it in `P` -/
def Suc {α : Type} (P : Stack α) (p : Perm α) : Prop := ∀ a b, Below P a b → p a = b

/-- the letters of the rows that get a neighbour -/
def rl {α : Type} (p q : Perm α) {ι : Type} (z : ι → α) (bs : ι → List Bool) (i : ι) : List α := (con p q (z i) (bs i)).map Prod.snd

section
variable {n : ℕ} {p : Perm (Fin n)} {ι : Type} [Fintype ι] {z : ι → Fin n} {bs : ι → List Bool} {B ℓ : ℕ}

theorem rl_get {α : Type} {p q : Perm α} {ι : Type} {z : ι → α} {bs : ι → List Bool} {i : ι} {y : α} :
    y ∈ rl p q z bs i ↔ ∃ t < (bs i).length, (run p q (z i) (bs i))[t]? = some y := by
  unfold rl
  rw [con_run, List.mem_iff_getElem?]
  constructor
  · rintro ⟨t, h⟩
    rw [List.getElem?_take] at h
    split_ifs at h with h1
    exact ⟨t, h1, h⟩
  · rintro ⟨t, h1, h2⟩
    exact ⟨t, by rw [List.getElem?_take, ite_eq_left h1, h2]⟩

theorem Fam.run_nodup {α : Type} {p q : Perm α} {ι : Type} {z : ι → α} {bs : ι → List Bool} (H : Fam p q z bs B ℓ) (i : ι) : (run p q (z i) (bs i)).Nodup := by
  rw [List.nodup_iff_getElem?_ne_getElem?]
  intro s t hst ht e
  have h1 := List.getElem?_eq_getElem (hst.trans ht)
  exact hst.ne (H.sep i i s t _ _ h1 (e ▸ h1) 0 (by simp) (by simp)).2

/-- the rows are rows in the sense of the schedule -/
theorem Fam.rs {P : Stack (Fin n)} (H : Fam p (finRotate n) z bs B ℓ) (hP : Full P) (hpos : ∀ x ∈ P, x.2 = true) (hp : Suc P p)
    (hlow : ∀ i, ∀ y ∈ run p (finRotate n) (z i) (bs i), ∃ a, Below P a y) : RS (links P) (rws p (finRotate n) z bs) (B + 1) := by
  have cv : ∀ y y', cut (vis p y) = cut (vis p y') → y = y' := fun y y' h => (dl_inj h).2
  refine ⟨⟨P, hP, fun _ h => h⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j v hv v' hv' h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
    obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hv'
    obtain rfl := cv _ _ h
    obtain ⟨s, hs⟩ := List.mem_iff_getElem?.1 hy
    obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hy'
    exact (H.sep i j s t _ _ hs ht 0 (by simp) (by simp)).1
  · intro i
    rw [rws, List.map_map]
    exact (H.run_nodup i).map fun y y' h => cv y y' h
  · intro i v hv
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
    obtain ⟨a, ha⟩ := hlow i y hy
    rw [cut_vis, show p⁻¹ y = a by rw [Perm.inv_eq_iff_eq, hp _ _ ha]]
    exact (dl_below hpos).2 ha
  · intro i h
    have := congrArg List.length h
    simp [run_length] at this
  · intro i
    rw [rws, List.length_map, run_length]; have := H.size i; omega

end

/-- **Far rows with a value.** -/
theorem core (B : ℕ) (ε : ℚ) (hε : 0 < ε) : ∃ (ℓ : ℕ) (C : ℚ), 0 ≤ C ∧ ∀ (n : ℕ) (P : Stack (Fin n)) (p : Perm (Fin n)) (ι : Type) [Fintype ι]
    (z : ι → Fin n) (bs : ι → List Bool), Full P → (∀ x ∈ P, x.2 = true) → Suc P p → Fam p (finRotate n) z bs B ℓ →
    (∀ i, ∀ y ∈ run p (finRotate n) (z i) (bs i), (∃ a, Below P a y) ∧ 3 ≤ y.val ∧ y.val + 3 < n) →
    ∃ (k : ℕ) (R : Stack (Fin n)), Turned ∅ (sorted n) R ∧ SReach k P R ∧
      (k : ℚ) ≤ 4 / 3 * n - val (finRotate n) (univ.biUnion fun i => (rl p (finRotate n) z bs i).toFinset) / 3 + 3 * Fintype.card ι + ε * n + C := by
  classical
  obtain ⟨c₀, hc₀, near⟩ := near
  obtain ⟨ε₁, hε₁, near⟩ := near (B + 1) (ε / 4) (by linarith)
  set ε₂ : ℚ := min ε₁ (ε / (4 * (3 * B + 3))) with hε₂
  have hε₂0 : 0 < ε₂ := lt_min hε₁ (by positivity)
  obtain ⟨m, R₀, fine⟩ := exists_fine (B + 1) ε₂ hε₂0
  obtain ⟨C₁, hC₁, near⟩ := near m
  obtain ⟨C₂, hC₂, lay⟩ := glue_layout (ε / 4) (by linarith)
  obtain ⟨C₃, mix⟩ := mixed_two (ε / 4) (by linarith)
  refine ⟨B + R₀ + 5, C₁ + C₂ + max C₃ 0 + 2, by have := le_max_right C₃ 0; linarith, ?_⟩
  intro n P p ι _ z bs hP hpos hp H hlow
  set q := finRotate n with hq
  set rw' := rws p q z bs with hrw
  have O : RS (links P) rw' (B + 1) := H.rs hP hpos hp fun i y hy => (hlow i y hy).1
  have hG : ∀ l ∈ links P, ∃ a, l = dl a (p a) := fun l hl => by
    obtain ⟨a, b, h1, h2⟩ := dir_links hpos hl
    exact ⟨a, by rw [h1, hp a b h2]⟩
  have hcd : ∀ i, ∀ l ∈ contacts (rw' i), ∃ x ∈ con p q (z i) (bs i), l = dl x.1 x.2 := fun i l hl => by
    rw [hrw, rws, contacts_run, List.mem_map] at hl
    obtain ⟨x, h1, h2⟩ := hl; exact ⟨x, h1, h2.symm⟩
  have hD : ∀ W, Dir (Y (links P) rw' W) := fun W => Y_dir (fun l hl => by obtain ⟨a, h⟩ := hG l hl; exact ⟨a, _, h⟩)
    (fun i l hl => by obtain ⟨x, -, h⟩ := hcd i l hl; exact ⟨_, _, h⟩) W
  obtain ⟨X, f, good, hg, hcount⟩ := fine (Fin n) ι P (links P) rw' hP subset_rfl O hD fun W X i hi hL =>
    H.legal hG O hD (by omega) W X i hi hL
  rw [Fintype.card_fin] at hcount
  have hM := Matching.of_real O.real
  -- the stack after the rows
  set A : Links (Fin n) := {l | ∃ i ∈ good, l ∈ cuts (rw' i)} with hA
  set E' : Links (Fin n) := {l | ∃ i ∈ good, l ∈ contacts (rw' i)} with hE'
  set Bd : Links (Fin n) := {l | ∃ i ∈ goodᶜ, l ∈ (rw' i).map cut} with hBd
  set G₁ : Links (Fin n) := links P \ ((links P ∩ X) ∪ Bd) with hG₁
  have hAP : A ⊆ links P := by rintro _ ⟨i, -, v, hv, rfl⟩; exact O.sub i v hv
  have hAG : A ⊆ G₁ := by
    rintro l h
    refine ⟨hAP h, ?_⟩
    obtain ⟨i, hi, v, hv, rfl⟩ := h
    rintro (h1 | ⟨j, hj, hl⟩)
    · exact (hg.cut i hi).1 _ (cut_mem hv) h1.2
    · obtain ⟨v', hv', h1⟩ := List.mem_map.1 hl
      obtain rfl := O.once i j v hv v' hv' h1.symm
      exact hj hi
  have hcl : Classes G₁ (cls rw' f good) := by
    refine O.classes hg (fun l h => h.1) (fun l h hX => h.2 (.inl ⟨h.1, hX⟩)) ?_ ?_
    · rintro i hi l ⟨v, hv, rfl⟩ h; exact h.2 (.inr ⟨i, hi, List.mem_map_of_mem hv⟩)
    · intro i hi l hl; exact hAG ⟨i, hi, hl⟩
  obtain ⟨T₀, hT₀, hT₀'⟩ := classes_realize hcl O.cls_once ⟨P, hP, fun l h => h.1⟩
  rw [performAll_eq (hM.mono fun l h => h.1) _ (by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := mem_cls.1 hr
    intro l hl; exact hAG ⟨i, hi, hl⟩) (by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := mem_cls.1 hr
    exact O.nd i)] at hT₀'
  obtain ⟨T, hT, hTpos, hTT⟩ := turn_down hT₀
  have hFT : G₁ \ A ⊆ links T := by
    rintro l ⟨h1, h2⟩
    have h3 := hT₀' (.inl ⟨h1, fun r hr hl => by obtain ⟨i, hi, rfl⟩ := mem_cls.1 hr; exact h2 ⟨i, hi, hl⟩⟩)
    obtain ⟨a, rfl⟩ := hG l h1.1; exact hTT _ _ h3
  have hET : E' ⊆ links T := by
    rintro l ⟨i, hi, hl⟩
    have h3 := hT₀' (.inr ⟨_, mem_cls.2 ⟨i, hi, rfl⟩, hl⟩)
    obtain ⟨x, -, rfl⟩ := hcd i l hl; exact hTT _ _ h3
  obtain ⟨k₁, r1, r2⟩ := near (Fin n) ι P T (links P) X rw' f good hP subset_rfl hT O hg (by
    rw [Fintype.card_fin]; exact hcount.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))) (fun l h1 h2 h3 => hFT ⟨⟨h1, by
      rintro (h4 | ⟨i, -, h4⟩)
      · exact h2 h4.2
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h4; exact h3 i ⟨v, hv, rfl⟩⟩, by rintro ⟨i, -, h4⟩; exact h3 i h4⟩)
    fun i hi l hl => hET ⟨i, hi, hl⟩
  rw [Fintype.card_fin] at r2
  -- the letters
  set Sa := univ.biUnion fun i => (rl p q z bs i).toFinset with hSa
  set Sg := (univ.filter fun i => i ∈ good).biUnion fun i => (rl p q z bs i).toFinset with hSg
  have mSa : ∀ y, y ∈ Sa ↔ ∃ i, y ∈ rl p q z bs i := fun y => by simp [hSa]
  have mSg : ∀ y, y ∈ Sg ↔ ∃ i ∈ good, y ∈ rl p q z bs i := fun y => by simp [hSg]
  have hsub : Sg ⊆ Sa := fun y hy => by obtain ⟨i, -, h⟩ := (mSg y).1 hy; exact (mSa y).2 ⟨i, h⟩
  have hlost : ((goodᶜ.ncard : ℕ) : ℚ) + (links P ∩ X).ncard ≤ ε / (4 * (3 * B + 3)) * n :=
    hcount.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  have cdiff : (Sa \ Sg).card ≤ goodᶜ.ncard * B := by
    have h1 : Sa \ Sg ⊆ (goodᶜ.toFinite.toFinset).biUnion fun i => (rl p q z bs i).toFinset := by
      intro y hy
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hy
      obtain ⟨i, h3⟩ := (mSa y).1 h1
      exact mem_biUnion.2 ⟨i, by simpa using fun h => h2 ((mSg y).2 ⟨i, h, h3⟩), List.mem_toFinset.2 h3⟩
    refine (card_le_card h1).trans ?_
    rw [Set.ncard_eq_toFinset_card goodᶜ]
    refine card_biUnion_le_card_mul _ _ _ fun i _ => (List.toFinset_card_le _).trans ?_
    rw [rl, List.length_map, con_length]; exact H.size i
  have cval : (val q Sa : ℚ) ≤ val q Sg + 3 * (Sa \ Sg).card := by
    have := val_sub (rot_tr (n := n)) (S := Sg) (Sa \ Sg) disjoint_sdiff
    rw [union_sdiff_of_subset hsub] at this
    exact_mod_cast this
  -- contacts and letters
  have uniq : ∀ i j, ∀ x ∈ con p q (z i) (bs i), ∀ x' ∈ con p q (z j) (bs j), x.2 = x'.2 → x = x' := by
    intro i j x hx x' hx' e
    obtain ⟨s, b, h1, h2, h3⟩ := con_get _ _ hx
    obtain ⟨t, b', h4, h5, h6⟩ := con_get _ _ hx'
    obtain ⟨rfl, rfl⟩ := H.sep i j s t _ _ h1 h4 0 (by simp) (by simpa using e)
    rw [h2] at h5
    exact Prod.ext (p.injective (Option.some.inj h5)) e
  have ccon : {l | ∃ i, l ∈ contacts (rw' i)}.ncard ≤ Sa.card := by
    rw [← Set.ncard_coe_finset]
    refine card_rel (Set.toFinite _) (fun l y => ∃ i, ∃ x ∈ con p q (z i) (bs i), l = dl x.1 x.2 ∧ y = x.2) ?_ ?_
    · rintro l ⟨i, hi⟩
      obtain ⟨x, hx, rfl⟩ := hcd i l hi
      exact ⟨x.2, (mSa _).2 ⟨i, List.mem_map_of_mem hx⟩, i, x, hx, rfl, rfl⟩
    · rintro l l' y - - ⟨i, x, hx, rfl, rfl⟩ ⟨j, x', hx', rfl, h⟩
      rw [uniq i j x hx x' hx' h]
  have hP0 : (links P \ links P).ncard = 0 := by rw [Set.sdiff_self]; exact Set.ncard_empty _
  rw [hP0] at r2
  have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg _
  have hεn : 0 ≤ ε * n := mul_nonneg hε.le hn0
  have ccon : (({l | ∃ i, l ∈ contacts (rw' i)}.ncard : ℕ) : ℚ) ≤ Sa.card := by exact_mod_cast ccon
  have csplit : (Sa.card : ℚ) = Sg.card + (Sa \ Sg).card := by
    have := card_sdiff_add_card_eq_card hsub
    rw [← this]; push_cast; ring
  have cdiff : ((Sa \ Sg).card : ℚ) ≤ goodᶜ.ncard * B := by exact_mod_cast cdiff
  have fin1 : (3 * (B : ℚ) + 3) * (goodᶜ.ncard + (links P ∩ X).ncard) ≤ ε / 4 * n := by
    have := mul_le_mul_of_nonneg_left hlost (show (0 : ℚ) ≤ 3 * B + 3 by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp
  have hB0 : (0 : ℚ) ≤ B := Nat.cast_nonneg _
  have hg0 : (0 : ℚ) ≤ goodᶜ.ncard := Nat.cast_nonneg _
  have hx0 : (0 : ℚ) ≤ (links P ∩ X).ncard := Nat.cast_nonneg _
  have hι0 : (0 : ℚ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have fin2 : 2 * ((Sa \ Sg).card : ℚ) + (goodᶜ.ncard * (B + 1) + (links P ∩ X).ncard) ≤ ε / 4 * n := by
    refine le_trans ?_ fin1
    nlinarith [mul_nonneg hB0 hx0, mul_nonneg hB0 hg0]
  have hC₃ := le_max_left C₃ 0
  have hC₃' := le_max_right C₃ 0
  rcases Sg.eq_empty_or_nonempty with h0 | hS
  · -- no row is left
    obtain ⟨k₂, R, r3, r4, r5⟩ := mix (Fin n) ∅ T (sorted n) hT (sorted_full n)
    refine ⟨k₁ + k₂, R, r3, r1.trans' r4, ?_⟩
    have e1 : val q Sg = 0 := by rw [h0]; rfl
    rw [e1] at cval
    have e2 : (Sg.card : ℚ) = 0 := by rw [h0]; rfl
    rw [e2] at csplit
    simp only [Set.compl_empty, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, Set.ncard_empty] at r5
    push_cast at *
    have : (0 : ℚ) ≤ goodᶜ.ncard * (B + 1) := by positivity
    linarith
  -- the pancake above a letter
  have hσ : ∀ y, ∃ b : Bool, y ∈ Sg → Below T ((q ^ sg b) y) y := by
    intro y
    by_cases hy : y ∈ Sg
    · obtain ⟨i, hi, h1⟩ := (mSg y).1 hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h1
      obtain ⟨t, b, -, -, h2⟩ := con_get _ _ hx
      refine ⟨b, fun _ => ?_⟩
      rw [← h2]
      refine (dl_below hTpos).1 (hET ⟨i, hi, ?_⟩)
      rw [hrw, rws, contacts_run]; exact List.mem_map_of_mem (f := fun x : Fin n × Fin n => dl x.1 x.2) hx
    · exact ⟨true, fun h => absurd h hy⟩
  choose σ hσ using hσ
  have pos : ∀ y ∈ Sg, ∃ (i : ι) (t : ℕ), (run p q (z i) (bs i))[t]? = some y := by
    intro y hy
    obtain ⟨i, -, h1⟩ := (mSg y).1 hy
    obtain ⟨t, -, h2⟩ := rl_get.1 h1
    exact ⟨i, t, h2⟩
  have free : ∀ y ∈ Sg, Fr p q (B + R₀ + 5) y := by
    intro y hy
    obtain ⟨i, t, h⟩ := pos y hy
    exact H.free i y (List.mem_of_getElem? h)
  have hGl : Glue T Sg σ := by
    refine ⟨hT, hTpos, fun r hr => ?_, fun r hr => ?_, hσ⟩
    · obtain ⟨i, t, h⟩ := pos r hr
      exact (hlow i r (List.mem_of_getElem? h)).2
    · by_contra hlt
      have h1 := up_spec (rot_tr (n := n)) (S := (Sg : Set (Fin n))) hS r
      set d := up (finRotate n) (Sg : Set (Fin n)) r with hd
      obtain ⟨i, s, h2⟩ := pos r hr
      obtain ⟨j, t, h3⟩ := pos _ h1.2
      have hd1 : |(d : ℤ)| ≤ 12 := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : d ≤ 12)
      obtain ⟨rfl, rfl⟩ := H.sep i j s t _ _ h2 h3 d hd1 (by simp [hq])
      rw [h2] at h3
      -- a letter does not come back to itself
      have h4 := Option.some.inj h3
      have h5 : |(d : ℤ)| ≤ ((B + R₀ + 5 : ℕ) : ℤ) := by
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : d ≤ B + R₀ + 5)
      have h6 := (free r hr (d : ℤ) 0 [] [] h5 (by push_cast; norm_num; positivity) (by simp) (by simp) (by simp) (by simp)
        (by simpa [Wd, hq] using h4.symm)).1
      have := h1.1; omega
  obtain ⟨k₂, R, r3, r4, r5⟩ := lay n T Sg σ hGl hS
  refine ⟨k₁ + k₂, R, r3, r1.trans' r4, ?_⟩
  -- the bad places are new links of `T`
  have cbad : {r | r ∈ Sg ∧ BadAt T r}.ncard + ((G₁ \ A) ∪ E').ncard ≤ n := by
    have h1 : {r | r ∈ Sg ∧ BadAt T r}.ncard ≤ (links T \ ((G₁ \ A) ∪ E')).ncard := by
      refine card_rel (Set.toFinite _) (fun r l => r ∈ Sg ∧ ∃ a b : Fin n, a.val + 2 = r.val ∧ b.val = r.val + 1 ∧ l = dl a b) ?_ ?_
      · rintro r ⟨hr, a, b, h1, h2, h3⟩
        refine ⟨dl a b, ⟨(dl_below hTpos).2 h3, ?_⟩, hr, a, b, h1, h2, rfl⟩
        obtain ⟨i, s, h4⟩ := pos r hr
        have hrn := (hlow i r (List.mem_of_getElem? h4)).2
        have hb : (q ^ (1 : ℤ)) r = b := Fin.ext (by rw [zpow_one, rot_val (by omega), h2])
        rintro (h5 | ⟨j, -, h5⟩)
        · obtain ⟨a', h6⟩ := hG _ h5.1.1
          obtain ⟨rfl, h6⟩ := dl_inj h6
          have ha : (q ^ (-2 : ℤ)) r = a := by
            have e : q (q a) = r := by
              have e1 : (q a).val = a.val + 1 := rot_val (by omega)
              exact Fin.ext (by rw [rot_val (by omega), e1]; omega)
            rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, Perm.inv_eq_iff_eq, zpow_natCast, pow_two, Perm.mul_apply, e]
          have := (free r hr 1 0 [] [-2] (by push_cast; norm_num; omega) (by push_cast; norm_num; positivity) (by simp) (by simp) (by simp) (by
            intro e he; rw [List.mem_singleton.1 he]; simp; omega) (by simp only [Wd]; rw [hb, ha, ← h6]; simp)).2
          simp at this
        · obtain ⟨x, hx, h6⟩ := hcd j _ h5
          obtain ⟨t, b', h7, -, -⟩ := con_get _ _ hx
          obtain ⟨-, h8⟩ := dl_inj h6
          rw [← h8] at h7
          obtain ⟨rfl, rfl⟩ := H.sep i j s t _ _ h4 h7 1 (by norm_num) hb
          rw [h4] at h7
          have := congrArg Fin.val (Option.some.inj h7); omega
      · rintro r r' l - - ⟨-, a, b, h1, h2, rfl⟩ ⟨-, a', b', h3, h4, h5⟩
        obtain ⟨rfl, rfl⟩ := dl_inj h5
        exact Fin.ext (by omega)
    have h2 := Set.ncard_sdiff_add_ncard_of_subset (show (G₁ \ A) ∪ E' ⊆ links T from Set.union_subset hFT hET) (Set.toFinite _)
    have h3 := links_card hT
    rw [Fintype.card_fin] at h3
    omega
  have cun : ((G₁ \ A) ∪ E').ncard = (G₁ \ A).ncard + E'.ncard := by
    refine Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _)
    rw [Set.disjoint_left]
    rintro l h1 ⟨i, -, h2⟩
    obtain ⟨x, hx, rfl⟩ := hcd i l h2
    obtain ⟨a, h3⟩ := hG _ h1.1.1
    obtain ⟨rfl, h3⟩ := dl_inj h3
    obtain ⟨t, b, h4, h5, -⟩ := con_get _ _ hx
    have := (H.sep i i t (t + 1) _ _ h4 h5 0 (by simp) (by simp [h3])).2
    omega
  have c1 := Set.ncard_sdiff_add_ncard_of_subset hAG (Set.toFinite _)
  have c2 : (links P).ncard ≤ G₁.ncard + ((links P ∩ X).ncard + goodᶜ.ncard * (B + 1)) := by
    have h1 := Set.ncard_le_ncard_sdiff_add_ncard (links P) ((links P ∩ X) ∪ Bd) (Set.toFinite _)
    rw [← hG₁] at h1
    have h2 := Set.ncard_union_le (links P ∩ X) Bd
    have h3 : Bd.ncard ≤ goodᶜ.ncard * (B + 1) := few_rows goodᶜ (fun i => (rw' i).map cut) fun i => by
      rw [List.length_map]; exact O.size i
    omega
  have c3 := links_low hP
  rw [Fintype.card_fin] at c3
  have c4 : A.ncard ≤ E'.ncard + good.ncard := O.contact_card good
  have c5 : good.ncard ≤ Fintype.card ι := by
    have := Set.ncard_le_ncard (Set.subset_univ good) (Set.toFinite _)
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card] at this
  have c6 : {r | r ∈ Sg ∧ BadAt T r}.ncard ≤ Fintype.card ι + 1 + ((links P ∩ X).ncard + goodᶜ.ncard * (B + 1)) := by omega
  have c6 : (({r | r ∈ Sg ∧ BadAt T r}.ncard : ℕ) : ℚ) ≤ Fintype.card ι + 1 + ((links P ∩ X).ncard + goodᶜ.ncard * (B + 1)) := by exact_mod_cast c6
  push_cast at *
  linarith

end Pancake.FT.Scat
