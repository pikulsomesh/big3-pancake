import PancakeBounds.LayoutThm
import PancakeBounds.LayoutWeight

/-!
# Restart with the value of a layout

`SiteLayout` is an open statement; it is not proved here. It says that every stack has sites whose gain is linear, where the stack that the
sites leave is valued with its own best layout, and not with a fixed weight for a pancake with a sign.

`restart_layout`: `SiteLayout` gives a constant below `4/3` for all stacks. No mixed bound is assumed: the one that is needed is `mixed_two`.
`restart_sites`: the same for `SiteGain (2/3)`.
-/

namespace Pancake.FT.Lay
open Pancake.Rows Pancake.FT.Game Pancake.FT.Restart Finset
variable {α : Type}

/-- `T` and `Q` are read as stacks `T'`, `Q'` of blocks. The block `b` is the piece `Y b`; a block outside `S` is a single pancake, which has no sign.
The signs of the pancakes of `Q` are free. -/
structure Read {β : Type} (T Q : Stack α) (S : Set β) (T' Q' : Stack β) (Y : β → Stack α) : Prop where
  fullT : Full T'
  fullQ : Full Q'
  top : flat Y T' = T
  bot : Turned ∅ Q (flat Y Q')
  ne : ∀ b, Y b ≠ []
  free : ∀ b, b ∉ S → ∃ a, Y b = [(a, true)]

/-- **Sites with a linear gain, valued with a layout** (open). `ops` are the sites, `E` their contacts. They are planned on links `G` of `P`; `θ n + D`
links of `P` may be left out. The sites work in every order. `T` is a stack with the links that the sites keep and the contacts; the directions of its pieces may be chosen.
`T` and `Q` are read as stacks of blocks, with a layout `X`, `M`. If the blocks are those made by the contacts, their number is `n - |E|`, and the last line is
`η n ≤ |E| + (|X| + |M| - bad) - 2 n / 3 - 2 (rows) + D (c + 1)`, where `c` counts the common links of `P` and `Q`. -/
def SiteLayout : Prop := ∃ η : ℚ, 0 < η ∧ ∀ θ : ℚ, 0 < θ → ∃ (B : ℕ) (D : ℚ), ∀ (α : Type) [Fintype α] [DecidableEq α] (P Q : Stack α),
  Full P → Full Q → ∃ (G F E : Links α) (ops : List (List (Row α))) (T : Stack α)
    (β : Type) (_ : Fintype β) (_ : DecidableEq β) (S : Set β) (T' Q' : Stack β) (Y : β → Stack α) (X : Finset β) (M : Finset (β × β)),
    G ⊆ links P ∧ ((links P \ G).ncard : ℚ) ≤ θ * Fintype.card α + D ∧ IsPlan G F E ops ∧
    (∀ o ∈ ops, o ≠ [] ∧ o.flatten.length ≤ B) ∧
    (∀ ops' : List (List (Row α)), ops'.Perm ops → WorkAll G ops'.flatten) ∧
    Full T ∧ F ⊆ links T ∧ E ⊆ links T ∧ Read T Q S T' Q' Y ∧ Layout S T' Q' X M ∧
    η * Fintype.card α ≤ 4 / 3 * Fintype.card α - E.ncard - 2 * ops.flatten.length
      - (2 * Fintype.card β - X.card - M.card + (badQuartets S T' Q' X M).ncard) + D * ((common P Q).ncard + 1)

theorem full_card [Fintype α] {T : Stack α} (hT : Full T) : T.length = Fintype.card α := by
  classical
  rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hT.1, ← Finset.card_univ]
  congr 1; ext a; simp [show a ∈ T.map Prod.fst from hT.2 a, -List.mem_map]

theorem flat_length {β : Type} {Y : β → Stack α} (h : ∀ b, Y b ≠ []) : ∀ W : Stack β, W.length ≤ (flat Y W).length
  | [] => Nat.zero_le _
  | w :: W => by
    have ih := flat_length h W
    have h1 := List.length_pos_iff.2 (h w.1)
    rw [show flat Y (w :: W) = sgn w.2 (Y w.1) ++ flat Y W from rfl, List.length_append, List.length_cons]
    have h2 : (sgn w.2 (Y w.1)).length = (Y w.1).length := by unfold sgn; split_ifs <;> simp [rv]
    omega

theorem turned_refl (S : Set α) : ∀ Q : Stack α, Turned S Q Q := fun _ => List.forall₂_same.2 fun _ _ => ⟨rfl, fun _ => rfl⟩

theorem flat_flat {β γ : Type} (Z : β → Stack α) (Y : γ → Stack β) : ∀ W : Stack γ,
    flat Z (flat Y W) = flat (fun c => flat Z (Y c)) W
  | [] => rfl
  | w :: W => by
    have e : flat Z (sgn w.2 (Y w.1)) = sgn w.2 (flat Z (Y w.1)) := by
      rcases w with ⟨c, _ | _⟩
      · exact flat_rv Z (Y c)
      · rfl
    rw [show flat Y (w :: W) = sgn w.2 (Y w.1) ++ flat Y W from rfl, flat_append, flat_flat Z Y W, e]; rfl

/-- **The blocks.** If `T` and `Q` have the links `E` in common, both can be read as stacks of `n - |E|` blocks. -/
theorem read_blocks : ∀ (j : ℕ) (α : Type) [Fintype α] [DecidableEq α] (T Q : Stack α) (E : Links α), E.ncard = j → Full T → Full Q →
    E ⊆ links T → E ⊆ links Q → ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (T' Q' : Stack β) (Y : β → Stack α),
      Read T Q {b | ¬ ∃ a, Y b = [(a, true)]} T' Q' Y ∧ flat Y Q' = Q ∧
        Fintype.card β + j = Fintype.card α := by
  classical
  have ident : ∀ {α : Type} (Q : Stack α), flat (fun a => [(a, true)]) Q = Q := by
    intro α Q
    induction Q with
    | nil => rfl
    | cons x Q ih =>
      rw [show flat (fun a : α => [(a, true)]) (x :: Q) = sgn x.2 [(x.1, true)] ++ flat (fun a => [(a, true)]) Q from rfl, ih]
      rcases x with ⟨a, _ | _⟩ <;> rfl
  intro j
  induction j with
  | zero =>
    intro α _ _ T Q E _ hT hQ _ _
    exact ⟨α, inferInstance, inferInstance, T, Q, fun a => [(a, true)], ⟨hT, hQ, ident T, by rw [ident]; exact turned_refl _ _, by simp,
      fun b hb => ⟨b, rfl⟩⟩, ident Q, rfl⟩
  | succ j ih =>
    intro α _ _ T Q E h0 hT hQ hET hEQ
    obtain ⟨l, hl⟩ : E.Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]; omega
    induction l with
    | h e f =>
      have h1 := hET hl
      have h2 := hEQ hl
      have hne := link_ne hT h1
      have hc : (dn e f hne E).ncard = j := by
        rw [dn_card fun m a1 a2 => av_link hT.matching h1 (hET a1) a2, Set.ncard_sdiff_singleton_of_mem hl]; omega
      obtain ⟨β, i1, i2, T', Q', Y, r, hq, hb⟩ := ih {a // a ≠ f.1} (del f T) (del f Q) (dn e f hne E) hc (del_full hT)
        (del_full hQ) ((dn_mono hET).trans (links_del hT h1)) ((dn_mono hEQ).trans (links_del hQ h2))
      refine ⟨β, i1, i2, T', Q', fun b => flat (yy e f) (Y b), ⟨r.fullT, r.fullQ, ?_, ?_, fun b h => ?_, fun b hb => by simpa using hb⟩, ?_, ?_⟩
      · rw [← flat_flat, r.top, flat_del hT h1]
      · rw [← flat_flat, hq, flat_del hQ h2]; exact turned_refl _ _
      · have := flat_length (Y := yy e f) (fun i => by unfold yy sgn; split_ifs <;> simp [rv]) (Y b)
        rw [h] at this
        exact r.ne b (List.length_eq_zero_iff.1 (by simpa using this))
      · rw [← flat_flat, hq, flat_del hQ h2]
      · have := card_ne f.1
        omega

/-- **The value of some sites, with a layout.** `T` is any stack with the kept links and the contacts. The flips are: one for a contact, two for a row,
two for a block, less the links that the layout of the blocks keeps, and `c₀` for a link of `P` that is left out. -/
theorem sites_value : ∃ c₀ : ℚ, 0 ≤ c₀ ∧ ∀ (B : ℕ) (ε : ℚ), 0 < ε → ∃ C : ℚ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α]
    (P Q T : Stack α) (G F E : Links α) (ops : List (List (Row α))) (β : Type) [Fintype β] [DecidableEq β] (S : Set β) (T' Q' : Stack β)
    (Y : β → Stack α) (X : Finset β) (M : Finset (β × β)),
    Full P → G ⊆ links P → IsPlan G F E ops → (∀ o ∈ ops, o ≠ [] ∧ o.flatten.length ≤ B) →
    (∀ ops' : List (List (Row α)), ops'.Perm ops → WorkAll G ops'.flatten) →
    Full T → F ⊆ links T → E ⊆ links T → Read T Q S T' Q' Y → Layout S T' Q' X M →
    ∃ (k : ℕ) (R : Stack α), Turned ∅ Q R ∧ SReach k P R ∧
      (k : ℚ) ≤ E.ncard + 2 * ops.flatten.length + (2 * Fintype.card β - X.card - M.card + (badQuartets S T' Q' X M).ncard)
        + c₀ * (links P \ G).ncard + ε * Fintype.card α + C := by
  obtain ⟨c₀, hc₀, near⟩ := go_near
  refine ⟨c₀, hc₀, fun B ε hε => ?_⟩
  obtain ⟨C₁, hC₁, near⟩ := near B (ε / 2) (by linarith)
  obtain ⟨C₂, hC₂, lay⟩ := layout_bound (ε / 2) (by linarith)
  refine ⟨C₁ + C₂, by linarith, ?_⟩
  intro α _ _ P Q T G F E ops β _ _ S T' Q₁ Y X M hP h1 h3 h4 h5 h6 h7 h8 h9 h10
  obtain ⟨q, a1, a2⟩ := near α P T G F E ops hP h1 h6 h3 h4 h5 h7 h8
  obtain ⟨k, R, b1, b2, b3⟩ := lay β S T' Q₁ h9.fullT h9.fullQ X M h10
  have b2 := Burnt.reach_flat Y b2
  rw [h9.top] at b2
  refine ⟨q + k, flat Y R, h9.bot.trans (turned_flat Y (fun i hi => ?_) b1), a1.trans' b2, ?_⟩
  · obtain ⟨a, ha⟩ := h9.free i hi; exact ⟨a, by simp, ha⟩
  have cb : (Fintype.card β : ℚ) ≤ Fintype.card α := by
    have := flat_length h9.ne T'
    rw [h9.top, full_card h9.fullT, full_card h6] at this
    exact_mod_cast this
  have t4 : ε / 2 * (Fintype.card β : ℚ) ≤ ε / 2 * Fintype.card α := mul_le_mul_of_nonneg_left cb (by linarith)
  push_cast
  linarith

/-- **A constant below `4/3`, if every stack has sites with a linear gain.** -/
theorem restart_layout (hE : SiteLayout) :
    ∃ δ : ℚ, 0 < δ ∧ ∃ C : ℚ, ∀ n : ℕ, (Pancake.P n : ℚ) ≤ (4 / 3 - δ) * n + C := by
  classical
  obtain ⟨η, hη, hE⟩ := hE
  obtain ⟨c₀, hc₀, near⟩ := sites_value
  set θ := η / (4 * (c₀ + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : c₀ * θ ≤ η / 4 := by
    rw [hθ, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨B, D, hE⟩ := hE θ hθ0
  set D' := max D 0 with hD'
  have hD0 : 0 ≤ D' := le_max_right _ _
  have hD1 : D ≤ D' := le_max_left _ _
  set κ := η / (4 * (D' + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : D' * κ ≤ η / 4 := by
    rw [hκ, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨C₁, hC₁, near⟩ := near B (η / 4) (by linarith)
  obtain ⟨C₃, mix⟩ := mixed_two (κ / 3) (by linarith)
  have glue := glue_common (a := 4 / 3 + κ / 3) (w := 2 / 3) (C := C₃) (fun α _ _ S P Q hP hQ => by
    obtain ⟨k, Q', a1, a2, a3⟩ := mix α S P Q hP hQ
    refine ⟨k, Q', a1, a2, a3.trans (le_of_eq ?_)⟩
    rw [card_split]; ring) (by norm_num)
  refine ⟨min (κ / 3) (η / 4), lt_min (by linarith) (by linarith), max C₃ 0 + C₁ + c₀ * D' + D', fun n => P_of_reach fun P Q hP hQ => ?_⟩
  have hC₃ : C₃ ≤ max C₃ 0 := le_max_left _ _
  have hC₃' : 0 ≤ max C₃ 0 := le_max_right _ _
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg _
  have hcD : 0 ≤ c₀ * D' := mul_nonneg hc₀ hD0
  set E₀ := common P Q with hE₀
  by_cases hc : κ * n ≤ E₀.ncard
  · -- many common links: they are glued at once
    obtain ⟨Q₁, q1, q2⟩ := read_signs (S := ∅) (E := E₀) hP hQ (fun l h => h.1) fun l h => h.2
    obtain ⟨k, Q', a1, a2, a3⟩ := glue _ (Fin n) ∅ P Q₁ E₀ rfl hP (q1.full hQ) (fun l h => h.1) q2
    refine ⟨k, Q', q1.trans a1, a2, a3.trans ?_⟩
    rw [Set.empty_union, Fintype.card_fin]
    have t1 : ((Restart.touched E₀).ncard : ℚ) ≤ 2 * E₀.ncard := by exact_mod_cast Restart.touched_card E₀
    have t2 : min (κ / 3) (η / 4) * n ≤ κ / 3 * n := mul_le_mul_of_nonneg_right (min_le_left _ _) hn
    have t3 : 0 ≤ κ / 3 * E₀.ncard := by positivity
    linarith
  · push Not at hc
    obtain ⟨G, F, E, ops, T, β, _, _, S, T', Q₁, Y, X, M, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hE (Fin n) P Q hP hQ
    obtain ⟨k, R, b1, b2, a2⟩ := near (Fin n) P Q T G F E ops β S T' Q₁ Y X M hP h1 h3 h4 h5 h6 h7 h8 h9 h10
    refine ⟨k, R, b1, b2, ?_⟩
    rw [Fintype.card_fin] at h2 h11 a2
    have t1 : D * ((E₀.ncard : ℚ) + 1) ≤ η / 4 * n + D' := by
      have x1 : D * ((E₀.ncard : ℚ) + 1) ≤ D' * (E₀.ncard + 1) := mul_le_mul_of_nonneg_right hD1 (by positivity)
      have x2 : D' * (E₀.ncard : ℚ) ≤ D' * (κ * n) := mul_le_mul_of_nonneg_left hc.le hD0
      have x3 : D' * (κ * n) ≤ η / 4 * n := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hκ1 hn
      linarith
    have t2 : c₀ * ((links P \ G).ncard : ℚ) ≤ η / 4 * n + c₀ * D' := by
      have x1 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right hD1 _)) hc₀
      have x2 := mul_le_mul_of_nonneg_right hθ1 hn
      rw [mul_add, ← mul_assoc] at x1
      linarith
    have t3 : min (κ / 3) (η / 4) * n ≤ η / 4 * n := mul_le_mul_of_nonneg_right (min_le_right _ _) hn
    linarith

/-- the same with a fixed weight -/
theorem restart_sites (hE : SiteGain (2 / 3)) : ∃ δ : ℚ, 0 < δ ∧ ∃ C : ℚ, ∀ n : ℕ, (Pancake.P n : ℚ) ≤ (4 / 3 - δ) * n + C :=
  restart_two mixed_two hE

end Pancake.FT.Lay
