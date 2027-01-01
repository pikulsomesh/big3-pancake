import PancakeBounds.AdaptRed
import PancakeBounds.PlanSplit
import PancakeBounds.Mix

/-!
# The second half: operations of bounded size

The contacts of the kept singles form a graph on the letters. After a few contacts are given up, all its components are small (`chop`), and the target
plan applies. Its rows do not depend on how the letters inside the blocks lie (`Lay.exists_second`).
-/

namespace Pancake.FT.Adapt
open Pancake.Rows Long
variable {n K N : ℕ} {d : Line (Fin n) n K}
namespace Lay
variable (L : Lay d N)

/-- `i` and `j` face each other -/
def Fc (i j : Fin n) : Prop := i < j ∧ (i : ℕ) / K = j / K ∧ L.Goes i (.w (j, false)) ∧ L.Goes j (.w (i, true))

open Classical in
/-- the graph to be chopped -/
noncomputable def nxt (i : Fin n) : Option (Fin n) := if ∃ j, L.Fc i j then some (L.mid i) else (L.tg i).map Tg.owner

variable {L}

theorem nxt_left {i j : Fin n} (h : L.Fc i j) : L.nxt i = some (L.mid i) := by
  rw [nxt, ite_eq_left ⟨j, h⟩]
theorem nxt_other {i : Fin n} (h : ∀ j, ¬ L.Fc i j) : L.nxt i = (L.tg i).map Tg.owner := by
  rw [nxt, ite_eq_right]; rintro ⟨j, h'⟩; exact h j h'

theorem fc_mid (hL : L.Fit) {i j : Fin n} (h : L.Fc i j) : L.FirstCut i (L.mid i) := (facing_mid hL h.1 h.2.1 h.2.2.1 h.2.2.2).1

theorem goes_cutAt (hL : L.Fit) {i : Fin n} {τ : Tg n} (h : L.Goes i τ) : L.CutAt i := ⟨true, goes_cut hL h.2.1 h.1 _⟩

theorem mid_inj (hL : L.Fit) {i j i' j' : Fin n} (h : L.Fc i j) (h' : L.Fc i' j') (e : L.mid i = L.mid i') : i = i' := by
  have h1 := fc_mid hL h; have h2 := fc_mid hL h'
  rcases lt_trichotomy i i' with h5 | h5 | h5
  · exact absurd (goes_cutAt hL h'.2.2.1) (h1.2.2 i' h5 (e ▸ h2.1))
  · exact h5
  · exact absurd (goes_cutAt hL h.2.2.1) (h2.2.2 i h5 (e ▸ h1.1))

theorem nxt_deg (hL : L.Fit) (v : Fin n) : (Finset.univ.filter fun u => L.nxt u = some v).card ≤ 4 := by
  classical
  have key : ∀ (P : Fin n → Prop) [DecidablePred P], (∀ a b, P a → P b → a = b) → (Finset.univ.filter P).card ≤ 1 := fun P _ h =>
    Finset.card_le_one.2 fun a ha b hb => h a b (by simpa using ha) (by simpa using hb)
  have hsub : (Finset.univ.filter fun u => L.nxt u = some v) ⊆
      ((Finset.univ.filter fun u => (∃ j, L.Fc u j) ∧ L.mid u = v) ∪ (Finset.univ.filter fun u => L.Goes u (.x v))) ∪
        ((Finset.univ.filter fun u => L.Goes u (.w (v, true))) ∪ (Finset.univ.filter fun u => L.Goes u (.w (v, false)))) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hu ⊢
    by_cases hf : ∃ j, L.Fc u j
    · obtain ⟨j, hj⟩ := hf
      rw [nxt_left hj, Option.some_inj] at hu
      exact .inl (.inl ⟨⟨j, hj⟩, hu⟩)
    · rw [nxt, ite_eq_right hf, Option.map_eq_some_iff] at hu
      obtain ⟨⟨j, _ | _⟩ | j, h, rfl⟩ := hu
      · exact .inr (.inr (tg_iff.1 h))
      · exact .inr (.inl (tg_iff.1 h))
      · exact .inl (.inr (tg_iff.1 h))
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ((Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (key _ ?_) (key _ ?_)))
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (key _ ?_) (key _ ?_)))).trans (by norm_num)))
  · exact fun a b ⟨⟨_, ha⟩, ha'⟩ ⟨⟨_, hb⟩, hb'⟩ => mid_inj hL ha hb (ha'.trans hb'.symm)
  all_goals exact fun a b ha hb => ha.inj hb

/-! ### Giving up the contacts at `X` -/

/-- the singles at `X`, and those that face one of them -/
def lost (L : Lay d N) (X : Set (Fin n)) : Set (Fin n) := {i | i ∈ X ∨ ∃ j ∈ X, L.Fc i j}

theorem lost_card {X : Finset (Fin n)} : (L.lost (X : Set (Fin n))).ncard ≤ 2 * X.card := by
  classical
  have h1 : L.lost (X : Set (Fin n)) ⊆ (X : Set (Fin n)) ∪ {i | ∃ j ∈ X, L.Fc i j} := by
    rintro i (h | h)
    · exact .inl h
    · exact .inr h
  have h2 : {i | ∃ j ∈ X, L.Fc i j}.ncard ≤ X.card := by
    rw [← Set.ncard_coe_finset]
    choose! f hf using fun i (hi : i ∈ {i | ∃ j ∈ X, L.Fc i j}) => hi
    refine Set.ncard_le_ncard_of_injOn f (fun i hi => (hf i hi).1) (fun i hi i' hi' e => ?_) (Set.toFinite _)
    have h3 := (hf i hi).2; have h4 := (hf i' hi').2
    rw [← e] at h4
    have h5 := h3.2.2.2.2.2; have h6 := h4.2.2.2.2.2
    simp only at h5 h6
    exact Fin.ext (by omega)
  have h3 := (Set.ncard_le_ncard h1 (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_coe_finset] at h3
  omega

/-- the layout without the contacts at `X` -/
def less (L : Lay d N) (X : Set (Fin n)) (h : ∀ a, L.Bl a → L.own a ∉ (∅ : Set (Fin N)) → ((d.pos a : ℕ) + 1) % K ≠ 0) :=
  L.red K ∅ (L.lost X) h

variable {X : Finset (Fin n)} {h : ∀ a, L.Bl a → L.own a ∉ (∅ : Set (Fin N)) → ((d.pos a : ℕ) + 1) % K ≠ 0}

theorem less_Bl {a : Fin n} : (L.less X h).Bl a ↔ L.Bl a := by rw [less, red_Bl]; simp
theorem less_gl {a : Fin n} : a ∈ (L.less X h).gl ↔ a ∈ L.gl := by rw [less, red_gl]; simp
theorem less_kept (h : ∀ a, L.Bl a → L.own a ∉ (∅ : Set (Fin N)) → ((d.pos a : ℕ) + 1) % K ≠ 0) {a : Fin n} (hb : ¬ L.Bl a) (ha : a ∈ (down d K (L.stay ∅ (L.lost X))).kept) : a ∈ d.kept ∧ a ∉ L.lost X := by
  have := (red_kept_single (h := h) (by rw [red_Bl]; exact fun h => hb h.1)).1 ha
  exact ⟨this.1, this.2.2.1⟩

theorem less_cutC : (L.less X h).cutC = L.cutC := by
  ext ⟨c, _ | _⟩
  · rw [cutC_false, cutC_false]; simp only [less_Bl, less_gl]
  · rw [cutC_true, cutC_true]; simp only [less_Bl]

theorem less_goes {a : Fin n} {τ : Tg n} (hg : (L.less X h).Goes a τ) : L.Goes a τ ∧ a ∉ L.lost X := by
  obtain ⟨h1, h2, h3⟩ := hg
  rw [less_Bl] at h1
  obtain ⟨h4, h5⟩ := less_kept h h1 h2
  refine ⟨⟨h1, h4, ?_⟩, h5⟩
  rcases τ with ⟨c, _ | _⟩ | j <;> simp only [down_nx, less_Bl, less_gl] at h3 ⊢ <;> exact h3

theorem less_mid (i : Fin n) : (L.less X h).mid i = L.mid i := by
  have e : ∀ v, (L.less X h).FirstCut i v ↔ L.FirstCut i v := fun v => by simp only [FirstCut, CutAt, less_cutC]
  by_cases h1 : ∃ v, L.FirstCut i v
  · obtain ⟨v, h1⟩ := h1
    rw [mid_eq h1, mid_eq ((e v).2 h1)]
  · have h2 : ¬ ∃ v, (L.less X h).FirstCut i v := fun ⟨v, h2⟩ => h1 ⟨v, (e v).1 h2⟩
    rw [mid, mid, dite_eq_right h1, dite_eq_right h2]

theorem less_fit (hL : L.Fit) : (L.less X h).Fit where
  wall x hx := hL.wall x (less_gl.1 hx)
  next x hx := hL.next x (less_gl.1 hx)
  free a b h1 h2 h3 h4 h5 h6 := by
    rw [less_Bl] at h1 h2
    exact hL.free a b h1 h2 h3 (fun x h7 h8 => less_gl.1 (h4 x h7 h8)) (less_kept h h1 h5).1 (less_kept h h2 h6).1
  ins a h1 h2 := by rw [less_Bl] at h2; exact hL.ins a (less_kept h h2 h1).1 h2
  left a h1 h2 x hx := by rw [less_Bl] at h2 ⊢; exact hL.left a (less_kept h h2 h1).1 h2 x hx
  right a h1 h2 x hx := by rw [less_Bl] at h2 ⊢; exact hL.right a (less_kept h h2 h1).1 h2 x hx
  goal a h1 h2 h3 x hx := by rw [less_Bl] at h2 h3 ⊢; exact hL.goal a (less_kept h h2 h1).1 h2 h3 x hx

variable {lab : Fin n → Fin n}

theorem lab_facing (hL : L.Fit) (hl : ∀ u, u ∉ X → ∀ w, L.nxt u = some w → lab u = lab w) {i j : Fin n}
    (hf : ((L.less X h).target (less_fit hL)).Facing i j) : lab (((L.less X h).target (less_fit hL)).mid i) = lab i := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  obtain ⟨h5, h6⟩ := less_goes (tg_iff.1 h3)
  obtain ⟨h7, h8⟩ := less_goes (tg_iff.1 h4)
  have h9 : ((L.less X h).target (less_fit hL)).mid i = L.mid i := less_mid i
  rw [h9]
  exact (hl i (fun h => h6 (.inl h)) _ (nxt_left ⟨h1, h2, h5, h7⟩)).symm

theorem lab_arrow (hL : L.Fit) (hl : ∀ u, u ∉ X → ∀ w, L.nxt u = some w → lab u = lab w) {i : Fin n} {τ : Tg n}
    (ht : ((L.less X h).target (less_fit hL)).tg i = some τ) : lab τ.owner = lab i := by
  obtain ⟨h1, h2⟩ := less_goes (tg_iff.1 ht)
  by_cases hf : ∃ j, L.Fc i j
  · obtain ⟨j, hj⟩ := hf
    have hjX : j ∉ X := fun h => h2 (.inr ⟨j, h, hj⟩)
    have h3 : ∀ k, ¬ L.Fc j k := fun k hk => by
      have := hk.2.2.1.fun hj.2.2.2; simp at this
    have h4 := hl j hjX i (by rw [nxt_other h3, tg_iff.2 hj.2.2.2]; rfl)
    obtain rfl : τ = .w (j, false) := h1.fun hj.2.2.1
    exact h4
  · push Not at hf
    exact (hl i (fun h => h2 (.inl h)) _ (by rw [nxt_other hf, tg_iff.2 h1]; rfl)).symm

/-! ### The plan for the second half -/

/-- how the letters lie in the target: in the blocks as `σ` says, the singles as `ch` says -/
noncomputable def tau (L : Lay d N) (σ ch : Fin n → Bool) (a : Fin n) : Bool := by classical exact if L.Bl a then σ a else !ch a

theorem tau_bl {σ ch : Fin n → Bool} {a : Fin n} (ha : L.Bl a) : L.tau σ ch a = σ a := by simp [tau, ha]
theorem tau_single {σ ch : Fin n → Bool} {a : Fin n} (ha : ¬ L.Bl a) : L.tau σ ch a = !ch a := by simp [tau, ha]

theorem con_tau (σ ch : Fin n → Bool) : con L.gl (L.tau σ ch) = con L.gl σ := by
  ext l
  refine exists_congr fun x => and_congr_right fun hx => exists_congr fun y => and_congr_right fun hy => ?_
  rw [tau_bl (.inl hx), tau_bl (.inr ⟨x, hx, hy⟩)]

/-- letters that are not inside a block lie in a fixed way -/
theorem tau_congr {σ σ' ch : Fin n → Bool} (h : L.Sg σ) (h' : L.Sg σ') {a : Fin n}
    (ha : a ∈ L.gl → ¬ ∃ x ∈ L.gl, (a : ℕ) = x + 1) : L.tau σ ch a = L.tau σ' ch a := by
  by_cases h1 : L.Bl a
  · rw [tau_bl h1, tau_bl h1]
    by_cases h2 : a ∈ L.gl
    · rw [h.1 a h2 (ha h2), h'.1 a h2 (ha h2)]
    · have h3 := h1.resolve_left h2
      rw [h.2 a h2 h3, h'.2 a h2 h3]
  · rw [tau_single h1, tau_single h1]

/-- the names of the ends at the cuts of the target do not depend on the letters inside the blocks -/
theorem psi_congr {σ σ' ch : Fin n → Bool} (h : L.Sg σ) (h' : L.Sg σ') {e : End (Lt n)} (he : e ∈ L.UU) :
    psi (L.tau σ ch) e = psi (L.tau σ' ch) e := by
  obtain ⟨c, hc, he⟩ := he
  obtain ⟨a, b, h1, h2, h3⟩ := cut_cases hc
  have ha : L.tau σ ch a = L.tau σ' ch a := tau_congr h h' fun h => absurd h h2
  have hb : L.tau σ ch b = L.tau σ' ch b := tau_congr h h' fun _ ⟨x, h4, h5⟩ => by
    obtain rfl : a = x := Fin.ext (by omega)
    exact h2 h4
  rcases h3 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases Sym2.mem_iff.1 he with rfl | rfl
  · rw [psi_sw_true _ h1, psi_sw_true _ h1, hb]
  · rw [psi_sx, psi_sx, ha]
  · rw [psi_sw_false _ h1, psi_sw_false _ h1, ha]
  · rw [psi_sx, psi_sx, hb]

/-- the contacts of the second half -/
theorem arrows (hL : L.Fit) {σ ch : Fin n → Bool} (hσ : L.Sg σ) (hch : ∀ i, L.tg i = none → ch i = true) :
    Sym2.map (psi (L.tau σ ch)) '' (L.target hL).F ch = L.F := by
  have key : ∀ {a τ}, L.Goes a τ → Sym2.map (psi (L.tau σ ch)) (arrow ch a τ) = d.lk a := by
    intro a τ h
    have h1 : psi (L.tau σ ch) (sx (a, ch a)) = (a, true) := by
      rw [psi_sx, tau_single h.1]; cases ch a <;> rfl
    have h2 : psi (L.tau σ ch) (tslot ch τ) = (d.nx a, false) := by
      have h0 := h
      obtain ⟨hb, ha, h⟩ := h
      rcases τ with ⟨c, _ | _⟩ | j <;> simp only at h
      · rw [tslot, psi_sw_false _ h.1, tau_bl h.2.1, hσ.2 _ h.2.2 (h.2.1.resolve_left h.2.2)]; rfl
      · have h3 : d.nx a ∈ L.gl := h.2.2.resolve_right (gl_of_bl h.1 h.2.1)
        rw [tslot, psi_sw_true _ h.1, tau_bl h.2.2, hσ.1 _ h3 (gl_of_bl h.1 h.2.1)]
      · obtain ⟨rfl, h⟩ := h
        rw [tslot, psi_sx]
        by_cases h3 : L.Bl (d.nx a)
        · obtain ⟨x, h4, h5, h6⟩ := h.resolve_left (fun h => h h3)
          have h7 : ¬ ∃ x' ∈ L.gl, (d.nx a : ℕ) = x' + 1 := by
            rintro ⟨x', h7, h8⟩
            obtain rfl : x = x' := Fin.ext (by omega)
            exact h6 h7
          have h8 : d.nx a ∈ L.gl := h3.resolve_right h7
          rw [tau_bl h3, hσ.1 _ h8 h7, hch _ ((tg_none hL).2 fun h9 => h9.2 h3)]; rfl
        · rw [tau_single h3]; simp
    rw [arrow, Sym2.map_mk, h1, h2]; rfl
  ext l
  constructor
  · rintro ⟨_, ⟨a, τ, h1, rfl⟩, rfl⟩
    have h2 := tg_iff.1 h1
    exact ⟨a, h2.2.1, h2.1, key h2⟩
  · rintro ⟨a, ha, hb, rfl⟩
    obtain ⟨τ, h1⟩ := exists_goes hL ha hb
    exact ⟨_, ⟨a, τ, tg_iff.2 h1, rfl⟩, key h1⟩

/-- **The second half.** The rows `ops` are the same for all ways in which the letters inside the blocks can lie. -/
theorem exists_second (K B : ℕ) (hK : 0 < K) : ∃ D : ℕ, ∀ (n N : ℕ) (d : Line (Fin n) n K) (L : Lay d N) (hL : L.Fit) (lab : Fin n → Fin n),
    (∀ i τ, (L.target hL).tg i = some τ → lab τ.owner = lab i) →
    (∀ i j : Fin n, (L.target hL).Facing i j → lab ((L.target hL).mid i) = lab i) →
    (∀ a, (Finset.univ.filter fun i => lab i = a).card ≤ B) →
    ∃ (ch : Fin n → Bool) (ops : List (List (Row (Fin n)))), ∀ σ, L.Sg σ →
      IsPlan (L.GQ (L.tau σ ch)) (con L.gl σ) L.F ops ∧ Flexible (L.GQ (L.tau σ ch)) ops (2 * B) D := by
  obtain ⟨D, hD⟩ := target_plan K B hK
  refine ⟨D, fun n N d L hL lab h1 h2 h3 => ?_⟩
  obtain ⟨ch, ops, hch, hp, hf⟩ := hD n (L.target hL) lab h1 h2 h3
  obtain ⟨σ₀, h0⟩ := L.exists_sg
  refine ⟨ch, Contract.ups (psi (L.tau σ₀ ch)) ops, fun σ hσ => ?_⟩
  have hc := L.contract hL (L.tau σ ch)
  have e : Contract.ups (psi (L.tau σ₀ ch)) ops = Contract.ups (psi (L.tau σ ch)) ops := by
    refine List.map_congr_left fun o ho => List.map_congr_left fun r hr => List.map_congr_left fun v hv => ?_
    have hv' : ∀ e ∈ cut v, e ∈ L.UU := fun e he => hc.used _ (Contract.rows_cuts hp (List.mem_flatten.2 ⟨o, ho, hr⟩) ⟨v, hv, rfl⟩) e he
    exact Prod.ext (psi_congr h0 hσ (hv' v.1 (by simp [cut]))) (psi_congr h0 hσ (hv' v.2 (by simp [cut])))
  rw [e]
  have h4 := hc.plan hp
  rw [con_tau, arrows hL hσ hch] at h4
  exact ⟨h4, hc.flexible hp hf⟩

end Lay
end Pancake.FT.Adapt
