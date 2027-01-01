import PancakeBounds.PlanWorks
import PancakeBounds.JoinPlan
import PancakeBounds.RestartRandom

/-!
# Pieces of a random cut, for any set of links in which every end has at most one link

`walk_mean`: when every link is cut with probability `1 / K`, the piece of a pancake has mean length at most `2 K`. The links may form rings, and
they may join any two ends. A walk that goes in at one end of a pancake and out at the other never uses a link twice (`no_return`).
-/

set_option linter.unusedSectionVars false

namespace Pancake.FT.Scat
open Pancake.Rows Pancake.FT.Restart Finset

variable {α : Type}

section
variable {β L : Type*} [Fintype L] [DecidableEq L]

open Relation in
/-- A walk `a`, `t a`, `t (t a)`, ... goes on while the links `lk` are not cut. No link is used twice before the walk comes back. -/
theorem one_way [Fintype β] {K : ℕ} (hK : 0 < K) (t : β → β) (lk : β → L) (a : β)
    (hlk : ∀ d, (∀ q ≤ d, ∀ q' ≤ d, t^[q] a = t^[q'] a → q = q') → ∀ q < d, ∀ q' < d, lk (t^[q] a) = lk (t^[q'] a) → q = q') :
    ∑ g : L → Fin K, ∑ b, ind (ReflTransGen (fun x y => y = t x ∧ (g (lk x)).val ≠ 0) a b) ≤
      K * Fintype.card (L → Fin K) := by
  classical
  let Gd : ℕ → Prop := fun d => ∀ q ≤ d, ∀ q' ≤ d, t^[q] a = t^[q'] a → q = q'
  have g0 : Gd 0 := fun q hq q' hq' _ => by omega
  have gn : ∀ d, Gd d → d < Fintype.card β := by
    intro d hd
    have := Fintype.card_le_of_injective (fun q : Fin (d + 1) => t^[q.val] a) fun q q' h =>
      Fin.ext (hd _ (by omega) _ (by omega) h)
    simpa using this
  set D := Nat.findGreatest Gd (Fintype.card β) with hD
  have hDG : Gd D := Nat.findGreatest_spec (Nat.zero_le _) g0
  have hDm : ∀ d, Gd d → d ≤ D := fun d hd => Nat.le_findGreatest (gn d hd).le hd
  have main := run_mean hK (fun q => lk (t^[q] a)) D (hlk D hDG)
  refine (sum_le_sum fun g _ => ?_).trans main
  have key : ∀ b, ind (ReflTransGen (fun x y => y = t x ∧ (g (lk x)).val ≠ 0) a b) ≤
      ∑ d ∈ range (D + 1), ind (t^[d] a = b ∧ ∀ q < d, (g (lk (t^[q] a))).val ≠ 0) := by
    intro b
    refine le_trans (ind_mono fun h => ?_) (ind_ex _ _)
    have h1 : ∃ k, t^[k] a = b ∧ ∀ q < k, (g (lk (t^[q] a))).val ≠ 0 := by
      induction h with
      | refl => exact ⟨0, rfl, fun q h => absurd h (Nat.not_lt_zero _)⟩
      | tail _ h ih =>
        obtain ⟨k, h1, h2⟩ := ih
        refine ⟨k + 1, by rw [Function.iterate_succ_apply', h1, h.1], fun q hq => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hq with h3 | rfl
        · exact h2 q h3
        · rw [h1]; exact h.2
    set k := Nat.find h1
    obtain ⟨h2, h3⟩ := Nat.find_spec h1
    refine ⟨k, mem_range.2 (Nat.lt_succ_of_le (hDm k ?_)), h2, h3⟩
    have aux : ∀ q q', q < q' → q' ≤ k → t^[q] a ≠ t^[q'] a := by
      intro q q' h4 h5 h6
      refine Nat.find_min h1 (m := q + (k - q')) (by omega) ⟨?_, fun x hx => h3 x (by omega)⟩
      rw [Nat.add_comm, Function.iterate_add_apply, h6, ← Function.iterate_add_apply]
      rw [show k - q' + q' = k by omega]; exact h2
    intro q hq q' hq' h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h4 | h4
    · exact aux q q' h4 hq' h
    · exact aux q' q h4 hq h.symm
  refine (sum_le_sum fun b _ => key b).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun d _ => ?_
  by_cases h : ∀ q < d, (g (lk (t^[q] a))).val ≠ 0
  · rw [ind_pos h, sum_eq_single_of_mem (t^[d] a) (mem_univ _)]
    · exact ind_le_one _
    · intro b _ hb; exact ind_neg fun h => hb h.1.symm
  · rw [ind_neg h, sum_eq_zero]; intro b _; exact ind_neg fun h' => h h'.2
end

/-- `m` and `f` are matchings, `f` moves every point. A walk that takes a step of `m` and a step of `f` in turn does not come back to the other end of its
first step of `m`. -/
theorem no_return {β : Type*} {m f : β → β} (hm : ∀ x, m (m x) = x) (hf : ∀ x, f (f x) = x) (hf' : ∀ x, f x ≠ x) :
    ∀ (k : ℕ) (x : β), (∀ i ≤ k, m ((fun x => f (m x))^[i] x) ≠ (fun x => f (m x))^[i] x) → (fun x => f (m x))^[k] x ≠ m x
  | 0, x, h => fun e => h 0 le_rfl e.symm
  | 1, x, _ => fun e => hf' (m x) e
  | k + 2, x, h => fun e => by
    have h1 : (fun x => f (m x))^[k] (f (m x)) = m (f (m x)) := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply] at e
      have := congrArg f e
      rw [hf] at this
      exact (congrArg m this).symm.trans (hm _) |>.symm
    refine no_return hm hf hf' k (f (m x)) (fun i hi => ?_) h1
    have := h (i + 1) (by omega)
    rwa [Function.iterate_succ_apply] at this

open Classical in
/-- the other end of the link at `e`, or `e` -/
noncomputable def pt (Y : Links α) (e : End α) : End α := if h : ∃ f, s(e, f) ∈ Y ∧ f ≠ e then h.choose else e

theorem pt_eq {Y : Links α} (hM : Matching Y) {e f : End α} (h : s(e, f) ∈ Y) : pt Y e = f := by
  unfold pt
  split_ifs with h'
  · exact hM _ _ _ h'.choose_spec.1 h
  · by_contra h1; exact h' ⟨f, h, Ne.symm h1⟩

theorem pt_mem {Y : Links α} {e : End α} (h : pt Y e ≠ e) : s(e, pt Y e) ∈ Y := by
  unfold pt at h ⊢
  split_ifs at h ⊢ with h'
  · exact h'.choose_spec.1
  · exact absurd rfl h

theorem pt_pt {Y : Links α} (hM : Matching Y) (e : End α) : pt Y (pt Y e) = e := by
  by_cases h : pt Y e = e
  · rw [h, h]
  · have := pt_mem h
    rw [Sym2.eq_swap] at this; exact pt_eq hM this

theorem lower_ne (x : End α) : lower x ≠ x := fun h => by
  have := congrArg Prod.snd h; simp [lower] at this

open Relation in
/-- **The mean length of a piece** -/
theorem walk_mean [Fintype α] [DecidableEq α] {Y : Links α} (hM : Matching Y) {K : ℕ} (hK : 0 < K) (a : α) :
    ∑ g : Sym2 (End α) → Fin K, ∑ b, ind (SamePiece (Y \ {l | (g l).val = 0}) a b) ≤
      2 * K * Fintype.card (Sym2 (End α) → Fin K) := by
  classical
  let t : End α → End α := fun x => lower (pt Y x)
  let nx : End α → End α := fun x => if pt Y x = x then x else t x
  let lk : End α → Sym2 (End α) := fun x => s(x, pt Y x)
  have hnx : ∀ (x : End α) (d : ℕ), (∀ i < d, pt Y (nx^[i] x) ≠ nx^[i] x) → ∀ i ≤ d, nx^[i] x = t^[i] x := by
    intro x d h i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := h i (by omega)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← h1]
      simp only [nx, if_neg h2]
  have ow : ∀ x : End α, ∑ g : Sym2 (End α) → Fin K, ∑ b, ind (ReflTransGen (fun x y => y = nx x ∧ (g (lk x)).val ≠ 0) x b) ≤
      K * Fintype.card (Sym2 (End α) → Fin K) := by
    intro x
    refine one_way hK nx lk x ?_
    intro d hd q hq q' hq' h
    have fr : ∀ i < d, pt Y (nx^[i] x) ≠ nx^[i] x := by
      intro i hi e
      have := hd (i + 1) (by omega) i (by omega) (by rw [Function.iterate_succ_apply']; simp only [nx, if_pos e])
      omega
    have key : ∀ q q', q < q' → q' < d → lk (nx^[q] x) ≠ lk (nx^[q'] x) := by
      intro q q' h1 h2 e
      rcases Sym2.eq_iff.1 e with ⟨h3, -⟩ | ⟨-, h3⟩
      · have := hd q (by omega) q' (by omega) h3; omega
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h1
        have h4 : ∀ i ≤ k + 1, t^[i] (nx^[q] x) = nx^[q + i] x := by
          intro i hi
          rw [Nat.add_comm q i, Function.iterate_add_apply]
          refine (hnx _ (k + 1) (fun j hj => ?_) i hi).symm
          rw [← Function.iterate_add_apply]; exact fr _ (by omega)
        refine no_return (m := pt Y) (f := lower) (pt_pt hM) lower_lower_end lower_ne (k + 1) (nx^[q] x) (fun i hi => ?_) ?_
        · have := h4 i hi
          change t^[i] _ = _ at this
          change pt Y (t^[i] _) ≠ t^[i] _
          rw [this]; exact fr _ (by omega)
        · change t^[k + 1] _ = _
          rw [h4 _ le_rfl]; exact h3.symm
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · exact key q q' h1 hq' h
    · exact key q' q h1 hq h.symm
  have h3 : ∀ g : Sym2 (End α) → Fin K, ∑ b, ind (SamePiece (Y \ {l | (g l).val = 0}) a b) ≤
      ∑ σ : Bool, ∑ e, ind (ReflTransGen (fun x y => y = nx x ∧ (g (lk x)).val ≠ 0) (a, σ) e) := by
    intro g
    set Rg : End α → End α → Prop := fun x y => pt Y x ≠ x ∧ y = t x ∧ (g (lk x)).val ≠ 0 with hRg
    -- the letters that the two walks reach
    let S : α → Prop := fun b => ∃ σ σ' : Bool, ReflTransGen Rg (a, σ) (b, σ')
    have step : ∀ e f : End α, s(e, f) ∈ Y \ {l | (g l).val = 0} → S e.1 → S f.1 := by
      rintro ⟨b, u⟩ ⟨c, v⟩ h ⟨σ, σ', h1⟩
      by_cases hef : ((c, v) : End α) = (b, u)
      · rw [hef]; exact ⟨σ, σ', h1⟩
      have p1 : pt Y (b, u) = (c, v) := pt_eq hM h.1
      have hs : Rg (b, u) (c, !v) := ⟨by rw [p1]; exact hef, by simp only [t, p1]; rfl, by simp only [lk, p1]; exact h.2⟩
      by_cases hu : u = σ'
      · subst hu; exact ⟨σ, !v, h1.tail hs⟩
      · obtain rfl : u = !σ' := by cases u <;> cases σ' <;> simp_all
        rcases ReflTransGen.cases_tail h1 with h2 | ⟨x, h2, -, h4, -⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
          exact ⟨!σ', !v, .single hs⟩
        · have h7 : pt Y x = (b, !σ') := by
            have := congrArg lower h4
            rw [show lower (t x) = pt Y x from lower_lower_end _] at this
            rw [← this]; rfl
          have h8 : x = (c, v) := by rw [← pt_pt hM x, h7, p1]
          subst h8
          exact ⟨σ, v, h2⟩
    have all : ∀ b, SamePiece (Y \ {l | (g l).val = 0}) a b → S b := by
      intro b h
      have : ∀ x y, SamePiece (Y \ {l | (g l).val = 0}) x y → (S x ↔ S y) := by
        intro x y h
        induction h with
        | rel x y h =>
          obtain ⟨u, v, h⟩ := h
          exact ⟨step _ _ h, step (y, v) (x, u) (by rw [Sym2.eq_swap]; exact h)⟩
        | refl x => exact Iff.rfl
        | symm x y _ ih => exact ih.symm
        | trans x y z _ _ ih ih' => exact ih.trans ih'
      exact (this a b h).1 ⟨true, true, .refl⟩
    have mono : ∀ x y, ReflTransGen Rg x y → ReflTransGen (fun x y => y = nx x ∧ (g (lk x)).val ≠ 0) x y := fun x y h =>
      Relation.ReflTransGen.mono (fun x y h => ⟨by simp only [nx, if_neg h.1]; exact h.2.1, h.2.2⟩) _ _ h
    calc _ ≤ ∑ b, ∑ σ : Bool, ∑ σ' : Bool, ind (ReflTransGen (fun x y => y = nx x ∧ (g (lk x)).val ≠ 0) (a, σ) (b, σ')) := by
          refine sum_le_sum fun b _ => le_trans (ind_mono (q := ∃ σ ∈ (univ : Finset Bool), ∃ σ' ∈ (univ : Finset Bool),
            ReflTransGen (fun x y => y = nx x ∧ (g (lk x)).val ≠ 0) (a, σ) (b, σ')) fun h => ?_)
            ((ind_ex _ _).trans (sum_le_sum fun σ _ => ind_ex _ _))
          obtain ⟨σ, σ', h1⟩ := all b h
          exact ⟨σ, mem_univ _, σ', mem_univ _, mono _ _ h1⟩
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun σ _ => ?_
          rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun g _ => h3 g).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun σ _ => ow (a, σ)).trans ?_
  rw [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
  push_cast; linarith

end Pancake.FT.Scat
