import PancakeBounds.ScatterSched
import PancakeBounds.ScatterColour

/-!
# Pieces of a random cut, also when there are rings

All links here join a lower end `(a, false)` to an upper end `(b, true)`. `walk_mean`: when every link is cut with probability `1 / K`, the piece of a
pancake has mean length at most `2 K`. `Restart.reach_mean` needs a stack with these links; here rings are allowed.
-/

set_option linter.unusedSectionVars false

namespace Pancake.FT.Scat
open Pancake.Rows Pancake.FT.Game Pancake.FT.Restart Finset

variable {α : Type}

/-- the link from `a` down to `b` -/
def dl (a b : α) : Sym2 (End α) := s((a, false), (b, true))

theorem dl_inj {a b a' b' : α} (h : dl a b = dl a' b') : a = a' ∧ b = b' := by
  unfold dl at h
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
  · exact absurd (congrArg Prod.snd h1) (by simp)

def Dir (Y : Links α) : Prop := ∀ l ∈ Y, ∃ a b, l = dl a b

/-- `b` follows `a` -/
def Nx (Y : Links α) (a b : α) : Prop := dl a b ∈ Y

theorem Nx.right {Y : Links α} (hM : Matching Y) {a b c : α} (h : Nx Y a b) (h' : Nx Y a c) : b = c :=
  congrArg Prod.fst (hM _ _ _ h h')
theorem Nx.left {Y : Links α} (hM : Matching Y) {a b c : α} (h : Nx Y b a) (h' : Nx Y c a) : b = c :=
  congrArg Prod.fst (hM (a, true) (b, false) (c, false) (by rw [Sym2.eq_swap]; exact h) (by rw [Sym2.eq_swap]; exact h'))

open Relation in
theorem same_walk {Y : Links α} (hM : Matching Y) (hD : Dir Y) {a b : α} (h : SamePiece Y a b) :
    ReflTransGen (Nx Y) a b ∨ ReflTransGen (Nx Y) b a := by
  have U : Relator.RightUnique (Nx Y) := fun _ _ _ h h' => Nx.right hM h h'
  have U' : Relator.RightUnique (Function.swap (Nx Y)) := fun _ _ _ h h' => Nx.left hM h h'
  induction h with
  | rel a b h =>
    obtain ⟨s', t, h⟩ := h
    obtain ⟨c, d, h1⟩ := hD _ h
    have h2 : Nx Y c d := by unfold Nx; rw [← h1]; exact h
    rcases Sym2.eq_iff.1 h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [show a = c from congrArg Prod.fst h3, show b = d from congrArg Prod.fst h4]; exact .inl (.single h2)
    · rw [show a = d from congrArg Prod.fst h3, show b = c from congrArg Prod.fst h4]; exact .inr (.single h2)
  | refl a => exact .inl .refl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' =>
    rcases ih with h1 | h1 <;> rcases ih' with h2 | h2
    · exact .inl (h1.trans h2)
    · have := ReflTransGen.total_of_right_unique U' (reflTransGen_swap.2 h1) (reflTransGen_swap.2 h2)
      rcases this with h | h
      · exact .inr (reflTransGen_swap.1 h)
      · exact .inl (reflTransGen_swap.1 h)
    · exact ReflTransGen.total_of_right_unique U h1 h2
    · exact .inr (h2.trans h1)

section
variable {L : Type*} [Fintype L] [DecidableEq L]

open Relation in
theorem one_way [Fintype α] [DecidableEq α] {K : ℕ} (hK : 0 < K) (t : α → α) (lk : α → L) (hlk : Function.Injective lk) (a : α) :
    ∑ g : L → Fin K, ∑ b, ind (ReflTransGen (fun x y => y = t x ∧ (g (lk x)).val ≠ 0) a b) ≤
      K * Fintype.card (L → Fin K) := by
  classical
  let Gd : ℕ → Prop := fun d => ∀ q ≤ d, ∀ q' ≤ d, t^[q] a = t^[q'] a → q = q'
  have g0 : Gd 0 := fun q hq q' hq' _ => by omega
  have gn : ∀ d, Gd d → d < Fintype.card α := by
    intro d hd
    have := Fintype.card_le_of_injective (fun q : Fin (d + 1) => t^[q.val] a) fun q q' h =>
      Fin.ext (hd _ (by omega) _ (by omega) h)
    simpa using this
  set D := Nat.findGreatest Gd (Fintype.card α) with hD
  have hDG : Gd D := Nat.findGreatest_spec (Nat.zero_le _) g0
  have hDm : ∀ d, Gd d → d ≤ D := fun d hd => Nat.le_findGreatest (gn d hd).le hd
  have main := run_mean hK (fun q => lk (t^[q] a)) D fun q hq q' hq' h => hDG q hq.le q' hq'.le (hlk h)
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

open Relation in
theorem walk_mean [Fintype α] [DecidableEq α] {Y : Links α} (hM : Matching Y) (hD : Dir Y) {K : ℕ} (hK : 0 < K) (a : α) :
    ∑ g : Sym2 (End α) → Fin K, ∑ b, ind (SamePiece (Y \ {l | (g l).val = 0}) a b) ≤
      2 * K * Fintype.card (Sym2 (End α) → Fin K) := by
  classical
  let t : α → α := fun x => if h : ∃ y, Nx Y x y then h.choose else x
  let t' : α → α := fun x => if h : ∃ y, Nx Y y x then h.choose else x
  have ht : ∀ x y, Nx Y x y → y = t x := by
    intro x y h
    have h' : ∃ y, Nx Y x y := ⟨y, h⟩
    simp only [t, h', dite_true]; exact Nx.right hM h h'.choose_spec
  have ht' : ∀ x y, Nx Y y x → y = t' x := by
    intro x y h
    have h' : ∃ y, Nx Y y x := ⟨y, h⟩
    simp only [t', h', dite_true]; exact Nx.left hM h h'.choose_spec
  have h1 := one_way hK t (fun x => dl x (t x)) (fun x y h => (dl_inj h).1) a
  have h2 := one_way hK t' (fun x => dl (t' x) x) (fun x y h => (dl_inj h).2) a
  have h3 : ∀ g : Sym2 (End α) → Fin K, ∑ b, ind (SamePiece (Y \ {l | (g l).val = 0}) a b) ≤
      ∑ b, ind (ReflTransGen (fun x y => y = t x ∧ (g (dl x (t x))).val ≠ 0) a b) +
      ∑ b, ind (ReflTransGen (fun x y => y = t' x ∧ (g (dl (t' x) x)).val ≠ 0) a b) := by
    intro g
    rw [← sum_add_distrib]
    refine sum_le_sum fun b _ => (ind_mono fun h => ?_).trans (ind_or _ _)
    rcases same_walk (hM.mono Set.sdiff_subset) (fun l h => hD l h.1) h with h | h
    · refine .inl (Relation.ReflTransGen.mono (fun x y h => ?_) _ _ h)
      have := ht x y h.1
      exact ⟨this, this ▸ h.2⟩
    · refine .inr (Relation.ReflTransGen.mono (fun x y h => ?_) _ _ (reflTransGen_swap.2 h))
      have := ht' x y h.1
      exact ⟨this, this ▸ h.2⟩
  refine (sum_le_sum fun g _ => h3 g).trans ?_
  rw [sum_add_distrib]; linarith

variable {ι : Type} [Fintype ι] {G : Links α} {rw : ι → Row α} {B : ℕ}

theorem contact_split {r : Row α} (hn : (r.map cut).Nodup) {A v v' B' C u u' D : _} (h : r = A ++ v :: v' :: B')
    (h' : r = C ++ u :: u' :: D) (e : v = u ∨ v' = u') : v = u ∧ v' = u' := by
  have hn := List.Nodup.of_map _ hn
  have key : ∀ {A B' C D : Row α} {x : Visit α}, r = A ++ x :: B' → r = C ++ x :: D → A = C ∧ B' = D := by
    intro A B' C D x h1 h2
    exact (by
      have := Pancake.FT.Game.split_unique (L := r) hn h1 h2
      exact this)
  rcases e with rfl | rfl
  · have := (key h h').2; simp at this; exact ⟨rfl, this.1⟩
  · have := (key (A := A ++ [v]) (C := C ++ [u]) (by simpa using h) (by simpa using h')).1
    have := List.append_inj_right' this rfl
    simp at this; exact ⟨this, rfl⟩

theorem RS.matching (O : RS G rw B) (W : Set ι) : Matching (Y G rw W) := by
  have hM := Matching.of_real O.real
  -- a link of a contact
  have a1 : ∀ e f, (∃ r ∈ rw '' W, s(e, f) ∈ contacts r) → ∃ i ∈ W, ∃ A v v' B', rw i = A ++ v :: v' :: B' ∧
      ((e = v.2 ∧ f = v'.1) ∨ (e = v'.1 ∧ f = v.2)) := by
    rintro e f ⟨_, ⟨i, hi, rfl⟩, h⟩
    obtain ⟨A, v, v', B', h1, h2⟩ := contacts_mem h
    exact ⟨i, hi, A, v, v', B', h1, by rcases Sym2.eq_iff.1 h2 with h | h; exacts [.inl h, .inr h]⟩
  have a2 : ∀ e f g, s(e, f) ∈ G → (∀ r ∈ rw '' W, s(e, f) ∉ cuts r) → (∃ r ∈ rw '' W, s(e, g) ∈ contacts r) → False := by
    intro e f g h1 h2 h3
    obtain ⟨i, hi, A, v, v', B', h4, h5⟩ := a1 e g h3
    have : ∃ u ∈ rw i, IsEnd e u := by
      rcases h5 with h | h
      · exact ⟨v, by rw [h4]; simp, .inr h.1⟩
      · exact ⟨v', by rw [h4]; simp, .inl h.1⟩
    obtain ⟨u, hu, h6⟩ := this
    obtain ⟨f', h7, -⟩ := isEnd_link h6
    have h8 := O.sub i u hu
    rw [h7] at h8
    have := hM e f f' h1 h8
    exact h2 _ ⟨i, hi, rfl⟩ ⟨u, hu, by rw [h7, this]⟩
  intro e f g h h'
  rcases h with ⟨h1, h2⟩ | h1 <;> rcases h' with ⟨h3, h4⟩ | h3
  · exact hM _ _ _ h1 h3
  · exact (a2 e f g h1 h2 h3).elim
  · exact (a2 e g f h3 h4 h1).elim
  · obtain ⟨i, hi, A, v, v', B', h4, h5⟩ := a1 e f h1
    obtain ⟨j, hj, C, u, u', D, h6, h7⟩ := a1 e g h3
    have m1 : v ∈ rw i := by rw [h4]; simp
    have m2 : v' ∈ rw i := by rw [h4]; simp
    have m3 : u ∈ rw j := by rw [h6]; simp
    have m4 : u' ∈ rw j := by rw [h6]; simp
    have same : ∀ x ∈ rw i, ∀ y ∈ rw j, IsEnd e x → IsEnd e y → i = j ∧ x = y := by
      intro x hx y hy hex hey
      have h8 := cut_eq_of_end hM (O.sub i x hx) (O.sub j y hy) hex hey
      obtain rfl := O.once i j x hx y hy h8
      exact ⟨rfl, List.inj_on_of_nodup_map (O.nd i) hx hy h8⟩
    have bad : ∀ k, ∀ x ∈ rw k, x.1 ≠ x.2 := by
      intro k x hx e
      exact (cut_ne O.real (O.sub k x hx)) (by rw [e])
    rcases h5 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases h7 with ⟨e3, e4⟩ | ⟨e3, e4⟩
    · obtain ⟨rfl, h8⟩ := same v m1 u m3 (.inr e1) (.inr e3)
      rw [e2, e4, (contact_split (O.nd i) h4 h6 (.inl h8)).2]
    · obtain ⟨rfl, rfl⟩ := same v m1 u' m4 (.inr e1) (.inl e3)
      exact (bad i v m1 (e3.symm.trans e1)).elim
    · obtain ⟨rfl, rfl⟩ := same v' m2 u m3 (.inl e1) (.inr e3)
      exact (bad i v' m2 (e1.symm.trans e3)).elim
    · obtain ⟨rfl, h8⟩ := same v' m2 u' m4 (.inl e1) (.inl e3)
      rw [e2, e4, (contact_split (O.nd i) h4 h6 (.inr h8)).1]

theorem Y_dir (hD : Dir G) (hc : ∀ i, ∀ l ∈ contacts (rw i), ∃ a b, l = dl a b) (W : Set ι) : Dir (Y G rw W) := by
  rintro l (⟨h, -⟩ | ⟨_, ⟨i, -, rfl⟩, h⟩)
  · exact hD l h
  · exact hc i l h

/-- the mean number of rows that meet a given one -/
theorem RS.meet_mean [Fintype α] [DecidableEq α] (O : RS G rw B) (hD : ∀ W, Dir (Y G rw W)) {K : ℕ} (hK : 0 < K) (W : Set ι) (i : ι) :
    ∑ g : Sym2 (End α) → Fin K, ∑ i', ind (i' ≠ i ∧ Meet (Y G rw W \ {l | (g l).val = 0}) (rw i) (rw i')) ≤
      (4 * B * K : ℚ) * Fintype.card (Sym2 (End α) → Fin K) := by
  classical
  have hM := Matching.of_real O.real
  set Z := Y G rw W
  have h1 : ∀ g : Sym2 (End α) → Fin K, ∑ i', ind (i' ≠ i ∧ Meet (Z \ {l | (g l).val = 0}) (rw i) (rw i')) ≤
      ∑ v ∈ (rw i).toFinset, 2 * ∑ b, ind (SamePiece (Z \ {l | (g l).val = 0}) v.1.1 b) := by
    intro g
    have a1 : ∀ i', ind (i' ≠ i ∧ Meet (Z \ {l | (g l).val = 0}) (rw i) (rw i')) ≤ ∑ v ∈ (rw i).toFinset,
        ∑ b, ∑ σ : Bool, ind (SamePiece (Z \ {l | (g l).val = 0}) v.1.1 b ∧ ∃ v' ∈ rw i', v'.1 = (b, σ)) := by
      intro i'
      refine le_trans (ind_mono ?_) ((ind_ex (rw i).toFinset fun v => ∃ b ∈ univ, ∃ σ ∈ (univ : Finset Bool),
        SamePiece (Z \ {l | (g l).val = 0}) v.1.1 b ∧ ∃ v' ∈ rw i', v'.1 = (b, σ)).trans
        (sum_le_sum fun v _ => (ind_ex univ _).trans (sum_le_sum fun b _ => ind_ex univ _)))
      rintro ⟨-, v, hv, v', hv', h⟩
      exact ⟨v, List.mem_toFinset.2 hv, v'.1.1, mem_univ _, v'.1.2, mem_univ _, h, v', hv', rfl⟩
    refine (sum_le_sum fun i' _ => a1 i').trans ?_
    rw [sum_comm]
    refine sum_le_sum fun v _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [sum_comm]
    have a2 : ∀ σ : Bool, ∑ i', ind (SamePiece (Z \ {l | (g l).val = 0}) v.1.1 b ∧
        ∃ v' ∈ rw i', v'.1 = (b, σ)) ≤ ind (SamePiece (Z \ {l | (g l).val = 0}) v.1.1 b) := by
      intro σ
      by_cases h2 : ∃ i', ∃ v' ∈ rw i', v'.1 = (b, σ)
      · obtain ⟨j, v', hv', e⟩ := h2
        rw [sum_eq_single_of_mem j (mem_univ _)]
        · exact ind_mono And.left
        · intro i' _ hne
          refine ind_neg ?_
          rintro ⟨-, v'', hv'', e'⟩
          exact hne (O.once i' j v'' hv'' v' hv'
            (cut_eq_of_end hM (O.sub i' v'' hv'') (O.sub j v' hv') (e := (b, σ)) (.inl e'.symm) (.inl e.symm)))
      · rw [sum_eq_zero fun i' _ => ind_neg fun h => h2 ⟨i', h.2⟩]; exact ind_nonneg _
    refine (sum_le_sum fun σ _ => a2 σ).trans ?_
    simp
  refine (sum_le_sum fun g _ => h1 g).trans ?_
  rw [sum_comm]
  have h2 : ∀ v ∈ (rw i).toFinset, ∑ g : Sym2 (End α) → Fin K,
      2 * ∑ b, ind (SamePiece (Z \ {l | (g l).val = 0}) v.1.1 b) ≤
      2 * (2 * K * Fintype.card (Sym2 (End α) → Fin K)) := by
    intro v _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (walk_mean (O.matching W) (hD W) hK v.1.1) (by norm_num)
  refine (sum_le_sum h2).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have h3 : ((rw i).toFinset.card : ℚ) ≤ B := by exact_mod_cast (List.toFinset_card_le _).trans (O.size i)
  have := mul_le_mul_of_nonneg_right h3 (show (0 : ℚ) ≤ 2 * (2 * K * Fintype.card (Sym2 (End α) → Fin K)) by positivity)
  refine this.trans (le_of_eq ?_)
  ring

/-- the piece of a cut of `rw i` has more than `R` pancakes -/
def Long (Z : Links α) (r : Row α) (R : ℕ) : Prop := ∃ v ∈ r, R < {b | SamePiece Z v.1.1 b}.ncard

theorem long_le [Fintype α] [DecidableEq α] (Z : Links α) (r : Row α) (R : ℕ) :
    R * ind (Long Z r R) ≤ ∑ v ∈ r.toFinset, ∑ b, ind (SamePiece Z v.1.1 b) := by
  classical
  by_cases h : Long Z r R
  · rw [ind_pos h, mul_one]
    obtain ⟨v, hv, h⟩ := h
    refine le_trans ?_ (single_le_sum (f := fun v : Visit α => ∑ b, ind (SamePiece Z v.1.1 b))
      (fun v _ => sum_nonneg fun b _ => ind_nonneg _) (List.mem_toFinset.2 hv))
    show (R : ℚ) ≤ ∑ b, ind (SamePiece Z v.1.1 b)
    rw [sum_ind, ← Set.ncard_coe_finset, Finset.coe_filter]
    simp only [mem_univ, true_and]
    exact_mod_cast h.le
  · rw [ind_neg h, mul_zero]
    exact sum_nonneg fun v _ => sum_nonneg fun b _ => ind_nonneg _

theorem RS.long_mean [Fintype α] [DecidableEq α] (O : RS G rw B) (hD : ∀ W, Dir (Y G rw W)) {K : ℕ} (hK : 0 < K) (R : ℕ)
    (W : Set ι) (i : ι) :
    R * ∑ g : Sym2 (End α) → Fin K, ind (Long (Y G rw W \ {l | (g l).val = 0}) (rw i) R) ≤
      (2 * B * K : ℚ) * Fintype.card (Sym2 (End α) → Fin K) := by
  classical
  set Z := Y G rw W
  rw [mul_sum]
  have h1 : ∀ g : Sym2 (End α) → Fin K, R * ind (Long (Z \ {l | (g l).val = 0}) (rw i) R) ≤
      ∑ v ∈ (rw i).toFinset, ∑ b, ind (SamePiece (Z \ {l | (g l).val = 0}) v.1.1 b) := fun g => long_le _ _ _
  refine (sum_le_sum fun g _ => h1 g).trans ?_
  rw [sum_comm]
  have h2 : ∀ v ∈ (rw i).toFinset, ∑ g : Sym2 (End α) → Fin K,
      ∑ b, ind (SamePiece (Z \ {l | (g l).val = 0}) v.1.1 b) ≤ 2 * K * Fintype.card (Sym2 (End α) → Fin K) :=
    fun v _ => walk_mean (O.matching W) (hD W) hK v.1.1
  refine (sum_le_sum h2).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have h3 : ((rw i).toFinset.card : ℚ) ≤ B := by exact_mod_cast (List.toFinset_card_le _).trans (O.size i)
  have := mul_le_mul_of_nonneg_right h3 (show (0 : ℚ) ≤ 2 * K * Fintype.card (Sym2 (End α) → Fin K) by positivity)
  refine this.trans (le_of_eq ?_)
  ring

/-- **Most rows can be scheduled**, if rows on short pieces have their cuts on different pieces. -/
theorem exists_fine (B : ℕ) (ε : ℚ) (hε : 0 < ε) : ∃ m R : ℕ, ∀ (α : Type) [Fintype α] [DecidableEq α] (ι : Type) [Fintype ι] (P : Stack α)
    (G : Links α) (rw : ι → Row α), Full P → G ⊆ links P → RS G rw B → (∀ W, Dir (Y G rw W)) →
    (∀ (W : Set ι) (X : Links α) (i : ι), i ∉ W → ¬ Long (Y G rw W \ X) (rw i) R →
      (rw i).Pairwise fun v v' => ¬ SamePiece (Y G rw W \ X) v.1.1 v'.1.1) →
    ∃ (X : Links α) (f : ι → Fin m) (good : Set ι), Fine G X rw f good ∧
      ((goodᶜ.ncard : ℚ) + (G ∩ X).ncard) ≤ ε * Fintype.card α := by
  classical
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * (2 * B + 1) / ε)
  have hK0 : (0 : ℚ) < K := lt_of_le_of_lt (by positivity) hK
  obtain ⟨q, hq⟩ := exists_nat_gt (4 / ε)
  have hq0 : (0 : ℚ) < q := lt_of_le_of_lt (by positivity) hq
  obtain ⟨m₁, hm⟩ := exists_nat_gt (4 * (q * (4 * B * K)) / ε)
  have hm0 : (0 : ℚ) < m₁ := lt_of_le_of_lt (by positivity) hm
  set m := q * m₁ + m₁ with hmdef
  obtain ⟨R, hR⟩ := exists_nat_gt (4 * (m * (2 * B * K)) / ε)
  have hR0 : (0 : ℚ) < R := lt_of_le_of_lt (by positivity) hR
  refine ⟨m, R, fun α _ _ ι _ P G rw hP hG O hD hleg => ?_⟩
  set n := Fintype.card α
  have hKp : 0 < K := by exact_mod_cast hK0
  have hcι : (Fintype.card ι : ℚ) ≤ n := by exact_mod_cast O.count hP hG
  set e₀ : ℚ := ε / 4
  -- long pieces
  let Ψ : (ι → Fin m) → (Sym2 (End α) → Fin K) → ℚ := fun f g => ∑ c : Fin m, ∑ i,
    ind (Long (Y G rw {k | f k < c} \ {l | (g l).val = 0}) (rw i) R)
  have hΨ : ∀ f, ∑ g, Ψ f g ≤ n * e₀ * Fintype.card (Sym2 (End α) → Fin K) := by
    intro f
    set Γ : ℚ := ((Fintype.card (Sym2 (End α) → Fin K) : ℕ) : ℚ) with hΓ
    have hΓ0 : 0 ≤ Γ := Nat.cast_nonneg _
    have h1 : ∀ c : Fin m, ∀ i, ∑ g : Sym2 (End α) → Fin K,
        ind (Long (Y G rw {k | f k < c} \ {l | (g l).val = 0}) (rw i) R) ≤ (2 * B * K : ℚ) * Γ / R := by
      intro c i
      rw [le_div_iff₀ hR0, mul_comm]; exact O.long_mean hD hKp R _ i
    calc _ = ∑ c : Fin m, ∑ i, ∑ g : Sym2 (End α) → Fin K,
          ind (Long (Y G rw {k | f k < c} \ {l | (g l).val = 0}) (rw i) R) := by
          rw [sum_comm]; exact sum_congr rfl fun c _ => sum_comm
      _ ≤ ∑ _c : Fin m, ∑ _i : ι, (2 * B * K : ℚ) * Γ / R := sum_le_sum fun c _ => sum_le_sum fun i _ => h1 c i
      _ = m * (Fintype.card ι * ((2 * B * K : ℚ) * Γ / R)) := by simp
      _ ≤ m * (n * ((2 * B * K : ℚ) * Γ / R)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcι ?_) (Nat.cast_nonneg _); positivity
      _ = n * (m * (2 * B * K) / R) * Γ := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hΓ0
          rw [div_le_iff₀ hR0]; rw [div_lt_iff₀ hε] at hR; simp only [e₀]; linarith
  obtain ⟨f, g, h⟩ := exists_colour' (m₀ := q * m₁) (m₁ := m₁) (K := K) hKp (by exact_mod_cast hm0)
    (2 * B) n (4 * B * K) (by positivity)
    (fun i : ι => ((rw i).map cut ++ contacts (rw i)).toFinset) (fun i => by
      have h1 := O.size i
      have h2 := contacts_length (rw i)
      have h3 := List.toFinset_card_le ((rw i).map cut ++ contacts (rw i))
      rw [List.length_append, List.length_map] at h3
      exact_mod_cast (by omega : _ ≤ 2 * B)) G.toFinite.toFinset (by
      rw [← Set.ncard_eq_toFinset_card]
      exact_mod_cast (Set.ncard_le_ncard hG (Set.toFinite _)).trans (links_card hP)) hcι (by positivity)
    (fun W g i i' => Meet (Y G rw W \ {l | (g l).val = 0}) (rw i) (rw i')) (fun W i => O.meet_mean hD hKp W i) Ψ e₀ hΨ
  set bd : Set ι := {i | Restart.Bad (q * m₁) (fun i : ι => ((rw i).map cut ++ contacts (rw i)).toFinset)
    (fun W g i i' => Meet (Y G rw W \ {l | (g l).val = 0}) (rw i) (rw i')) f g i} with hbd
  set lg : Set ι := {i | Long (Y G rw {k | f k < f i} \ {l | (g l).val = 0}) (rw i) R} with hlg
  refine ⟨{l | (g l).val = 0}, f, (bd ∪ lg)ᶜ, ⟨fun i hi => ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩ hl
    refine hi (.inl (.inr (.inl ⟨cut v, ?_, hl⟩)))
    rw [List.mem_toFinset, List.mem_append]
    exact .inl (List.mem_map_of_mem hv)
  · intro l h1 hl
    refine hi (.inl (.inr (.inl ⟨l, ?_, hl⟩)))
    rw [List.mem_toFinset, List.mem_append]
    exact .inr h1
  · exact fun i hi i' h1 h2 h3 => hi (.inl (.inr (.inr ⟨i', h1, h2, h3⟩)))
  · exact fun i hi => hleg _ _ i (fun h => lt_irrefl (f i) h) fun h => hi (.inr h)
  · have e2 : G ∩ {l | (g l).val = 0} = {l | l ∈ G.toFinite.toFinset ∧ (g l).val = 0} := by ext; simp
    have e3 : (lg.ncard : ℚ) ≤ Ψ f g := by
      rw [show lg = ((univ.filter fun i => Long (Y G rw {k | f k < f i} \ {l | (g l).val = 0}) (rw i) R : Finset ι) : Set ι) by ext; simp [hlg],
        Set.ncard_coe_finset, ← sum_ind]
      simp only [Ψ]
      rw [sum_comm]
      exact sum_le_sum fun i _ => single_le_sum (f := fun c : Fin m => ind (Long (Y G rw {k | f k < c} \ {l | (g l).val = 0}) (rw i) R))
        (fun c _ => ind_nonneg _) (mem_univ (f i))
    have e4 : ((bd ∪ lg).ncard : ℚ) ≤ bd.ncard + lg.ncard := by exact_mod_cast Set.ncard_union_le _ _
    rw [compl_compl, e2]
    refine le_trans ?_ (h.trans ?_)
    · linarith
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have t1 : (m₁ : ℚ) / ((q * m₁ : ℕ) + m₁) ≤ ε / 4 := by
      push_cast
      rw [show (q : ℚ) * m₁ + m₁ = (q + 1) * m₁ by ring, div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hq
      nlinarith
    have t2 : (2 * (B : ℚ) + 1) / K ≤ ε / 4 := by
      rw [div_le_iff₀ hK0]; rw [div_lt_iff₀ hε] at hK; linarith
    have t3 : ((q * m₁ : ℕ) : ℚ) * (4 * B * K) / m₁ ^ 2 ≤ ε / 4 := by
      push_cast
      rw [show (q : ℚ) * m₁ * (4 * B * K) / m₁ ^ 2 = q * (4 * B * K) / m₁ by field_simp, div_le_iff₀ hm0]
      rw [div_lt_iff₀ hε] at hm; linarith
    simp only [e₀]
    linarith

end Pancake.FT.Scat
