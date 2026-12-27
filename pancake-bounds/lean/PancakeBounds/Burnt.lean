import PancakeBounds.BurntCount
import PancakeBounds.JoiningProof
import PancakeBounds.PlanMain

/-!
# Burnt pancakes: an upper bound below `2 n`

`burnt n` is the least `m` such that every stack of `n` burnt pancakes can be sorted, all burnt sides down, with at
most `m` flips. `burnt_upper`: `burnt n ≤ (148/81 + ε) n + C`. The proof uses `joining` of Qin, Sun and Wang (arXiv
2612.29200) with signs, two plans made of roles, and gluing of common links.
-/

namespace Pancake.FT
open Pancake.Rows Finset

/-- all pancakes in order, all with the end `true` on top -/
def sorted (n : ℕ) : Stack (Fin n) := (List.finRange n).map fun a => (a, true)

/-- **The burnt pancake number**: the least `m` such that from every signed stack of the `n` pancakes the sorted
stack is reached with at most `m` signed prefix flips -/
noncomputable def burnt (n : ℕ) : ℕ :=
  sInf {m | ∀ T : Stack (Fin n), Full T → ∃ k ≤ m, SReach k T (sorted n)}

theorem sorted_full (n : ℕ) : Full (sorted n) := by
  have : (sorted n).map Prod.fst = List.finRange n := by simp [sorted, Function.comp_def]
  exact ⟨this ▸ List.nodup_finRange n, fun a => this ▸ List.mem_finRange a⟩

namespace Burnt

variable {α : Type}

/-! ### Blocks -/

theorem exists_blocks [Fintype α] [DecidableEq α] {P : Stack α} (hP : Full P) {K : ℕ} (hK : 0 < K) :
    ∃ (G : Links α) (blk : α → ℕ), G ⊆ links P ∧ (∀ e f : End α, s(e, f) ∈ G → blk e.1 = blk f.1) ∧
      (∀ c, {a | blk a = c}.ncard ≤ K) ∧ (links P \ G).ncard ≤ Fintype.card α / K + 1 := by
  let idx : α → ℕ := fun a => (P.map Prod.fst).idxOf a
  have hidx : ∀ A x B, P = A ++ x :: B → idx x.1 = A.length := by
    rintro A x B rfl
    have hn := hP.1
    rw [List.map_append, List.nodup_append] at hn
    have : x.1 ∉ A.map Prod.fst := fun h => hn.2.2 _ h _ (by simp) rfl
    simp only [idx, List.map_append, List.map_cons]
    rw [List.idxOf_append_of_notMem this]; simp
  have hinj : Function.Injective idx := fun a b h => (List.idxOf_inj (hP.2 a)).1 h
  refine ⟨{l | l ∈ links P ∧ ∀ e f : End α, l = s(e, f) → idx e.1 / K = idx f.1 / K}, fun a => idx a / K,
    fun l h => h.1, fun e f h => h.2 e f rfl, fun c => ?_, ?_⟩
  · have := card_rel (A := {a | idx a / K = c}) (B := (Finset.Ico (c * K) (c * K + K) : Set ℕ))
      (Finset.finite_toSet _) (fun a m => idx a = m) (fun a ha => ⟨_, ?_, rfl⟩)
      fun a b m _ _ h h' => hinj (h.trans h'.symm)
    · rwa [Set.ncard_coe_finset, Nat.card_Ico, Nat.add_sub_cancel_left] at this
    · have ha : idx a / K = c := ha
      have h1 := Nat.div_add_mod (idx a) K
      have h2 := Nat.mod_lt (idx a) hK
      rw [ha, mul_comm] at h1
      rw [Finset.coe_Ico, Set.mem_Ico]; omega
  · refine (card_rel (B := {m : ℕ | K ∣ m ∧ m ≤ Fintype.card α})
      ((Set.finite_Iic (Fintype.card α)).subset fun m h => h.2)
      (fun l m => ∃ A x y B, P = A ++ x :: y :: B ∧ l = s(lower x, y) ∧ m = A.length + 1) ?_ ?_).trans
      (card_dvd hK _ id Function.injective_id fun m h => h)
    · rintro l ⟨h1, h2⟩
      obtain ⟨A, x, y, B, h3, rfl⟩ := links_iff.1 h1
      refine ⟨A.length + 1, ⟨?_, ?_⟩, A, x, y, B, h3, rfl, rfl⟩
      · by_contra h4
        refine h2 ⟨h1, ?_⟩
        have e1 : idx (lower x).1 = A.length := hidx A x _ h3
        have e2 : idx y.1 = A.length + 1 := by
          rw [hidx (A ++ [x]) y B (by simp [h3])]; simp
        have e3 : A.length / K = (A.length + 1) / K := (Nat.succ_div_of_not_dvd h4).symm
        rintro e f hef
        rcases Sym2.eq_iff.1 hef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [e1, e2, e3]
        · rw [e1, e2, e3]
      · have h4 : (P.map Prod.fst).length ≤ Fintype.card α := hP.1.length_le_card
        rw [h3] at h4; simp at h4; omega
    · rintro l l' m - - ⟨A, x, y, B, h1, rfl, h2⟩ ⟨A', x', y', B', h1', rfl, h2'⟩
      obtain ⟨-, h3⟩ := List.append_inj (h1.symm.trans h1') (by omega)
      simp only [List.cons.injEq] at h3
      rw [h3.1, h3.2.1]

/-! ### Stacks without a common link -/

theorem loose_card [Fintype α] {T : Stack α} (hT : Full T) {G : Links α} {L : ℕ}
    (hL : (links T \ G).ncard ≤ L) : (loose G).card ≤ 2 * L + 2 := by
  classical
  have := unlinked_card hT hL
  unfold loose; convert this

/-- the two plans, for two stacks without a common link -/
theorem two_plans [Fintype α] [DecidableEq α] {P Q : Stack α} (hP : Full P) (hQ : Full Q)
    (hPQ : Disjoint (links P) (links Q)) {K : ℕ} (hK : 0 < K) :
    ∃ (GP GQ E F : Links α) (opsP opsQ : List (List (Row α))), GP ⊆ links P ∧ GQ ⊆ links Q ∧
      (links P \ GP).ncard ≤ Fintype.card α / K + 1 ∧ (links Q \ GQ).ncard ≤ Fintype.card α / K + 1 ∧
      Disjoint E F ∧ IsPlan GP F E opsP ∧ IsPlan GQ E F opsQ ∧ Flexible GP opsP 3 (3 * (2 * K)) ∧
      Flexible GQ opsQ 3 (3 * (2 * K)) ∧
      28 * Fintype.card α ≤ 162 * (E.ncard + F.ncard) + 140 * (Fintype.card α / K + 2) := by
  classical
  obtain ⟨GP, bP, gP, cP, kP, lP⟩ := exists_blocks hP hK
  obtain ⟨GQ, bQ, gQ, cQ, kQ, lQ⟩ := exists_blocks hQ hK
  set L := Fintype.card α / K + 1
  have mP := matching_of_realizes hP gP
  have mQ := matching_of_realizes hQ gQ
  have dPQ : Disjoint GP GQ := hPQ.mono gP gQ
  set p := mate GP with hp
  set q := mate GQ with hq
  have pp : ∀ e, p (p e) = e := mate_mate mP
  have qq : ∀ e, q (q e) = e := mate_mate mQ
  obtain ⟨X, X1, X2, X3⟩ := pack_main hP gP mQ (fun e f h => link_ne hQ (gQ h)) dPQ (fun _ => False) ∅
    (by simp) (loose_card hP lP) (loose_card hQ lQ)
  let E : Links α := {l | ∃ x ∈ X, l = s(q x, x)}
  let S : Finset (End α) := X.biUnion fun x =>
    [x, lower x, q x, lower (q x), p x, p (lower x), p (q x), p (lower (q x))].toFinset
  have hS : S.card ≤ X.card * 8 :=
    card_biUnion_le_card_mul _ _ _ fun x _ => (List.toFinset_card_le _).trans (by simp)
  obtain ⟨Y, Y1, Y2, Y3⟩ := pack_main hQ gQ mP (fun e f h => link_ne hP (gP h)) dPQ.symm
    (fun y => (∃ l ∈ tri q p y, l ∈ E) ∨ ∃ x ∈ X, s(p y, y) ∈ tri p q x) S (by
      intro y hy
      have key : ∃ x ∈ X, y ∈ [x, lower x, q x, lower (q x), p x, p (lower x), p (q x), p (lower (q x))] ∧
          p y ∈ [x, lower x, q x, lower (q x), p x, p (lower x), p (q x), p (lower (q x))] := by
        rcases hy with ⟨l, hl, x, hx, h1⟩ | ⟨x, hx, h1⟩
        · refine ⟨x, hx, ?_⟩
          have h2 : ∃ a, (y = lower a ∨ y = p a ∨ y = a) ∧ (a = q x ∨ a = x) := by
            simp only [tri, List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl
            · exact ⟨lower y, .inl (lower_lower_end _).symm, (Sym2.eq_iff.1 h1).elim (fun h => .inr h.2) fun h => .inl h.2⟩
            · exact ⟨p y, .inr (.inl (pp y).symm), (Sym2.eq_iff.1 h1).elim (fun h => .inr h.2) fun h => .inl h.2⟩
            · exact ⟨y, .inr (.inr rfl), (Sym2.eq_iff.1 h1).imp And.left And.left⟩
          obtain ⟨a, ha, hb⟩ := h2
          rcases hb with rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> simp [pp]
        · refine ⟨x, hx, ?_⟩
          have h2 : ∃ b, (b = x ∨ b = lower x ∨ b = q x) ∧ (y = b ∨ y = p b) := by
            simp only [tri, List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with h1 | h1 | h1
            · exact ⟨lower x, .inr (.inl rfl), (Sym2.eq_iff.1 h1).imp And.right And.right⟩
            · exact ⟨q x, .inr (.inr rfl), (Sym2.eq_iff.1 h1).imp And.right And.right⟩
            · exact ⟨x, .inl rfl, (Sym2.eq_iff.1 h1).symm.imp And.right And.right⟩
          obtain ⟨b, hb, ha⟩ := h2
          rcases hb with rfl | rfl | rfl <;> rcases ha with rfl | rfl <;> simp [pp]
      obtain ⟨x, hx, h1, h2⟩ := key
      exact ⟨mem_biUnion.2 ⟨x, hx, List.mem_toFinset.2 h1⟩, mem_biUnion.2 ⟨x, hx, List.mem_toFinset.2 h2⟩⟩)
    (loose_card hQ lQ) (loose_card hP lP)
  let F : Links α := {l | ∃ y ∈ Y, l = s(p y, y)}
  have hE : E ⊆ GQ := by
    rintro l ⟨x, hx, rfl⟩
    rw [Sym2.eq_swap]; exact (X1 x hx).1.link
  have hF : F ⊆ GP := by
    rintro l ⟨x, hx, rfl⟩
    rw [Sym2.eq_swap]; exact (Y1 x hx).1.link
  obtain ⟨opsP, a1, a2⟩ := burnt_plan hP gP hF p q X (fun x hx => (X1 x hx).1.nodup)
    (fun x hx l hl => ⟨(X1 x hx).1.sub l hl, by
      rintro ⟨y, hy, rfl⟩
      exact (Y1 y hy).2 (.inr ⟨x, hx, hl⟩)⟩)
    (fun x hx h => Set.disjoint_left.1 dPQ h (hE ⟨x, hx, rfl⟩))
    (fun x hx => link_ne hQ (gQ (hE ⟨x, hx, rfl⟩))) X2 bP cP kP
  obtain ⟨opsQ, b1, b2⟩ := burnt_plan hQ gQ hE q p Y (fun x hx => (Y1 x hx).1.nodup)
    (fun x hx l hl => ⟨(Y1 x hx).1.sub l hl, fun h => (Y1 x hx).2 (.inl ⟨l, hl, h⟩)⟩)
    (fun x hx h => Set.disjoint_left.1 dPQ (hF ⟨x, hx, rfl⟩) h)
    (fun x hx => link_ne hP (gP (hF ⟨x, hx, rfl⟩))) Y2 bQ cQ kQ
  refine ⟨GP, GQ, E, F, opsP, opsQ, gP, gQ, lP, lQ, (dPQ.mono hF hE).symm, a1, b1, a2, b2, ?_⟩
  -- different roles make different links
  have cnt : ∀ (p q : End α → End α) (X : Finset (End α)), Apart (tri p q) X →
      {l | ∃ x ∈ X, l = s(q x, x)}.ncard = X.card := by
    intro p q X hX
    have e : {l | ∃ x ∈ X, l = s(q x, x)} = (fun x => s(q x, x)) '' (X : Set (End α)) := by
      ext l; simp [eq_comm]
    rw [e, Set.InjOn.ncard_image, Set.ncard_coe_finset]
    intro x hx y hy h
    rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · refine hX x hx y hy s(x, p x) (by simp [tri]) ?_
      rw [h]; simp [tri, Sym2.eq_swap]
  have e1 : E.ncard = X.card := cnt p q X X2
  have e2 : F.ncard = Y.card := cnt q p Y Y2
  rw [e1, e2]
  simp only [card_empty] at X3
  omega

/-! ### Common links -/

variable {κ : Type}

theorem flat_append (Y : κ → Stack α) (V W : Stack κ) : flat Y (V ++ W) = flat Y V ++ flat Y W :=
  List.flatMap_append

/-- a flip of the glued stack is one flip of the stack -/
theorem reach_flat (Y : κ → Stack α) {m : ℕ} {W W' : Stack κ} (h : SReach m W W') :
    SReach m (flat Y W) (flat Y W') := by
  induction h with
  | refl T => exact .refl _
  | step A B _ ih =>
    rw [flat_append, flat_rv] at ih
    rw [flat_append]
    exact .step _ _ ih

theorem lift_part [DecidableEq α] {x : End α} {c : α} (Y : {a // a ≠ c} → Stack α)
    (hY : ∀ i, i.1 ≠ x.1 → Y i = [(i.1, true)]) : ∀ A : Stack α, (∀ a ∈ A, a.1 ≠ x.1 ∧ a.1 ≠ c) →
      ∃ W : Stack {a // a ≠ c}, (W.map Prod.fst).map Subtype.val = A.map Prod.fst ∧ flat Y W = A
  | [], _ => ⟨[], rfl, rfl⟩
  | a :: A, h => by
    obtain ⟨W, h1, h2⟩ := lift_part Y hY A fun b hb => h b (List.mem_cons_of_mem _ hb)
    obtain ⟨h3, h4⟩ := h a List.mem_cons_self
    refine ⟨(⟨a.1, h4⟩, a.2) :: W, by simp [← h1], ?_⟩
    have : flat Y ((⟨a.1, h4⟩, a.2) :: W) = sgn a.2 (Y ⟨a.1, h4⟩) ++ flat Y W := rfl
    rw [this, h2, hY _ h3]
    obtain ⟨a, b⟩ := a
    cases b <;> simp [sgn, rv]

/-- a stack in which the glued pair occurs comes from a glued stack -/
theorem lift_stack [DecidableEq α] {T : Stack α} (hT : Full T) {x : End α} {c : α} (hc : x.1 ≠ c)
    (Y : {a // a ≠ c} → Stack α) (hY : ∀ i, i.1 ≠ x.1 → Y i = [(i.1, true)]) (A B : Stack α) (b : Bool)
    (h : T = A ++ sgn b (Y ⟨x.1, hc⟩) ++ B)
    (hp : ((sgn b (Y ⟨x.1, hc⟩)).map Prod.fst).Perm [x.1, c]) :
    ∃ W : Stack {a // a ≠ c}, Full W ∧ flat Y W = T := by
  have h1 : (T.map Prod.fst).Perm (c :: (A.map Prod.fst ++ x.1 :: B.map Prod.fst)) := by
    rw [h, List.map_append, List.map_append]
    refine ((hp.append_left _).append_right _).trans ?_
    refine List.perm_iff_count.2 fun a => ?_
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega
  have hn := h1.nodup_iff.1 hT.1
  have hm : ∀ a, a ∈ c :: (A.map Prod.fst ++ x.1 :: B.map Prod.fst) := fun a => h1.mem_iff.1 (hT.2 a)
  rw [List.nodup_cons, List.nodup_append, List.nodup_cons] at hn
  obtain ⟨n1, n2, ⟨n3, n4⟩, n5⟩ := hn
  simp only [List.mem_append, List.mem_cons, not_or] at n1
  obtain ⟨V, v1, v2⟩ := lift_part (x := x) Y hY A fun a ha =>
    ⟨fun e => n5 _ (List.mem_map_of_mem ha) _ List.mem_cons_self e, fun e => n1.1 (e ▸ List.mem_map_of_mem ha)⟩
  obtain ⟨U, u1, u2⟩ := lift_part (x := x) Y hY B fun a ha =>
    ⟨fun e => n3 (e ▸ List.mem_map_of_mem ha), fun e => n1.2.2 (e ▸ List.mem_map_of_mem ha)⟩
  have e : ((V ++ (⟨x.1, hc⟩, b) :: U).map Prod.fst).map Subtype.val =
      A.map Prod.fst ++ x.1 :: B.map Prod.fst := by
    rw [List.map_append, List.map_append, v1, List.map_cons, List.map_cons, u1]
  refine ⟨V ++ (⟨x.1, hc⟩, b) :: U, ⟨?_, fun a => ?_⟩, ?_⟩
  · refine List.Nodup.of_map Subtype.val ?_
    rw [e]
    exact List.nodup_append.2 ⟨n2, List.nodup_cons.2 ⟨n3, n4⟩, n5⟩
  · have := (List.mem_cons.1 (hm a.1)).resolve_left a.2
    rw [← e] at this
    obtain ⟨a', h2, h3⟩ := List.mem_map.1 this
    rwa [← Subtype.ext h3]
  · have : flat Y ((⟨x.1, hc⟩, b) :: U) = sgn b (Y ⟨x.1, hc⟩) ++ flat Y U := rfl
    rw [flat_append, this, v2, u2, h, List.append_assoc]

/-- **Gluing.** Two stacks with a common link come from two stacks with one pancake less. -/
theorem glue [Fintype α] [DecidableEq α] {P Q : Stack α} (hP : Full P) (hQ : Full Q) {l : Sym2 (End α)}
    (h : l ∈ links P) (h' : l ∈ links Q) : ∃ c : α, ∃ P' Q' : Stack {a // a ≠ c}, Full P' ∧ Full Q' ∧
      ∀ m, SReach m P' Q' → SReach m P Q := by
  obtain ⟨A, x, y, B, h1, rfl⟩ := links_iff.1 h
  obtain ⟨A', x', y', B', h2, h3⟩ := links_iff.1 h'
  have hc : x.1 ≠ y.1 := (link_ne hP h : (lower x).1 ≠ y.1)
  let Y : {a // a ≠ y.1} → Stack α := fun i => if i.1 = x.1 then sgn x.2 [x, y] else [(i.1, true)]
  have hY : ∀ i, i.1 ≠ x.1 → Y i = [(i.1, true)] := fun i hi => ite_eq_right hi
  have hYx : Y ⟨x.1, hc⟩ = sgn x.2 [x, y] := ite_eq_left rfl
  have ss : ∀ b (L : Stack α), sgn b (sgn b L) = L := by
    intro b L; cases b <;> simp [sgn, rv_rv]
  have sn : ∀ b (L : Stack α), sgn (!b) (sgn b L) = rv L := by
    intro b L; cases b <;> simp [sgn]
  obtain ⟨W, w1, w2⟩ := lift_stack hP hc Y hY A B x.2 (by rw [hYx, ss, h1]; simp) (by rw [hYx, ss]; exact .refl _)
  obtain ⟨W', w1', w2'⟩ : ∃ W : Stack {a // a ≠ y.1}, Full W ∧ flat Y W = Q := by
    rcases Sym2.eq_iff.1 h3 with ⟨h4, rfl⟩ | ⟨h4, h5⟩
    · have h4 : x = x' := by rw [← lower_lower_end x, h4, lower_lower_end]
      subst h4
      exact lift_stack hQ hc Y hY A' B' x.2 (by rw [hYx, ss, h2]; simp) (by rw [hYx, ss]; exact .refl _)
    · have e : rv [x, y] = [x', y'] := by
        rw [← h4, h5]; simp [rv, lower]
      refine lift_stack hQ hc Y hY A' B' (!x.2) (by rw [hYx, sn, e, h2]; simp) ?_
      rw [hYx, sn, rv_fst]; exact List.reverse_perm _
  refine ⟨y.1, W, W', w1, w1', fun m hm => ?_⟩
  rw [← w2, ← w2']; exact reach_flat Y hm

/-! ### The bound -/

/-- **Any two signed stacks.** -/
theorem reach_upper (ε : ℚ) (hε : 0 < ε) : ∃ C : ℚ, ∀ (n : ℕ) (α : Type) [Fintype α] [DecidableEq α],
    Fintype.card α = n → ∀ P Q : Stack α, Full P → Full Q →
      ∃ m : ℕ, SReach m P Q ∧ (m : ℚ) ≤ (148 / 81 + ε) * n + C := by
  obtain ⟨c, h⟩ := batching_joiningS batching
  set c' := max c 0
  have hc : 0 ≤ c' := le_max_right _ _
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * (c' + 1) / ε)
  have hK0 : (0 : ℚ) < K := lt_of_le_of_lt (by positivity) hK
  have hKn : 0 < K := by exact_mod_cast hK0
  obtain ⟨n₀, hn⟩ := h 3 (3 * (2 * K)) (ε / 2) (by positivity)
  refine ⟨2 * (c' + 1) + 3 * n₀ + 3, fun n => ?_⟩
  have hn₀ : (0 : ℚ) ≤ n₀ := n₀.cast_nonneg
  induction n with
  | zero =>
    intro α _ _ hα P Q hP hQ
    obtain ⟨m, h1, h2⟩ := near_sort hP hQ
    have h3 := (Set.ncard_le_ncard (Set.sdiff_subset (s := links Q) (t := links P)) (Set.toFinite _)).trans
      (links_card hQ)
    refine ⟨m, h1, ?_⟩
    have : (m : ℚ) ≤ 3 := by exact_mod_cast (by omega : m ≤ 3)
    push_cast; linarith
  | succ n ih =>
    intro α _ _ hα P Q hP hQ
    by_cases hd : Disjoint (links P) (links Q)
    · by_cases h0 : n₀ ≤ Fintype.card α
      · obtain ⟨GP, GQ, E, F, opsP, opsQ, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := two_plans hP hQ hd hKn
        obtain ⟨m, b1, b2⟩ := hn α h0 P Q GP GQ E F opsP opsQ _ hP hQ a1 a2 a3 a4 a5 a6 a7 a8 a9
        refine ⟨m, b1, b2.trans ?_⟩
        rw [hα] at a10 ⊢
        have a10 : (28 * ((n + 1 : ℕ) : ℚ)) ≤ 162 * (E.ncard + F.ncard) + 140 * (((n + 1) / K : ℕ) + 2) := by
          exact_mod_cast a10
        have f1 : (((n + 1) / K : ℕ) : ℚ) ≤ ((n + 1 : ℕ) : ℚ) / K := Nat.cast_div_le
        set N : ℚ := ((n + 1 : ℕ) : ℚ)
        have hN : 0 ≤ N := Nat.cast_nonneg _
        have f3 : 2 * (c' + 1) * (N / K) ≤ ε * N := by
          rw [div_lt_iff₀ hε] at hK
          rw [← mul_div_assoc, div_le_iff₀ hK0]
          nlinarith
        push_cast
        set u : ℚ := (((n + 1) / K : ℕ) : ℚ) with hu
        have hu0 : 0 ≤ u := Nat.cast_nonneg _
        have g1 : c * (u + 1 + 1) ≤ c' * (u + 1 + 1) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
        have g2 : (c' + 1) * u ≤ (c' + 1) * (N / K) := mul_le_mul_of_nonneg_left f1 (by linarith)
        linarith
      · obtain ⟨m, h1, h2⟩ := near_sort hP hQ
        have h3 := (Set.ncard_le_ncard (Set.sdiff_subset (s := links Q) (t := links P)) (Set.toFinite _)).trans
          (links_card hQ)
        refine ⟨m, h1, ?_⟩
        have h4 : (m : ℚ) ≤ 3 * n₀ + 3 := by exact_mod_cast (by omega : m ≤ 3 * n₀ + 3)
        have h5 : (0 : ℚ) ≤ (148 / 81 + ε) * ((n + 1 : ℕ) : ℚ) := by positivity
        linarith
    · obtain ⟨l, h1, h2⟩ := Set.not_disjoint_iff.1 hd
      obtain ⟨c₀, P', Q', h3, h4, h5⟩ := glue hP hQ h1 h2
      have h6 : Fintype.card {a // a ≠ c₀} = n := by
        have := Fintype.card_subtype_compl (fun a : α => a = c₀)
        rw [Fintype.card_subtype_eq, hα] at this
        simpa using this
      obtain ⟨m, h7, h8⟩ := ih _ h6 P' Q' h3 h4
      refine ⟨m, h5 m h7, h8.trans ?_⟩
      have : (148 / 81 + ε) * (n : ℚ) ≤ (148 / 81 + ε) * ((n + 1 : ℕ) : ℚ) :=
        mul_le_mul_of_nonneg_left (by push_cast; linarith) (by positivity)
      linarith

end Burnt

/-- the infimum in the definition of `burnt` is attained: `burnt n` flips are enough for every stack -/
theorem burnt_spec (n : ℕ) (T : Stack (Fin n)) (hT : Full T) : ∃ k ≤ burnt n, SReach k T (sorted n) := by
  have h : {m | ∀ T : Stack (Fin n), Full T → ∃ k ≤ m, SReach k T (sorted n)}.Nonempty := by
    refine ⟨3 * n + 3, fun T hT => ?_⟩
    obtain ⟨m, h1, h2⟩ := near_sort hT (sorted_full n)
    have h3 := (Set.ncard_le_ncard (Set.sdiff_subset (s := links (sorted n)) (t := links T))
      (Set.toFinite _)).trans (links_card (sorted_full n))
    rw [Fintype.card_fin] at h3
    exact ⟨m, by omega, h1⟩
  exact Nat.sInf_mem h T hT

/-- **Burnt pancakes.** For every `ε > 0` there is `C` such that `burnt n ≤ (148/81 + ε) n + C` for all `n`.
Here `148/81 = 2 - 14/81 = 1.827…`. -/
theorem burnt_upper (ε : ℚ) (hε : 0 < ε) :
    ∃ C : ℚ, ∀ n : ℕ, (burnt n : ℚ) ≤ (148 / 81 + ε) * n + C := by
  obtain ⟨C, h⟩ := Burnt.reach_upper ε hε
  refine ⟨C, fun n => ?_⟩
  choose! m h1 h2 using fun T hT => h n (Fin n) (Fintype.card_fin n) T (sorted n) hT (sorted_full n)
  have h3 : burnt n ≤ ⌊(148 / 81 + ε) * n + C⌋₊ :=
    Nat.sInf_le fun T hT => ⟨m T, Nat.le_floor (h2 T hT), h1 T hT⟩
  refine (Nat.cast_le.2 h3).trans (Nat.floor_le ?_)
  exact (Nat.cast_nonneg _).trans (h2 _ (sorted_full n))

end Pancake.FT
