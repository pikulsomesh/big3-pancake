import PancakeBounds.Burnt
import PancakeBounds.BurntGuard
import PancakeBounds.BurntPick

/-!
# Burnt pancakes: the constant `27/16`

`burnt_upper_27_16`: `burnt n ≤ (27/16 + ε) n + C`. A quarter of the links of the second stack is made in the first
plan (`E`), and of the links of the first stack that this plan can spare, a quarter is made in the second plan (`F`).
So `|E| + |F| ≥ (5/16 - o(1)) n`, and the cost is `2 n - |E| - |F| + o(n)`.
-/

namespace Pancake.FT
open Pancake.Rows Finset

namespace Burnt

variable {α : Type}

/-- of the two ends of every chosen link take the one with the smaller weight -/
theorem Indep.light [DecidableEq α] {p q : End α → End α} (qq : ∀ e, q (q e) = e) {S : Finset (End α)}
    (h : Indep p q S) (w : End α → ℕ) : ∃ X : Finset (End α), Indep p q X ∧ (∀ x ∈ X, w x ≤ w (q x)) ∧
      X.card = S.card ∧ ∀ x ∈ X, x ∈ S ∨ q x ∈ S := by
  classical
  let g : End α → End α := fun s => if w s ≤ w (q s) then s else q s
  have hg : ∀ s, g s = s ∨ g s = q s := fun s => by
    by_cases h : w s ≤ w (q s)
    · exact .inl (ite_eq_left h)
    · exact .inr (ite_eq_right h)
  have hg' : ∀ s a, a = g s ∨ a = q (g s) → a = s ∨ a = q s := by
    intro s a ha
    rcases hg s with e | e <;> rw [e] at ha
    · exact ha
    · rw [qq] at ha; exact ha.symm
  refine ⟨S.image g, ?_, ?_, card_image_of_injOn ?_, ?_⟩
  · intro x hx y hy a ha b hb
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hy
    obtain ⟨h1, h2, h3⟩ := h s hs t ht a (hg' _ _ ha) b (hg' _ _ hb)
    exact ⟨h1, h2, fun e => by rw [h3 e]⟩
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
    by_cases h : w s ≤ w (q s)
    · have : g s = s := ite_eq_left h
      rw [this]; exact h
    · have : g s = q s := ite_eq_right h
      rw [this, qq]; omega
  · intro s hs t ht e
    exact (h s hs t ht (g s) (hg s) (g t) (hg t)).2.2 e
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
    rcases hg s with e | e <;> rw [e]
    · exact .inl hs
    · rw [qq]; exact .inr hs

/-- the plan for ends that are chosen well -/
theorem indep_plan [Fintype α] [DecidableEq α] {G F : Links α} {T : Stack α} (hT : Full T) (hG : G ⊆ links T)
    (hF : F ⊆ G) (far p q : End α → End α) {X : Finset (End α)} (hX : Indep p q X)
    (sub : ∀ x ∈ X, ∀ a, (a = x ∨ a = q x) → s(a, p a) ∈ G \ F)
    (new : ∀ x ∈ X, s(q x, x) ∉ G) (ne : ∀ x ∈ X, (q x).1 ≠ x.1)
    (low : ∀ x ∈ X, ∀ y ∈ X, far x ≠ y ∧ far x ≠ q y) (free : ∀ x ∈ X, ∀ f, s(far x, f) ∉ F)
    (far_eq : ∀ x ∈ X, far x = lower x ∨ ∃ u, s(lower x, u) ∈ F ∧ far x = lower u)
    {blk : α → ℕ} (hb : ∀ e f : End α, s(e, f) ∈ G → blk e.1 = blk f.1) {K : ℕ}
    (hK : ∀ c, {a | blk a = c}.ncard ≤ K) (hw : ∀ x ∈ X, room T blk x ≤ room T blk (q x)) :
    ∃ ops, IsPlan G F {l | ∃ x ∈ X, l = s(q x, x)} ops ∧
      Flexible G ops (5 ^ (K + 2) * 2) (5 ^ (K + 2) * 2 * (2 * K)) := by
  have mem : ∀ x l, l ∈ gl p q (.inl x) → ∃ a, (a = x ∨ a = q x) ∧ l = s(a, p a) := by
    intro x l hl
    simp only [gl, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨q x, .inr rfl, Sym2.eq_swap⟩
    · exact ⟨x, .inl rfl, rfl⟩
  refine guard_plan hT hG hF far p q X ?_ ?_ new ne ?_ low free far_eq (room T blk)
    (fun e f h => room_lt hT (hG h) (hb (lower e) f h)) (room_le hK) hw blk hb hK
  · intro x hx
    simp only [gl, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
      and_true]
    intro h
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact (hX x hx x hx _ (.inr rfl) _ (.inl rfl)).1 h1
    · exact ne x hx (congrArg Prod.fst h1)
  · intro x hx l hl
    obtain ⟨a, ha, rfl⟩ := mem x l hl
    exact sub x hx a ha
  · intro x hx y hy l hl hl'
    obtain ⟨a, ha, rfl⟩ := mem x l hl
    obtain ⟨b, hb, e⟩ := mem y _ hl'
    rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact (hX x hx y hy a ha b hb).2.2 h1
    · exact absurd h1 (hX x hx y hy a ha b hb).1

/-- the contacts of different chosen ends are different -/
theorem Indep.card_contacts {p q : End α → End α} {X : Finset (End α)} (h : Indep p q X) :
    {l | ∃ x ∈ X, l = s(q x, x)}.ncard = X.card := by
  have e : {l | ∃ x ∈ X, l = s(q x, x)} = (fun x => s(q x, x)) '' (X : Set (End α)) := by
    ext l; simp [eq_comm]
  rw [e, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  intro x hx y hy h'
  rcases Sym2.eq_iff.1 h' with ⟨-, h1⟩ | ⟨-, h1⟩
  · exact h1
  · exact (h x hx y hy x (.inl rfl) _ (.inr rfl)).2.2 h1

/-- the two plans, for two stacks without a common link -/
theorem two_plans' [Fintype α] [DecidableEq α] {P Q : Stack α} (hP : Full P) (hQ : Full Q)
    (hPQ : Disjoint (links P) (links Q)) {K : ℕ} (hK : 0 < K) :
    ∃ (GP GQ E F : Links α) (opsP opsQ : List (List (Row α))), GP ⊆ links P ∧ GQ ⊆ links Q ∧
      (links P \ GP).ncard ≤ Fintype.card α / K + 1 ∧ (links Q \ GQ).ncard ≤ Fintype.card α / K + 1 ∧
      Disjoint E F ∧ IsPlan GP F E opsP ∧ IsPlan GQ E F opsQ ∧
      Flexible GP opsP (5 ^ (K + 2) * 2) (5 ^ (K + 2) * 2 * (2 * K)) ∧
      Flexible GQ opsQ (5 ^ (K + 2) * 2) (5 ^ (K + 2) * 2 * (2 * K)) ∧
      5 * Fintype.card α ≤ 16 * (E.ncard + F.ncard) + 20 * (Fintype.card α / K + 2) := by
  classical
  obtain ⟨GP, bP, gP, cP, kP, lP⟩ := exists_blocks hP hK
  obtain ⟨GQ, bQ, gQ, cQ, kQ, lQ⟩ := exists_blocks hQ hK
  have mP := matching_of_realizes hP gP
  have mQ := matching_of_realizes hQ gQ
  have dPQ : Disjoint GP GQ := hPQ.mono gP gQ
  have zP := loose_card hP lP
  have zQ := loose_card hQ lQ
  set p := mate GP with hp
  set q := mate GQ with hq
  have pp : ∀ e, p (p e) = e := mate_mate mP
  have qq : ∀ e, q (q e) = e := mate_mate mQ
  have link : ∀ {A : Links α} {e : End α}, e ∉ loose A → s(e, mate A e) ∈ A := fun {A e} h => mate_mem (by
    by_contra h'; exact h (mem_filter.2 ⟨mem_univ _, h'⟩))
  -- the links that the first plan makes
  obtain ⟨S, S1, S2, S3⟩ := pick_links hQ gQ mP dPQ (loose GP) (subset_refl _)
  obtain ⟨X, X1, X2, X3, X4⟩ := S1.light qq (room P bP)
  let E : Links α := {l | ∃ x ∈ X, l = s(q x, x)}
  have X5 : ∀ x ∈ X, s(x, q x) ∈ GQ ∧ ∀ a, (a = x ∨ a = q x) → s(a, p a) ∈ GP := by
    intro x hx
    rcases X4 x hx with h | h
    · obtain ⟨h1, h2, h3⟩ := S2 x h
      refine ⟨h1, ?_⟩
      rintro a (rfl | rfl)
      exacts [link h2, link h3]
    · obtain ⟨h1, h2, h3⟩ := S2 _ h
      have e : mate GQ (q x) = x := qq x
      rw [e] at h1 h3
      refine ⟨by rwa [Sym2.eq_swap], ?_⟩
      rintro a (rfl | rfl)
      exacts [link h3, link h2]
  -- the links that the second plan makes
  let Bd : Finset (End α) := loose GQ ∪ X ∪ X.image q ∪ X.image lower
  have hBd : Bd.card ≤ (loose GQ).card + 3 * X.card := by
    change (loose GQ ∪ X ∪ X.image q ∪ X.image lower).card ≤ _
    have u1 := card_union_le (loose GQ ∪ X ∪ X.image q) (X.image lower)
    have u2 := card_union_le (loose GQ ∪ X) (X.image q)
    have u3 := card_union_le (loose GQ) X
    have u4 : (X.image q).card ≤ X.card := card_image_le
    have u5 : (X.image lower).card ≤ X.card := card_image_le
    omega
  obtain ⟨S', T1, T2, T3⟩ := pick_links hP gP mQ dPQ.symm Bd (fun e he => by simp [Bd, he])
  obtain ⟨Y, Y1, Y2, Y3, Y4⟩ := T1.light pp (room Q bQ)
  let F : Links α := {l | ∃ y ∈ Y, l = s(p y, y)}
  have Y5 : ∀ y ∈ Y, s(y, p y) ∈ GP ∧ ∀ b, (b = y ∨ b = p y) → b ∉ Bd := by
    intro x hx
    rcases Y4 x hx with h | h
    · obtain ⟨h1, h2, h3⟩ := T2 x h
      refine ⟨h1, ?_⟩
      rintro a (rfl | rfl)
      exacts [h2, h3]
    · obtain ⟨h1, h2, h3⟩ := T2 _ h
      have e : mate GP (p x) = x := pp x
      rw [e] at h1 h3
      refine ⟨by rwa [Sym2.eq_swap], ?_⟩
      rintro a (rfl | rfl)
      exacts [h3, h2]
  have B1 : ∀ x ∈ X, x ∈ Bd ∧ q x ∈ Bd ∧ lower x ∈ Bd := fun x hx =>
    ⟨by simp [Bd, hx], by
      have := mem_image_of_mem q hx
      simp only [Bd, mem_union]; exact .inl (.inr this), by
      have := mem_image_of_mem lower hx
      simp only [Bd, mem_union]; exact .inr this⟩
  have hE : E ⊆ GQ := by
    rintro l ⟨x, hx, rfl⟩
    rw [Sym2.eq_swap]; exact (X5 x hx).1
  have hF : F ⊆ GP := by
    rintro l ⟨x, hx, rfl⟩
    rw [Sym2.eq_swap]; exact (Y5 x hx).1
  have E1 : ∀ a f, s(a, f) ∈ E → ∃ x ∈ X, a = x ∨ a = q x := by
    rintro a f ⟨x, hx, h⟩
    exact ⟨x, hx, (Sym2.eq_iff.1 h).symm.imp And.left And.left⟩
  have F1 : ∀ a f, s(a, f) ∈ F → a ∉ Bd := by
    rintro a f ⟨x, hx, h⟩
    exact (Y5 x hx).2 a ((Sym2.eq_iff.1 h).symm.imp And.left And.left)
  obtain ⟨opsP, a1, a2⟩ := indep_plan hP gP hF lower p q X1
    (fun x hx a ha => ⟨(X5 x hx).2 a ha, fun h => F1 _ _ h (by
      rcases ha with rfl | rfl
      exacts [(B1 _ hx).1, (B1 _ hx).2.1])⟩)
    (fun x hx h => Set.disjoint_left.1 dPQ h (hE ⟨x, hx, rfl⟩))
    (fun x hx => link_ne hQ (gQ (hE ⟨x, hx, rfl⟩)))
    (fun x hx y hy => ⟨(X1 x hx y hy _ (.inl rfl) _ (.inl rfl)).2.1, (X1 x hx y hy _ (.inl rfl) _ (.inr rfl)).2.1⟩)
    (fun x hx f h => F1 _ _ h (B1 x hx).2.2) (fun _ _ => .inl rfl) cP kP X2
  -- in the second plan a chosen pancake can hang on a kept link
  let far : End α → End α := fun y => if ∃ x ∈ X, lower y = x ∨ lower y = q x then lower (q (lower y)) else lower y
  have far1 : ∀ y ∈ Y, (∃ x ∈ X, lower y = q x ∧ far y = lower x) ∨
      ((∀ x ∈ X, lower y ≠ x ∧ lower y ≠ q x) ∧ far y = lower y) := by
    intro y hy
    by_cases h : ∃ x ∈ X, lower y = x ∨ lower y = q x
    · have e : far y = lower (q (lower y)) := ite_eq_left h
      obtain ⟨x, hx, h | h⟩ := h
      · exact absurd ((lower_lower_end y).symm.trans (congrArg lower h) ▸ (B1 x hx).2.2)
          ((Y5 y hy).2 y (.inl rfl))
      · exact .inl ⟨x, hx, h, by rw [e, h, qq]⟩
    · refine .inr ⟨fun x hx => ⟨fun h' => h ⟨x, hx, .inl h'⟩, fun h' => h ⟨x, hx, .inr h'⟩⟩, ite_eq_right h⟩
  obtain ⟨opsQ, b1, b2⟩ := indep_plan hQ gQ hE far q p Y1
    (fun y hy a ha => ⟨link fun h => (Y5 y hy).2 a ha (by simp [Bd, h]), fun h => by
      obtain ⟨x, hx, h⟩ := E1 _ _ h
      refine (Y5 y hy).2 a ha ?_
      rcases h with rfl | rfl
      exacts [(B1 _ hx).1, (B1 _ hx).2.1]⟩)
    (fun x hx h => Set.disjoint_left.1 dPQ (hF ⟨x, hx, rfl⟩) h)
    (fun x hx => link_ne hP (gP (hF ⟨x, hx, rfl⟩)))
    (fun y hy z hz => by
      rcases far1 y hy with ⟨x, hx, -, e⟩ | ⟨-, e⟩ <;> rw [e]
      · exact ⟨fun h => (Y5 z hz).2 _ (.inl h) (B1 x hx).2.2, fun h => (Y5 z hz).2 _ (.inr h) (B1 x hx).2.2⟩
      · exact ⟨(Y1 y hy z hz _ (.inl rfl) _ (.inl rfl)).2.1, (Y1 y hy z hz _ (.inl rfl) _ (.inr rfl)).2.1⟩)
    (fun y hy f h => by
      obtain ⟨x', hx', h⟩ := E1 _ _ h
      rcases far1 y hy with ⟨x, hx, -, e⟩ | ⟨h1, e⟩ <;> rw [e] at h
      · exact (X1 x hx x' hx' _ (.inl rfl) _ h).2.1 rfl
      · exact h.elim (h1 x' hx').1 (h1 x' hx').2)
    (fun y hy => by
      rcases far1 y hy with ⟨x, hx, h, e⟩ | ⟨-, e⟩
      · exact .inr ⟨x, by rw [h]; exact ⟨x, hx, rfl⟩, e⟩
      · exact .inl e) cQ kQ Y2
  refine ⟨GP, GQ, E, F, opsP, opsQ, gP, gQ, lP, lQ, (dPQ.mono hF hE).symm, a1, b1, a2, b2, ?_⟩
  have e1 : E.ncard = X.card := X1.card_contacts
  have e2 : F.ncard = Y.card := Y1.card_contacts
  rw [e1, e2]
  omega

/-- **Any two signed stacks.** -/
theorem reach_upper' (ε : ℚ) (hε : 0 < ε) : ∃ C : ℚ, ∀ (n : ℕ) (α : Type) [Fintype α] [DecidableEq α],
    Fintype.card α = n → ∀ P Q : Stack α, Full P → Full Q →
      ∃ m : ℕ, SReach m P Q ∧ (m : ℚ) ≤ (27 / 16 + ε) * n + C := by
  obtain ⟨c, h⟩ := batching_joiningS batching
  set c' := max c 0
  have hc : 0 ≤ c' := le_max_right _ _
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * (c' + 2) / ε)
  have hK0 : (0 : ℚ) < K := lt_of_le_of_lt (by positivity) hK
  have hKn : 0 < K := by exact_mod_cast hK0
  obtain ⟨n₀, hn⟩ := h (5 ^ (K + 2) * 2) (5 ^ (K + 2) * 2 * (2 * K)) (ε / 2) (by positivity)
  refine ⟨2 * (c' + 2) + 3 * n₀ + 3, fun n => ?_⟩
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
      · obtain ⟨GP, GQ, E, F, opsP, opsQ, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := two_plans' hP hQ hd hKn
        obtain ⟨m, b1, b2⟩ := hn α h0 P Q GP GQ E F opsP opsQ _ hP hQ a1 a2 a3 a4 a5 a6 a7 a8 a9
        refine ⟨m, b1, b2.trans ?_⟩
        rw [hα] at a10 ⊢
        have a10 : (5 * ((n + 1 : ℕ) : ℚ)) ≤ 16 * (E.ncard + F.ncard) + 20 * (((n + 1) / K : ℕ) + 2) := by
          exact_mod_cast a10
        have f1 : (((n + 1) / K : ℕ) : ℚ) ≤ ((n + 1 : ℕ) : ℚ) / K := Nat.cast_div_le
        set N : ℚ := ((n + 1 : ℕ) : ℚ)
        have hN : 0 ≤ N := Nat.cast_nonneg _
        have f3 : 2 * (c' + 2) * (N / K) ≤ ε * N := by
          rw [div_lt_iff₀ hε] at hK
          rw [← mul_div_assoc, div_le_iff₀ hK0]
          nlinarith
        push_cast
        set u : ℚ := (((n + 1) / K : ℕ) : ℚ) with hu
        have hu0 : 0 ≤ u := Nat.cast_nonneg _
        have g1 : c * (u + 1 + 1) ≤ c' * (u + 1 + 1) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
        have g2 : (c' + 2) * u ≤ (c' + 2) * (N / K) := mul_le_mul_of_nonneg_left f1 (by linarith)
        linarith
      · obtain ⟨m, h1, h2⟩ := near_sort hP hQ
        have h3 := (Set.ncard_le_ncard (Set.sdiff_subset (s := links Q) (t := links P)) (Set.toFinite _)).trans
          (links_card hQ)
        refine ⟨m, h1, ?_⟩
        have h4 : (m : ℚ) ≤ 3 * n₀ + 3 := by exact_mod_cast (by omega : m ≤ 3 * n₀ + 3)
        have h5 : (0 : ℚ) ≤ (27 / 16 + ε) * ((n + 1 : ℕ) : ℚ) := by positivity
        linarith
    · obtain ⟨l, h1, h2⟩ := Set.not_disjoint_iff.1 hd
      obtain ⟨c₀, P', Q', h3, h4, h5⟩ := glue hP hQ h1 h2
      have h6 : Fintype.card {a // a ≠ c₀} = n := by
        have := Fintype.card_subtype_compl (fun a : α => a = c₀)
        rw [Fintype.card_subtype_eq, hα] at this
        simpa using this
      obtain ⟨m, h7, h8⟩ := ih _ h6 P' Q' h3 h4
      refine ⟨m, h5 m h7, h8.trans ?_⟩
      have : (27 / 16 + ε) * (n : ℚ) ≤ (27 / 16 + ε) * ((n + 1 : ℕ) : ℚ) :=
        mul_le_mul_of_nonneg_left (by push_cast; linarith) (by positivity)
      linarith

end Burnt

/-- **Burnt pancakes.** For every `ε > 0` there is `C` such that `burnt n ≤ (27/16 + ε) n + C` for all `n`.
Here `27/16 = 1.6875`. -/
theorem burnt_upper_27_16 (ε : ℚ) (hε : 0 < ε) :
    ∃ C : ℚ, ∀ n : ℕ, (burnt n : ℚ) ≤ (27 / 16 + ε) * n + C := by
  obtain ⟨C, h⟩ := Burnt.reach_upper' ε hε
  refine ⟨C, fun n => ?_⟩
  choose! m h1 h2 using fun T hT => h n (Fin n) (Fintype.card_fin n) T (sorted n) hT (sorted_full n)
  have h3 : burnt n ≤ ⌊(27 / 16 + ε) * n + C⌋₊ :=
    Nat.sInf_le fun T hT => ⟨m T, Nat.le_floor (h2 T hT), h1 T hT⟩
  refine (Nat.cast_le.2 h3).trans (Nat.floor_le ?_)
  exact (Nat.cast_nonneg _).trans (h2 _ (sorted_full n))

end Pancake.FT
