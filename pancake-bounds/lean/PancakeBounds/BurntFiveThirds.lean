import PancakeBounds.BurntRounds

/-!
# Burnt pancakes: the constant `5/3`

`burnt_upper_5_3`: `burnt n ≤ (5/3 + ε) n + C`. The first plan makes almost a third of the links of the second stack, in
a bounded number of classes that are carried out one after another. The second plan consists of single cuts.
-/

namespace Pancake.FT
open Pancake.Rows
open scoped Classical

variable {α : Type}

/-- the pieces of some links of a stack -/
theorem pieces_list (G : Links α) : ∀ T : Stack α, ∃ Ps : List (Stack α), Ps.flatten = T ∧
    (∀ p ∈ Ps, p ≠ [] ∧ links p ⊆ G) ∧ ∀ l ∈ links T, l ∈ G → ∃ p ∈ Ps, l ∈ links p := by
  intro T
  induction T with
  | nil => exact ⟨[], rfl, by simp, fun l hl => by obtain ⟨U, x, y, V, h, -⟩ := links_iff.1 hl; simp at h⟩
  | cons z T ih =>
    obtain ⟨Ps, h1, h2, h3⟩ := ih
    have single : ∀ l, l ∈ links [z] → False := fun l hl => links_single hl
    cases Ps with
    | nil =>
      simp only [List.flatten_nil] at h1
      subst h1
      exact ⟨[[z]], rfl, by
        intro p hp
        rw [List.mem_singleton.1 hp]
        exact ⟨by simp, fun l hl => (single l hl).elim⟩, fun l hl _ => (single l hl).elim⟩
    | cons p Ps =>
      cases p with
      | nil => exact absurd rfl (h2 [] List.mem_cons_self).1
      | cons y p =>
        have hT : T = y :: (p ++ Ps.flatten) := by rw [← h1]; simp
        have step : ∀ l, l ∈ links (z :: T) → l = s(lower z, y) ∨ l ∈ links T := by
          intro l hl
          rw [hT] at hl ⊢
          rcases links_append (A := [z]) hl with h | h | ⟨A', x', y', B', h4, h5, h6⟩
          · exact (single l h).elim
          · exact .inr h
          · obtain ⟨rfl, -⟩ := List.cons.inj h5
            obtain ⟨-, h4⟩ := List.append_inj' (s₁ := []) h4 rfl
            obtain ⟨rfl, -⟩ := List.cons.inj h4
            exact .inl h6
        by_cases h : s(lower z, y) ∈ G
        · refine ⟨(z :: y :: p) :: Ps, by rw [hT]; simp, ?_, ?_⟩
          · intro q hq
            rcases List.mem_cons.1 hq with rfl | hq
            · refine ⟨by simp, fun l hl => ?_⟩
              rcases links_append (A := [z]) hl with h' | h' | ⟨A', x', y', B', h4, h5, h6⟩
              · exact (single l h').elim
              · exact (h2 _ List.mem_cons_self).2 h'
              · obtain ⟨rfl, -⟩ := List.cons.inj h5
                obtain ⟨-, h4⟩ := List.append_inj' (s₁ := []) h4 rfl
                obtain ⟨rfl, -⟩ := List.cons.inj h4
                rw [h6]; exact h
            · exact h2 q (List.mem_cons_of_mem _ hq)
          · intro l hl hG
            rcases step l hl with rfl | hl
            · exact ⟨_, List.mem_cons_self, links_iff.2 ⟨[], z, y, p, rfl, rfl⟩⟩
            · obtain ⟨q, hq, h4⟩ := h3 l hl hG
              rcases List.mem_cons.1 hq with rfl | hq
              · exact ⟨_, List.mem_cons_self, links_append_right [z] h4⟩
              · exact ⟨q, List.mem_cons_of_mem _ hq, h4⟩
        · refine ⟨[z] :: (y :: p) :: Ps, by rw [← h1]; simp, ?_, ?_⟩
          · intro q hq
            rcases List.mem_cons.1 hq with rfl | hq
            · exact ⟨by simp, fun l hl => (single l hl).elim⟩
            · exact h2 q hq
          · intro l hl hG
            rcases step l hl with rfl | hl
            · exact absurd hG h
            · obtain ⟨q, hq, h4⟩ := h3 l hl hG
              exact ⟨q, List.mem_cons_of_mem _ hq, h4⟩

/-- the pieces within blocks are short -/
theorem piece_len [Fintype α] {G : Links α} {blk : α → ℕ} {K : ℕ} (hK : 0 < K)
    (h : ∀ e f : End α, s(e, f) ∈ G → blk e.1 = blk f.1) (hb : ∀ c, {a | blk a = c}.ncard ≤ K) {p : Stack α}
    (hp : links p ⊆ G) (hn : (p.map Prod.fst).Nodup) : p.length ≤ K := by
  cases p with
  | nil => simp
  | cons z p =>
    have key : ∀ (q : Stack α) (y : End α), links (y :: q) ⊆ G → ∀ x ∈ y :: q, blk x.1 = blk y.1 := by
      intro q
      induction q with
      | nil => intro y _ x hx; rw [List.mem_singleton.1 hx]
      | cons w q ih =>
        intro y hy x hx
        have h1 : blk y.1 = blk w.1 := h (lower y) w (hy (links_iff.2 ⟨[], y, w, q, rfl, rfl⟩))
        rcases List.mem_cons.1 hx with rfl | hx
        · rfl
        · rw [h1]; exact ih w (fun l hl => hy (links_append_right [y] hl)) x hx
    have h1 : ((((z :: p).map Prod.fst).toFinset : Finset α) : Set α) ⊆ {a | blk a = blk z.1} := by
      intro a ha
      simp only [List.coe_toFinset, Set.mem_ofPred_eq] at ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      exact key p z hp x hx
    have h2 := (Set.ncard_le_ncard h1 (Set.toFinite _)).trans (hb _)
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hn, List.length_map] at h2
    exact h2

theorem Pl.isPlan {G H : Links α} {C : List (List (Row α))} {E : Links α} (h : Pl G H C ∅ E) : IsPlan G ∅ E C :=
  ⟨Set.empty_subset _, h.once, h.all, h.con, fun r hr => by
    obtain ⟨c, hc, hr⟩ := List.mem_flatten.1 hr
    exact (h.ne c hc r hr).1⟩

/-- most ends are alive at the beginning -/
theorem alive_start [Fintype α] {G H : Links α} {Ps : List (Stack α)} (hH : Matching H)
    (h : FullS Ps) : 2 * Fintype.card α ≤ Sm (al (Al H G)) Ps + 2 * (Burnt.loose G).card + (Burnt.loose H).card := by
  rw [h.card]
  have e : 2 * Fintype.card α = (Finset.univ : Finset (End α)).card := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool]; ring
  rw [e]
  have h2 : (Finset.univ : Finset (End α)) ⊆ (Finset.univ.filter fun e => e ∈ Al H G) ∪ Burnt.loose G ∪
      ((Burnt.loose G).image (mt H)) ∪ Burnt.loose H := by
    intro e _
    simp only [Finset.mem_union, Finset.mem_image, Burnt.loose, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h3 : ∃ f, s(e, f) ∈ G
    · by_cases h4 : ∃ g, s(e, g) ∈ H
      · obtain ⟨g, hg⟩ := h4
        by_cases h5 : ∃ f, s(g, f) ∈ G
        · exact .inl (.inl (.inl ⟨h3, g, hg, h5⟩))
        · exact .inl (.inr ⟨g, h5, mt_eq hH (by rwa [Sym2.eq_swap])⟩)
      · exact .inr h4
    · exact .inl (.inl (.inr h3))
  have := Finset.card_le_card h2
  have a1 := Finset.card_union_le ((Finset.univ.filter fun e => e ∈ Al H G) ∪ Burnt.loose G ∪
      ((Burnt.loose G).image (mt H))) (Burnt.loose H)
  have a2 := Finset.card_union_le ((Finset.univ.filter fun e => e ∈ Al H G) ∪ Burnt.loose G)
      ((Burnt.loose G).image (mt H))
  have a3 := Finset.card_union_le (Finset.univ.filter fun e => e ∈ Al H G) (Burnt.loose G)
  have a4 := Finset.card_image_le (s := Burnt.loose G) (f := mt H)
  omega

theorem Sm_len_le (A : Set (End α)) [Fintype α] {L : List (Stack α)} (h : FullS L) :
    Sm (al A) L ≤ 2 * Fintype.card α := by
  rw [h.card]
  refine (Finset.card_le_univ _).trans ?_
  rw [Fintype.card_prod, Fintype.card_bool, mul_comm]

/-- **The first plan makes almost a third of the links.** -/
theorem phase_plan (t K : ℕ) (ht : 0 < t) (hK : 0 < K) : ∃ m : ℕ, ∀ (α : Type) [Fintype α] [DecidableEq α]
    (P Q : Stack α), Full P → Full Q → Disjoint (links P) (links Q) →
    ∃ (GP GQ E : Links α) (C : List (List (Row α))) (blk : α → ℕ), GP ⊆ links P ∧ GQ ⊆ links Q ∧
      (links P \ GP).ncard ≤ Fintype.card α / K + 1 ∧ (links Q \ GQ).ncard ≤ Fintype.card α / K + 1 ∧
      IsPlan GP ∅ E C ∧ Classes GP C ∧ C.length ≤ m ∧ (∀ c ∈ C, ∀ r ∈ c, r.length ≤ 2) ∧ E ⊆ GQ ∧
      (∀ e f : End α, s(e, f) ∈ GQ → blk e.1 = blk f.1) ∧ (∀ c, {a | blk a = c}.ncard ≤ K) ∧
      t * Fintype.card α ≤ Fintype.card α + 3 * t * E.ncard + 3 * t * (Fintype.card α / K + 2) := by
  set b := 8 * t with hb
  set s := 64 * t + 22 with hs
  set w := 8 * b + s + 1 with hw
  set a := t * w with ha
  have h1 : 4 * a + 4 * b + 1 ≤ b * (s - 6) := by
    have : s - 6 = 64 * t + 16 := by omega
    rw [this, ha, hw, hs, hb]; nlinarith
  have h2 : 4 * a + 4 * b + 1 + 6 * b ≤ b * s := by
    have : b * s = b * (s - 6) + 6 * b := by
      rw [mul_comm 6 b, ← mul_add]; congr 1
    omega
  set c := 4 * a + 4 * b + 2 * K + 1 with hc
  set B := 2 * c + 3 + 2 * K with hB
  let Pa : Par := ⟨a, b, c, s, B, K, h2, by omega⟩
  set κ := (2 * B * (B + 1) + 6) * t with hκ
  set r := κ * (2 * a + Pa.d + 2 * b) + 1 with hr
  refine ⟨0 + r * (2 * B + 2) + 2 ^ r * K, ?_⟩
  intro α _ _ P Q hP hQ hPQ
  obtain ⟨G, bP, gP, cP, kP, lP⟩ := Burnt.exists_blocks hP hK
  obtain ⟨H, bQ, gQ, cQ, kQ, lQ⟩ := Burnt.exists_blocks hQ hK
  have hM : Matching G := (Full.matching hP).mono gP
  have Cx : Ctx G H Q := ⟨hQ, gQ, hPQ.mono gP gQ⟩
  obtain ⟨Ps, p1, p2, p3⟩ := pieces_list G P
  have fPs : FullS Ps := by unfold FullS nm; rw [p1]; exact hP
  have pc : Pcs Ps (G ∪ ∅) := ⟨⟨by rw [p1]; exact hP, fun l hl => by
    have hl : l ∈ G := by simpa using hl
    exact p3 l (gP hl) hl⟩, fun p hp => (p2 p hp).2.trans Set.subset_union_left⟩
  have len : ∀ p ∈ Ps, p.length ≤ K := fun p hp => piece_len hK cP kP (p2 p hp).2 (by
    have h := fPs.1
    obtain ⟨L, L', h1⟩ := List.append_of_mem hp
    rw [h1, nm_append, List.nodup_append, show p :: L' = [p] ++ L' from rfl, nm_append, List.nodup_append] at h
    simpa [nm] using h.2.1.1)
  have S₀ : Sta G H [] G ∅ Ps Pa.B Pa.Λ 0 := ⟨Pl.start G H, pc, fun p hp => by
    have := al_le_len (Al H G) p; have := len p hp
    show _ ≤ B
    omega, len, le_rfl⟩
  obtain ⟨C, X, E, Ps', S, v1, v2⟩ := S₀.rounds Cx hM Pa h1 (by show 4 * a + 4 * b ≤ c; omega) (by show 1 ≤ c; omega)
    (by show 2 * c + 3 ≤ B; omega) t r
  have fX : X.Finite := ((links_finite P).subset gP).subset S.pl.sub
  have hsub : X ∪ E ⊆ links Ps'.flatten := S.pcs.real
  have fE : E.ncard ≤ Fintype.card α :=
    (Set.ncard_le_ncard (Set.subset_union_right.trans hsub) (links_finite _)).trans (links_card S.pcs.full)
  obtain ⟨C', n1, n2⟩ := S.pl.cutset hM (2 ^ r * K) S.pcs.toCov fX.toFinset (fun l hl => fX.mem_toFinset.1 hl) (by
    intro p hp
    have h3 : (fX.toFinset.filter (· ∈ links p)) ⊆ (lk p).toFinset := by
      intro l hl
      exact List.mem_toFinset.2 (mem_lk.2 (Finset.mem_filter.1 hl).2)
    refine (Finset.card_le_card h3).trans ((List.toFinset_card_le _).trans ?_)
    have h4 : p.length ≤ 2 ^ r * K := S.len p hp
    by_cases h5 : p = []
    · subst h5; simp [lk]
    · have := lk_length p h5; omega)
  have eX : X \ (fX.toFinset : Set (Sym2 (End α))) = ∅ := by simp
  rw [eX] at n2
  refine ⟨G, H, E, C', bQ, gP, gQ, lP, lQ, n2.isPlan, n2.cls, ?_, fun c hc r hr => (n2.ne c hc r hr).2, n2.mem, cQ, kQ, ?_⟩
  · rw [n1]; exact Nat.add_le_add_right S.num _
  · -- the count
    have fPs' : FullS Ps' := S.pcs.full
    have z0 : Sm (big c (Al H G)) Ps = 0 := by
      refine Nat.le_zero.1 ((Sm_le (g := fun _ => 0) fun p hp => ?_).trans (by simp [Sm]))
      have := al_le_len (Al H G) p; have := len p hp
      unfold big; omega
    have u1 : (a : ℤ) * Sm (al (Al H G)) Ps ≤ pot a b c Pa.d Ps (Al H G) ∅ := by
      unfold pot; rw [z0]
      have : (0 : ℤ) ≤ b * Sm (mo (Al H G)) Ps := by positivity
      simp only [Set.ncard_empty]; push_cast; linarith
    have m1 : Sm (mo (Al H X)) Ps' ≤ 2 * Fintype.card α := (Sm_le fun p _ => mo_le p).trans (Sm_len_le _ fPs')
    have u2 : pot a b c Pa.d Ps' (Al H X) E ≤
        a * Sm (al (Al H X)) Ps' + Pa.d * E.ncard + b * (2 * Fintype.card α) := by
      unfold pot
      have : (b : ℤ) * Sm (mo (Al H X)) Ps' ≤ b * (2 * Fintype.card α) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast m1) (by positivity)
      have : (0 : ℤ) ≤ Sm (big c (Al H X)) Ps' := by positivity
      linarith
    have v1 : pot a b c Pa.d Ps (Al H G) ∅ ≤ pot a b c Pa.d Ps' (Al H X) E := v1
    rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | h0
    · rw [h0]; simp
    have small : t * Sm (al (Al H X)) Ps' < Fintype.card α := by
      refine v2.resolve_right fun h => ?_
      have h : (r : ℤ) * Fintype.card α ≤ (κ : ℤ) *
        (pot a b c Pa.d Ps' (Al H X) E - pot a b c Pa.d Ps (Al H G) ∅) := h
      have h3 : pot a b c Pa.d Ps' (Al H X) E - pot a b c Pa.d Ps (Al H G) ∅ ≤
          (2 * a + Pa.d + 2 * b : ℕ) * (Fintype.card α : ℤ) := by
        have g1 : (a : ℤ) * Sm (al (Al H X)) Ps' ≤ a * (2 * Fintype.card α) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast Sm_len_le _ fPs') (by positivity)
        have g2 : (Pa.d : ℤ) * E.ncard ≤ Pa.d * Fintype.card α :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast fE) (by positivity)
        have g3 : (0 : ℤ) ≤ a * Sm (al (Al H G)) Ps := by positivity
        push_cast; linarith
      have h4 := h.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      have h5 : (r : ℤ) = κ * (2 * a + Pa.d + 2 * b : ℕ) + 1 := by rw [hr]; push_cast; ring
      rw [h5] at h4
      have h6 : (0 : ℤ) < Fintype.card α := by exact_mod_cast h0
      linarith
    have alive := alive_start (H := H) (G := G) Cx.mH fPs
    have l1 := Burnt.loose_card hP lP
    have l2 := Burnt.loose_card hQ lQ
    set N := Fintype.card α
    set A₀ := Sm (al (Al H G)) Ps
    set A₁ := Sm (al (Al H X)) Ps'
    have w0 : a * A₀ ≤ a * A₁ + Pa.d * E.ncard + b * (2 * N) := by
      have := u1.trans (v1.trans u2)
      exact_mod_cast this
    have w1 : a * A₁ ≤ w * N := by
      rw [ha]
      calc t * w * A₁ = w * (t * A₁) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ small.le
    have w2 : Pa.d * E.ncard ≤ 6 * a * E.ncard + (6 * b + s + 1) * N := by
      have : Pa.d = 6 * a + (6 * b + s + 1) := by show 6 * a + 6 * b + s + 1 = _; ring
      rw [this, add_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ fE) _
    have w3 : w * (t * A₀) ≤ w * (2 * N + 6 * t * E.ncard) := by
      calc w * (t * A₀) = a * A₀ := by rw [ha]; ring
        _ ≤ w * N + (6 * a * E.ncard + (6 * b + s + 1) * N) + b * (2 * N) := by omega
        _ = _ := by rw [ha, hw]; ring
    have w4 := Nat.le_of_mul_le_mul_left w3 (by omega)
    have w5 : 2 * N ≤ A₀ + 6 * (N / K + 2) := by omega
    have w6 := Nat.mul_le_mul_left t w5
    rw [mul_add] at w6
    have w7 : 2 * (t * N) ≤ 2 * (N + 3 * t * E.ncard + 3 * t * (N / K + 2)) := by
      calc 2 * (t * N) = t * (2 * N) := by ring
        _ ≤ (2 * N + 6 * t * E.ncard) + t * (6 * (N / K + 2)) := w6.trans (Nat.add_le_add_right w4 _)
        _ = _ := by ring
    omega

namespace Burnt

/-- **Any two signed stacks.** -/
theorem reach_five_thirds (ε : ℚ) (hε : 0 < ε) : ∃ C : ℚ, ∀ (n : ℕ) (α : Type) [Fintype α] [DecidableEq α],
    Fintype.card α = n → ∀ P Q : Stack α, Full P → Full Q →
      ∃ m : ℕ, SReach m P Q ∧ (m : ℚ) ≤ (5 / 3 + ε) * n + C := by
  obtain ⟨c, h⟩ := joining_phases batching
  set c' := max c 0
  have hc : 0 ≤ c' := le_max_right _ _
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * (c' + 2) / ε)
  have hK0 : (0 : ℚ) < K := lt_of_le_of_lt (by positivity) hK
  have hKn : 0 < K := by exact_mod_cast hK0
  obtain ⟨t, ht⟩ := exists_nat_gt (1 / ε)
  have ht0 : (0 : ℚ) < t := lt_of_le_of_lt (by positivity) ht
  have htn : 0 < t := by exact_mod_cast ht0
  obtain ⟨M, hplan⟩ := phase_plan t K htn hKn
  obtain ⟨n₀, hn⟩ := h 2 K M (ε / 6) (by positivity)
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
      · obtain ⟨GP, GQ, E, Cl, blk, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hplan α P Q hP hQ hd
        obtain ⟨m, b1, b2⟩ := hn α h0 P Q GP GQ E Cl blk _ hP hQ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
        refine ⟨m, b1, b2.trans ?_⟩
        rw [hα] at a12 ⊢
        have a12 : (t * ((n + 1 : ℕ) : ℚ)) ≤ ((n + 1 : ℕ) : ℚ) + 3 * t * E.ncard + 3 * t * (((n + 1) / K : ℕ) + 2) := by
          exact_mod_cast a12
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
        have g3 : N ≤ t * (ε * N) := by
          rw [div_lt_iff₀ hε] at ht
          nlinarith
        have g4 : N ≤ ε * N + 3 * E.ncard + 3 * (u + 2) := by
          have : (t : ℚ) * N ≤ t * (ε * N + 3 * E.ncard + 3 * (u + 2)) := by linarith
          exact le_of_mul_le_mul_left this ht0
        linarith
      · obtain ⟨m, h1, h2⟩ := near_sort hP hQ
        have h3 := (Set.ncard_le_ncard (Set.sdiff_subset (s := links Q) (t := links P)) (Set.toFinite _)).trans
          (links_card hQ)
        refine ⟨m, h1, ?_⟩
        have h4 : (m : ℚ) ≤ 3 * n₀ + 3 := by exact_mod_cast (by omega : m ≤ 3 * n₀ + 3)
        have h5 : (0 : ℚ) ≤ (5 / 3 + ε) * ((n + 1 : ℕ) : ℚ) := by positivity
        linarith
    · obtain ⟨l, h1, h2⟩ := Set.not_disjoint_iff.1 hd
      obtain ⟨c₀, P', Q', h3, h4, h5⟩ := glue hP hQ h1 h2
      have h6 : Fintype.card {a // a ≠ c₀} = n := by
        have := Fintype.card_subtype_compl (fun a : α => a = c₀)
        rw [Fintype.card_subtype_eq, hα] at this
        simpa using this
      obtain ⟨m, h7, h8⟩ := ih _ h6 P' Q' h3 h4
      refine ⟨m, h5 m h7, h8.trans ?_⟩
      have : (5 / 3 + ε) * (n : ℚ) ≤ (5 / 3 + ε) * ((n + 1 : ℕ) : ℚ) :=
        mul_le_mul_of_nonneg_left (by push_cast; linarith) (by positivity)
      linarith

end Burnt

/-- **Burnt pancakes.** For every `ε > 0` there is `C` such that `burnt n ≤ (5/3 + ε) n + C` for all `n`.
Here `5/3 = 1.666…`. -/
theorem burnt_upper_5_3 (ε : ℚ) (hε : 0 < ε) :
    ∃ C : ℚ, ∀ n : ℕ, (burnt n : ℚ) ≤ (5 / 3 + ε) * n + C := by
  obtain ⟨C, h⟩ := Burnt.reach_five_thirds ε hε
  refine ⟨C, fun n => ?_⟩
  choose! m h1 h2 using fun T hT => h n (Fin n) (Fintype.card_fin n) T (sorted n) hT (sorted_full n)
  have h3 : burnt n ≤ ⌊(5 / 3 + ε) * n + C⌋₊ :=
    Nat.sInf_le fun T hT => ⟨m T, Nat.le_floor (h2 T hT), h1 T hT⟩
  refine (Nat.cast_le.2 h3).trans (Nat.floor_le ?_)
  exact (Nat.cast_nonneg _).trans (h2 _ (sorted_full n))

end Pancake.FT
