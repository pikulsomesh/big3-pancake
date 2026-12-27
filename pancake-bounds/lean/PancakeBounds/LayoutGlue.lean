import PancakeBounds.RestartGlue

/-!
# Joining two plans that share glued links

`glued_joining`: the joining lemma with signs, for two plans that both keep a set `X` of links lying in both stacks. The
pancakes of such a link are glued one pair after another, so each link of `X` lowers the number of pancakes by one.
-/

set_option linter.unusedSectionVars false

namespace Pancake.FT.Restart
open Pancake.Rows Pancake.FT.Game

variable {α : Type} [DecidableEq α] {e f : End α} {hne : e.1 ≠ f.1}

theorem works_realize {G : Links α} {r : Row α} (h : Works G r) (hr : (r.map cut).Nodup) :
    ∃ T, Full T ∧ Realizes T (perform G r) := by
  obtain ⟨hc, T, T', hT, hG, hw⟩ := h
  exact ⟨T', hw.full hT, run_realizes hw hT.1 hr hc hG⟩

theorem workAll_left {G : Links α} : ∀ {rs rs' : List (Row α)}, WorkAll G (rs ++ rs') → WorkAll G rs := by
  intro rs
  induction rs generalizing G with
  | nil => intro _ _; trivial
  | cons r rs ih => intro rs' h; exact ⟨h.1, ih h.2⟩

/-- rows that keep the glued link -/
theorem workAll_del : ∀ {rs : List (Row α)} {G : Links α}, WorkAll G rs → (rs.flatten.map cut).Nodup →
    (∃ T, Full T ∧ Realizes T G) → s(e, f) ∈ G → (∀ r ∈ rs, ∀ v ∈ r, cut v ≠ s(e, f)) →
    WorkAll (dn e f hne G) (rs.map (pr e f hne)) ∧
      dn e f hne (performAll G rs) = performAll (dn e f hne G) (rs.map (pr e f hne)) ∧ s(e, f) ∈ performAll G rs := by
  intro rs
  induction rs with
  | nil => intro G _ _ _ hl _; exact ⟨trivial, rfl, hl⟩
  | cons r rs ih =>
    intro G h hn hR hl hr
    have h3 := hr r List.mem_cons_self
    rw [List.flatten_cons, List.map_append, List.nodup_append] at hn
    have hp := perform_del (hne := hne) (.of_real hR) hl h.1.1 h3
    obtain ⟨a1, a2, a3⟩ := ih h.2 hn.2.1 (works_realize h.1 hn.1) (perform_keeps hl h3)
      fun r' h' => hr r' (List.mem_cons_of_mem _ h')
    refine ⟨⟨works_del h.1 hl h3, ?_⟩, ?_, a3⟩
    · rw [← hp]; exact a1
    · change dn e f hne (performAll (perform G r) rs) = performAll (perform (dn e f hne G) (pr e f hne r)) _
      rw [a2, hp]

theorem flexible_del {G : Links α} {ops : List (List (Row α))} {B D : ℕ} (h : Flexible G ops B D)
    (hn : (ops.flatten.flatten.map cut).Nodup) (hR : ∃ T, Full T ∧ Realizes T G) (hl : s(e, f) ∈ G)
    (hr : ∀ v ∈ ops.flatten.flatten, cut v ≠ s(e, f)) :
    Flexible (dn e f hne G) (ops.map (List.map (pr e f hne))) B D := by
  have perm : ∀ ops' : List (List (Row α)), ops'.Perm ops → (ops'.flatten.flatten.map cut).Nodup ∧
      ∀ r ∈ ops'.flatten, ∀ v ∈ r, cut v ≠ s(e, f) := by
    intro ops' hp
    refine ⟨((hp.flatten.flatten).map cut).nodup_iff.2 hn, fun r h1 v h2 => hr v ?_⟩
    exact hp.flatten.flatten.mem_iff.1 (List.mem_flatten.2 ⟨r, h1, h2⟩)
  refine ⟨?_, ?_, ?_⟩
  · rintro o' ho'
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ho'
    rw [flatten_pv, List.length_map]; exact h.size o ho
  · intro ops' hp
    obtain ⟨J, rfl, h1⟩ := (congrFun₂ (List.eq_map_comp_perm (List.map (pr e f hne))) ops' ops).mpr hp
    obtain ⟨a, b⟩ := perm J h1
    rw [flatten_pr]
    exact (workAll_del (h.order J h1) a hR hl b).1
  · obtain ⟨K, h1, h2⟩ := h.conflict
    have hlen : (ops.map (List.map (pr e f hne))).length = ops.length := List.length_map _
    have hg : ∀ k, (ops.map (List.map (pr e f hne)))[k] = ops[Fin.cast hlen k].map (pr e f hne) := fun k => by
      simp
    refine ⟨fun i j => K (Fin.cast hlen i) (Fin.cast hlen j), fun i => ?_, ?_⟩
    · refine le_trans ?_ (h1 (Fin.cast hlen i))
      exact Set.ncard_le_ncard_of_injOn (Fin.cast hlen) (fun b hb => hb) (Fin.cast_injective hlen).injOn (Set.toFinite _)
    · rintro S i j hS hi hj hij ⟨r₀, h₀, r₁, h₁, hm⟩
      rw [hg] at h₀ h₁
      obtain ⟨r, hr1, rfl⟩ := List.mem_map.1 h₀
      obtain ⟨r', hr2, rfl⟩ := List.mem_map.1 h₁
      set S' := S.map (Fin.cast hlen) with hS'
      have inj := Fin.cast_injective hlen
      have hS1 : S'.Nodup := hS.map inj
      have e1 : S.map ((ops.map (List.map (pr e f hne)))[·]) = (S'.map (ops[·])).map (List.map (pr e f hne)) := by
        rw [hS', List.map_map, List.map_map]; exact List.map_congr_left fun k _ => hg k
      rw [e1, flatten_pr] at hm
      -- complete `S'` to an order of all operations
      have hp : (S' ++ (List.finRange ops.length).filter (· ∉ S')).Perm (List.finRange ops.length) := by
        refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange _)).2 fun a => by simp; tauto
        refine List.nodup_append.2 ⟨hS1, (List.nodup_finRange _).filter _, ?_⟩
        rintro a ha b hb rfl
        simp at hb; exact hb ha
      have hp' := hp.map (ops[·])
      have e2 : (List.finRange ops.length).map (ops[·]) = ops := by
        apply List.ext_getElem <;> simp
      rw [e2] at hp'
      have w := h.order _ hp'
      obtain ⟨a, b⟩ := perm _ hp'
      rw [List.map_append, List.flatten_append] at w a b
      rw [List.flatten_append, List.map_append, List.nodup_append] at a
      obtain ⟨-, c1, c2⟩ := workAll_del (hne := hne) (workAll_left w) a.1 hR hl fun r hr => b r (List.mem_append_left _ hr)
      rw [← c1] at hm
      refine h2 S' _ _ hS1 ?_ ?_ (fun h => hij (inj h)) ⟨r, hr1, r', hr2, meet_del c2 hm⟩
      · rwa [hS', List.mem_map_of_injective inj]
      · rwa [hS', List.mem_map_of_injective inj]

theorem dn_union (X Y : Links α) : dn e f hne (X ∪ Y) = dn e f hne X ∪ dn e f hne Y := by
  rw [dn_eq, dn_eq, dn_eq, Set.union_sdiff_distrib, Set.image_union]

theorem dn_disjoint {X Y : Links α} (h : Disjoint X Y) (hX : ∀ m ∈ X, m ≠ s(e, f) → Av e f m)
    (hY : ∀ m ∈ Y, m ≠ s(e, f) → Av e f m) : Disjoint (dn e f hne X) (dn e f hne Y) := by
  rw [Set.disjoint_left]
  rintro _ ⟨m, a1, a2, rfl⟩ ⟨m', b1, b2, b3⟩
  exact Set.disjoint_left.1 h a1 (av_inj (hX m a1 a2) (hY m' b1 b2) b3 ▸ b1)

theorem loss_del [Finite α] {X : Stack α} {G : Links α} (hX : Full X) (hx : s(e, f) ∈ links X) {L : ℕ}
    (hL : (links X \ G).ncard ≤ L) : (links (del f X) \ dn e f hne G).ncard ≤ L := by
  refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) ((dn_card_le (hne := hne) (links X \ G)).trans hL)
  rintro l ⟨a1, a2⟩
  rw [links_del_eq (hne := hne) hX hx] at a1
  obtain ⟨m, a3, a4, rfl⟩ := a1
  exact ⟨m, ⟨a3, fun h => a2 ⟨m, h, a4, rfl⟩⟩, a4, rfl⟩

omit [DecidableEq α] in
/-- **Joining with glued links.** Both plans keep the links `X`, which lie in both stacks. -/
theorem glued_joining : ∃ c : ℚ, 0 ≤ c ∧ ∀ (B D : ℕ) (ε : ℚ), 0 < ε → ∃ C₀ : ℚ, 0 ≤ C₀ ∧
    ∀ (k : ℕ) (α : Type) [Fintype α] [DecidableEq α] (P Q : Stack α) (GP GQ E F X : Links α)
      (opsP opsQ : List (List (Row α))) (L : ℕ), X.ncard = k → Full P → Full Q →
      GP ⊆ links P → GQ ⊆ links Q → (links P \ GP).ncard ≤ L → (links Q \ GQ).ncard ≤ L →
      Disjoint E F → IsPlan GP (F ∪ X) E opsP → IsPlan GQ (E ∪ X) F opsQ →
      Flexible GP opsP B D → Flexible GQ opsQ B D → ∃ m : ℕ, SReach m P Q ∧
        (m : ℚ) ≤ 2 * (Fintype.card α - k) - E.ncard - F.ncard + c * (L + 1) + ε * Fintype.card α + C₀ := by
  classical
  obtain ⟨c, hj⟩ := batching_joiningS batching
  refine ⟨max c 0, le_max_right _ _, fun B D ε hε => ?_⟩
  obtain ⟨n₀, hn⟩ := hj B D ε hε
  refine ⟨6 * n₀ + 3, by positivity, fun k => ?_⟩
  induction k with
  | zero =>
    intro α _ _ P Q GP GQ E F X opsP opsQ L h0 hP hQ gP gQ lP lQ hd hp hq fp fq
    obtain rfl : X = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).1 h0
    rw [Set.union_empty] at hp hq
    have hL : (0 : ℚ) ≤ L := Nat.cast_nonneg _
    have hc : c * ((L : ℚ) + 1) ≤ max c 0 * (L + 1) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    by_cases hN : n₀ ≤ Fintype.card α
    · obtain ⟨q, h1, h2⟩ := hn α hN P Q GP GQ E F opsP opsQ L hP hQ gP gQ lP lQ hd hp hq fp fq
      refine ⟨q, h1, h2.trans ?_⟩
      have : (0 : ℚ) ≤ n₀ := Nat.cast_nonneg _
      push_cast; linarith
    · obtain ⟨q, h1, h2⟩ := near_sort hP hQ
      have h3 := (Set.ncard_le_ncard (Set.sdiff_subset (s := links Q) (t := links P)) (Set.toFinite _)).trans
        (links_card hQ)
      have h4 := (Set.ncard_le_ncard (hq.keep.trans gQ) (Set.toFinite _)).trans (links_card hQ)
      have h4' := (Set.ncard_le_ncard (hp.keep.trans gP) (Set.toFinite _)).trans (links_card hP)
      refine ⟨q, h1, ?_⟩
      have h5 : (q : ℚ) ≤ 3 * n₀ + 3 := by exact_mod_cast (by omega : q ≤ 3 * n₀ + 3)
      have h6 : (E.ncard : ℚ) ≤ n₀ := by exact_mod_cast (by omega : E.ncard ≤ n₀)
      have h6' : (F.ncard : ℚ) ≤ n₀ := by exact_mod_cast (by omega : F.ncard ≤ n₀)
      have h7 : 0 ≤ max c 0 * ((L : ℚ) + 1) := mul_nonneg (le_max_right _ _) (by linarith)
      have h8 : 0 ≤ ε * (Fintype.card α : ℚ) := by positivity
      have h9 : (0 : ℚ) ≤ Fintype.card α := Nat.cast_nonneg _
      push_cast; linarith
  | succ k ih =>
    intro α _ _ P Q GP GQ E F X opsP opsQ L h0 hP hQ gP gQ lP lQ hd hp hq fp fq
    obtain ⟨l, hl⟩ : X.Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]; omega
    induction l with
    | h e f =>
      have g1 := hp.keep (.inr hl)
      have g2 := hq.keep (.inr hl)
      have h1 := gP g1
      have h2 := gQ g2
      have hne := link_ne hP h1
      have hMP := hP.matching
      obtain ⟨p1, p2, p3⟩ := plan_del (hne := hne) hp (hMP.mono gP) (.inr hl)
      obtain ⟨q1, q2, q3⟩ := plan_del (hne := hne) hq (hQ.matching.mono gQ) (.inr hl)
      rw [dn_union] at p1 q1
      have hcX : (dn e f hne X).ncard = k := by
        rw [dn_card fun m a1 a2 => av_link hMP h1 (gP (hp.keep (.inr a1))) a2, Set.ncard_sdiff_singleton_of_mem hl]
        omega
      have hcE : (dn e f hne E).ncard = E.ncard := by
        rw [dn_card fun m a1 _ => (p3 m a1).2, Set.sdiff_singleton_eq_self fun h => (p3 _ h).1 rfl]
      have hcF : (dn e f hne F).ncard = F.ncard := by
        rw [dn_card fun m a1 _ => (q3 m a1).2, Set.sdiff_singleton_eq_self fun h => (q3 _ h).1 rfl]
      obtain ⟨q, r1, r2⟩ := ih {a // a ≠ f.1} (del f P) (del f Q) (dn e f hne GP) (dn e f hne GQ) (dn e f hne E)
        (dn e f hne F) (dn e f hne X) _ _ L hcX (del_full hP) (del_full hQ)
        ((dn_mono gP).trans (links_del hP h1)) ((dn_mono gQ).trans (links_del hQ h2)) (loss_del hP h1 lP)
        (loss_del hQ h2 lQ) (dn_disjoint hd (fun m a _ => (p3 m a).2) fun m a _ => (q3 m a).2) p1 q1
        (flexible_del fp hp.once ⟨P, hP, gP⟩ g1 p2) (flexible_del fq hq.once ⟨Q, hQ, gQ⟩ g2 q2)
      refine ⟨q, reach_ins hP hQ h1 h2 r1, r2.trans ?_⟩
      rw [hcE, hcF]
      have h3 : (Fintype.card {a // a ≠ f.1} : ℚ) + 1 = Fintype.card α := by exact_mod_cast card_ne f.1
      rw [← h3]
      push_cast
      linarith

end Pancake.FT.Restart
