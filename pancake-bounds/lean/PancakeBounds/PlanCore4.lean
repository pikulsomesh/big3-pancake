import PancakeBounds.PlanCore3

/-! # All cycles that are not facing pairs with a finished triple between (towards `core_rows`) -/

namespace Pancake.FT
open Pancake.Rows
namespace TargetData
variable {t K : ℕ} {d : TargetData t K} {ch : Fin t → Bool} {T : Set (Fin t)}

/-- **A cycle without a start**: all arrows are blocked. It is opened at three vertices `v → p → u → q`. -/
theorem cycle_turn {v p u q : Fin t} {m : ℕ} (h : d.IsCyc v m) (hm : 3 ≤ m) {S : Set (Fin t)} {R₀ : Set (Ct t)}
    (hS : ∀ k ∈ S, ∀ b, (k, b) ∈ R₀) (hR₀ : ∀ j b, (d.nx^[j] v, b) ∉ R₀)
    (tv : d.tg v = some (.w (p, false))) (tp : d.tg p = some (.w (u, true))) (tu : d.tg u = some (.w (q, false)))
    (cv : ch v = false) (cp : ch p = true) (cu : ch u = true) (cq : ch q = true)
    (hvu : (v : ℕ) < u) (hup : (u : ℕ) < p) (huq : (u : ℕ) < q)
    (hin : ∀ j, 3 ≤ j → j < m → ∀ c, d.tg (d.nx^[j] v) = some (.w c) → ch c.1 = !c.2)
    {rs : List (Row (Lt t))} (hI : Inv d ch T R₀ S rs) :
    ∃ rs', Inv d ch T (R₀ ∪ {c | c.1 ∈ d.orb v}) (S ∪ d.orb v) rs' := by
  have n1 : d.nx^[1] v = p := nx_eq tv
  have n2 : d.nx^[2] v = u := by rw [Function.iterate_succ_apply', n1]; exact nx_eq tp
  have n3 : d.nx^[3] v = q := by rw [Function.iterate_succ_apply', n2]; exact nx_eq tu
  have hvq : v ≠ q := by rintro rfl; rw [cv] at cq; exact absurd cq (by simp)
  have hpq : p ≠ q := by
    rcases Nat.lt_or_ge 3 m with h3 | h3
    · rw [← n1, ← n3]; intro e; have := h.inj (by omega) h3 e; omega
    · have e : d.nx^[3] v = v := by have := h.back; rwa [show m = 3 by omega] at this
      rw [n3] at e; exact absurd e.symm hvq
  have hvp : v ≠ p := fun e => by rw [e] at hvu; omega
  have hvu' : v ≠ u := fun e => by rw [e] at hvu; omega
  have hpu : p ≠ u := fun e => by rw [e] at hup; omega
  have huq' : u ≠ q := fun e => by rw [e] at huq; omega
  have rv := hR₀ 0
  have rp := hR₀ 1
  have ru := hR₀ 2
  have rq := hR₀ 3
  have mv := mem_both h 0
  have mp := mem_both h 1
  have mu := mem_both h 2
  have mq := mem_both h 3
  rw [n1] at rp mp; rw [n2] at ru mu; rw [n3] at rq mq
  rw [Function.iterate_zero_apply] at rv mv
  have nS : ∀ {x : Fin t}, (∀ b, (x, b) ∉ R₀) → x ∉ S := fun hx h => hx true (hS _ h _)
  have i1 := hI.one hS (mu false) (ru false)
  have hS1 : ∀ k ∈ S, ∀ b, (k, b) ∈ R₀ ∪ {(u, false)} := fun k hk b => Or.inl (hS k hk b)
  have a1 : (v, ch v) ∉ R₀ ∪ {(u, false)} := by
    rintro (h | h)
    · exact rv _ h
    · exact hvu' (congrArg Prod.fst h)
  have a2 : inc ch (.w (p, false)) ∉ R₀ ∪ {(u, false)} := by
    rintro (h | h)
    · exact rp _ h
    · exact hpu (congrArg Prod.fst h)
  have a3 : inc ch (.w (p, false)) ≠ (v, ch v) := fun h => hvp (congrArg Prod.fst h).symm
  have i2 := i1.arrow tv (mv _) (mp _) a1 a2 a3 (gd_first (τ := .w (p, false)) hS1 (mv _) (mp _) a1 a2 a3 (Or.inl
    ⟨ps (u, false), brk_of_mem (Or.inl (Or.inr rfl)), Or.inl ⟨by rw [ps_f]; omega, by
      have := pos_sw_f (i := p) (by omega); rw [ps_f]; simp only [tslot]; omega⟩⟩))
  simp only [inc, cv] at i2
  have i3 := i2.snoc (r := [(sw (p, true), sx (p, true)), (sw (u, true), sx (u, true)), (sw (q, false), sx (q, false))])
    (M := {p, u}) (R' := (R₀ ∪ {(u, false)} ∪ {(v, false), (p, false)}) ∪ {(p, true), (u, true), (q, false)})
    [(p, true), (u, true), (q, false)] rfl (by simp [hpu, hpq]) ?_ (by simp) ?_ ?_
    (fun c => by simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, List.mem_cons,
      List.not_mem_nil, or_false])
    (gd_turn (v := v) ?_ tv hvu hup huq hpq ?_ ?_ ?_ (by simp) (by simp) (by simp))
  · have eR : (R₀ ∪ {(u, false)} ∪ {(v, false), (p, false)}) ∪ {(p, true), (u, true), (q, false)} =
        RR d ch v R₀ 3 := by
      ext ⟨i, b⟩
      simp only [RR, n3, cv, cq, Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Bool.not_true]
      constructor
      · rintro (((h | h) | h | h) | h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨2, by omega, by omega, by rw [n2]; exact congrArg Prod.fst h⟩)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl ⟨1, by omega, by omega, by rw [n1]; exact congrArg Prod.fst h⟩)
        · exact Or.inr (Or.inl ⟨1, by omega, by omega, by rw [n1]; exact congrArg Prod.fst h⟩)
        · exact Or.inr (Or.inl ⟨2, by omega, by omega, by rw [n2]; exact congrArg Prod.fst h⟩)
        · exact Or.inr (Or.inr (Or.inr h))
      · rintro (h | ⟨j, h3, h4, h5⟩ | h | h)
        · simp [h]
        · obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
          · rw [n1] at h5; subst h5; cases b <;> simp
          · rw [n2] at h5; subst h5; cases b <;> simp
        · simp [h]
        · simp [h]
    have eN : S ∪ {v} ∪ {p, u} = NN d v S 3 := by
      ext x
      simp only [NN, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ((h | h) | h | h)
        · exact Or.inl h
        · exact Or.inr ⟨0, by omega, h⟩
        · exact Or.inr ⟨1, by omega, by rw [n1, h]⟩
        · exact Or.inr ⟨2, by omega, by rw [n2, h]⟩
      · rintro (h | ⟨j, h4, h5⟩)
        · simp [h]
        · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          · rw [Function.iterate_zero_apply] at h5; simp [h5]
          · rw [n1] at h5; simp [h5]
          · rw [n2] at h5; simp [h5]
    rw [eR, eN] at i3
    have := tail_rows h hS hR₀ tv (by omega) hin (fun k hk _ => Or.inl ⟨ps (u, false), brk_of_mem
      (Or.inr (Or.inl ⟨2, by omega, by omega, n2.symm⟩)), Or.inl ⟨by rw [ps_f]; omega, by
      have := pos_sw_f (i := p) (by omega); rw [ps_f]; omega⟩⟩) i3 m hm le_rfl
    rwa [RR_end h, NN_end h] at this
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨mp _, ?_⟩, ⟨mu _, ?_⟩, mq _, ?_⟩
    · simp [rp, hpu, hvp.symm]
    · simp [ru, hpu.symm, hvu'.symm]
    · simp [rq, hvq.symm, hpq.symm, huq'.symm]
  · intro l
    simp [contacts, tp, tu, Pancake.FT.arrow, tslot, cp, cu]
  · rintro k (rfl | rfl) τ hτ
    · rw [tp] at hτ; rw [← Option.some.inj hτ]
      exact ⟨mu _, fun h => hpu (congrArg Prod.fst h).symm⟩
    · rw [tu] at hτ; rw [← Option.some.inj hτ]
      exact ⟨mq _, fun h => huq' (congrArg Prod.fst h).symm⟩
  · rintro k (h | h) hk b
    · exact Or.inl (hS1 k h b)
    · exact absurd h hk
  · rintro (h | h)
    · exact nS ru h
    · exact hvu' h.symm
  · rintro (h | h)
    · exact nS rp h
    · exact hvp h.symm
  · rintro (h | h)
    · exact nS rq h
    · exact hvq h.symm

/-- the contact of `x` goes over one of its own cuts, or it is blocked -/
theorem blocked_or {x : Fin t} {c : Ct t} (hc : c ∈ d.cutsIn) (b : Bool) :
    d.SepBy {(x, b), c} (3 * x) (pos (sw c).1) ∨ (c.2 = false ∧ b = false ∧ x < c.1 ∧ (x : ℕ) / K = (c.1 : ℕ) / K) ∨
      (c.2 = true ∧ b = true ∧ c.1 < x ∧ (x : ℕ) / K = (c.1 : ℕ) / K) := by
  have hc0 := d.pos_of (Or.inl hc)
  have hcK := d.inside c (Or.inl hc)
  have b1 : ∀ P, P = ps (x, b) ∨ P = ps c → (3 * (x : ℕ) < P ∧ P ≤ pos (sw c).1 ∨ pos (sw c).1 < P ∧ P ≤ 3 * x) →
      d.SepBy {(x, b), c} (3 * x) (pos (sw c).1) := by
    rintro P (rfl | rfl) h
    · exact ⟨_, brk_of_mem (by simp), h⟩
    · exact ⟨_, brk_of_mem (by simp), h⟩
  -- the border of an interval
  have b2 : ∀ q : ℕ, (3 * (x : ℕ) < 3 * (q * K) ∧ 3 * (q * K) ≤ pos (sw c).1 ∨
      pos (sw c).1 < 3 * (q * K) ∧ 3 * (q * K) ≤ 3 * x) → d.SepBy {(x, b), c} (3 * x) (pos (sw c).1) := by
    intro q h
    refine ⟨_, ⟨by omega, fun c' hc' _ h' => d.inside c' hc' ?_⟩, h⟩
    have : (c'.1 : ℕ) = q * K := by simp only [ps] at h'; split at h' <;> omega
    rw [this]; exact Nat.mul_mod_left q K
  obtain ⟨j, b'⟩ := c
  dsimp only at hc0 hcK ⊢
  cases b' with
  | false =>
    have hp := pos_sw_f hc0
    have p1 := ps_f j
    rcases Nat.lt_or_ge x j with h | h
    · cases b with
      | true =>
        have p2 := ps_t x
        exact Or.inl (b1 _ (Or.inl rfl) (by omega))
      | false =>
        by_cases hq : (x : ℕ) / K = (j : ℕ) / K
        · exact Or.inr (Or.inl ⟨rfl, rfl, h, hq⟩)
        · left
          have hK : 0 < K := Nat.pos_of_ne_zero fun h => hq (by simp [h])
          have h1 : (x : ℕ) / K < (j : ℕ) / K := lt_of_le_of_ne (Nat.div_le_div_right h.le) hq
          have h2 := (Nat.div_lt_iff_lt_mul hK).1 h1
          have h3 := Nat.div_mul_le_self (j : ℕ) K
          have h4 : (j : ℕ) / K * K ≠ j := fun e => hcK (by rw [← e]; exact Nat.mul_mod_left _ K)
          exact b2 ((j : ℕ) / K) (by omega)
    · exact Or.inl (b1 _ (Or.inr rfl) (by omega))
  | true =>
    have hp := pos_sw_t j
    have p1 := ps_t j
    rcases Nat.lt_or_ge j x with h | h
    · cases b with
      | false =>
        have p2 := ps_f x
        exact Or.inl (b1 _ (Or.inl rfl) (by omega))
      | true =>
        by_cases hq : (x : ℕ) / K = (j : ℕ) / K
        · exact Or.inr (Or.inr ⟨rfl, rfl, h, hq⟩)
        · left
          have hK : 0 < K := Nat.pos_of_ne_zero fun h => hq (by simp [h])
          have h1 : (j : ℕ) / K < (x : ℕ) / K := lt_of_le_of_ne (Nat.div_le_div_right h.le) (Ne.symm hq)
          have h2 := (Nat.div_lt_iff_lt_mul hK).1 h1
          have h3 := Nat.div_mul_le_self (x : ℕ) K
          exact b2 ((x : ℕ) / K) (by omega)
    · exact Or.inl (b1 _ (Or.inr rfl) (by omega))

theorem orb_nx {v x : Fin t} (h : x ∈ d.orb v) : d.nx x ∈ d.orb v := by
  obtain ⟨j, rfl⟩ := h; exact ⟨j + 1, (Function.iterate_succ_apply' _ _ _).symm⟩

/-- **One cycle.** -/
theorem one_cycle {v : Fin t} {m : ℕ} (h : d.IsCyc v m) {S : Set (Fin t)} {R₀ : Set (Ct t)}
    (hS : ∀ k ∈ S, ∀ b, (k, b) ∈ R₀) (hSc : ∀ k ∈ S, d.nx k ∈ S) (hR₀ : ∀ x ∈ d.orb v, ∀ b, (x, b) ∉ R₀)
    (hF : ∀ i j, i ∈ d.orb v → d.Facing i j → d.mid i ∈ T)
    {rs : List (Row (Lt t))} (hI : Inv d ch T R₀ S rs) :
    ∃ ch' : Fin t → Bool, (∀ x, x ∉ d.orb v → ch' x = ch x) ∧
      ∃ rs', Inv d ch' T (R₀ ∪ {c | c.1 ∈ d.orb v}) (S ∪ d.orb v) rs' := by
  classical
  have hSo : ∀ x ∈ S, x ∉ d.orb v := fun x hx h' => hR₀ x h' true (hS x hx _)
  have cong : ∀ ch' : Fin t → Bool, (∀ x, x ∉ d.orb v → ch' x = ch x) → Inv d ch' T R₀ S rs := by
    intro ch' h'
    refine hI.congr fun k hk τ hτ => ⟨h' k (hSo k hk), ?_⟩
    rw [← nx_eq hτ]; exact h' _ (hSo _ (hSc k hk))
  -- the predecessor on the cycle
  have prev : ∀ x ∈ d.orb v, d.nx^[m - 1] (d.nx x) = x := by
    rintro x ⟨j, rfl⟩
    rw [← Function.iterate_succ_apply, show (m - 1).succ = m by have := h.pos; omega]
    exact (h.shift j).back
  have ex : ∀ {x}, x ∈ d.orb v → ∃ k, x = d.nx^[k] v := id
  have hin0 : ∀ x ∈ d.orb v, ∀ j, d.nx^[j] x ∈ d.orb v := by
    rintro x ⟨k, rfl⟩ j; exact ⟨j + k, (Function.iterate_add_apply _ _ _ _).symm⟩
  let cs : Fin t → Bool := fun x => match d.tg (d.nx^[m - 1] x) with
    | some (.w c) => c.2
    | _ => false
  let ch1 : Fin t → Bool := fun x => if x ∈ d.orb v then !cs x else ch x
  have hch1 : ∀ x ∈ d.orb v, ∀ c, d.tg x = some (.w c) → ch1 c.1 = !c.2 := by
    intro x hx c hc
    have e : c.1 = d.nx x := (nx_eq hc).symm
    have h1 : cs c.1 = c.2 := by simp only [cs]; rw [e, prev x hx, hc]
    simp only [ch1]; rw [ite_eq_left (by rw [e]; exact orb_nx hx), h1]
  have hch1' : ∀ x, x ∉ d.orb v → ch1 x = ch x := fun x hx => ite_eq_right hx
  -- start at any vertex of the cycle
  have start : ∀ (x : Fin t) (c₀ : Ct t) (ch' : Fin t → Bool), x ∈ d.orb v → (∀ x, x ∉ d.orb v → ch' x = ch x) →
      d.tg x = some (.w c₀) → (∀ y ∈ d.orb v, ∀ c, d.tg y = some (.w c) → ch' c.1 = !c.2) →
      (d.SepBy {(x, ch' x), c₀} (3 * x) (pos (sw c₀).1) ∨
      ((∃ v' ∈ T, ∀ b, d.SepBy {(v', b)} (3 * x) (pos (sw c₀).1)) ∧ m = 2 ∧ (x : ℕ) < d.nx x ∧
        ch' (d.nx x) = true)) → ∃ ch' : Fin t → Bool, (∀ x, x ∉ d.orb v → ch' x = ch x) ∧
      ∃ rs', Inv d ch' T (R₀ ∪ {c | c.1 ∈ d.orb v}) (S ∪ d.orb v) rs' := by
    intro x c₀ ch' hx h1 h2 h3 h4
    refine ⟨ch', h1, ?_⟩
    obtain ⟨k, hk⟩ := ex hx
    have h5 := h.shift k
    have h6 := h.orb_shift k
    rw [← hk] at h5 h6
    have := cycle_start h5 hS (fun j b => hR₀ _ (hin0 x hx j) b) h2
      (fun j _ c hc => h3 _ (hin0 x hx j) c hc) h4 (cong ch' h1)
    rwa [h6] at this
  by_cases hX : ∃ x ∈ d.orb v, ∃ j, d.tg x = some (.x j)
  · -- a vertex that is entered at the `x` and sends its arrow to a `w`
    obtain ⟨y, hy, ⟨j, hj⟩, c₀, hc₀⟩ : ∃ y ∈ d.orb v, (∃ j, d.tg y = some (.x j)) ∧
        ∃ c, d.tg (d.nx y) = some (.w c) := by
      by_contra hno
      obtain ⟨x, hx, hx1⟩ := hX
      have all : ∀ i, (∃ j, d.tg (d.nx^[i] x) = some (.x j)) ∧ d.rank x + i ≤ d.rank (d.nx^[i] x) := by
        intro i
        induction i with
        | zero => exact ⟨hx1, le_rfl⟩
        | succ i ih =>
          obtain ⟨⟨j, hj⟩, h2⟩ := ih
          have h3 := d.rank_lt _ _ hj
          have h4 : d.nx (d.nx^[i] x) = j := nx_eq hj
          rw [Function.iterate_succ_apply', h4]
          refine ⟨?_, by omega⟩
          have h5 : j ∈ d.orb v := by rw [← h4]; exact orb_nx (hin0 x hx i)
          obtain ⟨k, hk⟩ := ex h5
          obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.1 (h.tg k)
          rw [← hk] at hτ
          cases τ with
          | x j' => exact ⟨j', hτ⟩
          | w c => exact absurd ⟨_, hin0 x hx i, ⟨j, hj⟩, c, by rw [h4]; exact hτ⟩ hno
      have h1 := (all m).2
      obtain ⟨k, rfl⟩ := ex hx
      rw [(h.shift k).back] at h1
      have := h.pos; omega
    have hyj : d.nx y = j := nx_eq hj
    have hyo : j ∈ d.orb v := hyj ▸ orb_nx hy
    rw [hyj] at hc₀
    have hprev : ∀ x ∈ d.orb v, d.nx x = j → x = y := fun x hx e => by
      rw [← prev x hx, e, ← hyj, prev y hy]
    refine start j c₀ (Function.update ch1 j (!c₀.2)) hyo ?_ hc₀ ?_ (Or.inl ?_)
    · intro x hx
      rw [Function.update_of_ne (by rintro rfl; exact hx hyo)]
      exact hch1' x hx
    · intro x hx c hc
      have : c.1 ≠ j := by
        intro e
        rw [hprev x hx ((nx_eq hc).trans e), hj] at hc
        cases hc
      rw [Function.update_of_ne this]
      exact hch1 x hx c hc
    · rw [Function.update_self]
      have hne : c₀.1 ≠ j := by
        intro e
        have := hprev j hyo ((nx_eq hc₀).trans e)
        rw [← this, hc₀] at hj; cases hj
      rcases blocked_or (d.tg_w _ _ hc₀) (!c₀.2) with h1 | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
      · exact h1
      · rw [h1] at h2; simp at h2
      · rw [h1] at h2; simp at h2
  · have hW : ∀ x ∈ d.orb v, ∃ c, d.tg x = some (.w c) := by
      intro x hx
      obtain ⟨k, hk⟩ := ex hx
      obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.1 (h.tg k)
      rw [← hk] at hτ
      cases τ with
      | x j' => exact absurd ⟨x, hx, j', hτ⟩ hX
      | w c => exact ⟨c, hτ⟩
    by_cases hU : ∃ x ∈ d.orb v, ∃ c, d.tg x = some (.w c) ∧ d.SepBy {(x, ch1 x), c} (3 * x) (pos (sw c).1)
    · obtain ⟨x, hx, c, hc, h1⟩ := hU
      exact start x c ch1 hx hch1' hc hch1 (Or.inl h1)
    · -- all arrows are blocked
      have hB : ∀ x ∈ d.orb v, d.tg x = some (.w (d.nx x, !ch1 (d.nx x))) ∧ (x : ℕ) / K = (d.nx x : ℕ) / K ∧
          ((ch1 x = false ∧ ch1 (d.nx x) = true ∧ (x : ℕ) < d.nx x) ∨
            (ch1 x = true ∧ ch1 (d.nx x) = false ∧ (d.nx x : ℕ) < x)) := by
        intro x hx
        obtain ⟨c, hc⟩ := hW x hx
        have e : c.1 = d.nx x := (nx_eq hc).symm
        have e2 := hch1 x hx c hc
        have e3 : c = (d.nx x, !ch1 (d.nx x)) := by
          rw [← e, e2]; simp
        rcases blocked_or (d.tg_w _ _ hc) (ch1 x) with h1 | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · exact absurd ⟨x, hx, c, hc, h1⟩ hU
        · rw [e3] at h1; rw [e] at h3 h4
          exact ⟨by rw [← e3]; exact hc, h4, Or.inl ⟨h2, by simpa using h1, h3⟩⟩
        · rw [e3] at h1; rw [e] at h3 h4
          exact ⟨by rw [← e3]; exact hc, h4, Or.inr ⟨h2, by simpa using h1, h3⟩⟩
      have hv0 : v ∈ d.orb v := ⟨0, rfl⟩
      -- a vertex with its in-arrow from the right
      obtain ⟨i, hi, hci⟩ : ∃ i ∈ d.orb v, ch1 i = false := by
        rcases (hB v hv0).2.2 with ⟨h1, -⟩ | ⟨-, h1, -⟩
        · exact ⟨v, hv0, h1⟩
        · exact ⟨_, orb_nx hv0, h1⟩
      rcases Nat.lt_or_ge 2 m with hm | hm
      · obtain ⟨u, ⟨huo, hcu⟩, hmax⟩ := (Set.toFinite {x | x ∈ d.orb v ∧ ch1 x = false}).exists_maximal ⟨i, hi, hci⟩
        have hmax : ∀ x ∈ d.orb v, ch1 x = false → x ≤ u := by
          intro x hx h1
          rcases le_total x u with h2 | h2
          · exact h2
          · exact hmax ⟨hx, h1⟩ h2
        obtain ⟨w, hwo, hwu⟩ : ∃ w ∈ d.orb v, d.nx (d.nx w) = u := by
          refine ⟨d.nx^[m - 2] u, hin0 u huo _, ?_⟩
          rw [← Function.iterate_succ_apply' d.nx, ← Function.iterate_succ_apply' d.nx,
            show (m - 2).succ.succ = m by omega]
          obtain ⟨k, rfl⟩ := ex huo
          exact (h.shift k).back
        have hpo := orb_nx hwo
        obtain ⟨tw, -, bw⟩ := hB w hwo
        obtain ⟨tp, -, bp⟩ := hB _ hpo
        obtain ⟨tu, -, bu⟩ := hB u huo
        rw [hwu, hcu] at tp bp
        have bp : ch1 (d.nx w) = true ∧ (u : ℕ) < d.nx w := by simpa using bp
        have bu : ch1 (d.nx u) = true ∧ (u : ℕ) < d.nx u := by simpa [hcu] using bu
        rw [bp.1] at tw bw
        have bw : ch1 w = false ∧ (w : ℕ) < d.nx w := by simpa using bw
        rw [bu.1] at tu
        have hwu' : w ≠ u := by
          obtain ⟨k, hk⟩ := ex hwo
          have h5 := h.shift k
          rw [← hk] at h5
          intro e
          have := h5.inj (i := 0) (j := 2) (by omega) hm (e.trans hwu.symm)
          omega
        have hwlt : (w : ℕ) < u := lt_of_le_of_ne (hmax w hwo bw.1) fun e => hwu' (Fin.ext e)
        have hpu : d.nx w ≠ u := fun e => by have := bp.2; rw [e] at this; omega
        have hqu : d.nx u ≠ u := fun e => by have := bu.2; rw [e] at this; omega
        have hch' : ∀ x, x ∉ d.orb v → Function.update ch1 u true x = ch x := by
          intro x hx
          rw [Function.update_of_ne (by rintro rfl; exact hx huo)]
          exact hch1' x hx
        refine ⟨Function.update ch1 u true, hch', ?_⟩
        obtain ⟨k, hk⟩ := ex hwo
        have h5 := h.shift k
        have h6 := h.orb_shift k
        rw [← hk] at h5 h6
        have := cycle_turn h5 hm hS (fun j b => hR₀ _ (hin0 w hwo j) b) tw tp tu
          (by rw [Function.update_of_ne hwu']; exact bw.1) (by rw [Function.update_of_ne hpu]; exact bp.1)
          (Function.update_self ..) (by rw [Function.update_of_ne hqu]; exact bu.1) hwlt bp.2 bu.2 ?_ (cong _ hch')
        · rwa [h6] at this
        · intro j hj hjm c hc
          have hjo := hin0 w hwo j
          rw [Function.update_of_ne]
          · exact hch1 _ hjo c hc
          · intro e
            have h7 : d.nx^[j] w = d.nx w := by
              rw [← prev _ hjo, nx_eq hc]
              rw [show Tg.owner (.w c) = u from e, ← hwu, prev _ hpo]
            have := h5.inj (j := 1) hjm (by omega) h7
            omega
      · obtain ⟨ti, hK, bi⟩ := hB i hi
        obtain ⟨tj, -, bj⟩ := hB _ (orb_nx hi)
        have bi : ch1 (d.nx i) = true ∧ (i : ℕ) < d.nx i := by simpa [hci] using bi
        obtain ⟨k, hk⟩ := ex hi
        have h5 := h.shift k
        rw [← hk] at h5
        have hm2 : m = 2 := by
          have := h.pos
          by_contra hne
          obtain rfl : m = 1 := by omega
          have h6 : d.nx i = i := h5.back
          have := bi.2; rw [h6] at this; omega
        subst hm2
        have h6 : d.nx (d.nx i) = i := h5.back
        rw [h6, hci] at tj
        rw [bi.1] at ti
        have hfac : d.Facing i (d.nx i) := ⟨bi.2, hK, ti, tj⟩
        have hv' := hF i _ hi hfac
        obtain ⟨h7, h8, -⟩ := hfac.mid
        generalize d.mid i = v' at hv' h7 h8
        have h7 : (i : ℕ) < v' := h7
        have h8 : (v' : ℕ) < d.nx i := h8
        refine start i _ ch1 hi hch1' ti hch1 (Or.inr ⟨⟨v', hv', fun b => ?_⟩, rfl, bi.2, bi.1⟩)
        refine ⟨_, brk_of_mem rfl, Or.inl ?_⟩
        have := pos_sw_f (i := d.nx i) (by omega)
        have hb : ps (v', b) ≤ 3 * (v' : ℕ) + 1 ∧ 3 * (v' : ℕ) ≤ ps (v', b) := by
          cases b
          · rw [ps_f]; omega
          · rw [ps_t]; omega
        simp only [Bool.not_true]
        have := bi.2
        omega

end TargetData
end Pancake.FT
