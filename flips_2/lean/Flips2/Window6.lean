import Flips2.Base

/-!
# The starting window is robust
-/

namespace Flips2
open List

/-! ## Robustness of a ring of ports -/

theorem f1 : ∀ i : Fin 4, i + 1 ≠ i := by decide
theorem f2 : ∀ i : Fin 4, i + 1 + 1 ≠ i := by decide
theorem f3 : ∀ i : Fin 4, i + 1 + 1 + 1 ≠ i := by decide
theorem f4 : ∀ i : Fin 4, i + 1 + 1 + 1 + 1 = i := by decide
theorem f5 : ∀ i j : Fin 4, j ≠ i → j + 1 ≠ i → j + 1 + 1 ≠ i → j + 1 + 1 + 1 = i := by decide

theorem ring_robust {V : Type*} {R : V → V → Prop} {U : Set V} (d : Fin 4 → Port V) (hinj : Function.Injective d) (e : Fin 4 → ℕ × ℕ)
    (he : ∀ i, e i ∈ (d i).ty) (hs : ∀ i, small 12 (d i).ty = true)
    (inner : ∀ i, ∀ x ∈ (d i).ty.erase (e i), Conn R ((d i).f x.1) ((d i).f x.2))
    (u v : Fin 4 → ℕ) (huv : ∀ i, (e i = (u i, v i)) ∨ e i = (v i, u i))
    (link : ∀ i, Conn R ((d i).f (v i)) ((d (i + 1)).f (u (i + 1))))
    (hU : ∀ x ∈ U, ∃ i, ∃ p < 12, Conn R x ((d i).f p)) : Robust R U (Set.range d) := by
  rintro E _ ⟨i, rfl⟩ hE
  have up : ∀ {x y}, Conn R x y → Conn (Plug R (Set.range d) E (d i)) x y := fun h => h.mono fun _ _ h => .inl h
  have lt : ∀ j, u j < 12 ∧ v j < 12 := by
    intro j
    have h1 := hs j
    simp only [small, all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
    have := h1 _ (he j)
    rcases huv j with h | h <;> rw [h] at this
    · exact this
    · exact this.symm
  have other : ∀ j, d j ≠ d i → ∀ p < 12, ∀ q < 12, Conn (Plug R (Set.range d) E (d i)) ((d j).f p) ((d j).f q) := by
    intro j hj p hp q hq
    refine Conn.bind (f := (d j).f) ?_ (hE (d j) ⟨j, rfl⟩ hj (e j) (he j) p hp q hq)
    rintro a b (h | h)
    · exact up (inner j _ h)
    · exact .of (.inr ⟨d j, ⟨j, rfl⟩, hj, a, b, h, rfl, rfl⟩)
  have go1 : ∀ j, j ≠ i → Conn (Plug R (Set.range d) E (d i)) ((d j).f (u j)) ((d j).f (v j)) := fun j h =>
    other j (fun h' => h (hinj h')) _ (lt j).1 _ (lt j).2
  have loop : Conn (Plug R (Set.range d) E (d i)) ((d i).f (v i)) ((d i).f (u i)) := by
    have a0 := up (link i)
    have a1 := go1 (i + 1) (f1 i)
    have a2 := up (link (i + 1))
    have a3 := go1 (i + 1 + 1) (f2 i)
    have a4 := up (link (i + 1 + 1))
    have a5 := go1 (i + 1 + 1 + 1) (f3 i)
    have a6 := up (link (i + 1 + 1 + 1))
    have e4 : i + 1 + 1 + 1 + 1 = i := f4 i
    rw [e4] at a6
    exact (((((a0.trans a1).trans a2).trans a3).trans a4).trans a5).trans a6
  have ty : ∀ x ∈ (d i).ty, Conn (Plug R (Set.range d) E (d i)) ((d i).f x.1) ((d i).f x.2) := by
    intro x hx
    by_cases h : x = e i
    · subst h
      rcases huv i with h | h <;> rw [h]
      · exact loop.symm
      · exact loop
    · exact up (inner i x ((List.mem_erase_of_ne h).2 hx))
  refine ⟨ty, fun x hx => ?_⟩
  obtain ⟨j, p, hp, c⟩ := hU x hx
  by_cases hj : j = i
  · subst hj; exact ⟨p, hp, up c⟩
  -- from any other port to port `i`, going round
  have b : ∀ j, j ≠ i → ∀ p < 12, Conn (Plug R (Set.range d) E (d i)) ((d j).f p) ((d (j + 1)).f (u (j + 1))) :=
    fun j h p hp => (other j (fun h' => h (hinj h')) p hp _ (lt j).2).trans (up (link j))
  refine ⟨u i, (lt i).1, (up c).trans ?_⟩
  have b1 := b j hj p hp
  by_cases h1 : j + 1 = i
  · rwa [h1] at b1
  have b2 := b1.trans (b _ h1 _ (lt _).1)
  by_cases h2 : j + 1 + 1 = i
  · rwa [h2] at b2
  have b3 := b2.trans (b _ h2 _ (lt _).1)
  have h3 : j + 1 + 1 + 1 = i := f5 i j hj h1 h2
  rwa [h3] at b3

/-! ## The window -/

theorem Tb_closed : chk (fun l => [2, 3, 4].all fun g => !(tb g l) || (tb g (sw (g + 1) l) && tb g (sw (g - 1) l))) 6 [] = true := by
  decide +kernel

theorem inner_ok : chk (fun l => ([1, 2, 3, 4].all fun g => (go (fun _ => true) 9 l g true 0).isSome) &&
    ([2, 3, 4, 5].all fun g => (go (fun _ => true) 9 l g false 0).isSome)) 6 [] = true := by
  decide +kernel

theorem sets_disjoint : ∀ i < 4, ∀ j < 4, i = j ∨ ∀ p < 12, ∀ q < 12,
    evl (jsW (itemOf i) p) ≠ evl (jsW (itemOf j) q) := by decide +kernel

theorem arc_mem {a b c d : ℕ} (h : (a, b, c, d) ∈ arcs) : Conn N6 ((P6 a).f b) ((P6 c).f d) := (arc_conn h).1

/-- closing pair of each port, and the points where the ring enters and leaves it -/
def clE : Fin 4 → ℕ × ℕ := ![(7, 10), (7, 10), (6, 8), (2, 8)]
def clU : Fin 4 → ℕ := ![7, 10, 6, 8]
def clV : Fin 4 → ℕ := ![10, 7, 8, 2]

theorem link_data : ∀ i : Fin 4, ((i : ℕ), clV i, ((i + 1 : Fin 4) : ℕ), clU (i + 1)) ∈ arcs ∨
    (((i + 1 : Fin 4) : ℕ), clU (i + 1), (i : ℕ), clV i) ∈ arcs := by decide +kernel
theorem inner_data : ∀ i : Fin 4, ∀ x ∈ ((itemOf i).ty T0 T0).erase (clE i), ((i : ℕ), x.1, (i : ℕ), x.2) ∈ arcs := by
  decide +kernel

theorem foldl_or (l : List (ℕ × ℕ × ℕ × ℕ)) (k : ℕ) : ∀ M, (l.foldl (fun M a => M ||| seen a) M).testBit k = true →
    M.testBit k = true ∨ ∃ a ∈ l, (seen a).testBit k = true := by
  induction l with
  | nil => intro M h; exact .inl h
  | cons a l ih =>
    intro M h
    rcases ih _ h with h | ⟨b, hb, h⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at h
      exact h.imp id fun h => ⟨a, mem_cons_self, h⟩
    · exact .inr ⟨b, mem_cons_of_mem _ hb, h⟩

theorem end_port {x : W} (hx : x ∈ G 6) : ∃ i < 4, ∃ p < 12, Conn N6 (x, 1, true) ((P6 i).f p) ∧
    ∃ q < 12, Conn N6 (x, 5, false) ((P6 i).f q) := by
  by_cases hs : stop (word 8 x) = true
  · simp only [stop, any_eq_true] at hs
    obtain ⟨c, hc, h⟩ := hs
    rw [← spc_eq] at hc
    simp only [spc, mem_flatMap, mem_range, mem_map] at hc
    obtain ⟨i, hi, q, hq, rfl⟩ := hc
    have h1 := Nat.eq_of_beq_eq_true h
    rw [← word_pr (jsW_lt i hi _ (by omega))] at h1
    have := c6_inj (jsW_G hi (by omega)) hx h1
    subst this
    refine ⟨i, hi, 2 * q, by omega, ?_, 2 * q + 1, by omega, ?_⟩
    · rw [P6_f, ite_eq_right (by omega)]; exact .rfl'
    · rw [P6_f, ite_eq_left (by omega)]
      have : jsW (itemOf i) (2 * q + 1) = jsW (itemOf i) (2 * q) := by
        unfold jsW; rw [show (2 * q + 1) / 4 = 2 * q / 4 by omega, show (2 * q + 1) / 2 % 2 = 2 * q / 2 % 2 by omega]
      rw [this]; exact .rfl'
  · have hs : stop (word 8 x) = false := by simpa using hs
    have h := arcs_all
    rw [fn_eq] at h
    have h := chk_word h hx
    simp only [hs, Bool.false_or] at h
    rcases foldl_or _ _ _ h with h | ⟨a, ha, h⟩
    · simp at h
    · obtain ⟨h1, h2, _, _⟩ := arcs_small a ha
      have c := (arc_conn ha).2 x hx h
      exact ⟨a.1, h1, a.2.1, h2, c.symm, a.2.1, h2, (Conn.of (.arc x hx (stop_sound hs))).trans c.symm⟩

theorem win6 : Win 4 BB Tb bB T0 T0 where
  Tm := by
    rintro x g ⟨hx, h⟩
    dsimp only at hx h
    have hg : g = 2 ∨ g = 3 ∨ g = 4 := by
      unfold tb at h; split at h
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
      · cases h
    have h1 := chk_word Tb_closed hx
    simp only [all_eq_true] at h1
    have h2 := h1 g (by simpa using hg)
    rw [h, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2
    refine ⟨hx, by omega, by omega, ⟨mul_mem hx (s_mem (by omega) (by omega)), ?_⟩,
      ⟨mul_mem hx (s_mem (by omega) (by omega)), ?_⟩⟩
    · dsimp only; rw [word_s (by omega)]; exact h2.1
    · dsimp only; rw [word_s (by omega)]; exact h2.2
  bm := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := BB_iff.1 ha
    have := jsW_G hi (show 0 < 12 by omega)
    simpa [jsW, bB] using this
  dis := by
    intro a ha a' ha' x hx hx'
    obtain ⟨i, hi, rfl⟩ := BB_iff.1 ha
    obtain ⟨j, hj, rfl⟩ := BB_iff.1 ha'
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨q, hq, e⟩ := hx'
    by_contra hne
    refine (sets_disjoint i hi j hj).resolve_left (fun h => hne (by rw [h])) p hp q hq ?_
    rw [← word_pr (jsW_lt i hi p hp), ← word_pr (jsW_lt j hj q hq), ← wd_jsW, ← wd_jsW, e]
  rob := by
    have hF : {d | ∃ a ∈ BB, d = port a.z (a.t 4) (4 + 1) (bB a) (a.ty T0 T0)} = Set.range fun i : Fin 4 => P6 i := by
      ext d
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨i, hi, rfl⟩ := BB_iff.1 ha
        exact ⟨⟨i, hi⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨itemOf i, BB_iff.2 ⟨i, i.2, rfl⟩, rfl⟩
    rw [hF]
    refine ring_robust (fun i : Fin 4 => P6 i) ?_ clE (by decide) (by decide) ?_ clU clV (by decide) ?_ ?_
    · intro i j h
      by_contra hne
      have h0 := congrArg (fun d : Port Vx => (d.f 0).1) h
      simp only [P6_f] at h0
      refine (sets_disjoint i i.2 j j.2).resolve_left (fun h => hne (Fin.ext h)) 0 (by omega) 0 (by omega) ?_
      rw [← word_pr (jsW_lt i i.2 0 (by omega)), ← word_pr (jsW_lt j j.2 0 (by omega))]
      exact congrArg _ h0
    · intro i x hx; exact arc_mem (inner_data i x hx)
    · intro i
      rcases link_data i with h | h
      · exact arc_mem h
      · exact (arc_mem h).symm
    · rintro ⟨x, g, d⟩ ⟨hx, h1, h2, h3, h4⟩
      dsimp only at hx h1 h2 h3 h4
      have h := chk_word inner_ok hx
      simp only [Bool.and_eq_true, all_eq_true] at h
      have hr : ∃ r, go (fun _ => true) 9 (word 8 x) g d 0 = some r := by
        rw [← Option.isSome_iff_exists]
        cases d
        · have := h3 rfl; exact h.2 g (by simp; omega)
        · have := h4 rfl; exact h.1 g (by simp; omega)
      obtain ⟨⟨l', e, M'⟩, hr⟩ := hr
      obtain ⟨⟨x', q1, _, q3⟩, _⟩ := go_sound (fun x _ h => by cases h) _ _ _ _ _ _ _ _ hx hr
      obtain ⟨i, hi, p, hp, c1, q, hq, c2⟩ := end_port q1
      cases e
      · exact ⟨⟨i, hi⟩, q, hq, q3.trans c2⟩
      · exact ⟨⟨i, hi⟩, p, hp, q3.trans c1⟩

end Flips2
