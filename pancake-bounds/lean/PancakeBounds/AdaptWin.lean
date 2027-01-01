import PancakeBounds.AdaptChop
import PancakeBounds.JoiningW

/-!
# Both halves together

`Lay.win_bound`: for a layout whose operations can be carried out in every state of the others, the two halves are joined with time windows
(`joining_windows`): first the operations get their windows, then the rows of the first half are chosen, and the second half does not depend on the choice.
-/

namespace Pancake.FT.Adapt
open Pancake.Rows Long
variable {n K N : ℕ} {d : Line (Fin n) n K}
namespace Lay
variable {L : Lay d N}

/-- turning the letters inside the blocks does not change which links of the target are there -/
theorem GQ_swap {τ : Fin n → Bool} (τ' : Fin n → Bool) {a b : Fin n} (h : (b : ℕ) = a + 1) (hl : s((a, !τ a), (b, τ b)) ∈ L.GQ τ) :
    s((a, !τ' a), (b, τ' b)) ∈ L.GQ τ' := by
  have uniq : ∀ {a' b' : Fin n}, (b' : ℕ) = a' + 1 → s((a, !τ a), (b, τ b)) = s((a', !τ a'), (b', τ b')) → a' = a := by
    intro a' b' h1 h2
    rcases Sym2.eq_iff.1 h2 with ⟨h3, -⟩ | ⟨h3, h4⟩
    · exact (Prod.mk.inj h3).1.symm
    · have h5 := congrArg Fin.val (Prod.mk.inj h3).1; have h6 := congrArg Fin.val (Prod.mk.inj h4).1; omega
  rcases hl with ⟨x, hx, y, hy, h1⟩ | ⟨_, ⟨c, hc, rfl⟩, h1⟩
  · obtain rfl := uniq hy h1
    exact .inl ⟨x, hx, b, h, rfl⟩
  · obtain ⟨a', b', h2, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := cut_cases hc
    · rw [psi_cut_true τ h2] at h1
      obtain rfl := uniq h2 h1.symm
      obtain rfl : b' = b := Fin.ext (by omega)
      exact .inr ⟨_, ⟨_, hc, rfl⟩, psi_cut_true τ' h2⟩
    · rw [psi_cut_false τ h2] at h1
      obtain rfl := uniq h2 h1.symm
      obtain rfl : b' = b := Fin.ext (by omega)
      exact .inr ⟨_, ⟨_, hc, rfl⟩, psi_cut_false τ' h2⟩

/-- the free ends do not depend on the letters inside the blocks -/
theorem free_congr (hL : L.Fit) {σ σ' ch : Fin n → Bool} (h : L.Sg σ) (h' : L.Sg σ') {e : End (Fin n)}
    (h1 : ∃ f, s(e, f) ∈ L.GQ (L.tau σ ch)) (h2 : ¬ ∃ f, s(e, f) ∈ con L.gl σ ∪ L.F) :
    (∃ f, s(e, f) ∈ L.GQ (L.tau σ' ch)) ∧ ¬ ∃ f, s(e, f) ∈ con L.gl σ' ∪ L.F := by
  obtain ⟨a, b⟩ := e
  have hin : a ∈ L.gl → ¬ ∃ x ∈ L.gl, (a : ℕ) = x + 1 := by
    rintro h3 ⟨x, h4, h5⟩
    apply h2
    by_cases hb : b = σ a
    · subst hb
      exact ⟨(x, !σ x), .inl ⟨x, h4, a, h5, Sym2.eq_swap⟩⟩
    · obtain rfl : b = !σ a := by cases b <;> cases h : σ a <;> simp_all
      let y : Fin n := ⟨a + 1, hL.next a h3⟩
      exact ⟨(y, σ y), .inl ⟨a, h3, y, rfl, rfl⟩⟩
  have hτ : L.tau σ ch a = L.tau σ' ch a := tau_congr h h' hin
  constructor
  · obtain ⟨f, hf⟩ := h1
    obtain ⟨x, y, h3, h4⟩ := mem_GQ hf
    have h5 := GQ_swap (L.tau σ' ch) h3 (h4 ▸ hf)
    rcases Sym2.eq_iff.1 h4 with ⟨h6, -⟩ | ⟨h6, -⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h6
      exact ⟨_, by rw [hτ]; exact h5⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h6
      exact ⟨_, by rw [hτ, Sym2.eq_swap]; exact h5⟩
  · rintro ⟨f, ⟨x, hx, y, hy, h3⟩ | h3⟩
    · apply h2
      rcases Sym2.eq_iff.1 h3 with ⟨h6, -⟩ | ⟨h6, -⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h6
        rw [tau_bl (.inl hx), tau_bl (.inl hx)] at hτ
        exact ⟨_, .inl ⟨a, hx, y, hy, by rw [hτ]⟩⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h6
        rw [tau_bl (.inr ⟨x, hx, hy⟩), tau_bl (.inr ⟨x, hx, hy⟩)] at hτ
        exact ⟨(x, !σ x), .inl ⟨x, hx, a, hy, by rw [hτ, Sym2.eq_swap]⟩⟩
    · exact h2 ⟨f, .inr h3⟩

theorem con_card (hL : L.Fit) (σ : Fin n → Bool) : (con L.gl σ).ncard = L.gl.ncard := by
  symm
  refine Set.ncard_congr (fun x hx => s((x, !σ x), (⟨x + 1, hL.next x hx⟩, σ ⟨x + 1, hL.next x hx⟩))) (fun x hx => ⟨x, hx, _, rfl, rfl⟩) ?_ ?_
  · intro x y hx hy h
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact (Prod.mk.inj h1).1
    · have h3 := congrArg Fin.val (Prod.mk.inj h1).1; have h4 := congrArg Fin.val (Prod.mk.inj h2).1
      simp only at h3 h4; omega
  · rintro l ⟨x, hx, y, hy, rfl⟩
    obtain rfl : y = ⟨x + 1, hL.next x hx⟩ := Fin.ext hy
    exact ⟨x, hx, rfl⟩

theorem disj (σ : Fin n → Bool) : Disjoint (con L.gl σ) L.F := by
  rw [Set.disjoint_left]
  rintro l ⟨x, hx, y, hy, rfl⟩ ⟨a, -, hb, h⟩
  rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨-, h1⟩
  · obtain rfl := (Prod.mk.inj h1).1; exact hb (.inl hx)
  · obtain rfl := (Prod.mk.inj h1).1; exact hb (.inr ⟨x, hx, hy⟩)

/-- the operation that an end at a cut of the first half belongs to -/
def endOwn (L : Lay d N) (e : End (Fin n)) : ℕ :=
  if e.2 then L.own e.1 else L.own (d.pos.symm ⟨(d.pos e.1 : ℕ) - 1, by omega⟩)

theorem endOwn_spec {σ : Fin n → Bool} {i : Fin N} {rows : List (Row (Fin n))} (h : L.Todo σ i rows) {v : Visit (Fin n)}
    (hv : v ∈ rows.flatten) : L.endOwn v.1 = i ∧ L.endOwn v.2 = i := by
  obtain ⟨a, h1, h2, h3⟩ := h.cut_mem hv
  have e1 : L.endOwn (a, true) = i := by simp [endOwn, h2]
  have e2 : L.endOwn (d.nx a, false) = i := by
    have h4 := d.pos_nx (L.kept a h1)
    have h5 : d.pos.symm ⟨(d.pos (d.nx a) : ℕ) - 1, by omega⟩ = a := by
      rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp only; omega)
    simp only [endOwn, Bool.false_eq_true, ite_false, h5, h2]
  rcases Sym2.eq_iff.1 h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rw [h4, h5]
  · exact ⟨e1, e2⟩
  · exact ⟨e2, e1⟩

open Classical in
/-- **Both halves.** `lab` divides the contacts of the second half into groups of at most `B'` letters. -/
theorem win_bound (hBat : Batching) : ∃ c : ℚ, 0 ≤ c ∧ ∀ (B B' K : ℕ) (ε : ℚ), 0 < K → 0 < ε → ∃ n₀ : ℕ, ∀ (n N Lo : ℕ)
    (d : Line (Fin n) n K) (L : Lay d N) (hL : L.Fit) (lab : Fin n → Fin n), n₀ ≤ n → N ≤ n → L.Poss →
    (∀ i, (Finset.univ.filter fun a => L.Bl a ∧ L.own a = i).card ≤ B) →
    (∀ i τ, (L.target hL).tg i = some τ → lab τ.owner = lab i) →
    (∀ i j : Fin n, (L.target hL).Facing i j → lab ((L.target hL).mid i) = lab i) →
    (∀ a, (Finset.univ.filter fun i => lab i = a).card ≤ B') →
    (links (lineStack d.pos fun _ => false) \ d.G).ncard ≤ Lo →
    (∀ τ, (links (lineStack (Equiv.refl (Fin n)) τ) \ L.GQ τ).ncard ≤ Lo) →
    ∃ (m : ℕ) (τ : Fin n → Bool), SReach m (lineStack d.pos fun _ => false) (lineStack (Equiv.refl (Fin n)) τ) ∧
      (m : ℚ) ≤ 2 * n - L.gl.ncard - L.F.ncard + c * (Lo + 1) + ε * n := by
  obtain ⟨c, hc, hJ⟩ := joining_windows hBat
  refine ⟨c, hc, fun B B' K ε hK hε => ?_⟩
  obtain ⟨D₂, hD₂⟩ := exists_second K B' hK
  set B₁ := max B (2 * B')
  set D₁ := max (B₁ * K * (1 + B₁) * K) D₂
  obtain ⟨n₀, hn₀⟩ := hJ B₁ D₁ ε hε
  refine ⟨n₀, fun n N Lo d L hL lab hn hNn hP hB h1 h2 h3 hl1 hl2 => ?_⟩
  obtain ⟨ch, opsQ, hQ⟩ := hD₂ n N d L hL lab h1 h2 h3
  obtain ⟨σ₀, h0⟩ := L.exists_sg
  have hB₁ : ∀ i, (Finset.univ.filter fun a => L.Bl a ∧ L.own a = i).card ≤ B₁ := fun i => (hB i).trans (le_max_left _ _)
  let sgn : End (Fin n) → Bool := fun e => decide (∃ r ∈ opsQ.flatten, ∃ v, r.getLast? = some v ∧ v.2 = e)
  let U : Finset (End (Fin n)) := Finset.univ.filter fun e => (∃ f, s(e, f) ∈ d.G) ∧ (∃ f, s(e, f) ∈ L.GQ (L.tau σ₀ ch)) ∧
    ¬ ∃ f, s(e, f) ∈ con L.gl σ₀ ∪ L.F
  let Cf : ℕ → ℕ → Prop := fun i j => ∃ (hi : i < N) (hj : j < N), L.Conf ⟨i, hi⟩ ⟨j, hj⟩
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hdeg : ∀ i, ∀ S : Finset ℕ, (∀ j ∈ S, j < N ∧ Cf i j) → S.card ≤ D₁ := by
    intro i S hS
    by_cases hi : i < N
    · let S' := Finset.univ.filter fun j : Fin N => (j : ℕ) ∈ S
      have h4 : S ⊆ S'.image fun j : Fin N => (j : ℕ) := fun j hj =>
        Finset.mem_image.2 ⟨⟨j, (hS j hj).1⟩, by simp [S', hj], rfl⟩
      refine (Finset.card_le_card h4).trans (Finset.card_image_le.trans ((conf_degree hB₁ hK ⟨i, hi⟩ S' fun j hj => ?_).trans (le_max_left _ _)))
      have hj : (j : ℕ) ∈ S := by simpa [S'] using hj
      obtain ⟨_, _, _, h5⟩ := hS j hj
      exact h5
    · have : S = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => hi (hS j hj).2.1
      simp [this]
  have hmain : ∀ (w : ℕ → ℕ) (kept : Set ℕ), (∀ i ∈ kept, i < N) → (∀ i ∈ kept, ∀ j ∈ kept, i ≠ j → Cf i j → w i ≠ w j) →
      ∃ (Q : Stack (Fin n)) (GQ E : Links (Fin n)) (opsP opsQ : List (List (Row (Fin n)))),
        (∃ τ, Q = lineStack (Equiv.refl (Fin n)) τ ∧ E.ncard = L.gl.ncard) ∧
          WinData d.G L.F B₁ D₁ Lo N L.endOwn sgn U w kept Q GQ E opsP opsQ := by
    intro w kept hkN hkw
    obtain ⟨σ, R, hσ, hR, hW⟩ := exists_rows hP w kept
    obtain ⟨q1, q2⟩ := hQ σ hσ
    have hT := lineStack_full (Equiv.refl (Fin n)) (L.tau σ ch)
    have hM := matching_of_realizes hT (GQ_links (L := L) (L.tau σ ch))
    refine ⟨lineStack (Equiv.refl (Fin n)) (L.tau σ ch), L.GQ (L.tau σ ch), con L.gl σ, List.ofFn R, opsQ, ⟨_, rfl, con_card hL σ⟩, ?_⟩
    refine ⟨hT, GQ_links _, hl2 _, disj σ, plan hR, List.length_ofFn, ?_, q1, q2.mono (le_max_right _ _) (le_max_right _ _), ?_, ?_, ?_⟩
    · exact windowed hB₁ (fun i j hi hj hij h => hkw i hi j hj (fun e => hij (Fin.ext e)) ⟨i.2, j.2, h⟩) hσ hR hW
    · intro e
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun _ => ⟨fun h => free_congr hL h0 hσ h.1 h.2, fun h => free_congr hL hσ h0 h.1 h.2⟩
    · intro i r hr v
      have hlen : (List.ofFn R).length = N := List.length_ofFn
      have hget : (List.ofFn R)[i] = R (i.cast hlen) := by simp; rfl
      rw [hget] at hr
      exact ⟨fun h => (endOwn_spec (hR _) (List.mem_flatten.2 ⟨r, hr, List.mem_of_mem_head? h⟩)).1,
        fun h => (endOwn_spec (hR _) (List.mem_flatten.2 ⟨r, hr, List.mem_of_getLast? h⟩)).2⟩
    · intro r hr v
      have hcut : ∀ {r v}, r ∈ opsQ.flatten → v ∈ r → cut v ∈ L.GQ (L.tau σ ch) := fun {r v} hr hv =>
        ((q1.all _).2 ⟨v, List.mem_flatten.2 ⟨r, hr, hv⟩, rfl⟩).1
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [sgn, decide_eq_false_iff_not]
        rintro ⟨r', hr', v', h4, h5⟩
        have hv := List.mem_of_mem_head? h
        have hv' := List.mem_of_getLast? h4
        have g1 := hcut hr hv
        have g2 := hcut hr' hv'
        have g3 : cut v' = cut v := by
          have g4 : s(v.1, v'.1) ∈ L.GQ (L.tau σ ch) := by rw [← h5, Sym2.eq_swap]; exact g2
          have := hM.1 _ _ _ g1 g4
          rw [cut, cut, h5, ← this, Sym2.eq_swap]
        have g5 : v' = v := List.inj_on_of_nodup_map q1.once (List.mem_flatten.2 ⟨r', hr', hv'⟩) (List.mem_flatten.2 ⟨r, hr, hv⟩) g3
        rw [g5] at h5
        rw [cut, h5] at g1
        exact hM.2 _ g1
      · simp only [sgn, decide_eq_true_eq]
        exact ⟨r, hr, v, h, rfl⟩
  obtain ⟨m, Q, E, ⟨τ, rfl, hE⟩, hr, hm⟩ := hn₀ (Fin n) (by rw [hcard]; exact hn) (lineStack d.pos fun _ => false) d.G L.F N Lo Cf
    L.endOwn sgn U (fun Q E => ∃ τ, Q = lineStack (Equiv.refl (Fin n)) τ ∧ E.ncard = L.gl.ncard)
    (lineStack_full _ _) line_real hl1 (fun i j ⟨hi, hj, h⟩ => ⟨hj, hi, h.symm⟩) hdeg (by rw [hcard]; exact hNn) hmain
  refine ⟨m, τ, hr, ?_⟩
  rw [hE, hcard] at hm; exact hm

end Lay
end Pancake.FT.Adapt
