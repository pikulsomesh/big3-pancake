import Tutte.Connectivity

/-! Degree 3, no directed 2-cycles, no two points with the same successors or the same predecessors:
a set `N` with at least two points, and at least two points far away, has at least four points in its
boundary. (A special case of a theorem of Hamidoune, Lladó and López on vosperian digraphs, with
its own proof.) -/

set_option linter.unusedVariables false

namespace Tutte

open Finset
open Classical

variable {V : Type*} [Fintype V] {G : Type*} [Group G] [MulAction G V] {E : V → V → Prop}

namespace ArcTr

lemma outs (H : ArcTr G E 3) {x y : V} (h : E x y) :
    ∃ p q, p ≠ y ∧ q ≠ y ∧ p ≠ q ∧ E x p ∧ E x q ∧ ∀ w, E x w → w = y ∨ w = p ∨ w = q := by
  have hy : y ∈ univ.filter fun y => E x y := mem_filter.2 ⟨mem_univ _, h⟩
  have h2 : ((univ.filter fun y => E x y).erase y).card = 2 := by rw [card_erase_of_mem hy, H.out]
  obtain ⟨p, q, hpq, he⟩ := card_eq_two.1 h2
  have hm : ∀ w, (w ≠ y ∧ E x w) ↔ w = p ∨ w = q := fun w => by
    have : w ∈ (univ.filter fun y => E x y).erase y ↔ w ∈ ({p, q} : Finset V) := by rw [he]
    simpa using this
  have h3 := (hm p).2 (Or.inl rfl)
  have h4 := (hm q).2 (Or.inr rfl)
  exact ⟨p, q, h3.1, h4.1, hpq, h3.2, h4.2, fun w hw => or_iff_not_imp_left.2 fun h => (hm w).1 ⟨h, hw⟩⟩

lemma in4 (H : ArcTr G E 3) {v a b c d : V} (ha : E a v) (hb : E b v) (hc : E c v) (hd : E d v)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) : False := by
  have : ({a, b, c, d} : Finset V) ⊆ univ.filter fun y => E y v := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [ha, hb, hc, hd]
  have := card_le_card this
  rw [H.inn] at this
  simp [card_insert_of_notMem, h1, h2, h3, h4, h5, h6] at this

/-- the local picture at an arc: the successors of `u` form a directed triangle -/
def Pat (E : V → V → Prop) (u v : V) : Prop :=
  ∃ s t, E u s ∧ E u t ∧ E v s ∧ E s t ∧ E t v ∧ ∀ w, E u w → w = v ∨ w = s ∨ w = t

set_option maxHeartbeats 1600000 in
/-- the main case: inside `A` every point has at most one successor -/
lemma thin (H : ArcTr G E 3) (h2 : ∀ x y, E x y → ¬ E y x) (tw : ∀ x y, (∀ z, E x z ↔ E y z) → x = y)
    {A : Finset V} (hb : (bdry E A).card = 3) (hA : 2 ≤ A.card) (hfar : A.card ≤ (far E A).card)
    (hthin : ∀ v ∈ A, ∀ y ∈ A, ∀ y' ∈ A, E v y → E v y' → y = y') : False := by
  have toB : ∀ {x y}, x ∈ A → E x y → y ∉ A → y ∈ bdry E A := fun hx h hy => mem_bdry.2 ⟨hy, _, hx, h⟩
  have ne2 : ∀ {x y}, E x y → x ≠ y := fun h h' => H.irr _ (h' ▸ h)
  -- a point without a successor in `A` has the whole boundary as successors
  have full : ∀ x ∈ A, (∀ y ∈ A, ¬ E x y) → ∀ y, E x y ↔ y ∈ bdry E A := by
    intro x hx h
    have hs : (univ.filter fun y => E x y) = bdry E A :=
      eq_of_subset_of_card_le (fun y hy => toB hx (mem_filter.1 hy).2 fun h' => h y h' (mem_filter.1 hy).2)
        (by rw [hb, H.out])
    intro y; rw [← hs]; simp
  -- every point of `A` with a predecessor in `A` has a successor in `A`
  have next : ∀ x ∈ A, ∀ y ∈ A, E x y → ∃ r ∈ A, E y r := by
    intro x hx y hy hxy
    by_contra h
    push Not at h
    have hf := full y hy h
    obtain ⟨p, q, hp, hq, hpq, hxp, hxq, -⟩ := H.outs hxy
    have key : ∀ w, E x w → w ≠ y → E y w := fun w hw hne =>
      (hf w).2 (toB hx hw fun h' => hne (hthin x hx _ h' _ hy hw hxy))
    obtain ⟨g, g1, g2⟩ := H.tr x y x p hxy hxp
    have h3 : E p y := by
      have h4 : E x (g⁻¹ • y) := by
        have := H.inv g⁻¹ _ _ hxy
        rwa [show g⁻¹ • x = x by rw [inv_smul_eq_iff, g1]] at this
      have h5 := H.inv g _ _ (key _ h4 fun h' => hp (by rw [← g2]; exact (inv_smul_eq_iff.1 h').symm))
      rwa [g2, smul_inv_smul] at h5
    exact h2 _ _ h3 (key p hxp hp)
  -- there is an arc in `A`
  obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ A, ∃ y ∈ A, E x y := by
    by_contra h
    push Not at h
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (show 1 < A.card by omega)
    exact huv (tw u v fun z => (full u hu (h u hu) z).trans (full v hv (h v hv) z).symm)
  obtain ⟨r, hr, hyr⟩ := next x hx y hy hxy
  -- names: `x → y, p, p₀`, `y → r, p, q`, boundary `p, p₀, q`
  obtain ⟨p, p₀, q, hpp, hpq, hp0q, hxp, hxp0, hyp, hyq, hxo, hyo, bp, bp0, bq⟩ : ∃ p p₀ q, p ≠ p₀ ∧ p ≠ q ∧ p₀ ≠ q ∧
      E x p ∧ E x p₀ ∧ E y p ∧ E y q ∧ (∀ w, E x w → w = y ∨ w = p ∨ w = p₀) ∧ (∀ w, E y w → w = r ∨ w = p ∨ w = q) ∧
      p ∉ A ∧ p₀ ∉ A ∧ q ∉ A := by
    obtain ⟨p, p', hp, hp', hpp, hxp, hxp', hxo⟩ := H.outs hxy
    obtain ⟨q, q', hq, hq', hqq, hyq, hyq', hyo⟩ := H.outs hyr
    have np : p ∉ A := fun h => hp (hthin x hx _ h _ hy hxp hxy)
    have np' : p' ∉ A := fun h => hp' (hthin x hx _ h _ hy hxp' hxy)
    have nq : q ∉ A := fun h => hq (hthin y hy _ h _ hr hyq hyr)
    have nq' : q' ∉ A := fun h => hq' (hthin y hy _ h _ hr hyq' hyr)
    by_cases c1 : p = q
    · subst c1
      by_cases c2 : p' = q'
      · subst c2
        exfalso
        obtain ⟨g, g1, g2⟩ := H.tr x y x p hxy hxp
        have key : ∀ w, E x w → w ≠ y → E y w := fun w hw hne => by
          rcases hxo w hw with rfl | rfl | rfl
          exacts [absurd rfl hne, hyq, hyq']
        have h4 : E x (g⁻¹ • y) := by
          have := H.inv g⁻¹ _ _ hxy
          rwa [show g⁻¹ • x = x by rw [inv_smul_eq_iff, g1]] at this
        have h5 := H.inv g _ _ (key _ h4 fun h' => hp (by rw [← g2]; exact (inv_smul_eq_iff.1 h').symm))
        rw [g2, smul_inv_smul] at h5
        exact h2 _ _ h5 hyq
      · exact ⟨p, p', q', hpp, hqq, c2, hxp, hxp', hyq, hyq', hxo, hyo, np, np', nq'⟩
    by_cases c2 : p = q'
    · subst c2
      by_cases c3 : p' = q
      · subst c3
        exfalso
        obtain ⟨g, g1, g2⟩ := H.tr x y x p hxy hxp
        have key : ∀ w, E x w → w ≠ y → E y w := fun w hw hne => by
          rcases hxo w hw with rfl | rfl | rfl
          exacts [absurd rfl hne, hyq', hyq]
        have h4 : E x (g⁻¹ • y) := by
          have := H.inv g⁻¹ _ _ hxy
          rwa [show g⁻¹ • x = x by rw [inv_smul_eq_iff, g1]] at this
        have h5 := H.inv g _ _ (key _ h4 fun h' => hp (by rw [← g2]; exact (inv_smul_eq_iff.1 h').symm))
        rw [g2, smul_inv_smul] at h5
        exact h2 _ _ h5 hyq'
      · exact ⟨p, p', q, hpp, c1, c3, hxp, hxp', hyq', hyq, hxo, fun w hw => (hyo w hw).imp id Or.symm, np, np', nq⟩
    -- now `p` is not a successor of `y`, and the boundary has three points
    have hsub : ({p, p', q, q'} : Finset V) ⊆ bdry E A := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      exacts [toB hx hxp np, toB hx hxp' np', toB hy hyq nq, toB hy hyq' nq']
    by_cases c3 : p' = q
    · subst c3
      exact ⟨p', p, q', hpp.symm, hqq, c2, hxp', hxp, hyq, hyq', fun w hw => (hxo w hw).imp id Or.symm, hyo, np', np, nq'⟩
    by_cases c4 : p' = q'
    · subst c4
      exact ⟨p', p, q, hpp.symm, c3, c1, hxp', hxp, hyq', hyq, fun w hw => (hxo w hw).imp id Or.symm,
        fun w hw => (hyo w hw).imp id Or.symm, np', np, nq⟩
    exfalso
    have := card_le_card hsub
    rw [hb] at this
    simp [card_insert_of_notMem, hpp, c1, c2, c3, c4, hqq] at this
  have xy := ne2 hxy
  have yr := ne2 hyr
  have xr : x ≠ r := fun h => h2 _ _ hxy (h ▸ hyr)
  have nA : ∀ {u v : V}, u ∈ A → v ∉ A → u ≠ v := fun h h' e => h' (e ▸ h)
  have hyp0 : ¬ E y p₀ := fun h => by
    rcases hyo _ h with h | h | h
    exacts [nA hr bp0 h.symm, hpp h.symm, hp0q h]
  -- transport the picture at `x → y`
  have W : ∀ u v, E u v → ∃ s t, E u s ∧ E u t ∧ E v s ∧ ¬ E v t ∧ ∀ w, E u w → w = v ∨ w = s ∨ w = t := by
    intro u v huv
    obtain ⟨g, rfl, rfl⟩ := H.tr x y u v hxy huv
    refine ⟨g • p, g • p₀, H.inv g _ _ hxp, H.inv g _ _ hxp0, H.inv g _ _ hyp, fun h => hyp0 ?_, fun w hw => ?_⟩
    · have := H.inv g⁻¹ _ _ h; rwa [inv_smul_smul, inv_smul_smul] at this
    · have := H.inv g⁻¹ _ _ hw
      rw [inv_smul_smul] at this
      rcases hxo _ this with h | h | h
      · exact Or.inl (by rw [← h, smul_inv_smul])
      · exact Or.inr (Or.inl (by rw [← h, smul_inv_smul]))
      · exact Or.inr (Or.inr (by rw [← h, smul_inv_smul]))
  have hpp0 : E p p₀ := by
    obtain ⟨s, t, h3, h4, h5, -⟩ := W x p hxp
    rcases hxo s h3 with rfl | rfl | rfl
    exacts [absurd hyp (h2 _ _ h5), absurd h5 (H.irr _), h5]
  have hp0y : E p₀ y := by
    obtain ⟨s, t, h3, h4, h5, -⟩ := W x p₀ hxp0
    rcases hxo s h3 with rfl | rfl | rfl
    exacts [h5, absurd hpp0 (h2 _ _ h5), absurd h5 (H.irr _)]
  have P : ∀ u v, E u v → Pat E u v := by
    intro u v huv
    obtain ⟨g, rfl, rfl⟩ := H.tr x y u v hxy huv
    refine ⟨g • p, g • p₀, H.inv g _ _ hxp, H.inv g _ _ hxp0, H.inv g _ _ hyp, H.inv g _ _ hpp0, H.inv g _ _ hp0y, fun w hw => ?_⟩
    have := H.inv g⁻¹ _ _ hw
    rw [inv_smul_smul] at this
    rcases hxo _ this with h | h | h
    · exact Or.inl (by rw [← h, smul_inv_smul])
    · exact Or.inr (Or.inl (by rw [← h, smul_inv_smul]))
    · exact Or.inr (Or.inr (by rw [← h, smul_inv_smul]))
  -- the successors of `u` when two are known
  have P2 : ∀ {u v w}, E u v → E u w → E v w → ∃ t, E u t ∧ E w t ∧ E t v ∧ ∀ z, E u z → z = v ∨ z = w ∨ z = t := by
    intro u v w huv huw hvw
    obtain ⟨s, t, h3, h4, h5, h6, h7, h8⟩ := P u v huv
    rcases h8 w huw with rfl | rfl | rfl
    · exact absurd hvw (H.irr _)
    · exact ⟨t, h4, h6, h7, h8⟩
    · exact absurd hvw (h2 _ _ h7)
  obtain ⟨z, hz, hrz⟩ := next y hy r hr hyr
  have rz := ne2 hrz
  have yz : y ≠ z := fun h => h2 _ _ hyr (h ▸ hrz)
  -- the triangle `r, p, q`
  obtain ⟨s, t, h3, h4, h5, h6, h7, h8⟩ := P y r hyr
  have nqA := nA hr bq
  have hst : (s = p ∧ t = q) ∨ (s = q ∧ t = p) := by
    rcases hyo s h3 with rfl | rfl | rfl
    · exact absurd h5 (H.irr _)
    · rcases hyo t h4 with rfl | rfl | rfl
      · exact absurd h7 (H.irr _)
      · exact absurd h6 (H.irr _)
      · exact Or.inl ⟨rfl, rfl⟩
    · rcases hyo t h4 with rfl | rfl | rfl
      · exact absurd h7 (H.irr _)
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd h6 (H.irr _)
  -- the successors of `r` are `z` and two points of the boundary
  have hrout : ∀ e f, ¬ E r e → bdry E A = {p, p₀, q} → ({e, f} : Finset V) ⊆ {p, p₀, q} → e ≠ f → E r f := by
    intro e f he hB hef hne
    obtain ⟨u, v, hu, hv, huv, hru, hrv, hro⟩ := H.outs hrz
    have nu : u ∉ A := fun h => hu (hthin r hr _ h _ hz hru hrz)
    have nv : v ∉ A := fun h => hv (hthin r hr _ h _ hz hrv hrz)
    by_contra hf
    have h9 : ({u, v} : Finset V) ⊆ (bdry E A \ {e, f}) := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rw [mem_sdiff]
      simp only [mem_insert, mem_singleton, not_or]
      rcases hw with rfl | rfl
      · exact ⟨toB hr hru nu, fun h => he (h ▸ hru), fun h => hf (h ▸ hru)⟩
      · exact ⟨toB hr hrv nv, fun h => he (h ▸ hrv), fun h => hf (h ▸ hrv)⟩
    have h10 := card_le_card h9
    rw [card_sdiff_of_subset (hB ▸ hef), hb, card_pair huv, card_pair hne] at h10
    omega
  have hB : bdry E A = {p, p₀, q} := by
    refine (eq_of_subset_of_card_le (fun w hw => ?_) ?_).symm
    · simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      exacts [toB hx hxp bp, toB hx hxp0 bp0, toB hy hyq bq]
    · rw [hb]; simp [card_insert_of_notMem, hpp, hpq, hp0q]
  rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- `r → p → q → r`
    have hrp0 : E r p₀ := hrout t p₀ (h2 _ _ h7) hB (by intro w; simp; tauto) hp0q.symm
    obtain ⟨u, h9, h10, h11, h12⟩ := P2 h5 hrp0 hpp0
    have : u = z := by
      rcases h12 z hrz with h | h | h
      exacts [absurd h.symm (nA hz bp).symm, absurd h.symm (nA hz bp0).symm, h.symm]
    subst this
    by_cases c : x = u
    · subst c; exact h2 _ _ h10 hxp0
    · exact H.in4 hxp hyp h5 h11 xy xr c yr yz rz
  · -- `r → q → p → r`
    have hrp0 : E r p₀ := hrout t p₀ (h2 _ _ h7) hB (by intro w; simp; tauto) hpp
    by_cases c : x = z
    · subst c
      -- the seven points
      have hp0q' : E p₀ s := by
        obtain ⟨u, v, a1, a2, a3, a4, a5, a6⟩ := P r x hrz
        have : u = p₀ := by
          rcases hxo u a3 with h | h | h
          · subst h; exact absurd a1 (h2 _ _ hyr)
          · subst h; exact absurd a1 (h2 _ _ h7)
          · exact h
        subst this
        rcases a6 s h5 with h | h | h
        exacts [absurd h.symm (nA hx bq), absurd h.symm hp0q, h ▸ a4]
      have hqx : E s x := by
        obtain ⟨u, a1, a2, a3, a4⟩ := P2 hrp0 h5 hp0q'
        rcases a4 x hrz with h | h | h
        exacts [absurd h (nA hx bp0), absurd h (nA hx bq), h ▸ a2]
      obtain ⟨w, w1, w2, w3, w4⟩ := P2 h7 hpp0 hrp0
      have o0 : ∀ z, E p₀ z → z = y ∨ z = s ∨ z = w := by
        obtain ⟨u, a1, a2, a3, a4⟩ := P2 hp0y hp0q' hyq
        rcases a4 w w2 with rfl | rfl | rfl
        · exact absurd w1 (h2 _ _ hyp)
        · exact absurd w1 (h2 _ _ h6)
        · exact a4
      have qw : E s w ∧ E w y := by
        obtain ⟨u, a1, a2, a3, a4⟩ := P2 hp0y hp0q' hyq
        rcases a4 w w2 with rfl | rfl | rfl
        · exact absurd w1 (h2 _ _ hyp)
        · exact absurd w1 (h2 _ _ h6)
        · exact ⟨a2, a3⟩
      obtain ⟨u, a1, a2, a3, a4⟩ := P2 hqx h6 hxp
      have wx : w = u := by
        rcases a4 w qw.1 with rfl | rfl | rfl
        · exact absurd w2 (h2 _ _ hxp0)
        · exact absurd w1 (H.irr _)
        · rfl
      subst wx
      -- all successors of the seven points are among them
      have hw3 : ∀ z, E w z → z = r ∨ z = y ∨ z = x := by
        obtain ⟨i, j, b1, b2, b3, b4, b5, b6⟩ := H.outs w3
        intro z hz
        have c1 := b6 y qw.2
        have c2 := b6 x a3
        have c3 := b6 z hz
        rcases c1 with c1 | c1 | c1
        · exact absurd c1 yr
        · rcases c2 with c2 | c2 | c2
          · exact absurd c2 xr
          · exact absurd (c2.trans c1.symm) xy
          · subst c1; subst c2; exact c3
        · rcases c2 with c2 | c2 | c2
          · exact absurd c2 xr
          · subst c1; subst c2; tauto
          · exact absurd (c2.trans c1.symm) xy
      have hro : ∀ z, E r z → z = x ∨ z = p₀ ∨ z = s := by
        obtain ⟨u, e1, e2, e3, e4⟩ := P2 hrz hrp0 hxp0
        intro z hz
        rcases e4 s h5 with h | h | h
        · exact absurd h.symm (nA hx bq)
        · exact absurd h.symm hp0q
        · rw [h]; exact e4 z hz
      let N : Finset V := {x, y, r, t, p₀, s, w}
      have hN : bdry E N = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro z hz
        obtain ⟨hz1, u, hu, huz⟩ := mem_bdry.1 hz
        apply hz1
        simp only [N, mem_insert, mem_singleton] at hu ⊢
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases hxo z huz with h | h | h <;> simp [h]
        · rcases hyo z huz with h | h | h <;> simp [h]
        · rcases hro z huz with h | h | h <;> simp [h]
        · rcases w4 z huz with h | h | h <;> simp [h]
        · rcases o0 z huz with h | h | h <;> simp [h]
        · rcases a4 z huz with h | h | h <;> simp [h]
        · rcases hw3 z huz with h | h | h <;> simp [h]
      have hU : N = univ := by
        by_contra h
        have := H.conn N ⟨x, by simp [N]⟩ h
        rw [hN] at this; exact not_nonempty_empty this
      have k1 : N.card ≤ 7 := (card_insert_le _ _).trans (Nat.succ_le_succ card_le_six)
      have k2 := card_split E A
      have k3 : 3 ≤ A.card := by
        have : ({x, y, r} : Finset V) ⊆ A := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have := card_le_card this
        rwa [card_eq_three.2 ⟨x, y, r, xy, xr, yr, rfl⟩] at this
      rw [hU, card_univ] at k1
      omega
    · -- a fourth point `z`
      obtain ⟨u, v, a1, a2, a3, a4, a5, a6⟩ := P r z hrz
      have e1 := a6 p₀ hrp0
      have e2 := a6 s h5
      have e1' : p₀ = u ∨ p₀ = v := e1.resolve_left (nA hz bp0).symm
      have e2' : s = u ∨ s = v := e2.resolve_left (nA hz bq).symm
      rcases e1' with rfl | rfl
      · exact H.in4 hxp0 hrp0 a3 hpp0 xr c (nA hx bp) rz (nA hr bp) (nA hz bp)
      · rcases e2' with rfl | rfl
        · exact H.in4 hxp0 hrp0 a4 hpp0 xr (nA hx bq) (nA hx bp) (nA hr bq) (nA hr bp) hpq.symm
        · exact hp0q rfl

/-- a smallest set -/
lemma atom (H : ArcTr G E 3) (h2 : ∀ x y, E x y → ¬ E y x) (tw : ∀ x y, (∀ z, E x z ↔ E y z) → x = y)
    {A : Finset V} (hA : Fr E 2 A) (hb : (bdry E A).card = 3) (hfar : A.card ≤ (far E A).card)
    (hmin : ∀ N, Fr E 2 N → (bdry E N).card ≤ 3 → A.card ≤ N.card) : False := by
  have tr := H.translate (by norm_num) hA hb hmin hfar fun N hN =>
    H.connectivity N (card_pos.1 (by have := hN.1; omega)) (card_pos.1 (by have := hN.2; omega))
  have two : ∀ g : G, ∀ u v, u ≠ v → u ∈ A → v ∈ A → g⁻¹ • u ∈ A → g⁻¹ • v ∈ A → ∀ w ∈ A, g • w ∈ A := by
    intro g u v huv hu hv hu' hv' w hw
    have : (A.image fun x => g • x) = A := tr g (by
      refine (card_pair huv).ge.trans (card_le_card fun x hx => ?_)
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_inter.2 ⟨hu, mem_image.2 ⟨_, hu', smul_inv_smul _ _⟩⟩
      · exact mem_inter.2 ⟨hv, mem_image.2 ⟨_, hv', smul_inv_smul _ _⟩⟩)
    rw [← this]; exact mem_image_of_mem _ hw
  by_cases hthin : ∀ v ∈ A, ∀ y ∈ A, ∀ y' ∈ A, E v y → E v y' → y = y'
  · exact H.thin h2 tw hb hA.1 hfar hthin
  push Not at hthin
  obtain ⟨v, hv, y, hy, y', hy', hvy, hvy', hne⟩ := hthin
  have ne2 : ∀ {x y}, E x y → x ≠ y := fun h h' => H.irr _ (h' ▸ h)
  -- all successors of `v` are in `A`
  have L1 : ∀ w, E v w → w ∈ A := by
    intro w hw
    by_contra hwA
    obtain ⟨g, g1, g2⟩ := H.tr v y v w hvy hw
    have g1' : g⁻¹ • v = v := by rw [inv_smul_eq_iff, g1]
    obtain ⟨p, q, hp, hq, hpq, hvp, hvq, ho⟩ := H.outs hw
    -- `p, q` are `y, y'`, both in `A`; one of them is the image of `y'`
    have hin : ∀ u, E v u → u ≠ w → u ∈ A := by
      intro u hu huw
      have hy1 := (ho y hvy).resolve_left fun h => hwA (h ▸ hy)
      have hy2 := (ho y' hvy').resolve_left fun h => hwA (h ▸ hy')
      have hu1 := (ho u hu).resolve_left huw
      rcases hy1 with rfl | rfl <;> rcases hy2 with rfl | rfl <;> rcases hu1 with rfl | rfl <;>
        first | assumption | exact absurd rfl hne
    have h5 : E v (g • y') := by have := H.inv g _ _ hvy'; rwa [g1] at this
    have h6 : g • y' ≠ w := fun h => hne (MulAction.injective g (g2.trans h.symm))
    have := two g v (g • y') (ne2 h5) hv (hin _ h5 h6) (by rwa [g1']) (by rwa [inv_smul_smul]) y hy
    rw [g2] at this; exact hwA this
  have L2 : ∀ u ∈ A, ∀ x ∈ A, E u x → ∀ w, E u w → w ∈ A := by
    intro u hu x hx hux w hw
    obtain ⟨g, g1, g2⟩ := H.tr v y u x hvy hux
    have h3 := two g u x (ne2 hux) hu hx (by rwa [← g1, inv_smul_smul]) (by rwa [← g2, inv_smul_smul])
    have h4 := H.inv g⁻¹ _ _ hw
    rw [← g1, inv_smul_smul] at h4
    have := h3 _ (L1 _ h4)
    rwa [smul_inv_smul] at this
  -- at most one point has successors outside
  have full : ∀ x ∈ A, (∀ y ∈ A, ¬ E x y) → ∀ y, E x y ↔ y ∈ bdry E A := by
    intro x hx h
    have hs : (univ.filter fun y => E x y) = bdry E A :=
      eq_of_subset_of_card_le (fun y hy => mem_bdry.2 ⟨fun h' => h y h' (mem_filter.1 hy).2, x, hx, (mem_filter.1 hy).2⟩)
        (by rw [hb, H.out])
    intro y; rw [← hs]; simp
  obtain ⟨b, hbb⟩ := card_pos.1 (by rw [hb]; norm_num : 0 < (bdry E A).card)
  obtain ⟨hb1, z, hz, hzb⟩ := mem_bdry.1 hbb
  have hz0 : ∀ y ∈ A, ¬ E z y := fun y hy h => hb1 (L2 z hz y hy h b hzb)
  have hsub : bdry E (A.erase z) ⊆ {z} := by
    intro w hw
    obtain ⟨h3, u, hu, huw⟩ := mem_bdry.1 hw
    obtain ⟨huz, huA⟩ := mem_erase.1 hu
    rw [mem_singleton]
    by_contra hwz
    have hwA : w ∉ A := fun h => h3 (mem_erase.2 ⟨hwz, h⟩)
    have hu0 : ∀ y ∈ A, ¬ E u y := fun y hy h => hwA (L2 u huA y hy h w huw)
    exact huz (tw u z fun t => (full u huA hu0 t).trans (full z hz hz0 t).symm)
  have h5 := H.connectivity (A.erase z) (card_pos.1 (by rw [card_erase_of_mem hz]; have := hA.1; omega)) (by
    obtain ⟨w, hw⟩ := card_pos.1 (show 0 < (far E A).card by have := hA.2; omega)
    rw [mem_far] at hw
    exact ⟨w, mem_far.2 ⟨fun h => hw.1 (mem_of_mem_erase h), fun x hx => hw.2 x (mem_of_mem_erase hx)⟩⟩)
  have := h5.trans (card_le_card hsub)
  rw [card_singleton] at this
  omega

/-- **Boundaries of size 3**: only single points have them, on one side or the other. -/
theorem vosperian (H : ArcTr G E 3) (h2 : ∀ x y, E x y → ¬ E y x) (tw : ∀ x y, (∀ z, E x z ↔ E y z) → x = y)
    (tw' : ∀ x y, (∀ z, E z x ↔ E z y) → x = y) (N : Finset V) (h3 : 2 ≤ N.card) (h4 : 2 ≤ (far E N).card) :
    4 ≤ (bdry E N).card := by
  by_contra hcon
  have farrev : ∀ (F : V → V → Prop) (A : Finset V), Fr F 2 A → Fr (Tutte.rev F) 2 (far F A) := by
    intro F A hA
    refine ⟨hA.2, hA.1.trans (card_le_card (t := far (Tutte.rev F) (far F A)) fun x hx => ?_)⟩
    exact mem_far.2 ⟨fun h => (mem_far.1 h).1 hx, fun y hy (h : F x y) => (mem_far.1 hy).2 x hx h⟩
  have low : ∀ F : V → V → Prop, ArcTr G F 3 → ∀ A, Fr F 2 A → 3 ≤ (bdry F A).card := fun F HF A hA =>
    HF.connectivity A (card_pos.1 (by have := hA.1; omega)) (card_pos.1 (by have := hA.2; omega))
  obtain ⟨A, hA, hmin⟩ := exists_min_image (univ.filter fun A : Finset V => (Fr E 2 A ∧ (bdry E A).card ≤ 3) ∨
    (Fr (Tutte.rev E) 2 A ∧ (bdry (Tutte.rev E) A).card ≤ 3)) card
    ⟨N, mem_filter.2 ⟨mem_univ _, Or.inl ⟨⟨h3, h4⟩, by omega⟩⟩⟩
  rcases (mem_filter.1 hA).2 with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · refine H.atom h2 tw h5 (le_antisymm h6 (low E H A h5)) ?_ fun N hN h => hmin N (mem_filter.2 ⟨mem_univ _, Or.inl ⟨hN, h⟩⟩)
    exact hmin _ (mem_filter.2 ⟨mem_univ _, Or.inr ⟨farrev E A h5, (card_le_card (bdry_far E A)).trans h6⟩⟩)
  · refine H.rev.atom (fun x y h => h2 _ _ h) tw' h5 (le_antisymm h6 (low _ H.rev A h5)) ?_ fun N hN h => hmin N (mem_filter.2 ⟨mem_univ _, Or.inr ⟨hN, h⟩⟩)
    exact hmin _ (mem_filter.2 ⟨mem_univ _, Or.inl ⟨farrev (Tutte.rev E) A h5, (card_le_card (bdry_far (Tutte.rev E) A)).trans h6⟩⟩)

end ArcTr

end Tutte
