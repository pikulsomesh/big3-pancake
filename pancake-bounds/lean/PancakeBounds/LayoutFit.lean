import PancakeBounds.LayoutData

/-!
# The two plans of a layout fit together

The input plan keeps the arrows `AR` and the glued links `GLk` and makes the links `E`; the target plan keeps `E` and `GLk` and makes
the arrows.
-/

namespace Pancake.FT
open Pancake.Rows

namespace Kind
open Pos (Wall exists_next)
variable {t K : ℕ} {pos : Pos t} {κ : Kind pos}

variable (K κ) in
open Classical in
/-- how the pancakes lie in the target -/
noncomputable def sg (ch : Fin t → Bool) (a : Lt t) : Bool :=
  if a.2 = 0 then !ch a.1 else if a.2 = 1 then decide (L K κ a.1 ∨ a.1 ∈ κ.idM) else !decide (L K κ a.1 ∨ a.1 ∈ κ.idP)

variable {ch : Fin t → Bool} {X : Finset (Fin t)}

theorem sg_x (i : Fin t) : sg K κ ch (i, 0) = !ch i := by simp [sg]
theorem sg_y {i : Fin t} (h1 : ¬ L K κ i) (h2 : i ∉ κ.idM) : sg K κ ch (i, 1) = false := by simp [sg, h1, h2]
theorem sg_y' {i : Fin t} (h : L K κ i ∨ i ∈ κ.idM) : sg K κ ch (i, 1) = true := by simpa [sg] using h
theorem sg_z {i : Fin t} (h1 : ¬ L K κ i) (h2 : i ∉ κ.idP) : sg K κ ch (i, 2) = true := by simp [sg, h1, h2]
theorem sg_z' {i : Fin t} (h : L K κ i ∨ i ∈ κ.idP) : sg K κ ch (i, 2) = false := by simpa [sg] using h

theorem tw_eq (a : Lt t) (b : Bool) : tw (sg K κ ch) (a, b) = (a, xor b (sg K κ ch a)) := rfl

theorem tw_arrow {i : Fin t} {τ : Tg t} (h : Q K κ i τ) (hR : ¬ R K κ i) (hS : ¬ Self K κ i) :
    Sym2.map (tw (sg K κ ch)) (arrow ch i τ) = s(((i, 0), true), (τ.pk, false)) := by
  have h1 : tw (sg K κ ch) (sx (i, ch i)) = ((i, 0), true) := by simp [tw_eq, sg_x, sx]
  have h2 : tw (sg K κ ch) (tslot ch τ) = (τ.pk, false) := by
    rcases τ with ⟨j, _ | _⟩ | j
    · have h3 := not_glue h hR hS
      have h0 : (j : ℕ) % K ≠ 0 := h.2.2.2.1
      have h5 : (j : ℕ) ≠ 0 := fun e => h0 (by rw [e]; exact Nat.zero_mod _)
      have h4 : ¬ L K κ ⟨j - 1, by omega⟩ := fun h4 => h3 (.inr ⟨rfl, _, by simp; omega, h4⟩)
      have h6 : (⟨j - 1, by omega⟩ : Fin t) ∉ κ.idP := h.ne_z (by simp; omega)
      simp only [tslot, sw, Tg.pk]
      rw [ite_eq_right (by simp)]
      simp only [tw_eq, sg_z h4 h6]; rfl
    · have h4 : ¬ L K κ j := fun h4 => not_glue h hR hS (.inl ⟨rfl, .inl h4⟩)
      simp [tw_eq, tslot, sw, Tg.pk, sg_y h4 h.ne_y.2]
    · simp [tw_eq, tslot, sx, Tg.pk, sg_x]
  rw [arrow, Sym2.map_mk, h1, h2]

theorem tg_none {i : Fin t} (h : L K κ i ∨ R K κ i ∨ i ∈ κ.dum) : tg K κ X i = none := by
  by_contra hc
  obtain ⟨τ, hc⟩ := Option.ne_none_iff_exists'.1 hc
  have h1 := ar_iff.1 (tg_iff.1 hc).1
  exact h.elim (fun h => h1.2.1 h.1) fun h => h.elim h1.2.2 h1.1.1

theorem twL_F : twL (sg K κ ch) ((target K κ X).F ch) = AR K κ X := by
  ext l
  constructor
  · rintro ⟨_, ⟨i, τ, h, rfl⟩, rfl⟩
    have h1 := ar_iff.1 (tg_iff.1 h).1
    exact ⟨i, τ.pk, by rw [show tg K κ X i = _ from h]; simp, h1.1.2.2.2.2, tw_arrow h1.1 h1.2.2 h1.2.1⟩
  · rintro ⟨i, b, h, hb, rfl⟩
    obtain ⟨τ, h⟩ := Option.ne_none_iff_exists'.1 h
    have h1 := ar_iff.1 (tg_iff.1 h).1
    refine ⟨_, ⟨i, τ, h, rfl⟩, ?_⟩
    rw [tw_arrow h1.1 h1.2.2 h1.2.1]
    have : τ.pk = b := pos_inj' (h1.1.2.2.2.2.trans hb.symm)
    rw [this]

theorem mem_GLk {a b : Lt t} (h : a ∈ GlD K κ) (hb : (pos b : ℕ) = pos a + 1) : s((a, true), (b, false)) ∈ GLk K κ :=
  ⟨a, b, h, hb, rfl⟩

theorem cut_true (i : Fin t) : Sym2.map (tw (sg K κ ch)) (cutL (i, true)) =
    s(((i, 1), sg K κ ch (i, 1)), ((i, 0), !sg K κ ch (i, 0))) := by simp [tw_eq, cutL, sw, sx]

theorem cut_false {i j : Fin t} (hj : (j : ℕ) = i + 1) : Sym2.map (tw (sg K κ ch)) (cutL (j, false)) =
    s(((i, 2), !sg K κ ch (i, 2)), ((j, 0), sg K κ ch (j, 0))) := by
  have : (⟨(j : ℕ) - 1, by omega⟩ : Fin t) = i := Fin.ext (by simp; omega)
  simp [tw_eq, cutL, sw, sx, this]

theorem block_eq (i : Fin t) : Sym2.map (tw (sg K κ ch)) s(((i, 1), true), ((i, 2), false)) =
    s(((i, 1), !sg K κ ch (i, 1)), ((i, 2), sg K κ ch (i, 2))) := by simp [tw_eq]

theorem twL_E (hch : ∀ i, (target K κ X).tg i = none → ch i = (target K κ X).ch₀ i) :
    twL (sg K κ ch) (target K κ X).E = (input K κ X).E ∪ GLk K κ := by
  have c1 : ∀ i, L K κ i → ch i = true := fun i h => by
    rw [hch i (tg_none (.inl h))]; simp [h]
  have c2 : ∀ i, R K κ i → ch i = false := fun i h => by
    rw [hch i (tg_none (.inr (.inl h)))]
    simp only [decide_eq_false_iff_not]
    rintro (h' | h')
    exacts [h'.not_R h, h.real h'.1]
  have c3 : ∀ i, i ∈ κ.dum → i ∉ κ.idM → ch i = true := fun i h h' => by
    rw [hch i (tg_none (.inr (.inr h)))]; simp [h, h']
  have c4 : ∀ i, i ∈ κ.dum → i ∈ κ.idM → ch i = false := fun i h h' => by
    rw [hch i (tg_none (.inr (.inr h)))]
    have : ¬ L K κ i := fun h1 => h1.real h
    simp [h', this]
  have pr : ∀ {i j : Fin t}, (j : ℕ) = i + 1 → L K κ i → i ∈ (input K κ X).pair := fun hj h => ⟨h.2.1, h.1.pure⟩
  have e1 : ∀ {i j : Fin t}, (j : ℕ) = i + 1 → L K κ i → s((((i, 1) : Lt t), true), ((i, 0), true)) ∈ (input K κ X).E :=
    fun hj h => ⟨.inl _, pr hj h, .inr ⟨_, ⟨hj, h⟩, .inl rfl⟩⟩
  have e2 : ∀ {i j : Fin t}, (j : ℕ) = i + 1 → L K κ i → s((((i, 2) : Lt t), false), ((i, 1), false)) ∈ (input K κ X).E :=
    fun hj h => ⟨.inl _, pr hj h, .inr ⟨_, ⟨hj, h⟩, .inr (.inl rfl)⟩⟩
  have e3 : ∀ {i j : Fin t}, (j : ℕ) = i + 1 → L K κ i → s((((j, 0) : Lt t), true), ((i, 2), true)) ∈ (input K κ X).E :=
    fun hj h => ⟨.inl _, pr hj h, .inr ⟨_, ⟨hj, h⟩, .inr (.inr rfl)⟩⟩
  have nM : ∀ {i}, L K κ i → i ∉ κ.idM ∧ i ∉ κ.idP := fun h => ⟨h.1.pure.2, h.1.pure.1⟩
  -- the images of the kept links
  have t1 : ∀ i, L K κ i → Sym2.map (tw (sg K κ ch)) (cutL (i, true)) = s(((i, 1), true), ((i, 0), true)) := by
    intro i h; rw [cut_true, sg_y' (.inl h), sg_x, c1 i h]; rfl
  have t2 : ∀ i j : Fin t, (j : ℕ) = i + 1 → L K κ i →
      Sym2.map (tw (sg K κ ch)) (cutL (j, false)) = s(((j, 0), true), ((i, 2), true)) := by
    intro i j hj h; rw [cut_false hj, sg_z' (.inl h), sg_x, c2 j ⟨i, hj, h⟩]; exact Sym2.eq_swap
  have t3 : ∀ i, Gl K κ i → i ∉ κ.idM →
      Sym2.map (tw (sg K κ ch)) (cutL (i, true)) = s(((i, 0), true), ((i, 1), false)) := by
    intro i h h'; rw [cut_true, sg_y (fun h1 => h1.real h.1) h', sg_x, c3 i h.1 h']; exact Sym2.eq_swap
  have t4 : ∀ i, Gl K κ i → i ∈ κ.idM →
      Sym2.map (tw (sg K κ ch)) (cutL (i, true)) = s(((i, 1), true), ((i, 0), false)) := by
    intro i h h'; rw [cut_true, sg_y' (.inr h'), sg_x, c4 i h.1 h']; rfl
  have t5 : ∀ i, L K κ i → Sym2.map (tw (sg K κ ch)) s(((i, 1), true), ((i, 2), false)) =
      s(((i, 2), false), ((i, 1), false)) := by
    intro i h; rw [block_eq, sg_y' (.inl h), sg_z' (.inl h)]; exact Sym2.eq_swap
  have t6 : ∀ i, i ∈ κ.idP → Sym2.map (tw (sg K κ ch)) s(((i, 1), true), ((i, 2), false)) =
      s(((i, 1), true), ((i, 2), false)) := by
    intro i h; rw [block_eq, sg_y (fun h1 => (nM h1).2 h) (κ.apart i h), sg_z' (.inr h)]; rfl
  have t7 : ∀ i, i ∈ κ.idM → Sym2.map (tw (sg K κ ch)) s(((i, 1), true), ((i, 2), false)) =
      s(((i, 2), true), ((i, 1), false)) := by
    intro i h
    rw [block_eq, sg_y' (.inr h), sg_z (fun h1 => (nM h1).1 h) (fun h1 => κ.apart i h1 h)]; exact Sym2.eq_swap
  have t8 : ∀ i, ¬ L K κ i → i ∉ κ.idP → i ∉ κ.idM → Sym2.map (tw (sg K κ ch)) s(((i, 1), true), ((i, 2), false)) =
      s(((i, 1), true), ((i, 2), true)) := by
    intro i h h1 h2; rw [block_eq, sg_y h h2, sg_z h h1]; rfl
  ext l
  constructor
  · rintro ⟨_, ⟨⟨i, b⟩, ⟨h1, h | h⟩ | ⟨h1, h⟩, rfl⟩ | ⟨i, h, rfl⟩, rfl⟩
    · obtain rfl : b = true := h1
      obtain ⟨j, hj, -⟩ := h.1
      rw [t1 i h]; exact .inl (e1 hj h)
    · obtain rfl : b = true := h1
      by_cases hM : i ∈ κ.idM
      · rw [t4 i h hM]
        exact .inr (mem_GLk ⟨h.2.2, .inr (.inr (.inl ⟨rfl, hM, h⟩))⟩ (κ.posDM i h.1 hM))
      · rw [t3 i h hM]
        exact .inr (mem_GLk ⟨h.2.2, .inr (.inr (.inr ⟨rfl, hM, h⟩))⟩ (κ.posD i h.1 hM))
    · obtain rfl : b = false := h1
      obtain ⟨k, hk, h2⟩ := h
      rw [t2 k i hk h2]; exact .inl (e3 hk h2)
    · replace h : ¬ Broken K κ i := h
      by_cases h2 : L K κ i
      · obtain ⟨j, hj, -⟩ := h2.1
        rw [t5 i h2]; exact .inl (e2 hj h2)
      by_cases hP : i ∈ κ.idP
      · rw [t6 i hP]; exact .inr (mem_GLk ⟨h, .inl ⟨rfl, hP⟩⟩ (κ.posP i hP))
      by_cases hM : i ∈ κ.idM
      · rw [t7 i hM]; exact .inr (mem_GLk ⟨h, .inr (.inl ⟨rfl, hM⟩)⟩ (κ.posM i hM))
      rw [t8 i h2 hP hM]
      exact .inl ⟨.inl i, ⟨h, hP, hM⟩, .inl ⟨fun j e => h2 e.2, rfl⟩⟩
  · rintro (⟨i | b, h⟩ | ⟨⟨i, k⟩, b, ⟨h0, h⟩, hb, rfl⟩)
    · obtain ⟨h0, ⟨hx, rfl⟩ | ⟨j, ⟨hj, h⟩, rfl | rfl | rfl⟩⟩ := h
      · have h2 : ¬ L K κ i := fun h2 => by
          obtain ⟨j, hj, -⟩ := h2.1
          exact hx j ⟨hj, h2⟩
        exact ⟨_, .inr ⟨i, h0.1, rfl⟩, t8 i h2 h0.2.1 h0.2.2⟩
      · exact ⟨_, .inl ⟨(i, true), .inl ⟨rfl, .inl h⟩, rfl⟩, t1 i h⟩
      · exact ⟨_, .inr ⟨i, h.2.1, rfl⟩, t5 i h⟩
      · exact ⟨_, .inl ⟨(j, false), .inr ⟨rfl, i, hj, h⟩, rfl⟩, t2 i j hj h⟩
    · exact h.elim
    · rcases h with ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h, h3⟩ | ⟨h1, h, h3⟩ <;> simp only at h1 h h0 <;> subst h1
      · obtain rfl : b = (i, 2) := pos_inj' (hb.trans (κ.posP i h).symm)
        exact ⟨_, .inr ⟨i, h0, rfl⟩, t6 i h⟩
      · obtain rfl : b = (i, 1) := pos_inj' (hb.trans (κ.posM i h).symm)
        exact ⟨_, .inr ⟨i, h0, rfl⟩, t7 i h⟩
      · obtain rfl : b = (i, 0) := pos_inj' (hb.trans (κ.posDM i h3.1 h).symm)
        exact ⟨_, .inl ⟨(i, true), .inl ⟨rfl, .inr h3⟩, rfl⟩, t4 i h3 h⟩
      · obtain rfl : b = (i, 1) := pos_inj' (hb.trans (κ.posD i h3.1 h).symm)
        exact ⟨_, .inl ⟨(i, true), .inl ⟨rfl, .inr h3⟩, rfl⟩, t3 i h3 h⟩

theorem input_F : (input K κ X).F = AR K κ X ∪ GLk K κ := by
  ext l
  constructor
  · rintro ⟨⟨i, k⟩, hk, hC, rfl⟩
    have hb := LayIn.pos_nx (d := input K κ X) hk
    replace hk : Kept K κ X (i, k) := hk
    have hS : (i, k) ∉ Sing K κ := fun h => hC (.inr (i, k)) ⟨h, rfl⟩
    have hB : ¬ Broken K κ i → i ∉ κ.idP → i ∉ κ.idM → k ≠ 1 ∧ k ≠ 2 := fun h0 h1 h2 =>
      ⟨by rintro rfl; exact hC (.inl i) ⟨⟨h0, h1, h2⟩, .inl rfl⟩, by rintro rfl; exact hC (.inl i) ⟨⟨h0, h1, h2⟩, .inr (.inl rfl)⟩⟩
    fin_cases k
    · rcases kept_zero.1 hk with (h | h | ⟨m, hm, h⟩) | h | ⟨h, h', h''⟩
      · exact .inl ⟨i, _, h, hb, rfl⟩
      · obtain ⟨j, hj, -⟩ := h.1
        exact (hC (.inl i) ⟨⟨h.2.1, h.1.pure⟩, .inr (.inr ⟨j, ⟨hj, h⟩, .inl rfl⟩)⟩).elim
      · exact (hC (.inl m) ⟨⟨h.2.1, h.1.pure⟩, .inr (.inr ⟨i, ⟨hm, h⟩, .inr rfl⟩)⟩).elim
      · refine .inr ⟨_, _, ⟨h.2.2, .inr (.inr (.inr ⟨rfl, fun hM => hS ?_, h⟩))⟩, hb, rfl⟩
        exact ⟨h.2.2, .inr (.inr (.inl ⟨rfl, hM, h⟩))⟩
      · exact (hS ⟨h', .inr (.inr (.inr ⟨rfl, h, h''⟩))⟩).elim
    · have h0 := kept_one.1 hk
      refine .inr ⟨_, _, ⟨h0, ?_⟩, hb, rfl⟩
      by_cases hP : i ∈ κ.idP
      · exact .inl ⟨rfl, hP⟩
      by_cases hM : i ∈ κ.idM
      · by_cases hG : Gl K κ i
        · exact .inr (.inr (.inl ⟨rfl, hM, hG⟩))
        · exact (hS ⟨h0, .inr (.inl ⟨rfl, hM, hG⟩)⟩).elim
      · exact ((hB h0 hP hM).1 rfl).elim
    · have h0 := kept_two.1 hk
      refine .inr ⟨_, _, ⟨h0, ?_⟩, hb, rfl⟩
      by_cases hP : i ∈ κ.idP
      · exact (hS ⟨h0, .inl ⟨rfl, hP⟩⟩).elim
      by_cases hM : i ∈ κ.idM
      · exact .inr (.inl ⟨rfl, hM⟩)
      · exact ((hB h0 hP hM).2 rfl).elim
  · rintro (⟨i, b, h, hb, rfl⟩ | ⟨⟨i, k⟩, b, ⟨h0, h⟩, hb, rfl⟩)
    · refine ⟨(i, 0), kept_zero.2 (.inl (.inl h)), ?_, by rw [LayIn.lk, LayIn.nx_eq (d := input K κ X) hb]⟩
      obtain ⟨τ, h⟩ := Option.ne_none_iff_exists'.1 h
      have h1 := ar_iff.1 (tg_iff.1 h).1
      rintro (m | c) ⟨a1, a2⟩
      · rcases a2 with a2 | a2 | ⟨j, a3, a2 | a2⟩ <;> simp at a2 <;> subst a2
        · exact h1.2.1 a3.2.1
        · exact h1.2.2 ⟨m, a3⟩
      · subst a2
        obtain ⟨-, ⟨a, -⟩ | ⟨a, -⟩ | ⟨-, -, a⟩ | ⟨-, a, -⟩⟩ := a1
        · simp at a
        · simp at a
        · exact h1.1.1 a.1
        · exact h1.2.1 a
    · refine ⟨(i, k), ?_, ?_, by rw [LayIn.lk, LayIn.nx_eq (d := input K κ X) hb]⟩
      · rcases h with ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h, h3⟩ | ⟨h1, h, h3⟩ <;> simp only at h1 h h0 <;> subst h1
        · exact (kept_one (X := X)).2 h0
        · exact (kept_two (X := X)).2 h0
        · exact (kept_one (X := X)).2 h0
        · exact (kept_zero (X := X)).2 (.inr (.inl h3))
      · rintro (m | c) ⟨a1, a2⟩
        · rcases h with ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h, h3⟩ | ⟨h1, h, h3⟩ <;> simp only at h1 h h0 <;> subst h1 <;>
            rcases a2 with a2 | a2 | ⟨j, a3, a2 | a2⟩ <;> simp at a2 <;> subst a2
          · exact a1.2.1 h
          · exact a1.2.2 h
          · exact a1.2.2 h
          · exact a3.2.real h3.1
          · exact R.real ⟨m, a3⟩ h3.1
        · subst a2
          obtain ⟨-, h'⟩ := a1
          rcases h with ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h, h3⟩ | ⟨h1, h, h3⟩ <;> simp only at h1 h h0 <;> subst h1 <;>
            rcases h' with ⟨b1, b2⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;> simp at b1 b2
          · exact κ.apart i h b2
          · exact κ.apart i b2 h
          · exact b3 h3
          · exact h b2
          · obtain ⟨j, -, b2, -⟩ := b2
            exact b2.1 h3.1

theorem disjoint_EF : Disjoint (input K κ X).E (AR K κ X) := by
  rw [Set.disjoint_left]
  rintro l ⟨i | b, h⟩ ⟨m, b, -, -, rfl⟩
  · obtain ⟨-, ⟨-, h⟩ | ⟨j, -, h | h | h⟩⟩ := h <;>
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  · exact h.elim

end Kind
end Pancake.FT
