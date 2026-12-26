import BurntStack.Potential

/-!
# Cibulka's potential on stacks: one flip changes it by at most 4

(Josef Cibulka, "On average and highest number of flips in pancake sorting", arXiv 0901.3119,
Theorem 1.)
-/

namespace BurntStack

/-- take the top `k` pancakes and turn them over together -/
def flip (k : ℕ) (s : List ℤ) : List ℤ := rn (s.take k) ++ s.drop k

/-- sizes are different, not zero, and at most `n` -/
structure Good (n : ℕ) (s : List ℤ) : Prop where
  len : s.length = n
  diff : (s.map Int.natAbs).Nodup
  size : ∀ x ∈ s, x ≠ 0 ∧ x.natAbs ≤ n

theorem Good.flip {n : ℕ} {s : List ℤ} (h : Good n s) (k : ℕ) : Good n (flip k s) := by
  have hp : ((BurntStack.flip k s).map Int.natAbs).Perm (s.map Int.natAbs) := by
    conv_rhs => rw [← List.take_append_drop k s]
    rw [BurntStack.flip, List.map_append, List.map_append]
    refine List.Perm.append_right _ ?_
    rw [rn, List.map_map]
    have : (Int.natAbs ∘ fun x : ℤ => -x) = Int.natAbs := by funext x; simp
    rw [this]
    exact (List.reverse_perm _).map _
  refine ⟨?_, hp.nodup_iff.2 h.diff, fun x hx => ?_⟩
  · have := hp.length_eq; simpa [h.len] using this
  · have : x.natAbs ∈ s.map Int.natAbs := hp.subset (List.mem_map_of_mem hx)
    obtain ⟨y, hy, e⟩ := List.mem_map.1 this
    have := h.size y hy
    omega

/-- top pancake is 1 in the wrong way, without 2 next to it -/
def A (e : ℤ) (s : List ℤ) : Prop := hd s = -e ∧ sec s ≠ -(2 * e)
open Classical in
/-- the term for pancake 1 -/
noncomputable def O (e : ℤ) (s : List ℤ) : ℤ := if Occ e s ∨ A e s then 1 else 0
/-- the term for the plate -/
def B (n : ℕ) (e : ℤ) (s : List ℤ) : ℤ := if lst s = e * n then 3 + lp e s else 0
/-- three times one half of the potential -/
noncomputable def V (n : ℕ) (e : ℤ) (s : List ℤ) : ℤ := S e s + fp e s + B n e s + O e s

theorem B_split (n : ℕ) (e : ℤ) {q : List ℤ} (hq : q ≠ []) : ∃ c s : ℤ,
    (s = 0 ∨ (s = 1 ∧ fp e q = 0 ∧ hd q = e * n)) ∧
    ∀ p : List ℤ, p ≠ [] → B n e (p ++ q) = c + ad e (lst p) (hd q) * s := by
  match q, hq with
  | [a], _ =>
    by_cases h : a = e * n
    · refine ⟨3, 1, Or.inr ⟨rfl, by simp [fp], h⟩, fun p hp => ?_⟩
      have : 2 ≤ (p ++ [a]).length := by
        have := List.length_pos_iff.2 hp; simp; omega
      rw [B, lst_concat, ite_eq_left h, lp, ite_eq_left this, pen_concat, lst_concat]; simp
    · exact ⟨0, 0, Or.inl rfl, fun p hp => by rw [B, lst_concat, ite_eq_right h]; simp⟩
  | a :: b :: t, _ =>
    refine ⟨B n e (a :: b :: t), 0, Or.inl rfl, fun p _ => ?_⟩
    rw [B, lst_append p (by simp), lp_append e p (by simp), B]; simp

theorem O_change {H A A' : Prop} [Decidable (H ∨ A)] [Decidable (H ∨ A')] :
    ((if H ∨ A' then (1 : ℤ) else 0) - (if H ∨ A then 1 else 0)) = 0 ∨
    ((if H ∨ A' then (1 : ℤ) else 0) - (if H ∨ A then 1 else 0)) = 1 ∧ A' ∧ ¬ A ∨
    ((if H ∨ A' then (1 : ℤ) else 0) - (if H ∨ A then 1 else 0)) = -1 ∧ A ∧ ¬ A' := by
  split_ifs <;> simp_all

/-- change of the term for pancake 1 when `p` is turned on top of `q` -/
theorem O_split (e : ℤ) {p q : List ℤ} (hp : p ≠ []) (hq : q ≠ []) :
    O e (rn p ++ q) - O e (p ++ q) = 0 ∨
    O e (rn p ++ q) - O e (p ++ q) = 1 ∧ (Pr e (- hd p) (hd q) ∨ A e (rn p ++ q)) ∧
      ¬ (Pr e (lst p) (hd q) ∨ A e (p ++ q)) ∨
    O e (rn p ++ q) - O e (p ++ q) = -1 ∧ (Pr e (lst p) (hd q) ∨ A e (p ++ q)) ∧
      ¬ (Pr e (- hd p) (hd q) ∨ A e (rn p ++ q)) := by
  classical
  have h1 : (Occ e (rn p ++ q) ∨ A e (rn p ++ q)) ↔
      ((Occ e p ∨ Occ e q) ∨ (Pr e (- hd p) (hd q) ∨ A e (rn p ++ q))) := by
    rw [Occ_append e (rn_ne hp) hq, Occ_rn, lst_rn]; tauto
  have h2 : (Occ e (p ++ q) ∨ A e (p ++ q)) ↔
      ((Occ e p ∨ Occ e q) ∨ (Pr e (lst p) (hd q) ∨ A e (p ++ q))) := by
    rw [Occ_append e hp hq]; tauto
  have e1 : O e (rn p ++ q) =
      if (Occ e p ∨ Occ e q) ∨ (Pr e (- hd p) (hd q) ∨ A e (rn p ++ q)) then 1 else 0 := by unfold O; exact if_congr h1 rfl rfl
  have e2 : O e (p ++ q) =
      if (Occ e p ∨ Occ e q) ∨ (Pr e (lst p) (hd q) ∨ A e (p ++ q)) then 1 else 0 := by unfold O; exact if_congr h2 rfl rfl
  rw [e1, e2]
  exact O_change

theorem O_all (e : ℤ) (p : List ℤ) : O e (rn p) - O e p = 0 ∨
    O e (rn p) - O e p = 1 ∧ A e (rn p) ∧ ¬ A e p ∨
    O e (rn p) - O e p = -1 ∧ A e p ∧ ¬ A e (rn p) := by
  classical
  have h1 : (Occ e (rn p) ∨ A e (rn p)) ↔ (Occ e p ∨ A e (rn p)) := by rw [Occ_rn]
  have e1 : O e (rn p) = if Occ e p ∨ A e (rn p) then 1 else 0 := by unfold O; exact if_congr h1 rfl rfl
  rw [e1, O]
  exact O_change

theorem ad_ind {e x y : ℤ} {c : Prop} (h : c ↔ y = x + e) : Ind (ad e x y) c := by
  unfold ad Ind; split_ifs with g <;> simp [h, g]

theorem hd_mem {p : List ℤ} (h : p ≠ []) : hd p ∈ p := by cases p <;> simp_all
theorem lst_mem {p : List ℤ} (h : p ≠ []) : lst p ∈ p := by
  have := hd_mem (p := p.reverse) (by simpa using h); simpa [lst] using this
theorem sec_mem {p : List ℤ} (h : 2 ≤ p.length) : sec p ∈ p := by
  match p, h with
  | a :: b :: t, _ => simp
theorem pen_mem {p : List ℤ} (h : 2 ≤ p.length) : pen p ∈ p := by
  have := sec_mem (p := p.reverse) (by simpa using h); simpa [pen] using this

theorem nabs {x y : ℤ} (h : x.natAbs ≠ y.natAbs) : x ≠ y ∧ x ≠ -y := by omega

theorem hd_lst {p : List ℤ} (h : 2 ≤ p.length) (hd' : (p.map Int.natAbs).Nodup) :
    hd p ≠ lst p ∧ hd p ≠ - lst p := by
  match p, h with
  | a :: b :: t, _ =>
    apply nabs
    rw [lst_cons a (by simp : b :: t ≠ [])]
    rw [List.map_cons, List.nodup_cons] at hd'
    intro g
    exact hd'.1 (by rw [← hd_cons a (b :: t), g]; exact List.mem_map_of_mem (lst_mem (by simp)))

theorem fp_ind (e : ℤ) {p : List ℤ} (h : 2 ≤ p.length) {c : Prop} (hc : c ↔ sec p = hd p + e) :
    Ind (fp e p) c := by rw [fp, ite_eq_left h]; exact ad_ind hc
theorem lp_ind (e : ℤ) {p : List ℤ} (h : 2 ≤ p.length) {c : Prop} (hc : c ↔ lst p = pen p + e) :
    Ind (lp e p) c := by rw [lp, ite_eq_left h]; exact ad_ind hc
theorem fp_cases (e : ℤ) (p : List ℤ) : fp e p = 0 ∨ (fp e p = 1 ∧ hd p + e ∈ p) := by
  by_cases h : 2 ≤ p.length
  · rcases fp_ind e h Iff.rfl with ⟨g, g'⟩ | ⟨_, g⟩
    · exact Or.inr ⟨g', g ▸ sec_mem h⟩
    · exact Or.inl g
  · left; rw [fp, ite_eq_right h]

/-- the potential, multiplied by three -/
noncomputable def W (n : ℕ) (s : List ℤ) : ℤ := V n 1 s - V n (-1) s

theorem W_all {n : ℕ} (hn : 2 ≤ n) {p : List ℤ} (h : Good n p) : W n (rn p) - W n p ≤ 4 := by
  have hl : 2 ≤ p.length := by rw [h.len]; exact hn
  have h0 : p ≠ [] := by rintro rfl; simp at hl
  have a1 := h.size _ (hd_mem h0)
  have a2 := h.size _ (lst_mem h0)
  have a3 := h.size _ (sec_mem hl)
  have a4 := h.size _ (pen_mem hl)
  have a5 := hd_lst hl h.diff
  have key := change_all (n := n) (p0 := hd p) (p1 := sec p) (m := pen p) (l := lst p)
    (f := fp 1 p) (f' := fp (-1) p) (k := lp 1 p) (k' := lp (-1) p)
    (b := if lst p = 1 * n then 1 else 0) (b' := if lst p = -1 * n then 1 else 0)
    (c := if - hd p = 1 * n then 1 else 0) (c' := if - hd p = -1 * n then 1 else 0)
    (t := O 1 (rn p) - O 1 p) (t' := O (-1) (rn p) - O (-1) p)
    (by omega) (fp_ind _ hl (by omega)) (fp_ind _ hl (by omega)) (lp_ind _ hl (by omega))
    (lp_ind _ hl (by omega))
    (by unfold Ind; split_ifs <;> simp <;> omega) (by unfold Ind; split_ifs <;> simp <;> omega)
    (by unfold Ind; split_ifs <;> simp <;> omega) (by unfold Ind; split_ifs <;> simp <;> omega)
    (by have := O_all 1 p; unfold A at this; rw [hd_rn] at this; omega)
    (by have := O_all (-1) p; unfold A at this; rw [hd_rn] at this; omega)
  have hB : ∀ e, B n e (rn p) = (if - hd p = e * n then 1 else 0) * (3 + fp e p) := by
    intro e; rw [B, lst_rn, lp_rn]; split_ifs <;> simp
  have hB' : ∀ e, B n e p = (if lst p = e * n then 1 else 0) * (3 + lp e p) := by
    intro e; rw [B]; split_ifs <;> simp
  unfold W V
  rw [S_rn, S_rn, fp_rn, fp_rn, hB, hB, hB', hB']
  linarith

theorem T_of {e p0 p1 m l q t : ℤ}
    (h : t = 0 ∨ t = 1 ∧ (Pr e (-p0) q ∨ -l = -e ∧ -m ≠ -(2 * e)) ∧ ¬ (Pr e l q ∨ p0 = -e ∧ p1 ≠ -(2 * e)) ∨
      t = -1 ∧ (Pr e l q ∨ p0 = -e ∧ p1 ≠ -(2 * e)) ∧ ¬ (Pr e (-p0) q ∨ -l = -e ∧ -m ≠ -(2 * e))) :
    T e p0 p1 m l q t := by
  have g : (-l = -e ∧ -m ≠ -(2 * e)) ↔ (l = e ∧ m ≠ 2 * e) := by omega
  rw [g] at h
  exact h.imp_right (Or.imp (fun x => ⟨x.1, x.2.1, fun y => x.2.2 (Or.inr y)⟩)
    (fun x => ⟨x.1, x.2.1, fun y => x.2.2 (Or.inr y)⟩))

theorem one_of {p q t : ℤ}
    (h : t = 0 ∨ t = 1 ∧ (Pr 1 (-p) q ∨ -p = -1 ∧ q ≠ -(2 * 1)) ∧ ¬ (Pr 1 p q ∨ p = -1 ∧ q ≠ -(2 * 1)) ∨
      t = -1 ∧ (Pr 1 p q ∨ p = -1 ∧ q ≠ -(2 * 1)) ∧ ¬ (Pr 1 (-p) q ∨ -p = -1 ∧ q ≠ -(2 * 1))) :
    t = 0 ∨ (t = 1 ∧ (Pr 1 (-p) q ∨ p = 1) ∧ ¬ (p = -1 ∧ q ≠ -2)) ∨ (t = -1 ∧ (Pr 1 p q ∨ p = -1)) :=
  h.imp_right (Or.imp (fun x => ⟨x.1, x.2.1.imp_right fun y => by omega, fun y => x.2.2 (Or.inr y)⟩)
    (fun x => ⟨x.1, x.2.1.imp_right fun y => y.1⟩))

theorem one_of' {p q t : ℤ}
    (h : t = 0 ∨ t = 1 ∧ (Pr (-1) (-p) q ∨ -p = - -1 ∧ q ≠ -(2 * -1)) ∧
        ¬ (Pr (-1) p q ∨ p = - -1 ∧ q ≠ -(2 * -1)) ∨
      t = -1 ∧ (Pr (-1) p q ∨ p = - -1 ∧ q ≠ -(2 * -1)) ∧
        ¬ (Pr (-1) (-p) q ∨ -p = - -1 ∧ q ≠ -(2 * -1))) :
    t = 0 ∨ (t = 1 ∧ (Pr (-1) (-p) q ∨ p = -1)) ∨
      (t = -1 ∧ (Pr (-1) p q ∨ p = 1) ∧ ¬ (p = -1 ∧ q ≠ 2)) :=
  h.imp_right (Or.imp (fun x => ⟨x.1, x.2.1.imp_right fun y => by omega⟩)
    (fun x => ⟨x.1, x.2.1.imp_right fun y => by omega, fun y => x.2.2 (Or.inr (by omega))⟩))

theorem plate_of {n : ℕ} {q s h a b : ℤ} (hs : s = 0 ∨ (s = 1 ∧ h = 0 ∧ q = 1 * n))
    (ha : a.natAbs ≤ n) (hb : b.natAbs ≤ n) (ha' : q.natAbs ≠ a.natAbs) (hb' : q.natAbs ≠ b.natAbs) :
    s = 0 ∨ (s = 1 ∧ h = 0 ∧ a < q ∧ -a < q ∧ b < q ∧ -b < q) := by omega

theorem plate_of' {n : ℕ} {q s h a b : ℤ} (hs : s = 0 ∨ (s = 1 ∧ h = 0 ∧ q = -1 * n))
    (ha : a.natAbs ≤ n) (hb : b.natAbs ≤ n) (ha' : q.natAbs ≠ a.natAbs) (hb' : q.natAbs ≠ b.natAbs) :
    s = 0 ∨ (s = 1 ∧ h = 0 ∧ a < -q ∧ -a < -q ∧ b < -q ∧ -b < -q) := by omega

set_option maxHeartbeats 1000000 in
theorem W_part {n : ℕ} {p q : List ℤ} (hp : p ≠ []) (hq : q ≠ []) (h : Good n (p ++ q)) :
    W n (rn p ++ q) - W n (p ++ q) ≤ 4 := by
  have hd' := h.diff
  rw [List.map_append, List.nodup_append] at hd'
  obtain ⟨d1, d2, d3⟩ := hd'
  have nz : ∀ x ∈ p, x ≠ 0 ∧ x.natAbs ≤ n := fun x hx => h.size x (by simp [hx])
  have nzq : ∀ x ∈ q, x ≠ 0 ∧ x.natAbs ≤ n := fun x hx => h.size x (by simp [hx])
  have dj : ∀ x ∈ p, ∀ y ∈ q, y.natAbs ≠ x.natAbs := fun x hx y hy =>
    (d3 _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy)).symm
  obtain ⟨c, s, hs, hB⟩ := B_split n 1 hq
  obtain ⟨c', s', hs', hB'⟩ := B_split n (-1) hq
  have m0 := hd_mem hp
  have m1 := lst_mem hp
  have q0 := hd_mem hq
  have z0 := nz _ m0
  have z1 := nz _ m1
  have z2 := nzq _ q0
  have e0 := dj _ m0 _ q0
  have e1 := dj _ m1 _ q0
  have hh : fp 1 q = 0 ∨ (fp 1 q = 1 ∧ hd q + 1 ≠ 0 ∧ hd q + 1 ≠ hd p ∧ hd q + 1 ≠ - hd p ∧
      hd q + 1 ≠ lst p ∧ hd q + 1 ≠ - lst p) := by
    rcases fp_cases 1 q with g | ⟨g, g'⟩
    · exact Or.inl g
    · have := nzq _ g'; have := dj _ m0 _ g'; have := dj _ m1 _ g'
      right; refine ⟨g, ?_⟩; omega
  have hh' : fp (-1) q = 0 ∨ (fp (-1) q = 1 ∧ hd q - 1 ≠ 0 ∧ hd q - 1 ≠ hd p ∧ hd q - 1 ≠ - hd p ∧
      hd q - 1 ≠ lst p ∧ hd q - 1 ≠ - lst p) := by
    rcases fp_cases (-1) q with g | ⟨g, g'⟩
    · exact Or.inl g
    · have := nzq _ g'; have := dj _ m0 _ g'; have := dj _ m1 _ g'
      right; refine ⟨g, ?_⟩; omega
  have hS : ∀ e, S e (rn p ++ q) = S e p + S e q + ad e (- hd p) (hd q) * (2 + fp e p + fp e q) := by
    intro e; rw [S_append e (rn_ne hp) hq, S_rn, lst_rn, lp_rn]
  have O1 := O_split 1 hp hq
  have O2 := O_split (-1) hp hq
  unfold W V
  rw [hS, hS, S_append 1 hp hq, S_append (-1) hp hq, hB _ (rn_ne hp), hB _ hp, hB' _ (rn_ne hp), hB' _ hp,
    lst_rn]
  by_cases hl : 2 ≤ p.length
  · have m2 := sec_mem hl
    have m3 := pen_mem hl
    have z3 := nz _ m2
    have z4 := nz _ m3
    have e2 := dj _ m2 _ q0
    have e3 := dj _ m3 _ q0
    have a5 := hd_lst hl d1
    have hr : 2 ≤ (rn p).length := by simpa using hl
    unfold A at O1 O2
    rw [hd_append (rn_ne hp), sec_append hr, hd_append hp, sec_append hl, hd_rn, sec_rn] at O1 O2
    have key := change_mid (p0 := hd p) (p1 := sec p) (m := pen p) (l := lst p) (q := hd q)
      (x := ad 1 (lst p) (hd q)) (x' := ad (-1) (lst p) (hd q))
      (y := ad 1 (- hd p) (hd q)) (y' := ad (-1) (- hd p) (hd q))
      (f := fp 1 p) (f' := fp (-1) p) (k := lp 1 p) (k' := lp (-1) p)
      (h := fp 1 q) (h' := fp (-1) q) (s := s) (s' := s')
      (t := O 1 (rn p ++ q) - O 1 (p ++ q)) (t' := O (-1) (rn p ++ q) - O (-1) (p ++ q))
      (by clear hs hs' hh hh' O1 O2; omega) (by clear hs hs' hh hh' O1 O2; omega)
      (ad_ind Iff.rfl) (ad_ind Iff.rfl) (ad_ind Iff.rfl) (ad_ind Iff.rfl)
      (fp_ind _ hl Iff.rfl) (fp_ind _ hl Iff.rfl) (lp_ind _ hl Iff.rfl) (lp_ind _ hl Iff.rfl)
      hh hh' (plate_of hs z0.2 z1.2 e0 e1) (plate_of' hs' z0.2 z1.2 e0 e1)
      (T_of O1) (T_of O2)
    rw [fp_append 1 hr, fp_append (-1) hr, fp_append 1 hl, fp_append (-1) hl, fp_rn, fp_rn]
    linarith
  · obtain ⟨a, rfl⟩ : ∃ a, p = [a] := by
      match p, hp, hl with
      | [a], _, _ => exact ⟨a, rfl⟩
      | a :: b :: t, _, hl => simp at hl
    have hr : rn [a] = [-a] := rfl
    have hla : lst [a] = a := rfl
    have hsq : ∀ b : ℤ, sec ([b] ++ q) = hd q := fun b => rfl
    have hhq : ∀ b : ℤ, hd ([b] ++ q) = b := fun b => rfl
    have hfq : ∀ e b : ℤ, fp e ([b] ++ q) = ad e b (hd q) := by
      intro e b
      have := List.length_pos_iff.2 hq
      rw [fp, ite_eq_left (by simp; omega), hsq, hhq]
    have h1 : ∀ e, fp e [a] = 0 := fun e => rfl
    have h2 : ∀ e, lp e [a] = 0 := fun e => rfl
    unfold A at O1 O2
    rw [hr] at O1 O2 ⊢
    simp only [hla, hsq, hhq, hd_cons] at *
    have key := change_one (p := a) (q := hd q)
      (x := ad 1 a (hd q)) (x' := ad (-1) a (hd q))
      (y := ad 1 (- a) (hd q)) (y' := ad (-1) (- a) (hd q))
      (h := fp 1 q) (h' := fp (-1) q) (s := s) (s' := s')
      (t := O 1 ([-a] ++ q) - O 1 ([a] ++ q)) (t' := O (-1) ([-a] ++ q) - O (-1) ([a] ++ q))
      (by clear hs hs' hh hh' O1 O2; omega)
      (ad_ind Iff.rfl) (ad_ind Iff.rfl) (ad_ind Iff.rfl) (ad_ind Iff.rfl)
      (hh.imp_right fun g => ⟨g.1, g.2.1⟩) (hh'.imp_right fun g => ⟨g.1, g.2.1⟩)
      ((plate_of hs z0.2 z0.2 e0 e0).imp_right fun g => ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1⟩)
      ((plate_of' hs' z0.2 z0.2 e0 e0).imp_right fun g => ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1⟩)
      (one_of O1) (one_of' O2)
    rw [hfq, hfq, hfq, hfq, h1, h1, h2, h2]
    linarith

theorem W_flip {n : ℕ} (hn : 2 ≤ n) {s : List ℤ} (h : Good n s) {k : ℕ} (hk : 1 ≤ k) :
    W n (flip k s) - W n s ≤ 4 := by
  have hp : s.take k ≠ [] := by
    have := h.len
    intro g
    have := congrArg List.length g
    rw [List.length_take, List.length_nil] at this; omega
  by_cases hq : s.drop k = []
  · have : s.take k = s := by have := List.take_append_drop k s; rwa [hq, List.append_nil] at this
    rw [flip, hq, this, List.append_nil]; exact W_all hn h
  · have e := List.take_append_drop k s
    have := W_part (n := n) hp hq (by rw [e]; exact h)
    rwa [e] at this

/-- flips one after another -/
def flips (ks : List ℕ) (s : List ℤ) : List ℤ := ks.foldl (fun s k => flip k s) s

theorem W_flips {n : ℕ} (hn : 2 ≤ n) : ∀ (ks : List ℕ) {s : List ℤ}, Good n s → (∀ k ∈ ks, 1 ≤ k) →
    W n (flips ks s) - W n s ≤ 4 * ks.length
  | [], s, _, _ => by simp [flips]
  | k :: ks, s, h, hk => by
    have h1 := W_flip hn h (hk k (by simp))
    have h2 := W_flips hn ks (h.flip k) (fun j hj => hk j (by simp [hj]))
    simp only [flips, List.foldl_cons, List.length_cons] at h2 ⊢
    push_cast; linarith

end BurntStack
