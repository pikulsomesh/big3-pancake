import FlipsK.Port

/-!
# One use of the joint
-/

namespace FlipsK
open Equiv

variable {n : ℕ} [NeZero n] {c : P n} {k : ℕ} {t : ZMod n} {B : ℕ} (S : Setup c k t B)
variable {m : ℕ} (hm : 13 + 2 * m ≤ B) {y : P n} {g : ZMod n} {w : Finset ℕ} (H : Chosen c k t B m y g w)
include S hm H

/-- Before the change, only the two gaps of the regions may be switched inside the units. -/
def Dflt (S : Setup c k t B) (y : P n) (g : ZMod n) (w : Finset ℕ) (Q : Set (P n)) : Prop :=
  ∀ a < 4, ∀ u < 16, ∀ x e, InArc k g u x → st (S.ci y g w a u) x e ∈ Q → ∃ s < 2, x = gpos k g s

omit S hm H in
theorem okP_lt {ps : List ℕ} {U : ℕ} (h : okP ps U = true) : (∀ a, ps.getD a 0 < 8) ∧ U.testBit 0 = false := by
  simp only [okP, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
  refine ⟨fun a => ?_, h.2⟩
  by_cases ha : a < ps.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]; exact (h.1.2 _ (List.getElem_mem ha)).1.2
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; norm_num

theorem Setup.ins_c {Q : Set (P n)} (hd : Dflt S y g w Q) {v : P n} (h : v ∈ S.Ins y g w) (hv : v ∈ Q) :
    v * c ∈ S.Ins y g w := by
  obtain ⟨a, ha, u, hu, x, e, h, rfl⟩ := h
  obtain ⟨s, hs, rfl⟩ := hd a ha u hu x e h hv
  rw [st_c, S.ci_gpos hm H hs, S.mem_ins hm H ha (xor16 hu (by split <;> omega))]
  exact S.arc_line hm H.far hs _

/-- The connections of the finite picture are connections of stacks. -/
theorem Setup.nd_conn {Q' : Set (P n)} {ps : List ℕ} {U : ℕ} (hU : U.testBit 0 = false)
    (hin : ∀ v ∈ S.Ins y g w, v ∈ Q' ↔ v ∈ S.New y g w ps U) {M : ℕ → ℕ}
    (hM : ∀ i < 8, Cq c Q' (nd S y g w (endN i)) (nd S y g w (endN (M i)))) {x x' : Node}
    (h : Jn M ps U x x') : Cq c Q' (nd S y g w x) (nd S y g w x') := by
  obtain ⟨hx, hx', h⟩ := h
  obtain ⟨a, u, s, e⟩ := x
  obtain ⟨ha, hu, hs, h0⟩ := hx
  simp only at ha hu hs h0
  have hnew : ∀ {z : ZMod n} {e : Bool}, InArc k g u z → (st (S.ci y g w a u) z e ∈ Q' ↔
      ((∃ s < 2, z = gpos k g s ∧ sw (ps.getD a 0) u s = true) ∨ (z = g ∧ U.testBit u = true))) := by
    intro z e hz
    rw [hin _ ((S.mem_ins hm H ha hu).2 hz), S.mem_new hm H ha hu]
  have g2 : gpos k g 2 = g := rfl
  have inj := @Setup.gpos_inj n _ c k t B S m hm g H.far
  have harc : InArc k g u (gpos k g s) := by
    by_cases hs2 : s < 2
    · exact S.arc_line hm H.far hs2 u
    · exact fun hu0 => absurd (h0 hu0) hs2
  rcases h with rfl | rfl
  · -- across a gap
    by_cases hs2 : s < 2
    · have hgap : gapP ps U (a, u, s, e) = if sw (ps.getD a 0) u s then
          (a, u ^^^ 2 ^ (2 * s + if e then 1 else 0), s, e) else (a, u, s, !e) := by
        interval_cases s <;> cases e <;> rfl
      rw [hgap]
      by_cases h1 : sw (ps.getD a 0) u s = true
      · rw [ite_eq_left h1]
        have h2 := (hnew (e := e) harc).2 (.inl ⟨s, hs2, rfl, h1⟩)
        refine .of (.inr ?_)
        rw [nd, nd, bS_in h2, st_c, S.ci_gpos hm H hs2]
      · rw [ite_eq_right h1]
        refine gap_edge fun h2 => ?_
        rcases (hnew harc).1 h2 with ⟨s', hs', h3, h4⟩ | ⟨h3, _⟩
        · rw [← inj hs (by omega) h3] at h4; exact h1 h4
        · have := inj hs (by omega : 2 < 3) (h3.trans g2.symm); omega
    · obtain rfl : s = 2 := by omega
      have hgap : gapP ps U (a, u, 2, e) = if U.testBit u then (a ^^^ (if e then 2 else 1), u, 2, e) else (a, u, 2, !e) := rfl
      rw [hgap]
      by_cases h1 : U.testBit u = true
      · rw [ite_eq_left h1]
        have h2 := (hnew (e := e) harc).2 (.inr ⟨rfl, h1⟩)
        refine .of (.inr ?_)
        rw [nd, nd, bS_in h2, st_c]
        simp only [g2]
        rw [S.ci_mv hm H]
      · rw [ite_eq_right h1]
        refine gap_edge fun h2 => ?_
        rcases (hnew harc).1 h2 with ⟨s', hs', h3, _⟩ | ⟨_, h3⟩
        · have := inj hs (by omega) h3; omega
        · exact h1 h3
  · -- along the circle
    obtain ⟨g1, g3, g4, g5, g6⟩ := S.gpos_val hm H.far
    have hgn := ZMod.val_lt g
    have clean : ∀ z, InArc k g u z → z ≠ gpos k g 0 → z ≠ gpos k g 1 → z ≠ g → ∀ e, st (S.ci y g w a u) z e ∉ Q' := by
      intro z hz h1 h2 h3 e h4
      rcases (hnew hz).1 h4 with ⟨s', hs', h5, _⟩ | ⟨h5, _⟩
      · interval_cases s' <;> contradiction
      · exact h3 h5
    have p01 : Cq c Q' (st (S.ci y g w a u) (gpos k g 0) false) (st (S.ci y g w a u) (gpos k g 1) true) := by
      refine arc_to (fun h => absurd (inj (by omega) (by omega) h) (by omega)) fun z h1 h2 h3 => ?_
      have hz := ZMod.val_lt z
      rw [sub_val, sub_val] at h3
      have h4 : (gpos k g 0).val < z.val ∧ z.val < (gpos k g 1).val := by
        have : z.val ≠ (gpos k g 0).val := fun h => h1 (ZMod.val_injective n h)
        split at h3 <;> split at h3 <;> omega
      exact clean z (fun _ => ⟨h4.1.le, h4.2.le⟩) h1 h2 (by rintro rfl; omega)
    have p12 : u ≠ 0 → Cq c Q' (st (S.ci y g w a u) (gpos k g 1) false) (st (S.ci y g w a u) g true) := by
      intro hu0
      refine arc_to (fun h => absurd (inj (by omega) (by omega : 2 < 3) h) (by omega)) fun z h1 h2 h3 => ?_
      refine clean z (fun h => absurd h hu0) ?_ h1 h2
      rintro rfl
      rw [sub_val, sub_val] at h3
      split at h3 <;> split at h3 <;> omega
    have p20 : u ≠ 0 → Cq c Q' (st (S.ci y g w a u) g false) (st (S.ci y g w a u) (gpos k g 0) true) := by
      intro hu0
      refine arc_to (fun h => absurd (inj (by omega : 2 < 3) (by omega) h) (by omega)) fun z h1 h2 h3 => ?_
      refine clean z (fun h => absurd h hu0) h2 ?_ h1
      rintro rfl
      rw [sub_val, sub_val] at h3
      split at h3 <;> split at h3 <;> omega
    interval_cases s
    · cases e
      · simp only [arcP]; exact p01
      · by_cases hu0 : u = 0
        · subst hu0
          have := hM (2 * a) (by omega)
          rw [show endN (2 * a) = (a, 0, 0, true) by simp [endN]] at this
          simpa only [arcP] using this
        · obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu0
          simp only [arcP]; exact (p20 hu0).symm
    · cases e
      · by_cases hu0 : u = 0
        · subst hu0
          have := hM (2 * a + 1) (by omega)
          rw [show endN (2 * a + 1) = (a, 0, 1, false) by simp [endN]; omega] at this
          simpa only [arcP] using this
        · obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu0
          simp only [arcP]; exact p12 hu0
      · simp only [arcP]; exact p01.symm
    · have hu0 : u ≠ 0 := fun h => absurd (h0 h) (by omega)
      cases e
      · simp only [arcP]; exact p20 hu0
      · simp only [arcP]; exact (p12 hu0).symm

/-- Every stack inside the units is connected to a node. -/
theorem Setup.to_node {Q' : Set (P n)} {ps : List ℕ} {U : ℕ}
    (hin : ∀ v ∈ S.Ins y g w, v ∈ Q' ↔ v ∈ S.New y g w ps U) {v : P n} (hv : v ∈ S.Ins y g w) :
    ∃ x, IsNode x ∧ Cq c Q' v (nd S y g w x) := by
  obtain ⟨a, ha, u, hu, x, e, hx, rfl⟩ := hv
  obtain ⟨g1, g3, g4, g5, g6⟩ := S.gpos_val hm H.far
  -- a gap that is not special is not switched
  have clean : ∀ z, InArc k g u z → (∀ s < 3, (u = 0 → s < 2) → z ≠ gpos k g s) → ∀ e, st (S.ci y g w a u) z e ∉ Q' := by
    intro z hz h1 e h4
    rw [hin _ ((S.mem_ins hm H ha hu).2 hz), S.mem_new hm H ha hu] at h4
    rcases h4 with ⟨s', hs', h5, _⟩ | ⟨h5, _⟩
    · exact h1 s' (by omega) (fun _ => hs') h5
    · by_cases hu0 : u = 0
      · have := hz hu0
        rw [h5] at this; omega
      · exact h1 2 (by omega) (fun h => absurd h hu0) h5
  by_cases h1 : ∃ s < 3, (u = 0 → s < 2) ∧ x = gpos k g s
  · obtain ⟨s, hs, hs', rfl⟩ := h1
    exact ⟨(a, u, s, e), ⟨ha, hu, hs, hs'⟩, .rfl'⟩
  · -- go on to the next special gap
    have ex : ∃ i : ℕ, 0 < i ∧ ∃ s < 3, (u = 0 → s < 2) ∧ x + (i : ℕ) = gpos k g s := by
      refine ⟨(gpos k g 1 - x).val, ?_, 1, by omega, fun _ => by omega, by simp⟩
      refine Nat.pos_of_ne_zero fun h => h1 ⟨1, by omega, fun _ => by omega, ?_⟩
      rw [ZMod.val_eq_zero] at h; exact (sub_eq_zero.1 h).symm
    classical
    obtain ⟨i0, s, hs, hs', hi⟩ := Nat.find_spec ex
    set i := Nat.find ex with hidef
    have hmin : ∀ l, 0 < l → l < i → ∀ s < 3, (u = 0 → s < 2) → x + (l : ℕ) ≠ gpos k g s :=
      fun l h2 h3 s hs hs' h4 => Nat.find_min ex h3 ⟨h2, s, hs, hs', h4⟩
    have harc : ∀ l, l < i → InArc k g u (x + (l : ℕ)) := by
      intro l
      induction l with
      | zero => intro _; simpa using hx
      | succ l ih =>
        intro hl hu0
        obtain ⟨h2, h3⟩ := ih (by omega) hu0
        have h4 : x + (l : ℕ) ≠ gpos k g 1 := by
          rcases Nat.eq_zero_or_pos l with rfl | hl'
          · intro h; exact h1 ⟨1, by omega, fun _ => by omega, by simpa using h⟩
          · exact hmin l hl' (by omega) 1 (by omega) (fun _ => by omega)
        have h5 : (x + (l : ℕ)).val ≠ (gpos k g 1).val := fun h => h4 (ZMod.val_injective n h)
        have h6 : (x + ((l + 1 : ℕ) : ZMod n)).val = (x + (l : ℕ)).val + 1 := by
          rw [show x + ((l + 1 : ℕ) : ZMod n) = x + (l : ℕ) + 1 by push_cast; ring,
            val_right (by rw [S.val_one]; omega), S.val_one]
        rw [h6]; omega
    have hpath := arc_path (c := c) (Q := Q') (y := S.ci y g w a u) (x := x) i i0
      fun l h2 h3 => clean _ (harc l h3) (hmin l h2 h3)
    rw [hi] at hpath
    refine ⟨(a, u, s, true), ⟨ha, hu, hs, hs'⟩, ?_⟩
    cases e
    · exact hpath
    · exact (gap_edge (clean x hx (fun s hs hs' h => h1 ⟨s, hs, hs', h⟩) true)).trans hpath

/-- **The joint.** The four members of the square can be joined without disconnecting anything. -/
theorem Setup.join_step {Q : Set (P n)} (hQ : Good c Q) (hd : Dflt S y g w Q) :
    ∃ Q', Good c Q' ∧ (∀ v ∉ S.Ins y g w, v ∈ Q' ↔ v ∈ Q) ∧ (∀ u v, Cq c Q u v → Cq c Q' u v) ∧
      ∀ a < 4, Cq c Q' (st (S.rt y g w 0) (gpos k g 0) true) (st (S.rt y g w a) (gpos k g 0) true) := by
  classical
  have hcl : ∀ v ∈ S.Ins y g w, bS c Q v ∈ S.Ins y g w := by
    intro v hv
    by_cases h : v ∈ Q
    · rw [bS_in h]; exact S.ins_c hm H hd hv h
    · rw [bS_out h]; exact S.ins_rn hm H hv
  obtain ⟨M, hM⟩ := ret S.rm_invol (S.bS_invol hQ) S.rm_ne (S.bS_ne Q) _ hcl
  have key : ∀ i < 8, ∃ j < 8, M (nd S y g w (endN i)) = nd S y g w (endN j) := by
    intro i hi
    obtain ⟨h1, h2⟩ := S.end_ins hm H hi
    obtain ⟨h3, _, _, _, h4⟩ := hM _ h1
    exact S.ins_end hm H h3 (h4 h2)
  choose! N hN using key
  have ninj : ∀ i < 8, ∀ j < 8, nd S y g w (endN i) = nd S y g w (endN j) → i = j := fun i hi j hj h =>
    endN_inj i hi j hj (S.nd_inj hm H (endN_node hi) (endN_node hj) h)
  have hN' : ∀ i < 8, N i < 8 ∧ N i ≠ i ∧ N (N i) = i := by
    intro i hi
    obtain ⟨h1, h2⟩ := S.end_ins hm H hi
    obtain ⟨h3, h4, h5, _, _⟩ := hM _ h1
    obtain ⟨h6, h7⟩ := hN i hi
    refine ⟨h6, fun h => h4 (by rw [h7, h]), ?_⟩
    rw [h7, (hN _ h6).2] at h5
    exact ninj _ (hN _ h6).1 _ hi h5
  obtain ⟨ps, U, hok, hall⟩ := joint hN'
  obtain ⟨hp, hU⟩ := okP_lt hok
  have hsub := S.new_ins (y := y) (w := w) hm H.far (ps := ps) hU
  have hng := S.new_good hm H (ps := ps) (U := U) hp
  set Q' : Set (P n) := (Q \ S.Ins y g w) ∪ S.New y g w ps U with hQ'
  have hout : ∀ v ∉ S.Ins y g w, v ∈ Q' ↔ v ∈ Q := fun v hv =>
    ⟨fun h => h.elim (·.1) fun h => absurd (hsub h) hv, fun h => .inl ⟨h, hv⟩⟩
  have hin : ∀ v ∈ S.Ins y g w, v ∈ Q' ↔ v ∈ S.New y g w ps U := fun v hv =>
    ⟨fun h => h.elim (fun h => absurd hv h.2) id, .inr⟩
  have hg' : Good c Q' := by
    refine Good.union (fun v hv => ⟨⟨(hQ v hv.1).1, fun h => hv.2 ?_⟩, ⟨(hQ v hv.1).2, fun h => hv.2 ?_⟩⟩) hng
    · have := S.ins_rn hm H h; rwa [mul_assoc, rn_rn, mul_one] at this
    · have := S.ins_c hm H hd h (hQ v hv.1).2; rwa [mul_assoc, S.inv, mul_one] at this
  have hoff : ∀ v ∉ S.Ins y g w, bS c Q' v = bS c Q v := by
    intro v hv
    by_cases h : v ∈ Q
    · rw [bS_in h, bS_in ((hout v hv).2 h)]
    · rw [bS_out h, bS_out fun h' => h ((hout v hv).1 h')]
  have hMc : ∀ i < 8, Cq c Q' (nd S y g w (endN i)) (nd S y g w (endN (N i))) := by
    intro i hi
    have h1 := (hM _ (S.end_ins hm H hi).1).2.2.2.1
    rw [(hN i hi).2] at h1
    exact out_rn hoff h1
  have hconn : ∀ x x', IsNode x → IsNode x' → Cq c Q' (nd S y g w x) (nd S y g w x') := fun x x' hx hx' =>
    Conn.bind (f := nd S y g w) (fun _ _ h => S.nd_conn hm H hU hin hMc h) (hall x x' hx hx')
  refine ⟨Q', hg', hout, fun u v h => ?_, fun a ha => ?_⟩
  · refine replace (S.Ins y g w) hcl hoff (fun v hv v' hv' => ?_) h
    obtain ⟨x, hx, h1⟩ := S.to_node hm H hin hv
    obtain ⟨x', hx', h2⟩ := S.to_node hm H hin hv'
    exact (h1.trans (hconn x x' hx hx')).trans h2.symm
  · have := hconn (0, 0, 0, true) (a, 0, 0, true) (by simp [IsNode]) (by simp [IsNode, ha])
    simpa only [nd, S.ci_zero] using this

end FlipsK
