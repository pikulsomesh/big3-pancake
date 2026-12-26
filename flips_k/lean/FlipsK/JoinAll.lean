import FlipsK.Assemble

/-!
# All stacks are connected, given choices without conflicts
-/

namespace FlipsK
open Equiv

variable {n : ℕ} [NeZero n] {c : P n} {k : ℕ} {t : ZMod n} {B : ℕ} (S : Setup c k t B) {m : ℕ}
variable (hm : 14 + 2 * m ≤ B) {f : FarI c k t B m → Finset ℕ} {h : NearI c k t B m → Finset ℕ} (C : S.Choice f h)
include S hm C

omit hm C in
theorem Setup.chosen (C : S.Choice f h) (τ : FarI c k t B m) : Chosen c k t B m τ.1.1 τ.1.2 (f τ) :=
  ⟨τ.2.1, τ.2.2.1, τ.2.2.2, C.fsub τ, C.fdis τ⟩

omit S hm C in
open Classical in
/-- which regions come first, for each choice of the other blocks -/
noncomputable def JJ (S : Setup c k t B) (f : FarI c k t B m → Finset ℕ) (s : P n) : Bool :=
  decide (∃ τ : FarI c k t B m, ∃ a < 4, S.zr AA (S.rt τ.1.1 τ.1.2 (f τ) a) = s ∧ jT k τ.1.2 = true)

omit C in
theorem Setup.ci_slice (τ : FarI c k t B m) (w : Finset ℕ) (a u : ℕ) :
    S.zr AA (S.ci τ.1.1 τ.1.2 w a u) = S.zr AA (S.rt τ.1.1 τ.1.2 w a) :=
  S.zr_phi (AAB (m := m) (by omega)) ((un_sub _ _).trans (Zs_AA _ (by omega))) _

theorem Setup.ci_jj (τ : FarI c k t B m) {a u : ℕ} (ha : a < 4) :
    S.jj (JJ S f) (S.ci τ.1.1 τ.1.2 (f τ) a u) = jT k τ.1.2 := by
  classical
  rw [jj, S.ci_slice hm]
  unfold JJ
  by_cases h1 : jT k τ.1.2 = true
  · rw [h1]; exact decide_eq_true ⟨τ, a, ha, rfl, h1⟩
  · rw [Bool.eq_false_iff.2 h1]
    refine decide_eq_false ?_
    rintro ⟨τ', a', ha', h2, h3⟩
    rw [C.ff _ _ _ ha' _ ha h2] at h3; exact h1 h3

/-- the lines of the clusters and the near squares -/
def Setup.Q0 (f : FarI c k t B m → Finset ℕ) (h : NearI c k t B m → Finset ℕ) : Set (P n) :=
  S.Tr (JJ S f) (m + 4) ∪ S.DD h

theorem Setup.dflt0 (τ : FarI c k t B m) : Dflt S τ.1.1 τ.1.2 (f τ) (S.Q0 f h) := by
  intro a ha u hu x e hx hv
  have H := S.chosen C τ
  have hcn := S.ci_cn H a u
  rcases hv with hv | ⟨x', b, hb, r, hv⟩
  · obtain ⟨s, hs, h1, h2⟩ := (mem_Sw hcn).1 hv
    rw [S.ci_jj hm C τ ha] at h1 h2
    by_cases hs2 : s < 2
    · exact ⟨s, hs2, by rw [h1]; interval_cases s <;> rfl⟩
    · exfalso
      have h3 : des (jT k τ.1.2) s = ∅ := by simp [des]; omega
      have h4 := S.ci_cs (by omega) H a u
      have h5 : un (ofs (jT k τ.1.2)) u = un (ofs (jT k τ.1.2)) 0 := by
        rw [← h4]
        ext i
        have h6 := congrArg (i ∈ ·) h2
        have h7 := @Zs_mono (jT k τ.1.2) 2 s (by omega) i
        rw [h3] at h6
        simp only [Finset.mem_inter, Finset.notMem_empty, eq_iff_iff, iff_false, not_and] at h6
        have h8 : i ∉ un (ofs (jT k τ.1.2)) 0 := by simp [mem_un]
        rw [Finset.mem_inter]; tauto
      have hu0 := un_inj hu (by norm_num) h5
      have h6 := hx hu0
      obtain ⟨g1, g2, g3, g4, g5⟩ := S.gpos_val (m := m) (by omega) H.far
      have h7 := (S.qs_ok (m := m) (by omega) (jT k τ.1.2) hs).2.2
      have e0 := S.gapN_val (q := qs (jT k τ.1.2) 0) (by cases jT k τ.1.2 <;> simp [qs] <;> omega)
      have e1 := S.gapN_val (q := qs (jT k τ.1.2) s) (by omega)
      simp only [gpos] at h6 g1
      rw [h1, e1, g1, e0] at h6
      have h8 := Nat.le_of_mul_le_mul_left h6.1 g5
      have h9 : k * (2 * qs (jT k τ.1.2) s) ≤ k * (2 * qs (jT k τ.1.2) 0 + 2) := by rw [Nat.mul_add]; omega
      have h10 := Nat.le_of_mul_le_mul_left h9 g5
      have h11 : qs (jT k τ.1.2) 1 = qs (jT k τ.1.2) 0 + 1 := by cases jT k τ.1.2 <;> rfl
      rcases (by omega : qs (jT k τ.1.2) s = qs (jT k τ.1.2) 0 ∨ qs (jT k τ.1.2) s = qs (jT k τ.1.2) 1) with h12 | h12
      · have := qs_inj _ h12; omega
      · have := qs_inj _ h12; omega
  · exact absurd (S.ci_slice hm τ (f τ) a u).symm (C.fn τ x' a ha b hb r _ _ _ hcn hv.symm)

theorem Setup.good0 : Good c (S.Q0 f h) := (S.good_tr (by omega) _ le_rfl).union (S.DD_good h)

/-- the near squares are joined -/
theorem Setup.near_step : (∀ x y, Cq c (S.Tr (JJ S f) (m + 4)) x y → Cq c (S.Q0 f h) x y) ∧
    ∀ v ∈ S.DD h, Cq c (S.Q0 f h) v (v * c) := by
  have hm' : 13 + 2 * m ≤ B := by omega
  refine S.layer (S.good_tr hm' _ le_rfl) (S.DD_good h) (fun v hv hv' => ?_) ?_
  · obtain ⟨y, g, e, hy, rfl, s, hs, h1, _⟩ := hv'
    exact S.DD_near h hy hv (h1 ▸ S.far_qs hm' _ hs)
  · rintro v ⟨x, b, hb, r, hv⟩ v' ⟨x', b', hb', r', hv'⟩ hc
    obtain ⟨y, g, e, hy, rfl⟩ := S.exists_cn v
    obtain ⟨y', g', e', hy', rfl⟩ := S.exists_cn v'
    have h1 := S.inv_conn (S.Fs (JJ S f) (m + 4)) (S.Fs_tr hm' _ le_rfl) hy hy' hc
    unfold Fs at h1
    rw [Zs_indep _ false (show 4 ≤ m + 4 by omega), Zs_indep (S.jj _ y') false (show 4 ≤ m + 4 by omega)] at h1
    obtain rfl := C.nn _ _ _ hb _ _ hb' _ _ _ _ _ _ _ hy hy' hv.symm hv'.symm h1
    obtain ⟨b2, hb2, q, h2⟩ := S.el_el hb hb' r r'
    have h3 : st y g e * el c b2 q = st y' g' e' := by
      rw [hv, hv', ← h2, mul_assoc, mul_inv_cancel_left]
    obtain ⟨u, hu, h4⟩ : ∃ u ⊆ Zs false (m + 4), y' = y * S.phi u := by
      refine ⟨symmDiff (cs c k t B y ∩ Zs false (m + 4)) (cs c k t B y' ∩ Zs false (m + 4)), fun i hi => ?_, ?_⟩
      · simp only [Finset.mem_symmDiff, Finset.mem_inter] at hi; tauto
      · unfold zr at h1
        rw [← S.phi_mul, ← mul_assoc, h1, mul_assoc, S.phi_self, mul_one]
    have h5 := S.near_distinct hm (S.DD_near h hy ⟨x, b, hb, r, hv⟩) hu hb2 (h3.trans (by rw [h4]))
    rw [h5] at h3
    cases q
    · exact .inl (by rw [← h3]; simp)
    · exact .inr (by rw [← h3]; simp)

/-- all far squares are joined, one after another -/
theorem Setup.far_steps [Finite (FarI c k t B m)] : ∃ Q, Good c Q ∧ (∀ x y, Cq c (S.Q0 f h) x y → Cq c Q x y) ∧
    ∀ τ : FarI c k t B m, ∀ a < 4, Cq c Q (st (S.rt τ.1.1 τ.1.2 (f τ) 0) (gpos k τ.1.2 0) true)
      (st (S.rt τ.1.1 τ.1.2 (f τ) a) (gpos k τ.1.2 0) true) := by
  classical
  have hm' : 13 + 2 * m ≤ B := by omega
  have := Fintype.ofFinite (FarI c k t B m)
  have key : ∀ T : Finset (FarI c k t B m), ∃ Q, Good c Q ∧ (∀ x y, Cq c (S.Q0 f h) x y → Cq c Q x y) ∧
      (∀ τ ∉ T, Dflt S τ.1.1 τ.1.2 (f τ) Q) ∧
      ∀ τ ∈ T, ∀ a < 4, Cq c Q (st (S.rt τ.1.1 τ.1.2 (f τ) 0) (gpos k τ.1.2 0) true)
        (st (S.rt τ.1.1 τ.1.2 (f τ) a) (gpos k τ.1.2 0) true) := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨S.Q0 f h, S.good0 hm C, fun _ _ h => h, fun τ _ => S.dflt0 hm C τ, by simp⟩
    | insert τ T hτ ih =>
      obtain ⟨Q, h1, h2, h3, h4⟩ := ih
      obtain ⟨Q', g1, g2, g3, g4⟩ := S.join_step hm' (S.chosen C τ) h1 (h3 τ hτ)
      refine ⟨Q', g1, fun x y h => g3 _ _ (h2 _ _ h), fun τ' hτ' => ?_, fun τ' hτ' a ha => ?_⟩
      · rw [Finset.mem_insert, not_or] at hτ'
        intro a ha u hu x e hx hv
        refine h3 τ' hτ'.2 a ha u hu x e hx ((g2 _ ?_).1 hv)
        rintro ⟨a', ha', u', hu', x', e', _, h5⟩
        have h6 := (st_inj (S.ci_cn (S.chosen C τ') _ _) (S.ci_cn (S.chosen C τ) _ _) h5).1
        have h7 := congrArg (S.zr AA) h6
        rw [S.ci_slice hm, S.ci_slice hm] at h7
        exact hτ'.1 (C.ff _ _ _ ha _ ha' h7)
      · rcases Finset.mem_insert.1 hτ' with rfl | hτ'
        · exact g4 a ha
        · exact g3 _ _ (h4 τ' hτ' a ha)
  obtain ⟨Q, h1, h2, _, h4⟩ := key Finset.univ
  exact ⟨Q, h1, h2, fun τ => h4 τ (Finset.mem_univ _)⟩

/-- **Everything is connected** -/
theorem Setup.all_joined [Finite (FarI c k t B m)] : ∃ Q, Good c Q ∧ ∀ v, Cq c Q v (v * c) ∧ Cq c Q v (v * rn) := by
  have hm' : 13 + 2 * m ≤ B := by omega
  obtain ⟨Q, hQ, h1, h2⟩ := S.far_steps hm C
  obtain ⟨n1, n2⟩ := S.near_step hm C
  refine ⟨Q, hQ, ?_⟩
  have htr : ∀ x y, Cq c (S.Tr (JJ S f) (m + 4)) x y → Cq c Q x y := fun x y h => h1 _ _ (n1 _ _ h)
  have clu : ∀ y, Cn y → ∀ w ⊆ Zs false (m + 4), Cc c Q y (y * S.phi w) :=
    fun y hy w hw g e g' e' => htr _ _ (S.cluster hm' _ hy hw g e g' e')
  -- circles
  have circ : ∀ y : P n, Cc c Q y y := by
    intro z g e g' e'
    obtain ⟨y, g0, e0, hy, hz⟩ := S.exists_cn (st z 0 true)
    have hz : z = y * d g0 e0 := by
      have : (d 0 true : P n) = 1 := by ext i; simp
      rw [st, this, mul_one] at hz; exact hz
    obtain ⟨a1, f1, e1⟩ := d_mul g0 g e0 e
    obtain ⟨a2, f2, e2⟩ := d_mul g0 g' e0 e'
    have := clu y hy ∅ (by simp) a1 f1 a2 f2
    rw [S.phi_empty, mul_one] at this
    rw [hz, st, st, mul_assoc, mul_assoc, e1, e2]; exact this
  have ctr : ∀ {y y' y'' : P n}, Cc c Q y y' → Cc c Q y' y'' → Cc c Q y y'' :=
    fun h h' g e g' e' => (h g e 0 true).trans (h' 0 true g' e')
  have csy : ∀ {y y' : P n}, Cc c Q y y' → Cc c Q y' y := fun h g e g' e' => (h g' e' g e).symm
  have cof : ∀ {y y' : P n} {g e g' e'}, Cq c Q (st y g e) (st y' g' e') → Cc c Q y y' :=
    fun h g e g' e' => ((circ _ g e _ _).trans h).trans (circ _ _ _ g' e')
  -- far squares
  have far : ∀ y, Cn y → ∀ g, Far n k g → ∀ e, Cc c Q y (y * mv c g e) := by
    intro y hy g hg e
    set u0 := cs c k t B y ∩ (Zs false (m + 4) \ mt k g) with hu0
    have hu1 : u0 ⊆ Zs false (m + 4) := fun i hi => by
      simp only [hu0, Finset.mem_inter, Finset.mem_sdiff] at hi; exact hi.2.1
    have hu2 : Disjoint u0 (mt k g) := Finset.disjoint_left.2 fun i hi h => by
      simp only [hu0, Finset.mem_inter, Finset.mem_sdiff] at hi; exact hi.2.2 h
    let τ : FarI c k t B m := ⟨(y * S.phi u0, g), S.cn_phi hy _, hg, fun i hi hi' => by
      simp only at hi ⊢
      rw [S.cs_phi y (hu1.trans (ZsB hm' _ le_rfl))] at hi
      simp only [hu0, Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_sdiff] at hi; tauto⟩
    have H := S.chosen C τ
    have hw : f τ ⊆ Zs false (m + 4) := (C.fsub τ).trans fun i hi => by
      simp only [Zs, Finset.mem_union, Finset.mem_Ico] at *; omega
    have r1 : ∀ a, Cc c Q (y * S.phi u0 * mu c g a) (S.rt τ.1.1 τ.1.2 (f τ) a) := fun a => clu _ (S.mu_cn H a) _ hw
    set a := (if e then 2 else 1) with ha
    have ha4 : a < 4 := by rw [ha]; split <;> omega
    have hmu : mu c g a = mv c g e := by
      cases e
      · simp [ha, mu, show Nat.testBit 1 1 = false by decide]
      · simp [ha, mu, show Nat.testBit 2 0 = false by decide, show Nat.testBit 2 1 = true by decide]
    have hmu0 : mu c g 0 = 1 := by simp [mu]
    have r2 : Cc c Q (y * S.phi u0) (y * S.phi u0 * mv c g e) := by
      have h3 := r1 0
      have h4 := r1 a
      rw [hmu0, mul_one] at h3
      rw [hmu] at h4
      exact ctr (ctr h3 (cof (h2 τ a ha4))) (csy h4)
    have r3 := clu _ (S.cn_mv hy hg e) _ hu1
    rw [mul_assoc, S.mv_phi hg e hu2, ← mul_assoc] at r3
    exact ctr (ctr (clu y hy _ hu1) r2) (csy r3)
  have far' : ∀ v, FarSt k v → Cq c Q v (v * c) := by
    rintro _ ⟨y, g, e, hy, hg, rfl⟩
    rw [st_c]; exact far y hy g hg e _ _ _ _
  -- the blocks used for near squares
  have zone : ∀ (z : P n) (q : ZMod n), z q = 0 → Nr n k B q → ∀ w ⊆ BB B m, Cc c Q z (z * S.phi w) := by
    intro z q hz hq w
    induction w using Finset.induction_on with
    | empty => intro _; rw [S.phi_empty, mul_one]; exact circ z
    | insert j w hj ih =>
      intro hw
      have hjB := hw (Finset.mem_insert_self j w)
      simp only [BB, Finset.mem_Ico] at hjB
      have hok : Okb B j := ⟨by omega, hjB.2⟩
      have h3 : z * S.phi (insert j w) = z * S.phi w * fl c k j := by
        rw [← S.phi_single hok, mul_assoc, S.phi_mul]; congr 2
        ext l; simp only [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
        constructor
        · rintro (rfl | h)
          · exact .inr ⟨rfl, hj⟩
          · exact .inl ⟨h, fun h' => hj (h' ▸ h)⟩
        · tauto
      rw [h3]
      refine ctr (ih ((Finset.subset_insert _ _).trans hw)) ?_
      have h0 : (z * S.phi w) q = 0 := by rw [Perm.mul_apply, S.nr_fix hq, hz]
      refine cof (g := gp n k j) (e := sd j) (g' := gp n k j) (e' := sd j) ?_
      rw [fl, ← st_c]
      apply far'
      have hγ := S.gapN_val (q := (j + 1) / 2) (by omega)
      rw [← gp] at hγ
      have b1 : k * 13 ≤ k * (2 * ((j + 1) / 2)) := Nat.mul_le_mul_left k (by omega)
      have b2 : k * (2 * ((j + 1) / 2)) ≤ k * B := Nat.mul_le_mul_left k (by omega)
      have b3 := S.big
      have hk := S.k2
      have hqn := ZMod.val_lt q
      unfold Nr at hq
      rw [Nat.mul_add] at b3 hq
      rw [← hγ] at b1 b2
      cases hs : sd j
      · refine S.far_st (i := gp n k j - (1 + q)) ?_ ?_ ?_
        · rw [st, Perm.mul_apply, d_false, show gp n k j - 1 - (gp n k j - (1 + q)) = q by ring, h0]
        · have : (1 + q).val = 1 + q.val ∨ (1 + q).val = 0 ∧ q.val + 1 = n := by
            by_cases h : q.val + 1 < n
            · left; rw [val_right (by rw [S.val_one]; omega), S.val_one]
            · right; refine ⟨?_, by omega⟩
              rw [ZMod.val_add, S.val_one, show 1 + q.val = n by omega, Nat.mod_self]
          rw [sub_val]; split <;> omega
        · have : (1 + q).val = 1 + q.val ∨ (1 + q).val = 0 ∧ q.val + 1 = n := by
            by_cases h : q.val + 1 < n
            · left; rw [val_right (by rw [S.val_one]; omega), S.val_one]
            · right; refine ⟨?_, by omega⟩
              rw [ZMod.val_add, S.val_one, show 1 + q.val = n by omega, Nat.mod_self]
          rw [sub_val]; split <;> omega
      · refine S.far_st (i := q - gp n k j) ?_ ?_ ?_
        · rw [st, Perm.mul_apply, d_true, add_sub_cancel, h0]
        · rw [sub_val]; split <;> omega
        · rw [sub_val]; split <;> omega
  -- all squares
  intro v
  obtain ⟨y, g, e, hy, rfl⟩ := S.exists_cn v
  refine ⟨?_, by rw [st_rn]; exact circ y g e g _⟩
  by_cases hg : Far n k g
  · exact far' _ ⟨y, g, e, hy, hg, rfl⟩
  · set u0 := cs c k t B y ∩ BB B m with hu0
    have hu1 : u0 ⊆ BB B m := Finset.inter_subset_right
    have hBI : BB B m ⊆ Finset.Ico 3 B := fun i hi => by simp only [BB, Finset.mem_Ico] at *; omega
    let x : NearI c k t B m := ⟨(y * S.phi u0, g), S.cn_phi hy _, hg, Finset.disjoint_left.2 fun i hi hi' => by
      simp only at hi
      rw [S.cs_phi y (hu1.trans hBI)] at hi
      simp only [hu0, Finset.mem_symmDiff, Finset.mem_inter] at hi; tauto⟩
    set w := symmDiff u0 (h x) with hw
    have hwB : w ⊆ BB B m := fun i hi => by
      have a1 := @hu1 i; have a2 := @C.hsub x i
      simp only [hw, Finset.mem_symmDiff] at hi; tauto
    have hv0 : S.vn x (h x) = st (y * S.phi w) g true := by
      show st (y * S.phi u0 * S.phi (h x)) g true = _
      rw [mul_assoc, S.phi_mul]
    have hD : st (y * S.phi w) g e ∈ S.DD h := by
      refine ⟨x, 0, by norm_num, !e, ?_⟩
      rw [hv0]
      cases e
      · simp [el, pm, st_rn]
      · simp [el, pm]
    have r1 := h1 _ _ (n2 _ hD)
    rw [st_c, mul_assoc, ← S.near_phi hg, ← mul_assoc] at r1
    have hk := S.k2
    have r2 := zone y 0 hy.1 (.inl (by simp; omega)) w hwB
    have r3 := zone (y * mv c g e) (mv c g e 0) (by
        have := congrArg (fun f : P n => f 0) (S.mv_mv g e)
        simp only [Perm.mul_apply, Perm.one_apply] at this
        rw [Perm.mul_apply, this, hy.1]) (by
        by_cases h0 : mv c g e 0 = 0
        · rw [h0]; exact .inl (by simp; omega)
        · exact S.near_sup hg (S.mv_ne' h0)) w hwB
    rw [st_c]
    exact ((r2 _ _ _ _).trans r1).trans (r3 _ _ _ _).symm

end FlipsK
