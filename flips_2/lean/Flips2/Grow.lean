import Flips2.Tree

/-!
# The glued network is robust
-/

namespace Flips2
open List

/-- Facts about the types: `tJ` is the type of the J-sets, `tN` that of the new six-sets. -/
structure TyOK (tJ tN : List (ℕ × ℕ)) (n : ℕ) : Prop where
  n2 : n < 2
  gad : gadget tJ tJ tN (endG n) = true
  nJ : Good tJ nu
  nN : Good tN nu

variable {m : ℕ} {B : Set Item} {T : Set (W × ℕ)} {b : Item → W} {tJ tK tN : List (ℕ × ℕ)} {n : ℕ}
variable {ι : Type*} {c : ι → W} {r : ι} {par : ι → ι} {ex en : ι → Item} {R : Vx → Vx → Prop} {Sp : Set W}

theorem cell_G (hm : 4 ≤ m) (hw : Win m B T b tJ tK) {k a x} (ha : a ∈ B) (h : Cell m b c k a x) :
    ∃ g ∈ G (m + 2), x = c k * g ∧ InSet a.z (a.t m) (b a) g := by
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨_, wd_mem hm (hw.bm a ha) p, wd_mul _ _ _ _ _, p, hp, rfl⟩

theorem js_G (hm : 4 ≤ m) (hw : Win m B T b tJ tK) (ht : Tree m B b c r par ex en) {k x} (hk : k ≠ r)
    (h : JS m b c par ex k x) : ∃ k', ∃ g ∈ G (m + 2), x = c k' * g := by
  rcases js_cell hm ht hk h with h | h
  · obtain ⟨g, hg, h, _⟩ := cell_G hm hw (ht.exB k hk) h; exact ⟨_, g, hg, h⟩
  · obtain ⟨g, hg, h, _⟩ := cell_G hm hw (ht.enB k hk) h; exact ⟨_, g, hg, h⟩

theorem pt_l (r x i a) : pt r x (4 * i + 2 * a + 0) = (x, 1, true) := by
  simp [pt, show (4 * i + 2 * a) % 2 = 0 by omega]
theorem pt_r (r x i a) : pt r x (4 * i + 2 * a + 1) = (x, r, false) := by
  simp [pt, show (4 * i + 2 * a + 1) % 2 = 1 by omega]
theorem pt_l' (r x i a) : pt r x (qB i a + 0) = (x, 1, true) := by
  simp [pt, show (qB i a) % 2 = 0 by unfold qB; omega]
theorem pt_r' (r x i a) : pt r x (qB i a + 1) = (x, r, false) := by
  simp [pt, show (qB i a + 1) % 2 = 1 by unfold qB; omega]

section
variable (hm : 4 ≤ m) (hw : Win m B T b tJ tK) (ht : Tree m B b c r par ex en)
  (hR : Around R m T c (Ze m b c r par ex) (Zs m b c r par ex) Sp)

/-- point `(i, a, e)` of the first port -/
theorem node_A {s t k : Port Vx} {j : ι} (hs : s = Pt m b tJ tK c (par j) (ex j)) {i a : ℕ} (hi : i < 3) (ha : a < 2) :
    node s t k (4 * i + 2 * a) = (xw b c par ex j * (ex j).z ^ i * (ex j).t m ^ a, 1, true) ∧
    node s t k (4 * i + 2 * a + 1) = (xw b c par ex j * (ex j).z ^ i * (ex j).t m ^ a, m + 1, false) := by
  subst hs
  rw [node_s (by omega), node_s (by omega)]
  unfold Pt port
  refine ⟨?_, ?_⟩
  · show pt _ (wd _ _ _ (4 * i + 2 * a + 0)) (4 * i + 2 * a + 0) = _
    rw [pt_l, wd_num _ ha (by omega)]; rfl
  · show pt _ (wd _ _ _ (4 * i + 2 * a + 1)) (4 * i + 2 * a + 1) = _
    rw [pt_r, wd_num _ ha (by omega)]; rfl

include hm ht in
theorem node_B {s t k : Port Vx} {j : ι} (hj : j ≠ r) (hs : t = Pt m b tJ tK c j (en j)) {i a : ℕ} (hi : i < 3)
    (ha : a < 2) :
    node s t k (pB i a) = (xw b c par ex j * (ex j).z ^ i * (ex j).t m ^ a * (ex j).o m, 1, true) ∧
    node s t k (pB i a + 1) = (xw b c par ex j * (ex j).z ^ i * (ex j).t m ^ a * (ex j).o m, m + 1, false) := by
  subst hs
  have := @qB_lt i a
  rw [pB_eq, node_t (by omega), add_assoc, node_t (by omega)]
  unfold Pt port
  refine ⟨?_, ?_⟩
  · show pt _ (wd _ _ _ (qB i a + 0)) (qB i a + 0) = _
    rw [pt_l', partner' hm ht hj hi ha (by omega)]
  · show pt _ (wd _ _ _ (qB i a + 1)) (qB i a + 1) = _
    rw [pt_r', partner' hm ht hj hi ha (by omega)]

include hm hw ht hR

/-- from the right end of an exchanged word round to the left end of its partner -/
theorem hop_end {k} (hk : k ≠ r) {e} (he : ex k = .J e) {y : W} (hy : JS m b c par ex k y)
    (hyt : JS m b c par ex k (y * s m)) (hsp : y * s m ∉ Sp) :
    Conn R (y, m + 2, false) (y * s m, 1, true) := by
  obtain ⟨k1, g1, hg1, h1⟩ := js_G hm hw ht hk hy
  obtain ⟨k2, g2, hg2, h2⟩ := js_G hm hw ht hk hyt
  have z1 : y ∈ Ze m b c r par ex := ⟨k, hk, ⟨e, he⟩, hy⟩
  have z2 : y * s m ∈ Ze m b c r par ex := ⟨k, hk, ⟨e, he⟩, hyt⟩
  have b1 := hR.bead k1 g1 hg1 (m + 1) (by omega) le_rfl
  have b2 := hR.bead k2 g2 hg2 (m + 1) (by omega) le_rfl
  have a2 := hR.arc k2 g2 hg2 (by rw [← h2]; exact fun h => zs_not_ze hm hw ht h z2) (by rw [← h2]; exact hsp)
  rw [← h1] at b1; rw [← h2] at b2 a2
  exact ((b1.symm.trans (hR.eR y z1)).trans b2).trans a2

theorem hop_start {k} (hk : k ≠ r) {f} (hf : ex k = .L f) {y : W} (hy : JS m b c par ex k y) :
    Conn R (y, 1, false) (y, m + 1, false) := by
  obtain ⟨k1, g1, hg1, h1⟩ := js_G hm hw ht hk hy
  have z1 : y ∈ Zs m b c r par ex := ⟨k, hk, ⟨f, hf⟩, hy⟩
  have b1 := hR.bead k1 g1 hg1 (m + 1) (by omega) le_rfl
  have e1 := hR.estr k1 g1 hg1 (by rw [← h1]; exact zs_not_ze hm hw ht z1)
  rw [← h1] at b1 e1
  exact ((hR.sarc y z1).symm.trans b1.symm).trans e1.symm

theorem real_end (hn : n < 2) {k} (hk : k ≠ r) {e} (he : ex k = .J e)
    (hsp : ∀ i < 3, ∀ a < 2, xw b c par ex k * (s 1 * s 2) ^ i * s m ^ (1 - n) * s (m + 2) ^ a ∉ Sp) :
    ∀ x ∈ endG n, Conn R (node (Pt m b tJ tK c (par k) (ex k)) (Pt m b tJ tK c k (en k)) (Kp m b c par ex n tN k) x.1)
      (node (Pt m b tJ tK c (par k) (ex k)) (Pt m b tJ tK c k (en k)) (Kp m b c par ex n tN k) x.2) := by
  have tr := trip_of hm ht hk
  have hz : (ex k).z = s 1 * s 2 := by rw [he]; rfl
  have htt : (ex k).t m = s m := by rw [he]; rfl
  have ho : (ex k).o m = s (m + 2) := by rw [he]; rfl
  have c1 : ∀ i, s m ^ n * (s 1 * s 2) ^ i = (s 1 * s 2) ^ i * s m ^ n := fun i => by
    have := tr.zt; rw [hz, htt] at this
    exact ((show Commute (s 1 * s 2) (s m) from this).pow_pow i n).eq.symm
  have c2 : s (m + 2) * s m = s m * s (m + 2) := by
    have := tr.t_o; rw [htt, ho] at this; exact this.symm
  have tn : s m ^ n * s m = s m ^ (1 - n) := by rcases two hn with rfl | rfl <;> simp
  -- the points of the new port
  have hK : ∀ i a, a < 2 → ∀ st tt : Port Vx,
      node st tt (Kp m b c par ex n tN k) (24 + 4 * i + 2 * a) =
        (xw b c par ex k * (s 1 * s 2) ^ i * s m ^ n * s (m + 2) ^ a, 1, true) ∧
      node st tt (Kp m b c par ex n tN k) (24 + 4 * i + 2 * a + 1) =
        (xw b c par ex k * (s 1 * s 2) ^ i * s m ^ n * s (m + 2) ^ a, m + 2, false) := by
    intro i a ha st tt
    have e1 : (Kp m b c par ex n tN k) = port (s 1 * s 2) (s (m + 2)) (m + 2) (xw b c par ex k * s m ^ n) tN := by
      unfold Kp; rw [he]
    have e2 : ∀ e < 2, wd (s 1 * s 2) (s (m + 2)) (xw b c par ex k * s m ^ n) (4 * i + 2 * a + e) =
        xw b c par ex k * (s 1 * s 2) ^ i * s m ^ n * s (m + 2) ^ a := by
      intro e he
      rw [wd_num _ ha he, mul_assoc (xw b c par ex k), c1]; simp only [mul_assoc]
    rw [show 24 + 4 * i + 2 * a = 24 + (4 * i + 2 * a + 0) by omega,
      show 24 + (4 * i + 2 * a + 0) + 1 = 24 + (4 * i + 2 * a + 1) by omega, node_k, node_k, e1]
    refine ⟨?_, ?_⟩
    · show pt _ (wd _ _ _ (4 * i + 2 * a + 0)) (4 * i + 2 * a + 0) = _
      rw [pt_l, e2 0 (by omega)]
    · show pt _ (wd _ _ _ (4 * i + 2 * a + 1)) (4 * i + 2 * a + 1) = _
      rw [pt_r, e2 1 (by omega)]
  have hJS : ∀ i < 3, ∀ a < 2, ∀ e < 2,
      JS m b c par ex k (xw b c par ex k * (s 1 * s 2) ^ i * s m ^ a * s (m + 2) ^ e) := by
    intro i hi a ha e he
    exact ⟨i, hi, a, ha, e, he, by rw [hz, htt, ho]⟩
  have hop : ∀ i < 3, ∀ a < 2, Conn R
      (xw b c par ex k * (s 1 * s 2) ^ i * s m ^ n * s (m + 2) ^ a, m + 2, false)
      (xw b c par ex k * (s 1 * s 2) ^ i * s m ^ (1 - n) * s (m + 2) ^ a, 1, true) := by
    intro i hi a ha
    have e : xw b c par ex k * (s 1 * s 2) ^ i * s m ^ n * s (m + 2) ^ a * s m =
        xw b c par ex k * (s 1 * s 2) ^ i * s m ^ (1 - n) * s (m + 2) ^ a := by
      have := ((show Commute (s (m + 2)) (s m) from c2).pow_left a).eq
      rw [mul_assoc _ _ (s m), this, ← mul_assoc, mul_assoc _ _ (s m), tn]
    have := hop_end hm hw ht hR hk he (hJS i hi n hn a ha)
      (by rw [e]; exact hJS i hi _ (by omega) a ha) (by rw [e]; exact hsp i hi a ha)
    rwa [e] at this
  have hAB : ∀ i < 3, ∀ a < 2, Conn R (xw b c par ex k * (s 1 * s 2) ^ i * s m ^ a, m + 1, false)
      (xw b c par ex k * (s 1 * s 2) ^ i * s m ^ a * s (m + 2), m + 1, false) := by
    intro i hi a ha
    refine hR.eL _ ⟨k, hk, ⟨e, he⟩, ?_⟩
    have := hJS i hi a ha 0 (by omega); simpa using this
  rintro ⟨x, y⟩ hx
  simp only [endG, mem_flatMap, mem_range, mem_cons, Prod.mk.injEq, not_mem_nil, or_false] at hx
  obtain ⟨i, hi, hx⟩ := hx
  have A := fun a (ha : a < 2) => node_A (b := b) (c := c) (par := par) (ex := ex) (j := k) (tJ := tJ) (tK := tK)
    (m := m) (t := Pt m b tJ tK c k (en k)) (k := Kp m b c par ex n tN k) rfl hi ha
  have Bb := fun a (ha : a < 2) => node_B (tJ := tJ) (tK := tK) hm ht (s := Pt m b tJ tK c (par k) (ex k))
    (k := Kp m b c par ex n tN k) hk rfl hi ha
  simp only [hz, htt, ho] at A Bb
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := (A 0 (by omega)).2; simp only [mul_zero, add_zero] at this
    dsimp only; rw [this, (Bb 0 (by omega)).2]; exact hAB i hi 0 (by omega)
  · have := (A 1 (by omega)).2; simp only [mul_one] at this
    dsimp only; rw [show 4 * i + 3 = 4 * i + 2 + 1 by omega, this, (Bb 1 (by omega)).2]
    exact hAB i hi 1 (by omega)
  · have := (hK i 0 (by omega) (Pt m b tJ tK c (par k) (ex k)) (Pt m b tJ tK c k (en k))).1
    simp only [mul_zero, add_zero, pow_zero, mul_one] at this
    dsimp only; rw [this, (A n hn).1]; exact .rfl'
  · have := (hK i 1 (by omega) (Pt m b tJ tK c (par k) (ex k)) (Pt m b tJ tK c k (en k))).1
    simp only [mul_one, pow_one] at this
    dsimp only; rw [this, (Bb n hn).1]; exact .rfl'
  · have := (hK i 0 (by omega) (Pt m b tJ tK c (par k) (ex k)) (Pt m b tJ tK c k (en k))).2
    simp only [mul_zero, add_zero] at this
    dsimp only; rw [this, (A (1 - n) (by omega)).1]
    have := hop i hi 0 (by omega); simpa using this
  · have := (hK i 1 (by omega) (Pt m b tJ tK c (par k) (ex k)) (Pt m b tJ tK c k (en k))).2
    simp only [mul_one] at this
    dsimp only; rw [show 24 + 4 * i + 3 = 24 + 4 * i + 2 + 1 by omega, this, (Bb (1 - n) (by omega)).1]
    have := hop i hi 1 (by omega); simpa using this

theorem real_start {k} (hk : k ≠ r) {f} (hf : ex k = .L f) :
    ∀ x ∈ startG, Conn R (node (Pt m b tJ tK c (par k) (ex k)) (Pt m b tJ tK c k (en k)) (Kp m b c par ex n tN k) x.1)
      (node (Pt m b tJ tK c (par k) (ex k)) (Pt m b tJ tK c k (en k)) (Kp m b c par ex n tN k) x.2) := by
  have tr := trip_of hm ht hk
  have hz : (ex k).z = s 4 * s 5 := by rw [hf]; rfl
  have htt : (ex k).t m = s 2 := by rw [hf]; rfl
  have ho : (ex k).o m = s 0 := by rw [hf]; rfl
  have c2 : s 0 * s 2 = s 2 * s 0 := by
    have := tr.t_o; rw [htt, ho] at this; exact this.symm
  have hK : ∀ i a, a < 2 → ∀ st tt : Port Vx,
      node st tt (Kp m b c par ex n tN k) (24 + 4 * i + 2 * a) =
        (xw b c par ex k * (s 4 * s 5) ^ i * s 0 ^ a, 1, false) ∧
      node st tt (Kp m b c par ex n tN k) (24 + 4 * i + 2 * a + 1) =
        (xw b c par ex k * (s 4 * s 5) ^ i * s 0 ^ a, m + 1, false) := by
    intro i a ha st tt
    have e1 : (Kp m b c par ex n tN k) = ⟨fun p => (wd (s 4 * s 5) (s 0) (xw b c par ex k) p,
        if p % 2 = 1 then (m + 1, false) else (1, false)), TS⟩ := by unfold Kp; rw [hf]
    rw [show 24 + 4 * i + 2 * a = 24 + (4 * i + 2 * a + 0) by omega,
      show 24 + (4 * i + 2 * a + 0) + 1 = 24 + (4 * i + 2 * a + 1) by omega, node_k, node_k, e1]
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [wd_num _ ha (by omega), ite_eq_right (by omega)]
    · dsimp only
      rw [wd_num _ ha (by omega), ite_eq_left (by omega)]
  have hJS : ∀ i < 3, ∀ a < 2, ∀ e < 2,
      JS m b c par ex k (xw b c par ex k * (s 4 * s 5) ^ i * s 2 ^ a * s 0 ^ e) := by
    intro i hi a ha e he
    exact ⟨i, hi, a, ha, e, he, by rw [hz, htt, ho]⟩
  have hop : ∀ i < 3, ∀ a < 2, Conn R
      (xw b c par ex k * (s 4 * s 5) ^ i * s 0 ^ a, 1, false)
      (xw b c par ex k * (s 4 * s 5) ^ i * s 2 * s 0 ^ a, m + 1, false) := by
    intro i hi a ha
    have e : xw b c par ex k * (s 4 * s 5) ^ i * s 0 ^ a * s 2 =
        xw b c par ex k * (s 4 * s 5) ^ i * s 2 * s 0 ^ a := by
      have := ((show Commute (s 0) (s 2) from c2).pow_left a).eq
      rw [mul_assoc _ _ (s 2), this, ← mul_assoc]
    have h0 := hJS i hi 0 (by omega) a ha
    have h1 := hJS i hi 1 (by omega) a ha
    simp only [pow_zero, mul_one, pow_one] at h0 h1
    have := hR.sL _ ⟨k, hk, ⟨f, hf⟩, h0⟩
    rw [e] at this
    exact this.trans (hop_start hm hw ht hR hk hf h1)
  have hAB : ∀ i < 3, ∀ a < 2, Conn R (xw b c par ex k * (s 4 * s 5) ^ i * s 2 ^ a, 1, true)
      (xw b c par ex k * (s 4 * s 5) ^ i * s 2 ^ a * s 0, 1, true) := by
    intro i hi a ha
    refine hR.sR _ ⟨k, hk, ⟨f, hf⟩, ?_⟩
    have := hJS i hi a ha 0 (by omega); simpa using this
  rintro ⟨x, y⟩ hx
  simp only [startG, mem_flatMap, mem_range, mem_cons, Prod.mk.injEq, not_mem_nil, or_false] at hx
  obtain ⟨i, hi, hx⟩ := hx
  have A := fun a (ha : a < 2) => node_A (b := b) (c := c) (par := par) (ex := ex) (j := k) (tJ := tJ) (tK := tK)
    (m := m) (t := Pt m b tJ tK c k (en k)) (k := Kp m b c par ex n tN k) rfl hi ha
  have Bb := fun a (ha : a < 2) => node_B (tJ := tJ) (tK := tK) hm ht (s := Pt m b tJ tK c (par k) (ex k))
    (k := Kp m b c par ex n tN k) hk rfl hi ha
  have K0 := hK i 0 (by omega) (Pt m b tJ tK c (par k) (ex k)) (Pt m b tJ tK c k (en k))
  have K1 := hK i 1 (by omega) (Pt m b tJ tK c (par k) (ex k)) (Pt m b tJ tK c k (en k))
  have A0 := A 0 (by omega)
  have A1 := A 1 (by omega)
  have B0 := Bb 0 (by omega)
  have B1 := Bb 1 (by omega)
  have H0 := hop i hi 0 (by omega)
  have H1 := hop i hi 1 (by omega)
  have I0 := hAB i hi 0 (by omega)
  have I1 := hAB i hi 1 (by omega)
  simp only [hz, htt, ho, mul_zero, add_zero, pow_zero, mul_one, pow_one] at A0 A1 B0 B1 K0 K1 H0 H1 I0 I1
  have q3 : ∀ q, q + 4 * i + 3 = q + 4 * i + 2 + 1 := fun q => by omega
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp only
  · rw [A0.1, B0.1]; exact I0
  · rw [A1.1, B1.1]; exact I1
  · rw [K0.2, A0.2]; exact .rfl'
  · rw [q3, K1.2, B0.2]; exact .rfl'
  · rw [K0.1, show 4 * i + 3 = 4 * i + 2 + 1 by omega, A1.2]; exact H0
  · rw [K1.1, B1.2]; exact H1
end
end Flips2
