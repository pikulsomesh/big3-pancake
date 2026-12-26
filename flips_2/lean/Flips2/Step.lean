import Flips2.Assemble

/-!
# From width `m + 2` to width `m + 3`
-/

namespace Flips2
open List

theorem Robust.enlarge {V : Type*} {R : V → V → Prop} {U U' : Set V} {F : Set (Port V)} (h : Robust R U F)
    (hU : ∀ v ∈ U', ∃ u ∈ U, Conn R v u) : Robust R U' F := by
  intro E i hi hE
  obtain ⟨h1, h2⟩ := h E i hi hE
  refine ⟨h1, fun v hv => ?_⟩
  obtain ⟨u, hu, c⟩ := hU v hv
  obtain ⟨p, hp, c'⟩ := h2 u hu
  exact ⟨p, hp, (c.mono fun _ _ h => .inl h).trans c'⟩

/-- the six-sets of a full window: one K-set, a J-set for each last letter, an L-set for each first letter -/
def Bfull (w : ℕ) : Set Item := {a | a = .K ∨ (∃ e, 1 ≤ e ∧ e ≤ w ∧ a = .J e) ∨ ∃ f, 1 ≤ f ∧ f ≤ w ∧ a = .L f}

/-- a window with all the six-sets needed for the induction -/
structure Full (m : ℕ) (T : Set (W × ℕ)) (b : Item → W) (tJ tK : List (ℕ × ℕ)) : Prop where
  win : Win m (Bfull (m + 2)) T b tJ tK
  J : ∀ e, 1 ≤ e → e ≤ m + 2 → b (.J e) (m + 2) = e
  L : ∀ f, 1 ≤ f → f ≤ m + 2 → b (.L f) 1 = f

variable {m : ℕ} {B : Set Item} {T : Set (W × ℕ)} {b : Item → W} {tJ tK tN : List (ℕ × ℕ)} {n : ℕ}
variable {ι : Type*} {c : ι → W} {r : ι} {par : ι → ι} {ex en : ι → Item}

theorem js_unique (hm : 4 ≤ m) (hw : Win m B T b tJ tK) (ht : Tree m B b c r par ex en) {k k' x} (hk : k ≠ r)
    (hk' : k' ≠ r) (h : JS m b c par ex k x) (h' : JS m b c par ex k' x) : k = k' := by
  rcases js_cell hm ht hk h with h | h <;> rcases js_cell hm ht hk' h' with h' | h'
  · obtain ⟨e1, e2⟩ := cell_unique hm hw ht (ht.exB k hk) (ht.exB k' hk') h h'
    exact ht.u1 k k' hk hk' e1 e2
  · obtain ⟨e1, e2⟩ := cell_unique hm hw ht (ht.exB k hk) (ht.enB k' hk') h h'
    exact absurd e2 (ht.u2 k' k hk' hk e1)
  · obtain ⟨e1, e2⟩ := cell_unique hm hw ht (ht.enB k hk) (ht.exB k' hk') h h'
    exact absurd e2.symm (ht.u2 k k' hk hk' e1.symm)
  · exact (cell_unique hm hw ht (ht.enB k hk) (ht.enB k' hk') h h').1

theorem cell_in (hm : 4 ≤ m) (hw : Win m B T b tJ tK) (ht : Tree m B b c r par ex en) {k k1 a x}
    (hx : x ∈ G (m + 2)) (ha : a ∈ B) (hc : Cell m b c k1 a (c k * x)) : InSet a.z (a.t m) (b a) x := by
  obtain ⟨g, hg, h1, h2⟩ := cell_G hm hw ha hc
  have : k1 = k := ht.cos _ _ (by
    have : (c k1)⁻¹ * c k = g * x⁻¹ := by rw [eq_mul_inv_iff_mul_eq, mul_assoc, h1]; group
    rw [this]; exact mul_mem hg (inv_mem hx))
  subst this
  rwa [mul_left_cancel h1]

theorem js_mul_o (hm : 4 ≤ m) (ht : Tree m B b c r par ex en) {k x} (hk : k ≠ r) (h : JS m b c par ex k x) :
    JS m b c par ex k (x * (ex k).o m) := by
  obtain ⟨i, hi, a, ha, e, he, rfl⟩ := h
  refine ⟨i, hi, a, ha, 1 - e, by omega, ?_⟩
  rcases two he with rfl | rfl
  · simp
  · simp [mul_assoc, (trip_of hm ht hk).o2]

theorem js_mul_t (hm : 4 ≤ m) (ht : Tree m B b c r par ex en) {k x} (hk : k ≠ r) (h : JS m b c par ex k x) :
    JS m b c par ex k (x * (ex k).t m) := by
  obtain ⟨i, hi, a, ha, e, he, rfl⟩ := h
  refine ⟨i, hi, 1 - a, by omega, e, he, ?_⟩
  have h1 := trip_of hm ht hk
  have : (ex k).o m ^ e * (ex k).t m = (ex k).t m * (ex k).o m ^ e :=
    ((show Commute _ _ from h1.t_o).pow_right e).eq.symm
  rw [mul_assoc _ _ ((ex k).t m), this]
  rcases two ha with rfl | rfl
  · simp [mul_assoc]
  · simp only [pow_one, Nat.sub_self, pow_zero, mul_one, ← mul_assoc]
    rw [mul_assoc _ ((ex k).t m) ((ex k).t m), h1.t2, mul_one]

/-- the exponent of the exchange can be read off at position `m` -/
theorem expo (hm : 4 ≤ m) {i i' a a' e e' : ℕ} (x : W) (ha : a < 2) (ha' : a' < 2)
    (h : x * (s 1 * s 2) ^ i * s m ^ a * s (m + 2) ^ e = x * (s 1 * s 2) ^ i' * s m ^ a' * s (m + 2) ^ e') :
    a = a' := by
  have fz : ∀ q j, 4 ≤ q → ((s 1 * s 2) ^ j : W) q = q := by
    intro q j hq
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, show s 2 q = q from s_ne (by omega) (by omega),
        show s 1 q = q from s_ne (by omega) (by omega), ih]
  have fo : ∀ j, (s (m + 2) ^ j : W) m = m := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ, Equiv.Perm.mul_apply, s_ne (by omega) (by omega), ih]
  have h1 := congrFun (congrArg (fun y : W => (y : ℕ → ℕ)) h) m
  simp only [Equiv.Perm.mul_apply, fo] at h1
  have h2 := x.injective h1
  rcases two ha with rfl | rfl <;> rcases two ha' with rfl | rfl
  · rfl
  · simp only [pow_zero, pow_one, Equiv.Perm.one_apply, s_l] at h2
    rw [fz _ _ (by omega), fz _ _ (by omega)] at h2; omega
  · simp only [pow_zero, pow_one, Equiv.Perm.one_apply, s_l] at h2
    rw [fz _ _ (by omega), fz _ _ (by omega)] at h2; omega
  · rfl

/-- **Growth.** Copies of a window, one for each last letter, joined along a tree, form a wider window. -/
theorem grow (hm : 4 ≤ m) (hw : Win m B T b tJ tK) (ht : Tree m B b c r par ex en) (hT : TyOK tJ tN n)
    (hnK : Good tK nu) (hKB : Item.K ∈ B) (hJ : ∀ k, k ≠ r → ∃ e, ex k = .J e) (hB : Built r par Set.univ)
    (hcG : ∀ k, c k ∈ G (m + 3)) (hcov : ∀ x ∈ G (m + 3), ∃ k, (c k)⁻¹ * x ∈ G (m + 2)) {k1 : ι} (hk1 : k1 ≠ r)
    (hL : ∀ f, 1 ≤ f → f ≤ m + 3 → ∃ k, ∃ f', Item.L f' ∈ B ∧ c k (b (.L f') 1) = f) :
    ∃ T' b', Full (m + 1) T' b' tK tN := by
  classical
  have : Nonempty ι := ⟨r⟩
  have hlast : ∀ e, 1 ≤ e → e ≤ m + 3 → ∃ k, c k (m + 3) = e := by
    intro e h1 h2
    obtain ⟨k, hk⟩ := hcov (Equiv.swap e (m + 3)) (fun i hi => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
    refine ⟨k, ?_⟩
    have := hk (m + 3) (.inr (by omega))
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.Perm.inv_eq_iff_eq] at this
    exact this.symm
  choose! kJ hkJ using hlast
  choose! kL fL hfL hkL using hL
  have hJ' : ∀ k, k ≠ r → ∃ e, en k = .J e := by
    intro k hk
    rcases ht.side k hk with ⟨_, e', _, h⟩ | ⟨_, _, h, _⟩
    · exact ⟨e', h⟩
    · obtain ⟨e, he⟩ := hJ k hk; rw [he] at h; cases h
  have hZs : ∀ x, x ∉ Zs m b c r par ex := by
    rintro x ⟨k, hk, ⟨f, hf⟩, _⟩
    obtain ⟨e, he⟩ := hJ k hk; rw [he] at hf; cases hf
  have freeK : ∀ k a, (∀ e, a ≠ .J e) → Free r par ex en Set.univ k a := by
    intro k a ha
    refine ⟨fun k' _ hk' ⟨_, h⟩ => ?_, fun ⟨h, h'⟩ => ?_⟩
    · obtain ⟨e, he⟩ := hJ k' hk'; exact ha e (by rw [← h, he])
    · obtain ⟨e, he⟩ := hJ' k h; exact ha e (by rw [← h', he])
  let b' : Item → W := fun a => match a with
    | .K => xw b c par ex k1 * s m ^ n
    | .J e => c (kJ e) * b .K
    | .L f => c (kL f) * b (.L (fL f))
  -- the kept six-sets are cells or the new six-set
  have old : ∀ a ∈ Bfull (m + 3), a ≠ .K → ∃ k a', a' ∈ B ∧ (∀ e, a' ≠ .J e) ∧ a.z = a'.z ∧ a.t (m + 1) = a'.t m ∧
      b' a = c k * b a' ∧ a.ty tK tN = a'.ty tJ tK := by
    rintro a (rfl | ⟨e, h1, h2, rfl⟩ | ⟨f, h1, h2, rfl⟩) h
    · exact absurd rfl h
    · exact ⟨kJ e, .K, hKB, by simp, rfl, rfl, rfl, rfl⟩
    · exact ⟨kL f, .L (fL f), hfL f h1 h2, by simp, rfl, rfl, rfl, rfl⟩
  have newK : ∀ x, InSet Item.K.z (Item.K.t (m + 1)) (b' .K) x ↔
      ∃ i < 3, ∃ e < 2, x = xw b c par ex k1 * (s 1 * s 2) ^ i * s m ^ n * s (m + 2) ^ e := by
    intro x
    have c1 : ∀ i, s m ^ n * (s 1 * s 2) ^ i = (s 1 * s 2) ^ i * s m ^ n := fun i =>
      ((show Commute (s 1 * s 2) (s m) from (trip_end (k := m + 2) hm le_rfl).zt).pow_pow i n).eq.symm
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨p / 4, by omega, p / 2 % 2, by omega, ?_⟩
      show xw b c par ex k1 * s m ^ n * (s 1 * s 2) ^ (p / 4) * s (m + 1 + 1) ^ (p / 2 % 2) = _
      rw [mul_assoc (xw b c par ex k1), c1]; simp only [mul_assoc]
    · rintro ⟨i, hi, e, he, rfl⟩
      refine ⟨4 * i + 2 * e + 0, by omega, ?_⟩
      rw [wd_num _ he (by omega)]
      show _ = xw b c par ex k1 * s m ^ n * (s 1 * s 2) ^ i * s (m + 1 + 1) ^ e
      rw [mul_assoc (xw b c par ex k1) (s m ^ n), c1]; simp only [mul_assoc]
  have hzto : ∀ k, k ≠ r → (ex k).z = s 1 * s 2 ∧ (ex k).t m = s m ∧ (ex k).o m = s (m + 2) := by
    intro k hk; obtain ⟨e, he⟩ := hJ k hk; rw [he]; exact ⟨rfl, rfl, rfl⟩
  have newK_js : ∀ x, InSet Item.K.z (Item.K.t (m + 1)) (b' .K) x → JS m b c par ex k1 x := by
    intro x hx
    obtain ⟨i, hi, e, he, rfl⟩ := (newK x).1 hx
    obtain ⟨h1, h2, h3⟩ := hzto k1 hk1
    exact ⟨i, hi, n, hT.n2, e, he, by rw [h1, h2, h3]⟩
  let Sp : Set W := {x | ∃ a ∈ Bfull (m + 3), InSet a.z (a.t (m + 1)) (b' a) x}
  let Z := Ze m b c r par ex
  have hSp : ∀ x ∈ Sp, (∃ k a, a ∈ B ∧ (∀ e, a ≠ .J e) ∧ Cell m b c k a x ∧
      ∃ a' ∈ Bfull (m + 3), a' ≠ .K ∧ b' a' = c k * b a ∧ a'.z = a.z ∧ a'.t (m + 1) = a.t m) ∨
      InSet Item.K.z (Item.K.t (m + 1)) (b' .K) x := by
    rintro x ⟨a, ha, hx⟩
    by_cases h : a = .K
    · subst h; exact .inr hx
    · obtain ⟨k, a', h1, h2, h3, h4, h5, _⟩ := old a ha h
      rw [h3, h4, h5] at hx
      exact .inl ⟨k, a', h1, h2, hx, a, ha, h, h5, h3, h4⟩
  have hSjs : ∀ x ∈ Sp, ∀ k, k ≠ r → JS m b c par ex k x →
      k = k1 ∧ InSet Item.K.z (Item.K.t (m + 1)) (b' .K) x := by
    intro x hx k hk hj
    rcases hSp x hx with ⟨k', a, ha, h1, h2, _⟩ | h
    · exact absurd hj (free_not_js hm hw ht ha (freeK k' a h1) h2 hk)
    · exact ⟨js_unique hm hw ht hk hk1 hj (newK_js x h), h⟩
  have hS2 : ∀ k, k ≠ r → ∀ i < 3, ∀ a < 2,
      xw b c par ex k * (s 1 * s 2) ^ i * s m ^ (1 - n) * s (m + 2) ^ a ∉ Sp := by
    intro k hk i hi a ha h
    obtain ⟨h1, h2, h3⟩ := hzto k hk
    have hn := hT.n2
    obtain ⟨rfl, h'⟩ := hSjs _ h k hk ⟨i, hi, 1 - n, by omega, a, ha, by rw [h1, h2, h3]⟩
    obtain ⟨i', _, e', _, h'⟩ := (newK _).1 h'
    have := expo hm _ (by omega) hT.n2 h'
    omega
  have hS : ∀ k, ∀ x ∈ G (m + 2), c k * x ∈ Sp → ∃ a ∈ B, InSet a.z (a.t m) (b a) x := by
    intro k x hx h
    rcases hSp _ h with ⟨k', a, ha, _, h2, _⟩ | h
    · exact ⟨a, ha, cell_in hm hw ht hx ha h2⟩
    · rcases js_cell hm ht hk1 (newK_js _ h) with h | h
      · exact ⟨_, ht.exB k1 hk1, cell_in hm hw ht hx (ht.exB k1 hk1) h⟩
      · exact ⟨_, ht.enB k1 hk1, cell_in hm hw ht hx (ht.enB k1 hk1) h⟩
  let T' : Set (W × ℕ) := {q | (∃ k, ∃ y, (y, q.2) ∈ T ∧ q.1 = c k * y) ∨ (q.2 = m + 1 ∧ q.1 ∈ Z)}
  have G23 : G (m + 2) ≤ G (m + 3) := G_mono (by omega)
  have hZG : ∀ x ∈ Z, x ∈ G (m + 3) := by
    rintro x ⟨k, hk, _, hj⟩
    obtain ⟨k', g, hg, rfl⟩ := js_G hm hw ht hk hj
    exact mul_mem (hcG k') (G23 hg)
  have hZo : ∀ x ∈ Z, x * s (m + 2) ∈ Z ∧ x * s m ∈ Z := by
    rintro x ⟨k, hk, he, hj⟩
    obtain ⟨h1, h2, h3⟩ := hzto k hk
    refine ⟨⟨k, hk, he, ?_⟩, ⟨k, hk, he, ?_⟩⟩
    · rw [← h3]; exact js_mul_o hm ht hk hj
    · rw [← h2]; exact js_mul_t hm ht hk hj
  have hTt : ∀ k, ∀ x ∈ G (m + 2), ∀ g ≤ m, (c k * x, g) ∈ T' → (x, g) ∈ T := by
    rintro k x hx g hg (⟨k', y, h1, h2⟩ | ⟨h1, _⟩)
    · have : k' = k := ht.cos _ _ (by
        have : (c k')⁻¹ * c k = y * x⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq, mul_assoc]; dsimp only at h2; rw [h2]; group
        rw [this]; exact mul_mem (hw.Tm _ _ h1).1 (inv_mem hx))
      subst this
      rwa [mul_left_cancel h2]
    · dsimp only at h1; omega
  let N := Net (m + 1) (G (m + 3) : Set W) T' Sp
  have hA : Around N m T c Z (Zs m b c r par ex) Sp := by
    have mG : ∀ k, ∀ x ∈ G (m + 2), c k * x ∈ G (m + 3) := fun k x hx => mul_mem (hcG k) (G23 hx)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun k x hx g h1 h2 => .of (.bead _ _ (mG k x hx) h1 h2)
    · exact fun k x hx g h1 h2 h3 => .of (.str _ _ (mG k x hx) h1 (by omega) fun h => h3 (hTt k x hx g h2 h))
    · exact fun k x g h => .of (.tl _ _ (mG k x (hw.Tm _ _ h).1) (.inl ⟨k, x, h, rfl⟩))
    · exact fun k x g h => .of (.tr _ _ (mG k x (hw.Tm _ _ h).1) (.inl ⟨k, x, h, rfl⟩))
    · refine fun k x hx h => .of (.str _ _ (mG k x hx) (by omega) (by omega) ?_)
      rintro (⟨k', y, h1, h2⟩ | ⟨_, h1⟩)
      · have := (hw.Tm _ _ h1).2.2.1; dsimp only at this; omega
      · exact h h1
    · exact fun y hy => .of (.tl _ _ (hZG y hy) (.inr ⟨rfl, hy⟩))
    · exact fun y hy => .of (.tr _ _ (hZG y hy) (.inr ⟨rfl, hy⟩))
    · exact fun k x hx _ h => .of (.arc _ (mG k x hx) h)
    · exact fun y hy => absurd hy (hZs y)
    · exact fun y hy => absurd hy (hZs y)
    · exact fun y hy => absurd hy (hZs y)
  have h0 := (Tree.robust hm hw ht hA hS hT (fun k hk _ => hS2 k hk) hB).1
  -- keep only the wanted six-sets
  let F1 : Set (Port Vx) := {d | ∃ a ∈ Bfull (m + 3), (a = .K ∧ d = Kp m b c par ex n tN k1) ∨
    ∃ k a', a' ∈ B ∧ (∀ e, a' ≠ .J e) ∧ a ≠ .K ∧ a.z = a'.z ∧ a.t (m + 1) = a'.t m ∧ b' a = c k * b a' ∧
      a.ty tK tN = a'.ty tJ tK ∧ d = Pt m b tJ tK c k a'}
  have h1 : Robust N (UA m c Set.univ) F1 := by
    refine h0.sub ?_ ?_
    · rintro d ⟨a, ha, ⟨_, rfl⟩ | ⟨k, a', h1, h2, _, _, _, _, _, rfl⟩⟩
      · exact .inr ⟨k1, trivial, hk1, rfl⟩
      · exact .inl ⟨k, trivial, a', h1, freeK k a' h2, rfl⟩
    · rintro d (⟨k, _, a, ha, hf, rfl⟩ | ⟨k, _, hk, rfl⟩) hd
      · refine Pt_closable hm hw ht hA ha hf ?_ ?_
        · cases a
          · exact hnK
          · exact hT.nJ
          · exact nuL
        · intro x hx hs
          rcases hSp x hs with ⟨k', a', h1, h2, h3, a2, h4, h5, h6, h7, h8⟩ | h
          · obtain ⟨rfl, rfl⟩ := cell_unique hm hw ht ha h1 hx h3
            obtain ⟨k3, a3, q1, q2, q3, q4, q5, q6⟩ := old a2 h4 h5
            have : c k3 * b a3 = c k * b a := by rw [← q5, h6]
            obtain ⟨rfl, rfl⟩ := cell_unique hm hw ht (k := k3) (k' := k) (x := c k * b a) q1 ha
              ⟨0, by omega, by rw [this]; simp [wd]⟩ ⟨0, by omega, by simp [wd]⟩
            exact hd ⟨a2, h4, .inr ⟨_, _, q1, q2, h5, q3, q4, q5, q6, rfl⟩⟩
          · exact free_not_js hm hw ht ha hf hx hk1 (newK_js x h)
      · refine Kp_closable hm hw ht hA hT hk ?_
        intro x hx hs
        obtain ⟨rfl, _⟩ := hSjs x hs k hk hx
        exact hd ⟨.K, .inl rfl, .inl ⟨rfl, rfl⟩⟩
  -- move the right ends to gap `m + 2`
  let φ : Port Vx → Port Vx := fun d =>
    ⟨fun p => if (d.f p).2 = (m + 1, false) then ((d.f p).1, m + 2, false) else d.f p, d.ty⟩
  have φfst : ∀ d p, ((φ d).f p).1 = (d.f p).1 := by intro d p; dsimp only [φ]; split <;> rfl
  have φP : ∀ k a a2, a2.z = a.z → a2.t (m + 1) = a.t m → b' a2 = c k * b a → a2.ty tK tN = a.ty tJ tK →
      φ (Pt m b tJ tK c k a) = port a2.z (a2.t (m + 1)) (m + 1 + 1) (b' a2) (a2.ty tK tN) := by
    intro k a a2 h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    simp only [φ, Pt, port, Port.mk.injEq, and_true]
    funext p
    unfold pt
    by_cases h : p % 2 = 1 <;> simp [h]
  have hKp : Kp m b c par ex n tN k1 = port Item.K.z (Item.K.t (m + 1)) (m + 1 + 1) (b' .K) tN := by
    obtain ⟨e, he⟩ := hJ k1 hk1
    unfold Kp; rw [he]; rfl
  have φK : φ (Kp m b c par ex n tN k1) = Kp m b c par ex n tN k1 := by
    rw [hKp]
    simp only [φ, port, Port.mk.injEq, and_true]
    funext p
    unfold pt
    by_cases h : p % 2 = 1 <;> simp [h]
  have K_js : ∀ p < 12, JS m b c par ex k1 ((Kp m b c par ex n tN k1).f p).1 := by
    intro p hp
    rw [hKp]; simp only [port, pt_fst]
    exact newK_js _ ⟨p, hp, rfl⟩
  have h2 := h1.mapPort φ (fun _ _ => rfl) (by
    rintro d ⟨a, ha, ⟨_, rfl⟩ | ⟨k, a', q1, q2, _, _, _, _, _, rfl⟩⟩ d' ⟨a2, ha2, ⟨_, rfl⟩ | ⟨k', a3, u1, u2, _, _, _, _, _, rfl⟩⟩ h
    · rfl
    · have := congrArg (fun d : Port Vx => (d.f 0).1) h
      simp only [φfst] at this
      refine absurd (K_js 0 (by omega)) (free_not_js hm hw ht u1 (freeK k' a3 u2) ?_ hk1)
      rw [this]; exact ⟨0, by omega, by simp only [Pt, port, pt_fst]⟩
    · have := congrArg (fun d : Port Vx => (d.f 0).1) h
      simp only [φfst] at this
      refine absurd (K_js 0 (by omega)) (free_not_js hm hw ht q1 (freeK k a' q2) ?_ hk1)
      rw [← this]; exact ⟨0, by omega, by simp only [Pt, port, pt_fst]⟩
    · have := congrArg (fun d : Port Vx => (d.f 0).1) h
      simp only [φfst, Pt, port, pt_fst] at this
      obtain ⟨rfl, rfl⟩ := cell_unique hm hw ht q1 u1 (x := wd a'.z (a'.t m) (c k * b a') 0)
        ⟨0, by omega, rfl⟩ ⟨0, by omega, this⟩
      rfl) (by
    rintro d ⟨a, ha, ⟨_, rfl⟩ | ⟨k, a', q1, q2, _, _, _, _, _, rfl⟩⟩ p
    · rw [φK]; exact .rfl'
    · dsimp only [φ]
      split
      swap
      · exact .rfl'
      rename_i hp
      have hf := freeK k a' q2
      have hc : Cell m b c k a' (wd a'.z (a'.t m) (c k * b a') (p % 12)) := ⟨p % 12, by omega, rfl⟩
      have hz3 : a'.z ^ 3 = 1 := by cases a' <;> exact cyc3 _
      have e : wd a'.z (a'.t m) (c k * b a') p = wd a'.z (a'.t m) (c k * b a') (p % 12) := by
        unfold wd
        rw [show p / 2 % 2 = p % 12 / 2 % 2 by omega]
        conv_lhs => rw [show p / 4 = 3 * (p / 12) + p % 12 / 4 by omega, pow_add, pow_mul, hz3, one_pow, one_mul]
      rw [← e] at hc
      have e1 : (Pt m b tJ tK c k a').f p = (wd a'.z (a'.t m) (c k * b a') p, m + 1, false) :=
        Prod.ext (by simp only [Pt, port, pt_fst]) hp
      rw [e1]
      dsimp only
      obtain ⟨g, hg, v1, _⟩ := cell_G hm hw q1 hc
      have hnz : c k * g ∉ Z := by
        rw [← v1]; rintro ⟨k', hk', _, hj⟩; exact free_not_js hm hw ht q1 hf hc hk' hj
      rw [v1]
      exact (hA.estr k g hg hnz).trans (hA.bead k g hg (m + 1) (by omega) le_rfl))
  refine ⟨T', b', ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- the switched squares
    rintro x g (⟨k, y, h1, h2⟩ | ⟨h1, h2⟩)
    · dsimp only at h1 h2; subst h2
      obtain ⟨g1, g2, g3, g4, g5⟩ := hw.Tm _ _ h1
      refine ⟨mul_mem (hcG k) (G23 g1), g2, by omega, .inl ⟨k, _, g4, by simp [mul_assoc]⟩,
        .inl ⟨k, _, g5, by simp [mul_assoc]⟩⟩
    · dsimp only at h1 h2; subst h1
      exact ⟨hZG x h2, by omega, le_rfl, .inr ⟨rfl, (hZo x h2).1⟩, .inr ⟨rfl, (hZo x h2).2⟩⟩
  · -- the words lie in the window
    intro a ha
    by_cases h : a = .K
    · subst h
      exact mul_mem (mul_mem (hcG _) (G23 (hw.bm _ (ht.exB k1 hk1)))) (pow_mem (s_mem (by omega) (by omega)) _)
    · obtain ⟨k, a', q1, _, _, _, q5, _⟩ := old a ha h
      rw [q5]; exact mul_mem (hcG k) (G23 (hw.bm _ q1))
  · -- different six-sets are disjoint
    have key : ∀ a ∈ Bfull (m + 3), ∀ a' ∈ Bfull (m + 3), a ≠ .K → a' ≠ .K → ∀ x,
        InSet a.z (a.t (m + 1)) (b' a) x → InSet a'.z (a'.t (m + 1)) (b' a') x → a = a' := by
      intro a ha a' ha' h h' x hx hx'
      rcases ha with rfl | ⟨e, u1, u2, rfl⟩ | ⟨f, u1, u2, rfl⟩
      · exact absurd rfl h
      · rcases ha' with rfl | ⟨e', v1, v2, rfl⟩ | ⟨f', v1, v2, rfl⟩
        · exact absurd rfl h'
        · have := (cell_unique hm hw ht (k := kJ e) (k' := kJ e') hKB hKB hx hx').1
          rw [← hkJ e u1 u2, this, hkJ e' v1 v2]
        · have := (cell_unique hm hw ht (k := kJ e) (k' := kL f') hKB (hfL f' v1 v2) hx hx').2; cases this
      · rcases ha' with rfl | ⟨e', v1, v2, rfl⟩ | ⟨f', v1, v2, rfl⟩
        · exact absurd rfl h'
        · have := (cell_unique hm hw ht (k := kL f) (k' := kJ e') (hfL f u1 u2) hKB hx hx').2; cases this
        · obtain ⟨w1, w2⟩ := cell_unique hm hw ht (k := kL f) (k' := kL f') (hfL f u1 u2) (hfL f' v1 v2) hx hx'
          rw [← hkL f u1 u2, w1, w2, hkL f' v1 v2]
    have key2 : ∀ a ∈ Bfull (m + 3), a ≠ .K → ∀ x, InSet a.z (a.t (m + 1)) (b' a) x →
        ¬ InSet Item.K.z (Item.K.t (m + 1)) (b' .K) x := by
      intro a ha h x hx hx'
      obtain ⟨k, a', q1, q2, q3, q4, q5, _⟩ := old a ha h
      rw [q3, q4, q5] at hx
      exact free_not_js hm hw ht q1 (freeK k a' q2) hx hk1 (newK_js x hx')
    intro a ha a' ha' x hx hx'
    by_cases h : a = .K <;> by_cases h' : a' = .K
    · rw [h, h']
    · subst h; exact absurd hx (key2 a' ha' h' x hx')
    · subst h'; exact absurd hx' (key2 a ha h x hx)
    · exact key a ha a' ha' h h' x hx hx'
  · -- robustness
    have h3 : φ '' F1 = {d | ∃ a ∈ Bfull (m + 1 + 2), d = port a.z (a.t (m + 1)) (m + 1 + 1) (b' a) (a.ty tK tN)} := by
      ext d
      constructor
      · rintro ⟨_, ⟨a, ha, ⟨rfl, rfl⟩ | ⟨k, a', _, _, _, q3, q4, q5, q6, rfl⟩⟩, rfl⟩
        · exact ⟨.K, ha, by rw [φK, hKp]; rfl⟩
        · exact ⟨a, ha, φP k a' a q3 q4 q5 q6⟩
      · rintro ⟨a, ha, rfl⟩
        by_cases h : a = .K
        · subst h; exact ⟨_, ⟨.K, ha, .inl ⟨rfl, rfl⟩⟩, by rw [φK, hKp]; rfl⟩
        · obtain ⟨k, a', q1, q2, q3, q4, q5, q6⟩ := old a ha h
          exact ⟨_, ⟨a, ha, .inr ⟨k, a', q1, q2, h, q3, q4, q5, q6, rfl⟩⟩, φP k a' a q3 q4 q5 q6⟩
    rw [h3] at h2
    refine h2.enlarge ?_
    -- every point inside the new window
    have right : ∀ x ∈ G (m + 3), ∃ u ∈ UA m c Set.univ, Conn N (x, m + 1, true) u := by
      intro x hx
      obtain ⟨k, hk⟩ := hcov x hx
      have ex : x = c k * ((c k)⁻¹ * x) := by group
      by_cases hz : x ∈ Z
      · have arc : ∀ y ∈ Z, y ∉ Sp → Conn N (y, m + 1, true) (y, 1, true) := fun y hy hs =>
          (Conn.of (.bead y (m + 1) (hZG y hy) (by omega) le_rfl)).trans (.of (.arc y (hZG y hy) hs))
        have mem : ∀ y ∈ G (m + 3), (y, 1, true) ∈ UA m c Set.univ := by
          intro y hy
          obtain ⟨k, hk⟩ := hcov y hy
          exact ⟨k, trivial, ((c k)⁻¹ * y, 1, true), ⟨hk, le_rfl, by simp, by simp, by simp; omega⟩, by simp⟩
        by_cases hs : x ∈ Sp
        · have hz' := (hZo x hz).2
          refine ⟨_, mem _ (hZG _ hz'), (Conn.trans (.of (.tr x m hx (.inr ⟨rfl, hz⟩))) (arc _ hz' ?_))⟩
          obtain ⟨k2, hk2, _, hj⟩ := hz
          obtain ⟨rfl, hK⟩ := hSjs x hs k2 hk2 hj
          obtain ⟨i, hi, e, he, rfl⟩ := (newK x).1 hK
          have c2 : s (m + 2) ^ e * s m = s m * s (m + 2) ^ e :=
            ((show Commute (s m) (s (m + 2)) from s_comm (by omega)).pow_right e).eq.symm
          have tn : s m ^ n * s m = s m ^ (1 - n) := by rcases two hT.n2 with rfl | rfl <;> simp
          rw [mul_assoc _ _ (s m), c2, ← mul_assoc, mul_assoc _ (s m ^ n) (s m), tn]
          exact hS2 k2 hk2 i hi e he
        · exact ⟨_, mem x hx, arc x hz hs⟩
      · refine ⟨(x, m + 1, false), ⟨k, trivial, ((c k)⁻¹ * x, m + 1, false),
          ⟨hk, by simp, by simp, by simp; omega, by simp⟩, by simp⟩, ?_⟩
        have := hA.estr k _ hk (by rw [← ex]; exact hz)
        rw [← ex] at this; exact this.symm
    rintro ⟨x, g, sd⟩ ⟨hx, h1, h2, h3, h4⟩
    dsimp only at hx h1 h2 h3 h4
    obtain ⟨k, hk⟩ := hcov x hx
    cases sd
    · by_cases hg : g = m + 2
      · subst hg
        obtain ⟨u, hu, c⟩ := right x hx
        exact ⟨u, hu, (Conn.of (.bead x (m + 1) hx (by omega) le_rfl)).symm.trans c⟩
      · exact ⟨_, ⟨k, trivial, ((c k)⁻¹ * x, g, false), ⟨hk, h1, by dsimp only; omega, h3, by simp⟩, by simp⟩, .rfl'⟩
    · by_cases hg : g = m + 1
      · subst hg; exact right x hx
      · have := h4 rfl
        exact ⟨_, ⟨k, trivial, ((c k)⁻¹ * x, g, true), ⟨hk, h1, by dsimp only; omega, by simp, fun _ => by dsimp only; omega⟩, by simp⟩, .rfl'⟩
  · intro e h1 h2
    show c (kJ e) (b .K (m + 3)) = e
    rw [hw.bm _ hKB (m + 3) (.inr (by omega)), hkJ e h1 h2]
  · intro f h1 h2
    exact hkL f h1 h2

end Flips2
