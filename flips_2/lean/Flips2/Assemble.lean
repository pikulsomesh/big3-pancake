import Flips2.Grow

/-!
# Gluing copies of a window along a tree
-/

namespace Flips2
open List

variable {m : ℕ} {B : Set Item} {T : Set (W × ℕ)} {b : Item → W} {tJ tK tN : List (ℕ × ℕ)} {n : ℕ}
variable {ι : Type*} {c : ι → W} {r : ι} {par : ι → ι} {ex en : ι → Item} {R : Vx → Vx → Prop} {Sp : Set W}

/-- the inside of the windows `k ∈ A` -/
def UA (m : ℕ) (c : ι → W) (A : Set ι) : Set Vx :=
  {v | ∃ k ∈ A, ∃ u ∈ Inn m (G (m + 2)), v = (c k * u.1, u.2)}

/-- unused six-sets of the windows in `A`, and the new six-sets -/
def Fam (m : ℕ) (B : Set Item) (b : Item → W) (tJ tK tN : List (ℕ × ℕ)) (n : ℕ) (c : ι → W) (r : ι) (par : ι → ι)
    (ex en : ι → Item) (A : Set ι) : Set (Port Vx) :=
  {d | (∃ k ∈ A, ∃ a ∈ B, Free r par ex en A k a ∧ d = Pt m b tJ tK c k a) ∨
    ∃ k ∈ A, k ≠ r ∧ d = Kp m b c par ex n tN k}

theorem pt_mul (r : ℕ) (y x : W) (p : ℕ) : pt r (y * x) p = (y * (pt r x p).1, (pt r x p).2) := by
  unfold pt; split <;> rfl
theorem pt_fst (r : ℕ) (x : W) (p : ℕ) : (pt r x p).1 = x := by unfold pt; split <;> rfl

theorem Pt_inj (hm : 4 ≤ m) (hw : Win m B T b tJ tK) (ht : Tree m B b c r par ex en) {k k' a a'} (ha : a ∈ B)
    (ha' : a' ∈ B) (h : Pt m b tJ tK c k a = Pt m b tJ tK c k' a') : k = k' ∧ a = a' := by
  have h0 := congrArg (fun d : Port Vx => (d.f 0).1) h
  simp only [Pt, port, pt_fst] at h0
  exact cell_unique hm hw ht ha ha' (x := wd a.z (a.t m) (c k * b a) 0) ⟨0, by omega, rfl⟩ ⟨0, by omega, h0⟩

theorem Kp_ne_Pt (ht : Tree m B b c r par ex en) {k k' a} (hk : k ≠ r) :
    Kp m b c par ex n tN k ≠ Pt m b tJ tK c k' a := by
  intro h
  rcases ht.side k hk with ⟨e, _, he, _⟩ | ⟨e, _, he, _⟩
  · have h1 := congrArg (fun d : Port Vx => (d.f 1).2.1) h
    simp [Kp, he, Pt, port, pt] at h1
  · have h1 := congrArg (fun d : Port Vx => (d.f 0).2.2) h
    simp [Kp, he, Pt, port, pt] at h1

/-- words outside all six-sets of a window are outside all joints -/
theorem outside (hm : 4 ≤ m) (hw : Win m B T b tJ tK) (ht : Tree m B b c r par ex en) {k x} (hx : x ∈ G (m + 2))
    (h : ¬ ∃ a ∈ B, InSet a.z (a.t m) (b a) x) {k'} (hk' : k' ≠ r) : ¬ JS m b c par ex k' (c k * x) := by
  intro hj
  have key : ∀ k1 a, a ∈ B → Cell m b c k1 a (c k * x) → False := by
    intro k1 a ha hc
    obtain ⟨g, hg, h1, h2⟩ := cell_G hm hw ha hc
    have : k1 = k := ht.cos _ _ (by
      have : (c k1)⁻¹ * c k = g * x⁻¹ := by rw [eq_mul_inv_iff_mul_eq, mul_assoc, h1]; group
      rw [this]; exact mul_mem hg (inv_mem hx))
    subst this
    exact h ⟨a, ha, by rwa [mul_left_cancel h1]⟩
  rcases js_cell hm ht hk' hj with h' | h'
  · exact key _ _ (ht.exB k' hk') h'
  · exact key _ _ (ht.enB k' hk') h'

section
variable (hm : 4 ≤ m) (hw : Win m B T b tJ tK) (ht : Tree m B b c r par ex en)
  (hR : Around R m T c (Ze m b c r par ex) (Zs m b c r par ex) Sp)
  (hS : ∀ k, ∀ x ∈ G (m + 2), c k * x ∈ Sp → ∃ a ∈ B, InSet a.z (a.t m) (b a) x)

include hm hw ht hR hS

theorem cluster (k : ι) : Robust R (UA m c {k}) {d | ∃ a ∈ B, d = Pt m b tJ tK c k a} := by
  refine hw.rob.image (fun u => (c k * u.1, u.2)) ?_ ?_ ?_ ?_
  · rintro _ _ (⟨x, g, hx, h1, h2⟩ | ⟨x, g, hx, h1, h2, h3⟩ | ⟨x, g, hx, h1⟩ | ⟨x, g, hx, h1⟩ | ⟨x, hx, h1⟩)
    · exact hR.bead k x hx g h1 (by omega)
    · exact hR.str k x hx g h1 h2 h3
    · have := hR.tl k x g h1; rwa [mul_assoc] at this
    · have := hR.tr k x g h1; rwa [mul_assoc] at this
    · refine ((hR.estr k x hx ?_).trans (hR.bead k x hx (m + 1) (by omega) le_rfl)).trans (hR.arc k x hx ?_ ?_)
      · rintro ⟨k', hk', _, hj⟩; exact outside hm hw ht hx h1 hk' hj
      · rintro ⟨k', hk', _, hj⟩; exact outside hm hw ht hx h1 hk' hj
      · exact fun h => h1 (hS k x hx h)
  · rintro ⟨f, ty⟩ _ ⟨f', ty'⟩ _ h
    simp only [Port.mk.injEq] at h ⊢
    refine ⟨funext fun p => ?_, h.2⟩
    have := congrFun h.1 p
    simp only [Function.comp_apply, Prod.mk.injEq, mul_right_inj] at this
    exact Prod.ext this.1 this.2
  · rintro v ⟨k', rfl, u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
  · intro d'
    have e : ∀ a, Pt m b tJ tK c k a = ⟨(fun u : Vx => (c k * u.1, u.2)) ∘ (port a.z (a.t m) (m + 1) (b a) (a.ty tJ tK)).f,
        (port a.z (a.t m) (m + 1) (b a) (a.ty tJ tK)).ty⟩ := by
      intro a
      simp only [Pt, port, Port.mk.injEq, and_true]
      funext p
      simp only [Function.comp_apply]
      rw [wd_mul, pt_mul]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, e a⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, (e a).symm⟩

omit hR hS ht in
theorem port_in_UA {k : ι} {a} (ha : a ∈ B) {A : Set ι} (hk : k ∈ A) (p : ℕ) :
    (Pt m b tJ tK c k a).f p ∈ UA m c A := by
  refine ⟨k, hk, pt (m + 1) (wd a.z (a.t m) (b a) p) p, ?_, ?_⟩
  · have := wd_mem hm (a := a) (hw.bm a ha) p
    unfold pt Inn
    split <;> simp [this] <;> omega
  · simp only [Pt, port]; rw [wd_mul, pt_mul]

/-- **Gluing along a tree.** -/
theorem Tree.robust (hT : TyOK tJ tN n)
    (hS2 : ∀ k, k ≠ r → (∃ e, ex k = .J e) → ∀ i < 3, ∀ a < 2,
      xw b c par ex k * (s 1 * s 2) ^ i * s m ^ (1 - n) * s (m + 2) ^ a ∉ Sp)
    {A : Set ι} (hA : Built r par A) :
    Robust R (UA m c A) (Fam m B b tJ tK tN n c r par ex en A) ∧ r ∈ A ∧ ∀ k ∈ A, k ≠ r → par k ∈ A := by
  classical
  induction hA with
  | root =>
    refine ⟨?_, rfl, fun k hk h => absurd hk h⟩
    have h := cluster hm hw ht hR hS r
    convert h using 1
    ext d
    constructor
    · rintro (⟨k, rfl, a, ha, _, rfl⟩ | ⟨k, rfl, h, _⟩)
      · exact ⟨a, ha, rfl⟩
      · exact absurd rfl h
    · rintro ⟨a, ha, rfl⟩
      exact .inl ⟨r, rfl, a, ha, ⟨fun k hk h => absurd hk h, fun h => h.1 rfl⟩, rfl⟩
  | @add A k _ hkA hpA ih =>
    obtain ⟨ih, hr, hpar⟩ := ih
    have hkr : k ≠ r := fun h => hkA (h ▸ hr)
    have hU : UA m c (insert k A) = UA m c A ∪ UA m c {k} := by
      ext v
      constructor
      · rintro ⟨k', rfl | hk', u, hu, rfl⟩
        · exact .inr ⟨k', rfl, u, hu, rfl⟩
        · exact .inl ⟨k', hk', u, hu, rfl⟩
      · rintro (⟨k', hk', u, hu, rfl⟩ | ⟨k', rfl, u, hu, rfl⟩)
        · exact ⟨k', .inr hk', u, hu, rfl⟩
        · exact ⟨k', .inl rfl, u, hu, rfl⟩
    refine ⟨?_, .inr hr, ?_⟩
    swap
    · rintro k' (rfl | hk') h
      · exact .inr hpA
      · exact .inr (hpar k' hk' h)
    rw [hU]
    have hKF : Kp m b c par ex n tN k ∉ Fam m B b tJ tK tN n c r par ex en A := by
      rintro (⟨k', _, a, ha, _, h⟩ | ⟨k', hk', hr', h⟩)
      · exact Kp_ne_Pt ht hkr h
      · -- equal new six-sets have equal joints
        have side : ∀ j, j ≠ r → JS m b c par ex j (((Kp m b c par ex n tN j).f 0).1) := by
          intro j hj
          rcases ht.side j hj with ⟨e, _, he, _⟩ | ⟨e, _, he, _⟩
          · refine ⟨0, by omega, n, hT.n2, 0, by omega, ?_⟩
            simp [Kp, he, port, pt_fst, wd, Item.t]
          · refine ⟨0, by omega, 0, by omega, 0, by omega, ?_⟩
            simp [Kp, he, wd]
        have side' : ∀ j, j ≠ r → Cell m b c (par j) (ex j) (((Kp m b c par ex n tN j).f 0).1) := by
          intro j hj
          rcases ht.side j hj with ⟨e, _, he, _⟩ | ⟨e, _, he, _⟩
          · have := hT.n2
            refine ⟨2 * n, by omega, ?_⟩
            simp [Kp, he, port, pt_fst, wd, Item.t, xw, show 2 * n / 4 = 0 by omega, show n % 2 = n by omega]
          · refine ⟨0, by omega, ?_⟩
            simp [Kp, he, wd, xw]
        have h1 := side' k hkr
        have h2 := side' k' hr'
        rw [← h] at h2
        obtain ⟨e1, e2⟩ := cell_unique hm hw ht (ht.exB k hkr) (ht.exB k' hr') h1 h2
        exact hkA (ht.u1 k k' hkr hr' e1 e2 ▸ hk')
    have hexF : Free r par ex en A (par k) (ex k) := by
      refine ⟨fun k' hk' hr' ⟨h1, h2⟩ => hkA (ht.u1 k' k hr' hkr h1 h2 ▸ hk'), fun ⟨h1, h2⟩ => ?_⟩
      exact ht.u2 (par k) k h1 hkr rfl h2.symm
    refine merge (s := Pt m b tJ tK c (par k) (ex k)) (t := Pt m b tJ tK c k (en k)) (k := Kp m b c par ex n tN k)
      (g := if (∃ e, ex k = .J e) then endG n else startG)
      ih (cluster hm hw ht hR hS k) (.inl ⟨_, hpA, _, ht.exB k hkr, hexF, rfl⟩) ⟨_, ht.enB k hkr, rfl⟩
      ?_ hKF ?_ ?_ ?_ ?_ ?_ ?_
    · rintro d (⟨k', hk', a, ha, _, rfl⟩ | ⟨k', _, hr', rfl⟩) ⟨a', ha', h⟩
      · exact hkA ((Pt_inj hm hw ht ha ha' h).1 ▸ hk')
      · exact Kp_ne_Pt ht hr' h
    · rintro ⟨a, _, h⟩; exact Kp_ne_Pt ht hkr h
    · exact fun p _ => port_in_UA hm hw (ht.exB k hkr) hpA p
    · exact fun p _ => port_in_UA hm hw (ht.enB k hkr) (Set.mem_singleton k) p
    · rcases ht.side k hkr with ⟨e, e', he, he'⟩ | ⟨e, e', he, he'⟩
      · simp only [Pt, port, Kp, he, he', Item.ty]
        rw [ite_eq_left ⟨e, rfl⟩]; exact hT.gad
      · simp only [Pt, port, Kp, he, he', Item.ty]
        rw [ite_eq_right (by rintro ⟨_, h⟩; cases h)]; exact gadL
    · rcases ht.side k hkr with ⟨e, e', he, he'⟩ | ⟨e, e', he, he'⟩
      · rw [ite_eq_left ⟨e, he⟩]; exact real_end hm hw ht hR hT.n2 hkr he (hS2 k hkr ⟨e, he⟩)
      · rw [ite_eq_right (by rintro ⟨_, h⟩; rw [he] at h; cases h)]; exact real_start hm hw ht hR hkr he
    · intro d
      constructor
      · rintro (⟨k', rfl | hk', a, ha, hf, rfl⟩ | ⟨k', rfl | hk', hr', rfl⟩)
        · refine .inr (.inl ⟨⟨a, ha, rfl⟩, fun h => hf.2 ⟨hkr, ?_⟩⟩)
          exact (Pt_inj hm hw ht ha (ht.enB _ hkr) h).2.symm
        · refine .inl ⟨.inl ⟨k', hk', a, ha, ⟨fun j hj => hf.1 j (.inr hj), hf.2⟩, rfl⟩, fun h => ?_⟩
          obtain ⟨h1, h2⟩ := Pt_inj hm hw ht ha (ht.exB k hkr) h
          exact hf.1 k (.inl rfl) hkr ⟨h1.symm, h2.symm⟩
        · exact .inr (.inr rfl)
        · refine .inl ⟨.inr ⟨k', hk', hr', rfl⟩, Kp_ne_Pt ht hr'⟩
      · rintro (⟨⟨k', hk', a, ha, hf, rfl⟩ | ⟨k', hk', hr', rfl⟩, hne⟩ | ⟨⟨a, ha, rfl⟩, hne⟩ | rfl)
        · refine .inl ⟨k', .inr hk', a, ha, ⟨?_, hf.2⟩, rfl⟩
          rintro j (rfl | hj) hjr ⟨h1, h2⟩
          · subst h1 h2; exact hne rfl
          · exact hf.1 j hj hjr ⟨h1, h2⟩
        · exact .inr ⟨k', .inr hk', hr', rfl⟩
        · refine .inl ⟨k, .inl rfl, a, ha, ⟨?_, fun h => hne (by rw [h.2])⟩, rfl⟩
          rintro j (rfl | hj) hjr ⟨h1, h2⟩
          · rw [h1] at hpA; exact hkA hpA
          · exact hkA (h1 ▸ hpar j hj hjr)
        · exact .inr ⟨k, .inl rfl, hkr, rfl⟩

omit hS in
/-- an unused six-set outside `Sp` can be closed -/
theorem Pt_closable {k a} (ha : a ∈ B) (hf : Free r par ex en Set.univ k a) (hg : Good (a.ty tJ tK) nu)
    (hsp : ∀ x, Cell m b c k a x → x ∉ Sp) : Closable R (Pt m b tJ tK c k a) := by
  refine ⟨hg, fun j hj => ?_⟩
  have hc : Cell m b c k a (wd a.z (a.t m) (c k * b a) (2 * j)) := ⟨2 * j, by omega, rfl⟩
  have e : wd a.z (a.t m) (c k * b a) (2 * j + 1) = wd a.z (a.t m) (c k * b a) (2 * j) := by
    unfold wd; rw [show (2 * j + 1) / 4 = 2 * j / 4 by omega, show (2 * j + 1) / 2 = 2 * j / 2 by omega]
  obtain ⟨g, hg, h1, h2⟩ := cell_G hm hw ha hc
  simp only [Pt, port, pt, e]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  have n1 : ∀ k', k' ≠ r → ¬ JS m b c par ex k' (c k * g) := fun k' hk' => by
    rw [← h1]; exact free_not_js hm hw ht ha hf hc hk'
  have h3 := hsp _ hc
  rw [h1] at h3 ⊢
  exact (((hR.estr k g hg fun ⟨k', hk', _, h⟩ => n1 k' hk' h).trans (hR.bead k g hg (m + 1) (by omega) le_rfl)).trans
    (hR.arc k g hg (fun ⟨k', hk', _, h⟩ => n1 k' hk' h) h3)).symm

omit hS in
/-- a new six-set outside `Sp` can be closed -/
theorem Kp_closable (hT : TyOK tJ tN n) {k} (hk : k ≠ r) (hsp : ∀ x, JS m b c par ex k x → x ∉ Sp) :
    Closable R (Kp m b c par ex n tN k) := by
  have ht' := trip_of hm ht hk
  rcases ht.side k hk with ⟨e, _, he, _⟩ | ⟨e, _, he, _⟩
  · have e1 : (Kp m b c par ex n tN k) = port (s 1 * s 2) (s (m + 2)) (m + 2) (xw b c par ex k * s m ^ n) tN := by
      unfold Kp; rw [he]
    rw [e1]
    refine ⟨hT.nN, fun j hj => ?_⟩
    have e : wd (s 1 * s 2) (s (m + 2)) (xw b c par ex k * s m ^ n) (2 * j + 1) =
        wd (s 1 * s 2) (s (m + 2)) (xw b c par ex k * s m ^ n) (2 * j) := by
      unfold wd; rw [show (2 * j + 1) / 4 = 2 * j / 4 by omega, show (2 * j + 1) / 2 = 2 * j / 2 by omega]
    have hj : JS m b c par ex k (wd (s 1 * s 2) (s (m + 2)) (xw b c par ex k * s m ^ n) (2 * j)) := by
      refine ⟨2 * j / 4, by omega, n, hT.n2, 2 * j / 2 % 2, by omega, ?_⟩
      have := ht'.zt
      rw [he] at this ⊢
      simp only [Item.z, Item.t, Item.o] at this ⊢
      unfold wd
      rw [mul_assoc (xw b c par ex k), ((show Commute (s 1 * s 2) (s m) from this).pow_pow (2 * j / 4) n).eq.symm]
      simp only [mul_assoc]
    obtain ⟨k', g, hg, h1⟩ := js_G hm hw ht hk hj
    simp only [port, pt, e]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have := hR.arc k' g hg (by rw [← h1]; exact fun h => zs_not_ze hm hw ht h ⟨k, hk, ⟨_, he⟩, hj⟩)
      (by rw [← h1]; exact hsp _ hj)
    rw [h1]; exact this.symm
  · have e1 : (Kp m b c par ex n tN k) = ⟨fun p => (wd (s 4 * s 5) (s 0) (xw b c par ex k) p,
        if p % 2 = 1 then (m + 1, false) else (1, false)), TS⟩ := by unfold Kp; rw [he]
    rw [e1]
    refine ⟨nuS, fun j hj => ?_⟩
    have e : wd (s 4 * s 5) (s 0) (xw b c par ex k) (2 * j + 1) = wd (s 4 * s 5) (s 0) (xw b c par ex k) (2 * j) := by
      unfold wd; rw [show (2 * j + 1) / 4 = 2 * j / 4 by omega, show (2 * j + 1) / 2 = 2 * j / 2 by omega]
    have hj : JS m b c par ex k (wd (s 4 * s 5) (s 0) (xw b c par ex k) (2 * j)) := by
      refine ⟨2 * j / 4, by omega, 0, by omega, 2 * j / 2 % 2, by omega, ?_⟩
      rw [he]; simp [wd, Item.z, Item.o]
    dsimp only
    rw [e, ite_eq_right (by omega), ite_eq_left (by omega)]
    exact hop_start hm hw ht hR hk he hj
end
end Flips2
