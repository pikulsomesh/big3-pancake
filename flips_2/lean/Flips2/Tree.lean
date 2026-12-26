import Flips2.Words

/-!
# Windows, and gluing copies of a window along a tree

`Win` says that the window network is robust for a list of six-sets. `Tree` describes copies
`c k * window` of it, each joined to its parent at one six-set. `Tree.robust` says that the glued
network is robust for the six-sets that are left over, and for one new six-set per joint.
-/

namespace Flips2
open List

inductive Item
  | K | J (e : ℕ) | L (f : ℕ)
deriving DecidableEq

namespace Item
def z : Item → W
  | L _ => s 4 * s 5
  | _ => s 1 * s 2
def t (m : ℕ) : Item → W
  | K => s (m + 1)
  | J _ => s m
  | L _ => s 2
/-- the exchange that leads to the neighbouring window -/
def o (m : ℕ) : Item → W
  | L _ => s 0
  | _ => s (m + 2)
def ty (tJ tK : List (ℕ × ℕ)) : Item → List (ℕ × ℕ)
  | K => tK
  | J _ => tJ
  | L _ => TL
end Item

theorem Item.z_mem {m} (hm : 4 ≤ m) (a : Item) : a.z ∈ G (m + 2) := by
  cases a <;> exact mul_mem (s_mem (by omega) (by omega)) (s_mem (by omega) (by omega))
theorem Item.t_mem {m} (hm : 4 ≤ m) (a : Item) : a.t m ∈ G (m + 2) := by
  cases a <;> exact s_mem (by omega) (by omega)

/-- the end of the outer arc of `x`: right end at gap `r`, left end at gap 1 -/
def pt (r : ℕ) (x : W) (a : ℕ) : Vx := if a % 2 = 1 then (x, r, false) else (x, 1, true)

def port (z t : W) (r : ℕ) (x : W) (ty : List (ℕ × ℕ)) : Port Vx := ⟨fun p => pt r (wd z t x p) p, ty⟩

/-- The inside of a window of width `m + 2`, and the outer arcs of the words outside `Sp`. -/
inductive Net (m : ℕ) (D : Set W) (T : Set (W × ℕ)) (Sp : Set W) : Vx → Vx → Prop
  | bead (x g) : x ∈ D → 1 ≤ g → g ≤ m → Net m D T Sp (x, g, true) (x, g + 1, false)
  | str (x g) : x ∈ D → 2 ≤ g → g ≤ m → (x, g) ∉ T → Net m D T Sp (x, g, false) (x, g, true)
  | tl (x g) : x ∈ D → (x, g + 1) ∈ T → Net m D T Sp (x, g + 1, false) (x * s (g + 2), g + 1, false)
  | tr (x g) : x ∈ D → (x, g + 1) ∈ T → Net m D T Sp (x, g + 1, true) (x * s g, g + 1, true)
  | arc (x) : x ∈ D → x ∉ Sp → Net m D T Sp (x, m + 1, false) (x, 1, true)

/-- the points inside the window -/
def Inn (m : ℕ) (D : Set W) : Set Vx :=
  {v | v.1 ∈ D ∧ 1 ≤ v.2.1 ∧ v.2.1 ≤ m + 1 ∧ (v.2.2 = false → 2 ≤ v.2.1) ∧ (v.2.2 = true → v.2.1 ≤ m)}

/-- A window of width `m + 2` with switched squares `T` and six-sets `a ∈ B` at the words `b a`. -/
structure Win (m : ℕ) (B : Set Item) (T : Set (W × ℕ)) (b : Item → W) (tJ tK : List (ℕ × ℕ)) : Prop where
  Tm : ∀ x g, (x, g) ∈ T → x ∈ G (m + 2) ∧ 2 ≤ g ∧ g ≤ m ∧ (x * s (g + 1), g) ∈ T ∧ (x * s (g - 1), g) ∈ T
  bm : ∀ a ∈ B, b a ∈ G (m + 2)
  dis : ∀ a ∈ B, ∀ a' ∈ B, ∀ x, InSet a.z (a.t m) (b a) x → InSet a'.z (a'.t m) (b a') x → a = a'
  rob : Robust (Net m (G (m + 2)) T {x | ∃ a ∈ B, InSet a.z (a.t m) (b a) x}) (Inn m (G (m + 2)))
    {d | ∃ a ∈ B, d = port a.z (a.t m) (m + 1) (b a) (a.ty tJ tK)}

theorem Robust.image {V V' : Type*} {R : V → V → Prop} {R' : V' → V' → Prop} {U : Set V} {F : Set (Port V)}
    (h : Robust R U F) (f : V → V') (hR : ∀ u v, R u v → Conn R' (f u) (f v))
    (hinj : ∀ d ∈ F, ∀ d' ∈ F, (⟨f ∘ d.f, d.ty⟩ : Port V') = ⟨f ∘ d'.f, d'.ty⟩ → d = d')
    {U' : Set V'} {F' : Set (Port V')} (hU : ∀ v ∈ U', ∃ u ∈ U, v = f u)
    (hF : ∀ d', d' ∈ F' ↔ ∃ d ∈ F, d' = ⟨f ∘ d.f, d.ty⟩) : Robust R' U' F' := by
  let φ : Port V → Port V' := fun d => ⟨f ∘ d.f, d.ty⟩
  intro E i' hi' hE
  obtain ⟨i, hi, rfl⟩ := (hF i').1 hi'
  have key : ∀ u v, Plug R F (fun d => E (φ d)) i u v → Conn (Plug R' F' E (φ i)) (f u) (f v) := by
    rintro u v (h | ⟨j, hj, hne, p, q, e, rfl, rfl⟩)
    · exact (hR u v h).mono fun _ _ h => .inl h
    · exact .of (.inr ⟨φ j, (hF _).2 ⟨j, hj, rfl⟩, fun c => hne (hinj j hj i hi c), p, q, e, rfl, rfl⟩)
  obtain ⟨h1, h2⟩ := h (fun d => E (φ d)) i hi
    (fun d hd hne => hE (φ d) ((hF _).2 ⟨d, hd, rfl⟩) (fun c => hne (hinj d hd i hi c)))
  refine ⟨fun e he => (h1 e he).bind key, fun v hv => ?_⟩
  obtain ⟨u, hu, rfl⟩ := hU v hv
  obtain ⟨p, hp, c⟩ := h2 u hu
  exact ⟨p, hp, c.bind key⟩

/-! ## Six-sets of a joint -/

section trip
variable {z t o : W} (h : Trip z t o)

theorem two {a : ℕ} (h : a < 2) : a = 0 ∨ a = 1 := by omega
theorem three {a : ℕ} (h : a < 3) : a = 0 ∨ a = 1 ∨ a = 2 := by omega

/-- the number, in the second six-set, of the partner of the word `(i, a)` -/
def qB (i a : ℕ) : ℕ := 4 * ((i + 2) % 3) + 2 * (1 - a)
theorem pB_eq (i a : ℕ) : pB i a = 12 + qB i a := by unfold pB qB; omega
theorem qB_lt {i a : ℕ} : qB i a + 1 < 12 := by unfold qB; omega

theorem wd_num (x : W) {i a e : ℕ} (ha : a < 2) (he : e < 2) :
    wd z t x (4 * i + 2 * a + e) = x * z ^ i * t ^ a := by
  unfold wd
  rw [show (4 * i + 2 * a + e) / 4 = i by omega, show (4 * i + 2 * a + e) / 2 % 2 = a by omega]

include h in
theorem partner (x : W) {i a e : ℕ} (hi : i < 3) (ha : a < 2) (he : e < 2) :
    wd z t (x * z * t * o) (qB i a + e) = x * z ^ i * t ^ a * o := by
  unfold qB
  rw [wd_num _ (by omega) he]
  have hz := h.z3; have ht := h.t2; have h1 := h.zt; have h2 := h.zo; have h3 := h.t_o
  have c1 : ∀ n, o * z ^ n = z ^ n * o := fun n => ((show Commute z o from h2).pow_left n).eq.symm
  have c2 : ∀ n, t * z ^ n = z ^ n * t := fun n => ((show Commute z t from h1).pow_left n).eq.symm
  have hz' : z * z ^ ((i + 2) % 3) = z ^ i := by
    rcases three hi with rfl | rfl | rfl
    · rw [← pow_succ']; exact hz
    · simp
    · simp [pow_two]
  have ht' : t * t ^ (1 - a) = t ^ a := by rcases two ha with rfl | rfl <;> simp [ht]
  have c3 : o * t ^ (1 - a) = t ^ (1 - a) * o := ((show Commute t o from h3).pow_left _).eq.symm
  calc x * z * t * o * z ^ ((i + 2) % 3) * t ^ (1 - a)
      = x * z * t * (o * z ^ ((i + 2) % 3)) * t ^ (1 - a) := by group
    _ = x * z * (t * z ^ ((i + 2) % 3)) * (o * t ^ (1 - a)) := by rw [c1]; group
    _ = x * (z * z ^ ((i + 2) % 3)) * (t * t ^ (1 - a)) * o := by rw [c2, c3]; group
    _ = _ := by rw [hz', ht']
end trip

/-! ## Trees of windows -/

variable {m : ℕ} {B : Set Item} {T : Set (W × ℕ)} {b : Item → W} {tJ tK tN : List (ℕ × ℕ)}

structure Tree {ι : Type*} (m : ℕ) (B : Set Item) (b : Item → W) (c : ι → W) (r : ι) (par : ι → ι)
    (ex en : ι → Item) : Prop where
  exB : ∀ k, k ≠ r → ex k ∈ B
  enB : ∀ k, k ≠ r → en k ∈ B
  side : ∀ k, k ≠ r → (∃ e e', ex k = .J e ∧ en k = .J e') ∨ (∃ f f', ex k = .L f ∧ en k = .L f')
  id : ∀ k, k ≠ r → c k * b (en k) = c (par k) * b (ex k) * (ex k).z * (ex k).t m * (ex k).o m
  u1 : ∀ k k', k ≠ r → k' ≠ r → par k = par k' → ex k = ex k' → k = k'
  u2 : ∀ k k', k ≠ r → k' ≠ r → par k' = k → ex k' ≠ en k
  cos : ∀ k k', (c k)⁻¹ * c k' ∈ G (m + 2) → k = k'

/-- sets of windows that can be built up from the root -/
inductive Built {ι : Type*} (r : ι) (par : ι → ι) : Set ι → Prop
  | root : Built r par {r}
  | add {A k} : Built r par A → k ∉ A → par k ∈ A → Built r par (insert k A)

section tree
variable {ι : Type*} {c : ι → W} {r : ι} {par : ι → ι} {ex en : ι → Item}

/-- the words of the six-set `a` in window `k` -/
def Cell (m : ℕ) (b : Item → W) (c : ι → W) (k : ι) (a : Item) (x : W) : Prop :=
  InSet a.z (a.t m) (c k * b a) x

/-- the first word of joint `k`, in the parent window -/
def xw (b : Item → W) (c : ι → W) (par : ι → ι) (ex : ι → Item) (k : ι) : W := c (par k) * b (ex k)

/-- the twelve words of joint `k` -/
def JS (m : ℕ) (b : Item → W) (c : ι → W) (par : ι → ι) (ex : ι → Item) (k : ι) (x : W) : Prop :=
  ∃ i < 3, ∃ a < 2, ∃ e < 2, x = xw b c par ex k * (ex k).z ^ i * (ex k).t m ^ a * (ex k).o m ^ e

/-- words with a switched square at gap `m + 1` -/
def Ze (m : ℕ) (b : Item → W) (c : ι → W) (r : ι) (par : ι → ι) (ex : ι → Item) : Set W :=
  {x | ∃ k, k ≠ r ∧ (∃ e, ex k = .J e) ∧ JS m b c par ex k x}
/-- words with a switched square at gap `1` -/
def Zs (m : ℕ) (b : Item → W) (c : ι → W) (r : ι) (par : ι → ι) (ex : ι → Item) : Set W :=
  {x | ∃ k, k ≠ r ∧ (∃ f, ex k = .L f) ∧ JS m b c par ex k x}

/-- What the surrounding network `R` must contain. -/
structure Around (R : Vx → Vx → Prop) (m : ℕ) (T : Set (W × ℕ)) (c : ι → W) (Ze Zs Sp : Set W) : Prop where
  bead : ∀ k, ∀ x ∈ G (m + 2), ∀ g, 1 ≤ g → g ≤ m + 1 → Conn R (c k * x, g, true) (c k * x, g + 1, false)
  str : ∀ k, ∀ x ∈ G (m + 2), ∀ g, 2 ≤ g → g ≤ m → (x, g) ∉ T → Conn R (c k * x, g, false) (c k * x, g, true)
  tl : ∀ k, ∀ x g, (x, g + 1) ∈ T → Conn R (c k * x, g + 1, false) (c k * x * s (g + 2), g + 1, false)
  tr : ∀ k, ∀ x g, (x, g + 1) ∈ T → Conn R (c k * x, g + 1, true) (c k * x * s g, g + 1, true)
  estr : ∀ k, ∀ x ∈ G (m + 2), c k * x ∉ Ze → Conn R (c k * x, m + 1, false) (c k * x, m + 1, true)
  eL : ∀ y ∈ Ze, Conn R (y, m + 1, false) (y * s (m + 2), m + 1, false)
  eR : ∀ y ∈ Ze, Conn R (y, m + 1, true) (y * s m, m + 1, true)
  arc : ∀ k, ∀ x ∈ G (m + 2), c k * x ∉ Zs → c k * x ∉ Sp → Conn R (c k * x, m + 2, false) (c k * x, 1, true)
  sarc : ∀ y ∈ Zs, Conn R (y, m + 2, false) (y, 1, false)
  sL : ∀ y ∈ Zs, Conn R (y, 1, false) (y * s 2, 1, false)
  sR : ∀ y ∈ Zs, Conn R (y, 1, true) (y * s 0, 1, true)

theorem wd_mem (hm : 4 ≤ m) {a : Item} {x : W} (hx : x ∈ G (m + 2)) (p : ℕ) : wd a.z (a.t m) x p ∈ G (m + 2) :=
  mul_mem (mul_mem hx (pow_mem (a.z_mem hm) _)) (pow_mem (a.t_mem hm) _)

theorem wd_mul (z t y x : W) (p : ℕ) : wd z t (y * x) p = y * wd z t x p := by simp [wd, mul_assoc]

/-- different six-sets have no word in common -/
theorem cell_unique (hm : 4 ≤ m) (hw : Win m B T b tJ tK) (ht : Tree m B b c r par ex en) {k k' a a' x}
    (ha : a ∈ B) (ha' : a' ∈ B) (h : Cell m b c k a x) (h' : Cell m b c k' a' x) : k = k' ∧ a = a' := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨q, hq, h'⟩ := h'
  rw [wd_mul, wd_mul] at h'
  have e : k = k' := by
    apply ht.cos
    have : (c k)⁻¹ * c k' = wd a.z (a.t m) (b a) p * (wd a'.z (a'.t m) (b a') q)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← h']; group
    rw [this]
    exact mul_mem (wd_mem hm (hw.bm a ha) p) (inv_mem (wd_mem hm (hw.bm a' ha') q))
  subst e
  exact ⟨rfl, hw.dis a ha a' ha' _ ⟨p, hp, rfl⟩ ⟨q, hq, mul_left_cancel h'⟩⟩

theorem trip_of (hm : 4 ≤ m) {k} (ht : Tree m B b c r par ex en) (hk : k ≠ r) :
    Trip (ex k).z ((ex k).t m) ((ex k).o m) := by
  rcases ht.side k hk with ⟨e, e', h, _⟩ | ⟨e, e', h, _⟩ <;> rw [h]
  · exact trip_end hm le_rfl
  · exact trip_start

theorem en_z (ht : Tree m B b c r par ex en) {k} (hk : k ≠ r) :
    (en k).z = (ex k).z ∧ (en k).t m = (ex k).t m ∧ (en k).ty tJ tK = (ex k).ty tJ tK := by
  rcases ht.side k hk with ⟨e, e', h, h'⟩ | ⟨e, e', h, h'⟩ <;> rw [h, h'] <;> exact ⟨rfl, rfl, rfl⟩

/-- the partner of the word `(i, a)` in the new window -/
theorem partner' (hm : 4 ≤ m) (ht : Tree m B b c r par ex en) {k} (hk : k ≠ r) {i a e} (hi : i < 3) (ha : a < 2)
    (he : e < 2) : wd (en k).z ((en k).t m) (c k * b (en k)) (qB i a + e) =
      xw b c par ex k * (ex k).z ^ i * (ex k).t m ^ a * (ex k).o m := by
  rw [ht.id k hk, (en_z (tJ := T0) (tK := T0) ht hk).1, (en_z (tJ := T0) (tK := T0) ht hk).2.1]
  exact partner (trip_of hm ht hk) _ hi ha he

theorem js_cell (hm : 4 ≤ m) (ht : Tree m B b c r par ex en) {k x} (hk : k ≠ r) (h : JS m b c par ex k x) :
    Cell m b c (par k) (ex k) x ∨ Cell m b c k (en k) x := by
  obtain ⟨i, hi, a, ha, e, he, rfl⟩ := h
  rcases two he with rfl | rfl
  · left; refine ⟨4 * i + 2 * a + 0, by omega, ?_⟩
    rw [wd_num _ ha (by omega)]; simp [xw]
  · right; refine ⟨qB i a + 0, by have := @qB_lt i a; omega, ?_⟩
    rw [partner' hm ht hk hi ha (by omega)]; simp

/-- six-sets that no joint inside `A` uses -/
def Free (r : ι) (par : ι → ι) (ex en : ι → Item) (A : Set ι) (k : ι) (a : Item) : Prop :=
  (∀ k' ∈ A, k' ≠ r → ¬ (par k' = k ∧ ex k' = a)) ∧ ¬ (k ≠ r ∧ en k = a)

theorem free_not_js (hm : 4 ≤ m) (hw : Win m B T b tJ tK) (ht : Tree m B b c r par ex en) {k a x}
    (ha : a ∈ B) (hf : Free r par ex en Set.univ k a) (h : Cell m b c k a x) {k'} (hk' : k' ≠ r) :
    ¬ JS m b c par ex k' x := by
  intro hj
  rcases js_cell hm ht hk' hj with h' | h'
  · obtain ⟨rfl, rfl⟩ := cell_unique hm hw ht ha (ht.exB k' hk') h h'
    exact hf.1 k' trivial hk' ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := cell_unique hm hw ht ha (ht.enB k' hk') h h'
    exact hf.2 ⟨hk', rfl⟩

theorem zs_not_ze (hm : 4 ≤ m) (hw : Win m B T b tJ tK) (ht : Tree m B b c r par ex en) {x}
    (h : x ∈ Zs m b c r par ex) : x ∉ Ze m b c r par ex := by
  rintro ⟨k, hk, ⟨e, he⟩, h2⟩
  obtain ⟨k', hk', ⟨f, hf⟩, h1⟩ := h
  have a1 : ∃ e', en k = .J e' := by
    rcases ht.side k hk with ⟨_, e', _, h⟩ | ⟨_, _, h, _⟩
    · exact ⟨e', h⟩
    · rw [he] at h; cases h
  have a2 : ∃ e', en k' = .L e' := by
    rcases ht.side k' hk' with ⟨_, _, h, _⟩ | ⟨_, e', _, h⟩
    · rw [hf] at h; cases h
    · exact ⟨e', h⟩
  obtain ⟨e', he'⟩ := a1
  obtain ⟨f', hf'⟩ := a2
  rcases js_cell hm ht hk h2 with h2 | h2 <;> rcases js_cell hm ht hk' h1 with h1 | h1
  · have := (cell_unique hm hw ht (ht.exB k hk) (ht.exB k' hk') h2 h1).2; rw [he, hf] at this; cases this
  · have := (cell_unique hm hw ht (ht.exB k hk) (ht.enB k' hk') h2 h1).2; rw [he, hf'] at this; cases this
  · have := (cell_unique hm hw ht (ht.enB k hk) (ht.exB k' hk') h2 h1).2; rw [he', hf] at this; cases this
  · have := (cell_unique hm hw ht (ht.enB k hk) (ht.enB k' hk') h2 h1).2; rw [he', hf'] at this; cases this

/-- the port of six-set `a` in window `k` -/
def Pt (m : ℕ) (b : Item → W) (tJ tK : List (ℕ × ℕ)) (c : ι → W) (k : ι) (a : Item) : Port Vx :=
  port a.z (a.t m) (m + 1) (c k * b a) (a.ty tJ tK)

/-- the port of the new six-set at joint `k` -/
def Kp (m : ℕ) (b : Item → W) (c : ι → W) (par : ι → ι) (ex : ι → Item) (n : ℕ) (tN : List (ℕ × ℕ)) (k : ι) :
    Port Vx :=
  match ex k with
  | .L _ => ⟨fun p => (wd (s 4 * s 5) (s 0) (xw b c par ex k) p, if p % 2 = 1 then (m + 1, false) else (1, false)), TS⟩
  | _ => port (s 1 * s 2) (s (m + 2)) (m + 2) (xw b c par ex k * s m ^ n) tN

end tree
end Flips2
