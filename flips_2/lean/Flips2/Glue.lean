import Mathlib.Tactic
import Mathlib.Logic.Relation

/-!
# Gluing networks

This file is independent of pancakes. A *network* is a relation `R` on a type `V`; two points are
connected when they are related by the equivalence relation `R` generates. A *port* is a family of
twelve points, numbered `0, …, 11`, together with a list of pairs of numbers, its *type*. The network
is *robust* for a set of ports when, whatever is plugged into the other ports, each port sees the
connections listed in its type. `merge` joins two robust networks through a finite gadget.
-/

namespace Flips2
open List

abbrev Conn {V : Type*} (R : V → V → Prop) := Relation.EqvGen R

namespace Conn
variable {V W : Type*} {R S : V → V → Prop}
theorem rfl' {x} : Conn R x x := Relation.EqvGen.refl _
theorem symm {x y} (h : Conn R x y) : Conn R y x := Relation.EqvGen.symm _ _ h
theorem trans {x y z} (h : Conn R x y) (h' : Conn R y z) : Conn R x z := Relation.EqvGen.trans _ _ _ h h'
theorem of {x y} (h : R x y) : Conn R x y := .rel _ _ h
theorem bind {f : V → W} {T : W → W → Prop} (h : ∀ x y, R x y → Conn T (f x) (f y)) {x y}
    (c : Conn R x y) : Conn T (f x) (f y) := by
  induction c with
  | rel _ _ e => exact h _ _ e
  | refl => exact rfl'
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
theorem lift (h : ∀ x y, R x y → Conn S x y) {x y} (c : Conn R x y) : Conn S x y :=
  bind (f := id) h c
theorem mono (h : ∀ x y, R x y → S x y) {x y} (c : Conn R x y) : Conn S x y :=
  lift (fun x y e => of (h x y e)) c
end Conn

/-- The relation given by a list of pairs. -/
def Rl {α : Type*} (l : List (α × α)) (a b : α) : Prop := (a, b) ∈ l

/-! ## A certified connectivity test on `0, …, n - 1` -/

def joinLab (lab : List ℕ) (e : ℕ × ℕ) : List ℕ :=
  let a := lab.getD e.1 0
  let b := lab.getD e.2 0
  lab.map fun v => if v = a then b else v

def labs (n : ℕ) (l : List (ℕ × ℕ)) : List ℕ := l.foldl joinLab (List.range n)

def small (n : ℕ) (l : List (ℕ × ℕ)) : Bool := l.all fun e => decide (e.1 < n) && decide (e.2 < n)

theorem labs_sound_aux {n : ℕ} (L : List (ℕ × ℕ)) : ∀ (l : List (ℕ × ℕ)) (lab : List ℕ),
    (∀ e ∈ l, e ∈ L) → small n l = true → lab.length = n →
    (∀ a < n, ∀ b < n, lab.getD a 0 = lab.getD b 0 → Conn (Rl L) a b) →
    ∀ a < n, ∀ b < n, (l.foldl joinLab lab).getD a 0 = (l.foldl joinLab lab).getD b 0 →
      Conn (Rl L) a b := by
  intro l
  induction l with
  | nil => intro lab _ _ _ h; exact h
  | cons e l ih =>
    intro lab hL hs hl h
    simp only [small, all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs
    refine ih (joinLab lab e) (fun e' h' => hL e' (mem_cons_of_mem _ h')) hs.2 (by simp [joinLab, hl]) ?_
    have key : ∀ a < n, (joinLab lab e).getD a 0 =
        if lab.getD a 0 = lab.getD e.1 0 then lab.getD e.2 0 else lab.getD a 0 := by
      intro a ha
      simp [joinLab, List.getD_eq_getElem?_getD, getElem?_map, List.getElem?_eq_getElem (hl ▸ ha : a < lab.length)]
    have he : Conn (Rl L) e.1 e.2 := .of (hL e mem_cons_self)
    intro a ha b hb hab
    rw [key a ha, key b hb] at hab
    split at hab <;> rename_i h1 <;> split at hab <;> rename_i h2
    · exact (h a ha _ hs.1.1 h1).trans (h b hb _ hs.1.1 h2).symm
    · exact ((h a ha _ hs.1.1 h1).trans he).trans (h _ hs.1.2 b hb hab)
    · exact ((h a ha _ hs.1.2 hab).trans he.symm).trans (h b hb _ hs.1.1 h2).symm
    · exact h a ha b hb hab

theorem labs_sound {n : ℕ} {l : List (ℕ × ℕ)} (hs : small n l = true) {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (labs n l).getD a 0 = (labs n l).getD b 0) : Conn (Rl l) a b := by
  refine labs_sound_aux l l (List.range n) (fun _ h => h) hs (by simp) ?_ a ha b hb h
  intro a ha b hb h
  simp [List.getD_eq_getElem?_getD, ha, hb] at h
  subst h; exact .rfl'

/-- Every point below `n` is joined to a point of `[lo, lo + 12)`, and the pairs of `t` are joined. -/
def okTest (n lo : ℕ) (l t : List (ℕ × ℕ)) : Bool :=
  let lab := labs n l
  small n l && small 12 t && decide (lo + 12 ≤ n) &&
  (t.all fun e => lab.getD (lo + e.1) 0 == lab.getD (lo + e.2) 0) &&
  (List.range n).all fun v => (List.range 12).any fun p => lab.getD v 0 == lab.getD (lo + p) 0

theorem okTest_sound {n lo : ℕ} {l t : List (ℕ × ℕ)} (h : okTest n lo l t = true) :
    (∀ e ∈ t, Conn (Rl l) (lo + e.1) (lo + e.2)) ∧ ∀ v < n, ∃ p < 12, Conn (Rl l) v (lo + p) := by
  simp only [okTest, small, Bool.and_eq_true, all_eq_true, any_eq_true, decide_eq_true_eq, beq_iff_eq,
    mem_range] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have h1' : small n l = true := by simpa [small] using h1
  refine ⟨fun e he => ?_, fun v hv => ?_⟩
  · have := h2 e he
    exact labs_sound h1' (by omega) (by omega) (h4 e he)
  · obtain ⟨p, hp, e⟩ := h5 v hv
    exact ⟨p, hp, labs_sound h1' hv (by omega) e⟩

/-! ## Ports and robust networks -/

structure Port (V : Type*) where
  f : ℕ → V
  ty : List (ℕ × ℕ)

/-- `E` is a good plug for type `t`: even without one connection of `t`, everything is connected. -/
def Good (t : List (ℕ × ℕ)) (E : ℕ → ℕ → Prop) : Prop :=
  ∀ e ∈ t, ∀ p < 12, ∀ q < 12, Conn (fun a b => Rl (t.erase e) a b ∨ E a b) p q

/-- The network with plugs in all ports except `i`. -/
def Plug {V : Type*} (R : V → V → Prop) (F : Set (Port V)) (E : Port V → ℕ → ℕ → Prop) (i : Port V)
    (u v : V) : Prop := R u v ∨ ∃ j ∈ F, j ≠ i ∧ ∃ p q, E j p q ∧ u = j.f p ∧ v = j.f q

def Robust {V : Type*} (R : V → V → Prop) (U : Set V) (F : Set (Port V)) : Prop :=
  ∀ E : Port V → ℕ → ℕ → Prop, ∀ i ∈ F, (∀ d ∈ F, d ≠ i → Good d.ty (E d)) →
    (∀ e ∈ i.ty, Conn (Plug R F E i) (i.f e.1) (i.f e.2)) ∧
    ∀ v ∈ U, ∃ p < 12, Conn (Plug R F E i) v (i.f p)

section
variable {V : Type*} {R R' : V → V → Prop} {U U' : Set V} {F F' : Set (Port V)}

theorem Robust.mono (h : Robust R U F) (hR : ∀ u v, R u v → Conn R' u v) : Robust R' U F := by
  intro E i hi hE
  have key : ∀ u v, Plug R F E i u v → Conn (Plug R' F E i) u v := by
    rintro u v (h | h)
    · exact (hR u v h).mono fun _ _ h => .inl h
    · exact .of (.inr h)
  exact ⟨fun e he => ((h E i hi hE).1 e he).lift key, fun v hv =>
    let ⟨p, hp, c⟩ := (h E i hi hE).2 v hv; ⟨p, hp, c.lift key⟩⟩

/-- The plug that joins `2j` to `2j + 1`. -/
def nu (a b : ℕ) : Prop := a % 2 = 0 ∧ b = a + 1 ∧ a < 12

/-- A port can be closed in `R` by the plug `nu`. -/
def Closable (R : V → V → Prop) (d : Port V) : Prop :=
  Good d.ty nu ∧ ∀ j < 6, Conn R (d.f (2 * j)) (d.f (2 * j + 1))

theorem Closable.nu {d : Port V} (h : Closable R d) {p q} (e : nu p q) : Conn R (d.f p) (d.f q) := by
  obtain ⟨h1, rfl, h3⟩ := e
  have := h.2 (p / 2) (by omega)
  rwa [show 2 * (p / 2) = p by omega] at this

theorem Robust.sub (h : Robust R U F) (hF : F' ⊆ F) (hc : ∀ d ∈ F, d ∉ F' → Closable R d) :
    Robust R U F' := by
  classical
  intro E i hi hE
  let E' : Port V → ℕ → ℕ → Prop := fun d => if d ∈ F' then E d else Flips2.nu
  have hE' : ∀ d ∈ F, d ≠ i → Good d.ty (E' d) := by
    intro d hd hdi
    by_cases h' : d ∈ F'
    · simpa [E', h'] using hE d h' hdi
    · simpa [E', h'] using (hc d hd h').1
  have key : ∀ u v, Plug R F E' i u v → Conn (Plug R F' E i) u v := by
    rintro u v (h | ⟨j, hj, hne, p, q, e, rfl, rfl⟩)
    · exact .of (.inl h)
    · by_cases h' : j ∈ F'
      · simp only [E', h', ite_true] at e
        exact .of (.inr ⟨j, h', hne, p, q, e, rfl, rfl⟩)
      · simp only [E', h', ite_false] at e
        exact ((hc j hj h').nu e).mono fun _ _ h => .inl h
  exact ⟨fun e he => ((h E' i (hF hi) hE').1 e he).lift key, fun v hv =>
    let ⟨p, hp, c⟩ := (h E' i (hF hi) hE').2 v hv; ⟨p, hp, c.lift key⟩⟩

/-- If every port can be closed, the closed network is connected. -/
theorem Robust.total (h : Robust R U F) (hc : ∀ d ∈ F, Closable R d) {i} (hi : i ∈ F) (hne : i.ty ≠ [])
    {u v} (hu : u ∈ U) (hv : v ∈ U) : Conn R u v := by
  have key : ∀ u v, Plug R F (fun _ => Flips2.nu) i u v → Conn R u v := by
    rintro u v (h | ⟨j, hj, hne, p, q, e, rfl, rfl⟩)
    · exact .of h
    · exact (hc j hj).nu e
  obtain ⟨h1, h2⟩ := h (fun _ => Flips2.nu) i hi (fun d hd _ => (hc d hd).1)
  obtain ⟨p, hp, c1⟩ := h2 u hu
  obtain ⟨q, hq, c2⟩ := h2 v hv
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
  have : Conn R (i.f p) (i.f q) := by
    refine Conn.bind (f := i.f) ?_ ((hc i hi).1 e he p hp q hq)
    rintro a b (h | h)
    · exact (h1 (a, b) (List.mem_of_mem_erase h)).lift key
    · exact (hc i hi).nu h
  exact ((c1.lift key).trans this).trans (c2.lift key).symm

theorem Robust.mapPort (h : Robust R U F) (φ : Port V → Port V) (hty : ∀ d ∈ F, (φ d).ty = d.ty)
    (hinj : ∀ d ∈ F, ∀ d' ∈ F, φ d = φ d' → d = d')
    (hf : ∀ d ∈ F, ∀ p, Conn R (d.f p) ((φ d).f p)) : Robust R U (φ '' F) := by
  rintro E _ ⟨i, hi, rfl⟩ hE
  have key : ∀ u v, Plug R F (fun d => E (φ d)) i u v → Conn (Plug R (φ '' F) E (φ i)) u v := by
    rintro u v (h | ⟨j, hj, hne, p, q, e, rfl, rfl⟩)
    · exact .of (.inl h)
    · refine (((hf j hj p).mono fun _ _ h => .inl h).trans (.of (.inr ?_))).trans
        ((hf j hj q).mono fun _ _ h => .inl h).symm
      exact ⟨φ j, ⟨j, hj, rfl⟩, fun c => hne (hinj j hj i hi c), p, q, e, rfl, rfl⟩
  have hi' : ∀ p, Conn (Plug R (φ '' F) E (φ i)) (i.f p) ((φ i).f p) :=
    fun p => (hf i hi p).mono fun _ _ h => .inl h
  obtain ⟨h1, h2⟩ := h (fun d => E (φ d)) i hi (fun d hd hne => by
    have := hE (φ d) ⟨d, hd, rfl⟩ (fun c => hne (hinj d hd i hi c)); rwa [hty d hd] at this)
  refine ⟨fun e he => ?_, fun v hv => ?_⟩
  · rw [hty i hi] at he
    exact ((hi' _).symm.trans ((h1 e he).lift key)).trans (hi' _)
  · obtain ⟨p, hp, c⟩ := h2 v hv
    exact ⟨p, hp, (c.lift key).trans (hi' p)⟩

/-! ## Joining two robust networks -/

def sh (k : ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) := l.map fun e => (k + e.1, k + e.2)

theorem mem_sh {k a b l} : (a, b) ∈ sh k l ↔ ∃ p q, (p, q) ∈ l ∧ a = k + p ∧ b = k + q := by
  simp only [sh, List.mem_map, Prod.mk.injEq, Prod.exists]
  constructor <;> rintro ⟨p, q, h, h1, h2⟩ <;> exact ⟨p, q, h, h1.symm, h2.symm⟩

/-- The finite condition on a gadget with edges `g`. The ports have the numbers `0-11`, `12-23` and
`24-35`; their types are `s`, `t` and `k`. -/
def gadget (s t k g : List (ℕ × ℕ)) : Bool :=
  !s.isEmpty && !t.isEmpty && small 12 s && small 12 t && small 36 g &&
  okTest 36 24 (g ++ s ++ sh 12 t) k &&
  (s.all fun e => k.any fun f => okTest 36 24 (g ++ s.erase e ++ sh 12 t) (k.erase f)) &&
  (t.all fun e => k.any fun f => okTest 36 24 (g ++ s ++ sh 12 (t.erase e)) (k.erase f))

/-- The points of the three ports, numbered together. -/
def node (s t k : Port V) (a : ℕ) : V :=
  if a < 12 then s.f a else if a < 24 then t.f (a - 12) else k.f (a - 24)

theorem node_s {s t k : Port V} {p} (h : p < 12) : node s t k p = s.f p := by simp [node, h]
theorem node_t {s t k : Port V} {p} (h : p < 12) : node s t k (12 + p) = t.f p := by
  simp [node, show 12 + p < 24 by omega]
theorem node_k {s t k : Port V} {p} : node s t k (24 + p) = k.f p := by
  simp [node, show ¬ 24 + p < 12 by omega]

theorem project {N : Type*} {A : ℕ → ℕ → Prop} {B : N → N → Prop} (inc : ℕ → N) {E : ℕ → ℕ → Prop}
    (hA : ∀ a b, A a b → a < 12 ∧ b < 12)
    (hE : ∀ p q, p < 12 → q < 12 → Conn B (inc p) (inc q) → E p q) {x y : N}
    (h : Conn (fun x y => (∃ a b, A a b ∧ x = inc a ∧ y = inc b) ∨ B x y) x y) :
    ∀ p < 12, x = inc p → ∃ q < 12, Conn (fun a b => A a b ∨ E a b) p q ∧ Conn B (inc q) y := by
  have h' : Relation.ReflTransGen (fun x y =>
      ((∃ a b, A a b ∧ x = inc a ∧ y = inc b) ∨ B x y) ∨
      ((∃ a b, A a b ∧ y = inc a ∧ x = inc b) ∨ B y x)) x y := by
    induction h with
    | rel _ _ h => exact .single (.inl h)
    | refl => exact .refl
    | symm _ _ _ ih =>
      clear * - ih
      induction ih with
      | refl => exact .refl
      | tail _ h ih => exact .head h.symm ih
    | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  intro p hp hx
  subst hx
  clear h
  induction h' with
  | refl => exact ⟨p, hp, .rfl', .rfl'⟩
  | tail _ h ih =>
    obtain ⟨q, hq, c1, c2⟩ := ih
    rcases h with (⟨a, b, hab, rfl, rfl⟩ | h) | (⟨a, b, hab, rfl, rfl⟩ | h)
    · exact ⟨b, (hA _ _ hab).2, (c1.trans (.of (.inr (hE _ _ hq (hA _ _ hab).1 c2)))).trans (.of (.inl hab)), .rfl'⟩
    · exact ⟨q, hq, c1, c2.trans (.of h)⟩
    · exact ⟨a, (hA _ _ hab).1, (c1.trans (.of (.inr (hE _ _ hq (hA _ _ hab).2 c2)))).trans
        (Conn.of (.inl hab)).symm, .rfl'⟩
    · exact ⟨q, hq, c1, c2.trans (Conn.of h).symm⟩

/-- One half of `merge`: what a port `i ≠ s` of the network with `s` sees after joining. -/
theorem merge_half {FX FY : Set (Port V)} {UX UY : Set V} {s t k : Port V} {g : List (ℕ × ℕ)}
    {a0 b0 : ℕ}
    (hX : Robust R UX FX) (hY : Robust R UY FY) (hs : s ∈ FX) (ht : t ∈ FY)
    (hdis : ∀ d ∈ FX, d ∉ FY) (hkX : k ∉ FX) (hsU : ∀ p < 12, s.f p ∈ UX)
    (hsm : small 12 s.ty = true) (hne : s.ty ≠ [])
    (nd : ℕ → V) (hns : ∀ p < 12, nd (a0 + p) = s.f p) (hnt : ∀ p < 12, nd (b0 + p) = t.f p)
    (hnk : ∀ p, nd (24 + p) = k.f p) (ha0 : a0 + 12 ≤ 36) (hb0 : b0 + 12 ≤ 36)
    (hg : ∀ e ∈ g, Conn R (nd e.1) (nd e.2)) (htsm : small 12 t.ty = true)
    (hok : ∀ e ∈ s.ty, ∃ f ∈ k.ty,
      (∀ x ∈ k.ty.erase f, Conn (Rl (g ++ sh a0 (s.ty.erase e) ++ sh b0 t.ty)) (24 + x.1) (24 + x.2)) ∧
      ∀ v < 36, ∃ p < 12, Conn (Rl (g ++ sh a0 (s.ty.erase e) ++ sh b0 t.ty)) v (24 + p))
    {F' : Set (Port V)} (hF' : ∀ d, d ∈ F' ↔ (d ∈ FX ∧ d ≠ s) ∨ (d ∈ FY ∧ d ≠ t) ∨ d = k)
    (E : Port V → ℕ → ℕ → Prop) {i} (hi : i ∈ FX) (his : i ≠ s)
    (hE : ∀ d ∈ F', d ≠ i → Good d.ty (E d)) :
    (∀ e ∈ i.ty, Conn (Plug R F' E i) (i.f e.1) (i.f e.2)) ∧
    ∀ v ∈ UX ∪ UY, ∃ p < 12, Conn (Plug R F' E i) v (i.f p) := by
  classical
  have hik : i ≠ k := fun h => hkX (h ▸ hi)
  have hkF : k ∈ F' := (hF' k).2 (.inr (.inr rfl))
  have hR : ∀ {u v}, Conn R u v → Conn (Plug R F' E i) u v := fun h => h.mono fun _ _ h => .inl h
  simp only [small, all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsm htsm
  -- what `t` sees
  have hYF : ∀ d ∈ FY, d ≠ t → d ∈ F' ∧ d ≠ i := fun d hd hdt =>
    ⟨(hF' d).2 (.inr (.inl ⟨hd, hdt⟩)), fun h => hdis i hi (h ▸ hd)⟩
  have hYW : ∀ u v, Plug R FY E t u v → Conn (Plug R F' E i) u v := by
    rintro u v (h | ⟨j, hj, hjt, p, q, e, rfl, rfl⟩)
    · exact .of (.inl h)
    · exact .of (.inr ⟨j, (hYF j hj hjt).1, (hYF j hj hjt).2, p, q, e, rfl, rfl⟩)
  obtain ⟨hY1, hY2⟩ := hY E t ht fun d hd hdt => hE d (hYF d hd hdt).1 (hYF d hd hdt).2
  -- everything outside `s`, on the numbered points
  let B : ℕ → ℕ → Prop := fun a b => (a, b) ∈ g ++ sh b0 t.ty ∨ ∃ p q, E k p q ∧ a = 24 + p ∧ b = 24 + q
  have hB : ∀ a b, B a b → Conn (Plug R F' E i) (nd a) (nd b) := by
    rintro a b (h | ⟨p, q, h, rfl, rfl⟩)
    · rcases mem_append.1 h with h | h
      · exact hR (hg _ h)
      · obtain ⟨p, q, h', rfl, rfl⟩ := mem_sh.1 h
        have := htsm _ h'
        rw [hnt p this.1, hnt q this.2]
        exact (hY1 _ h').lift hYW
    · rw [hnk, hnk]; exact .of (.inr ⟨k, hkF, hik.symm, p, q, h, rfl, rfl⟩)
  let Es : ℕ → ℕ → Prop := fun p q => p < 12 ∧ q < 12 ∧ Conn B (a0 + p) (a0 + q)
  have total : ∀ e ∈ s.ty, ∀ u < 36, ∀ v < 36,
      Conn (fun x y => (∃ a b, Rl (s.ty.erase e) a b ∧ x = a0 + a ∧ y = a0 + b) ∨ B x y) u v := by
    intro e he u hu v hv
    obtain ⟨f, hf, h1, h2⟩ := hok e he
    have hle : ∀ x y, Rl (g ++ sh a0 (s.ty.erase e) ++ sh b0 t.ty) x y →
        ((∃ a b, Rl (s.ty.erase e) a b ∧ x = a0 + a ∧ y = a0 + b) ∨ B x y) := by
      intro x y h
      rcases mem_append.1 h with h | h
      · rcases mem_append.1 h with h | h
        · exact .inr (.inl (mem_append.2 (.inl h)))
        · obtain ⟨p, q, h', rfl, rfl⟩ := mem_sh.1 h
          exact .inl ⟨p, q, h', rfl, rfl⟩
      · exact .inr (.inl (mem_append.2 (.inr h)))
    obtain ⟨p, hp, c1⟩ := h2 u hu
    obtain ⟨q, hq, c2⟩ := h2 v hv
    refine ((c1.mono hle).trans ?_).trans (c2.mono hle).symm
    refine Conn.bind (f := fun p => 24 + p) ?_ (hE k hkF hik.symm f hf p hp q hq)
    rintro a b (h | h)
    · exact (h1 _ h).mono hle
    · exact .of (.inr (.inr ⟨a, b, h, rfl, rfl⟩))
  have proj : ∀ e ∈ s.ty, ∀ p < 12, ∀ v < 36,
      ∃ q < 12, Conn (fun a b => Rl (s.ty.erase e) a b ∨ Es a b) p q ∧ Conn B (a0 + q) v :=
    fun e he p hp v hv => project (B := B) (fun p => a0 + p)
      (fun a b h => hsm _ (List.mem_of_mem_erase h)) (fun p q hp hq c => ⟨hp, hq, c⟩)
      (total e he (a0 + p) (by omega) v hv) p hp rfl
  have hEs : Good s.ty Es := by
    intro e he p hp q hq
    obtain ⟨q', hq', c1, c2⟩ := proj e he p hp (a0 + q) (by omega)
    exact c1.trans (.of (.inr ⟨hq', hq, c2⟩))
  let E' : Port V → ℕ → ℕ → Prop := fun d => if d = s then Es else E d
  have hXF : ∀ d ∈ FX, d ≠ s → d ∈ F' := fun d hd h => (hF' d).2 (.inl ⟨hd, h⟩)
  have hXW : ∀ u v, Plug R FX E' i u v → Conn (Plug R F' E i) u v := by
    rintro u v (h | ⟨j, hj, hji, p, q, e, rfl, rfl⟩)
    · exact .of (.inl h)
    · by_cases h : j = s
      · subst h
        simp only [E', ite_true] at e
        rw [← hns p e.1, ← hns q e.2.1]
        exact Conn.bind (f := nd) hB e.2.2
      · simp only [E', h, ite_false] at e
        exact .of (.inr ⟨j, hXF j hj h, hji, p, q, e, rfl, rfl⟩)
  obtain ⟨hX1, hX2⟩ := hX E' i hi fun d hd hdi => by
    by_cases h : d = s
    · subst h; simpa [E'] using hEs
    · simpa [E', h] using hE d (hXF d hd h) hdi
  refine ⟨fun e he => (hX1 e he).lift hXW, ?_⟩
  have hX2' : ∀ v ∈ UX, ∃ p < 12, Conn (Plug R F' E i) v (i.f p) := fun v hv =>
    let ⟨p, hp, c⟩ := hX2 v hv; ⟨p, hp, c.lift hXW⟩
  rintro v (hv | hv)
  · exact hX2' v hv
  · obtain ⟨p, hp, c⟩ := hY2 v hv
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨q, hq, _, c2⟩ := proj e he 0 (by omega) (b0 + p) (by omega)
    obtain ⟨p', hp', c3⟩ := hX2' _ (hsU q hq)
    refine ⟨p', hp', (c.lift hYW).trans (Conn.trans ?_ c3)⟩
    rw [← hns q hq, ← hnt p hp]
    exact (Conn.bind (f := nd) hB c2).symm

/-- **Joining.** Two robust networks, joined at the ports `s` and `t` by a gadget with a new port `k`. -/
theorem merge {FX FY : Set (Port V)} {UX UY : Set V} {s t k : Port V} {g : List (ℕ × ℕ)}
    (hX : Robust R UX FX) (hY : Robust R UY FY) (hs : s ∈ FX) (ht : t ∈ FY)
    (hdis : ∀ d ∈ FX, d ∉ FY) (hkX : k ∉ FX) (hkY : k ∉ FY)
    (hsU : ∀ p < 12, s.f p ∈ UX) (htU : ∀ p < 12, t.f p ∈ UY)
    (hok : gadget s.ty t.ty k.ty g = true)
    (hg : ∀ e ∈ g, Conn R (node s t k e.1) (node s t k e.2))
    {F' : Set (Port V)} (hF' : ∀ d, d ∈ F' ↔ (d ∈ FX ∧ d ≠ s) ∨ (d ∈ FY ∧ d ≠ t) ∨ d = k) :
    Robust R (UX ∪ UY) F' := by
  simp only [gadget, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, all_eq_true,
    any_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hok
  have e0 : ∀ l, sh 0 l = l := fun l => by simp [sh]
  have hperm : ∀ {a b c : List (ℕ × ℕ)} {x y}, Conn (Rl (a ++ b ++ c)) x y → Conn (Rl (a ++ c ++ b)) x y := by
    intro a b c x y h
    refine h.mono fun x y h => ?_
    simp only [Rl, mem_append] at h ⊢; tauto
  intro E i hi hE
  rcases (hF' i).1 hi with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ | rfl
  · refine merge_half (a0 := 0) (b0 := 12) hX hY hs ht hdis hkX hsU h3 h1 (node s t k)
      (fun p hp => by rw [Nat.zero_add]; exact node_s hp) (fun p hp => node_t hp) (fun p => node_k)
      (by omega) (by omega) hg h4 ?_ hF' E hi1 hi2 hE
    intro e he
    obtain ⟨f, hf, h⟩ := h7 e he
    rw [e0]
    exact ⟨f, hf, okTest_sound h⟩
  · have := merge_half (a0 := 12) (b0 := 0) (F' := F') hY hX ht hs (fun d h h' => hdis d h' h) hkY htU h4 h2
      (node s t k) (fun p hp => node_t hp) (fun p hp => by rw [Nat.zero_add]; exact node_s hp)
      (fun p => node_k) (by omega) (by omega) hg h3 ?_ (fun d => by rw [hF' d]; tauto) E hi1 hi2 hE
    · rwa [Set.union_comm] at this
    intro e he
    obtain ⟨f, hf, h⟩ := h8 e he
    rw [e0]
    obtain ⟨a, b⟩ := okTest_sound h
    exact ⟨f, hf, fun x hx => hperm (a x hx), fun v hv => let ⟨p, hp, c⟩ := b v hv; ⟨p, hp, hperm c⟩⟩
  · -- the new port
    have hXF : ∀ d ∈ FX, d ≠ s → d ∈ F' ∧ d ≠ i := fun d hd h =>
      ⟨(hF' d).2 (.inl ⟨hd, h⟩), fun c => hkX (c ▸ hd)⟩
    have hYF : ∀ d ∈ FY, d ≠ t → d ∈ F' ∧ d ≠ i := fun d hd h =>
      ⟨(hF' d).2 (.inr (.inl ⟨hd, h⟩)), fun c => hkY (c ▸ hd)⟩
    have hXW : ∀ u v, Plug R FX E s u v → Conn (Plug R F' E i) u v := by
      rintro u v (h | ⟨j, hj, hjt, p, q, e, rfl, rfl⟩)
      · exact .of (.inl h)
      · exact .of (.inr ⟨j, (hXF j hj hjt).1, (hXF j hj hjt).2, p, q, e, rfl, rfl⟩)
    have hYW : ∀ u v, Plug R FY E t u v → Conn (Plug R F' E i) u v := by
      rintro u v (h | ⟨j, hj, hjt, p, q, e, rfl, rfl⟩)
      · exact .of (.inl h)
      · exact .of (.inr ⟨j, (hYF j hj hjt).1, (hYF j hj hjt).2, p, q, e, rfl, rfl⟩)
    obtain ⟨hX1, hX2⟩ := hX E s hs fun d hd hdt => hE d (hXF d hd hdt).1 (hXF d hd hdt).2
    obtain ⟨hY1, hY2⟩ := hY E t ht fun d hd hdt => hE d (hYF d hd hdt).1 (hYF d hd hdt).2
    simp only [small, all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3 h4
    have key : ∀ x y, Rl (g ++ s.ty ++ sh 12 t.ty) x y →
        Conn (Plug R F' E i) (node s t i x) (node s t i y) := by
      intro x y h
      rcases mem_append.1 h with h | h
      · rcases mem_append.1 h with h | h
        · exact (hg _ h).mono fun _ _ h => .inl h
        · rw [node_s (h3 _ h).1, node_s (h3 _ h).2]; exact (hX1 _ h).lift hXW
      · obtain ⟨p, q, h', rfl, rfl⟩ := mem_sh.1 h
        rw [node_t (h4 _ h').1, node_t (h4 _ h').2]; exact (hY1 _ h').lift hYW
    obtain ⟨c1, c2⟩ := okTest_sound h6
    refine ⟨fun e he => ?_, ?_⟩
    · have := (c1 e he).bind key; rwa [node_k, node_k] at this
    · rintro v (hv | hv)
      · obtain ⟨p, hp, c⟩ := hX2 v hv
        obtain ⟨q, hq, c'⟩ := c2 p (by omega)
        have := c'.bind key; rw [node_k, node_s hp] at this
        exact ⟨q, hq, (c.lift hXW).trans this⟩
      · obtain ⟨p, hp, c⟩ := hY2 v hv
        obtain ⟨q, hq, c'⟩ := c2 (12 + p) (by omega)
        have := c'.bind key; rw [node_k, node_t hp] at this
        exact ⟨q, hq, (c.lift hYW).trans this⟩
end
end Flips2
