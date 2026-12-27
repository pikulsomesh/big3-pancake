import OrderSix.Lists
import HexWords.Visits

/-! The three small groups of `lovasz/order6/ORDER6.md`, section 6.3, for which the Hamilton cycle is
written down. A certificate gives the table of a map from the numbers below `N` onto the group `G`. If
two numbers had the same value, one of a few words would be 1 in `G`, and further certificates exclude
this. So `G` has `N` elements, and a word that visits all numbers is a Hamilton cycle. -/

namespace OrderSix

open PathTheorem
open TheoremD (Invs)

/-- the field number `i` of a packed table -/
def fld (q t i : ℕ) : ℕ := Nat.mod (Nat.shiftRight t (Nat.mul q i)) (Nat.pow 2 q)

/-- a packed table: `N` numbers, `q` bits for each, their rows `rho` and the table `tab` -/
structure Tab where
  N : ℕ
  q : ℕ
  rho : ℕ
  tab : ℕ

/-- the entry for the number `x` and the letter `g` -/
def Tab.go (A : Tab) (x g : ℕ) : ℕ := fld A.q A.tab (Nat.add (Nat.mul 3 x) g)

def trows (r b T m : ℕ) (A : Tab) (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => true) (fun _ ih i S => pop b S fun k S =>
    walk r b T m k (fld r A.rho (Nat.div i 3)) [Nat.mod i 3] S fun y w S =>
      bif Nat.beq y (fld r A.rho (fld A.q A.tab i)) then
        List.rec (force (Nat.succ i) fun i => ih i S) (fun _ _ _ => false) w
      else false) n

lemma trows_succ (r b T m : ℕ) (A : Tab) (n i S : ℕ) : trows r b T m A (n + 1) i S =
    pop b S fun k S => walk r b T m k (fld r A.rho (Nat.div i 3)) [Nat.mod i 3] S fun y w S =>
      bif Nat.beq y (fld r A.rho (fld A.q A.tab i)) then
        List.rec (force (Nat.succ i) fun i => trows r b T m A n i S) (fun _ _ _ => false) w
      else false := rfl

/-- The table is a consequence of the relations `R`. -/
def tcheck (R : List (List ℕ)) (C : Cert) (A : Tab) : Bool :=
  bif defs C.r C.T C.nd then
    steps R C.r C.b C.T C.ns C.nd C.S fun m S =>
      bif Nat.beq (fld C.r A.rho 0) 0 then trows C.r C.b C.T m A (Nat.mul 3 A.N) 0 S else false
  else false

/-- a word with letters 0, 1, 2 from the digits of `n` to the base 3; the first digit 1 marks the end -/
def dec : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => bif Nat.ble n 1 then [] else Nat.mod n 3 :: dec f (Nat.div n 3)

def Tab.follow (A : Tab) : List ℕ → ℕ → ℕ
  | [], x => x
  | g :: w, x => force (A.go x g) fun y => A.follow w y

/-- The table consists of involutions. -/
def Tab.inv (A : Tab) : Bool :=
  (List.range A.N).all fun x => (List.range 3).all fun g =>
    force (A.go x g) fun y => Nat.blt y A.N && Nat.beq (A.go y g) x

/-- For each number `x + 1`, `x + 2`, …: a word `w` for it, and a word `u` that conjugates it to one of the
words `reps`. -/
def Tab.conj (A : Tab) (reps : List (List ℕ)) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | x, [] => Nat.beq (Nat.succ x) A.N
  | x, p :: ps =>
    (Nat.beq (A.follow (dec 40 p.1) 0) (Nat.succ x) &&
      Nat.beq (A.follow (dec 40 p.2.1) (A.follow (dec 40 p.1) (A.follow (dec 40 p.2.1).reverse 0)))
        (A.follow ((reps.getD p.2.2 []).map fun g => Nat.mod g 3) 0) && Nat.blt p.2.2 reps.length) &&
      force (Nat.succ x) fun x => A.conj reps x ps

/-- The word comes back to 0 and visits all numbers. -/
def Tab.ham (A : Tab) : List ℕ → ℕ → ℕ → Bool
  | [], x, s => Nat.beq x 0 && Nat.beq s (2 ^ A.N - 1)
  | g :: w, x, s => force (A.go x g) fun y => force (Nat.lor s (Nat.pow 2 x)) fun s => A.ham w y s

lemma dec_lt (f n : ℕ) : ∀ g ∈ dec f n, g < 3 := by
  induction f generalizing n with
  | zero => simp [dec]
  | succ f ih =>
    intro g hg
    rw [dec] at hg
    cases h : Nat.ble n 1 <;> rw [h] at hg
    · rcases List.mem_cons.1 hg with rfl | hg
      · exact Nat.mod_lt _ (by norm_num)
      · exact ih _ g hg
    · simp at hg

section sound
variable {G : Type*} [Group G] {a b c : G}

/-- The numbers stand for elements of the group. -/
structure Tab.Spec (A : Tab) (a b c : G) (V : ℕ → G) : Prop where
  zero : V 0 = 1
  mul : ∀ x < A.N, ∀ g < 3, V x * let3 a b c g = V (A.go x g)

lemma trows_spec (h2 : ∀ n, let3 a b c n * let3 a b c n = 1) {r B T m : ℕ} {v : ℕ → G}
    (hv : ∀ i < m, Holds a b c r T v i) (A : Tab) (n : ℕ) : ∀ {i S}, trows r B T m A n i S = true →
    ∀ j, i ≤ j → j < i + n → v (fld r A.rho (j / 3)) * let3 a b c (j % 3) =
      v (fld r A.rho (fld A.q A.tab j)) := by
  induction n with
  | zero => intro i S _ j h1 h3; omega
  | succ n ih =>
    intro i S h j h1 h3
    rw [trows_succ] at h
    simp only [pop, force_eq] at h
    obtain ⟨y, w, S', h, e⟩ := walk_spec h2 hv _ h
    obtain ⟨hy, h⟩ := cond_true h
    rw [Nat.beq_eq] at hy
    cases w with
    | cons _ _ => simp at h
    | nil =>
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · rw [ev_cons, ev_nil, mul_one, mul_one, hy] at e
        exact e
      · exact ih h j h1 (by omega)

lemma tcheck_spec (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) {R : List (List ℕ)}
    {C : Cert} {A : Tab} (hR : ∀ w ∈ R, ev a b c w = 1) (h : tcheck R C A = true) :
    ∃ V, A.Spec a b c V := by
  have h2 : ∀ n, let3 a b c n * let3 a b c n = 1 := fun n => by
    unfold let3; split_ifs <;> simp [*]
  obtain ⟨h1, h⟩ := cond_true h
  obtain ⟨v, h0, hv⟩ := defs_spec (a := a) (b := b) (c := c) _ h1
  obtain ⟨m, S, h, hv⟩ := steps_spec h2 hR _ hv h
  obtain ⟨h3, h⟩ := cond_true h
  rw [Nat.beq_eq] at h3
  refine ⟨fun x => v (fld C.r A.rho x), by rw [h3, h0], fun x hx g hg => ?_⟩
  have := trows_spec h2 hv A _ h (3 * x + g) (Nat.zero_le _) (by
    change _ < 0 + 3 * A.N; omega)
  rwa [show (3 * x + g) / 3 = x by omega, show (3 * x + g) % 3 = g by omega] at this

variable {A : Tab} {V : ℕ → G}

lemma Tab.inv_spec (h : A.inv = true) : ∀ x < A.N, ∀ g < 3, A.go x g < A.N ∧ A.go (A.go x g) g = x := by
  intro x hx g hg
  simp only [Tab.inv, List.all_eq_true, List.mem_range, force_eq, Bool.and_eq_true, Nat.blt_eq,
    Nat.beq_eq] at h
  exact h x hx g hg

lemma Tab.follow_cons (g : ℕ) (w : List ℕ) (x : ℕ) : A.follow (g :: w) x = A.follow w (A.go x g) := by
  rw [Tab.follow, force_eq]

lemma Tab.follow_append (v w : List ℕ) (x : ℕ) : A.follow (v ++ w) x = A.follow w (A.follow v x) := by
  induction v generalizing x with
  | nil => rfl
  | cons g v ih => rw [List.cons_append, follow_cons, follow_cons, ih]

lemma Tab.follow_lt (h : A.inv = true) {w : List ℕ} (hw : ∀ g ∈ w, g < 3) {x : ℕ} (hx : x < A.N) :
    A.follow w x < A.N := by
  induction w generalizing x with
  | nil => exact hx
  | cons g w ih =>
    rw [follow_cons]
    exact ih (fun g hg => hw g (by simp [hg])) (Tab.inv_spec h x hx g (hw g (by simp))).1

lemma Tab.follow_reverse (h : A.inv = true) {w : List ℕ} (hw : ∀ g ∈ w, g < 3) {x : ℕ} (hx : x < A.N) :
    A.follow w.reverse (A.follow w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih =>
    have h1 := Tab.inv_spec h x hx g (hw g (by simp))
    rw [follow_cons, List.reverse_cons, follow_append, ih (fun g hg => hw g (by simp [hg])) h1.1,
      follow_cons, h1.2]
    rfl

lemma Tab.Spec.follow (H : A.Spec a b c V) (h : A.inv = true) {w : List ℕ} (hw : ∀ g ∈ w, g < 3)
    {x : ℕ} (hx : x < A.N) : V (A.follow w x) = V x * ev a b c w := by
  induction w generalizing x with
  | nil => simp [Tab.follow]
  | cons g w ih =>
    have hg := hw g (by simp)
    rw [follow_cons, ih (fun g hg => hw g (by simp [hg])) (Tab.inv_spec h x hx g hg).1,
      ← H.mul x hx g hg, ev_cons, mul_assoc]

lemma ev_reverse (I : Invs a b c) (w : List ℕ) : ev a b c w.reverse = (ev a b c w)⁻¹ := by
  have h2 : ∀ n, (let3 a b c n)⁻¹ = let3 a b c n := fun n => inv_eq_of_mul_eq_one_left (by
    unfold let3; split_ifs <;> simp [I.a2, I.b2, I.c2])
  induction w with
  | nil => simp
  | cons g w ih => rw [List.reverse_cons, ev_append, ih, ev_cons, ev_cons, ev_nil, mul_one, mul_inv_rev, h2]

lemma Tab.conj_spec {reps : List (List ℕ)} {ps : List (ℕ × ℕ × ℕ)} : ∀ {x : ℕ}, A.conj reps x ps = true →
    ∀ y, x < y → y < A.N → ∃ w u, (∀ g ∈ w, g < 3) ∧ (∀ g ∈ u, g < 3) ∧ ∃ R ∈ reps, A.follow w 0 = y ∧
      A.follow u (A.follow w (A.follow u.reverse 0)) = A.follow (R.map fun g => g % 3) 0 := by
  induction ps with
  | nil =>
    intro x h y h1 h3
    rw [Tab.conj, Nat.beq_eq] at h
    omega
  | cons p ps ih =>
    intro x h y h1 h3
    rw [Tab.conj, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, force_eq, Nat.beq_eq, Nat.beq_eq,
      Nat.blt_eq] at h
    obtain ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩ := h
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h1) with rfl | h1
    · refine ⟨_, _, dec_lt 40 p.1, dec_lt 40 p.2.1, reps.getD p.2.2 [], ?_, h4, h5⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h6]
      exact List.getElem_mem h6
    · exact ih h7 y h1 h3

lemma Tab.ham_spec {w : List ℕ} : ∀ {x s : ℕ}, A.ham w x s = true → A.follow w x = 0 ∧
    ∀ y < A.N, s.testBit y = true ∨ ∃ j < w.length, A.follow (w.take j) x = y := by
  induction w with
  | nil =>
    intro x s h
    rw [Tab.ham, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
    refine ⟨h.1, fun y hy => Or.inl ?_⟩
    rw [h.2, Nat.testBit_two_pow_sub_one]
    simpa using hy
  | cons g w ih =>
    intro x s h
    rw [Tab.ham, force_eq, force_eq] at h
    obtain ⟨h1, h2⟩ := ih h
    refine ⟨by rw [follow_cons]; exact h1, fun y hy => ?_⟩
    rcases h2 y hy with h | ⟨j, hj, h⟩
    · have h : (s ||| 2 ^ x).testBit y = true := h
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨0, by simp, by simpa [Tab.follow] using h⟩
    · exact Or.inr ⟨j + 1, by simpa using hj, by rw [List.take_succ_cons, follow_cons]; exact h⟩

/-- **The word is a Hamilton cycle.** -/
theorem Tab.Spec.cycle [Fintype G] [DecidableEq G] (H : A.Spec a b c V) (I : Invs a b c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h : A.inv = true) {reps : List (List ℕ)}
    {ps : List (ℕ × ℕ × ℕ)} (hc : A.conj reps 0 ps = true) (hr : ∀ R ∈ reps, ∀ g ∈ R, g < 3)
    (hreps : ∀ R ∈ reps, ev a b c R ≠ 1) {w : List ℕ} (hw : ∀ g ∈ w, g < 3) (hN : w.length = A.N)
    (h3 : 3 ≤ A.N) (hh : A.ham w 0 0 = true) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have h0 : 0 < A.N := by omega
  -- no number but 0 stands for 1
  have hker : ∀ y < A.N, V y = 1 → y = 0 := by
    intro y hy h1
    by_contra hne
    obtain ⟨w, u, hw, hu, R, hR, h4, h5⟩ := Tab.conj_spec hc y (by omega) hy
    have hu' : ∀ g ∈ u.reverse, g < 3 := fun g hg => hu g (List.mem_reverse.1 hg)
    have e1 : ev a b c w = 1 := by
      have := H.follow h hw h0
      rwa [h4, h1, H.zero, one_mul, eq_comm] at this
    have hR' : (R.map fun g => g % 3) = R := by
      conv_rhs => rw [← List.map_id R]
      exact List.map_congr_left fun g hg => Nat.mod_eq_of_lt (hr R hR g hg)
    have e2 := H.follow h (hr R hR) h0
    have l1 := Tab.follow_lt h hu' h0
    rw [hR'] at h5
    rw [← h5, H.follow h hu (Tab.follow_lt h hw l1), H.follow h hw l1, H.follow h hu' h0, e1, H.zero,
      ev_reverse I, one_mul, one_mul, mul_one, inv_mul_cancel] at e2
    exact hreps R hR e2.symm
  have hinj : ∀ x < A.N, ∀ y < A.N, V x = V y → x = y := by
    intro x hx y hy hxy
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · exact (hker y hy (by rw [← hxy, H.zero])).symm
    obtain ⟨w, -, hw, -, -, -, h4, -⟩ := Tab.conj_spec hc x hx0 hx
    have hw' : ∀ g ∈ w.reverse, g < 3 := fun g hg => hw g (List.mem_reverse.1 hg)
    have e1 := H.follow h hw h0
    rw [h4, H.zero, one_mul] at e1
    have e2 := hker _ (Tab.follow_lt h hw' hy) (by
      rw [H.follow h hw' hy, ev_reverse I, ← hxy, e1, mul_inv_cancel])
    have e3 := Tab.follow_reverse h hw' hy
    rwa [e2, List.reverse_reverse, h4] at e3
  have hx3 : ∀ s ∈ ({a, b, c} : Set G), s⁻¹ = s ∧ ∃ g < 3, s = let3 a b c g := by
    rintro s (rfl | rfl | rfl)
    · exact ⟨inv_eq_of_mul_eq_one_left I.a2, 0, by norm_num, rfl⟩
    · exact ⟨inv_eq_of_mul_eq_one_left I.b2, 1, by norm_num, rfl⟩
    · exact ⟨inv_eq_of_mul_eq_one_left I.c2, 2, by norm_num, rfl⟩
  have hsurj : ∀ g : G, ∃ x < A.N, V x = g := by
    intro g
    have hg : g ∈ Subgroup.closure ({a, b, c} : Set G) := by rw [hgen]; trivial
    have key : ∀ g, ∀ s ∈ ({a, b, c} : Set G), (∃ x < A.N, V x = g) → ∃ x < A.N, V x = g * s := by
      rintro g s hs ⟨x, hx, rfl⟩
      obtain ⟨-, i, hi, rfl⟩ := hx3 s hs
      exact ⟨A.go x i, (Tab.inv_spec h x hx i hi).1, (H.mul x hx i hi).symm⟩
    induction hg using Subgroup.closure_induction_right with
    | one => exact ⟨0, h0, H.zero⟩
    | mul_right g hg s hs ih => exact key g s hs ih
    | mul_inv_cancel g hg s hs ih => rw [(hx3 s hs).1]; exact key g s hs ih
  have hcard : Fintype.card G = A.N := by
    rw [← Fintype.card_fin A.N]
    symm
    refine Fintype.card_of_bijective (f := fun x : Fin A.N => V x) ⟨fun x y e => Fin.ext
      (hinj x x.2 y y.2 e), fun g => ?_⟩
    obtain ⟨x, hx, e⟩ := hsurj g
    exact ⟨⟨x, hx⟩, e⟩
  obtain ⟨h4, h5⟩ := Tab.ham_spec hh
  refine HexWords.ham_of_word ({a, b, c} : Set G) ?_ (w.map (let3 a b c)) ?_ ?_ (by omega) ?_ ?_
  · rintro (h | h | h)
    · exact I.a1 h.symm
    · exact I.b1 h.symm
    · exact I.c1 h.symm
  · intro s hs
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hs
    have := hw g hg
    interval_cases g <;> simp [let3]
  · rw [List.length_map, hN, hcard]
  · have := H.follow h hw h0
    rw [h4, H.zero, one_mul] at this
    exact this.symm
  · intro u
    obtain ⟨x, hx, rfl⟩ := hsurj u
    rcases h5 x hx with h6 | ⟨j, hj, rfl⟩
    · simp at h6
    · refine HexWords.mem_visits.2 ⟨j, by simpa using hj, ?_⟩
      rw [H.follow h (fun g hg => hw g (List.mem_of_mem_take hg)) h0, H.zero, one_mul, one_mul,
        ← List.map_take]
      rfl

end sound

end OrderSix
