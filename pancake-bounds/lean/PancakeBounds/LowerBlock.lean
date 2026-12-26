import PancakeBounds.LowerWords
import PancakeBounds.LowerCheck

/-!
# One block with a small charge can be removed

`Hist L s t c`: `L` flips lead from the signed stack `s` to `t`, and block `i` is charged `c i`.
If a block is charged at most one, all flips inside it happen in one go, there are exactly 13 of
them, and leaving out 12 pancakes of the block gives a sorting of the smaller stack (`remove`).
-/

namespace Pancake.Lower

/-- turn a pile of signed pancakes upside down -/
def rn (p : List ℤ) : List ℤ := (p.map (- ·)).reverse

/-- the label of pancake `x` seen from the block with labels `a + 1, …, a + 12` -/
def code (a x : ℤ) : ℕ :=
  if a < x ∧ x ≤ a + 13 then (x - a).toNat
  else if x < -a ∧ -(a + 13) ≤ x then (-x - a).toNat + 13 else 0

theorem code_neg {a : ℤ} (ha : 0 < a) (x : ℤ) : code a (-x) = ng (code a x) := by
  by_cases h1 : a < x ∧ x ≤ a + 13
  · have e1 : code a x = (x - a).toNat := by unfold code; rw [ite_eq_left h1]
    have e2 : code a (-x) = (x - a).toNat + 13 := by
      unfold code; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 2; omega
    rw [e1, e2, ng_eq, ite_eq_right (by omega), ite_eq_left (by omega)]
  by_cases h2 : x < -a ∧ -(a + 13) ≤ x
  · have e1 : code a x = (-x - a).toNat + 13 := by
      unfold code; rw [ite_eq_right h1, ite_eq_left h2]
    have e2 : code a (-x) = (-x - a).toNat := by unfold code; rw [ite_eq_left (by omega)]
    rw [e1, e2, ng_eq, ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  · have e1 : code a x = 0 := by unfold code; rw [ite_eq_right h1, ite_eq_right h2]
    have e2 : code a (-x) = 0 := by
      unfold code; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [e1, e2]; rfl
theorem code_lt {a x : ℤ} : code a x ≤ 26 := by unfold code; split_ifs <;> omega
theorem code_nn {a : ℤ} (ha : 0 < a) (x : ℤ) : ng (ng (code a x)) = code a x := by
  rw [← code_neg ha, ← code_neg ha, neg_neg]

@[simp] theorem rn_nil : rn [] = [] := rfl
theorem rn_append (p q : List ℤ) : rn (p ++ q) = rn q ++ rn p := by simp [rn]
theorem rn_rn (p : List ℤ) : rn (rn p) = p := by simp [rn, List.map_reverse]
theorem rn_ne {p : List ℤ} : rn p ≠ [] ↔ p ≠ [] := by simp [rn]
theorem codes_rn {a : ℤ} (ha : 0 < a) (p : List ℤ) :
    (rn p).map (code a) = rw' (p.map (code a)) := by
  simp [rn, rw', List.map_reverse, code_neg ha]

/-- the packed word of a stack -/
def word (a : ℤ) (s : List ℤ) : List ℕ := pack (s.map (code a))

/-- the first label of block `i`, minus one -/
def base (i : ℕ) : ℤ := 1 + 12 * i
theorem base_pos (i : ℕ) : 0 < base i := by unfold base; omega

/-- charge of block `i` for turning `p` on top of `q` -/
def pr (i : ℕ) (p q : List ℤ) : ℕ :=
  price (code (base i) (p.headD 0)) (code (base i) (p.getLastD 0)) (code (base i) (q.headD 0))

inductive Hist : ℕ → List ℤ → List ℤ → (ℕ → ℕ) → Prop
  | nil (s) : Hist 0 s s fun _ => 0
  | cons {L t c} (p q) (hp : p ≠ []) (hq : q ≠ []) (h : Hist L (rn p ++ q) t c) :
      Hist (L + 1) (p ++ q) t fun i => pr i p q + c i

section
variable {i : ℕ}

theorem step_sound {f : Test} {d : ℕ} {p q : List ℤ} (hp : p ≠ []) (hq : q ≠ [])
    (h : scanAll f (word (base i) (p ++ q)) d = true) (hd : d + pr i p q ≤ 1) :
    ∃ c, f (rw' (word (base i) p)) (word (base i) q) c (word (base i) (rn p ++ q))
      (d + pr i p q) = true ∧
      (c = false → ¬ ((p.map (code (base i))).getLast? = some 0 ∧
        (q.map (code (base i))).head? = some 0)) := by
  have ht : (p.map (code (base i))).head? = some (code (base i) (p.headD 0)) := by
    cases p <;> simp_all
  have hx : (p.map (code (base i))).getLast? = some (code (base i) (p.getLastD 0)) := by
    rw [List.getLast?_map, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hp]; rfl
  have hy : (q.map (code (base i))).head? = some (code (base i) (q.headD 0)) := by
    cases q <;> simp_all
  rw [word, List.map_append] at h
  have := scanAll_sound ht hx hy (code_nn (base_pos i) _) h hd
  refine ⟨Nat.beq (code (base i) (p.getLastD 0)) 0 && Nat.beq (code (base i) (q.headD 0)) 0,
    ?_, fun hc => ?_⟩
  · rw [word, word, word, List.map_append, codes_rn (base_pos i)]; exact this
  · rw [hx, hy]
    rintro ⟨g1, g2⟩
    simp only [Option.some.injEq] at g1 g2
    rw [g1, g2] at hc
    exact absurd hc (by decide)

/-- states in `dead` never reach the sorted stack -/
theorem dead_hist {L : ℕ} {s t : List ℤ} {c : ℕ → ℕ} (h : Hist L s t c) :
    ∀ d, dead.has (word (base i) s) d = true → d + c i ≤ 1 → isGoal (word (base i) t) = false := by
  induction h with
  | nil s => intro d hs _; exact (deadOK_of dead_ok hs).1
  | cons p q hp hq h ih =>
    intro d hs hd
    beta_reduce at hd
    obtain ⟨_, h1, _⟩ := step_sound hp hq (deadOK_of dead_ok hs).2 (by omega)
    exact ih _ h1 (by omega)

/-! ### removing the block -/

/-- keep pancakes up to `a + 1`, drop the next twelve, lower the others by 12 -/
def rho (a x : ℤ) : Option ℤ :=
  if -(a + 1) ≤ x ∧ x ≤ a + 1 then some x
  else if a + 13 < x then some (x - 12)
  else if x < -(a + 13) then some (x + 12) else none
def del (a : ℤ) (s : List ℤ) : List ℤ := s.filterMap (rho a)

theorem rho_neg {a : ℤ} (ha : 0 < a) (x : ℤ) : rho a (-x) = (rho a x).map (- ·) := by
  unfold rho; split_ifs <;> first | omega | (simp; done) | (simp; omega)
theorem del_append (a : ℤ) (p q : List ℤ) : del a (p ++ q) = del a p ++ del a q := by simp [del]
theorem del_rn {a : ℤ} (ha : 0 < a) (p : List ℤ) : del a (rn p) = rn (del a p) := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    have h1 : rn (x :: p) = rn p ++ [-x] := by simp [rn]
    have h2 : x :: p = [x] ++ p := rfl
    rw [h1, del_append, ih, h2, del_append, rn_append]
    congr 1
    simp only [del, List.filterMap_cons, List.filterMap_nil, rho_neg ha]
    cases rho a x <;> simp [rn]

theorem del_free {a : ℤ} (ha : 0 < a) {s : List ℤ} (h : free (word a s) = true) : del a s = [] := by
  rw [del, List.filterMap_eq_nil_iff]
  intro x hx
  have := List.all_eq_true.1 h (code a x) (mem_pack.2 (List.mem_map_of_mem hx))
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  have h1 : code a x ≠ 0 := fun h => by rw [h] at h1; simp at h1
  have h2 : code a x ≠ 1 := fun h => by rw [h] at h2; simp at h2
  have h3 : code a x ≠ 14 := fun h => by rw [h] at h3; simp at h3
  unfold code at h1 h2 h3
  unfold rho
  split_ifs at h1 h2 h3 ⊢ <;> first | rfl | omega

theorem beqL_eq : ∀ {s t : List ℕ}, beqL s t = true → s = t
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [beqL] at h
  | _ :: _, [], h => by simp [beqL] at h
  | a :: s, b :: t, h => by
    simp only [beqL, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, beqL_eq h.2]
theorem hd0_iff {s : List ℕ} : hd0 s = true ↔ s.head? = some 0 := by
  cases s with
  | nil => simp [hd0]
  | cons x s => simp [hd0]

theorem find_some {w : List ℕ} {d : ℕ} {e : Entry} : ∀ {es : List Entry}, find w d es = some e →
    e ∈ es ∧ w = e.word ∧ d = e.charge
  | [], h => by simp [find] at h
  | e' :: es, h => by
    rw [find] at h
    cases g : (Nat.beq d e'.charge && beqL w e'.word)
    · rw [g] at h
      have := find_some (es := es) h
      exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
    · rw [g] at h
      simp only [Bool.cond_true, Option.some.injEq] at h
      subst h
      rw [Bool.and_eq_true] at g
      exact ⟨by simp, beqL_eq g.2, Nat.eq_of_beq_eq_true g.1⟩

/-- `R` is the stack without the block, as it was before the flips inside the block -/
def Form (a : ℤ) (e : Entry) (s R : List ℤ) : Prop :=
  ∃ u v, s = u ++ v ∧
    ¬ ((u.map (code a)).getLast? = some 0 ∧ (v.map (code a)).head? = some 0) ∧
    word a u = e.A ∧ word a v = e.B ∧
    R = (if e.turned then rn (del a u) else del a u) ++ del a v

theorem A_B (e : Entry) : e.A ++ e.B = e.word := List.take_append_drop _ _

theorem word_append {a : ℤ} {u v : List ℤ}
    (h : ¬ ((u.map (code a)).getLast? = some 0 ∧ (v.map (code a)).head? = some 0)) :
    word a (u ++ v) = word a u ++ word a v := by
  rw [word, List.map_append, pack_append_clean h]; rfl

theorem form_del {a : ℤ} {e : Entry} {s R : List ℤ} (h : Form a e s R) (he : e.turned = false) :
    R = del a s := by
  obtain ⟨u, v, rfl, _, _, _, rfl⟩ := h
  rw [he, del_append]; rfl

theorem form_of {a : ℤ} {e : Entry} {s : List ℤ} (hw : word a s = e.word) (he : e.turned = false)
    (hc : (hd0 e.A.reverse && hd0 e.B) = false) : Form a e s (del a s) := by
  rw [← A_B] at hw
  obtain ⟨u', v', h1, h2, h3⟩ := split_lift _ _ _ hw
  obtain ⟨u, v, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 h1
  refine ⟨u, v, rfl, ?_, h2, h3, by rw [he, del_append]; rfl⟩
  rintro ⟨g1, g2⟩
  have k1 : hd0 e.A.reverse = true := by
    rw [hd0_iff, ← h2]
    have := pack_head? (rw' (u.map (code a)))
    rw [pack_rw', rw'_head?, rw'_head?, g1] at this
    rw [List.head?_reverse]
    cases g : (pack (u.map (code a))).getLast? with
    | none => rw [g] at this; simp at this
    | some w => rw [g] at this; simp [ng_eq_zero'] at this; rw [this]
  have k2 : hd0 e.B = true := by rw [hd0_iff, ← h3, pack_head?]; exact g2
  rw [k1, k2] at hc; exact absurd hc (by decide)

theorem live_of {e : Entry} (he : e ∈ live) :
    (isGoal e.word = true → e.level = 13 ∧ e.charge = 1 ∧ e.outer = true) ∧
    (e.outer = true → e.turned = false ∧ (hd0 e.A.reverse && hd0 e.B) = false) ∧
    scanAll (fun rp q c w' d' => dead.has w' d' ||
      match find w' d' live with
      | none => false
      | some e' => rel e e' rp q c) e.word e.charge = true := by
  have := List.all_eq_true.1 live_ok e he
  rw [liveOK, Bool.and_eq_true, Bool.and_eq_true] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  refine ⟨fun g => ?_, fun g => ?_, h3⟩
  · rw [g] at h1
    simpa [and_assoc] using h1
  · rw [g] at h2
    simpa only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] using h2

/-- the flips inside the block do not change the stack without the block -/
theorem inner_step {a : ℤ} (ha : 0 < a) {e e' : Entry} {p q R : List ℤ} {c : Bool}
    (hF : Form a e (p ++ q) R)
    (hc : ¬ ((p.map (code a)).getLast? = some 0 ∧ (q.map (code a)).head? = some 0))
    (hw : word a (rn p ++ q) = e'.word)
    (h : (Nat.beq e'.level (e.level + 1) && !(e.outer && e'.outer) && !c &&
      !(hd0 (rw' (word a p)) && hd0 (word a q)) &&
      !(Nat.beq (ng ((rw' (word a p)).getLastD 0)) 0 && hd0 (word a q)) && beqL e'.B e.B &&
      beqL (word a q) ((word a q).take ((word a q).length - e.low) ++ e.B) &&
      ((free (rw' (word a p)) && (e'.turned == e.turned)) ||
        (free ((word a q).take ((word a q).length - e.low)) && (e'.turned == !e.turned)))) = true) :
    e'.level = e.level + 1 ∧ Form a e' (rn p ++ q) R := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨Nat.eq_of_beq_eq_true h1, ?_⟩
  have h4 := beqL_eq h4
  have h5 := beqL_eq h5
  generalize (word a q).take ((word a q).length - e.low) = g at h5 h6
  obtain ⟨u, v, hs, hcl, hu, hv, hR⟩ := hF
  -- the top pancake and the first one of `q` are not both from outside
  have htop : ¬ (((rn p).map (code a)).getLast? = some 0 ∧ (q.map (code a)).head? = some 0) := by
    rintro ⟨g1, g2⟩
    rw [codes_rn ha, rw'_getLast?] at g1
    have k2 : hd0 (word a q) = true := by rw [hd0_iff, word, pack_head?]; exact g2
    have k1 : Nat.beq (ng ((rw' (word a p)).getLastD 0)) 0 = true := by
      rw [List.getLastD_eq_getLast?, rw'_getLast?, word, pack_head?, g1]; rfl
    rw [k1, k2] at h3; exact absurd h3 (by decide)
  -- `v` is a lower part of `q`
  obtain ⟨m, hm1, hm2⟩ : ∃ m, u = p ++ m ∧ q = m ++ v := by
    rcases List.append_eq_append_iff.1 hs with ⟨m, k1, k2⟩ | ⟨m, k1, k2⟩
    · exact ⟨m, k1, k2⟩
    · by_cases hm : m = []
      · subst hm; exact ⟨[], by simpa using k1.symm, by simpa using k2.symm⟩
      exfalso
      have hle : (pack (m.map (code a) ++ q.map (code a))).length ≤
          (pack (q.map (code a))).length := by
        have e1 : pack (m.map (code a) ++ q.map (code a)) = e.B := by
          rw [← hv, k2, word, List.map_append]
        have e2 : pack (q.map (code a)) = g ++ e.B := h5
        rw [e1, e2]; simp
      rcases pack_len_eq hle with k | ⟨k, k'⟩
      · exact hm (by simpa using k)
      · apply hc
        refine ⟨?_, k'⟩
        rw [k1, List.map_append, List.getLast?_append, k]; rfl
  subst hm1 hm2
  have hmv : ¬ ((m.map (code a)).getLast? = some 0 ∧ (v.map (code a)).head? = some 0) := by
    rintro ⟨g1, g2⟩
    exact hcl ⟨by rw [List.map_append, List.getLast?_append, g1]; rfl, g2⟩
  have hg : word a m = g := by
    rw [word_append hmv, hv] at h5
    exact List.append_cancel_right h5
  refine ⟨rn p ++ m, v, by simp, ?_, ?_, by rw [hv, h4], ?_⟩
  · rintro ⟨g1, g2⟩
    by_cases hm : m = []
    · subst hm
      exact htop ⟨by simpa using g1, by simpa using g2⟩
    · apply hmv
      refine ⟨?_, g2⟩
      rw [List.map_append, List.getLast?_append] at g1
      cases k : (m.map (code a)).getLast? with
      | none => simp at k; exact absurd k hm
      | some w => rw [k] at g1; simpa using g1
  · have e1 : word a (rn p ++ (m ++ v)) = word a (rn p ++ m) ++ word a v := by
      rw [← List.append_assoc]
      apply word_append
      rintro ⟨g1, g2⟩
      by_cases hm : m = []
      · subst hm
        exact htop ⟨by simpa using g1, by simpa using g2⟩
      · apply hmv
        refine ⟨?_, g2⟩
        rw [List.map_append, List.getLast?_append] at g1
        cases k : (m.map (code a)).getLast? with
        | none => simp at k; exact absurd k hm
        | some w => rw [k] at g1; simpa using g1
    rw [e1, hv, ← h4, ← A_B e'] at hw
    exact List.append_cancel_right hw
  · rw [hR]
    congr 1
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h6
    rcases h6 with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · have k3 : del a (rn p) = [] := by
        apply del_free ha; rw [word, codes_rn ha, pack_rw']; exact k1
      have k4 : del a p = [] := by
        rw [del_rn ha] at k3
        by_contra hne
        exact rn_ne.2 hne k3
      rw [k2, del_append, del_append, k3, k4]
    · have k3 : del a m = [] := by apply del_free ha; rw [hg]; exact k1
      rw [k2, del_append, del_append, k3, del_rn ha]
      cases e.turned <;> simp [rn_rn]

/-- **Removing a block.** Charge at most one: the stack without the block is sorted with 13 flips
less. -/
theorem live_hist {L : ℕ} {s t : List ℤ} {c : ℕ → ℕ} (h : Hist L s t c) {z : ℤ}
    (hz : rho (base i) z ≠ none) : s.getLast? = some z →
    isGoal (word (base i) t) = true → ∀ e ∈ live, word (base i) s = e.word →
    e.charge + c i ≤ 1 → ∀ R, (if e.outer then R = del (base i) s else Form (base i) e s R) →
    1 ≤ e.charge + c i ∧ ∃ L' c', Hist L' R (del (base i) t) c' ∧ L' + 13 ≤ L + e.level := by
  induction h with
  | nil s =>
    intro _ hg e he hw _ R hR
    obtain ⟨h1, _, _⟩ := live_of he
    rw [hw] at hg
    obtain ⟨k1, k2, k3⟩ := h1 hg
    rw [k3] at hR
    simp only [ite_true] at hR
    subst hR
    exact ⟨by omega, 0, _, Hist.nil _, by omega⟩
  | @cons L t c p q hp hq h ih =>
    intro hl hg e he hw hd R hR
    beta_reduce at hd ⊢
    have hl' : q.getLast? = some z := by
      rw [List.getLast?_append] at hl
      cases k : q.getLast? with
      | none => simp at k; exact absurd k hq
      | some w => rw [k] at hl; simpa using hl
    have ih := ih (by rw [List.getLast?_append, hl']; rfl) hg
    obtain ⟨_, h2, h3⟩ := live_of he
    rw [← hw] at h3
    obtain ⟨c0, h4, h5⟩ := step_sound hp hq h3 (by omega)
    rw [Bool.or_eq_true] at h4
    rcases h4 with h4 | h4
    · have := dead_hist h _ h4 (by omega)
      rw [this] at hg; exact absurd hg (by decide)
    cases hf : find (word (base i) (rn p ++ q)) (e.charge + pr i p q) live with
    | none => rw [hf] at h4; simp at h4
    | some e' =>
      rw [hf] at h4
      obtain ⟨m1, m2, m3⟩ := find_some hf
      have ih := ih e' m1 m2 (by omega)
      have hrel : rel e e' (rw' (word (base i) p)) (word (base i) q) c0 = true := h4
      rw [rel, Bool.or_eq_true] at hrel
      rcases hrel with g | g
      · simp only [Bool.and_eq_true] at g
        obtain ⟨⟨g1, g2⟩, g3⟩ := g
        have g3 := Nat.eq_of_beq_eq_true g3
        rw [g1] at hR
        simp only [ite_true] at hR
        have ih := ih (del (base i) (rn p ++ q)) (by rw [g2]; rfl)
        obtain ⟨i1, L', c', i2, i3⟩ := ih
        refine ⟨by omega, ?_⟩
        rw [del_append, del_rn (base_pos i)] at i2
        by_cases k1 : del (base i) p = []
        · refine ⟨L', c', ?_, by omega⟩
          rw [hR, del_append, k1]
          rw [k1] at i2; exact i2
        by_cases k2 : del (base i) q = []
        · exact absurd (List.filterMap_eq_nil_iff.1 k2 z (List.mem_of_getLast? hl')) hz
        · refine ⟨L' + 1, fun j => pr j (del (base i) p) (del (base i) q) + c' j, ?_, by omega⟩
          rw [hR, del_append]; exact Hist.cons _ _ k1 k2 i2
      · have hc : c0 = false := by
          simp only [Bool.and_eq_true] at g
          have := g.1.1.1.1.1.2
          simpa using this
        have hF : Form (base i) e (p ++ q) R := by
          cases ho : e.outer
          · rw [ho] at hR; exact hR
          · rw [ho] at hR
            simp only [ite_true] at hR
            rw [hR]
            exact form_of hw (h2 ho).1 (h2 ho).2
        obtain ⟨g1, g2⟩ := inner_step (base_pos i) hF (h5 hc) m2 g
        have ih := ih R (by
          cases ho : e'.outer
          · exact g2
          · exact form_del g2 ((live_of m1).2.1 ho).1)
        obtain ⟨i1, L', c', i2, i3⟩ := ih
        exact ⟨by omega, L', c', i2, by omega⟩

end

end Pancake.Lower
