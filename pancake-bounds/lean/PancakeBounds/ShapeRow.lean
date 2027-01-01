import PancakeBounds.ShapeTree

/-!
# Checking the lists by the kernel, part 2: one row

`Tab` is a table of forbidden joinings for a row of `n` cuts, `tab_sound`: if none of them is present, the cuts of the row can be put in an order
in which the run is right. `rowOk` checks that no forbidden joining is possible, when only the facts in `K` are known.
-/

namespace Pancake.FT.SC

/-! ### Orders of the cuts of a row -/

/-- the order of the cuts for the visits `vs` (given by their output tokens); the numbers say how much every visit turns over -/
def bldT : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | v :: vs, ps => ((bldT vs ps.tail).take (ps.headD 0) |>.map co).reverse ++ v :: (bldT vs ps.tail).drop (ps.headD 0)

/-- the tokens that face each other in such an order -/
def adjT : List ℕ → List (ℕ × ℕ)
  | x :: y :: l => (co x, y) :: adjT (y :: l)
  | _ => []

/-- the output tokens of a row of `n` cuts, and of the same row in the other direction -/
def outs (n : ℕ) (rev : Bool) : List ℕ :=
  bif rev then ((List.range n).map fun i => 2 * i).reverse else (List.range n).map fun i => 2 * i + 1

def Face (L : List ℕ) (a b : ℕ) : Prop := (a, b) ∈ adjT L ∨ (b, a) ∈ adjT L

/-- the joining allows a right run of the row in one of its directions -/
def Arr (n : ℕ) (R : ℕ → ℕ → Prop) : Prop := ∃ rev ps, ∀ a b, R a b → Face (bldT (outs n rev) ps) a b

structure Tab where
  n : ℕ
  F : List (ℕ × ℕ)
  bad : List (List (ℕ × ℕ))

def both (A : List (ℕ × ℕ)) : List (ℕ × ℕ) := A ++ A.map Prod.swap

def leafT (T : Tab) (K : List (ℕ × ℕ)) (i : ℕ) (d : List ℕ) : Bool :=
  bif Nat.ble 2 i then
    match T.bad[i - 2]? with
    | some p => p.all fun q => Nat.beq (look K q.1) q.2 && Nat.ble (q.2 + 1) 77
    | none => false
  else
    (List.range (2 * T.n)).all fun a => Nat.beq (look K a) 99 ||
      (!Nat.beq (look K a) 77 && Nat.beq (look (both (adjT (bldT (outs T.n (Nat.beq i 1)) d))) a) (look K a))

/-- what a table promises -/
def Tab.Sound (T : Tab) : Prop := ∀ R, Jn (2 * T.n) R → (∀ q ∈ T.F, R q.1 q.2) →
  (∀ p ∈ T.bad, ∃ q ∈ p, ¬ R q.1 q.2) → Arr T.n R

theorem hold_both {m : ℕ} {R : ℕ → ℕ → Prop} (hR : Jn m R) : ∀ (F K : List (ℕ × ℕ)), Hold R K → (∀ q ∈ F, R q.1 q.2) →
    (∀ q ∈ F, q.1 < 77 ∧ q.2 < 77) → Hold R (F.foldr (fun q K => (q.1, q.2) :: (q.2, q.1) :: K) K) := by
  intro F K hK h1 h2
  induction F with
  | nil => exact hK
  | cons q F ih =>
    have := ih (fun q hq => h1 q (by simp [hq])) (fun q hq => h2 q (by simp [hq]))
    exact this.join hR (h1 q (by simp)) (h2 q (by simp)).1 (h2 q (by simp)).2

theorem hold_nil {R : ℕ → ℕ → Prop} : Hold R [] := ⟨by simp [look], by simp [look], by simp [look]⟩

def both' (F : List (ℕ × ℕ)) : List (ℕ × ℕ) := F.foldr (fun q K => (q.1, q.2) :: (q.2, q.1) :: K) []

theorem mem_both {A : List (ℕ × ℕ)} {a b : ℕ} (h : (a, b) ∈ both A) : (a, b) ∈ A ∨ (b, a) ∈ A := by
  simp only [both, List.mem_append, List.mem_map, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq] at h
  rcases h with h | ⟨x, y, h, rfl, rfl⟩
  · exact Or.inl h
  · exact Or.inr h

def tabOk (T : Tab) (c : Tree) : Bool :=
  Nat.ble (2 * T.n) 77 && T.F.all (fun q => Nat.ble (q.1 + 1) 77 && Nat.ble (q.2 + 1) 77) &&
    chk (2 * T.n) (fun _ _ => false) (leafT T) c none (both' T.F)

theorem tab_sound {T : Tab} {c : Tree} (h : tabOk T c = true) : T.Sound := by
  intro R hR hF hB
  simp only [tabOk, Bool.and_eq_true, nble, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine (chk_sound h1 hR (by simp) (P := Arr T.n R) (fun K i d hK hl => ?_) c).1 _
    (hold_both hR T.F [] hold_nil hF fun q hq => by have := h2 q hq; omega) h3
  unfold leafT at hl
  by_cases hi : 2 ≤ i
  · rw [nble, decide_eq_true hi, Bool.cond_true] at hl
    split at hl
    · rename_i p hp
      obtain ⟨q, hq, hn⟩ := hB p (List.mem_of_getElem? hp)
      have := List.all_eq_true.1 hl q hq
      simp only [Bool.and_eq_true, nbeq, nble, decide_eq_true_eq] at this
      refine absurd ?_ hn
      have h4 := hK.some (a := q.1) (by omega) (by omega)
      rwa [this.1] at h4
    · exact absurd hl (by simp)
  · rw [nble, decide_eq_false hi, Bool.cond_false] at hl
    refine ⟨Nat.beq i 1, d, fun a b hab => ?_⟩
    have := List.all_eq_true.1 hl a (List.mem_range.2 (hR.lt hab))
    simp only [Bool.or_eq_true, Bool.and_eq_true, nbeq, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this
    rcases this with h4 | ⟨h4, h5⟩
    · exact absurd hab (hK.none h4 b)
    · rw [hK.known hR hab h4] at h5
      have hb : b < 77 := lt_of_lt_of_le (hR.lt (hR.symm hab)) h1
      have h6 := look_mem (K := both (adjT (bldT (outs T.n (decide (i = 1))) d))) (t := a) (by rw [h5]; omega)
      rw [h5] at h6
      exact mem_both (by rw [nbeq i 1]; exact h6)

/-! ### Walking along the pieces when other cuts are closed or joined -/

/-- `X` lists the joined tokens, in both directions. The result is `u < 77` if the walk ends at `u`, `99` if it ends at a free end, `100 + w` if the
mate of `w` is not known. -/
def walk (X K : List (ℕ × ℕ)) : ℕ → ℕ → ℕ
  | 0, _ => 77
  | f + 1, t => bif Nat.beq (look K t) 77 then 100 + t else bif Nat.beq (look K t) 99 then 99 else
      bif Nat.beq (look X (look K t)) 77 then look K t else walk X K f (look X (look K t))

/-- from `t` one comes to `y`, over `n` joined places -/
def PP (R : ℕ → ℕ → Prop) (X : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → Prop
  | 0, t, y => R t y
  | n + 1, t, y => ∃ p, R t p ∧ look X p ≠ 77 ∧ PP R X n (look X p) y

variable {m : ℕ} {R : ℕ → ℕ → Prop} {K X : List (ℕ × ℕ)}

theorem walk_sound (hm : m ≤ 77) (hR : Jn m R) (hK : Hold R K) {y : ℕ} (hy : look X y = 77) (f : ℕ) : ∀ n t, PP R X n t y →
    (walk X K f t < 77 → walk X K f t = y) ∧ walk X K f t ≠ 99 ∧
      (100 ≤ walk X K f t → ∃ n' ≤ n, PP R X n' (walk X K f t - 100) y ∧ look K (walk X K f t - 100) = 77) := by
  induction f with
  | zero => intro n t _; simp [walk]
  | succ f ih =>
    intro n t h
    obtain ⟨p, hp⟩ : ∃ p, R t p := by
      cases n with
      | zero => exact ⟨y, h⟩
      | succ n => obtain ⟨p, hp, -⟩ := h; exact ⟨p, hp⟩
    have hpm := hR.lt (hR.symm hp)
    have htm := hR.lt hp
    unfold walk
    by_cases h1 : look K t = 77
    · rw [nbeq, decide_eq_true h1, Bool.cond_true]
      refine ⟨by omega, by omega, fun _ => ⟨n, le_rfl, ?_⟩⟩
      rw [show 100 + t - 100 = t from by omega]; exact ⟨h, h1⟩
    · have h2 := hK.known hR hp h1
      rw [h2, nbeq p 77, decide_eq_false (by omega), nbeq p 99, decide_eq_false (by omega), Bool.cond_false, Bool.cond_false]
      cases n with
      | zero =>
        have : p = y := hR.func hp h
        subst this
        rw [hy, show Nat.beq 77 77 = true from rfl, Bool.cond_true]
        exact ⟨fun _ => rfl, by omega, by omega⟩
      | succ n =>
        obtain ⟨p', hp', h3, h4⟩ := h
        obtain rfl := hR.func hp hp'
        rw [nbeq, decide_eq_false h3, Bool.cond_false]
        obtain ⟨g1, g2, g3⟩ := ih n _ h4
        exact ⟨g1, g2, fun g => by obtain ⟨n', g4, g5⟩ := g3 g; exact ⟨n', by omega, g5⟩⟩

theorem walk_real (hK : Hold R K) (f : ℕ) : ∀ t, walk X K f t < 77 → ∃ n, PP R X n t (walk X K f t) := by
  induction f with
  | zero => intro t h; simp [walk] at h
  | succ f ih =>
    intro t h
    unfold walk at h ⊢
    by_cases h1 : look K t = 77
    · rw [nbeq, decide_eq_true h1, Bool.cond_true] at h; omega
    rw [nbeq (look K t) 77, decide_eq_false h1, Bool.cond_false] at h ⊢
    by_cases h2 : look K t = 99
    · rw [nbeq, decide_eq_true h2, Bool.cond_true] at h; omega
    rw [nbeq (look K t) 99, decide_eq_false h2, Bool.cond_false] at h ⊢
    by_cases h3 : look X (look K t) = 77
    · rw [nbeq, decide_eq_true h3, Bool.cond_true]; exact ⟨0, hK.some h1 h2⟩
    · rw [nbeq, decide_eq_false h3, Bool.cond_false] at h ⊢
      obtain ⟨n, hn⟩ := ih _ h
      exact ⟨n + 1, _, hK.some h1 h2, h3, hn⟩

/-- no piece between two lower sides of cuts is open at both ends -/
def noBB (X K : List (ℕ × ℕ)) : Bool := X.all fun q => !Nat.beq (look K q.1) 77 || Nat.beq (q.1 % 2) 1 ||
  Nat.beq (walk X K 12 q.2) 99 || (Nat.ble 100 (walk X K 12 q.2) && Nat.beq (walk X K 12 q.2 % 2) 1) ||
  (Nat.ble (walk X K 12 q.2 + 1) 77 && Nat.ble 100 (walk X K 12 (walk X K 12 q.2)) && Nat.beq (walk X K 12 (walk X K 12 q.2) % 2) 0)

theorem noBB_sound (hm : m ≤ 77) (hR : Jn m R) (hK : Hold R K) (hA : ∀ a b, a % 2 = 1 → b % 2 = 1 → ¬ R a b) (h : noBB X K = true)
    {y : ℕ} (hy : look X y = 77) (h1 : 100 ≤ walk X K 12 y) (h2 : walk X K 12 y % 2 = 1) :
    ∀ n s, PP R X n s y → s % 2 = 1 → look K s = 77 → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs hs1 hs2
    cases n with
    | zero =>
      have h3 := hK.unknown hR hs hs2
      have h4 : walk X K 12 y = 100 + y := by rw [walk, h3]; rfl
      exact hA s y hs1 (by omega) hs
    | succ n =>
      obtain ⟨p, h3, h4, h5⟩ := hs
      have h6 := hK.unknown hR h3 hs2
      have h7 : p % 2 ≠ 1 := fun h7 => hA s p hs1 h7 h3
      obtain ⟨g1, g2, g3⟩ := walk_sound hm hR hK hy 12 n _ h5
      have h8 := List.all_eq_true.1 h _ (look_mem h4)
      simp only [Bool.or_eq_true, Bool.and_eq_true, nbeq, nble, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h8
      rcases h8 with (((h8 | h8) | h8) | h8) | h8
      · exact h8 h6
      · exact h7 h8
      · exact g2 h8
      · obtain ⟨n', g4, g5, g6⟩ := g3 h8.1
        exact ih n' (by omega) _ g5 (by omega) g6
      · have := g1 (by omega)
        rw [this] at h8; omega

/-! ### One row -/

/-- the tokens of the row with the output tokens `r`, numbered as in the tables -/
def tk (r : List ℕ) (a : ℕ) : ℕ := bif Nat.beq (a % 2) 1 then r.getD (a / 2) 0 else co (r.getD (a / 2) 0)

/-- the tokens `a` and `b` of the row are not on one piece -/
def imp (X K : List (ℕ × ℕ)) (s t : ℕ) : Bool :=
  Nat.beq (walk X K 12 s) 99 || Nat.beq (walk X K 12 t) 99 || (Nat.ble (walk X K 12 s + 1) 77 && !Nat.beq (walk X K 12 s) t) ||
  (Nat.ble (walk X K 12 t + 1) 77 && !Nat.beq (walk X K 12 t) s) ||
  (Nat.ble 100 (walk X K 12 s) && Nat.ble 100 (walk X K 12 t) && Nat.beq (walk X K 12 s % 2) 1 && Nat.beq (walk X K 12 t % 2) 1 && noBB X K)

def rowOk (T : Tab) (r : List ℕ) (X K : List (ℕ × ℕ)) : Bool :=
  Nat.beq T.n r.length &&
  T.F.all (fun q => Nat.ble (q.1 + 1) (2 * T.n) && Nat.ble (q.2 + 1) (2 * T.n) && !Nat.beq q.1 q.2 && Nat.beq (walk X K 12 (tk r q.1)) (tk r q.2)) &&
  T.bad.all fun p => p.any fun q => imp X K (tk r q.1) (tk r q.2)

theorem imp_sound (hm : m ≤ 77) (hR : Jn m R) (hK : Hold R K) (hA : ∀ a b, a % 2 = 1 → b % 2 = 1 → ¬ R a b)
    {s t n n' : ℕ} (hs : look X s = 77) (ht : look X t = 77) (h1 : PP R X n s t) (h2 : PP R X n' t s) : imp X K s t = false := by
  obtain ⟨a1, a2, a3⟩ := walk_sound hm hR hK ht 12 _ _ h1
  obtain ⟨b1, b2, b3⟩ := walk_sound hm hR hK hs 12 _ _ h2
  rw [← Bool.not_eq_true]
  intro h
  simp only [imp, Bool.or_eq_true, Bool.and_eq_true, nbeq, nble, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
  rcases h with (((h | h) | h) | h) | h
  · exact a2 h
  · exact b2 h
  · exact h.2 (a1 (by omega))
  · exact h.2 (b1 (by omega))
  · obtain ⟨n1, -, c1, c2⟩ := a3 h.1.1.1.1
    exact noBB_sound hm hR hK hA h.2 ht h.1.1.1.2 h.1.2 n1 _ c1 (by omega) c2

/-- **One row.** `R'` is the joining of the tokens of the row in the state in which the places `X` are joined. -/
theorem rowOk_sound (hm : m ≤ 77) (hR : Jn m R) (hK : Hold R K) (hA : ∀ a b, a % 2 = 1 → b % 2 = 1 → ¬ R a b) {T : Tab}
    (hT : T.Sound) {r : List ℕ} (h : rowOk T r X K = true) (hX : ∀ a < 2 * r.length, look X (tk r a) = 77 ∧ tk r a < 77)
    {R' : ℕ → ℕ → Prop} (hR' : Jn (2 * r.length) R') (h1 : ∀ a b, R' a b → ∃ n, PP R X n (tk r a) (tk r b))
    (h2 : ∀ a < 2 * r.length, ∀ b < 2 * r.length, a ≠ b → ∀ n, PP R X n (tk r a) (tk r b) → R' a b) : Arr r.length R' := by
  simp only [rowOk, Bool.and_eq_true, nbeq, nble, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨h3, h5⟩, h6⟩ := h
  rw [← h3] at hR' h2 hX ⊢
  refine hT R' hR' (fun q hq => ?_) fun p hp => ?_
  · obtain ⟨⟨⟨g1, g2⟩, g0⟩, g3⟩ := h5 q hq
    obtain ⟨n, hn⟩ := walk_real (X := X) hK 12 (tk r q.1) (by rw [g3]; exact (hX _ (by omega)).2)
    rw [g3] at hn
    exact h2 _ (by omega) _ (by omega) g0 n hn
  · obtain ⟨q, hq, h7⟩ := h6 p hp
    refine ⟨q, hq, fun h8 => ?_⟩
    obtain ⟨n, hn⟩ := h1 _ _ h8
    obtain ⟨n', hn'⟩ := h1 _ _ (hR'.symm h8)
    rw [imp_sound hm hR hK hA (hX _ (hR'.lt h8)).1 (hX _ (hR'.lt (hR'.symm h8))).1 hn hn'] at h7
    exact absurd h7 (by simp)

end Pancake.FT.SC
