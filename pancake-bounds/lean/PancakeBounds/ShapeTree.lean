import PancakeBounds.ShapeList

/-!
# Checking the lists by the kernel, part 1: joinings and decision trees

Every cut `i` has two *tokens*: `2i` for the end below the cut and `2i + 1` for the end above it. A *joining* `R` says which tokens lie on a
common piece when all cuts are open. `Tree` is a certificate that runs through all joinings; `chk` checks it, `chk_sound` says what this gives.
-/

namespace Pancake.FT.SC

/-- the token on the other side of the cut -/
def co (t : ℕ) : ℕ := t + 1 - 2 * (t % 2)

theorem co_co (t : ℕ) : co (co t) = t := by unfold co; omega
theorem co_ne (t : ℕ) : co t ≠ t := by unfold co; omega
theorem co_div (t : ℕ) : co t / 2 = t / 2 := by unfold co; omega
theorem co_lt {t k : ℕ} (h : t < 2 * k) : co t < 2 * k := by unfold co; omega
theorem eq_or_co {s t : ℕ} (h : s / 2 = t / 2) : s = t ∨ s = co t := by unfold co; omega

theorem nbeq (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h, ← Bool.not_eq_true]; exact fun h1 => h (Nat.eq_of_beq_eq_true h1)
theorem nble (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · rw [decide_eq_true h]; exact Nat.ble_eq_true_of_le h
  · rw [decide_eq_false h, ← Bool.not_eq_true]; exact fun h1 => h (Nat.le_of_ble_eq_true h1)

/-- what is known about a token: `77` nothing, `99` it has no mate, otherwise its mate -/
def look : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 77
  | p :: K, t => bif Nat.beq p.1 t then p.2 else look K t

theorem look_cons (a c : ℕ) (K : List (ℕ × ℕ)) (t : ℕ) : look ((a, c) :: K) t = if a = t then c else look K t := by
  by_cases h : a = t
  · simp [look, h]
  · simp [look, h, nbeq]

theorem look_mem {K : List (ℕ × ℕ)} {t : ℕ} (h : look K t ≠ 77) : (t, look K t) ∈ K := by
  induction K with
  | nil => exact absurd rfl h
  | cons p K ih =>
    obtain ⟨a, c⟩ := p
    rw [look_cons] at h ⊢
    split at h
    · rename_i h1; subst h1; simp
    · rename_i h1; simp only [h1, ite_false]; exact List.mem_cons_of_mem _ (ih h)

/-- a joining of the tokens below `m`; `σ` is the place of a token if all pieces are put in one line -/
structure Jn (m : ℕ) (R : ℕ → ℕ → Prop) : Prop where
  lt : ∀ {a b}, R a b → a < m
  symm : ∀ {a b}, R a b → R b a
  func : ∀ {a b c}, R a b → R a c → b = c
  irr : ∀ a, ¬ R a a
  sig : ∃ σ : ℕ → ℤ, (∀ a < m, σ (co a) ≠ σ a) ∧
    ∀ a b, R a b → σ a = σ b ∧ σ (co a) - σ a = -(σ (co b) - σ b)

/-- the facts in `K` are true -/
structure Hold (R : ℕ → ℕ → Prop) (K : List (ℕ × ℕ)) : Prop where
  none : ∀ {a}, look K a = 99 → ∀ b, ¬ R a b
  some : ∀ {a}, look K a ≠ 77 → look K a ≠ 99 → R a (look K a)
  back : ∀ {a}, look K a ≠ 77 → look K a ≠ 99 → look K (look K a) ≠ 77

variable {m : ℕ} {R : ℕ → ℕ → Prop} {K : List (ℕ × ℕ)}

theorem Hold.known (hR : Jn m R) (h : Hold R K) {a b : ℕ} (hab : R a b) (h1 : look K a ≠ 77) : look K a = b := by
  by_cases h2 : look K a = 99
  · exact absurd hab (h.none h2 b)
  · exact hR.func (h.some h1 h2) hab

/-- if the mate is known from one side, it is known from the other side -/
theorem Hold.unknown (hR : Jn m R) (h : Hold R K) {a b : ℕ} (hab : R a b) (h1 : look K a = 77) : look K b = 77 := by
  by_contra h2
  have h3 := h.known hR (hR.symm hab) h2
  have h4 : look K b ≠ 99 := fun h4 => h.none h4 a (hR.symm hab)
  have := h.back h2 h4
  rw [h3] at this; exact this h1

theorem Hold.join (h : Hold R K) {t u : ℕ} (hR : Jn m R) (htu : R t u) (h1 : t < 77) (h2 : u < 77) :
    Hold R ((t, u) :: (u, t) :: K) := by
  have hut := hR.symm htu
  refine ⟨fun {a} ha => ?_, fun {a} ha hb => ?_, fun {a} ha hb => ?_⟩ <;> simp only [look_cons] at ha ⊢
  · split at ha
    · omega
    · split at ha
      · omega
      · exact h.none ha
  · simp only [look_cons] at hb
    split
    · rename_i h3; subst h3; exact htu
    · split
      · rename_i h3; subst h3; exact hut
      · rename_i h3 h4; simp only [h3, h4, ite_false] at ha hb; exact h.some ha hb
  · simp only [look_cons] at hb
    by_cases h3 : t = a
    · subst h3
      simp only [ite_true]
      split <;> omega
    · by_cases h4 : u = a
      · subst h4
        simp only [h3, ite_true, ite_false]; omega
      · simp only [h3, h4, ite_false] at ha hb ⊢
        split
        · omega
        · split
          · omega
          · exact h.back ha hb

theorem Hold.alone (h : Hold R K) {t : ℕ} (ht : ∀ b, ¬ R t b) : Hold R ((t, 99) :: K) := by
  refine ⟨fun {a} ha => ?_, fun {a} ha hb => ?_, fun {a} ha hb => ?_⟩ <;> simp only [look_cons] at ha ⊢
  · split at ha
    · rename_i h3; subst h3; exact ht
    · exact h.none ha
  · simp only [look_cons] at hb
    split
    · rename_i h3; simp [h3] at hb
    · rename_i h3; simp only [h3, ite_false] at ha hb; exact h.some ha hb
  · simp only [look_cons] at hb
    by_cases h3 : t = a
    · simp [h3] at hb
    · simp only [h3, ite_false] at ha hb ⊢
      split
      · omega
      · exact h.back ha hb

/-- going on from `c` through known pieces and cuts one comes to `u` -/
def cyc (K : List (ℕ × ℕ)) (u : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, c => bif Nat.beq c u then true else
      bif Nat.ble 77 (look K c) then false else cyc K u f (co (look K c))

theorem cyc_sound (hR : Jn m R) (h : Hold R K) {t u : ℕ} (htu : R t u) (f : ℕ) : cyc K u f (co t) = false := by
  obtain ⟨σ, h1, h2⟩ := hR.sig
  have hd : σ (co t) - σ t ≠ 0 := sub_ne_zero.2 (h1 t (hR.lt htu))
  suffices H : ∀ f c, ∀ j : ℕ, σ c = σ t + (j + 1) * (σ (co t) - σ t) → σ c - σ (co c) = σ (co t) - σ t →
      cyc K u f c = false by
    refine H f (co t) 0 (by push_cast; ring) (by rw [co_co])
  intro f
  induction f with
  | zero => intros; rfl
  | succ f ih =>
    intro c j hc hd'
    have hcu : Nat.beq c u = false := by
      rw [nbeq, decide_eq_false_iff_not]; rintro rfl
      have := (h2 t c htu).1
      have h3 : ((j : ℤ) + 1) * (σ (co t) - σ t) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h3 | h3
      · omega
      · exact hd h3
    unfold cyc
    rw [hcu, Bool.cond_false]
    by_cases h77 : 77 ≤ look K c
    · rw [nble, decide_eq_true h77]; rfl
    · rw [nble, decide_eq_false h77, Bool.cond_false]
      obtain ⟨h3, h4⟩ := h2 _ _ (h.some (a := c) (by omega) (by omega))
      exact ih _ (j + 1) (by push_cast; linarith) (by rw [co_co]; linarith)

/-- A certificate. `lf i d`: a leaf with data. `br t c`: the mate of `t` is treated by the chain `c`; `cs c r`: the next token is the
mate, then the rest; `sk r`: the next token cannot be the mate; `fin c`: no mate. -/
inductive Tree
  | lf (i : ℕ) (d : List ℕ)
  | br (t : ℕ) (c : Tree)
  | cs (c r : Tree)
  | sk (r : Tree)
  | fin (c : Tree)

def skip (ban : ℕ → ℕ → Bool) (K : List (ℕ × ℕ)) (t u : ℕ) : Bool :=
  Nat.beq t u || ban t u || (!Nat.beq (look K u) 77 && !Nat.beq (look K u) t) || cyc K u 12 (co t)

/-- at a node the mode is `none`, in a chain it is the token and the next candidate -/
def chk (m : ℕ) (ban : ℕ → ℕ → Bool) (ok : List (ℕ × ℕ) → ℕ → List ℕ → Bool) :
    Tree → Option (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | .lf i d, none, K => ok K i d
  | .br t c, none, K => Nat.ble (t + 1) m && chk m ban ok c (some (t, 0)) K
  | .cs c r, some (t, u), K => Nat.ble (u + 1) m && chk m ban ok c none ((t, u) :: (u, t) :: K) && chk m ban ok r (some (t, u + 1)) K
  | .sk r, some (t, u), K => skip ban K t u && chk m ban ok r (some (t, u + 1)) K
  | .fin c, some (t, u), K => Nat.ble m u && chk m ban ok c none ((t, 99) :: K)
  | _, _, _ => false

theorem chk_sound (hm : m ≤ 77) (hR : Jn m R) {ban : ℕ → ℕ → Bool} (hban : ∀ a b, ban a b = true → ¬ R a b)
    {ok : List (ℕ × ℕ) → ℕ → List ℕ → Bool} {P : Prop} (hok : ∀ K i d, Hold R K → ok K i d = true → P) (c : Tree) :
    (∀ K, Hold R K → chk m ban ok c none K = true → P) ∧
    ∀ K t u, Hold R K → t < m → (∀ v < u, ¬ R t v) → chk m ban ok c (some (t, u)) K = true → P := by
  induction c with
  | lf i d => exact ⟨fun K h h1 => hok K i d h h1, fun K t u _ _ _ h1 => by simp [chk] at h1⟩
  | br t c ih =>
    refine ⟨fun K h h1 => ?_, fun K t u _ _ _ h1 => by simp [chk] at h1⟩
    simp only [chk, Bool.and_eq_true, nble, decide_eq_true_eq] at h1
    exact ih.2 K t 0 h h1.1 (by simp) h1.2
  | cs c r ihc ihr =>
    refine ⟨fun K h h1 => by simp [chk] at h1, fun K t u h ht hu h1 => ?_⟩
    simp only [chk, Bool.and_eq_true, nble, decide_eq_true_eq] at h1
    by_cases htu : R t u
    · exact ihc.1 _ (h.join hR htu (by omega) (by omega)) h1.1.2
    · refine ihr.2 K t (u + 1) h ht (fun v hv => ?_) h1.2
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
      · exact hu v hv
      · exact htu
  | sk r ih =>
    refine ⟨fun K h h1 => by simp [chk] at h1, fun K t u h ht hu h1 => ?_⟩
    simp only [chk, Bool.and_eq_true] at h1
    refine ih.2 K t (u + 1) h ht (fun v hv => ?_) h1.2
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
    · exact hu v hv
    intro htu
    have h2 := h1.1
    simp only [skip, Bool.or_eq_true, nbeq, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h2
    rcases h2 with ((h2 | h2) | ⟨h2, h3⟩) | h2
    · subst h2; exact hR.irr _ htu
    · exact hban _ _ h2 htu
    · have h4 : look K v ≠ 77 := fun h4 => by simp [h4] at h2
      have h5 := h.known hR (hR.symm htu) h4
      simp [h5] at h3
    · rw [cyc_sound hR h htu] at h2; exact absurd h2 (by simp)
  | fin c ih =>
    refine ⟨fun K h h1 => by simp [chk] at h1, fun K t u h ht hu h1 => ?_⟩
    simp only [chk, Bool.and_eq_true, nble, decide_eq_true_eq] at h1
    exact ih.1 _ (h.alone fun b hb => hu b (lt_of_lt_of_le (hR.lt (hR.symm hb)) h1.1) hb) h1.2

end Pancake.FT.SC
