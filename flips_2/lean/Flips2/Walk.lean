import Flips2.Stacks

/-!
# Small `n`: following the walk, with the kernel

If the walk (flip `n - 1`, then the rule) does not come back to its start in fewer than `n!` flips, it has
visited every stack.
-/

namespace Flips2
open List

/-- a long orbit covers everything -/
theorem orbit_all {X : Type*} [Fintype X] [DecidableEq X] {a b : X → X} (ha : Function.Involutive a)
    (hb : Function.Involutive b) (fa : ∀ x, a x ≠ x) (fb : ∀ x, b x ≠ x) (x : X)
    (h : ∀ k, 0 < k → 2 * k < Fintype.card X → (b ∘ a)^[k] x ≠ x) :
    ∀ y, ∃ i, y = (b ∘ a)^[i] x ∨ y = a ((b ∘ a)^[i] x) := by
  have hTi : Function.Injective (b ∘ a) := hb.injective.comp ha.injective
  have hpos : 0 < Function.minimalPeriod (b ∘ a) x :=
    Function.minimalPeriod_pos_of_mem_periodicPts (hTi.mem_periodicPts x)
  set o := Function.minimalPeriod (b ∘ a) x with ho
  have hback : (b ∘ a)^[o] x = x := Function.iterate_minimalPeriod
  have hcard : Fintype.card X ≤ 2 * o := by
    by_contra hc; exact h o hpos (by omega) hback
  have base : ∀ i j, i < o → j < o → (b ∘ a)^[i] x = (b ∘ a)^[j] x → i = j := fun i j hi hj h =>
    Function.iterate_injOn_Iio_minimalPeriod hi hj h
  have cross : ∀ i j, (b ∘ a)^[i] x ≠ a ((b ∘ a)^[j] x) := by
    intro i j h
    have hp : (b ∘ a)^[j * o] x = x := by
      have : Function.IsPeriodicPt (b ∘ a) (j * o) x := (Function.isPeriodicPt_minimalPeriod (b ∘ a) x).const_mul j
      exact this
    have hle : j ≤ j * o := Nat.le_mul_of_pos_right j hpos
    refine no_flip ha hb fa fb (i + (j * o - j)) ((b ∘ a)^[j] x) ?_
    rw [← h, ← Function.iterate_add_apply, show i + (j * o - j) + j = i + j * o by omega,
      Function.iterate_add_apply, hp]
  let f : Fin o ⊕ Fin o → X := fun
    | .inl i => (b ∘ a)^[i] x
    | .inr i => a ((b ∘ a)^[i] x)
  have hf : Function.Injective f := by
    rintro (i | i) (j | j) e
    · exact congrArg _ (Fin.ext (base i j i.2 j.2 e))
    · exact absurd e (cross i j)
    · exact absurd e.symm (cross j i)
    · exact congrArg _ (Fin.ext (base i j i.2 j.2 (ha.injective e)))
  have hs : Function.Surjective f := by
    have : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
      ⟨hf, le_antisymm (Fintype.card_le_of_injective f hf) (by simpa [two_mul] using hcard)⟩
    exact this.2
  intro y
  obtain ⟨i | i, rfl⟩ := hs y
  · exact ⟨i, .inl rfl⟩
  · exact ⟨i, .inr rfl⟩

/-- how many entries of `l` are smaller than `a` -/
def cnt (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: l => bif Nat.blt b a then cnt a l + 1 else cnt a l
/-- the index of a stack in the table -/
def rk : List ℕ → ℕ
  | [] => 0
  | a :: l => cnt a l + (l.length + 1) * rk l

def inT (tab : ℕ) (p : List ℕ) : Bool := tab.testBit (rk p)

/-- the first `k` entries reversed, in front of `acc`, then the rest -/
def rv : ℕ → List ℕ → List ℕ → List ℕ
  | 0, acc, l => acc ++ l
  | _ + 1, acc, [] => acc
  | k + 1, acc, a :: l => rv k (a :: acc) l

theorem rv_eq : ∀ (k : ℕ) (acc l : List ℕ), rv k acc l = (l.take k).reverse ++ acc ++ l.drop k
  | 0, acc, l => by simp [rv]
  | k + 1, acc, [] => by simp [rv]
  | k + 1, acc, a :: l => by simp [rv, rv_eq k]
theorem rv_flip (k : ℕ) (l : List ℕ) : rv k [] l = flip k l := by simp [rv_eq, flip]

/-- force a list to be evaluated before going on -/
def frc {α : Type} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | a :: l, k => frc l fun l' => k (a :: l')
theorem frc_eq {α : Type} : ∀ (l : List ℕ) (k : List ℕ → α), frc l k = k l
  | [], _ => rfl
  | _ :: l, _ => frc_eq l _

/-- one flip of length `n - 1` and one step of the rule -/
def two' (n tab : ℕ) (p : List ℕ) : List ℕ :=
  bif inT tab (flip (n - 1) p) then flip 2 (flip (n - 1) p) else flip n (flip (n - 1) p)
def twoK {α : Type} (n tab : ℕ) (p : List ℕ) (k : List ℕ → α) : α :=
  frc (rv (n - 1) [] p) fun q => bif inT tab q then frc (rv 2 [] q) k else frc (rv n [] q) k
theorem twoK_eq {α : Type} (n tab : ℕ) (p : List ℕ) (k : List ℕ → α) : twoK n tab p k = k (two' n tab p) := by
  unfold twoK two'
  simp only [frc_eq, rv_flip]
  cases inT tab (flip (n - 1) p) <;> simp [frc_eq, rv_flip]

/-- take `f` double steps from `p`; do they avoid `x`, and is `q` the end? -/
def run (n tab : ℕ) (x q : List ℕ) : ℕ → List ℕ → Bool
  | 0, p => p == q
  | f + 1, p => twoK n tab p fun p' => bif p' == x then false else run n tab x q f p'

theorem run_sound {n tab : ℕ} {x q : List ℕ} : ∀ (f : ℕ) (p : List ℕ), run n tab x q f p = true →
    (two' n tab)^[f] p = q ∧ ∀ k, 0 < k → k ≤ f → (two' n tab)^[k] p ≠ x := by
  intro f
  induction f with
  | zero => intro p h; exact ⟨by simpa [run] using h, by omega⟩
  | succ f ih =>
    intro p h
    simp only [run, twoK_eq] at h
    cases hx : two' n tab p == x
    · rw [hx, Bool.cond_false] at h
      obtain ⟨h1, h2⟩ := ih _ h
      refine ⟨h1, fun k hk hkf => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Function.iterate_succ_apply]
      by_cases h0 : k = 0
      · subst h0; simpa using hx
      · exact h2 k (by omega) (by omega)
    · rw [hx, Bool.cond_true] at h; cases h

/-- run through checkpoints that are `f` double steps apart -/
def runs (n tab : ℕ) (x : List ℕ) (f : ℕ) : List ℕ → List (List ℕ) → Bool
  | _, [] => true
  | p, q :: r => run n tab x q f p && runs n tab x f q r

theorem runs_sound {n tab f : ℕ} {x : List ℕ} : ∀ (r : List (List ℕ)) (p : List ℕ), runs n tab x f p r = true →
    ∀ k, 0 < k → k ≤ f * r.length → (two' n tab)^[k] p ≠ x := by
  intro r
  induction r with
  | nil => intro p _ k h1 h2; simp at h2; omega
  | cons q r ih =>
    intro p h k h1 h2
    simp only [runs, Bool.and_eq_true] at h
    obtain ⟨h3, h4⟩ := run_sound f p h.1
    by_cases hk : k ≤ f
    · exact h4 k h1 hk
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + f := ⟨k - f, by omega⟩
      rw [Function.iterate_add_apply, h3]
      refine ih q h.2 j (by omega) ?_
      rw [length_cons, Nat.mul_succ] at h2; omega

theorem runs_append {n tab f : ℕ} {x : List ℕ} : ∀ (r r' : List (List ℕ)) (p : List ℕ),
    runs n tab x f p r = true → runs n tab x f (r.getLastD p) r' = true → runs n tab x f p (r ++ r') = true
  | [], _, _, _, h => h
  | q :: r, r', p, h, h' => by
    simp only [runs, Bool.and_eq_true] at h
    simp only [cons_append, runs, Bool.and_eq_true]
    exact ⟨h.1, runs_append r r' q h.2 (by rwa [getLastD_cons] at h')⟩

/-- all stacks, by adding letters in front -/
def chkS (P : List ℕ → Bool) (r : List ℕ) : ℕ → List ℕ → Bool
  | 0, acc => P acc
  | n + 1, acc => r.all fun a => acc.contains a || chkS P r n (a :: acc)

theorem chkS_sound {P : List ℕ → Bool} {r : List ℕ} : ∀ (n : ℕ) (l acc : List ℕ), l.length = n → (l ++ acc).Nodup →
    (∀ a ∈ l, a ∈ r) → chkS P r n acc = true → P (l ++ acc) = true := by
  intro n
  induction n with
  | zero => intro l acc hl _ _ h; rw [length_eq_zero_iff.1 hl]; exact h
  | succ n ih =>
    intro l acc hl hn hr h
    obtain ⟨l', a, rfl⟩ : ∃ l' a, l = l' ++ [a] := by
      rcases eq_nil_or_concat l with rfl | ⟨l', a, h⟩
      · simp at hl
      · exact ⟨l', a, by simpa using h⟩
    simp only [chkS, all_eq_true, Bool.or_eq_true] at h
    have hna : a ∉ acc := by
      intro hc
      rw [nodup_append] at hn
      exact hn.2.2 a (by simp) a hc rfl
    have h2 := (h a (hr a (by simp))).resolve_left (by simpa using hna)
    have := ih l' (a :: acc) (by simpa using hl) (by simpa using hn) (fun b hb => hr b (by simp [hb])) h2
    simpa using this

/-- the table is a union of 8-cycles -/
def closedT (n tab : ℕ) : Bool :=
  chkS (fun p => bif inT tab p then inT tab (rv 2 [] p) && inT tab (rv n [] p) else true) (range' 1 n) n []

/-- the part of `closedT` about the stacks ending in `a` -/
def closedE (n tab a : ℕ) : Bool :=
  chkS (fun p => bif inT tab p then inT tab (rv 2 [] p) && inT tab (rv n [] p) else true) (range' 1 n) (n - 1) [a]

theorem closedT_of {n tab : ℕ} (hn : 1 ≤ n) (h : ∀ a, 1 ≤ a → a ≤ n → closedE n tab a = true) :
    closedT n tab = true := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [closedT, chkS, all_eq_true, Bool.or_eq_true]
  intro a ha
  rw [mem_range'_1] at ha
  exact .inr (h a ha.1 (by omega))

theorem ham_small {n tab f : ℕ} (hn : 3 ≤ n) (cp : List (List ℕ)) (h1 : closedT n tab = true)
    (h2 : runs n tab (range' 1 n) f (range' 1 n) cp = true) (h3 : n.factorial ≤ 2 * (f * cp.length) + 2) :
    ∃ p, ∃ w : (flipGraph n 2).Walk p p, w.IsHamiltonianCycle := by
  classical
  let S : Set (List ℕ) := {p | inT tab p = true}
  have hS : ∀ p, IsStack n p → p ∈ S → flip 2 p ∈ S ∧ flip n p ∈ S := by
    intro p hp h
    have := chkS_sound n p [] hp.length (by simpa using hp.nodup) (fun a ha => hp.mem_iff.1 ha) h1
    rw [append_nil] at this
    have h' : inT tab p = true := h
    simp only [h', Bool.cond_true, Bool.and_eq_true, rv_flip] at this
    exact this
  refine ham_of_rule hn le_rfl (by omega) S hS ?_
  let a : Stack n → Stack n := fun p => ⟨flip (n - 1) p.1, p.2.flip _⟩
  let b : Stack n → Stack n := fun p => ⟨rule n 2 S p.1, rule_stack p.2⟩
  have ha : Function.Involutive a := fun p => Subtype.ext (flip_invol (by have := p.2.length; omega))
  have hb : Function.Involutive b := rule_invol (by omega) hS
  have hT : ∀ p : Stack n, ((b ∘ a) p).1 = two' n tab p.1 := by
    intro p
    show rule n 2 S (flip (n - 1) p.1) = _
    unfold rule two'
    cases h : inT tab (flip (n - 1) p.1)
    · rw [ite_eq_right (by show ¬ _ = true; rw [h]; simp)]; rfl
    · rw [ite_eq_left (by exact h)]; rfl
  have hTk : ∀ k (p : Stack n), ((b ∘ a)^[k] p).1 = (two' n tab)^[k] p.1 := by
    intro k
    induction k with
    | zero => intro p; rfl
    | succ k ih => intro p; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hT]
  let x : Stack n := ⟨range' 1 n, Perm.refl _⟩
  have all := orbit_all ha hb
    (fun p h => flip_ne p.2.nodup (k := n - 1) (by omega) (by have := p.2.length; omega) (congrArg Subtype.val h))
    (fun p h => rule_ne (by omega) p.2 (congrArg Subtype.val h)) x (by
      intro k hk hk2 h
      rw [card_stack] at hk2
      refine runs_sound cp _ h2 k hk (by omega) ?_
      rw [← hTk k x, h])
  have it : ∀ i, Conn (RStep n 2 S) x.1 ((b ∘ a)^[i] x).1 ∧ Conn (RStep n 2 S) x.1 (a ((b ∘ a)^[i] x)).1 := by
    intro i
    have ex : ∀ p : Stack n, Conn (RStep n 2 S) p.1 (a p).1 := fun p => .of ⟨p.2, .inl rfl⟩
    have ey : ∀ p : Stack n, Conn (RStep n 2 S) p.1 (b p).1 := fun p => .of ⟨p.2, .inr rfl⟩
    induction i with
    | zero => exact ⟨.rfl', ex x⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have h1 := ih.2.trans (ey _)
      exact ⟨h1, h1.trans (ex _)⟩
  have reachAll : ∀ p, IsStack n p → Conn (RStep n 2 S) x.1 p := by
    intro p hp
    obtain ⟨i, h | h⟩ := all ⟨p, hp⟩
    · have := (it i).1; rwa [← h] at this
    · have := (it i).2; rwa [← h] at this
  exact fun p q hp hq => (reachAll p hp).symm.trans (reachAll q hq)

end Flips2
