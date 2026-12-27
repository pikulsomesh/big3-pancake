import PancakeBounds.Drop

/-!
# One batch as a step between stacks, with a code that undoes it

`Step ... w T`: from the stack `T` the rows `w 0, w 1, …` can be carried out with one flip per visit and at
most `N` more flips. The new stack, `w` and a short code determine `T`.
-/

namespace Pancake.FT
open Pancake.Rows

variable {α π ρ : Type}

/-- the row `R` with the pieces `D` has the pattern `β` -/
def OfType {r t : ℕ} (β : Fin r → List (Cut (Fin t))) (R : Row α) (D : List (Stack α)) : Prop :=
  ∃ (vis : Fin t → Visit α) (f : Fin r → Stack α), R = (List.finRange t).map vis ∧ (∀ b, f b ∈ D) ∧
    (∀ b, CL vis (f b) (β b)) ∧ ∀ b b', b ≠ b' → ∀ a ∈ (f b).map Prod.fst, a ∉ (f b').map Prod.fst

/-- The code lists the marked pieces that were on top before the preparing flips. `Φ` gives back the old
stack from the rows, the code, and the stack `T₀` in which the run starts. -/
def Step (G : Links α) (rw : ρ → Row α) (N t r a : ℕ)
    (Φ : (Fin a → ρ) → List (Option (Fin a × Fin r)) → Stack α → Stack α) (w : Fin a → ρ) (T T' : Stack α)
    (code : List (Option (Fin a × Fin r))) : Prop :=
  ∃ T0 : Stack α, code.length ≤ N ∧ Full T' ∧
    (∀ c, ∀ l ∈ contacts (rw (w c)), l ∈ links T') ∧
    (∀ l ∈ G, (∀ c, l ∉ cuts (rw (w c))) → l ∈ links T') ∧
    (∃ m ≤ N + a * t, SReach m T T') ∧ RunS ((List.finRange a).flatMap fun c => rw (w c)) T0 T' ∧ T = Φ w code T0

theorem flat_sreach (B : π → Stack α) {m : ℕ} {W W' : Stack π} (h : SReach m W W') :
    SReach m (flat B W) (flat B W') := by
  induction h with
  | refl W => exact .refl _
  | step A A' _ ih =>
    rw [flat_append] at ih ⊢
    rw [flat_rv] at ih
    exact .step _ _ ih

theorem b_contacts_append_left : ∀ (r r' : Row α), ∀ l ∈ contacts r, l ∈ contacts (r ++ r')
  | [], _, _, h => by simp [contacts] at h
  | [_], _, _, h => by simp [contacts] at h
  | v :: v' :: r, r', l, h => by
    simp only [List.cons_append, contacts, List.mem_cons] at h ⊢
    exact h.imp id (b_contacts_append_left (v' :: r) r' l)

theorem b_contacts_append_right : ∀ (r r' : Row α), ∀ l ∈ contacts r', l ∈ contacts (r ++ r')
  | [], _, _, h => h
  | [v], [], _, h => by simp [contacts] at h
  | [v], v' :: r', l, h => by simp only [List.cons_append, List.nil_append, contacts, List.mem_cons]; exact Or.inr h
  | v :: v' :: r, r', l, h => by
    simp only [List.cons_append, contacts, List.mem_cons]
    exact Or.inr (b_contacts_append_right (v' :: r) r' l h)

/-- the blocks with a landmark that is not a part of the stack -/
def lmB (B : π → Stack α) : Option π → Stack α
  | none => []
  | some p => B p

def lm (W : Stack π) : Stack (Option π) := (none, true) :: W.map fun x => (some x.1, x.2)

theorem flat_lm (B : π → Stack α) (W : Stack π) : flat (lmB B) (lm W) = flat B W := by
  simp only [flat, lm, List.flatMap_cons, List.flatMap_map]
  rfl

theorem lm_fst (W : Stack π) : (lm W).map Prod.fst = none :: (W.map Prod.fst).map some := by
  simp [lm, Function.comp_def]

theorem lm_full {W : Stack π} (h : Full W) : Full (lm W) := by
  refine ⟨?_, fun p => ?_⟩
  · rw [lm_fst, List.nodup_cons]
    exact ⟨by simp, h.1.map (Option.some_injective _)⟩
  · rw [lm_fst]
    cases p with
    | none => simp
    | some p => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (h.2 p))

theorem exists_lm {W0 : Stack (Option π)} (h : Full ((none, true) :: W0)) : ∃ V : Stack π, Full V ∧
    (none, true) :: W0 = lm V := by
  have h1 : ∀ x ∈ W0, x.1 ≠ none := by
    intro x hx e
    have := h.1
    rw [List.map_cons, List.nodup_cons] at this
    exact this.1 (List.mem_map.2 ⟨x, hx, e⟩)
  have h2 : ∀ W0 : Stack (Option π), (∀ x ∈ W0, x.1 ≠ none) → ∃ V : Stack π, W0 = V.map fun x => (some x.1, x.2) := by
    intro W0
    induction W0 with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons x W0 ih =>
      intro h
      obtain ⟨V, rfl⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (h x List.mem_cons_self)
      exact ⟨(p, x.2) :: V, by simp [← hp]⟩
  obtain ⟨V, rfl⟩ := h2 W0 h1
  refine ⟨V, ⟨?_, fun p => ?_⟩, rfl⟩
  · have := h.1
    change ((lm V).map Prod.fst).Nodup at this
    rw [lm_fst, List.nodup_cons] at this
    exact this.2.of_map _
  · have := h.2 (some p)
    change some p ∈ (lm V).map Prod.fst at this
    rw [lm_fst] at this
    simpa using this

theorem idx_cons_ne {κ : Type} [DecidableEq κ] {a b : κ} (h : a ≠ b) (L : List κ) :
    (a :: L).idxOf b = L.idxOf b + 1 := List.idxOf_cons_ne _ h

theorem idx_map {κ κ' : Type} [DecidableEq κ] [DecidableEq κ'] (f : κ → κ') (hf : Function.Injective f) (p : κ) :
    ∀ L : List κ, (L.map f).idxOf (f p) = L.idxOf p
  | [] => rfl
  | q :: L => by
    by_cases h : q = p
    · subst h; rw [List.map_cons, List.idxOf_cons_self, List.idxOf_cons_self]
    · rw [List.map_cons, idx_cons_ne (hf.ne h), idx_cons_ne h, idx_map f hf p L]

theorem place_lm [DecidableEq π] (W : Stack π) (p : π) : place (lm W) (some p) = place W p + 1 := by
  rw [place, lm_fst, idx_cons_ne (by simp), idx_map some (Option.some_injective _), place]

/-- what `batch_run` gives for `a` copies -/
def BatchBound {r t : ℕ} (β : Fin r → List (Cut (Fin t))) (N a : ℕ) (pos : (Fin r → Bool) → Fin r → List ℕ) : Prop :=
  (∀ s b, (pos s b).Perm (List.range a)) ∧
      ∀ {α π : Type} [DecidableEq π] (B : π → Stack α) (W W1 : Stack π) (z : π) (w : ℕ → Fin r → π)
        (ω : ℕ → Fin r → Bool) (s : Fin r → Bool) (τ : Equiv.Perm (Fin r)) (vis : ℕ → Fin t → Visit α),
        Full W → W = (z, true) :: W1 → Columns a W z w ω s (pos s) τ →
        (∀ c < a, Fits B β (vis c) (w c) (ω c)) →
        ∃ (c : List π) (W0 : Stack π) (T' : Stack α), c.length ≤ N ∧
          KReach {p | p = z ∨ ∃ c < a, ∃ b, w c b = p} c W ((z, true) :: W0) ∧
          RunS ((List.range a).flatMap fun c => (List.finRange t).map (vis c)) (flat B ((z, true) :: W0)) T'

/-- the pieces of the rows as blocks -/
structure Located {r t : ℕ} (β : Fin r → List (Cut (Fin t))) (rw : ρ → Row α) (B : π → Stack α)
    (vis : ρ → Fin t → Visit α) (x : ρ → Fin r → π) (ω : ρ → Fin r → Bool) : Prop where
  row : ∀ i, rw i = (List.finRange t).map (vis i)
  fits : ∀ i, Fits B β (vis i) (x i) (ω i)
  inj : ∀ i i' b b', x i b = x i' b' → i = i' ∧ b = b'

theorem exists_located {r t : ℕ} {β : Fin r → List (Cut (Fin t))} {G : Links α} {rw : ρ → Row α}
    {D : ρ → List (Stack α)} (h : RowSys G rw D) (hβ : ∀ i, OfType β (rw i) (D i)) {B : π → Stack α}
    (hB : PieceSplit G B) {T : Stack α} (hT : Full T) (hTG : Realizes T G) :
    ∃ vis x ω, Located β rw B vis x ω := by
  choose vis f h1 h2 h3 h4 using hβ
  have h5 : ∀ i b, ∃ p s, Rows.sgn s (B p) = f i b := fun i b => (h.piece i _ (h2 i b)).block hB hT hTG
  choose x ω h6 using h5
  refine ⟨vis, x, ω, h1, fun i b => by rw [h6]; exact h3 i b, fun i i' b b' e => ?_⟩
  obtain ⟨y, V, h7⟩ := List.exists_cons_of_ne_nil (hB.ne (x i b))
  have h8 : y.1 ∈ (B (x i b)).map Prod.fst := by rw [h7]; simp
  have h9 : y.1 ∈ (f i b).map Prod.fst := by rw [← h6]; exact (sgn_fst _ _).mem_iff.2 h8
  have h10 : y.1 ∈ (f i' b').map Prod.fst := by rw [← h6, ← e]; exact (sgn_fst _ _).mem_iff.2 h8
  have hi : i = i' := by
    by_contra hi
    exact h.disj i i' hi _ (h2 i b) _ (h2 i' b') _ h9 h10
  subst hi
  refine ⟨rfl, ?_⟩
  by_contra hb
  exact h4 i b b' hb _ h9 h10

theorem step_of_columns {r t N a : ℕ} (ha : 0 < a) {β : Fin r → List (Cut (Fin t))} {pos : (Fin r → Bool) → Fin r → List ℕ}
    (hN : BatchBound β N a pos) [DecidableEq π] {G : Links α} {rw : ρ → Row α} {D : ρ → List (Stack α)}
    (h : RowSys G rw D) {B : π → Stack α} (hB : PieceSplit G B) {vis : ρ → Fin t → Visit α}
    {x : ρ → Fin r → π} {ω : ρ → Fin r → Bool} (hL : Located β rw B vis x ω) :
    ∃ Φ : (Fin a → ρ) → List (Option (Fin a × Fin r)) → Stack α → Stack α,
      ∀ (W : Stack π) (w : Fin a → ρ) (s : Fin r → Bool) (τ : Equiv.Perm (Fin r)), Full W → Function.Injective w →
        (∀ c b, (x (w c) b, s b == ω (w c) b) ∈ W) →
        (∀ i i', i < i' → ∀ c c', place W (x (w c) (τ i)) < place W (x (w c') (τ i'))) →
        (∀ b, ∀ c c' : Fin a, (pos s b).idxOf c.1 < (pos s b).idxOf c'.1 →
          place W (x (w c) b) < place W (x (w c') b)) →
        ∃ T' code, Step G rw N t r a Φ w (flat B W) T' code := by
  classical
  let dec : (Fin a → ρ) → Option (Fin a × Fin r) → Option π := fun w o => o.map fun q => x (w q.1) q.2
  let inv : Stack α → Stack π := fun T0 => if hh : ∃ V, T0 = flat B V then hh.choose else []
  have hinv : ∀ V, inv (flat B V) = V := by
    intro V
    have hh : ∃ V', flat B V = flat B V' := ⟨V, rfl⟩
    simp only [inv]
    rw [dite_eq_left hh]
    exact (hB.flat_inj hh.choose_spec).symm
  refine ⟨fun w code T0 => flat (lmB B) ((code.map (dec w)).foldr (fun t S => undo t [] S) (lm (inv T0))), ?_⟩
  intro W w s τ hW hw hs hsep hord
  let e : ℕ → Fin a := fun c => if hc : c < a then ⟨c, hc⟩ else ⟨0, ha⟩
  have he : ∀ c < a, (e c).1 = c := fun c hc => by simp [e, hc]
  have he' : ∀ c : Fin a, e c.1 = c := fun c => Fin.ext (he c.1 c.2)
  have hC : Columns a (lm W) none (fun c b => some (x (w (e c)) b)) (fun c b => ω (w (e c)) b) s (pos s) τ := by
    refine ⟨fun c hc c' hc' b b' h1 => ?_, fun _ _ _ => by simp, fun c hc b => ?_, fun i i' hi c _ c' _ => ?_, fun b => ?_⟩
    · obtain ⟨h2, h3⟩ := hL.inj _ _ _ _ (Option.some_injective _ h1)
      have := congrArg Fin.val (hw h2)
      rw [he c hc, he c' hc'] at this
      exact ⟨this, h3⟩
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun x : End π => (some x.1, x.2)) (hs (e c) b))
    · rw [place_lm, place_lm]; exact Nat.succ_lt_succ (hsep i i' hi _ _)
    · have h1 : (pos s b).Nodup := (hN.1 s b).nodup_iff.2 List.nodup_range
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [place_lm, place_lm]
      refine Nat.succ_lt_succ (hord b _ _ ?_)
      have h2 : ∀ k (hk : k < (pos s b).length), (pos s b)[k] < a := fun k hk =>
        List.mem_range.1 ((hN.1 s b).mem_iff.1 (List.getElem_mem hk))
      rw [he _ (h2 i hi), he _ (h2 j hj), h1.idxOf_getElem, h1.idxOf_getElem]
      exact hij
  obtain ⟨c, W0, T', h1, h2, h3⟩ := hN.2 (lmB B) (lm W) _ none _ _ s τ (fun c => vis (w (e c))) (lm_full hW) rfl hC
    fun c _ b => hL.fits (w (e c)) b
  obtain ⟨V, hV, hWV⟩ := exists_lm (h2.full_stack (lm_full hW))
  rw [hWV] at h2 h3
  rw [flat_lm] at h3
  -- the visits
  have hvis : ((List.range a).flatMap fun c => (List.finRange t).map (vis (w (e c)))) =
      (List.finRange a).flatMap fun c => rw (w c) := by
    have h4 : List.range a = (List.finRange a).map Fin.val := by simp
    rw [h4, List.flatMap_map]
    refine List.flatMap_congr fun c _ => ?_
    rw [he', hL.row]
  rw [hvis] at h3
  have hTV := hB.flat_full hV
  -- the code
  obtain ⟨code, hcode⟩ : ∃ code : List (Option (Fin a × Fin r)), c = code.map (dec w) := by
    have h4 := h2.mem
    clear h1 h2
    induction c with
    | nil => exact ⟨[], rfl⟩
    | cons p c ih =>
      obtain ⟨code, h5⟩ := ih fun q hq => h4 q (List.mem_cons_of_mem _ hq)
      rcases h4 p List.mem_cons_self with h6 | ⟨c', _, b, h6⟩
      · exact ⟨none :: code, by simp [dec, h5, h6]⟩
      · exact ⟨some (e c', b) :: code, by simp [dec, h5, ← h6]⟩
  have hcG : cuts ((List.finRange a).flatMap fun c => rw (w c)) ⊆ links (flat B V) := by
    rintro l ⟨v, hv, rfl⟩
    obtain ⟨c, _, hv⟩ := List.mem_flatMap.1 hv
    exact hB.flat_realizes hV (h.cutsG _ ⟨v, hv, rfl⟩)
  have hnd : (((List.finRange a).flatMap fun c => rw (w c)).map cut).Nodup := by
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun c _ => h.nodup _, (List.nodup_finRange a).imp fun {c c'} hcc => ?_⟩
    intro l h4 h5
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h4
    obtain ⟨v', hv', h6⟩ := List.mem_map.1 h5
    obtain ⟨C, hC, h7⟩ := h.cover _ v hv v.1 (by simp [cut])
    obtain ⟨C', hC', h8⟩ := h.cover _ v' hv' v.1 (by rw [h6]; simp [cut])
    exact h.disj _ _ (fun h9 => hcc (hw h9)) C hC C' hC' _ h7 h8
  refine ⟨T', code, flat B V, ?_, h3.full_stack hTV, ?_, ?_, ?_, h3, ?_⟩
  · rw [hcode, List.length_map] at h1; exact h1
  · intro c l hl
    refine (run_links h3 hTV.1 hnd hcG).2 l ?_
    obtain ⟨U, V', h4⟩ := List.append_of_mem (List.mem_finRange c)
    rw [h4, List.flatMap_append, List.flatMap_cons]
    exact b_contacts_append_right _ _ l (b_contacts_append_left _ _ l hl)
  · intro l hl hlc
    refine (run_links h3 hTV.1 hnd hcG).1 l (hB.flat_realizes hV hl) ?_
    rintro ⟨v, hv, rfl⟩
    obtain ⟨c, _, hv⟩ := List.mem_flatMap.1 hv
    exact hlc c ⟨v, hv, rfl⟩
  · refine ⟨c.length + a * t, by omega, ?_⟩
    have h4 := flat_sreach (lmB B) h2.sreach
    rw [flat_lm, flat_lm] at h4
    refine h4.trans ?_
    have h5 := h3.sreach
    have h6 : ((List.finRange a).flatMap fun c => rw (w c)).length = a * t := by
      rw [List.length_flatMap]
      simp [hL.row]
    rwa [h6] at h5
  · have h4 := h2.recover (lm_full hW).1
    beta_reduce
    rw [hinv, ← hcode, ← h4, flat_lm]

end Pancake.FT
