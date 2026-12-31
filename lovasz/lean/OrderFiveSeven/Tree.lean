import OrderFiveSeven.Seven
import SmallM.Main

/-! `|ac| = |bc| = 7`: a word of the list `words77` is a power of `t = abac`, and a relation `r` with 3 or 4 letters `a`
holds. The relation joins the points outside the loop. The proof for each word and relation is a tree of cases (`Good`):
which other words are powers of `t`, which points lie on the loop, and at the leaves a contradiction or a list of paths. -/

set_option linter.unusedSectionVars false

namespace OrderFiveSeven

universe u

open Tits HardCase Tiling OrderSix PathTheorem
open OrderFive (HC invRel ev_rev)

/-! ### The data -/

/-- the words of a case: some words of `words77` and some other words `V` -/
def caseW (S : List ℕ) (V : List (List ℕ)) : List (List ℕ) := S.map (words77.getD · []) ++ V
/-- the relations of a case -/
def caseR (S : List ℕ) (V : List (List ℕ)) (r : ℕ) : List (List ℕ) :=
  (caseW S V).flatMap tRel ++ commsW (caseW S V) ++ [cyc (dig r)]

def memL (N : List (List ℕ)) (w : List ℕ) : Bool := N.any (eqL w)
lemma memL_spec {N : List (List ℕ)} {w : List ℕ} (h : memL N w = true) : w ∈ N := by
  obtain ⟨v, hv, h⟩ := List.any_eq_true.1 h
  rw [eqL_spec h]; exact hv

/-- the words that must not be powers of `t` if the points of the path are not on the loop, without those of the list `N` -/
def freeW (m : ℕ) (N : List (List ℕ)) (L : LinkD) : List (List (List ℕ)) :=
  (((ptsW (midW L.s0 L.i0 1) L.ds).flatMap fun w => (List.range (2 * m)).map fun e => evenW (w ++ dw e)).filter fun v => !memL N v).map tRel

/-- the check of a path, with the relations `R` -/
noncomputable def LinkD.okR (l m : ℕ) (Q R N : List (List ℕ)) (L : LinkD) (E : ED) (cs : List CD) : Bool :=
  E.ok l m R (endW (midW L.s0 L.i0 1) L.ds ++ (dw L.e ++ ((midW L.s1 L.i1 1).reverse ++ (zW Q L.z).reverse))) && runL l m R (freeW m N L) cs

/-- the exponent of `t` in a step, if it is known -/
def Stp.val (Ls : List LinkD) : Stp → Option ℤ
  | .F1 => some (-1)
  | .F2 => some 1
  | .L i => match Ls[i]? with
    | some K => match K.z with
      | [] => some 0
      | [(0, s, k)] => some (bif s then -(k : ℤ) else k)
      | _ => none
    | none => none
  | _ => some 0

/-- a walk along steps, forwards or backwards: the last exit and the exponent of `t` -/
def walkS (m : ℕ) (Ls : List LinkD) : List (Stp × Bool) → (Bool × ℕ) × ℤ → Option ((Bool × ℕ) × ℤ)
  | [], x => some x
  | (S, d) :: W, x => match S.val Ls with
    | none => none
    | some v => bif d then (bif neq (S.ends m Ls).1 x.1 then walkS m Ls W ((S.ends m Ls).2, x.2 + v) else none)
      else (bif neq (S.ends m Ls).2 x.1 then walkS m Ls W ((S.ends m Ls).1, x.2 - v) else none)

/-- the check of the steps: the walk `W` goes from the exit `o` to its translate by `t` or its inverse, and the list `S2` joins all exits -/
def joinOk (l m : ℕ) (tg : ℕ → Bool → Bool → List ℕ) (Hs : List ℕ) (Ls : List LinkD) (o : Bool × ℕ) (W : List (Stp × Bool)) (S2 : List Stp) : Bool :=
  okEx m o && ((W.all fun S => S.1.ok l m tg Hs Ls) && ((S2.all fun S => S.ok l m tg Hs Ls) &&
  ((match walkS m Ls W (o, 0) with
    | none => false
    | some x => neq o x.1 && (decide (x.2 = 1) || decide (x.2 = -1))) &&
  (match reach m Ls S2 [o] with
    | none => false
    | some R => [false, true].all fun s => allN (2 * m) fun i => !okEx m (s, i) || R.any (neq (s, i))))))

/-! ### Paths -/

section
variable {G : Type u} [Group G] {a b c : G} {l m : ℕ} {χ : G →* ℤˣ}

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)
set_option quotPrecheck false in
local notation "T0" => Subgroup.zpowers (turn a b c)
set_option quotPrecheck false in
local notation "D[" x "]" => ev a b c (dw x)

variable {Z : Finset (G ⧸ (Subgroup.closure {b, c} : Subgroup G))} (H : LoopX a b c χ (Subgroup.closure {b, c}) Z) (O : OkS a b c l m)
include H O

/-- the steps of a path -/
lemma path_specR (X : Odd3 χ a b c) :
    ∀ {ds : List ℕ} {u : List ℕ}, (∀ g ∈ u, g < 3) → ((ev a b c u : G) : G ⧸ 𝔻) ∉ Z → ((ev a b c (endW u ds) : G) : G ⧸ 𝔻) ∉ Z →
      (∀ w ∈ ptsW u ds, ∀ e < 2 * m, ev a b c (evenW (w ++ dw e)) ∉ T0) →
      HardCase.Rel a b 𝔻 Z (ev a b c u : G) (ev a b c (endW u ds) : G)
  | [], u, _, h, _, _ => HardCase.Rel.refl h
  | [d], u, _, h, h', _ => by
    refine nb (d := D[d]) (dw_mem d) rfl ?_ h h'
    simp [endW, ev_append, ev_cons, mul_assoc]
  | d :: d' :: ds, u, hu, h, h', hp => by
    set w := u ++ (dw d ++ [0]) with hw
    have hw3 : ∀ g ∈ w, g < 3 := by
      intro g hg
      simp only [hw, List.mem_append, List.mem_singleton] at hg
      rcases hg with h | h | rfl
      exacts [hu g h, lt3_dw d g h, by norm_num]
    have h1 : ((ev a b c w : G) : G ⧸ 𝔻) ∉ Z := by
      refine offZ H O fun e he n => ⟨fun h1 => ?_, fun h1 => ?_⟩
      · refine hp w (List.mem_cons_self ..) e he ?_
        have h2 : ev a b c (w ++ dw e) = turn a b c ^ n := by rw [ev_append]; exact h1
        have h3 := ev_parity X (fun g hg => (List.mem_append.1 hg).elim (hw3 g) (lt3_dw e g)) h2
        have h4 : evenW (w ++ dw e) = w ++ dw e := by
          rw [evenW, show Nat.mod (w ++ dw e).length 2 = 0 from h3]; simp
        rw [h4, h2]; exact Subgroup.zpow_mem_zpowers _ n
      · refine hp w (List.mem_cons_self ..) e he ?_
        have h2 : ev a b c (w ++ dw e ++ [0]) = turn a b c ^ n := by rw [ev_append, ev_append, ev_cons, ev_nil, mul_one]; exact h1
        have h3 := ev_parity X (fun g hg => by
          rcases List.mem_append.1 hg with hg | hg
          · exact (List.mem_append.1 hg).elim (hw3 g) (lt3_dw e g)
          · rw [List.mem_singleton.1 hg]; norm_num) h2
        have h4 : evenW (w ++ dw e) = w ++ dw e ++ [0] := by
          rw [List.length_append, List.length_singleton] at h3
          rw [evenW, show Nat.mod (w ++ dw e).length 2 = 1 from by change (w ++ dw e).length % 2 = 1; omega]; rfl
        rw [h4, h2]; exact Subgroup.zpow_mem_zpowers _ n
    have s1 : HardCase.Rel a b 𝔻 Z (ev a b c u : G) (ev a b c w : G) :=
      nb (d := D[d]) (dw_mem d) rfl (by simp [hw, ev_append, ev_cons, mul_assoc]) h h1
    exact s1.trans (path_specR X hw3 h1 h' fun v hv => hp v (List.mem_cons_of_mem _ hv))

lemma link_specR {Q R N : List (List ℕ)} (hQ : ∀ w ∈ Q, ev a b c w ∈ T0) (hR : ∀ v ∈ R, ev a b c v = 1) (hN : ∀ w ∈ N, ev a b c w ∉ T0)
    (X : Odd3 χ a b c) {L : LinkD}
    (h : ∃ E cs, L.okR l m Q R N E cs = true) (h0 : okEx m (L.s0, L.i0) = true) (h1 : okEx m (L.s1, L.i1) = true) :
    HardCase.Rel a b 𝔻 Z (ex a b c (L.s0, L.i0)) (ev a b c (zW Q L.z) • ex a b c (L.s1, L.i1)) := by
  have I := O.I
  obtain ⟨E, cs, h⟩ := h
  rw [LinkD.okR, Bool.and_eq_true] at h
  have h2 := elem_spec I.a2 I.b2 I.c2 (fun v hv => O.base hv) h.1 hR
  rw [ev_append, ev_append, ev_append, ev_rev I, ev_rev I, ← mul_assoc, ← mul_inv_rev, mul_inv_eq_one] at h2
  have hz := zW_mem I hQ L.z
  have e : ((ev a b c (endW (midW L.s0 L.i0 1) L.ds) : G) : G ⧸ 𝔻) = ev a b c (zW Q L.z) • ex a b c (L.s1, L.i1) := by
    rw [← QuotientGroup.mk_mul_of_mem _ (dw_mem (a := a) L.e), h2]; rfl
  rw [← e]
  refine path_specR H O X (lt3_midW _ _) (off_ex H O h0) ?_ fun w hw e he hv => ?_
  · rw [e, H.smul_mem hz]; exact off_ex H O h1
  · set v := evenW (w ++ dw e) with hv'
    cases hm : memL N v with
    | true => exact hN v (memL_spec hm) hv
    | false =>
      refine runL_spec O.toOk ⟨cs, h.2⟩ hR (w := tRel v) (List.mem_map.2 ⟨v, List.mem_filter.2
        ⟨List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨e, List.mem_range.2 he, rfl⟩⟩, by simp [hm]⟩, rfl⟩) ?_
      exact ev_mem_T I (Q := [v]) (fun x hx => by rw [List.mem_singleton.1 hx]; exact hv) (by simp)

/-- **The points outside the loop are connected**, if the list of steps passes the check. -/
theorem connectedR [Finite G] (X : Odd3 χ a b c) {P : List (List ℕ)} {tg : ℕ → Bool → Bool → List ℕ} (hP : TagsOk l m P tg) {Hs : List ℕ}
    (hH : ∀ r, (∃ x u v, r + 2 ∈ tg x u v) → Holds P a b c r → r ∈ Hs) {Ls : List LinkD} {Q R N : List (List ℕ)}
    (hQ : ∀ w ∈ Q, ev a b c w ∈ T0) (hR : ∀ v ∈ R, ev a b c v = 1) (hN : ∀ w ∈ N, ev a b c w ∉ T0)
    (hL : ∀ L ∈ Ls, ∃ E cs, L.okR l m Q R N E cs = true) {o : Bool × ℕ} {W : List (Stp × Bool)} {S2 : List Stp}
    (hS : joinOk l m tg Hs Ls o W S2 = true)
    {p : G ⧸ 𝔻} (hp : p ∉ Z) : HardCase.Rel a b 𝔻 Z (ex a b c o) p := by
  simp only [joinOk, Bool.and_eq_true] at hS
  obtain ⟨s0, s1, s2, s4, s5⟩ := hS
  have oo : ex a b c o ∉ Z := off_ex H O s0
  -- one step
  have sp : ∀ S : Stp, S.ok l m tg Hs Ls = true → ∃ σ ∈ T0, HardCase.Rel a b 𝔻 Z (ex a b c (S.ends m Ls).1) (σ • ex a b c (S.ends m Ls).2) ∧
      ∀ v, S.val Ls = some v → σ = turn a b c ^ v := by
    intro S h3
    have sq := fun h => step_spec H O X hP hH (S := S) (Ls := Ls) h3 h
    cases S with
    | L i =>
      rw [Stp.ok, Bool.and_eq_true, Bool.and_eq_true] at h3
      obtain ⟨⟨h4, h5⟩, -⟩ := h3
      simp only [Stp.ends, Stp.val] at h4 h5 ⊢
      cases h6 : Ls[i]? with
      | none => rw [h6] at h4; simp [okEx] at h4
      | some L =>
        rw [h6] at h4 h5
        refine ⟨_, zW_mem O.I hQ L.z, link_specR H O hQ hR hN X (hL L (List.mem_of_getElem? h6)) h4 h5, fun v hv => ?_⟩
        dsimp only at hv
        have pw : ∀ (w : List ℕ) (k : ℕ), ev a b c (List.replicate k w).flatten = ev a b c w ^ k := by
          intro w k
          induction k with
          | zero => simp
          | succ k ih => rw [List.replicate_succ, List.flatten_cons, ev_append, ih, pow_succ']
        split at hv
        · rename_i hz; rw [hz]; simp only [Option.some.injEq] at hv; rw [← hv]; simp [zW]
        · rename_i s k hz
          simp only [Option.some.injEq] at hv
          rw [hz, ← hv]
          cases s
          · simp [zW, pw, ev_tw]
          · simp [zW, pw, ev_rev O.I, ev_tw]
        · simp at hv
    | B s j => obtain ⟨σ, hσ, h4, h5, -⟩ := sq (by simp); exact ⟨σ, hσ, h4, fun v hv => by rw [h5 rfl]; simp only [Stp.val, Option.some.injEq] at hv; rw [← hv, zpow_zero]⟩
    | C s j => obtain ⟨σ, hσ, h4, h5, -⟩ := sq (by simp); exact ⟨σ, hσ, h4, fun v hv => by rw [h5 rfl]; simp only [Stp.val, Option.some.injEq] at hv; rw [← hv, zpow_zero]⟩
    | F1 => obtain ⟨σ, hσ, h4, -, h5, -⟩ := sq (by simp); exact ⟨σ, hσ, h4, fun v hv => by rw [h5 rfl]; simp only [Stp.val, Option.some.injEq] at hv; rw [← hv, zpow_neg_one]⟩
    | F2 => obtain ⟨σ, hσ, h4, -, -, h5⟩ := sq (by simp); exact ⟨σ, hσ, h4, fun v hv => by rw [h5 rfl]; simp only [Stp.val, Option.some.injEq] at hv; rw [← hv, zpow_one]⟩
  have tz : ∀ k : ℤ, turn a b c ^ k ∈ T0 := fun k => Subgroup.zpow_mem_zpowers _ k
  -- the walk
  have wk : ∀ (W : List (Stp × Bool)) (x x' : (Bool × ℕ) × ℤ), (W.all fun S => S.1.ok l m tg Hs Ls) = true → walkS m Ls W x = some x' →
      HardCase.Rel a b 𝔻 Z (ex a b c o) (turn a b c ^ x.2 • ex a b c x.1) → HardCase.Rel a b 𝔻 Z (ex a b c o) (turn a b c ^ x'.2 • ex a b c x'.1) := by
    intro W
    induction W with
    | nil => intro x x' _ h h'; simp only [walkS, Option.some.injEq] at h; rw [← h]; exact h'
    | cons y W ih =>
      obtain ⟨S, d⟩ := y
      intro x x' h1 h h'
      rw [List.all_cons, Bool.and_eq_true] at h1
      obtain ⟨σ, -, h4, h5⟩ := sp S h1.1
      rw [walkS] at h
      cases h6 : S.val Ls with
      | none => rw [h6] at h; simp at h
      | some v =>
        rw [h6] at h
        rw [h5 v h6] at h4
        cases d with
        | true =>
          simp only [_root_.cond_true] at h
          cases h7 : neq (S.ends m Ls).1 x.1 with
          | false => rw [h7] at h; simp at h
          | true =>
            rw [h7, _root_.cond_true] at h
            refine ih _ _ h1.2 h ?_
            rw [← neq_spec h7] at h'
            have := H.rel_smul (tz x.2) h4
            rw [smul_smul, ← zpow_add] at this
            exact h'.trans this
        | false =>
          simp only [_root_.cond_false] at h
          cases h7 : neq (S.ends m Ls).2 x.1 with
          | false => rw [h7] at h; simp at h
          | true =>
            rw [h7, _root_.cond_true] at h
            refine ih _ _ h1.2 h ?_
            rw [← neq_spec h7] at h'
            have := H.rel_smul (tz (x.2 - v)) h4
            rw [smul_smul, ← zpow_add, sub_add_cancel] at this
            exact h'.trans this.symm
  have r2 : HardCase.Rel a b 𝔻 Z (ex a b c o) (turn a b c • ex a b c o) := by
    cases h : walkS m Ls W (o, 0) with
    | none => rw [h] at s4; simp at s4
    | some x =>
      rw [h] at s4
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at s4
      have h1 := wk W _ _ s1 h (by simpa using HardCase.Rel.refl oo)
      rw [← neq_spec s4.1] at h1
      rcases s4.2 with h2 | h2
      · rw [h2, zpow_one] at h1; exact h1
      · rw [h2] at h1
        have := H.rel_smul (tz 1) h1
        rw [smul_smul, ← zpow_add, zpow_one] at this
        simpa using this.symm
  have r3 : ∀ τ ∈ T0, HardCase.Rel a b 𝔻 Z (ex a b c o) (τ • ex a b c o) := fun τ hτ => by
    have := LoopX.walk (f := fun τ => τ • ex a b c o) (by simpa using oo) (fun τ hτ => by
      have := H.rel_smul hτ r2
      rwa [smul_smul] at this) hτ
    simpa using this
  -- all exits
  have r4 : ∀ n, okEx m n = true → n.2 < 2 * m → Lk a b c Z (ex a b c o) (ex a b c n) := by
    rintro ⟨s, i⟩ hn hi
    cases h : reach m Ls S2 [o] with
    | none => rw [h] at s5; simp at s5
    | some R =>
      rw [h] at s5
      have h1 := allN_spec (List.all_eq_true.1 s5 s (by cases s <;> simp)) hi
      rw [hn] at h1
      simp only [Bool.not_true, Bool.false_or] at h1
      obtain ⟨n, h1, h2⟩ := List.any_eq_true.1 h1
      rw [neq_spec h2]
      refine reach_spec (Q := fun n n' => Lk a b c Z (ex a b c n) (ex a b c n')) (fun _ _ h => Lk.symm H h) (fun _ _ _ h h' => Lk.trans H h h')
        (fun S hS => ?_) (fun n hn => ?_) h n h1
      · obtain ⟨σ, hσ, h4, -⟩ := sp S (List.all_eq_true.1 s2 S hS)
        exact ⟨σ, hσ, h4⟩
      · rw [List.mem_singleton.1 hn]; exact ⟨1, one_mem _, by rw [one_smul]; exact HardCase.Rel.refl oo⟩
  obtain ⟨g, ⟨h1, h2⟩, h3⟩ := H.cover hp
  obtain ⟨τ, hτ, n, hn, hi, e⟩ := ex_of_out H O h1 h2
  obtain ⟨σ, hσ, h4⟩ := r4 n hn hi
  rw [e] at h3
  have hs : τ * σ⁻¹ ∈ T0 := mul_mem hτ (inv_mem hσ)
  have h5 := H.rel_smul hs h4
  rw [smul_smul, inv_mul_cancel_right] at h5
  exact ((r3 _ hs).trans h5).trans h3

end

/-! ### One side -/

section
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G} {l m : ℕ} {χ : G →* ℤˣ}

/-- `side`, with any proof that the points outside the loop are connected -/
theorem side_of (O : OkS a b c l m) (L : Loop a b c χ) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    {P : List (List ℕ)} {tg : ℕ → Bool → Bool → List ℕ} (hP : TagsOk l m P tg)
    {T : Tab} {V E : ℕ} (hT : TabH a b c m T V E) (hV : Bd m V E) (ho : ∃ cs, runL l m [] ordW cs = true)
    (hlt : TagsLt P.length tg) {Hs : List ℕ} (hH : ∀ r < P.length, Holds P a b c r → r ∈ Hs) (hx : noHex tg Hs = true)
    (o : G ⧸ (Subgroup.closure {b, c} : Subgroup G))
    (hc : (∀ r, (∃ x u v, r + 2 ∈ tg x u v) → Holds P a b c r → r ∈ Hs) → ∀ Z, LoopX a b c χ (Subgroup.closure {b, c}) Z →
      ∀ p ∉ Z, HardCase.Rel a b (Subgroup.closure {b, c}) Z o p) : HC a b c := by
  classical
  replace hH : ∀ r, (∃ x u v, r + 2 ∈ tg x u v) → Holds P a b c r → r ∈ Hs := fun r ⟨x, u, v, h⟩ h1 =>
    hH r (by have := hlt x u v _ h; omega) h1
  have I := O.I
  have X : Odd3 χ a b c := ⟨L.xa, L.xb, L.xc⟩
  have two : ∀ {x : G}, x * x = 1 → x ≠ 1 → orderOf x = 2 := fun h h' => orderOf_eq_prime (by rwa [pow_two]) h'
  have ha := two I.a2 I.a1
  have hb := two I.b2 I.b1
  have hc' := two I.c2 I.c1
  have hl : 4 ≤ l := by rcases O.l57 with h | h <;> omega
  have hm : 5 ≤ m := by rcases O.h57 with h | h <;> omega
  let cs := (triM l m hl hm).toCoxeterSystem
  obtain ⟨π, hπ⟩ := exists_map hl hm cs I.a2 I.b2 I.c2 O.h3
    (by rw [← O.hm]; exact pow_orderOf_eq_one _) (by rw [← O.hl]; exact pow_orderOf_eq_one _)
  have S := ps_of hP hπ O X (fun r h i hi u v ht => noHex_spec hx r (hH r ⟨i, u, v, ht⟩ h) i hi u v ht) L (three_le O ho)
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, L.braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, a_not O⟩
  let Z : Finset (G ⧸ Subgroup.closure {b, c}) :=
    Finset.univ.filter fun p => p ∈ loopPoints a b c (Subgroup.closure {b, c})
  have hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c (Subgroup.closure {b, c}) := fun p => by simp [Z]
  have hcut := fun (B : Finset (G ⧸ Subgroup.closure {b, c})) (_ : Disjoint B Z) h => cut57 S O hT hV X hZ H B h
  have hd := S.hd (by rw [O.hm]; exact hm)
  have HX := L.loopX rfl S.h2k S.hring hZ
  exact loop_connected_hamiltonian a b c ha hb hc' I.ab I.ac I.bc hgen O.h3 hbip L.even hd S.h2k S.hring Z hZ
    (fun p hp => hc hH Z HX p hp) hcut

end

/-! ### The tree of cases -/

/-- the words of `words77` that put two points of the loop on a hexagon -/
def hexL : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

/-- A Hamilton cycle whenever the words with numbers in `S` and the words of `V` are powers of `t`, those of `N` and of `hexL` are not, and
the relation number `r` holds. -/
def Good (S : List ℕ) (V N : List (List ℕ)) (r : ℕ) : Prop :=
  ∀ {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G} {χ : G →* ℤˣ}, OkS a b c 7 7 → Loop a b c χ →
    Subgroup.closure {a, b, c} = ⊤ → (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite → NoExtra a b c extra77 extraP77 →
    (∀ j ∈ hexL, ¬ Holds words77 a b c j) → (∀ j ∈ S, Holds words77 a b c j) → (∀ w ∈ V, ev a b c w ∈ Subgroup.zpowers (turn a b c)) →
    (∀ w ∈ N, ev a b c w ∉ Subgroup.zpowers (turn a b c)) → ev a b c (cyc (dig r)) = 1 → HC a b c

lemma caseW_spec {G : Type u} [Group G] {a b c : G} {S : List ℕ} {V : List (List ℕ)} (hS : ∀ j ∈ S, Holds words77 a b c j)
    (hV : ∀ w ∈ V, ev a b c w ∈ Subgroup.zpowers (turn a b c)) : ∀ w ∈ caseW S V, ev a b c w ∈ Subgroup.zpowers (turn a b c) := by
  intro w hw
  rcases List.mem_append.1 hw with hw | hw
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw
    obtain ⟨n, hn⟩ := hS j hj
    rw [hn]; exact Subgroup.zpow_mem_zpowers _ n
  · exact hV w hw

lemma caseR_spec {G : Type u} [Group G] {a b c : G} (I : TheoremD.Invs a b c) {S : List ℕ} {V : List (List ℕ)} {r : ℕ}
    (hS : ∀ j ∈ S, Holds words77 a b c j) (hV : ∀ w ∈ V, ev a b c w ∈ Subgroup.zpowers (turn a b c)) (hr : ev a b c (cyc (dig r)) = 1) :
    ∀ v ∈ caseR S V r, ev a b c v = 1 := by
  intro v hv
  rcases List.mem_append.1 hv with hv | hv
  · exact link_rel I (caseW_spec hS hV) v hv
  · rw [List.mem_singleton.1 hv]; exact hr

variable {S : List ℕ} {V N : List (List ℕ)} {r : ℕ}

theorem Good.excl {C : CD} (h : C.ok 7 7 (caseR S V r) = true) : Good.{u} S V N r := by
  intro G _ _ _ a b c χ O _ _ _ _ _ hS hV _ hr
  exact (excluded O.toOk h (caseR_spec O.I hS hV hr)).elim

theorem Good.case (v : List ℕ) (h1 : Good.{u} S (V ++ [v]) N r) (h2 : Good.{u} S V (N ++ [v]) r) : Good.{u} S V N r := by
  intro G _ _ _ a b c χ O L hgen hbip hE hX hS hV hN hr
  by_cases h : ev a b c v ∈ Subgroup.zpowers (turn a b c)
  · refine h1 O L hgen hbip hE hX hS (fun w hw => ?_) hN hr
    rcases List.mem_append.1 hw with hw | hw
    · exact hV w hw
    · rw [List.mem_singleton.1 hw]; exact h
  · refine h2 O L hgen hbip hE hX hS hV (fun w hw => ?_) hr
    rcases List.mem_append.1 hw with hw | hw
    · exact hN w hw
    · rw [List.mem_singleton.1 hw]; exact h

/-- less is assumed -/
theorem Good.mono {S' : List ℕ} {V' N' : List (List ℕ)} (h : Good.{u} S V N r) (hs : (S.all fun i => S'.any (Nat.beq i)) = true) (hv : V.all (memL V') = true)
    (hn : N.all (memL N') = true) : Good.{u} S' V' N' r := by
  intro G _ _ _ a b c χ O L hgen hbip hE hX hS hV hN hr
  refine h O L hgen hbip hE hX (fun j hj => ?_) (fun w hw => hV w (memL_spec (List.all_eq_true.1 hv w hw)))
    (fun w hw => hN w (memL_spec (List.all_eq_true.1 hn w hw))) hr
  obtain ⟨i, hi, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 hs j hj)
  rw [Nat.eq_of_beq_eq_true e]; exact hS i hi

/-- the pairs of words that are not both powers of `t`: for each number the bits of the others -/
def coverOk (B : List ℕ) (S Hs J : List ℕ) : Bool :=
  allN words77.length fun j => Hs.any (Nat.beq j) || (hexL.any (Nat.beq j) || ((S.any fun i => bit (B.getD i 0) j) || J.any (Nat.beq j)))

/-- the pairs in the table `B` are impossible -/
def PairsOk (B : List ℕ) : Prop := ∀ i j, bit (B.getD i 0) j = true → ∃ C : CD, C.ok 7 7 (tRel (words77.getD i []) ++ tRel (words77.getD j [])) = true

theorem Good.conn {B : List ℕ} (hB : PairsOk B) (Hs J : List ℕ) (Ls : List LinkD) (o : Bool × ℕ) (W : List (Stp × Bool)) (S2 : List Stp)
    (hL : ∀ K ∈ Ls, ∃ E cs, K.okR 7 7 (caseW S V) (caseR S V r) N E cs = true)
    (h : (noHex tags77 Hs && (coverOk B S Hs J && joinOk 7 7 tags77 Hs Ls o W S2)) = true)
    (hJ : ∀ j ∈ J, Good.{u} (S ++ [j]) V N r) : Good.{u} S V N r := by
  intro G _ _ _ a b c χ O L hgen hbip hE hX hS hV hN hr
  by_cases hj : ∃ j ∈ J, Holds words77 a b c j
  · obtain ⟨j, hj, h1⟩ := hj
    refine hJ j hj O L hgen hbip hE hX (fun i hi => ?_) hV hN hr
    rcases List.mem_append.1 hi with hi | hi
    · exact hS i hi
    · rw [List.mem_singleton.1 hi]; exact h1
  push Not at hj
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have X : Odd3 χ a b c := ⟨L.xa, L.xb, L.xc⟩
  have tr : ∀ {j}, Holds words77 a b c j → ∀ v ∈ tRel (words77.getD j []), ev a b c v = 1 := fun {j} ⟨n, hn⟩ =>
    ev_mem_T O.I (Q := [words77.getD j []]) (fun w hw => by rw [List.mem_singleton.1 hw, hn]; exact Subgroup.zpow_mem_zpowers _ n) (by simp)
  refine side_of O L hgen hbip tags77_ok (tab77_ok O hE) (Or.inl ⟨rfl, rfl, rfl⟩) ord77_ok tags77_lt (Hs := Hs) (fun j hj1 h1 => ?_) h.1
    (ex a b c o) fun hH Z HX p hp => connectedR HX O X tags77_ok hH (caseW_spec hS hV) (caseR_spec O.I hS hV hr) hN hL h.2.2 hp
  have h2 := allN_spec h.2.1 hj1
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h2
  have mem : ∀ {L : List ℕ}, L.any (Nat.beq j) = true → j ∈ L := fun h => by
    obtain ⟨i, hi, e⟩ := List.any_eq_true.1 h
    rw [Nat.eq_of_beq_eq_true e]; exact hi
  rcases h2 with h2 | h2 | h2 | h2
  · exact mem h2
  · exact (hX j (mem h2) h1).elim
  · obtain ⟨i, hi, e⟩ := List.any_eq_true.1 h2
    obtain ⟨C, hC⟩ := hB i j e
    exact (excluded O.toOk hC fun v hv => (List.mem_append.1 hv).elim (tr (hS i hi) v) (tr h1 v)).elim
  · exact (hj j (mem h2) h1).elim

/-- Without a Hamilton cycle there is a relation with 3 or 4 letters `a`. -/
theorem exists_relation {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G} {χ : G →* ℤˣ} (O : OkS a b c 7 7) (L : Loop a b c χ)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (hE : NoExtra a b c extra77 extraP77) : HC a b c ∨ ∃ i, Hol tab77 a b c i := by
  have I := O.I
  have X : Odd3 χ a b c := ⟨L.xa, L.xb, L.xc⟩
  have two : ∀ {x : G}, x * x = 1 → x ≠ 1 → orderOf x = 2 := fun h h' => orderOf_eq_prime (by rwa [pow_two]) h'
  by_cases hG : OddOrders.NoShort a b (Subgroup.closure {b, c})
  · exact Or.inl (SmallM.hamilton_cycle_of_noShort a b c (two I.a2 I.a1) (two I.b2 I.b1) (two I.c2 I.c1) I.ab I.ac I.bc hgen O.h3 hG (by rw [O.hm]))
  refine Or.inr ?_
  have hT := tab77_ok O hE
  rw [OddOrders.NoShort] at hG
  push Not at hG
  obtain ⟨l, h0, h4, hx, h1⟩ := hG
  have dx : ∀ x ∈ l, ∃ i, 2 ≤ i ∧ i < 14 ∧ ev a b c (dw i) = x := fun x hxl => by
    obtain ⟨hD, x1, xb⟩ := hx x hxl
    obtain ⟨i, hi, e⟩ := D_ex O hD
    refine ⟨i, ?_, hi, e⟩
    by_contra h
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact x1 (by rw [← e, ev_dw0])
    · exact xb (by rw [← e, ev_dw1])
  match l, h0, h4, h1, dx with
  | [x], _, _, h1, dx =>
    obtain ⟨i, -, -, rfl⟩ := dx x (by simp)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h1
    exact (a_not O (by rw [eq_inv_of_mul_eq_one_left h1]; exact inv_mem (dw_mem i))).elim
  | [x, y], _, _, h1, dx =>
    obtain ⟨i, hi, hi', rfl⟩ := dx x (by simp)
    obtain ⟨j, -, -, rfl⟩ := dx y (by simp)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h1
    refine (free' O (x := i) (by omega) hi' ?_).elim
    rw [← mul_assoc] at h1
    rw [eq_inv_of_mul_eq_one_left h1]; exact inv_mem (dw_mem j)
  | [x, y, z], _, _, h1, dx =>
    obtain ⟨i, hi, hi', rfl⟩ := dx x (by simp)
    obtain ⟨j, hj, hj', rfl⟩ := dx y (by simp)
    obtain ⟨k, hk, hk', rfl⟩ := dx z (by simp)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h1
    have e : wd 7 i 12 (j - 2) k = [i, j, k] := by
      have : ∀ j, 2 ≤ j → j < 14 → wd 7 i 12 (j - 2) k = [i, j, k] := by intro j h h'; interval_cases j <;> rfl
      exact this j hj hj'
    obtain ⟨n, h, -⟩ := reason O hT X (z := i) (e := 12) (f := j - 2) (y := k) hi' (by norm_num) (by omega) hk' (by omega)
      (by rw [e, cyc_cons, cyc_cons, cyc_cons, cyc_nil, mul_one]; simpa only [mul_assoc] using h1)
    exact ⟨n, h⟩
  | [w, x, y, z], _, _, h1, dx =>
    obtain ⟨q, hq, hq', rfl⟩ := dx w (by simp)
    obtain ⟨i, hi, hi', rfl⟩ := dx x (by simp)
    obtain ⟨j, hj, hj', rfl⟩ := dx y (by simp)
    obtain ⟨k, hk, hk', rfl⟩ := dx z (by simp)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h1
    have e : wd 7 i (invD 7 q - 2) (j - 2) k = [q, i, j, k] := by
      have : ∀ j, 2 ≤ j → j < 14 → ∀ q, 2 ≤ q → q < 14 → wd 7 i (invD 7 q - 2) (j - 2) k = [q, i, j, k] := by
        intro j h h' q h2 h2'; interval_cases j <;> interval_cases q <;> rfl
      exact this j hj hj' q hq hq'
    have e2 : 2 ≤ invD 7 q ∧ invD 7 q < 14 := by
      have : ∀ q, 2 ≤ q → q < 14 → 2 ≤ invD 7 q ∧ invD 7 q < 14 := by decide
      exact this q hq hq'
    obtain ⟨n, h, -⟩ := reason O hT X (z := i) (e := invD 7 q - 2) (f := j - 2) (y := k) hi' (by omega) (by omega) hk' (by omega)
      (by rw [e, cyc_cons, cyc_cons, cyc_cons, cyc_cons, cyc_nil, mul_one]; simpa only [mul_assoc] using h1)
    exact ⟨n, h⟩

end OrderFiveSeven

#print axioms OrderFiveSeven.Good.conn
#print axioms OrderFiveSeven.exists_relation
