import PancakeBounds.AdaptRows
import PancakeBounds.ShapeList

/-!
# Operations made of shapes

`Lay.Inst`: the letters of an operation form a shape. If the shape is good (`Shape.Good`, one of the finite lists), then the operation can be carried out in every state
in which each stuck pattern contains a relation that does not hold (`Inst.poss`). `coarse_poss`: several such operations, done one after another, can be taken together as one.
-/

namespace Pancake.FT
open Pancake.Rows

/-- the blocks contain exactly the letters of the shape -/
def Shape.Ok (S : Shape) : Prop := (∀ B ∈ S.blk, ∀ i ∈ B, i < S.k) ∧ ∀ i < S.k, ∃ B ∈ S.blk, i ∈ B

theorem head_or {B : List ℕ} {i : ℕ} (h : i ∈ B) : B.head? = some i ∨ ∃ j, [j, i] <:+: B := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem h
  rcases List.eq_nil_or_concat p with rfl | ⟨p, j, rfl⟩
  · left; simp
  · right; exact ⟨j, p, q, by simp⟩
theorem last_or {B : List ℕ} {i : ℕ} (h : i ∈ B) : B.getLast? = some i ∨ ∃ j, [i, j] <:+: B := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem h
  cases q with
  | nil => left; simp
  | cons j q => right; exact ⟨j, p, q, by simp⟩

namespace Adapt
open Long
variable {n K N M : ℕ} {d : Line (Fin n) n K}

/-- The letters of the operation `j` form the shape `S`. `dir i`: the block of the letter `i` is listed from left to right. -/
structure Lay.Inst (L : Lay d N) (j : Fin N) (S : Shape) (g : ℕ → Fin n) (dir : ℕ → Bool) : Prop where
  inj : ∀ i < S.k, ∀ i' < S.k, g i = g i' → i = i'
  bl : ∀ i < S.k, L.Bl (g i) ∧ L.own (g i) = j
  all : ∀ x, L.Bl x → L.own x = j → ∃ i < S.k, g i = x
  up : ∀ q ∈ S.up, d.nx (g q.2) = g q.1
  run : ∀ B ∈ S.blk, ∀ i i', [i, i'] <:+: B → dir i' = dir i ∧
    ((dir i = true ∧ g i ∈ L.gl ∧ (g i' : ℕ) = g i + 1) ∨ (dir i = false ∧ g i' ∈ L.gl ∧ (g i : ℕ) = g i' + 1))
  glue : ∀ x ∈ L.gl, L.own x = j → ∃ B ∈ S.blk, ∃ i i', [i, i'] <:+: B ∧ ((dir i = true ∧ g i = x) ∨ (dir i = false ∧ g i' = x))

namespace Lay
variable {L : Lay d N}

theorem R_insert {j : Fin N} {P : Set (Fin N)} {a : Fin n} : a ∈ L.R (insert j P) ↔ a ∈ L.R P ∨ L.Bl a ∧ L.own a = j := by
  simp only [R, Set.mem_ofPred_eq, Set.mem_insert_iff]; tauto

/-- **An operation whose letters form a good shape can be carried out**, if each stuck pattern contains a relation that does not hold. -/
theorem Inst.poss {j : Fin N} {S : Shape} {g : ℕ → Fin n} {dir : ℕ → Bool} (h : L.Inst j S g dir) (hO : S.Ok) (hS : S.Good)
    {P : Set (Fin N)} {σ : Fin n → Bool} (hσ : L.Sg σ) (hj : j ∉ P)
    (hX : ∀ pat ∈ S.stuck, ∃ x y, (x, y, true) ∈ pat ∧ y < S.k ∧ ¬ d.Stop (L.R (insert j P)) (d.nx (g x)) (g y)) :
    ∃ σ' rows, L.Sg σ' ∧ L.Todo σ' j rows ∧ WorkAll (L.sta P σ) rows := by
  classical
  let a : ℕ → End (Fin n) := fun i => (g i, true)
  let b : ℕ → End (Fin n) := fun i => (d.nx (g i), false)
  have hlk : ∀ i, s(a i, b i) = d.lk (g i) := fun i => rfl
  have hnR : ∀ i < S.k, g i ∉ L.R P := fun i hi h1 => h1.elim (fun h2 => h2 (L.kept _ (h.bl i hi).1)) fun h2 => hj ((h.bl i hi).2 ▸ h2.2)
  have hnA : ∀ i < S.k, g i ∉ L.A P ∧ ∀ x ∈ L.A P, (g i : ℕ) ≠ x + 1 := fun i hi =>
    ⟨fun h1 => hj ((h.bl i hi).2 ▸ h1.2), fun x hx h1 => hj ((h.bl i hi).2 ▸ (L.own_eq x hx.1 _ h1 ▸ hx.2))⟩
  have hcut : L.sta P σ \ S.cutSet a b = d.H (L.R (insert j P)) (con (L.A P) σ) := by
    ext l
    constructor
    · rintro ⟨⟨x, hx, rfl⟩ | h1, h2⟩
      · refine .inl ⟨x, fun h3 => ?_, rfl⟩
        rcases R_insert.1 h3 with h3 | ⟨h3, h4⟩
        · exact hx h3
        · obtain ⟨i, hi, rfl⟩ := h.all x h3 h4
          exact h2 ⟨i, hi, rfl⟩
      · exact .inr h1
    · rintro (⟨x, hx, rfl⟩ | h1)
      · refine ⟨.inl ⟨x, fun h3 => hx (R_insert.2 (.inl h3)), rfl⟩, ?_⟩
        rintro ⟨i, hi, h2⟩
        rw [hlk] at h2
        obtain rfl := d.lk_inj h2
        exact hx (R_insert.2 (.inr (h.bl i hi)))
      · refine ⟨.inr h1, ?_⟩
        rintro ⟨i, hi, h2⟩
        obtain ⟨x, hx, y, hy, rfl⟩ := h1
        rcases Sym2.eq_iff.1 h2 with ⟨h3, -⟩ | ⟨-, h3⟩
        · exact (hnA i hi).1 ((Prod.mk.inj h3).1 ▸ hx)
        · exact (hnA i hi).2 x hx (by rw [← (Prod.mk.inj h3).1]; exact hy)
  have hpc : ∀ {x y u : Fin n} {i : ℕ}, i < S.k → SamePiece (L.sta P σ \ S.cutSet a b) x (g i) → d.Stop (L.R (insert j P)) x u → u = g i := by
    intro x y u i hi h1 h2
    rw [hcut] at h1
    have h3 := piece_con (R_walls _) σ (fun z hz => ⟨R_insert.2 (.inl (A_R z hz).1), fun y hy => R_insert.2 (.inl ((A_R z hz).2 y hy))⟩) h1 h2
      (.self (R_insert.2 (.inr (h.bl i hi))))
    exact ph_eq h3 (hnA i hi).1 (hnA i hi).2
  have hIn : S.In (L.sta P σ) a b := by
    refine ⟨L.real hσ P, fun i hi => .inl ⟨g i, hnR i hi, rfl⟩, h.inj, fun i _ i' _ h1 => by simp [a, b] at h1, fun q hq => ?_, fun i hi i' hi' hne h1 => ?_,
      fun pat hp => ?_⟩
    · simp only [a, b, lower]; rw [h.up q hq]; rfl
    · exact hne (h.inj i hi i' hi' (hpc (y := g i) hi' h1 (.self (R_insert.2 (.inr (h.bl i hi))))))
    · obtain ⟨x, y, h1, h2, h3⟩ := hX pat hp
      refine ⟨_, h1, fun h4 => h3 ?_⟩
      obtain ⟨u, hu⟩ := Line.exists_stop (d := d) (R := L.R (insert j P)) (R_walls _) _ (d.nx (g x)) rfl
      have h5 := hpc (y := g x) h2 h4 hu
      rwa [← h5]
  obtain ⟨u, rows, hM⟩ := hS (Fin n) _ a b hIn
  have hu1 : ∀ i < S.k, (u i).1 = g i := fun i hi => by (hM.ends i hi).elim (fun h1 => by rw [h1]) fun h1 => by rw [h1]; rfl
  let σ' : Fin n → Bool := fun x => if h1 : ∃ i, i < S.k ∧ g i = x then (if dir h1.choose then (u h1.choose).2 else !(u h1.choose).2) else σ x
  have hσ1 : ∀ i < S.k, σ' (g i) = if dir i then (u i).2 else !(u i).2 := fun i hi => by
    have h1 : ∃ i', i' < S.k ∧ g i' = g i := ⟨i, hi, rfl⟩
    have h2 : h1.choose = i := h.inj _ h1.choose_spec.1 i hi h1.choose_spec.2
    simp only [σ', dite_eq_left h1, h2]
  have hσ2 : ∀ x, L.own x ≠ j → σ' x = σ x := fun x hx => by
    have h1 : ¬ ∃ i', i' < S.k ∧ g i' = x := by rintro ⟨i, hi, rfl⟩; exact hx (h.bl i hi).2
    simp only [σ', dite_eq_right h1]
  have hup : ∀ i < S.k, dir i = true → u i = (g i, σ' (g i)) ∧ lower (u i) = (g i, !σ' (g i)) := fun i hi h1 => by
    rw [hσ1 i hi, h1, ite_eq_left rfl, ← hu1 i hi]; exact ⟨rfl, rfl⟩
  have hdn : ∀ i < S.k, dir i = false → u i = (g i, !σ' (g i)) ∧ lower (u i) = (g i, σ' (g i)) := fun i hi h1 => by
    rw [hσ1 i hi, h1, ite_eq_right (by simp), ← hu1 i hi]
    exact ⟨by simp, rfl⟩
  have hrun : ∀ B ∈ S.blk, ∀ i i', [i, i'] <:+: B → i < S.k ∧ i' < S.k := fun B hB i i' h1 =>
    ⟨hO.1 B hB i (h1.subset (by simp)), hO.1 B hB i' (h1.subset (by simp))⟩
  refine ⟨σ', rows, ⟨fun x hx h1 => ?_, fun y hy h1 => ?_⟩, ⟨hM.nodup, fun l => ?_, hM.nonempty, fun l => ?_⟩, hM.works⟩
  · by_cases h2 : L.own x = j
    swap; · rw [hσ2 x h2]; exact hσ.1 x hx h1
    obtain ⟨i, hi, rfl⟩ := h.all x (.inl hx) h2
    obtain ⟨B, hB, hiB⟩ := hO.2 i hi
    cases hd : dir i with
    | true =>
      rcases head_or hiB with h3 | ⟨i₀, h3⟩
      · have h4 := hM.first B hB i h3
        have h5 := (hup i hi hd).1
        rw [h4] at h5
        exact ((Prod.mk.inj h5).2).symm
      · obtain ⟨h4, h5⟩ := h.run B hB i₀ i h3
        rcases h5 with ⟨-, h5, h6⟩ | ⟨h5, -⟩
        · exact absurd ⟨_, h5, h6⟩ h1
        · rw [hd, h5] at h4; simp at h4
    | false =>
      rcases last_or hiB with h3 | ⟨i₁, h3⟩
      · have h4 := hM.last B hB i h3
        have h5 := (hdn i hi hd).1
        rw [h4] at h5
        have := (Prod.mk.inj h5).2
        simpa using this.symm
      · obtain ⟨h4, h5⟩ := h.run B hB i i₁ h3
        rcases h5 with ⟨h5, -⟩ | ⟨-, h5, h6⟩
        · rw [hd] at h5; simp at h5
        · exact absurd ⟨_, h5, h6⟩ h1
  · obtain ⟨x, hx, hyx⟩ := h1
    by_cases h2 : L.own y = j
    swap; · rw [hσ2 y h2]; exact hσ.2 y hy ⟨x, hx, hyx⟩
    obtain ⟨i, hi, rfl⟩ := h.all y (.inr ⟨x, hx, hyx⟩) h2
    obtain ⟨B, hB, hiB⟩ := hO.2 i hi
    cases hd : dir i with
    | true =>
      rcases last_or hiB with h3 | ⟨i₁, h3⟩
      · have h4 := hM.last B hB i h3
        have h5 := (hup i hi hd).1
        rw [h4] at h5
        exact ((Prod.mk.inj h5).2).symm
      · obtain ⟨h4, h5⟩ := h.run B hB i i₁ h3
        rcases h5 with ⟨-, h5, h6⟩ | ⟨h5, -⟩
        · exact absurd h5 hy
        · rw [hd] at h5; simp at h5
    | false =>
      rcases head_or hiB with h3 | ⟨i₀, h3⟩
      · have h4 := hM.first B hB i h3
        have h5 := (hdn i hi hd).1
        rw [h4] at h5
        have := (Prod.mk.inj h5).2
        simpa using this.symm
      · obtain ⟨h4, h5⟩ := h.run B hB i₀ i h3
        rcases h5 with ⟨h5, -⟩ | ⟨-, h5, h6⟩
        · rw [hd, h5] at h4; simp at h4
        · exact absurd h5 hy
  · rw [hM.cuts]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨g i, (h.bl i hi).1, (h.bl i hi).2, rfl⟩
    · rintro ⟨x, h1, h2, rfl⟩; obtain ⟨i, hi, rfl⟩ := h.all x h1 h2; exact ⟨i, hi, rfl⟩
  · rw [hM.contacts]
    have key : ∀ B ∈ S.blk, ∀ i i', [i, i'] <:+: B → (dir i = true → s(lower (u i), u i') = s((g i, !σ' (g i)), (g i', σ' (g i')))) ∧
        (dir i = false → s(lower (u i), u i') = s((g i', !σ' (g i')), (g i, σ' (g i)))) := by
      intro B hB i i' h1
      obtain ⟨hi, hi'⟩ := hrun B hB i i' h1
      have h2 := (h.run B hB i i' h1).1
      constructor
      · intro h3; rw [(hup i hi h3).2, (hup i' hi' (h2.trans h3)).1]
      · intro h3; rw [(hdn i hi h3).2, (hdn i' hi' (h2.trans h3)).1]; exact Sym2.eq_swap
    constructor
    · rintro ⟨B, hB, i, i', h1, rfl⟩
      obtain ⟨hi, hi'⟩ := hrun B hB i i' h1
      rcases (h.run B hB i i' h1).2 with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
      · exact ⟨g i, h3, (h.bl i hi).2, g i', h4, (key B hB i i' h1).1 h2⟩
      · exact ⟨g i', h3, (h.bl i' hi').2, g i, h4, (key B hB i i' h1).2 h2⟩
    · rintro ⟨x, hx, h1, y, hy, rfl⟩
      obtain ⟨B, hB, i, i', h2, h3⟩ := h.glue x hx h1
      refine ⟨B, hB, i, i', h2, ?_⟩
      rcases (h.run B hB i i' h2).2 with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩
      · rcases h3 with ⟨-, rfl⟩ | ⟨h3, -⟩
        · rw [(key B hB i i' h2).1 h4, show y = g i' from Fin.ext (by rw [hy, h6])]
        · rw [h4] at h3; simp at h3
      · rcases h3 with ⟨h3, -⟩ | ⟨-, rfl⟩
        · rw [h4] at h3; simp at h3
        · rw [(key B hB i i' h2).2 h4, show y = g i from Fin.ext (by rw [hy, h6])]

/-! ### Several operations one after another -/

/-- `rows` do what the operations of `Q` have to do -/
structure Do (L : Lay d N) (σ : Fin n → Bool) (Q : Set (Fin N)) (rows : List (Row (Fin n))) : Prop where
  nodup : (rows.flatten.map cut).Nodup
  cuts : ∀ l, (∃ v ∈ rows.flatten, l = cut v) ↔ ∃ a, L.Bl a ∧ L.own a ∈ Q ∧ l = d.lk a
  nonempty : ∀ r ∈ rows, r ≠ []
  contacts : ∀ l, (∃ r ∈ rows, l ∈ contacts r) ↔ ∃ x ∈ L.gl, L.own x ∈ Q ∧ ∃ y : Fin n, (y : ℕ) = x + 1 ∧ l = s((x, !σ x), (y, σ y))

variable (L) in
/-- the same blocks, with larger operations -/
def coarse (f : Fin N → Fin M) : Lay d M where
  gl := L.gl
  own a := f (L.own a)
  own_eq x hx y hy := by rw [L.own_eq x hx y hy]
  kept := L.kept
  above w hw h := by obtain ⟨a, h1, h2, h3⟩ := L.above w hw h; exact ⟨a, h1, h2, by rw [h3]⟩

theorem workAll_app : ∀ {rs rs' : List (Row (Fin n))} {G : Links (Fin n)}, WorkAll G rs → WorkAll (performAll G rs) rs' → WorkAll G (rs ++ rs')
  | [], _, _, _, h => h
  | _ :: _, _, _, h, h' => ⟨h.1, workAll_app h.2 h'⟩

/-- **Operations that are done one after another can be taken together.** An operation has to be possible only if the operations with smaller rank
in the same group are already done. -/
theorem coarse_poss (f : Fin N → Fin M) (rk : Fin N → ℕ)
    (h : ∀ j, (∃ a, L.Bl a ∧ L.own a = j) → ∀ (P : Set (Fin N)) σ, L.Sg σ → j ∉ P → (∀ j', (∃ a, L.Bl a ∧ L.own a = j') → f j' = f j → rk j' < rk j → j' ∈ P) →
      ∃ σ' rows, L.Sg σ' ∧ L.Todo σ' j rows ∧ WorkAll (L.sta P σ) rows) : (L.coarse f).Poss := by
  classical
  have key : ∀ (J : List (Fin N)) (P : Set (Fin N)) (σ : Fin n → Bool), J.Nodup → J.Pairwise (rk · ≤ rk ·) → L.Sg σ → (∀ j ∈ J, j ∉ P) →
      (∀ j ∈ J, ∀ j', (∃ a, L.Bl a ∧ L.own a = j') → f j' = f j → rk j' < rk j → j' ∈ P ∨ j' ∈ J) →
      ∃ σ' rows, L.Sg σ' ∧ (∀ x, L.own x ∉ J → σ' x = σ x) ∧ L.Do σ' {j | j ∈ J} rows ∧ WorkAll (L.sta P σ) rows := by
    intro J
    induction J with
    | nil =>
      intro P σ _ _ hσ _ _
      exact ⟨σ, [], hσ, fun _ _ => rfl, ⟨by simp, by simp, by simp, by simp⟩, trivial⟩
    | cons j J ih =>
      intro P σ hJ hr hσ hP hp
      rw [List.nodup_cons] at hJ
      rw [List.pairwise_cons] at hr
      have hjP := hP j List.mem_cons_self
      obtain ⟨σ₁, r₁, h1, h2, h3⟩ : ∃ σ' rows, L.Sg σ' ∧ L.Todo σ' j rows ∧ WorkAll (L.sta P σ) rows := by
        by_cases hj : ∃ a, L.Bl a ∧ L.own a = j
        · refine h j hj P σ hσ hjP fun j' h4 h5 h6 => ?_
          rcases hp j List.mem_cons_self j' h4 h5 h6 with h7 | h7
          · exact h7
          · rcases List.mem_cons.1 h7 with rfl | h7
            · omega
            · have := hr.1 j' h7; omega
        · refine ⟨σ, [], hσ, ⟨by simp, fun l => ?_, by simp, fun l => ?_⟩, trivial⟩
          · constructor
            · rintro ⟨v, hv, -⟩; simp at hv
            · rintro ⟨a, h1, h2, -⟩; exact absurd ⟨a, h1, h2⟩ hj
          · constructor
            · rintro ⟨v, hv, -⟩; simp at hv
            · rintro ⟨a, h1, h2, -⟩; exact absurd ⟨a, .inl h1, h2⟩ hj
      let σ₂ : Fin n → Bool := fun x => (if L.own x = j then σ₁ else σ) x
      have hσ₂ : L.Sg σ₂ := by
        have := Sg.glue (L := L) (τ := fun i => if i = j then σ₁ else σ) fun i => by by_cases h : i = j <;> simp only [h, ite_true, ite_false]; exacts [h1, hσ]
        exact this
      have e1 : ∀ x, L.own x = j → σ₂ x = σ₁ x := fun x hx => by simp only [σ₂, hx, ite_true]
      have e2 : ∀ x, L.own x ≠ j → σ₂ x = σ x := fun x hx => by simp only [σ₂, hx, ite_false]
      have hT : L.Todo σ₂ j r₁ := h2.congr fun x hx => (e1 x hx).symm
      have hsta : L.sta P σ = L.sta P σ₂ := sta_congr fun x hx => (e2 x fun h => hjP (h ▸ hx)).symm
      have hperf : performAll (L.sta P σ) r₁ = L.sta (insert j P) σ₂ := by rw [hsta]; exact perform_op hσ₂ hjP hT
      obtain ⟨σ₃, r₂, g1, g2, g3, g4⟩ := ih (insert j P) σ₂ hJ.2 hr.2 hσ₂
        (fun k hk h4 => (Set.mem_insert_iff.1 h4).elim (fun h5 => hJ.1 (h5 ▸ hk)) (hP k (List.mem_cons_of_mem _ hk)))
        fun k hk j' h4 h5 h6 => by
          rcases hp k (List.mem_cons_of_mem _ hk) j' h4 h5 h6 with h7 | h7
          · exact .inl (.inr h7)
          · rcases List.mem_cons.1 h7 with h7 | h7
            · exact .inl (.inl h7)
            · exact .inr h7
      have hT' : L.Todo σ₃ j r₁ := hT.congr fun x hx => (g2 x (hx ▸ hJ.1)).symm
      refine ⟨σ₃, r₁ ++ r₂, g1, fun x hx => ?_, ⟨?_, fun l => ?_, ?_, fun l => ?_⟩, workAll_app h3 (by rw [hperf]; exact g4)⟩
      · rw [List.mem_cons, not_or] at hx
        rw [g2 x hx.2, e2 x hx.1]
      · rw [List.flatten_append, List.map_append, List.nodup_append]
        refine ⟨hT'.nodup, g3.nodup, fun l h4 l' h5 h6 => ?_⟩
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h4
        obtain ⟨v', hv', rfl⟩ := List.mem_map.1 h5
        obtain ⟨a, -, h7, h8⟩ := (hT'.cuts _).1 ⟨v, hv, rfl⟩
        obtain ⟨b, -, h9, h10⟩ := (g3.cuts _).1 ⟨v', hv', rfl⟩
        rw [h6, h10] at h8
        obtain rfl := d.lk_inj h8
        exact hJ.1 (h7 ▸ h9)
      · have : (∃ v ∈ (r₁ ++ r₂).flatten, l = cut v) ↔ (∃ v ∈ r₁.flatten, l = cut v) ∨ ∃ v ∈ r₂.flatten, l = cut v := by
          simp only [List.flatten_append, List.mem_append, or_and_right, exists_or]
        rw [this, hT'.cuts, g3.cuts]
        simp only [Set.mem_ofPred_eq, List.mem_cons, or_and_right, and_or_left, exists_or]
      · intro r hr
        rcases List.mem_append.1 hr with hr | hr
        · exact hT'.nonempty r hr
        · exact g3.nonempty r hr
      · have : (∃ r ∈ r₁ ++ r₂, l ∈ contacts r) ↔ (∃ r ∈ r₁, l ∈ contacts r) ∨ ∃ r ∈ r₂, l ∈ contacts r := by
          simp only [List.mem_append, or_and_right, exists_or]
        rw [this, hT'.contacts, g3.contacts]
        simp only [Set.mem_ofPred_eq, List.mem_cons, or_and_right, and_or_left, exists_or]
  intro i S σ hσ hi
  let J := (Finset.univ.filter fun j => f j = i).toList.mergeSort fun a b => decide (rk a ≤ rk b)
  have hJ : ∀ j, j ∈ J ↔ f j = i := fun j => by simp [J]
  obtain ⟨σ', rows, h1, -, h3, h4⟩ := key J {j | f j ∈ S} σ (((List.mergeSort_perm _ _).nodup_iff).2 (Finset.nodup_toList _))
    ((List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _).imp fun h => by simpa using h) hσ
    (fun j hj h => hi ((hJ j).1 hj ▸ h)) fun j hj j' _ h5 _ => .inr ((hJ j').2 (h5.trans ((hJ j).1 hj)))
  refine ⟨σ', rows, h1, ⟨h3.nodup, fun l => ?_, h3.nonempty, fun l => ?_⟩, h4⟩
  · rw [h3.cuts]; simp only [Set.mem_ofPred_eq, hJ]; rfl
  · rw [h3.contacts]; simp only [Set.mem_ofPred_eq, hJ]; rfl
end Lay
end Adapt
end Pancake.FT
