import PancakeBounds.AdaptSecond

/-!
# Fewer links and fewer operations

`Lay.red`: a layout is cut at more walls, some operations are not carried out, and some kept singles are given up. If every operation can be
carried out in every state of the others, this stays true (`Lay.Poss.red`).
-/

namespace Pancake.FT

theorem perform_mono {α : Type} {X Y : Links α} (h : X ⊆ Y) (r : Row α) : perform X r ⊆ perform Y r := by
  rintro l (⟨h1, h2⟩ | h1)
  · exact .inl ⟨h h1, h2⟩
  · exact .inr h1

theorem workAll_mono {α : Type} : ∀ (rs : List (Row α)) {X Y : Links α}, X ⊆ Y → (rs.flatten.map cut).Nodup →
    (∀ v ∈ rs.flatten, cut v ∈ X) → WorkAll Y rs → WorkAll X rs
  | [], _, _, _, _, _, _ => trivial
  | r :: rs, X, Y, h, hn, hc, hw => by
    have h1 : cuts r ⊆ X := by rintro _ ⟨v, hv, rfl⟩; exact hc v (by simp [hv])
    rw [List.flatten_cons, List.map_append, List.nodup_append'] at hn
    refine ⟨works_mono h h1 hw.1, workAll_mono rs (perform_mono h r) hn.2.1 (fun v hv => .inl ⟨hc v ?_, ?_⟩) hw.2⟩
    · rw [List.flatten_cons]; exact List.mem_append_right _ hv
    · rintro ⟨u, hu, h2⟩
      exact hn.2.2 (List.mem_map_of_mem hu) (h2 ▸ List.mem_map_of_mem hv)

namespace Adapt
open Pancake.Rows Long
variable {n K N : ℕ} {d : Line (Fin n) n K}

/-- the line with the walls `K'`, in which only links below letters of `S` are kept -/
def down (d : Line (Fin n) n K) (K' : ℕ) (S : Set (Fin n)) : Line (Fin n) n K' where
  pos := d.pos
  kept := {a | a ∈ d.kept ∧ a ∈ S ∧ ((d.pos a : ℕ) + 1) % K' ≠ 0}
  inside := by
    rintro a ⟨h1, -, h2⟩
    obtain ⟨b, h3, -⟩ := d.inside a h1
    refine ⟨b, h3, ?_⟩
    rw [h3]; exact Nat.succ_div_of_not_dvd fun h => h2 (Nat.mod_eq_zero_of_dvd h)

theorem down_nx (K' : ℕ) (S : Set (Fin n)) (a : Fin n) : (down d K' S).nx a = d.nx a := rfl
theorem down_lk (K' : ℕ) (S : Set (Fin n)) (a : Fin n) : (down d K' S).lk a = d.lk a := rfl

namespace Lay
variable (L : Lay d N)

/-- the letters whose links below stay -/
def stay (dead : Set (Fin N)) (W : Set (Fin n)) : Set (Fin n) := {a | (L.Bl a ∧ L.own a ∉ dead) ∨ (¬ L.Bl a ∧ a ∉ W)}

/-- The operations `dead` are not carried out, the singles `W` are given up, and there are walls every `K'` places. -/
def red (K' : ℕ) (dead : Set (Fin N)) (W : Set (Fin n)) (h : ∀ a, L.Bl a → L.own a ∉ dead → ((d.pos a : ℕ) + 1) % K' ≠ 0) :
    Lay (down d K' (L.stay dead W)) N where
  gl := {x | x ∈ L.gl ∧ L.own x ∉ dead}
  own := L.own
  own_eq x hx y hy := L.own_eq x hx.1 y hy
  kept x hx := by
    have h1 : L.Bl x ∧ L.own x ∉ dead := by
      rcases hx with hx | ⟨x', hx, hy⟩
      · exact ⟨.inl hx.1, hx.2⟩
      · exact ⟨.inr ⟨x', hx.1, hy⟩, by rw [L.own_eq x' hx.1 x hy]; exact hx.2⟩
    exact ⟨L.kept x h1.1, .inl h1, h x h1.1 h1.2⟩
  above w hw hin := by
    obtain ⟨x, hx, hy⟩ := hin
    obtain ⟨a, h1, h2, h3⟩ := L.above w hw.1 ⟨x, hx.1, hy⟩
    have h4 : L.own a ∉ dead := by rw [h3]; exact hw.2
    refine ⟨a, ?_, h2, h3⟩
    rcases h1 with h1 | ⟨x', h1, h5⟩
    · exact .inl ⟨h1, h4⟩
    · exact .inr ⟨x', ⟨h1, by rw [← L.own_eq x' h1 a h5]; exact h4⟩, h5⟩

variable {L} {K' : ℕ} {dead : Set (Fin N)} {W : Set (Fin n)}
  {h : ∀ a, L.Bl a → L.own a ∉ dead → ((d.pos a : ℕ) + 1) % K' ≠ 0}

theorem red_Bl {a : Fin n} : (L.red K' dead W h).Bl a ↔ L.Bl a ∧ L.own a ∉ dead := by
  constructor
  · rintro (hx | ⟨x', hx, hy⟩)
    · exact ⟨.inl hx.1, hx.2⟩
    · exact ⟨.inr ⟨x', hx.1, hy⟩, by rw [L.own_eq x' hx.1 a hy]; exact hx.2⟩
  · rintro ⟨h1 | ⟨x', h1, h5⟩, h4⟩
    · exact .inl ⟨h1, h4⟩
    · exact .inr ⟨x', ⟨h1, by rw [← L.own_eq x' h1 a h5]; exact h4⟩, h5⟩

theorem red_gl {a : Fin n} : a ∈ (L.red K' dead W h).gl ↔ a ∈ L.gl ∧ L.own a ∉ dead := .rfl

theorem red_kept_single {a : Fin n} (hb : ¬ (L.red K' dead W h).Bl a) :
    a ∈ (down d K' (L.stay dead W)).kept ↔ a ∈ d.kept ∧ ¬ L.Bl a ∧ a ∉ W ∧ ((d.pos a : ℕ) + 1) % K' ≠ 0 := by
  rw [red_Bl] at hb
  constructor
  · rintro ⟨h1, h2 | h2, h3⟩
    · exact absurd h2 hb
    · exact ⟨h1, h2.1, h2.2, h3⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, .inr ⟨h2, h3⟩, h4⟩

theorem Sg.red {σ : Fin n → Bool} (hσ : L.Sg σ) : (L.red K' dead W h).Sg σ := by
  refine ⟨fun x hx h1 => hσ.1 x hx.1 ?_, fun y hy => ?_⟩
  · rintro ⟨x', h2, h3⟩
    exact h1 ⟨x', ⟨h2, by rw [← L.own_eq x' h2 x h3]; exact hx.2⟩, h3⟩
  · rintro ⟨x, hx, h3⟩
    refine hσ.2 y (fun h4 => hy ⟨h4, by rw [L.own_eq x hx.1 y h3]; exact hx.2⟩) ⟨x, hx.1, h3⟩

/-- **What can be done stays possible.** -/
theorem Poss.red (hP : L.Poss) : (L.red K' dead W h).Poss := by
  classical
  intro i S σ hσ hi
  by_cases hd : i ∈ dead
  · refine ⟨σ, [], hσ, ⟨by simp, fun l => ?_, by simp, fun l => ?_⟩, trivial⟩
    · simp only [List.flatten_nil, List.not_mem_nil, false_and, exists_false, false_iff]
      rintro ⟨a, h1, rfl, -⟩
      exact (red_Bl.1 h1).2 hd
    · simp only [List.not_mem_nil, false_and, exists_false, false_iff]
      rintro ⟨a, h1, rfl, -⟩
      exact h1.2 hd
  obtain ⟨σ₀, h0⟩ := L.exists_sg
  let σ₁ : Fin n → Bool := fun x => if L.own x ∈ dead then σ₀ x else σ x
  have h1 : L.Sg σ₁ := by
    refine ⟨fun x h2 h3 => ?_, fun y h2 h3 => ?_⟩
    · by_cases h4 : L.own x ∈ dead
      · simp only [σ₁, h4, ite_true]; exact h0.1 x h2 h3
      · simp only [σ₁, h4, ite_false]
        exact hσ.1 x ⟨h2, h4⟩ fun ⟨x', h5, h6⟩ => h3 ⟨x', h5.1, h6⟩
    · by_cases h4 : L.own y ∈ dead
      · simp only [σ₁, h4, ite_true]; exact h0.2 y h2 h3
      · simp only [σ₁, h4, ite_false]
        obtain ⟨x, h5, h6⟩ := h3
        exact hσ.2 y (fun h7 => h2 h7.1) ⟨x, ⟨h5, by rw [← L.own_eq x h5 y h6]; exact h4⟩, h6⟩
  obtain ⟨σ', rows, g1, g2, g3⟩ := hP i (S \ dead) σ₁ h1 fun h => hi h.1
  have g4 : (L.red K' dead W h).Todo σ' i rows := by
    refine ⟨g2.nodup, fun l => (g2.cuts l).trans ?_, g2.nonempty, fun l => (g2.contacts l).trans ?_⟩
    · refine exists_congr fun a => ⟨fun ⟨h2, h3, h4⟩ => ⟨red_Bl.2 ⟨h2, h3 ▸ hd⟩, h3, h4⟩, fun ⟨h2, h3, h4⟩ => ⟨(red_Bl.1 h2).1, h3, h4⟩⟩
    · refine exists_congr fun a => ⟨fun ⟨h2, h3, h4⟩ => ⟨⟨h2, h3 ▸ hd⟩, h3, h4⟩, fun ⟨h2, h3, h4⟩ => ⟨h2.1, h3, h4⟩⟩
  refine ⟨σ', rows, g1.red, g4, workAll_mono rows (Y := L.sta (S \ dead) σ₁) ?_ g2.nodup (fun v hv => g4.cut_sta hi hv) g3⟩
  rintro l (⟨a, ha, rfl⟩ | ⟨x, hx, y, hy, rfl⟩)
  · refine .inl ⟨a, ?_, rfl⟩
    rintro (h2 | ⟨h2, h3, h4⟩)
    · exact ha (.inl fun h3 => h2 h3.1)
    · exact ha (.inr ⟨red_Bl.2 ⟨h2, h4⟩, h3⟩)
  · refine .inr ⟨x, ⟨hx.1.1, hx.2, hx.1.2⟩, y, hy, ?_⟩
    have h5 : L.own y ∉ dead := by rw [L.own_eq x hx.1.1 y hy]; exact hx.1.2
    have h6 : L.own x ∉ dead := hx.1.2
    simp only [σ₁, h5, h6, ite_false]

end Lay
end Adapt
end Pancake.FT
