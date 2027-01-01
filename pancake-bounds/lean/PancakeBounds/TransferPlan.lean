import PancakeBounds.Transfer

/-!
# A plan for a contracted line gives a plan for the line itself, part 2

`Contract.plan` and `Contract.flexible`: `IsPlan` and `Flexible` go over from the contracted line to the line.
-/

namespace Pancake.FT
open Pancake.Rows
variable {α κ : Type}

theorem perm_map_inv {β γ : Type} (f : β → γ) {l m : List γ} (h : l.Perm m) :
    ∀ k : List β, l = k.map f → ∃ k' : List β, k'.Perm k ∧ m = k'.map f := by
  induction h with
  | nil => intro k hk; exact ⟨[], by rw [List.map_eq_nil_iff.1 hk.symm], rfl⟩
  | cons x _ ih =>
    intro k hk
    obtain ⟨a, k1, rfl, rfl, h1⟩ := List.map_eq_cons_iff.1 hk.symm
    obtain ⟨k', h2, h3⟩ := ih k1 h1.symm
    exact ⟨a :: k', h2.cons a, by rw [h3]; rfl⟩
  | swap x y l =>
    intro k hk
    obtain ⟨a, k1, rfl, rfl, h1⟩ := List.map_eq_cons_iff.1 hk.symm
    obtain ⟨b, k2, rfl, rfl, h2⟩ := List.map_eq_cons_iff.1 h1
    exact ⟨b :: a :: k2, .swap _ _ _, by rw [← h2]; rfl⟩
  | trans _ _ ih1 ih2 =>
    intro k hk
    obtain ⟨k1, h1, h2⟩ := ih1 k hk
    obtain ⟨k2, h3, h4⟩ := ih2 k1 h2
    exact ⟨k2, h3.trans h1, h4⟩

namespace Contract
variable {G' F' E' : Links κ} {G J : Links α} {U : Set (End κ)} {ψ : End κ → End α} {π : α → κ}
  {ops : List (List (Row κ))}

/-- the operations with the new names -/
def ups (ψ : End κ → End α) (ops : List (List (Row κ))) : List (List (Row α)) := ops.map (List.map (up ψ))

theorem ups_flatten (ψ : End κ → End α) (ops : List (List (Row κ))) :
    (ups ψ ops).flatten = ops.flatten.map (up ψ) := by rw [ups, List.map_flatten]

theorem ups_visits (ψ : End κ → End α) (ops : List (List (Row κ))) :
    (ups ψ ops).flatten.flatten.map cut = (ops.flatten.flatten.map cut).map (Sym2.map ψ) := by
  rw [ups_flatten]
  induction ops.flatten with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.map_append, List.map_append, List.map_append, ih,
      up_map_cut]

theorem rows_nodup (hp : IsPlan G' F' E' ops) {r : Row κ} (hr : r ∈ ops.flatten) : (r.map cut).Nodup :=
  hp.once.sublist ((List.sublist_flatten_of_mem hr).map cut)

theorem rows_cuts (hp : IsPlan G' F' E' ops) {r : Row κ} (hr : r ∈ ops.flatten) {l} (hl : l ∈ cuts r) : l ∈ G' \ F' := by
  obtain ⟨v, hv, rfl⟩ := hl
  exact (hp.all _).2 ⟨v, List.mem_flatten_of_mem hr hv, rfl⟩

theorem plan (h : Contract G' F' G J U ψ π) (hp : IsPlan G' F' E' ops) : IsPlan G J (Sym2.map ψ '' E') (ups ψ ops) where
  keep l hl := by rw [h.eq]; exact Or.inl hl
  once := by
    rw [ups_visits]
    refine List.Nodup.map_on (fun l hl l' hl' e => ?_) hp.once
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hl
    obtain ⟨v', hv', rfl⟩ := List.mem_map.1 hl'
    exact h.inj2 (h.used _ ((hp.all _).2 ⟨v, hv, rfl⟩)) (h.used _ ((hp.all _).2 ⟨v', hv', rfl⟩)) e
  all l := by
    have h1 : (∃ v ∈ (ups ψ ops).flatten.flatten, l = cut v) ↔ ∃ l' ∈ G' \ F', l = Sym2.map ψ l' := by
      have h2 : (∃ v ∈ (ups ψ ops).flatten.flatten, l = cut v) ↔ l ∈ (ups ψ ops).flatten.flatten.map cut := by
        rw [List.mem_map]; exact ⟨fun ⟨v, hv, e⟩ => ⟨v, hv, e.symm⟩, fun ⟨v, hv, e⟩ => ⟨v, hv, e.symm⟩⟩
      rw [h2, ups_visits, List.mem_map]
      constructor
      · rintro ⟨l', hl', rfl⟩
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hl'
        exact ⟨_, (hp.all _).2 ⟨v, hv, rfl⟩, rfl⟩
      · rintro ⟨l', hl', rfl⟩
        obtain ⟨v, hv, rfl⟩ := (hp.all _).1 hl'
        exact ⟨_, List.mem_map_of_mem hv, rfl⟩
    rw [h1, h.eq]
    constructor
    · rintro ⟨h2 | ⟨l', hl', rfl⟩, h3⟩
      · exact absurd h2 h3
      · exact ⟨l', hl', rfl⟩
    · rintro ⟨l', hl', rfl⟩
      exact ⟨Or.inr ⟨l', hl', rfl⟩, h.not_J (h.used l' hl')⟩
  contacts l := by
    rw [ups_flatten]
    constructor
    · rintro ⟨l', hl', rfl⟩
      obtain ⟨r, hr, h1⟩ := (hp.contacts _).1 hl'
      exact ⟨_, List.mem_map_of_mem hr, by rw [up_contacts]; exact List.mem_map_of_mem h1⟩
    · rintro ⟨_, hr0, h1⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr0
      rw [up_contacts] at h1
      obtain ⟨l', hl', rfl⟩ := List.mem_map.1 h1
      exact ⟨l', (hp.contacts _).2 ⟨r, hr, hl'⟩, rfl⟩
  nonempty := by
    rw [ups_flatten]
    intro _ hr0 e
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr0
    exact hp.nonempty r hr (List.map_eq_nil_iff.1 e)

theorem flexible [DecidableEq κ] [DecidableEq α] (h : Contract G' F' G J U ψ π) (hp : IsPlan G' F' E' ops) {B D : ℕ}
    (hf : Flexible G' ops B D) : Flexible G (ups ψ ops) B D where
  size o ho := by
    obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
    have := hf.size o' ho'
    have e : (o'.map (up ψ)).flatten.length = o'.flatten.length := by
      rw [List.length_flatten, List.length_flatten, List.map_map]
      congr 1
      exact List.map_congr_left fun r _ => by simp [up]
    rw [e]; exact this
  order ops' hops := by
    obtain ⟨ops₁, h1, rfl⟩ := perm_map_inv _ hops.symm ops rfl
    have h2 := (h.all ops₁.flatten (hf.order ops₁ h1)
      (fun r hr => rows_nodup hp ((List.Perm.flatten h1).subset hr))
      (fun r hr l hl => (rows_cuts hp ((List.Perm.flatten h1).subset hr) hl).2)).1
    rwa [← ups_flatten] at h2
  conflict := by
    obtain ⟨K, hK, hc⟩ := hf.conflict
    have hlen : (ups ψ ops).length = ops.length := by simp [ups]
    refine ⟨fun i j => K (i.cast hlen) (j.cast hlen), fun i => ?_, ?_⟩
    · refine le_trans (le_of_eq ?_) (hK (i.cast hlen))
      refine Set.ncard_congr (fun j _ => j.cast hlen) (fun j hj => hj) (fun a b _ _ e => ?_) (fun b hb => ?_)
      · exact Fin.ext (by simpa [Fin.ext_iff] using e)
      · exact ⟨b.cast hlen.symm, by simpa using hb, by simp⟩
    · intro S i j hS hi hj hij ⟨r, hr, r', hr', hm⟩
      have hget : ∀ k : Fin (ups ψ ops).length, (ups ψ ops)[k] = (ops[k.cast hlen]).map (up ψ) := by
        intro k; exact List.getElem_map _
      rw [hget] at hr hr'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hr'
      let S' := S.map fun k => k.cast hlen
      have hcast : Function.Injective fun k : Fin (ups ψ ops).length => k.cast hlen := fun a b e =>
        Fin.ext (by simpa [Fin.ext_iff] using e)
      have hS' : S'.Nodup := hS.map hcast
      have hni : ∀ {k}, k ∉ S → k.cast hlen ∉ S' := fun hk h1 => by
        obtain ⟨k', h2, h3⟩ := List.mem_map.1 h1
        exact hk (hcast h3 ▸ h2)
      refine hc S' _ _ hS' (hni hi) (hni hj) (fun e => hij (hcast e)) ⟨q, hq, q', hq', ?_⟩
      have hmem : ∀ {k : Fin ops.length} {q}, q ∈ ops[k] → q ∈ ops.flatten := fun {k q} h1 =>
        List.mem_flatten.2 ⟨_, List.getElem_mem k.2, h1⟩
      -- the state after the operations in `S`
      have hst : (S.map fun k => (ups ψ ops)[k]).flatten = ((S'.map fun k => ops[k]).flatten).map (up ψ) := by
        rw [List.map_flatten, List.map_map, List.map_map]
        congr 1
        exact List.map_congr_left fun k _ => hget k
      have hperm : ∃ R, (S'.map (fun k => ops[k]) ++ R).Perm ops := by
        have h1 : (S' ++ (List.finRange ops.length).filter fun k => k ∉ S').Perm (List.finRange ops.length) := by
          refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange _)).2 fun k => ?_
          · refine List.nodup_append'.2 ⟨hS', (List.nodup_finRange _).filter _, fun k h2 h3 => ?_⟩
            simpa [h2] using (List.mem_filter.1 h3).2
          · simp only [List.mem_append, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and, iff_true]
            exact em _
        have h2 := h1.map fun k => ops[k]
        rw [List.map_append, show (List.finRange ops.length).map (fun k => ops[k]) = ops from
          List.ext_getElem (by simp) (by simp)] at h2
        exact ⟨_, h2⟩
      obtain ⟨R, hR⟩ := hperm
      have hw := hf.order _ hR
      rw [List.flatten_append] at hw
      have hw1 : WorkAll G' (S'.map fun k => ops[k]).flatten := by
        have key : ∀ (a b : List (Row κ)) (X : Links κ), WorkAll X (a ++ b) → WorkAll X a := by
          intro a
          induction a with
          | nil => intros; trivial
          | cons r a ih => intro b X h1; exact ⟨h1.1, ih b _ h1.2⟩
        exact key _ _ _ hw
      have hsub : ∀ r ∈ (S'.map fun k => ops[k]).flatten, r ∈ ops.flatten := fun r hr => by
        have : r ∈ (S'.map (fun k => ops[k]) ++ R).flatten := by rw [List.flatten_append]; exact List.mem_append_left _ hr
        exact (List.Perm.flatten hR).subset this
      have h2 := (h.all _ hw1 (fun r hr => rows_nodup hp (hsub r hr)) (fun r hr l hl => (rows_cuts hp (hsub r hr) hl).2)).2
      rw [hst] at hm
      obtain ⟨v, hv, v', hv', hsp⟩ := hm
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hv'
      have hU : ∀ {q : Row κ} {u}, q ∈ ops.flatten → u ∈ q → u.1 ∈ U := fun {q u} h1 h3 =>
        h.used _ (rows_cuts hp h1 ⟨u, h3, rfl⟩) _ (by simp [cut])
      refine ⟨u, hu, u', hu', ?_⟩
      have h3 := hsp.map' π (H := performAll G' (S'.map fun k => ops[k]).flatten) fun e f hef => by
        rw [h2.eq] at hef
        rcases hef with h4 | ⟨l, hl, h4⟩
        · exact (h.piJ e f h4).mono_links h2.sub
        · have h5 := h2.used l hl
          induction l using Sym2.ind with | _ a b
          have h6 : SamePiece (performAll G' (S'.map fun k => ops[k]).flatten) (π (ψ a).1) (π (ψ b).1) :=
            (((h.piU a (h5 a (by simp))).mono_links h2.sub).trans _ _ _ (.rel _ _ ⟨a.2, b.2, hl.1⟩)).trans _ _ _
              (((h.piU b (h5 b (by simp))).mono_links h2.sub).symm)
          rw [Sym2.map_mk] at h4
          rcases Sym2.eq_iff.1 h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h6
          · exact h6.symm
      exact (((h.piU _ (hU (hmem hq) hu)).mono_links h2.sub).symm.trans _ _ _ h3).trans _ _ _
        ((h.piU _ (hU (hmem hq') hu')).mono_links h2.sub)

end Contract
end Pancake.FT
