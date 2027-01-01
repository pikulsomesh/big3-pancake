import OrderFiveSeven.Main
import OrderFiveSeven.Checked.Short77
import OrderFiveSeven.Checked.Place77

/-! `|ac| = |bc| = 7`, first part: a Hamilton cycle unless, for `a, b, c` and also for `b, a, c`, one of 52 words is a power of
`abac`, or one of the relations of `Checked/Short77.lean` holds. -/

namespace OrderFiveSeven

universe u

open Tits HardCase Tiling OrderSix PathTheorem
open OrderFive (HC)

theorem tags77_lt : TagsLt words77.length tags77 := tagsLt_of (fun _ => by funext u v; cases u <;> cases v <;> rfl) (by decide +kernel)

theorem ord77_ok : ∃ cs, runL 7 7 [] ordW cs = true := ⟨[
  ⟨⟨1, 4, 1, 5, .leaf 0xbd214, .leaf 0x6021600603510210600080007⟩, 5, 0x80280, 1⟩,
  ⟨⟨2, 4, 2, 6, .leaf 0xaa8081644, .leaf 0x7139820430651320320300080007⟩, 5, 0x13a20, 3⟩], by decide +kernel⟩

variable {G : Type u} [Group G] {a b c : G}

/-- The loop `(abac)^k` may not work: a word is a power of `abac`, or there are too many short relations for the count. -/
def Hard77 (a b c : G) : Prop := (∃ r < words77.length, Holds words77 a b c r) ∨ ¬ NoExtra a b c extra77 extraP77

variable [Fintype G] [DecidableEq G] {χ : G →* ℤˣ}

/-- |ac| = |bc| = 7: a Hamilton cycle, or the triple is hard -/
theorem side77 (O : OkS a b c 7 7) (L : Loop a b c χ) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite) : HC a b c ∨ Hard77 a b c := by
  by_cases h : Hard77 a b c
  · exact Or.inr h
  obtain ⟨h1, h2⟩ := not_or.1 h
  push Not at h1
  exact Or.inl (side O L hgen hbip tags77_ok (tab77_ok O (not_not.1 h2)) (Or.inl ⟨rfl, rfl, rfl⟩) ord77_ok tags77_lt (Hs := [])
    (fun r hr h => (h1 r hr h).elim) (by decide +kernel) (Or.inl rfl))

/-- `|ac| = |bc| = 7` and `⟨b, c⟩ ∩ a⟨b, c⟩a = 1`: a Hamilton cycle, or `a, b, c` is hard, and `b, a, c` is hard or
`⟨a, c⟩ ∩ b⟨a, c⟩b ≠ 1`. -/
theorem hamilton_cycle_or_hard77 {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hl : orderOf (a * c) = 7) (hm : orderOf (b * c) = 7)
    (hfree : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1) :
    HC a b c ∨ Hard77 a b c ∧
      ((∀ x ∈ Subgroup.closure {a, c}, b * x * b ∈ Subgroup.closure {a, c} → x = 1) → Hard77 b a c) := by
  classical
  have I := invs_of_order ha hb hc hab hac hbc
  have O : OkS a b c 7 7 := ⟨⟨I, h3, hl, hm, hfree⟩, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact Or.inl (hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip)
  have c1 := card_dihedral I
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.closure {b, c})
  rw [c1] at h1
  rcases Nat.even_or_odd (Nat.card (G ⧸ Subgroup.closure {b, c})) with hv | hv
  swap
  · refine Or.inl (hamilton_cycle_of_odd a b c ha hb hc hab hac hbc hgen h3 ?_)
    rw [h1, Nat.mul_div_cancel _ (Nat.mul_pos two_pos (orderOf_pos _))]; exact hv
  obtain ⟨χ, L⟩ := exists_loop ha hb hc hab hac hbc hgen h3 hbip hv
  rcases side77 O L hgen hbip with h | h
  · exact Or.inl h
  by_contra hne
  obtain ⟨hn1, hn2⟩ := not_or.1 hne
  refine hn2 ⟨h, fun hfree' => ?_⟩
  have h3' : (b * a) ^ 3 = 1 := by
    have : b * a = (a * b)⁻¹ := by
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_left I.a2, inv_eq_of_mul_eq_one_left I.b2]
    rw [this, inv_pow, h3, inv_one]
  have O' : OkS b a c 7 7 :=
    ⟨⟨invs_of_order hb ha hc hab.symm hbc hac, h3', hm, hl, hfree'⟩, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  obtain ⟨L', hgen'⟩ := loop_swap O O' L hgen
  have hbip' := hbip
  rw [show ({a, b, c} : Set G) = {b, a, c} from Set.insert_comm a b {c}] at hbip'
  exact (side77 O' L' hgen' hbip').resolve_left fun h => hn1 (hc_swap h)

end OrderFiveSeven

#print axioms OrderFiveSeven.hamilton_cycle_or_hard77
