import ReflReduce.Rain

/-! One switch: a tree hexagon that is switched first. -/

namespace ReflReduce

open TheoremD CoreLoop HardCase PathTheorem Classical

universe u
variable {Q V : Type u} [Group Q] [Finite Q] {a b c : Q} {D : Subgroup Q}

/-- the cycles after the switch -/
theorem switch_one [Finite V] (H : Hex a b D) (I : Invs a b c) {col : Q → Q}
    (h0 : Valid a b c col) {v : Q → V} (hsurj : Function.Surjective v)
    (hv : ∀ x y, v x = v y ↔ (fac a b c col).Reachable x y) {S : Finset Q}
    (hfree : ∀ e ∈ S, ∀ x ∈ hexagon a b e, col x = a) (hS : JoinsV a b v S) (hcd : Nat.card V = 2 * S.card + 1)
    {e : Q} (he : e ∈ S) :
    ∃ col₁, Valid a b c col₁ ∧ (∀ x ∈ hexagon a b e, col₁ x = b) ∧ (∀ x, x ∉ hexagon a b e → col₁ x = col x) ∧
      (∀ x y, (fac a b c col).Reachable x y → (fac a b c col₁).Reachable x y) ∧
      (fac a b c col₁).Reachable e (e * a) ∧ (fac a b c col₁).Reachable e (e * b * a) ∧
      (∀ e' ∈ S.erase e, ∀ x ∈ hexagon a b e', col₁ x = a) ∧
      JoinsV a b (fac a b c col₁).connectedComponentMk (S.erase e) ∧
      Nat.card (fac a b c col₁).ConnectedComponent = 2 * (S.erase e).card + 1 := by
  have : Fintype V := Fintype.ofFinite _
  have hne : Nonempty V := ⟨v 1⟩
  rw [Nat.card_eq_fintype_card] at hcd
  obtain ⟨f, hf⟩ := hS.free hcd.ge (fun e' => if e' = e then 1 else 0) (fun e' => if e' = e then 2 else 0)
  have h3 := hf e he
  simp only [ite_true] at h3
  have n1 : f (v e) ≠ f (v (e * a)) := by intro h; linarith [h3.1, h3.2]
  have n2 : f (v e) ≠ f (v (e * b * a)) := by intro h; linarith [h3.1, h3.2]
  have n3 : f (v (e * a)) ≠ f (v (e * b * a)) := by intro h; linarith [h3.1, h3.2]
  obtain ⟨col₁, h4, hin, hout⟩ := Sw.insert_col (T := ∅) H I h0 ⟨h0, fun _ _ h => h, by simp, fun _ => Or.inl rfl⟩ e (hfree e he)
    (fun x => f (v x)) ⟨fun x y hxy => congrArg f ((hv x y).2 hxy), by simp⟩ n1 n2 n3
  have keep := h4.keep
  have rT := h4.rT e (by simp)
  -- values of `v` on a hexagon of the tree
  have hb : ∀ e' ∈ S, ∀ x ∈ hexagon a b e', v (x * b) = v x := fun e' he' x hx =>
    ((hv _ _).2 (I.adj h0 (by simp) x (by rw [hfree e' he' x hx]; exact I.ab.symm)).reachable).symm
  have hval : ∀ e' ∈ S, ∀ x ∈ hexagon a b e', v x = v e' ∨ v x = v (e' * a) ∨ v x = v (e' * b * a) := by
    intro e' he' x hx
    have k1 := hb e' he' e' (mem_hexagon.2 (by simp))
    have k2 := hb e' he' (e' * a) (mem_hexagon.2 (by simp))
    have k3 := hb e' he' (e' * b * a) (mem_hexagon.2 (by simp))
    rcases mem_hexagon.1 hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [k1, k2, k3]
  have hother : ∀ e' ∈ S.erase e, ∀ x ∈ hexagon a b e', col₁ x = a := by
    intro e' he' x hx
    obtain ⟨hne', he'S⟩ := Finset.mem_erase.1 he'
    have hx' : x ∉ hexagon a b e := fun hx' => by
      have hfl := hf e' he'S
      simp only [hne', ite_false] at hfl
      have cst : ∀ y ∈ hexagon a b e', f (v y) = f (v e') := fun y hy => by
        rcases hval e' he'S y hy with h | h | h <;> rw [h]
        · linarith [hfl.1]
        · linarith [hfl.2]
      have hya : x * a ∈ hexagon a b e' := hexagon_a H hx
      have e1 := (cst x hx).trans (cst _ hya).symm
      have k1 := hb e he e (mem_hexagon.2 (by simp))
      have k2 := hb e he (e * a) (mem_hexagon.2 (by simp))
      have k3 := hb e he (e * b * a) (mem_hexagon.2 (by simp))
      have aba : ∀ y : Q, y * a * b * a = y * b * a * b := fun y => by
        rw [mul_assoc, mul_assoc, ← mul_assoc a, H.braid]; simp only [mul_assoc]
      have bab : ∀ y : Q, y * b * a * b * a = y * a * b := fun y => by
        rw [← aba, mul_assoc _ a a, H.a2, mul_one]
      rcases mem_hexagon.1 hx' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact n1 e1
      · rw [k1] at e1; exact n2 e1
      · rw [mul_assoc e, H.a2, mul_one] at e1; exact n1 e1.symm
      · rw [aba, k2, k3] at e1; exact n3 e1
      · rw [mul_assoc (e * b), H.a2, mul_one, k1] at e1; exact n2 e1.symm
      · rw [bab, k2, k3] at e1; exact n3 e1.symm
    rw [hout x hx']; exact hfree e' he'S x hx
  have hJ : JoinsV a b (fac a b c col₁).connectedComponentMk (S.erase e) := by
    intro R hR
    obtain ⟨Q', hQ'⟩ := exists_relV (a := a) (b := b) (c := c) (col := col₁) hsurj fun x y hxy => keep x y ((hv x y).1 hxy)
    have hR' : ∃ R' : Setoid V, ∀ x y : Q, R' (v x) (v y) ↔
        R ((fac a b c col₁).connectedComponentMk x) ((fac a b c col₁).connectedComponentMk y) := by
      refine ⟨Setoid.comap (fun p => (fac a b c col₁).connectedComponentMk (Function.surjInv hsurj p)) R, fun x y => ?_⟩
      have k : ∀ x, (fac a b c col₁).connectedComponentMk (Function.surjInv hsurj (v x)) = (fac a b c col₁).connectedComponentMk x :=
        fun x => SimpleGraph.ConnectedComponent.sound (keep _ _ ((hv _ _).1 (Function.surjInv_eq hsurj (v x))))
      rw [Setoid.comap_rel, k, k]
    obtain ⟨R', hR'⟩ := hR'
    have hall := hS R' fun e' he' => by
      rw [hR', hR']
      by_cases h : e' = e
      · subst h
        rw [SimpleGraph.ConnectedComponent.sound rT.1, SimpleGraph.ConnectedComponent.sound (rT.1.symm.trans rT.2)]
        exact ⟨R.refl _, R.refl _⟩
      · exact hR e' (Finset.mem_erase.2 ⟨h, he'⟩)
    rintro ⟨x⟩ ⟨y⟩
    exact (hR' x y).1 (hall _ _)
  refine ⟨col₁, h4.valid, hin, hout, keep, rT.1, rT.2, hother, hJ, ?_⟩
  have : Fintype (fac a b c col₁).ConnectedComponent := Fintype.ofFinite _
  apply le_antisymm
  · exact joins_card hJ
  · let F : V → V := fun p => if p = v (e * a) ∨ p = v (e * b * a) then v e else p
    have gl : Glue a b c col (insert e ∅) (Setoid.ker fun x => F (v x)) := by
      refine ⟨fun x y hxy => congrArg F ((hv x y).2 hxy), fun e' he' => ?_⟩
      obtain rfl : e' = e := by simpa using he'
      have h1 : F (v e') = v e' := by simp only [F]; split_ifs <;> rfl
      have h2 : F (v (e' * a)) = v e' := by simp [F]
      have h3 : F (v (e' * b * a)) = v e' := by simp [F]
      exact ⟨h1.trans h2.symm, h1.trans h3.symm⟩
    have hmap : ∀ x y, (fac a b c col₁).Reachable x y → F (v x) = F (v y) := by
      rintro x y ⟨w⟩
      induction w with
      | nil => rfl
      | cons hadj _ ih => exact (h4.const I h0 (f := fun x => F (v x)) gl hadj).trans ih
    let Φ : (fac a b c col₁).ConnectedComponent → V := Quot.lift (fun x => F (v x)) hmap
    have hsub : ((Finset.univ.erase (v (e * a))).erase (v (e * b * a)) : Finset V) ⊆ Finset.univ.image Φ := by
      intro p hp
      obtain ⟨p1, p2⟩ := Finset.mem_erase.1 hp
      obtain ⟨p3, -⟩ := Finset.mem_erase.1 p2
      obtain ⟨x, rfl⟩ := hsurj p
      refine Finset.mem_image.2 ⟨(fac a b c col₁).connectedComponentMk x, Finset.mem_univ _, ?_⟩
      change F (v x) = v x
      simp only [F]; rw [if_neg (by tauto)]
    have h5 := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨fun h => n3 (congrArg f h.symm), Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ] at h5
    rw [Nat.card_eq_fintype_card, Finset.card_erase_of_mem he]
    have := Finset.card_pos.2 ⟨e, he⟩
    omega

end ReflReduce
