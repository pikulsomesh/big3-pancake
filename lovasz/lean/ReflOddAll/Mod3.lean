import ReflOddAll.Grow

/-! A tree of hexagons on weighted cycles, and a sign for each cycle. Parts of the tree are found such that
the weight of no class without `o` is 0 modulo 3, and the weight of the class of `o`, with the signs, is not
a given number modulo 3. -/

namespace ReflOddAll

open HardCase PathTheorem CoreLoop OddOrders Finset
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- what a class of weight `n` counts -/
def ph (n : ℕ) : ℤ := if n = 0 then 0 else if n % 3 = 0 then -3 else if n % 3 = 1 then 1 else -1

lemma ph_pos {n : ℕ} (h : 1 ≤ n) : n % 3 = 0 ∧ ph n = -3 ∨ n % 3 = 1 ∧ ph n = 1 ∨ n % 3 = 2 ∧ ph n = -1 := by
  unfold ph; split_ifs <;> omega

lemma ph_add {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (h : 3 ∣ x) :
    0 ≤ ph (x + y + z) - ph x - ph y - ph z := by
  have h0 : x % 3 = 0 := Nat.mod_eq_zero_of_dvd h
  have h1 : ph x = -3 := by rcases ph_pos hx with h | h | h <;> omega
  rcases ph_pos hy with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases ph_pos hz with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    rcases ph_pos (show 1 ≤ x + y + z by omega) with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> omega

section
variable {V : Type u} [Fintype V] {κ : V → V} {wt : V → ℕ} {sg : V → ℤ} {o l₀ l₁ l₂ : V}

/-- the weight of a class -/
noncomputable def su (κ : V → V) (wt : V → ℕ) (l : V) : ℕ := ∑ z ∈ univ.filter (fun z => κ z = l), wt z

/-- the sum over the classes without `o` -/
noncomputable def Ph (κ : V → V) (wt : V → ℕ) (o : V) : ℤ := ∑ l, if l = κ o then 0 else ph (su κ wt l)

/-- the weight of the class of `o`, with the signs -/
noncomputable def wg (κ : V → V) (wt : V → ℕ) (sg : V → ℤ) (o : V) : ℤ :=
  ∑ z, if κ z = κ o ∧ z ≠ o then sg z * wt z else 0

/-- three classes become one -/
noncomputable def mg (κ : V → V) (l₀ l₁ l₂ : V) (z : V) : V := if κ z = l₁ ∨ κ z = l₂ then l₀ else κ z

section
variable (h01 : l₀ ≠ l₁) (h02 : l₀ ≠ l₂) (h12 : l₁ ≠ l₂)
include h01 h02 h12

lemma su_mg : su (mg κ l₀ l₁ l₂) wt l₀ = su κ wt l₀ + su κ wt l₁ + su κ wt l₂ ∧
    su (mg κ l₀ l₁ l₂) wt l₁ = 0 ∧ su (mg κ l₀ l₁ l₂) wt l₂ = 0 ∧
    ∀ l, l ≠ l₀ → l ≠ l₁ → l ≠ l₂ → su (mg κ l₀ l₁ l₂) wt l = su κ wt l := by
  refine ⟨?_, ?_, ?_, fun l h0 h1 h2 => ?_⟩
  · simp only [su, sum_filter]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    unfold mg
    by_cases h1 : κ z = l₁
    · simp [h1, h01.symm, h12]
    · by_cases h2 : κ z = l₂
      · simp [h2, h02.symm, h12.symm]
      · simp [h1, h2]
  · refine sum_eq_zero fun z hz => ?_
    have h := (mem_filter.1 hz).2
    unfold mg at h; split_ifs at h with h3
    · exact absurd h h01
    · exact absurd (Or.inl h) h3
  · refine sum_eq_zero fun z hz => ?_
    have h := (mem_filter.1 hz).2
    unfold mg at h; split_ifs at h with h3
    · exact absurd h h02
    · exact absurd (Or.inr h) h3
  · refine sum_congr (filter_congr fun z _ => ?_) fun _ _ => rfl
    unfold mg; split_ifs with h3
    · exact ⟨fun h => absurd h.symm h0, fun h => h3.elim (fun h' => absurd (h.symm.trans h') h1)
        fun h' => absurd (h.symm.trans h') h2⟩
    · rfl

variable (o1 : κ o ≠ l₁) (o2 : κ o ≠ l₂)
include o1 o2

lemma Ph_mg : Ph (mg κ l₀ l₁ l₂) wt o = Ph κ wt o - ph (su κ wt l₁) - ph (su κ wt l₂) +
    if l₀ = κ o then 0 else ph (su κ wt l₀ + su κ wt l₁ + su κ wt l₂) - ph (su κ wt l₀) := by
  obtain ⟨s0, s1, s2, s3⟩ := su_mg (κ := κ) (wt := wt) h01 h02 h12
  have e : mg κ l₀ l₁ l₂ o = κ o := ite_eq_right (by tauto)
  have h : Ph (mg κ l₀ l₁ l₂) wt o - Ph κ wt o = ∑ l ∈ ({l₀, l₁, l₂} : Finset V),
      ((if l = κ o then 0 else ph (su (mg κ l₀ l₁ l₂) wt l)) - if l = κ o then 0 else ph (su κ wt l)) := by
    rw [Ph, Ph, e, ← sum_sub_distrib]
    symm
    refine sum_subset (subset_univ _) fun l _ hl => ?_
    simp only [mem_insert, mem_singleton, not_or] at hl
    rw [s3 l hl.1 hl.2.1 hl.2.2, sub_self]
  rw [sum_insert (by simp [h01, h02]), sum_pair h12, s0, s1, s2, ite_eq_right o1.symm, ite_eq_right o1.symm,
    ite_eq_right o2.symm, ite_eq_right o2.symm] at h
  have p0 : ph 0 = 0 := rfl
  rw [p0] at h
  split_ifs at h ⊢ <;> linarith

lemma wg_mg (h0 : l₀ = κ o) {ε : ℤ} (e1 : ∀ z, κ z = l₁ ∨ κ z = l₂ → sg z = ε) :
    wg (mg κ l₀ l₁ l₂) wt sg o = wg κ wt sg o + ε * (su κ wt l₁ + su κ wt l₂) := by
  have e : mg κ l₀ l₁ l₂ o = κ o := ite_eq_right (by tauto)
  simp only [wg, su, sum_filter]
  push_cast
  rw [← sum_add_distrib, mul_sum, ← sum_add_distrib, e]
  refine sum_congr rfl fun z _ => ?_
  by_cases h1 : κ z = l₁
  · have hz : z ≠ o := fun h => o1 (h ▸ h1)
    have h3 : ¬ κ z = κ o := fun h => o1 (h.symm.trans h1)
    have h4 : mg κ l₀ l₁ l₂ z = κ o := by rw [mg, ite_eq_left (Or.inl h1), h0]
    rw [e1 z (Or.inl h1)]
    simp [h1, h4, hz, h12, o1.symm]
  by_cases h2 : κ z = l₂
  · have hz : z ≠ o := fun h => o2 (h ▸ h2)
    have h4 : mg κ l₀ l₁ l₂ z = κ o := by rw [mg, ite_eq_left (Or.inr h2), h0]
    rw [e1 z (Or.inr h2)]
    simp [h2, h4, hz, h12.symm, o2.symm]
  · have h4 : mg κ l₀ l₁ l₂ z = κ z := ite_eq_right (by tauto)
    simp [h1, h2, h4]
end

end

variable {Q V : Type u} [Group Q] [Fintype V] {a b o : Q} {v : Q → V} {S T : Finset Q} {wt : V → ℕ}
  {sg : V → ℤ} {κ : V → V}

/-- `κ` is constant on the classes only. -/
def Lb (a b : Q) (v : Q → V) (T : Finset Q) (κ : V → V) : Prop :=
  ∀ x y, κ (v x) = κ (v y) ↔ rl a b v T x y

/-- a vertex of a hexagon -/
def Vx (a b e x : Q) : Prop := x = e ∨ x = e * a ∨ x = e * b * a

/-- One more hexagon. -/
lemma lb_insert {e : Q} (hκ : Lb a b v T κ) {y₀ y₁ y₂ : Q} (h0 : Vx a b e y₀) (h1 : Vx a b e y₁)
    (h2 : Vx a b e y₂) (hm : ∀ x, Vx a b e x → x = y₀ ∨ x = y₁ ∨ x = y₂)
    (h01 : κ (v y₀) ≠ κ (v y₁)) (h02 : κ (v y₀) ≠ κ (v y₂)) :
    Lb a b v (insert e T) (mg κ (κ (v y₀)) (κ (v y₁)) (κ (v y₂))) := by
  have h3 := rl_e (a := a) (b := b) (v := v) (mem_insert_self e T)
  have h4 : ∀ x, Vx a b e x → rl a b v (insert e T) e x := by
    rintro x (rfl | rfl | rfl)
    exacts [Setoid.refl' _ _, h3.1, h3.2]
  have h5 : ∀ x y, Vx a b e y → κ (v x) = κ (v y) → rl a b v (insert e T) e x := fun x y hy h =>
    Setoid.trans' _ (h4 y hy) (Setoid.symm' _ (rl_mono (subset_insert _ _) ((hκ _ _).1 h)))
  intro x y
  constructor
  · intro h
    unfold mg at h
    split_ifs at h with k1 k2 k2
    · exact Setoid.trans' _ (Setoid.symm' _ (k1.elim (h5 _ _ h1) (h5 _ _ h2))) (k2.elim (h5 _ _ h1) (h5 _ _ h2))
    · exact Setoid.trans' _ (Setoid.symm' _ (k1.elim (h5 _ _ h1) (h5 _ _ h2))) (h5 _ _ h0 h.symm)
    · exact Setoid.trans' _ (Setoid.symm' _ (h5 _ _ h0 h)) (k2.elim (h5 _ _ h1) (h5 _ _ h2))
    · exact rl_mono (subset_insert _ _) ((hκ _ _).1 h)
  · intro h
    have hT : ∀ x y, κ (v x) = κ (v y) → mg κ (κ (v y₀)) (κ (v y₁)) (κ (v y₂)) (v x) =
        mg κ (κ (v y₀)) (κ (v y₁)) (κ (v y₂)) (v y) := fun x y h => by unfold mg; rw [h]
    have hv : ∀ x, Vx a b e x → mg κ (κ (v y₀)) (κ (v y₁)) (κ (v y₂)) (v x) = κ (v y₀) := fun x hx => by
      rcases hm x hx with rfl | rfl | rfl
      · unfold mg; rw [ite_eq_right (by tauto)]
      · unfold mg; rw [ite_eq_left (Or.inl rfl)]
      · unfold mg; rw [ite_eq_left (Or.inr rfl)]
    refine rl_le (s := Setoid.ker fun z => mg κ (κ (v y₀)) (κ (v y₁)) (κ (v y₂)) (v z))
      (fun x y h => hT x y (by rw [h])) (fun e' he' => ?_) h
    rcases mem_insert.1 he' with rfl | he'
    · exact ⟨(hv _ (Or.inl rfl)).trans (hv _ (Or.inr (Or.inl rfl))).symm,
        (hv _ (Or.inl rfl)).trans (hv _ (Or.inr (Or.inr rfl))).symm⟩
    · exact ⟨hT _ _ ((hκ _ _).2 (rl_e he').1), hT _ _ ((hκ _ _).2 (rl_e he').2)⟩

section
variable (hJ : JoinsV a b v S) (hS : 2 * S.card + 1 ≤ Fintype.card V)
include hJ

/-- A hexagon at a class. -/
lemma touch (x : Q) (hall : ¬ ∀ y, rl a b v T x y) : ∃ e ∈ S, e ∉ T ∧ ∃ w, Vx a b e w ∧ rl a b v T x w := by
  by_contra hcon
  push Not at hcon
  refine hall fun y => ?_
  let s : Setoid Q := ⟨fun z y => rl a b v T x z ↔ rl a b v T x y, fun _ => Iff.rfl, Iff.symm, Iff.trans⟩
  have tr : ∀ {z y}, rl a b v T z y → s z y := fun h =>
    ⟨fun h1 => Setoid.trans' _ h1 h, fun h1 => Setoid.trans' _ h1 (Setoid.symm' _ h)⟩
  have h1 : s x y := rl_le (T := S) (fun x y h => tr (rl_v h)) (fun e he => by
    by_cases heT : e ∈ T
    · exact ⟨tr (rl_e heT).1, tr (rl_e heT).2⟩
    · have h2 := hcon e he heT
      exact ⟨iff_of_false (h2 _ (Or.inl rfl)) (h2 _ (Or.inr (Or.inl rfl))),
        iff_of_false (h2 _ (Or.inl rfl)) (h2 _ (Or.inr (Or.inr rfl)))⟩) (rl_all hJ x y)
  exact h1.1 (Setoid.refl' _ _)

include hS

/-- The three vertices are in different classes. -/
lemma three_cl (hT : T ⊆ S) {e : Q} (he : e ∈ S) (heT : e ∉ T) : ¬ rl a b v T e (e * a) ∧
    ¬ rl a b v T e (e * b * a) ∧ ¬ rl a b v T (e * a) (e * b * a) := by
  have : Nonempty V := ⟨v e⟩
  obtain ⟨F, hF⟩ := hJ.free hS (fun e' => if e' = e then 1 else 0) (fun e' => if e' = e then 2 else 0)
  have F0 : ∀ {x y}, rl a b v T x y → F (v x) = F (v y) := fun {x y} h =>
    rl_le (s := Setoid.ker fun z => F (v z)) (fun x y h => congrArg F h) (fun e' he' => by
      have h4 := hF e' (hT he')
      have hne : e' ≠ e := fun h => heT (h ▸ he')
      simp only [hne, ite_false] at h4
      exact ⟨(sub_eq_zero.1 h4.1).symm, (sub_eq_zero.1 h4.2).symm⟩) h
  have Fe := hF e he
  simp only [ite_true] at Fe
  exact ⟨fun h => by linarith [F0 h, Fe.1], fun h => by linarith [F0 h, Fe.2],
    fun h => by linarith [F0 h, Fe.1, Fe.2]⟩

/-- The vertices, beginning with one of them. -/
lemma vx_from (hT : T ⊆ S) {e w : Q} (he : e ∈ S) (heT : e ∉ T) (hw : Vx a b e w) :
    ∃ y₁ y₂, Vx a b e y₁ ∧ Vx a b e y₂ ∧ (∀ x, Vx a b e x → x = w ∨ x = y₁ ∨ x = y₂) ∧
      ¬ rl a b v T w y₁ ∧ ¬ rl a b v T w y₂ ∧ ¬ rl a b v T y₁ y₂ := by
  obtain ⟨h1, h2, h3⟩ := three_cl hJ hS hT he heT
  have sy : ∀ {x y}, ¬ rl a b v T x y → ¬ rl a b v T y x := fun h h' => h (Setoid.symm' _ h')
  rcases hw with rfl | rfl | rfl
  · exact ⟨_, _, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), fun _ h => h, h1, h2, h3⟩
  · exact ⟨e, _, Or.inl rfl, Or.inr (Or.inr rfl), fun _ h => by unfold Vx at h; tauto, sy h1, h3, h2⟩
  · exact ⟨e, _, Or.inl rfl, Or.inr (Or.inl rfl), fun _ h => by unfold Vx at h; tauto, sy h2, sy h3, h1⟩

variable (hsurj : Function.Surjective v) (hw : ∀ z, 1 ≤ wt z) (hs : ∀ z, sg z = 1 ∨ sg z = -1)
  (hse : ∀ e ∈ S, ∀ y y', Vx a b e y → Vx a b e y' → v y ≠ v o → v y' ≠ v o → sg (v y) = sg (v y'))
  {t : ℤ}
include hsurj hw hs hse

/-- **The parts of the tree, modulo 3.** -/
theorem grow3 : ∀ (n : ℕ) (T : Finset Q) (κ : V → V), (S \ T).card = n → T ⊆ S → Lb a b v T κ →
    0 < Ph κ wt (v o) → ∃ T' κ', T' ⊆ S ∧ Lb a b v T' κ' ∧
      (∀ x, ¬ rl a b v T' o x → ¬ 3 ∣ su κ' wt (κ' (v x))) ∧ ¬ (3 : ℤ) ∣ t - wg κ' wt sg (v o) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T κ hn hT hκ hP
  have pos : ∀ x, 1 ≤ su κ wt (κ (v x)) := fun x =>
    (hw (v x)).trans (single_le_sum (f := wt) (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ _, rfl⟩))
  have smaller : ∀ e ∈ S, e ∉ T → (S \ insert e T).card < n := fun e he heT => by
    rw [← hn]
    refine card_lt_card ⟨sdiff_subset_sdiff subset_rfl (subset_insert _ _), fun h => ?_⟩
    have := h (mem_sdiff.2 ⟨he, heT⟩)
    simp at this
  have sgc : ∀ x y, rl a b v T x y → ¬ rl a b v T o x → sg (v x) = sg (v y) := by
    intro x y h
    let s : Setoid Q := ⟨fun x y => (rl a b v T o x ↔ rl a b v T o y) ∧ (¬ rl a b v T o x → sg (v x) = sg (v y)),
      fun _ => ⟨Iff.rfl, fun _ => rfl⟩, fun h => ⟨h.1.symm, fun h' => (h.2 (fun k => h' (h.1.1 k))).symm⟩,
      fun h h' => ⟨h.1.trans h'.1, fun k => (h.2 k).trans (h'.2 fun k' => k (h.1.2 k'))⟩⟩
    have tr : ∀ {z y}, rl a b v T z y → (rl a b v T o z ↔ rl a b v T o y) := fun h =>
      ⟨fun h1 => Setoid.trans' _ h1 h, fun h1 => Setoid.trans' _ h1 (Setoid.symm' _ h)⟩
    have hno : ∀ {z}, ¬ rl a b v T o z → v z ≠ v o := fun h h' => h (rl_v h'.symm)
    have : s x y := rl_le (s := s) (fun x y h => ⟨tr (rl_v h), fun _ => by rw [h]⟩) (fun e he => by
      have e1 := (rl_e (a := a) (b := b) (v := v) he)
      exact ⟨⟨tr e1.1, fun h => hse e (hT he) _ _ (Or.inl rfl) (Or.inr (Or.inl rfl)) (hno h)
          (hno fun h' => h ((tr e1.1).2 h'))⟩, ⟨tr e1.2, fun h => hse e (hT he) _ _ (Or.inl rfl)
          (Or.inr (Or.inr rfl)) (hno h) (hno fun h' => h ((tr e1.2).2 h'))⟩⟩) h
    exact this.2
  -- a hexagon at the class of `o`
  have atO : ∀ e ∈ S, e ∉ T → ∀ w, Vx a b e w → rl a b v T o w → ∃ y₁ y₂, Vx a b e y₁ ∧ Vx a b e y₂ ∧
      (∀ x, Vx a b e x → x = w ∨ x = y₁ ∨ x = y₂) ∧ κ (v o) = κ (v w) ∧
      κ (v w) ≠ κ (v y₁) ∧ κ (v w) ≠ κ (v y₂) ∧ κ (v y₁) ≠ κ (v y₂) := by
    intro e he heT w h1 h2
    obtain ⟨y₁, y₂, k1, k2, k3, k4, k5, k6⟩ := vx_from hJ hS hT he heT h1
    exact ⟨y₁, y₂, k1, k2, k3, (hκ _ _).2 h2, fun h => k4 ((hκ _ _).1 h), fun h => k5 ((hκ _ _).1 h),
      fun h => k6 ((hκ _ _).1 h)⟩
  by_cases hz : ∃ x, ¬ rl a b v T o x ∧ 3 ∣ su κ wt (κ (v x))
  · obtain ⟨x, hx, hx3⟩ := hz
    obtain ⟨e, he, heT, w, hw1, hw2⟩ := touch hJ (T := T) x fun h => hx (Setoid.symm' _ (h o))
    have hxw := (hκ _ _).2 hw2
    by_cases ho : ∃ w, Vx a b e w ∧ rl a b v T o w
    · obtain ⟨w', h1, h2⟩ := ho
      obtain ⟨y₁, y₂, k1, k2, k3, k0, k4, k5, k6⟩ := atO e he heT w' h1 h2
      refine ih _ (smaller e he heT) _ _ rfl (insert_subset he hT) (lb_insert hκ h1 k1 k2 k3 k4 k5) ?_
      rw [Ph_mg k4 k5 k6 (k0 ▸ k4) (k0 ▸ k5), ite_eq_left k0.symm]
      have p1 := pos y₁
      have p2 := pos y₂
      have h3 : 3 ∣ su κ wt (κ (v y₁)) ∨ 3 ∣ su κ wt (κ (v y₂)) := by
        rcases k3 w hw1 with rfl | rfl | rfl
        · exact absurd (Setoid.trans' _ h2 (Setoid.symm' _ hw2)) hx
        · left; rwa [← hxw]
        · right; rwa [← hxw]
      have : ph (su κ wt (κ (v y₁))) + ph (su κ wt (κ (v y₂))) ≤ 0 := by
        unfold ph; split_ifs <;> omega
      omega
    · obtain ⟨y₁, y₂, k1, k2, k3, k4, k5, k6⟩ := vx_from hJ hS hT he heT hw1
      have no : ∀ y, Vx a b e y → κ (v o) ≠ κ (v y) := fun y hy h => ho ⟨y, hy, (hκ _ _).1 h⟩
      have c4 : κ (v w) ≠ κ (v y₁) := fun h => k4 ((hκ _ _).1 h)
      have c5 : κ (v w) ≠ κ (v y₂) := fun h => k5 ((hκ _ _).1 h)
      have c6 : κ (v y₁) ≠ κ (v y₂) := fun h => k6 ((hκ _ _).1 h)
      refine ih _ (smaller e he heT) _ _ rfl (insert_subset he hT) (lb_insert hκ hw1 k1 k2 k3 c4 c5) ?_
      rw [Ph_mg c4 c5 c6 (no _ k1) (no _ k2), ite_eq_right (no _ hw1).symm]
      rw [hxw] at hx3
      have p0 := pos w
      have p1 := pos y₁
      have p2 := pos y₂
      have : 0 ≤ ph (su κ wt (κ (v w)) + su κ wt (κ (v y₁)) + su κ wt (κ (v y₂))) -
          ph (su κ wt (κ (v w))) - ph (su κ wt (κ (v y₁))) - ph (su κ wt (κ (v y₂))) := ph_add p0 p1 p2 hx3
      linarith
  push Not at hz
  by_cases ht : (3 : ℤ) ∣ t - wg κ wt sg (v o)
  swap
  · exact ⟨T, κ, hT, hκ, hz, ht⟩
  have nall : ¬ ∀ y, rl a b v T o y := fun h => by
    refine hP.ne' (sum_eq_zero fun l _ => ?_)
    split_ifs with h1
    · rfl
    have : su κ wt l = 0 := sum_eq_zero fun z hz' => by
      obtain ⟨y, rfl⟩ := hsurj z
      exact absurd ((mem_filter.1 hz').2.symm.trans ((hκ _ _).2 (h y)).symm) h1
    rw [this]; rfl
  obtain ⟨e, he, heT, w, hw1, hw2⟩ := touch hJ (T := T) o nall
  obtain ⟨y₁, y₂, k1, k2, k3, k0, k4, k5, k6⟩ := atO e he heT w hw1 hw2
  have n1 : ¬ rl a b v T o y₁ := fun h => k4 (k0.symm.trans ((hκ _ _).2 h))
  have n2 : ¬ rl a b v T o y₂ := fun h => k5 (k0.symm.trans ((hκ _ _).2 h))
  have z1 := hz _ n1
  have z2 := hz _ n2
  have hκ' := lb_insert hκ hw1 k1 k2 k3 k4 k5
  by_cases h12 : 3 ∣ su κ wt (κ (v y₁)) + su κ wt (κ (v y₂))
  · refine ih _ (smaller e he heT) _ _ rfl (insert_subset he hT) hκ' ?_
    rw [Ph_mg k4 k5 k6 (k0 ▸ k4) (k0 ▸ k5), ite_eq_left k0.symm]
    have : ph (su κ wt (κ (v y₁))) + ph (su κ wt (κ (v y₂))) = 0 := by
      unfold ph; split_ifs <;> omega
    omega
  · refine ⟨_, _, insert_subset he hT, hκ', fun x hx => ?_, ?_⟩
    · obtain ⟨s0, s1, s2, s3⟩ := su_mg (κ := κ) (wt := wt) k4 k5 k6
      have h1 : mg κ (κ (v w)) (κ (v y₁)) (κ (v y₂)) (v x) ≠ κ (v w) := fun h => hx ((hκ' _ _).1 (by
        rw [h]; unfold mg; rw [ite_eq_right (by rw [k0]; tauto), k0]))
      have h2 : mg κ (κ (v w)) (κ (v y₁)) (κ (v y₂)) (v x) = κ (v x) ∧ κ (v x) ≠ κ (v y₁) ∧
          κ (v x) ≠ κ (v y₂) := by
        unfold mg at h1 ⊢; split_ifs at h1 ⊢ with h3
        · exact absurd rfl h1
        · exact ⟨rfl, fun h => h3 (Or.inl h), fun h => h3 (Or.inr h)⟩
      rw [h2.1] at h1 ⊢
      rw [s3 _ h1 h2.2.1 h2.2.2]
      exact hz x fun h => h1 (((hκ _ _).2 h).symm.trans k0)
    · have hv : ∀ {y}, ¬ rl a b v T o y → v y ≠ v o := fun h h' => h (rl_v h'.symm)
      have e0 := hse e he _ _ k1 k2 (hv n1) (hv n2)
      rw [wg_mg k4 k5 k6 (k0 ▸ k4) (k0 ▸ k5) k0.symm (ε := sg (v y₁)) fun z h => by
        obtain ⟨x, rfl⟩ := hsurj z
        rcases h with h | h
        · exact (sgc _ _ ((hκ _ _).1 h.symm) n1).symm
        · rw [e0]; exact (sgc _ _ ((hκ _ _).1 h.symm) n2).symm]
      rcases hs (v y₁) with h | h <;> rw [h] <;> omega

end

end ReflOddAll
