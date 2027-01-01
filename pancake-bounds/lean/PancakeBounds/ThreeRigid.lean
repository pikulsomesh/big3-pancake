import PancakeBounds.ThreeFarCount
import PancakeBounds.ThreeLoc

/-!
# The counting part: rigid blocks

SHORT.md, section 5.
-/

namespace Pancake.Three
open Finset Classical

/-- there is no group of the class `c` with centres in `V`, between `s` and `t`, at the phases `φ` -/
def AZ (Gd : (ℤ → ZMod 3) → ℤ → Prop) (Gd₂ : ℤ → ℤ → Prop) (V : ℤ → Prop) (s t : ℤ) (c : ZMod 3) (φ : ℤ → ZMod 3) : Prop :=
  ∀ x x', V x → V x' → s ≤ x → x < t → s ≤ x' → x' < t → ¬ Grp Gd Gd₂ φ c x x'

theorem AZ.zn {n H : ℤ} {p : Equiv.Perm ℤ} {top : ℤ} {Gd : (ℤ → ZMod 3) → ℤ → Prop} {Gd₂ : ℤ → ℤ → Prop} {Dp : ℤ → Prop} {V : ℤ → Prop}
    (hR : Rules n H p top Gd Gd₂ Dp) (hV : ∀ x, V x → Clean n H p top 50 x) {s t : ℤ} (hD : ∀ x, V x → s ≤ x → x < t → ¬ Dp x) (c : ℤ)
    {A : (ℤ → ZMod 3) → Prop} (hA : ∀ φ, A φ → AZ Gd Gd₂ V s t c φ) (hne : ∃ φ, A φ)
    (hf : ∀ x w, V x → s ≤ x → x < t → Step p x w → w / H ≠ x / H → ∃ φ, A φ ∧ (w : ZMod 3) ≠ φ (w / H)) :
    Zn n H p top Gd Gd₂ Dp (fun x => V x ∧ s ≤ x ∧ x < t) c A where
  rules := hR
  clean := fun x hx => hV x hx.1
  ne := hne
  far := fun x w hx => hf x w hx.1 hx.2.1 hx.2.2
  bad := fun x hx hc φ hφ hG => hA φ hφ x x hx.1 hx.1 hx.2.1 hx.2.2 hx.2.1 hx.2.2 ⟨(cast_eq _ _).2 hc, (cast_eq _ _).2 hc, Or.inl ⟨rfl, hG⟩⟩
  bad2 := fun x x' hx hx' hc hc' hl hG => by
    obtain ⟨φ, hφ⟩ := hne
    exact hA φ hφ x x' hx.1 hx'.1 hx.2.1 hx.2.2 hx'.2.1 hx'.2.2 ⟨(cast_eq _ _).2 hc, (cast_eq _ _).2 hc', Or.inr ⟨hl, hG⟩⟩
  dp := fun x hx _ => hD x hx.1 hx.2.1 hx.2.2

theorem filter_Ico_V (V : ℤ → Prop) (s t : ℤ) : #{x ∈ Ico s t | ¬ (V x ∧ s ≤ x ∧ x < t)} = #{x ∈ Ico s t | ¬ V x} := by
  congr 1; ext x
  simp only [mem_filter, mem_Ico]
  tauto

/-- **Lemma 1**: in a clean zone without direct places, `AZ` fixes the phase of one interval. -/
theorem zone_sub : ∃ K : ℕ, 0 < K ∧ (∀ {n H : ℤ} {p : Equiv.Perm ℤ} {top : ℤ} {Gd : (ℤ → ZMod 3) → ℤ → Prop} {Gd₂ : ℤ → ℤ → Prop} {Dp : ℤ → Prop}
    {V : ℤ → Prop}, Rules n H p top Gd Gd₂ Dp → 0 < H → (∀ x, V x → Clean n H p top 50 x) → ∀ (s : ℤ) (l : ℕ) (I : ℤ),
    (∀ x, V x → s ≤ x → x < s + 3 * l → ¬ Dp x) → (∀ x, V x → s ≤ x → x < s + 3 * l → x / H = I) →
    (∀ x y, V x → s ≤ x → x < s + 3 * l → Step p x y → y / H = x / H → s ≤ y ∧ y < s + 3 * l) → K * #{x ∈ Ico s (s + 3 * l) | ¬ V x} < l →
    (∀ c : ℤ, ∃ J, J ≠ I ∧ ∃ α : ZMod 3, ∀ φ, AZ Gd Gd₂ V s (s + 3 * l) c φ → φ J = α) ∧
    ((∀ x y, V x → s ≤ x → x < s + 3 * l → Step p x y → y / H = x / H) → ∀ (c : ℤ) φ, ¬ AZ Gd Gd₂ V s (s + 3 * l) c φ)) := by
  obtain ⟨K, hK⟩ := zone_false
  refine ⟨K + 1, by omega, ?_⟩
  intro n H p top Gd Gd₂ Dp V hR hH hV s l I hD hI hst hb
  have hb' : K * #{x ∈ Ico s (s + 3 * l) | ¬ (V x ∧ s ≤ x ∧ x < s + 3 * l)} < l := by
    rw [filter_Ico_V]; exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ K)) hb
  have fin : ∀ (c : ℤ) (A : (ℤ → ZMod 3) → Prop), Zn n H p top Gd Gd₂ Dp (fun x => V x ∧ s ≤ x ∧ x < s + 3 * l) c A → False := fun c A hZ =>
    hK hZ hH s l (fun x y hx h1 h2 => mem_Ico.2 (hst x y hx.1 hx.2.1 hx.2.2 h1 h2)) (fun x hx => mem_Ico.2 hx.2) (by convert hb')
  constructor
  · intro c
    by_cases hne : ∃ φ, AZ Gd Gd₂ V s (s + 3 * l) c φ
    · by_contra hcon
      push Not at hcon
      refine fin c _ (AZ.zn hR hV hD c (fun _ h => h) hne fun x w hx h1 h2 _ h4 => ?_)
      rw [hI x hx h1 h2] at h4
      obtain ⟨φ, h5, h6⟩ := hcon (w / H) h4 w
      exact ⟨φ, h5, h6.symm⟩
    · push Not at hne
      exact ⟨I + 1, by omega, 0, fun φ h => absurd h (hne φ)⟩
  · intro hf c φ hφ
    exact fin c _ (AZ.zn hR hV hD c (fun _ h => h) ⟨φ, hφ⟩ fun x w hx h1 h2 h3 h4 => absurd (hf x w hx h1 h2 h3) h4)

theorem avoid3 : ∀ a b c : ZMod 3, ¬ (a ≠ b ∧ a ≠ c ∧ b ≠ c) → ∃ v, v ≠ a ∧ v ≠ b ∧ v ≠ c := by decide
theorem avoid2 : ∀ a b : ZMod 3, ∃ v, v ≠ a ∧ v ≠ b := by decide

/-- three events that fix a phase each cover everything only if they fix the same phase to the three values -/
theorem cover {I J₁ J₂ J₃ : ℤ} {α₁ α₂ α₃ f : ZMod 3} {S₁ S₂ S₃ : (ℤ → ZMod 3) → Prop} (h₁ : J₁ ≠ I) (h₂ : J₂ ≠ I) (h₃ : J₃ ≠ I)
    (s₁ : ∀ φ, S₁ φ → φ J₁ = α₁) (s₂ : ∀ φ, S₂ φ → φ J₂ = α₂) (s₃ : ∀ φ, S₃ φ → φ J₃ = α₃) (h : ∀ φ, φ I = f → S₁ φ ∨ S₂ φ ∨ S₃ φ) :
    J₁ = J₂ ∧ J₂ = J₃ ∧ α₁ ≠ α₂ ∧ α₁ ≠ α₃ ∧ α₂ ≠ α₃ ∧ ∀ φ, φ I = f → φ J₂ = α₂ → S₂ φ := by
  have key : J₁ = J₂ ∧ J₂ = J₃ ∧ α₁ ≠ α₂ ∧ α₁ ≠ α₃ ∧ α₂ ≠ α₃ := by
    by_contra hcon
    have h4 : ∀ j, ∃ v : ZMod 3, (J₁ = j → v ≠ α₁) ∧ (J₂ = j → v ≠ α₂) ∧ (J₃ = j → v ≠ α₃) := by
      intro j
      by_cases a1 : J₁ = j
      · by_cases a2 : J₂ = j
        · by_cases a3 : J₃ = j
          · obtain ⟨v, b1, b2, b3⟩ := avoid3 α₁ α₂ α₃ (fun h => hcon ⟨a1.trans a2.symm, a2.trans a3.symm, h⟩)
            exact ⟨v, fun _ => b1, fun _ => b2, fun _ => b3⟩
          · obtain ⟨v, b1, b2⟩ := avoid2 α₁ α₂
            exact ⟨v, fun _ => b1, fun _ => b2, fun h => absurd h a3⟩
        · obtain ⟨v, b1, b2⟩ := avoid2 α₁ α₃
          exact ⟨v, fun _ => b1, fun h => absurd h a2, fun _ => b2⟩
      · obtain ⟨v, b1, b2⟩ := avoid2 α₂ α₃
        exact ⟨v, fun h => absurd h a1, fun _ => b1, fun _ => b2⟩
    choose v hv using h4
    have h5 := h (fun j => if j = I then f else v j) (by simp)
    rcases h5 with h5 | h5 | h5
    · have := s₁ _ h5; simp only [h₁, ite_false] at this; exact (hv J₁).1 rfl this
    · have := s₂ _ h5; simp only [h₂, ite_false] at this; exact (hv J₂).2.1 rfl this
    · have := s₃ _ h5; simp only [h₃, ite_false] at this; exact (hv J₃).2.2 rfl this
  obtain ⟨e1, e2, e3, e4, e5⟩ := key
  refine ⟨e1, e2, e3, e4, e5, fun φ h6 h7 => ?_⟩
  rcases h φ h6 with h8 | h8 | h8
  · exact absurd ((s₁ φ h8).symm.trans (by rw [e1, h7])) e3
  · exact h8
  · exact absurd ((s₃ φ h8).symm.trans (by rw [← e2, h7])) e5.symm

theorem third : ∀ a b c d : ZMod 3, a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → a = b := by decide
theorem inj3 (F : ZMod 3 → ZMod 3) (h : ∀ f, F (f - 1) ≠ F f) : Function.Injective F := by
  intro a b hab
  have h1 : ∀ a b : ZMod 3, a = b ∨ a = b - 1 ∨ b = a - 1 := by decide
  rcases h1 a b with h2 | h2 | h2
  · exact h2
  · exact absurd (h2 ▸ hab) (h b)
  · exact absurd (h2 ▸ hab.symm) (h a)

/-- **Rigid blocks**: `S j c` is the event that zone `j` has no group of the class `c`. -/
theorem rigid (S : ℕ → ZMod 3 → (ℤ → ZMod 3) → Prop) (k : ℕ) (hk : 5 ≤ k) (I : ℤ)
    (h1 : ∀ j < k, ∀ c, ∃ J, J ≠ I ∧ ∃ α : ZMod 3, ∀ φ, S j c φ → φ J = α)
    (h2 : ∀ f φ, φ I = f → ∀ j₁ j₂ j₃, j₁ < j₂ → j₂ < j₃ → j₃ < k → S j₁ (f - 1) φ ∨ S j₂ f φ ∨ S j₃ (f + 1) φ)
    (h3 : ∀ j < k, ∀ c φ φ', S j c φ → (∀ i, i ≠ I → φ' i = φ i) → S j c φ') :
    ∃ J, J ≠ I ∧ ∃ Φ : ZMod 3 → ZMod 3, Function.Injective Φ ∧ ∀ j, 0 < j → j + 1 < k → ∀ c φ, φ J = Φ c → S j c φ := by
  have h1' : ∀ j c, ∃ J, J ≠ I ∧ ∃ α : ZMod 3, j < k → ∀ φ, S j c φ → φ J = α := fun j c => by
    by_cases hj : j < k
    · obtain ⟨J, a, α, b⟩ := h1 j hj c; exact ⟨J, a, α, fun _ => b⟩
    · exact ⟨I + 1, by omega, 0, fun h => absurd h hj⟩
  choose J hJ α hα using h1'
  have cov := fun f (j₁ j₂ j₃ : ℕ) (a : j₁ < j₂) (b : j₂ < j₃) (c : j₃ < k) =>
    cover (f := f) (hJ j₁ (f - 1)) (hJ j₂ f) (hJ j₃ (f + 1)) (hα j₁ (f - 1) (by omega)) (hα j₂ f (by omega)) (hα j₃ (f + 1) c)
      fun φ h => h2 f φ h j₁ j₂ j₃ a b c
  have e1 : ∀ f j, 0 < j → j + 1 < k → J j f = J 1 f ∧ α j f = α 1 f := by
    intro f j a b
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := cov f 0 j (k - 1) a (by omega) (by omega)
    obtain ⟨b1, b2, b3, b4, b5, -⟩ := cov f 0 1 (k - 1) (by omega) (by omega) (by omega)
    exact ⟨a1.symm.trans b1, third _ _ _ _ a3.symm a5 b3.symm b5 a4⟩
  have e2 : ∀ f, J 1 (f - 1) = J 1 f ∧ α 1 (f - 1) ≠ α 1 f := by
    intro f
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := cov f 1 2 3 (by omega) (by omega) (by omega)
    obtain ⟨b1, b2⟩ := e1 f 2 (by omega) (by omega)
    rw [b1] at a1; rw [b2] at a3
    exact ⟨a1, a3⟩
  have e3 : ∀ f, J 1 f = J 1 0 := by
    have a1 := (e2 1).1
    have a2 := (e2 2).1
    intro f
    have h : ∀ f : ZMod 3, f = 0 ∨ f = 1 ∨ f = 2 := by decide
    have c1 : (1 : ZMod 3) - 1 = 0 := by decide
    have c2 : (2 : ZMod 3) - 1 = 1 := by decide
    rw [c1] at a1; rw [c2] at a2
    rcases h f with rfl | rfl | rfl
    · rfl
    · exact a1.symm
    · exact a2.symm.trans a1.symm
  refine ⟨J 1 0, hJ 1 0, α 1, inj3 _ fun f => (e2 f).2, ?_⟩
  intro j a b c φ h
  obtain ⟨-, -, -, -, -, g⟩ := cov c 0 j (k - 1) a (by omega) (by omega)
  have h4 : S j c (Function.update φ I c) := by
    refine g _ (Function.update_self _ _ _) ?_
    rw [Function.update_of_ne (hJ j c), (e1 c j a b).1, (e1 c j a b).2, e3 c, h]
  exact h3 j (by omega) c _ φ h4 fun i hi => (Function.update_of_ne hi _ _).symm
end Pancake.Three
