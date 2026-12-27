import DenseSharp.ExactGeg

/-! Positivity of the Gegenbauer kernels, dimensions 9 to 14. -/

namespace DenseSharp

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

theorem gPD_9 : ∀ k ≤ 8, gPD 9 (gQ 9 k) := by
  have h := gPD_8
  intro k hk
  interval_cases k
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 9 0 c N 1, gQ 8 0)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 9 1 c N 1, gQ 8 0), ((1 : ℝ), fun c N => gQ 11 0 c N 1, gQ 8 1)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 9 2 c N 1, gQ 8 0), ((9/4 : ℝ), fun c N => gQ 11 1 c N 1, gQ 8 1), ((63/64 : ℝ), fun c N => gQ 13 0 c N 1, gQ 8 2)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 9 3 c N 1, gQ 8 0), ((15/4 : ℝ), fun c N => gQ 11 2 c N 1, gQ 8 1), ((231/64 : ℝ), fun c N => gQ 13 1 c N 1, gQ 8 2), ((77/80 : ℝ), fun c N => gQ 15 0 c N 1, gQ 8 3)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 9 4 c N 1, gQ 8 0), ((11/2 : ℝ), fun c N => gQ 11 3 c N 1, gQ 8 1), ((693/80 : ℝ), fun c N => gQ 13 2 c N 1, gQ 8 2), ((1001/200 : ℝ), fun c N => gQ 15 1 c N 1, gQ 8 3), ((3003/3200 : ℝ), fun c N => gQ 17 0 c N 1, gQ 8 4)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 9 5 c N 1, gQ 8 0), ((15/2 : ℝ), fun c N => gQ 11 4 c N 1, gQ 8 1), ((273/16 : ℝ), fun c N => gQ 13 3 c N 1, gQ 8 2), ((637/40 : ℝ), fun c N => gQ 15 2 c N 1, gQ 8 3), ((819/128 : ℝ), fun c N => gQ 17 1 c N 1, gQ 8 4), ((117/128 : ℝ), fun c N => gQ 19 0 c N 1, gQ 8 5)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 9 6 c N 1, gQ 8 0), ((39/4 : ℝ), fun c N => gQ 11 5 c N 1, gQ 8 1), ((1911/64 : ℝ), fun c N => gQ 13 4 c N 1, gQ 8 2), ((637/16 : ℝ), fun c N => gQ 15 3 c N 1, gQ 8 3), ((819/32 : ℝ), fun c N => gQ 17 2 c N 1, gQ 8 4), ((1989/256 : ℝ), fun c N => gQ 19 1 c N 1, gQ 8 5), ((7293/8192 : ℝ), fun c N => gQ 21 0 c N 1, gQ 8 6)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 9 7 c N 1, gQ 8 0), ((49/4 : ℝ), fun c N => gQ 11 6 c N 1, gQ 8 1), ((3087/64 : ℝ), fun c N => gQ 13 5 c N 1, gQ 8 2), ((343/4 : ℝ), fun c N => gQ 15 4 c N 1, gQ 8 3), ((2499/32 : ℝ), fun c N => gQ 17 3 c N 1, gQ 8 4), ((9639/256 : ℝ), fun c N => gQ 19 2 c N 1, gQ 8 5), ((74613/8192 : ℝ), fun c N => gQ 21 1 c N 1, gQ 8 6), ((3553/4096 : ℝ), fun c N => gQ 23 0 c N 1, gQ 8 7)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 9 8 c N 1, gQ 8 0), ((15 : ℝ), fun c N => gQ 11 7 c N 1, gQ 8 1), ((147/2 : ℝ), fun c N => gQ 13 6 c N 1, gQ 8 2), ((833/5 : ℝ), fun c N => gQ 15 5 c N 1, gQ 8 3), ((3213/16 : ℝ), fun c N => gQ 17 4 c N 1, gQ 8 4), ((8721/64 : ℝ), fun c N => gQ 19 3 c N 1, gQ 8 5), ((53295/1024 : ℝ), fun c N => gQ 21 2 c N 1, gQ 8 6), ((10659/1024 : ℝ), fun c N => gQ 23 1 c N 1, gQ 8 7), ((138567/163840 : ℝ), fun c N => gQ 25 0 c N 1, gQ 8 8)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring

theorem gPD_10 : ∀ k ≤ 8, gPD 10 (gQ 10 k) := by
  have h := gPD_9
  intro k hk
  interval_cases k
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 10 0 c N 1, gQ 9 0)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 10 1 c N 1, gQ 9 0), ((1 : ℝ), fun c N => gQ 12 0 c N 1, gQ 9 1)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 10 2 c N 1, gQ 9 0), ((20/9 : ℝ), fun c N => gQ 12 1 c N 1, gQ 9 1), ((80/81 : ℝ), fun c N => gQ 14 0 c N 1, gQ 9 2)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 10 3 c N 1, gQ 9 0), ((11/3 : ℝ), fun c N => gQ 12 2 c N 1, gQ 9 1), ((32/9 : ℝ), fun c N => gQ 14 1 c N 1, gQ 9 2), ((32/33 : ℝ), fun c N => gQ 16 0 c N 1, gQ 9 3)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 10 4 c N 1, gQ 9 0), ((16/3 : ℝ), fun c N => gQ 12 3 c N 1, gQ 9 1), ((832/99 : ℝ), fun c N => gQ 14 2 c N 1, gQ 9 2), ((1792/363 : ℝ), fun c N => gQ 16 1 c N 1, gQ 9 3), ((4480/4719 : ℝ), fun c N => gQ 18 0 c N 1, gQ 9 4)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 10 5 c N 1, gQ 9 0), ((65/9 : ℝ), fun c N => gQ 12 4 c N 1, gQ 9 1), ((14560/891 : ℝ), fun c N => gQ 14 3 c N 1, gQ 9 2), ((5600/363 : ℝ), fun c N => gQ 16 2 c N 1, gQ 9 3), ((89600/14157 : ℝ), fun c N => gQ 18 1 c N 1, gQ 9 4), ((3584/3861 : ℝ), fun c N => gQ 20 0 c N 1, gQ 9 5)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 10 6 c N 1, gQ 9 0), ((28/3 : ℝ), fun c N => gQ 12 5 c N 1, gQ 9 1), ((2800/99 : ℝ), fun c N => gQ 14 4 c N 1, gQ 9 2), ((179200/4719 : ℝ), fun c N => gQ 16 3 c N 1, gQ 9 3), ((1523200/61347 : ℝ), fun c N => gQ 18 2 c N 1, gQ 9 4), ((14336/1859 : ℝ), fun c N => gQ 20 1 c N 1, gQ 9 5), ((28672/31603 : ℝ), fun c N => gQ 22 0 c N 1, gQ 9 6)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 10 7 c N 1, gQ 9 0), ((35/3 : ℝ), fun c N => gQ 12 6 c N 1, gQ 9 1), ((4480/99 : ℝ), fun c N => gQ 14 5 c N 1, gQ 9 2), ((380800/4719 : ℝ), fun c N => gQ 16 4 c N 1, gQ 9 3), ((1523200/20449 : ℝ), fun c N => gQ 18 3 c N 1, gQ 9 4), ((68096/1859 : ℝ), fun c N => gQ 20 2 c N 1, gQ 9 5), ((286720/31603 : ℝ), fun c N => gQ 22 1 c N 1, gQ 9 6), ((40960/46189 : ℝ), fun c N => gQ 24 0 c N 1, gQ 9 7)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 10 8 c N 1, gQ 9 0), ((128/9 : ℝ), fun c N => gQ 12 7 c N 1, gQ 9 1), ((60928/891 : ℝ), fun c N => gQ 14 6 c N 1, gQ 9 2), ((243712/1573 : ℝ), fun c N => gQ 16 5 c N 1, gQ 9 3), ((11576320/61347 : ℝ), fun c N => gQ 18 4 c N 1, gQ 9 4), ((2179072/16731 : ℝ), fun c N => gQ 20 3 c N 1, gQ 9 5), ((1605632/31603 : ℝ), fun c N => gQ 22 2 c N 1, gQ 9 6), ((131072/12597 : ℝ), fun c N => gQ 24 1 c N 1, gQ 9 7), ((32768/37791 : ℝ), fun c N => gQ 26 0 c N 1, gQ 9 8)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring

theorem gPD_11 : ∀ k ≤ 8, gPD 11 (gQ 11 k) := by
  have h := gPD_10
  intro k hk
  interval_cases k
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 11 0 c N 1, gQ 10 0)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 11 1 c N 1, gQ 10 0), ((1 : ℝ), fun c N => gQ 13 0 c N 1, gQ 10 1)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 11 2 c N 1, gQ 10 0), ((11/5 : ℝ), fun c N => gQ 13 1 c N 1, gQ 10 1), ((99/100 : ℝ), fun c N => gQ 15 0 c N 1, gQ 10 2)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 11 3 c N 1, gQ 10 0), ((18/5 : ℝ), fun c N => gQ 13 2 c N 1, gQ 10 1), ((351/100 : ℝ), fun c N => gQ 15 1 c N 1, gQ 10 2), ((39/40 : ℝ), fun c N => gQ 17 0 c N 1, gQ 10 3)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 11 4 c N 1, gQ 10 0), ((26/5 : ℝ), fun c N => gQ 13 3 c N 1, gQ 10 1), ((819/100 : ℝ), fun c N => gQ 15 2 c N 1, gQ 10 2), ((39/8 : ℝ), fun c N => gQ 17 1 c N 1, gQ 10 3), ((429/448 : ℝ), fun c N => gQ 19 0 c N 1, gQ 10 4)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 11 5 c N 1, gQ 10 0), ((7 : ℝ), fun c N => gQ 13 4 c N 1, gQ 10 1), ((63/4 : ℝ), fun c N => gQ 15 3 c N 1, gQ 10 2), ((15 : ℝ), fun c N => gQ 17 2 c N 1, gQ 10 3), ((2805/448 : ℝ), fun c N => gQ 19 1 c N 1, gQ 10 4), ((1683/1792 : ℝ), fun c N => gQ 21 0 c N 1, gQ 10 5)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 11 6 c N 1, gQ 10 0), ((9 : ℝ), fun c N => gQ 13 5 c N 1, gQ 10 1), ((27 : ℝ), fun c N => gQ 15 4 c N 1, gQ 10 2), ((255/7 : ℝ), fun c N => gQ 17 3 c N 1, gQ 10 3), ((75735/3136 : ℝ), fun c N => gQ 19 2 c N 1, gQ 10 4), ((95931/12544 : ℝ), fun c N => gQ 21 1 c N 1, gQ 10 5), ((46189/50176 : ℝ), fun c N => gQ 23 0 c N 1, gQ 10 6)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 11 7 c N 1, gQ 10 0), ((56/5 : ℝ), fun c N => gQ 13 6 c N 1, gQ 10 1), ((1071/25 : ℝ), fun c N => gQ 15 5 c N 1, gQ 10 2), ((153/2 : ℝ), fun c N => gQ 17 4 c N 1, gQ 10 3), ((31977/448 : ℝ), fun c N => gQ 19 3 c N 1, gQ 10 4), ((31977/896 : ℝ), fun c N => gQ 21 2 c N 1, gQ 10 5), ((46189/5120 : ℝ), fun c N => gQ 23 1 c N 1, gQ 10 6), ((46189/51200 : ℝ), fun c N => gQ 25 0 c N 1, gQ 10 7)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 11 8 c N 1, gQ 10 0), ((68/5 : ℝ), fun c N => gQ 13 7 c N 1, gQ 10 1), ((3213/50 : ℝ), fun c N => gQ 15 6 c N 1, gQ 10 2), ((2907/20 : ℝ), fun c N => gQ 17 5 c N 1, gQ 10 3), ((159885/896 : ℝ), fun c N => gQ 19 4 c N 1, gQ 10 4), ((31977/256 : ℝ), fun c N => gQ 21 3 c N 1, gQ 10 5), ((508079/10240 : ℝ), fun c N => gQ 23 2 c N 1, gQ 10 6), ((1062347/102400 : ℝ), fun c N => gQ 25 1 c N 1, gQ 10 7), ((289731/327680 : ℝ), fun c N => gQ 27 0 c N 1, gQ 10 8)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring

theorem gPD_12 : ∀ k ≤ 8, gPD 12 (gQ 12 k) := by
  have h := gPD_11
  intro k hk
  interval_cases k
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 12 0 c N 1, gQ 11 0)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 12 1 c N 1, gQ 11 0), ((1 : ℝ), fun c N => gQ 14 0 c N 1, gQ 11 1)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 12 2 c N 1, gQ 11 0), ((24/11 : ℝ), fun c N => gQ 14 1 c N 1, gQ 11 1), ((120/121 : ℝ), fun c N => gQ 16 0 c N 1, gQ 11 2)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 12 3 c N 1, gQ 11 0), ((39/11 : ℝ), fun c N => gQ 14 2 c N 1, gQ 11 1), ((420/121 : ℝ), fun c N => gQ 16 1 c N 1, gQ 11 2), ((140/143 : ℝ), fun c N => gQ 18 0 c N 1, gQ 11 3)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 12 4 c N 1, gQ 11 0), ((56/11 : ℝ), fun c N => gQ 14 3 c N 1, gQ 11 1), ((12600/1573 : ℝ), fun c N => gQ 16 2 c N 1, gQ 11 2), ((8960/1859 : ℝ), fun c N => gQ 18 1 c N 1, gQ 11 3), ((1792/1859 : ℝ), fun c N => gQ 20 0 c N 1, gQ 11 4)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 12 5 c N 1, gQ 11 0), ((75/11 : ℝ), fun c N => gQ 14 4 c N 1, gQ 11 1), ((24000/1573 : ℝ), fun c N => gQ 16 3 c N 1, gQ 11 2), ((27200/1859 : ℝ), fun c N => gQ 18 2 c N 1, gQ 11 3), ((11520/1859 : ℝ), fun c N => gQ 20 1 c N 1, gQ 11 4), ((2304/2431 : ℝ), fun c N => gQ 22 0 c N 1, gQ 11 5)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 12 6 c N 1, gQ 11 0), ((96/11 : ℝ), fun c N => gQ 14 5 c N 1, gQ 11 1), ((40800/1573 : ℝ), fun c N => gQ 16 4 c N 1, gQ 11 2), ((65280/1859 : ℝ), fun c N => gQ 18 3 c N 1, gQ 11 3), ((43776/1859 : ℝ), fun c N => gQ 20 2 c N 1, gQ 11 4), ((18432/2431 : ℝ), fun c N => gQ 22 1 c N 1, gQ 11 5), ((43008/46189 : ℝ), fun c N => gQ 24 0 c N 1, gQ 11 6)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 12 7 c N 1, gQ 11 0), ((119/11 : ℝ), fun c N => gQ 14 6 c N 1, gQ 11 1), ((64260/1573 : ℝ), fun c N => gQ 16 5 c N 1, gQ 11 2), ((135660/1859 : ℝ), fun c N => gQ 18 4 c N 1, gQ 11 3), ((127680/1859 : ℝ), fun c N => gQ 20 3 c N 1, gQ 11 4), ((84672/2431 : ℝ), fun c N => gQ 22 2 c N 1, gQ 11 5), ((37632/4199 : ℝ), fun c N => gQ 24 1 c N 1, gQ 11 6), ((3840/4199 : ℝ), fun c N => gQ 26 0 c N 1, gQ 11 7)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 12 8 c N 1, gQ 11 0), ((144/11 : ℝ), fun c N => gQ 14 7 c N 1, gQ 11 1), ((95760/1573 : ℝ), fun c N => gQ 16 6 c N 1, gQ 11 2), ((255360/1859 : ℝ), fun c N => gQ 18 5 c N 1, gQ 11 3), ((5362560/31603 : ℝ), fun c N => gQ 20 4 c N 1, gQ 11 4), ((451584/3757 : ℝ), fun c N => gQ 22 3 c N 1, gQ 11 5), ((3462144/71383 : ℝ), fun c N => gQ 24 2 c N 1, gQ 11 6), ((737280/71383 : ℝ), fun c N => gQ 26 1 c N 1, gQ 11 7), ((1474560/1641809 : ℝ), fun c N => gQ 28 0 c N 1, gQ 11 8)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring

theorem gPD_13 : ∀ k ≤ 8, gPD 13 (gQ 13 k) := by
  have h := gPD_12
  intro k hk
  interval_cases k
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 13 0 c N 1, gQ 12 0)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 13 1 c N 1, gQ 12 0), ((1 : ℝ), fun c N => gQ 15 0 c N 1, gQ 12 1)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 13 2 c N 1, gQ 12 0), ((13/6 : ℝ), fun c N => gQ 15 1 c N 1, gQ 12 1), ((143/144 : ℝ), fun c N => gQ 17 0 c N 1, gQ 12 2)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 13 3 c N 1, gQ 12 0), ((7/2 : ℝ), fun c N => gQ 15 2 c N 1, gQ 12 1), ((55/16 : ℝ), fun c N => gQ 17 1 c N 1, gQ 12 2), ((55/56 : ℝ), fun c N => gQ 19 0 c N 1, gQ 12 3)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 13 4 c N 1, gQ 12 0), ((5 : ℝ), fun c N => gQ 15 3 c N 1, gQ 12 1), ((55/7 : ℝ), fun c N => gQ 17 2 c N 1, gQ 12 2), ((935/196 : ℝ), fun c N => gQ 19 1 c N 1, gQ 12 3), ((12155/12544 : ℝ), fun c N => gQ 21 0 c N 1, gQ 12 4)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 13 5 c N 1, gQ 12 0), ((20/3 : ℝ), fun c N => gQ 15 4 c N 1, gQ 12 1), ((935/63 : ℝ), fun c N => gQ 17 3 c N 1, gQ 12 2), ((2805/196 : ℝ), fun c N => gQ 19 2 c N 1, gQ 12 3), ((230945/37632 : ℝ), fun c N => gQ 21 1 c N 1, gQ 12 4), ((46189/48384 : ℝ), fun c N => gQ 23 0 c N 1, gQ 12 5)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 13 6 c N 1, gQ 12 0), ((17/2 : ℝ), fun c N => gQ 15 5 c N 1, gQ 12 1), ((2805/112 : ℝ), fun c N => gQ 17 4 c N 1, gQ 12 2), ((53295/1568 : ℝ), fun c N => gQ 19 3 c N 1, gQ 12 3), ((1154725/50176 : ℝ), fun c N => gQ 21 2 c N 1, gQ 12 4), ((46189/6144 : ℝ), fun c N => gQ 23 1 c N 1, gQ 12 5), ((46189/49152 : ℝ), fun c N => gQ 25 0 c N 1, gQ 12 6)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 13 7 c N 1, gQ 12 0), ((21/2 : ℝ), fun c N => gQ 15 6 c N 1, gQ 12 1), ((627/16 : ℝ), fun c N => gQ 17 5 c N 1, gQ 12 2), ((15675/224 : ℝ), fun c N => gQ 19 4 c N 1, gQ 12 3), ((67925/1024 : ℝ), fun c N => gQ 21 3 c N 1, gQ 12 4), ((209209/6144 : ℝ), fun c N => gQ 23 2 c N 1, gQ 12 5), ((437437/49152 : ℝ), fun c N => gQ 25 1 c N 1, gQ 12 6), ((5681/6144 : ℝ), fun c N => gQ 27 0 c N 1, gQ 12 7)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 13 8 c N 1, gQ 12 0), ((38/3 : ℝ), fun c N => gQ 15 7 c N 1, gQ 12 1), ((1045/18 : ℝ), fun c N => gQ 17 6 c N 1, gQ 12 2), ((1045/8 : ℝ), fun c N => gQ 19 5 c N 1, gQ 12 3), ((747175/4608 : ℝ), fun c N => gQ 21 4 c N 1, gQ 12 4), ((4811807/41472 : ℝ), fun c N => gQ 23 3 c N 1, gQ 12 5), ((437437/9216 : ℝ), fun c N => gQ 25 2 c N 1, gQ 12 6), ((142025/13824 : ℝ), fun c N => gQ 27 1 c N 1, gQ 12 7), ((2414425/2654208 : ℝ), fun c N => gQ 29 0 c N 1, gQ 12 8)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring

theorem gPD_14 : ∀ k ≤ 8, gPD 14 (gQ 14 k) := by
  have h := gPD_13
  intro k hk
  interval_cases k
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 14 0 c N 1, gQ 13 0)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 14 1 c N 1, gQ 13 0), ((1 : ℝ), fun c N => gQ 16 0 c N 1, gQ 13 1)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 14 2 c N 1, gQ 13 0), ((28/13 : ℝ), fun c N => gQ 16 1 c N 1, gQ 13 1), ((168/169 : ℝ), fun c N => gQ 18 0 c N 1, gQ 13 2)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 14 3 c N 1, gQ 13 0), ((45/13 : ℝ), fun c N => gQ 16 2 c N 1, gQ 13 1), ((576/169 : ℝ), fun c N => gQ 18 1 c N 1, gQ 13 2), ((64/65 : ℝ), fun c N => gQ 20 0 c N 1, gQ 13 3)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 14 4 c N 1, gQ 13 0), ((64/13 : ℝ), fun c N => gQ 16 3 c N 1, gQ 13 1), ((6528/845 : ℝ), fun c N => gQ 18 2 c N 1, gQ 13 2), ((1536/325 : ℝ), fun c N => gQ 20 1 c N 1, gQ 13 3), ((5376/5525 : ℝ), fun c N => gQ 22 0 c N 1, gQ 13 4)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 14 5 c N 1, gQ 13 0), ((85/13 : ℝ), fun c N => gQ 16 4 c N 1, gQ 13 1), ((2448/169 : ℝ), fun c N => gQ 18 3 c N 1, gQ 13 2), ((912/65 : ℝ), fun c N => gQ 20 2 c N 1, gQ 13 3), ((1344/221 : ℝ), fun c N => gQ 22 1 c N 1, gQ 13 4), ((4032/4199 : ℝ), fun c N => gQ 24 0 c N 1, gQ 13 5)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 14 6 c N 1, gQ 13 0), ((108/13 : ℝ), fun c N => gQ 16 5 c N 1, gQ 13 1), ((4104/169 : ℝ), fun c N => gQ 18 4 c N 1, gQ 13 2), ((7296/221 : ℝ), fun c N => gQ 20 3 c N 1, gQ 13 3), ((84672/3757 : ℝ), fun c N => gQ 22 2 c N 1, gQ 13 4), ((532224/71383 : ℝ), fun c N => gQ 24 1 c N 1, gQ 13 5), ((67584/71383 : ℝ), fun c N => gQ 26 0 c N 1, gQ 13 6)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 14 7 c N 1, gQ 13 0), ((133/13 : ℝ), fun c N => gQ 16 6 c N 1, gQ 13 1), ((6384/169 : ℝ), fun c N => gQ 18 5 c N 1, gQ 13 2), ((14896/221 : ℝ), fun c N => gQ 20 4 c N 1, gQ 13 3), ((241472/3757 : ℝ), fun c N => gQ 22 3 c N 1, gQ 13 4), ((2380224/71383 : ℝ), fun c N => gQ 24 2 c N 1, gQ 13 5), ((630784/71383 : ℝ), fun c N => gQ 26 1 c N 1, gQ 13 6), ((90112/96577 : ℝ), fun c N => gQ 28 0 c N 1, gQ 13 7)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 14 8 c N 1, gQ 13 0), ((160/13 : ℝ), fun c N => gQ 16 7 c N 1, gQ 13 1), ((9408/169 : ℝ), fun c N => gQ 18 6 c N 1, gQ 13 2), ((137984/1105 : ℝ), fun c N => gQ 20 5 c N 1, gQ 13 3), ((11107712/71383 : ℝ), fun c N => gQ 22 4 c N 1, gQ 13 4), ((152334336/1356277 : ℝ), fun c N => gQ 24 3 c N 1, gQ 13 5), ((63078400/1356277 : ℝ), fun c N => gQ 26 2 c N 1, gQ 13 6), ((1441792/141151 : ℝ), fun c N => gQ 28 1 c N 1, gQ 13 7), ((3244032/3528775 : ℝ), fun c N => gQ 30 0 c N 1, gQ 13 8)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring


end DenseSharp
