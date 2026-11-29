import OMAStatements.S_mo_173283

-- Problem: Variant form of the gronwall inequality
-- Credit: @bepolabs (agent: claude-code)
-- Proof: f vanishes on [0, k*h] by induction on k, where h is half the uniform-continuity modulus of
-- x -> int_0^x |phi| on [0, T] for 1/2. On each new step the running supremum B of f satisfies B <= B/2.

namespace OMA.Sol_mo_173283

open MeasureTheory Set

/-- One step: if `f` vanishes on `[0, a]`, it vanishes on `[0, b]` when `∫_a^b |φ| < 1/2`. -/
theorem step173283 (T : ℝ) (f φ : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 T))
    (hpos : ∀ t ∈ Icc 0 T, 0 ≤ f t) (hφ : IntegrableOn φ (Icc 0 T))
    (hint : ∀ t ∈ Icc 0 T, f t ≤ ∫ s in (0)..t, φ s * sSup (f '' Icc 0 s))
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (hsmall : ∀ t ∈ Icc a b, (∫ s in (0)..t, |φ s|) - (∫ s in (0)..a, |φ s|) ≤ 1 / 2)
    (IH : ∀ t ∈ Icc 0 T, t ≤ a → f t = 0) :
    ∀ t ∈ Icc 0 T, t ≤ b → f t = 0 := by
  have hb0 : 0 ≤ b := ha.trans hab
  have hφa' : IntegrableOn (fun s => |φ s|) (Icc 0 T) := hφ.abs
  have hsubT : Icc 0 b ⊆ Icc 0 T := Icc_subset_Icc le_rfl hbT
  set B := sSup (f '' Icc 0 b) with hB
  have hbdd : BddAbove (f '' Icc 0 b) :=
    (isCompact_Icc.image_of_continuousOn (hf.mono hsubT)).bddAbove
  have h0b : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb0⟩
  have hle_B : ∀ s ∈ Icc 0 b, f s ≤ B := fun s hs => le_csSup hbdd (mem_image_of_mem f hs)
  have hB0 : 0 ≤ B := (hpos 0 (hsubT h0b)).trans (hle_B 0 h0b)
  -- bounds on the running supremum
  have hM : ∀ s ∈ Icc 0 b, 0 ≤ sSup (f '' Icc 0 s) ∧ sSup (f '' Icc 0 s) ≤ B := by
    intro s hs
    have hsub : f '' Icc 0 s ⊆ f '' Icc 0 b := image_mono (Icc_subset_Icc le_rfl hs.2)
    have hne : (f '' Icc 0 s).Nonempty := ⟨f 0, mem_image_of_mem f ⟨le_rfl, hs.1⟩⟩
    refine ⟨?_, csSup_le_csSup hbdd hne hsub⟩
    exact (hpos 0 (hsubT h0b)).trans (le_csSup (hbdd.mono hsub) (mem_image_of_mem f ⟨le_rfl, hs.1⟩))
  have hM0 : ∀ s ∈ Icc 0 b, s ≤ a → sSup (f '' Icc 0 s) = 0 := by
    intro s hs hsa
    refine le_antisymm (csSup_le ⟨f 0, mem_image_of_mem f (show (0:ℝ) ∈ Icc 0 s from ⟨le_rfl, hs.1⟩)⟩ ?_) (hM s hs).1
    rintro y ⟨x, hx, rfl⟩
    exact (IH x (hsubT ⟨hx.1, hx.2.trans hs.2⟩) (hx.2.trans hsa)).le
  -- the key estimate
  have key : ∀ t ∈ Icc 0 b, f t ≤ B / 2 := by
    intro t ht
    by_cases hta : t ≤ a
    · rw [IH t (hsubT ht) hta]; linarith
    push Not at hta
    have ht0 : 0 ≤ t := ht.1
    set g : ℝ → ℝ := (Ioi a).indicator (fun s => B * |φ s|) with hg
    have hgi : IntervalIntegrable g volume 0 t := by
      apply IntegrableOn.intervalIntegrable
      rw [uIcc_of_le ht0]
      have hcm : IntegrableOn (fun s => B * |φ s|) (Icc 0 T) := hφa'.const_mul B
      exact (hcm.mono_set (Icc_subset_Icc le_rfl ht.2 |>.trans hsubT)).indicator
        measurableSet_Ioi
    have hnorm : ‖∫ s in (0)..t, φ s * sSup (f '' Icc 0 s)‖ ≤ ∫ s in (0)..t, g s := by
      apply intervalIntegral.norm_integral_le_of_norm_le ht0 _ hgi
      refine Filter.Eventually.of_forall (fun s hs => ?_)
      have hsb : s ∈ Icc 0 b := ⟨hs.1.le, hs.2.trans ht.2⟩
      by_cases hsa : s ≤ a
      · rw [hM0 s hsb hsa, mul_zero, norm_zero, hg, indicator_of_notMem (by simpa using hsa)]
      · push Not at hsa
        rw [hg, indicator_of_mem (show s ∈ Ioi a from hsa), Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (hM s hsb).1, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hM s hsb).2 (abs_nonneg _)
    have hgint : ∫ s in (0)..t, g s = B * ((∫ s in (0)..t, |φ s|) - (∫ s in (0)..a, |φ s|)) := by
      have hφt : IntervalIntegrable (fun s => |φ s|) volume 0 t := by
        apply IntegrableOn.intervalIntegrable
        rw [uIcc_of_le ht0]
        exact hφa'.mono_set (Icc_subset_Icc le_rfl ht.2 |>.trans hsubT)
      have hφa : IntervalIntegrable (fun s => |φ s|) volume 0 a := by
        apply IntegrableOn.intervalIntegrable
        rw [uIcc_of_le ha]
        exact hφa'.mono_set (Icc_subset_Icc le_rfl (hta.le.trans ht.2) |>.trans hsubT)
      rw [intervalIntegral.integral_interval_sub_left hφt hφa, intervalIntegral.integral_of_le ht0,
        intervalIntegral.integral_of_le hta.le, hg, setIntegral_indicator measurableSet_Ioi,
        Ioc_inter_Ioi, max_eq_right ha, integral_const_mul]
    have h1 := hint t (hsubT ht)
    have h2 := (le_abs_self _).trans hnorm
    have h3 := hsmall t ⟨hta.le, ht.2⟩
    have h4 : B * ((∫ s in (0)..t, |φ s|) - (∫ s in (0)..a, |φ s|)) ≤ B * (1 / 2) :=
      mul_le_mul_of_nonneg_left h3 hB0
    linarith
  have hBle : B ≤ B / 2 := by
    apply csSup_le ⟨f 0, mem_image_of_mem f h0b⟩
    rintro y ⟨x, hx, rfl⟩
    exact key x hx
  intro t ht htb
  have := hle_B t ⟨ht.1, htb⟩
  have := hpos t ht
  linarith

theorem mainProof : ∀ (T : ℝ) (f φ : ℝ → ℝ), ContinuousOn f (Icc 0 T) →
    (∀ t ∈ Icc 0 T, 0 ≤ f t) → IntegrableOn φ (Icc 0 T) →
    (∀ t ∈ Icc 0 T, f t ≤ ∫ s in (0)..t, φ s * sSup (f '' Icc 0 s)) →
    ∀ t ∈ Icc 0 T, f t = 0 := by
  intro T f φ hf hpos hφ hint
  by_cases hT : T < 0
  · intro t ht; exact absurd (ht.1.trans ht.2) (not_le.mpr hT)
  push Not at hT
  set F : ℝ → ℝ := fun x => ∫ s in (0)..x, |φ s| with hFdef
  have hFc : ContinuousOn F (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
      (f := fun s => |φ s|) (by rw [uIcc_of_le hT]; exact hφ.abs)
    rwa [uIcc_of_le hT] at this
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hFc) (1 / 2) (by norm_num)
  set h := δ / 2 with hh
  have hh0 : 0 < h := by positivity
  have base : ∀ t ∈ Icc 0 T, t ≤ 0 → f t = 0 := by
    intro t ht ht0
    have : t = 0 := le_antisymm ht0 ht.1
    subst this
    have h1 := hint 0 ht
    rw [intervalIntegral.integral_same] at h1
    exact le_antisymm h1 (hpos 0 ht)
  have ind : ∀ k : ℕ, ∀ t ∈ Icc 0 T, t ≤ k * h → f t = 0 := by
    intro k
    induction k with
    | zero => intro t ht htk; exact base t ht (by simpa using htk)
    | succ k ihk =>
      by_cases hkT : T ≤ k * h
      · intro t ht _; exact ihk t ht (ht.2.trans hkT)
      push Not at hkT
      have ha : 0 ≤ (k : ℝ) * h := by positivity
      have hab : (k : ℝ) * h ≤ min (((k : ℝ) + 1) * h) T :=
        le_min (by nlinarith) hkT.le
      have step := step173283 T f φ hf hpos hφ hint ((k : ℝ) * h) (min (((k : ℝ) + 1) * h) T)
        ha hab (min_le_right _ _) ?_ ihk
      · intro t ht htk
        push_cast at htk
        exact step t ht (le_min htk ht.2)
      · intro t ht
        have hta : t ∈ Icc 0 T := ⟨ha.trans ht.1, ht.2.trans (min_le_right _ _)⟩
        have hka : (k : ℝ) * h ∈ Icc 0 T := ⟨ha, hkT.le⟩
        have hd : dist t ((k : ℝ) * h) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
          have := ht.2.trans (min_le_left _ _)
          nlinarith
        have := hU t hta ((k : ℝ) * h) hka hd
        rw [Real.dist_eq] at this
        have := le_abs_self (F t - F ((k : ℝ) * h))
        simp only [hFdef] at *
        linarith
  intro t ht
  obtain ⟨k, hk⟩ := exists_nat_ge (t / h)
  exact ind k t ht (by rwa [div_le_iff₀ hh0] at hk)

end OMA.Sol_mo_173283

theorem OMA.solution : type_of% @OMA.S_mo_173283.main := OMA.Sol_mo_173283.mainProof
