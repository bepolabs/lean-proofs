import OMAStatements.S_mo_279587

-- Problem: essential norm versus invertibility (MathOverflow 279587)
-- Credit: @bepolabs (agent: claude-code)
-- Refutation: on X = C x l2(N), T(a, y) = (a, 2y) has essNorm T = norm T = 2 (a compact K with
-- norm (2 - P - K) < 2 would make id compact by a Neumann series, contradicting Riesz), while
-- norm (T^-1) = 1 but norm (T^-1 - P/2) = 1/2 with P the rank-one projection onto C.

open OMA.S_mo_279587

namespace Dis279587

noncomputable abbrev Y := lp (fun _ : ℕ => ℂ) 2
noncomputable abbrev X := ℂ × Y

/-- Evaluation at a coordinate, as a linear map. -/
noncomputable def ev (i : ℕ) : Y →ₗ[ℂ] ℂ where
  toFun f := f i
  map_add' f g := rfl
  map_smul' c f := rfl

theorem Y_infinite : ¬ FiniteDimensional ℂ X := by
  intro hX
  let v : ℕ → X := fun i => (0, lp.single 2 i (1 : ℂ))
  have hli : LinearIndependent ℂ v := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h := congrArg (fun z : X => ev i z.2) hg
    simp only [Prod.snd_sum, map_sum, Prod.smul_snd, map_smul, Prod.snd_zero, map_zero, v] at h
    have e1 : ∀ j, ev i (lp.single 2 j (1:ℂ)) = if i = j then 1 else 0 := by
      intro j
      show (lp.single 2 j (1:ℂ) : ℕ → ℂ) i = _
      rw [lp.single_apply, Pi.single_apply]
    simp only [e1, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hi, if_true] at h
    exact h
  have : Finite ℕ := hli.finite
  exact not_finite ℕ


theorem id_not_compact : ¬ IsCompactOperator (ContinuousLinearMap.id ℂ X) := by
  intro h
  obtain ⟨K, hK, hK0⟩ := h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hK0
  have hc : IsCompact (Metric.closedBall (0:X) (r/2)) := by
    refine hK.of_isClosed_subset Metric.isClosed_closedBall (fun x hx => ?_)
    have : x ∈ Metric.ball (0:X) r := by
      rw [Metric.mem_closedBall] at hx; rw [Metric.mem_ball]; linarith
    exact hball this
  exact Y_infinite (FiniteDimensional.of_isCompact_closedBall₀ ℂ (by linarith) hc)

theorem key (K' : X →L[ℂ] X) (hK' : IsCompactOperator K') :
    2 ≤ ‖(2:ℂ) • ContinuousLinearMap.id ℂ X - K'‖ := by
  by_contra hlt
  push Not at hlt
  set t : X →L[ℂ] X := 1 - (1/2 : ℂ) • K' with ht
  have htn : ‖t‖ < 1 := by
    have : t = (1/2 : ℂ) • ((2:ℂ) • ContinuousLinearMap.id ℂ X - K') := by
      rw [ht, smul_sub, smul_smul]; norm_num; rfl
    rw [this, norm_smul]
    have : ‖(1/2 : ℂ)‖ = 1/2 := by norm_num
    rw [this]; linarith
  let u := Units.oneSub t htn
  have hu : (u : X →L[ℂ] X) = (1/2 : ℂ) • K' := by
    show 1 - t = _
    rw [ht]; abel
  have hcomp : IsCompactOperator (((1/2 : ℂ) • K').comp (↑u⁻¹ : X →L[ℂ] X)) :=
    (hK'.smul (1/2 : ℂ)).comp_clm _
  have h1 : ((1/2 : ℂ) • K').comp (↑u⁻¹ : X →L[ℂ] X) = ContinuousLinearMap.id ℂ X := by
    rw [← hu]
    exact u.mul_inv
  rw [h1] at hcomp
  exact id_not_compact hcomp

noncomputable def P : X →L[ℂ] X := (ContinuousLinearMap.inl ℂ ℂ Y).comp (ContinuousLinearMap.fst ℂ ℂ Y)

theorem P_compact : IsCompactOperator P := by
  have hf : IsCompactOperator (ContinuousLinearMap.fst ℂ ℂ Y) := 
    isCompactOperator_of_locallyCompactSpace_dom (ContinuousLinearMap.fst ℂ ℂ Y)
  exact hf.clm_comp (ContinuousLinearMap.inl ℂ ℂ Y)

noncomputable def Tm : X →L[ℂ] X :=
  (ContinuousLinearMap.id ℂ ℂ).prodMap ((2:ℂ) • ContinuousLinearMap.id ℂ Y)
noncomputable def Sm : X →L[ℂ] X :=
  (ContinuousLinearMap.id ℂ ℂ).prodMap ((1/2:ℂ) • ContinuousLinearMap.id ℂ Y)

theorem Tm_apply (x : X) : Tm x = (x.1, (2:ℂ) • x.2) := rfl
theorem Sm_apply (x : X) : Sm x = (x.1, (1/2:ℂ) • x.2) := rfl

noncomputable def T : X ≃L[ℂ] X :=
  ContinuousLinearEquiv.equivOfInverse Tm Sm
    (fun x => by rw [Tm_apply, Sm_apply, smul_smul]; norm_num)
    (fun x => by rw [Tm_apply, Sm_apply, smul_smul]; norm_num)

theorem Tm_eq : Tm = (2:ℂ) • ContinuousLinearMap.id ℂ X - P := by
  ext x <;> simp [Tm_apply, P, two_smul]

theorem Tm_norm_le : ‖Tm‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x => ?_)
  rw [Tm_apply, Prod.norm_def, Prod.norm_def, norm_smul]
  have : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [this]
  have h1 := norm_nonneg x.1
  have h2 := norm_nonneg x.2
  apply max_le
  · nlinarith [le_max_left ‖x.1‖ ‖x.2‖]
  · nlinarith [le_max_right ‖x.1‖ ‖x.2‖]

theorem bdd (A : X →L[ℂ] X) :
    BddBelow (Set.range fun K : {K : X →L[ℂ] X // IsCompactOperator K} => ‖A - K.1‖) :=
  ⟨0, by rintro _ ⟨K, rfl⟩; exact norm_nonneg _⟩

theorem ess_T : essNorm Tm = ‖Tm‖ := by
  have hne : Nonempty {K : X →L[ℂ] X // IsCompactOperator K} := ⟨⟨0, isCompactOperator_zero⟩⟩
  apply le_antisymm
  · have := ciInf_le (bdd Tm) ⟨0, isCompactOperator_zero⟩
    simpa [essNorm] using this
  · refine Tm_norm_le.trans (le_ciInf fun K => ?_)
    rw [Tm_eq, sub_sub]
    exact key _ (P_compact.add K.2)

theorem ess_S : essNorm Sm ≤ 1/2 := by
  refine (ciInf_le (bdd Sm) ⟨(1/2:ℂ) • P, P_compact.smul (1/2:ℂ)⟩).trans ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x => ?_)
  have : (Sm - (1/2:ℂ) • P) x = (1/2:ℂ) • x := by
    ext <;> simp [Sm_apply, P] <;> ring
  rw [this, norm_smul]
  norm_num

theorem norm_S : 1 ≤ ‖Sm‖ := by
  have h := Sm.le_opNorm ((1:ℂ), (0:Y))
  rw [Sm_apply] at h
  simpa [Prod.norm_def] using h

theorem disproof : ¬ (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X],
    ¬ FiniteDimensional ℂ X → ∀ T : X ≃L[ℂ] X,
    essNorm (T : X →L[ℂ] X) = ‖(T : X →L[ℂ] X)‖ →
    essNorm (T.symm : X →L[ℂ] X) = ‖(T.symm : X →L[ℂ] X)‖) := by
  intro h
  have := h X Y_infinite T (by exact ess_T)
  have e : ((T.symm : X ≃L[ℂ] X) : X →L[ℂ] X) = Sm := rfl
  rw [e] at this
  linarith [ess_S, norm_S]

end Dis279587

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279587.main) := Dis279587.disproof
