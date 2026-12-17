-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S1.Recurrence.DingDualIndicator.MahlerOrder
import Batteries.Tactic.OpenPrivate

/-!
Yubo Ding posed the question. The signed-minor construction and the proof of
minimality come from the pinned Trureturing development. This wrapper identifies
the standalone target with that development.
-/

open DingModulusTwoTarget (series coefficient polynomialRelation homogeneousOrders)
open Matrix
open D5.S1.Recurrence.DingDualIndicator
  (b b_even b_odd_dvd modulus modulusTwoSeries modulusTwoOperator ding_q5_modulus_two)
open private operator_last_at_one operator_relation
  from D5.S1.Recurrence.DingDualIndicator.MahlerOrder

private theorem sequence_eq_b (n : ℕ) : DingModulusTwoTarget.sequence n = b 1 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 1
    · calc
        DingModulusTwoTarget.sequence n = n := by rw [DingModulusTwoTarget.sequence, if_pos hsmall]
        _ = b 1 n := by rw [b, if_pos hsmall]
    · have hhalf : n / 2 < n := by omega
      by_cases heven : n % 2 = 0
      · have hindex : 2 * (n / 2) = n := by omega
        calc
          DingModulusTwoTarget.sequence n = DingModulusTwoTarget.sequence (n / 2) := by rw [DingModulusTwoTarget.sequence, if_neg hsmall, if_pos heven]
          _ = b 1 (n / 2) := ih _ hhalf
          _ = b 1 n := by simpa only [hindex] using (b_even 1 (n / 2)).symm
      · have hnext : n / 2 + 1 < n := by omega
        have hindex : 2 * (n / 2) + 1 = n := by omega
        calc
          DingModulusTwoTarget.sequence n = (if DingModulusTwoTarget.sequence (n / 2) % 2 = 0 then
              DingModulusTwoTarget.sequence (n / 2) + DingModulusTwoTarget.sequence (n / 2 + 1) else 2 * DingModulusTwoTarget.sequence (n / 2)) := by
            rw [DingModulusTwoTarget.sequence, if_neg hsmall, if_neg heven]
          _ = (if modulus 1 ∣ b 1 (n / 2) then
              b 1 (n / 2) + b 1 (n / 2 + 1) else 2 * b 1 (n / 2)) := by
            rw [ih _ hhalf, ih _ hnext]
            simp only [modulus, pow_one, Nat.dvd_iff_mod_eq_zero]
          _ = b 1 n := by simpa only [hindex] using (b_odd_dvd 1 (n / 2)).symm

private theorem series_eq : series = modulusTwoSeries := by
  unfold series modulusTwoSeries
  exact congrArg PowerSeries.mk (funext fun n => congrArg (fun m : ℕ => (m : ℚ)) (sequence_eq_b n))

private theorem coefficient_eq : coefficient = modulusTwoOperator := by
  funext i
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  change coefficient (Fin.last 5) ≠ 0 ∧ polynomialRelation series 5 coefficient ∧
    IsLeast (homogeneousOrders series) 5
  rw [series_eq, coefficient_eq]
  refine ⟨?_, ?_, ding_q5_modulus_two⟩
  · intro h
    have he := operator_last_at_one
    rw [h, Polynomial.eval_zero] at he
    norm_num at he
  · simpa only [polynomialRelation, dotProduct, Function.comp_apply,
      Polynomial.coeToPowerSeries.ringHom_apply] using operator_relation
