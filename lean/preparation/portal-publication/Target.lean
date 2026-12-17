import Mathlib

open scoped BigOperators Matrix
open Matrix


/-- The dual indicator sequence of Ding's equation (11.2). -/
def DingModulusTwoTarget.sequence (n : ℕ) : ℕ :=
  if n ≤ 1 then n
  else if n % 2 = 0 then DingModulusTwoTarget.sequence (n / 2)
  else
    let u := DingModulusTwoTarget.sequence (n / 2)
    if u % 2 = 0 then u + DingModulusTwoTarget.sequence (n / 2 + 1) else 2 * u
termination_by n
decreasing_by all_goals omega

noncomputable def DingModulusTwoTarget.series : PowerSeries ℚ :=
  PowerSeries.mk fun n => (DingModulusTwoTarget.sequence n : ℚ)

/-- The five-coordinate system used to construct the operator in Trureturing. -/
private def DingModulusTwoTarget.transition {R : Type*} [CommRing R] (x : R) : Matrix (Fin 5) (Fin 5) R :=
  !![1,2*x^3,0,2*x^3,-2*x; 1,1,0,x,0; -1,0,1+x+x^2,0,2*x+2*x^2;
     0,x,0,0,0; 0,x^2,0,x^2,0]

private def DingModulusTwoTarget.output {R : Type*} [CommRing R] (x : R) : Fin 5 → R :=
  ![0,x,x,x,2*x]

/-- Rows for the successive dilations at the common level indexed by the argument. -/
private def DingModulusTwoTarget.observation {R : Type*} [CommRing R] (x : R) :
    (s : ℕ) → Matrix (Fin (s + 1)) (Fin 5) R
  | 0 => Matrix.of fun _ => DingModulusTwoTarget.output x
  | s + 1 => Matrix.of <| Fin.snoc
      (fun i => DingModulusTwoTarget.observation x s i ᵥ* DingModulusTwoTarget.transition (x ^ (2 ^ s)))
      (DingModulusTwoTarget.output (x ^ (2 ^ (s + 1))))

private noncomputable def DingModulusTwoTarget.paddedObservation : Matrix (Fin 6) (Fin 6) (Polynomial ℚ) :=
  Matrix.of fun i => Fin.cons 0 (DingModulusTwoTarget.observation (Polynomial.X : Polynomial ℚ) 5 i)

/-- Adjugate row zero gives the signed row-deletion minors of the observation matrix. -/
noncomputable def DingModulusTwoTarget.coefficient (i : Fin 6) : Polynomial ℚ :=
  DingModulusTwoTarget.paddedObservation.adjugate 0 i

def DingModulusTwoTarget.polynomialRelation (f : PowerSeries ℚ) (k : ℕ) (p : Fin (k + 1) → Polynomial ℚ) : Prop :=
  (∑ i : Fin (k + 1), (p i : PowerSeries ℚ) *
    PowerSeries.expand (2 ^ i.val) (pow_ne_zero _ (by decide)) f) = 0

def DingModulusTwoTarget.homogeneousOrders (f : PowerSeries ℚ) : Set ℕ :=
  {k | ∃ p : Fin (k + 1) → Polynomial ℚ, p (Fin.last k) ≠ 0 ∧ DingModulusTwoTarget.polynomialRelation f k p}


def wishpool_target_prop : Prop :=
  DingModulusTwoTarget.coefficient (Fin.last 5) ≠ 0 ∧
    DingModulusTwoTarget.polynomialRelation DingModulusTwoTarget.series 5
      DingModulusTwoTarget.coefficient ∧
    IsLeast (DingModulusTwoTarget.homogeneousOrders DingModulusTwoTarget.series) 5
