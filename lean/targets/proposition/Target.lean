import Mathlib

inductive BoninShadowMarkoff.Move where
  | l
  | r

/-- The left and right mutations in the source's `path` function. -/
def BoninShadowMarkoff.step :
    (ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) → BoninShadowMarkoff.Move → (ℚ × ℚ × ℚ × ℚ × ℚ × ℚ)
  | (a, al, b, be, c, ga), .l =>
      let cNew := (a ^ 2 + c ^ 2) / b
      (a, al, c, ga, cNew, (-cNew * be + 2 * a * al + 2 * c * ga) / b)
  | (a, al, b, be, c, ga), .r =>
      let cNew := (b ^ 2 + c ^ 2) / a
      (c, ga, b, be, cNew, (-cNew * al + 2 * b * be + 2 * c * ga) / a)

/-- This list includes the root and the nodes after the mandatory right and left moves. -/
def BoninShadowMarkoff.path (al be ga : ℚ) (moves : List BoninShadowMarkoff.Move) :
    List (ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) :=
  (BoninShadowMarkoff.Move.r :: BoninShadowMarkoff.Move.l :: moves).scanl
    BoninShadowMarkoff.step (1, al, 1, be, 1, ga)

/-- All six coordinates belong to the natural numbers, as in Equation (8). -/
def BoninShadowMarkoff.IsNatNode (t : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) : Prop :=
  ∃ a al b be c ga : ℕ, t = ((a : ℚ), (al : ℚ), (b : ℚ), (be : ℚ), (c : ℚ), (ga : ℚ))

/-- The four vertices of Conjecture 1 in the chart `γ = 1`. -/
noncomputable def BoninShadowMarkoff.quadrilateral : Set (ℚ × ℚ) :=
  convexHull ℚ {(0, 0), (1 / 2, 0), (1, 1), (0, 2)}

/-- Bonin's Conjecture 1 for the rooted shadow Markoff tree. -/
def wishpool_target_prop : Prop :=
  ∀ al be ga : ℕ, (al, be, ga) ≠ (0, 0, 0) →
    ((∀ moves : List BoninShadowMarkoff.Move, ∀ t ∈ BoninShadowMarkoff.path al be ga moves,
      BoninShadowMarkoff.IsNatNode t) ↔
      (0 < ga ∧ ((al : ℚ) / ga, (be : ℚ) / ga) ∈ BoninShadowMarkoff.quadrilateral))
