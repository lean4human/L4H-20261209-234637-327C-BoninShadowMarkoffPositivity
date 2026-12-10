-- trureturing-ref: b253d330cf4d798996da941c53ba792e34f46e40
import Target
import D5.S3.Factorization.BoninShadowMarkoffPositivity

open D5.S3.Factorization

private def boninMoveEquiv : BoninShadowMarkoff.Move ≃ BoninShadowMarkoffPositivity.Move where
  toFun := fun
    | .l => .l
    | .r => .r
  invFun := fun
    | .l => .l
    | .r => .r
  left_inv m := by cases m <;> rfl
  right_inv m := by cases m <;> rfl

private theorem boninStep_eq (t : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) (m : BoninShadowMarkoff.Move) :
    BoninShadowMarkoffPositivity.step t (boninMoveEquiv m) = BoninShadowMarkoff.step t m := by
  rcases t with ⟨a, al, b, be, c, ga⟩
  cases m <;> rfl

private theorem boninScan_eq (moves : List BoninShadowMarkoff.Move)
    (t : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) :
    (moves.map boninMoveEquiv).scanl BoninShadowMarkoffPositivity.step t =
      moves.scanl BoninShadowMarkoff.step t := by
  induction moves generalizing t with
  | nil => rfl
  | cons m moves ih =>
      simp only [List.map_cons, List.scanl_cons, boninStep_eq, ih]

private theorem boninPath_eq (al be ga : ℚ) (moves : List BoninShadowMarkoff.Move) :
    BoninShadowMarkoffPositivity.path al be ga (moves.map boninMoveEquiv) =
      BoninShadowMarkoff.path al be ga moves := by
  let prefixedMoves := BoninShadowMarkoff.Move.r :: BoninShadowMarkoff.Move.l :: moves
  have hMoves : prefixedMoves.map boninMoveEquiv =
      BoninShadowMarkoffPositivity.Move.r :: BoninShadowMarkoffPositivity.Move.l ::
        moves.map boninMoveEquiv := rfl
  unfold BoninShadowMarkoffPositivity.path BoninShadowMarkoff.path
  rw [← hMoves]
  exact boninScan_eq prefixedMoves (1, al, 1, be, 1, ga)

private theorem boninMoves_map_symm (moves : List BoninShadowMarkoffPositivity.Move) :
    (moves.map boninMoveEquiv.symm).map boninMoveEquiv = moves := by
  induction moves with
  | nil => rfl
  | cons m moves ih =>
      simp only [List.map_cons, Equiv.apply_symm_apply, ih]

theorem wishpool_solution : wishpool_target_prop := by
  intro al be ga hne
  have h := BoninShadowMarkoffPositivity.result al be ga hne
  constructor
  · intro htree
    apply h.mp
    intro moves t ht
    let targetMoves := moves.map boninMoveEquiv.symm
    have hm : targetMoves.map boninMoveEquiv = moves := boninMoves_map_symm moves
    apply htree targetMoves t
    rw [← boninPath_eq, hm]
    exact ht
  · intro hquad moves t ht
    apply h.mpr hquad (moves.map boninMoveEquiv) t
    rw [boninPath_eq]
    exact ht
