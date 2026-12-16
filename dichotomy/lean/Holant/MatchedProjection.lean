import Holant.MatchedTransfer

/-!
# Idempotence of the matched channel

The forward map reads the shared units on the conjugate bundle and writes
them on the first bundle. Their round trip is the identity. The result
depends only on the state and applies to every Kraus representation.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]

omit [Fintype X] [Fintype Y] in
theorem choi_adj (V : K → Matrix X Y ℂ) (x y i j) :
    choi (adj V) (y,x) (j,i) = star (choi V (x,y) (i,j)) := by
  simp only [choi, adj, Matrix.of_apply, Matrix.conjTranspose_apply, star_sum, star_star, star_mul]
  simp only [mul_comm]

variable {V : K → Matrix X Y ℂ} {W : L → Matrix X Y ℂ}

omit [Fintype X] [Fintype Y] in
theorem choi_adj_congr (h : choi V = choi W) : choi (adj V) = choi (adj W) := by
  ext ⟨y,x⟩ ⟨j,i⟩
  rw [choi_adj, choi_adj, h]

omit [Fintype X] in
theorem applyK_congr (h : choi V = choi W) (B : Op Y) : applyK V B = applyK W B := by
  rw [← contraction_choi, ← contraction_choi, h]

variable [DecidableEq X] [DecidableEq Y]

theorem supported_iff (h : choi V = choi W) : Supported V ↔ Supported W := by
  have he : sigma V = sigma W := applyK_congr h _
  have he' : sigma (adj V) = sigma (adj W) := applyK_congr (choi_adj_congr h) _
  constructor <;> intro hs
  · exact ⟨he' ▸ hs.source, he ▸ hs.target⟩
  · exact ⟨he'.symm ▸ hs.source, he.symm ▸ hs.target⟩

theorem phi_congr (h : choi V = choi W) (B : Op Y) : phi V B = phi W B := by
  rw [phi_eq, phi_eq, applyK_congr h, sigma, sigma, applyK_congr h]

theorem S_congr (h : choi V = choi W) (A : Op X) : S V A = S W A := by
  rw [S_eq, S_eq, phi_congr h, phi_congr (choi_adj_congr h)]

namespace Blocks
variable (M : Blocks X Y)

theorem reverse_supported (h : Supported M.kraus) : Supported M.reverse.kraus := by
  have he : sigma M.reverse.kraus = sigma (adj M.kraus) := M.applyK_reverse 1
  have hf : sigma M.kraus = sigma (adj M.reverse.kraus) := by
    have e := M.reverse.applyK_reverse 1
    rw [reverse_reverse] at e
    exact e
  exact ⟨hf ▸ h.target, he.symm ▸ h.source⟩

omit [DecidableEq X] [DecidableEq Y] in
theorem read_ne (i j : Fin M.n) (hij : i ≠ j)
    (a d : M.A i) (u v : M.A j) :
    M.read (M.reverse.shared j u v) i a d = 0 := by
  have he : M.reverse.shared j u v =
      ∑ q : M.C j, M.R.bar.unit ⟨j,u,q⟩ ⟨j,v,q⟩ := rfl
  rw [he, read]
  refine Finset.sum_eq_zero ?_
  intro c _
  have hn (q : M.C j) :
      (⟨i,a,c⟩ : M.AC) ≠ ⟨j,u,q⟩ := fun e => hij (congrArg Sigma.fst e)
  simp only [Matrix.mul_sum, Frame.unit_mul, hn, ↓reduceIte, Finset.sum_const_zero,
    Matrix.trace_zero, mul_zero]

omit [DecidableEq X] [DecidableEq Y] in
theorem read_same (i : Fin M.n) (a d u v : M.A i) :
    M.read (M.reverse.shared i u v) i a d = if a = u then (if d = v then 1 else 0) else 0 := by
  have he : M.reverse.shared i u v =
      ∑ q : M.C i, M.R.bar.unit ⟨i,u,q⟩ ⟨i,v,q⟩ := rfl
  rw [he, read]
  by_cases ha : a = u
  · subst u
    by_cases hd : d = v
    · subst v
      simp [Matrix.mul_sum, Frame.unit_mul, Frame.unit_trace, Amplitudes.total]
    · simp [Matrix.mul_sum, Frame.unit_mul, Frame.unit_trace, hd]
  · simp [Matrix.mul_sum, Frame.unit_mul, ha]

theorem phi_shared (h : Supported M.kraus) (i : Fin M.n) (u v : M.A i) :
    phi M.kraus (M.reverse.shared i u v) = M.shared i u v := by
  rw [M.phi_formula h, Finset.sum_eq_single i]
  · simp [M.read_same, ite_smul]
  · intro j _ hji
    simp only [M.read_ne j i hji, zero_smul, Finset.sum_const_zero]
  · simp

theorem S_shared (h : Supported M.kraus) (i : Fin M.n) (u v : M.A i) :
    S M.kraus (M.shared i u v) = M.shared i u v := by
  have he := M.reverse.phi_shared (M.reverse_supported h) i u v
  have hu : M.reverse.reverse.shared i u v = M.shared i u v := by
    change (∑ b : M.B i, M.L.bar.bar.unit ⟨i,u,b⟩ ⟨i,v,b⟩) = M.shared i u v
    rw [Frame.bar_bar]
    rfl
  rw [hu] at he
  rw [S_eq, ← M.phi_reverse, he, M.phi_shared h]

theorem projection (h : Supported M.kraus) : IsProjection M.kraus := by
  apply (idempotent_iff_range_fixed h).mpr
  intro D
  rw [M.phi_formula h]
  have add (A B : Op X) : S M.kraus (A+B) = S M.kraus A + S M.kraus B :=
    applyK_add _ _ _
  let f : Op X →+ Op X := ⟨⟨S M.kraus, applyK_zero _⟩, add⟩
  have hs (z : ℂ) (i : Fin M.n) (a d : M.A i) :
      f (z • M.shared i a d) = z • M.shared i a d :=
    (applyK_smul (step M.kraus) z _).trans (congrArg (z • ·) (M.S_shared h i a d))
  change f _ = _
  simp only [map_sum, hs]

end Blocks

theorem projection_of_matched (h : Supported V) (hm : Matched (choi V)) : IsProjection V := by
  obtain ⟨M, he⟩ := hm
  change choi M.kraus = choi V at he
  have hp := M.projection ((supported_iff he).mpr h)
  intro A
  rw [← S_congr he, ← S_congr he, hp]

end Holant.Channel
