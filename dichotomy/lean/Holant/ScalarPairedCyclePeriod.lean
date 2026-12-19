import Holant.ScalarTypedCycleTravel

/-! Orienting an actual union of matchings preserves the projective order
of each physical pure route. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Oracle.Tour
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {n : ℕ} (P : Pairing n) {X : Fin n → Type} [∀ j, Fintype (X j)]
  (p : Oracle.Tour.End n → W.Point)
  (L : ∀ s, Matrix (X s.1) (SpaceAt (p s)) ℂ)
  (R : ∀ s, Matrix (SpaceAt (p s)) (X s.1) ℂ)
  (hL : ∀ s, L s * R s = 1) (hR : ∀ s, R s * L s = 1)
  (M : ∀ s : Oracle.Tour.End n, Matrix (X s.1) (X (P.join s).1) ℂ)
  (dim : ∀ s : Oracle.Tour.End n, Fintype.card (X s.1) = Fintype.card (X (P.join s).1))

include hL hR in
theorem pairedWalk_period {e : ℕ} (hp : W.Period f e) (h0 : ∀ s, ¬ W.hit f (p s))
    (hM : ∀ s : Oracle.Tour.End n,
      ∃ (c : ℂ) (T : Matrix (SpaceAt (p s)) (SpaceAt (p (P.advance s))) ℂ),
      W.Leap f (p s) (p (P.advance s)) T ∧ M s = c • (L s * T * R (P.advance s)))
    (i : Fin (count P.cycleMap)) :
    ∃ c : ℂ, (List.ofFn (typedWalk P.cycleMap (P.dimension_along dim) (P.orientedMatrix M) i).matrices).prod ^ e =
      c • 1 := by
  let reindex (j : Fin n) : X j ≃ X (P.lead j).1 := Equiv.cast (congrArg X (P.lead_fst j).symm)
  let L₀ (j : Fin n) : Matrix (X j) (SpaceAt (p (P.lead j))) ℂ :=
    (L (P.lead j)).submatrix (reindex j) (Equiv.refl _)
  let R₀ (j : Fin n) : Matrix (SpaceAt (p (P.lead j))) (X j) ℂ :=
    (R (P.lead j)).submatrix (Equiv.refl _) (reindex j)
  have hL₀ (j : Fin n) : L₀ j * R₀ j = 1 := by
    unfold L₀ R₀
    rw [Matrix.submatrix_mul_equiv,hL,Matrix.submatrix_one_equiv]
  have hR₀ (j : Fin n) : R₀ j * L₀ j = 1 := by
    unfold L₀ R₀
    rw [Matrix.submatrix_mul_equiv,hR,Matrix.submatrix_one_equiv]
  apply typedWalk_period P.cycleMap (P.dimension_along dim) (fun j => p (P.lead j)) L₀ R₀ hL₀ hR₀
    (P.orientedMatrix M) hp (fun j => h0 (P.lead j)) _ i
  intro j
  let a := P.lead j
  let b := P.advance a
  have aux (b' : Oracle.Tour.End n) (hb : b' = b) (u : X j ≃ X a.1)
      (v : X b.1 ≃ X b'.1) (hv : HEq v (Equiv.refl (X b.1))) :
      ∃ (c : ℂ) (T : Matrix (SpaceAt (p a)) (SpaceAt (p b')) ℂ),
        W.Leap f (p a) (p b') T ∧
          (M a).submatrix u id =
            c • ((L a).submatrix u (Equiv.refl _) * T * (R b').submatrix (Equiv.refl _) v) := by
    subst b'
    have hv' := eq_of_heq hv
    subst v
    obtain ⟨c,T,hT,hc⟩ := hM a
    refine ⟨c,T,hT,?_⟩
    rw [hc]
    let eb := Equiv.refl (SpaceAt (p b))
    let ea := Equiv.refl (SpaceAt (p a))
    let ex := Equiv.refl (X b.1)
    change c • ((L a * T * R b).submatrix u ex) =
      c • ((L a).submatrix u ea * T * (R b).submatrix eb ex)
    apply congrArg (fun A : Matrix (X j) (X b.1) ℂ => c • A)
    rw [← Matrix.submatrix_mul_equiv _ _ u eb ex,← Matrix.submatrix_mul_equiv _ _ u ea eb]
    rfl
  have hr (j k : Fin n) (he : j = k) :
      HEq (Equiv.cast (congrArg X he)) (Equiv.refl (X j)) := by
    subst k
    rfl
  exact aux (P.lead (P.cycleMap j)) (P.lead_next j) (reindex j) (reindex (P.cycleMap j))
    (hr _ _ (P.lead_fst (P.cycleMap j)).symm)

end Holant.Pauli.Sites.Selection
