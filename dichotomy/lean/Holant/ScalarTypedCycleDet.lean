import Holant.ScalarLocalPairing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Determinants of rectangularly typed factors use the finite
enumerations of their two equicardinal carriers. The cycle construction
uses those same enumerations, so determinant-one factors multiply. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Tour
open Matrix
open scoped Classical

variable {K X Y : Type} [Field K] [fx : Fintype X] [fy : Fintype Y]

def enumeratedDet (A : Matrix X Y K) (h : Fintype.card X = Fintype.card Y) : K :=
  (A.submatrix (Fintype.equivFinOfCardEq (rfl : Fintype.card X = Fintype.card X)).symm (Fintype.equivFinOfCardEq h.symm).symm).det

theorem enumeratedDet_atSize (A : Matrix X Y K) {m : ℕ}
    (hx : Fintype.card X = m) (hy : Fintype.card Y = m) :
    (A.submatrix (Fintype.equivFinOfCardEq hx).symm (Fintype.equivFinOfCardEq hy).symm).det =
      enumeratedDet A (hx.trans hy.symm) := by
  subst m
  rfl

theorem enumeratedDet_transpose (A : Matrix X Y K) (h : Fintype.card X = Fintype.card Y) :
    enumeratedDet Aᵀ h.symm = enumeratedDet A h := by
  rw [← enumeratedDet_atSize Aᵀ (m := Fintype.card X) h.symm rfl]
  change ((A.submatrix (Fintype.equivFinOfCardEq (rfl : Fintype.card X = Fintype.card X)).symm (Fintype.equivFinOfCardEq h.symm).symm)ᵀ).det = _
  exact Matrix.det_transpose _


theorem enumeratedDet_restrict_heq {X' Y' : Type} [fx' : Fintype X'] [fy' : Fintype Y']
    [Nonempty X'] [Nonempty Y'] (A : Matrix X Y K)
    (e : X' ≃ X) (d : Y' ≃ Y) (he : ∀ x, HEq (e x) x) (hd : ∀ y, HEq (d y) y)
    (h : Fintype.card X = Fintype.card Y) (h' : Fintype.card X' = Fintype.card Y') :
    enumeratedDet (A.submatrix e d) h' = enumeratedDet A h := by
  have hx : X = X' := type_eq_of_heq (he (Classical.arbitrary X'))
  have hy : Y = Y' := type_eq_of_heq (hd (Classical.arbitrary Y'))
  subst X
  subst Y
  have he' : e = Equiv.refl X' := Equiv.ext fun x => eq_of_heq (he x)
  have hd' : d = Equiv.refl Y' := Equiv.ext fun y => eq_of_heq (hd y)
  subst e
  subst d
  have hFX : fx = fx' := Subsingleton.elim _ _
  have hFY : fy = fy' := Subsingleton.elim _ _
  subst fx
  subst fy
  rfl
variable {n : ℕ} (π : Equiv.Perm (Fin n))
  {D : Fin n → Type} [∀ i, Fintype (D i)]
  (dim : ∀ j, Fintype.card (D j) = Fintype.card (D (π j)))
  (M : ∀ j, Matrix (D j) (D (π j)) K)

theorem successorDecode_eq (i : Fin (count π)) (j : Fin (steps π i + 1))
    (h : Fintype.card (D (π (flatten π ⟨i,j⟩))) = Fintype.card (D (seed π i))) :
    successorDecode π dim i j = (Fintype.equivFinOfCardEq h).symm := by
  have aux (a b : Fin n) (e : a = b) {m : ℕ}
      (ha : Fintype.card (D a) = m) (hb : Fintype.card (D b) = m) :
      (Fintype.equivFinOfCardEq ha).symm.trans (Equiv.cast (congrArg D e)) =
        (Fintype.equivFinOfCardEq hb).symm := by
    subst b
    rfl
  exact aux _ _ (next π i j) _ h

theorem typedWalk_det (hM : ∀ j, enumeratedDet (M j) (dim j) = 1) (i : Fin (count π)) :
    ((List.ofFn (typedWalk π dim M i).matrices).prod).det = 1 := by
  change Matrix.detMonoidHom ((List.ofFn (typedWalk π dim M i).matrices).prod) = 1
  rw [map_list_prod,List.map_ofFn,Fin.prod_ofFn]
  refine Finset.prod_eq_one fun j _ => ?_
  change ((M (flatten π ⟨i,j⟩)).submatrix (decode π dim i j) (successorDecode π dim i j)).det = 1
  have hl : Fintype.card (D (flatten π ⟨i,j⟩)) = Fintype.card (D (seed π i)) :=
    (Fintype.card_congr (decode π dim i j)).symm.trans (Fintype.card_fin _)
  rw [successorDecode_eq π dim i j ((dim _).symm.trans hl)]
  exact (enumeratedDet_atSize (M (flatten π ⟨i,j⟩)) hl ((dim _).symm.trans hl)).trans (hM _)


namespace Pairing

variable {α : Type} (e : α × Bool ≃ End n)
  (A : ∀ p : α, Matrix (D (e (p,false)).1) (D (e (p,true)).1) K)
  (d : ∀ s : End n, Fintype.card (D s.1) = Fintype.card (D ((fromEnds e).join s).1))

theorem pairEntries_det
    (h : ∀ p, ∃ c : Fintype.card (D (e (p,false)).1) = Fintype.card (D (e (p,true)).1),
      enumeratedDet (A p) c = 1) (s : End n) :
    enumeratedDet (pairEntries e A s) (d s) = 1 := by
  have aux (j : Fin n) (s t : End n) (he : s = t) (M : Matrix (D j) (D t.1) K)
      (hs : Fintype.card (D j) = Fintype.card (D s.1))
      (ht : Fintype.card (D j) = Fintype.card (D t.1)) :
      enumeratedDet ((congrArg (fun u : End n => Matrix (D j) (D u.1) K) he).mpr M) hs =
        enumeratedDet M ht := by subst t; rfl
  obtain ⟨⟨p,b⟩,rfl⟩ := e.surjective s
  obtain ⟨c,hc⟩ := h p
  unfold pairEntries
  rw [Equiv.piCongrLeft_apply_apply]
  cases b
  · exact (aux _ _ _ (fromEnds_join e p false) (A p) _ c).trans hc
  · exact (aux _ _ _ (fromEnds_join e p true) (A p)ᵀ _ c.symm).trans
      ((enumeratedDet_transpose (A p) c).trans hc)

theorem orientedMatrix_det [∀ i, Nonempty (D i)] (P : Pairing n)
    (A : ∀ s : End n, Matrix (D s.1) (D (P.join s).1) K)
    (d : ∀ s : End n, Fintype.card (D s.1) = Fintype.card (D (P.join s).1))
    (h : ∀ s, enumeratedDet (A s) (d s) = 1) (i : Fin n) :
    enumeratedDet (P.orientedMatrix A i) (P.dimension_along d i) = 1 := by
  have aux (j k : Fin n) (e : j = k) (x : D j) : HEq (Equiv.cast (congrArg D e) x) x := by
    subst k
    rfl
  exact (enumeratedDet_restrict_heq _ _ (Equiv.refl _) (aux _ _ (P.lead_fst i).symm)
    (fun _ => HEq.rfl) (d (P.lead i)) (P.dimension_along d i)).trans (h (P.lead i))

end Pairing
end Holant.Oracle.Tour
