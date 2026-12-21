import Framework.Bonds
import Holant.Network

/-! The rectangular holographic identity on the same incidences as the
Dichotomy development. It applies to nonsymmetric and repeated labels. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Holant.Framework.Bond
open Matrix

variable {I V E D L : Type} {r : I → ℕ} (G : Wiring r V E Empty)
variable [Fintype V] [Fintype E] [DecidableEq E] [Fintype D] [Fintype L]
variable (f : (i : I) → (Fin (r i) → D) → ℂ)

abbrev ports := G.pin.trans (Equiv.sumEmpty _ _)

def weight (w : E × Bool → D) : ℂ :=
  ∏ v, f (G.label v) (fun j => w (ports G ⟨v,j⟩))

def change (U : Matrix D L ℂ) (i : I) (x : Fin (r i) → L) :=
  ∑ w : Fin (r i) → D, f i w * ∏ j, U (w j) (x j)

omit [Fintype V] [Fintype E] [DecidableEq E] [Fintype D] [Fintype L] in
theorem endpoint (y : E → L) (v : V) (j : Fin (r (G.label v))) :
    G.port y Empty.elim v j = y (ports G ⟨v,j⟩).1 := by
  unfold Wiring.port ports
  rw [Equiv.trans_apply]
  cases G.pin ⟨v,j⟩ with
  | inl e => rfl
  | inr e => exact e.elim

theorem as_bonds [DecidableEq D] :
    G.eval f Empty.elim = value (weight G f) (fun _ => 1) := by
  rw [identity]
  simp only [Wiring.eval,Wiring.term,weight]
  refine Finset.sum_congr rfl fun _ _ => Finset.prod_congr rfl fun v _ => ?_
  apply congrArg
  funext j
  exact endpoint G _ v j

omit [Fintype L] in
theorem distribute (U : Matrix D L ℂ) (y : E → L) :
    (∑ w : E × Bool → D, weight G f w * ∏ p, U (w p) (y p.1)) =
      G.term (change f U) y Empty.elim := by
  classical
  let a : (E × Bool → D) ≃ ((v : V) → Fin (r (G.label v)) → D) :=
    ((ports G).symm.arrowCongr (Equiv.refl D)).trans
      (Equiv.piCurry fun (v : V) (_ : Fin (r (G.label v))) => D)
  unfold Wiring.term change
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv a
  intro w
  rw [← (ports G).prod_comp (fun p => U (w p) (y p.1)), Fintype.prod_sigma]
  unfold weight
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  change f (G.label v) (a w v) * _ = _
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [endpoint]
  rfl

/-- Rectangular transfer. All new labels are specified uniformly, including
when two ports of one vertex are the ends of a single edge. -/
theorem transfer (U : Matrix D L ℂ) :
    G.eval (change f U) Empty.elim = value (weight G f) (fun _ => U*Uᵀ) := by
  have b := expansion (weight G f) (fun p a => U p.1 a)
  change value (weight G f) (fun _ => U*Uᵀ) = _ at b
  rw [b]
  exact Finset.sum_congr rfl (fun y _ => (distribute G f U y).symm)

variable [DecidableEq D]

theorem holographic (U : Matrix D L ℂ) (h : U*Uᵀ=1) :
    G.eval (change f U) Empty.elim = G.eval f Empty.elim := by
  rw [transfer,h,as_bonds]

theorem restrict {J : Submodule ℂ (Matrix D D ℂ)}
    (U : Matrix D L ℂ) (h : Visible.Represents J (U*Uᵀ)) (s : Stable (weight G f) J) :
    G.eval (change f U) Empty.elim = G.eval f Empty.elim := by
  rw [transfer,saturate _ h s,as_bonds]

/-- A single matrix chosen from the trace equations works at once on
all admissible incidences, independently of the size of the instance. -/
theorem uniform_restriction (J : Submodule ℂ (Matrix D D ℂ))
    (m : Visible.ClosedMul J) (tr : ∀ x ∈ J, xᵀ ∈ J) :
    ∃ (n : ℕ) (U : Matrix D (Fin n) ℂ), n ≤ Fintype.card D ∧ Uᵀ*U=1 ∧
      Visible.Represents J (U*Uᵀ) ∧
      ∀ {V' E' : Type} [Fintype V'] [Fintype E'] [DecidableEq E']
        (H : Wiring r V' E' Empty), Stable (weight H f) J →
          H.eval (change f U) Empty.elim = H.eval f Empty.elim := by
  obtain ⟨n,U,h,p,b⟩ := Visible.compressed_dimension m tr
  refine ⟨n,U,b,h,p,?_⟩
  intro V' E' _ _ _ H s
  exact restrict H f U p s

end Holant.Framework.Bond
