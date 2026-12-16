import Holant.TableIteration
import Holant.TableField
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Exact powering of variable matrices with field entries. The common
denominator is raised only once. Fixed matrix coordinates are recovered
after reindexing by an arbitrary equivalence with Fin. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Holant.Oracle
variable {X K : Type} [Field K] {ε : Bool} {ok : Answer → Prop} {enc : X → Word}
  {n r : X → ℕ} {A : Type} [CommRing A] {d : ℕ} {B : Frame d A} {φ : A →+* K}

theorem Exact.finite_selection {I : Type} [Fintype I] {t : X → I} {u : X → I → K}
    (ht : ∀ i, Known ε ok enc (fun x => t x = i))
    (hu : ∀ i, Exact ε ok enc B φ (fun x => u x i)) :
    Exact ε ok enc B φ (fun x => u x (t x)) := by
  classical
  have h := Exact.sum_fixed (u := fun x i => if t x = i then u x i else 0)
    (fun i => (ht i).exactValue (hu i) (.zero _ _ _))
  exact h.cong (fun _ => by simp)

theorem FieldAccess.pow {M : (x : X) → Matrix (Fin (n x)) (Fin (n x)) K}
    (hn : Unary ε ok enc n) (hr : Unary ε ok enc r) (h : FieldAccess ε ok enc B φ M) :
    FieldAccess ε ok enc B φ (fun x => M x ^ r x) := by
  obtain ⟨N,b,hu,hb,h₀,hmap⟩ := h.clear hn
  intro Y code a i j ha hi hj
  have u := Access.pow hn hr hu a i j ha hi hj
  have z := (Exact.image φ (hb.read a ha)).pow (hr.read a ha)
  apply ((Exact.image φ u).div z (fun _ => pow_ne_zero _ (h₀ _))).cong
  intro y
  apply (div_eq_iff (pow_ne_zero (r (a y)) (h₀ (a y)))).mpr
  change φ.mapMatrix (N (a y) ^ r (a y)) (i y) (j y) = _
  rw [map_pow,hmap,smul_pow,Matrix.smul_apply,smul_eq_mul,mul_comm]

theorem Exact.matrix_power {I : Type} [Fintype I] [DecidableEq I] {M : X → Matrix I I K}
    (h : ∀ i j, Exact ε ok enc B φ (fun x => M x i j)) (hr : Unary ε ok enc r)
    (s t : I) : Exact ε ok enc B φ (fun x => (M x ^ r x) s t) := by
  let e := Fintype.equivFin I
  let L := Matrix.reindexRingEquiv K e
  let m := fun _ : X => Fintype.card I
  have f : FieldAccess ε ok enc B φ (n := m) (fun x => L (M x)) := by
    intro Y code a i j ha hi hj
    apply Exact.finite_selection (t := i) (u := fun y k => M (a y) (e.symm k) (e.symm (j y)))
    · exact fun u => (hi.eq (.const _ u.val)).iff (fun _ => Fin.ext_iff.symm)
    intro u
    apply Exact.finite_selection (t := j) (u := fun y k => M (a y) (e.symm u) (e.symm k))
    · exact fun v => (hj.eq (.const _ v.val)).iff (fun _ => Fin.ext_iff.symm)
    exact fun v => (h _ _).read a ha
  have g := FieldAccess.pow (M := fun x => L (M x)) (Unary.const enc (Fintype.card I))
    hr f id (fun _ => e s) (fun _ => e t) (.identity _) (.const _ _) (.const _ _)
  apply g.cong
  intro x
  change (L (M x) ^ r x) (e s) (e t) = (M x ^ r x) s t
  rw [← map_pow L]
  change (M x ^ r x) (e.symm (e s)) (e.symm (e t)) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

end Holant.Oracle
